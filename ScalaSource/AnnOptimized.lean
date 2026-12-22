import ScalaSource.Ann

/-! The optimized approximate cosine search, from its source. -/
namespace ScalaSource
variable {F : Type}

/-- This method skips post 0 when the source is not a post. -/
def okOptimized (W : World F) (source : Option Int) (cfg : Config F) (k : Int) : Bool :=
  bif (bif leI (oldest W cfg) k then leI k (newest W cfg) else false)
  then !eqI k (source.getD 0) else false

def twoV (a : Acc F) : Val F := .tup [.flt a.dot, .flt a.norm]
def H1 (m : List (Int × Acc F)) : Heap F := [.map true (encM twoV m)]

theorem H1_put (k : Int) (v : Acc F) (m : List (Int × Acc F)) :
    H1 (putA k v m) = [.map true (putK (.int true k) (twoV v) (encM twoV m))] := by
  simp only [H1, ← putK_enc]

/-- `while (it.hasNext) { … it.next() … }`. The value of the body is dropped. -/
theorem loop_iter {α σ} {c b : Heap F → Res F (Val F)} (H : σ → List α → Heap F)
    (step : σ → α → σ)
    (h0 : ∀ s, c (H s []) = .ok (.bool false) (H s []))
    (h1 : ∀ s a l, c (H s (a :: l)) = .ok (.bool true) (H s (a :: l)))
    (hb : ∀ s a l, ((b (H s (a :: l))).bind fun _ h => .ok .unit h) =
      (.ok .unit (H (step s a) l) : Res F (Val F)))
    (w : Nat) (l : List α) (s : σ) {h} (hh : h = H s l) (hw : l.length < w) :
    loop c b w h = .ok .unit (H (l.foldl step s) []) := by
  subst hh
  induction w generalizing l s with
  | zero => omega
  | succ w ih =>
    cases l with
    | nil => exact loop_stop (h0 s)
    | cons a l =>
      have hb := hb s a l
      generalize hr : b (H s (a :: l)) = r at hb
      cases r <;> simp only [Res.bind, reduceCtorEq, Res.ok.injEq, true_and] at hb
      subst hb
      rw [loop_go (h1 s a l) hr]
      exact ih l _ (by simpa using hw)

/-- The map, the result buffer and the iterator. -/
def Hit (m : HObj F) (s : List (Int × F)) (l : List (Int × Acc F)) : Heap F :=
  [m, .buf (s.map fun p => .tup [.int true p.1, .flt p.2]),
   .iter (l.map fun p => entryOf (.int true p.1, twoV p.2))]

def keep (fm : FloatModel F) (minScore : F) (s : List (Int × F)) (p : Int × F) : List (Int × F) :=
  bif fm.le minScore p.2 then s ++ [p] else s

theorem foldl_keep {α} (fm : FloatModel F) (m : F) (f : α → Int × F) (l : List α) :
    ∀ s, l.foldl (fun s a => keep fm m s (f a)) s = s ++ (l.map f).filter fun p => fm.le m p.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro s
    rw [List.foldl_cons, ih, List.map_cons, List.filter_cons]
    cases h : fm.le m (f a).2 <;> simp [keep, h]

theorem Hit_keep (m : HObj F) (b : Bool) (s : List (Int × F)) (p : Int × F)
    (l : List (Int × Acc F)) : Hit m (bif b then s ++ [p] else s) l =
      [m, .buf (bif b then (s.map fun p => .tup [.int true p.1, .flt p.2]) ++
          [.tup [.int true p.1, .flt p.2]] else s.map fun p => .tup [.int true p.1, .flt p.2]),
        .iter (l.map fun p => entryOf (.int true p.1, twoV p.2))] := by
  cases b <;> simp [Hit]

theorem finish_keep {α} (fm : FloatModel F) (m : F) (n : Int) (f : α → Int × F) (l : List α) :
    replyV (finish fm m n (l.map f)) =
      .seq ((((l.foldl (fun s a => keep fm m s (f a)) []).mergeSort
        fun a b => fm.cmp (fm.neg a.2) (fm.neg b.2) != .gt).map
          fun p => .tup [.int true p.1, .flt p.2]).take (min n 1000).toNat) := by
  rw [foldl_keep, List.nil_append, finish, replyV, List.map_take]

/-- The method has no case for the two algorithms that use the stored norm. -/
def Algo.stored : Algo → Bool
  | .favL2 | .favL2Explore => true
  | _ => false

/-- Everything after the scan, for one of the four algorithms. -/
local macro "optimized_tail " algo:term:max W:ident e:ident t:ident l:ident hh:ident hlw:ident : tactic => `(tactic| (
  rw [finish_keep]
  run_rw loop_iter (Hit _) (fun s (p : Int × Acc _) => keep (World.fm $W) $t s
    (p.1, score (World.fm $W) $e $t ((World.fm $W).sqrt ((World.fm $W).ofInt 2)) $algo p.2))
    ?h0 ?h1 ?hb _ _ [] $hh $hlw
  case h0 => intro s; krfl
  case h1 => intro s a l; krfl
  case hb =>
    intro s p l
    simp only [score, keep, Hit_keep]
    run_split hk <;> krfl
  run_rw mapL_spec (fun p : Int × _ => .tup [.int true p.1, .flt p.2])
    (fun p => .flt ((World.fm $W).neg p.2)) (List.foldl (fun s (p : Int × Acc _) =>
      keep (World.fm $W) $t s (p.1, score (World.fm $W) $e $t
        ((World.fm $W).sqrt ((World.fm $W).ofInt 2)) $algo p.2)) [] $l) rfl _ ?step
  case step => intro b _; krfl
  run_rw sortKeyed_spec (World.fm $W) (fun p : Int × _ => (World.fm $W).neg p.2)
    (fun p => .tup [.int true p.1, .flt p.2]) (List.foldl (fun s (p : Int × Acc _) =>
      keep (World.fm $W) $t s (p.1, score (World.fm $W) $e $t
        ((World.fm $W).sqrt ((World.fm $W).ofInt 2)) $algo p.2)) [] $l)
  krfl))

private theorem optimized_aux (W : World F) (w : Nat) (e : Emb F) (source src : Option Int) (hS : source = src) (cfg : Config F)
    (ix : Index F) (d : Details) (hs : Sane W e w)
    (hw : (accs W.fm (okOptimized W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix).length < w) :
    ∃ l : List (Int × Acc F),
      l.Perm (accs W.fm (okOptimized W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix) ∧
      outOf (run (annCtx W w) 60 w annOptimized [] (annArgs W.fm e src cfg ix d)) =
        bif cfg.algo.stored then .throw else
        .ok (replyV (finish W.fm cfg.minScore cfg.maxResults
          (l.map fun p => (p.1, score W.fm e cfg.minScore (W.fm.sqrt (W.fm.ofInt 2)) cfg.algo p.2)))) := by
  have hget (k : Int) := getOrElse_run W w e k _ hs.zero hs.size hs.fuel
  obtain ⟨l, hp, hl⟩ := perm_of_map (hs.order (encM twoV
    (accs W.fm (okOptimized W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix)))
  refine ⟨l, hp, ?_⟩
  have hlw : l.length < w := by rw [hp.length_eq]; exact hw
  have hh : [.map true (encM twoV (accs W.fm (okOptimized W source cfg) e.has (e.get W.fm)
      cfg.topPerCluster ix)), .buf [], .iter ((W.order (encM twoV (accs W.fm
      (okOptimized W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix))).map entryOf)] =
      Hit (.map true (encM twoV (accs W.fm (okOptimized W source cfg) e.has
        (e.get W.fm) cfg.topPerCluster ix))) [] l := by
    rw [hl]; simp [Hit]
  cases h : leI 175200 cfg.maxAgeHours <;> cases src
  all_goals
    first
    | have hE : oldest W cfg = W.firstId (W.now - 3600000 * cfg.maxAgeHours) := by
        simp only [oldest, h, Bool.cond_false]
    | have hE : oldest W cfg = 0 := by simp only [oldest, h, Bool.cond_true]
    run_rw forEach_spec
      (fun c : Int × Option (List (Entry F)) =>
        .tup [.int false c.1, optV (fun l => .seq (l.map entryV)) c.2]) H1
      (addCluster W.fm (okOptimized W source cfg) e.has (e.get W.fm) cfg.topPerCluster) ix ?list ?step []
    case list => simp [tupOf]
    case step =>
      intro c _ m
      obtain ⟨k, o⟩ := c
      cases o with
      | none => krfl
      | some l =>
        simp only [addCluster]
        cases hc : e.has k
        · run_call hc
          krfl
        · run_call hc
          run_call hget k
          run_rw for_spec H1 (addEntry W.fm (okOptimized W source cfg) (e.get W.fm k)) l
            (readLen cfg.topPerCluster l.length) (readLen_le _ _) ?range ?_ m
          · krfl
          case range => rw [← List.length_map (as := l) entryV]; krfl
          · intro i hi m
            have hn := nth_map0 entryV l i hi
            generalize l[i] = x at hn
            run_rw hn
            cases h1 : eqI x.tweet (source.getD 0) <;>
            cases h2 : leI (oldest W cfg) x.tweet <;>
            cases h3 : leI x.tweet (newest W cfg)
            case false.true.true =>
              cases hg : getA x.tweet m
              all_goals
                simp only [addEntry, okOptimized, h1, h2, h3, Bool.not_false, Bool.cond_true]
                simp only [hg, H1_put, Option.getD]
                rw [hE] at h2; rw [hS] at h1
                first
                | run_rw lookupK_none twoV true hg
                  run_rw lookupK_none twoV true hg
                  run_end
                | run_rw lookupK_some twoV true hg
                  run_rw lookupK_some twoV true hg
                  run_end
            all_goals
              simp only [addEntry, okOptimized, h1, h2, h3, Bool.not_false, Bool.not_true,
                Bool.cond_true, Bool.cond_false]
              rw [hE] at h2; rw [hS] at h1
              run_end
    cases cfg with
    | mk maxResults minScore _ _ _ algo _ _ _ =>
    cases algo
    case favL2 => run_end
    case favL2Explore => run_end
    case logCosine => optimized_tail .logCosine W e minScore l hh hlw
    case cosine => optimized_tail .cosine W e minScore l hh hlw
    case noSource => optimized_tail .noSource W e minScore l hh hlw
    case dot => optimized_tail .dot W e minScore l hh hlw

theorem optimized_run (W : World F) (w : Nat) (e : Emb F) (source : Option Int) (cfg : Config F)
    (ix : Index F) (d : Details) (hs : Sane W e w)
    (hw : (accs W.fm (okOptimized W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix).length < w) :
    ∃ l : List (Int × Acc F),
      l.Perm (accs W.fm (okOptimized W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix) ∧
      outOf (run (annCtx W w) 60 w annOptimized [] (annArgs W.fm e source cfg ix d)) =
        bif cfg.algo.stored then .throw else
        .ok (replyV (finish W.fm cfg.minScore cfg.maxResults
          (l.map fun p => (p.1, score W.fm e cfg.minScore (W.fm.sqrt (W.fm.ofInt 2)) cfg.algo p.2)))) :=
  optimized_aux W w e source source rfl cfg ix d hs hw

end ScalaSource
