import ScalaSource.Cosine

/-!
The approximate cosine search, from the source of the three `apply` methods.

`accs` is the plain description of what the scan leaves for each post. The theorems say
that each published method returns a filtered, sorted and truncated list of scores
computed from `accs`.
-/
namespace ScalaSource
variable {F : Type}

/-- What a scan keeps for one post: dot product, squared norm, last stored norm. -/
structure Acc (F : Type) where
  dot : F
  norm : F
  fav : F

/-- Earliest and latest allowed post id. -/
def oldest (W : World F) (cfg : Config F) : Int :=
  bif leI 175200 cfg.maxAgeHours then 0 else W.firstId (W.now - 3600000 * cfg.maxAgeHours)
def newest (W : World F) (cfg : Config F) : Int :=
  W.firstId (W.now - 3600000 * cfg.minAgeHours)

/-- One entry of a cluster's list with source score `c`. -/
def addEntry (fm : FloatModel F) (ok : Int → Bool) (c : F) (m : List (Int × Acc F))
    (x : Entry F) : List (Int × Acc F) :=
  bif ok x.tweet then
    let a := (getA x.tweet m).getD ⟨fm.lit 0 1, fm.lit 0 1, fm.lit 0 1⟩
    putA x.tweet ⟨fm.add a.dot (fm.mul x.score c), fm.add a.norm (fm.mul x.score x.score), x.fav⟩ m
  else m

/-- How many entries of a list the scan reads. -/
def readLen (top : Int) (n : Nat) : Nat := (min (n : Int) top - 0).toNat

/-- One cluster. `use c` says whether the scan reads cluster `c`. -/
def addCluster (fm : FloatModel F) (ok : Int → Bool) (use : Int → Bool) (weight : Int → F)
    (top : Int) (m : List (Int × Acc F)) (c : Int × Option (List (Entry F))) : List (Int × Acc F) :=
  match c.2 with
  | none => m
  | some l => bif use c.1 then (l.take (readLen top l.length)).foldl (addEntry fm ok (weight c.1)) m
    else m

def accs (fm : FloatModel F) (ok : Int → Bool) (use : Int → Bool) (weight : Int → F) (top : Int)
    (ix : Index F) : List (Int × Acc F) :=
  ix.foldl (addCluster fm ok use weight top) []

/-- The six scoring rules of the original method. `w` is the exploration threshold. -/
def score (fm : FloatModel F) (e : Emb F) (minScore w : F) : Algo → Acc F → F
  | .logCosine, a => fm.div (fm.div a.dot (e.log fm)) (fm.log (fm.add (fm.ofInt 1) a.norm))
  | .cosine, a => fm.div (fm.div a.dot (e.l2 fm)) (fm.sqrt a.norm)
  | .favL2, a => fm.div (fm.div a.dot (e.l2 fm)) (fm.sqrt (fm.max a.norm a.fav))
  | .favL2Explore, a =>
    bif (bif fm.lt minScore (fm.div (fm.div a.dot (e.l2 fm)) (fm.sqrt a.norm)) then
        fm.lt (fm.div (fm.div (fm.div a.dot (e.l2 fm)) (fm.sqrt a.norm)) w)
          (fm.div (fm.div a.dot (e.l2 fm)) (fm.sqrt (fm.max a.norm a.fav))) else false)
    then fm.div (fm.div a.dot (e.l2 fm)) (fm.sqrt a.norm)
    else fm.div (fm.div a.dot (e.l2 fm)) (fm.sqrt (fm.max a.norm a.fav))
  | .noSource, a => fm.div a.dot (fm.sqrt a.norm)
  | .dot, a => a.dot

/-- Filter by score, sort by `-score` with a stable sort, keep the first ones. -/
def finish (fm : FloatModel F) (minScore : F) (maxResults : Int) (l : List (Int × F)) :
    List (Int × F) :=
  ((l.filter fun p => fm.le minScore p.2).mergeSort
    fun a b => fm.cmp (fm.neg a.2) (fm.neg b.2) != .gt).take (min maxResults 1000).toNat

theorem addEntry_nodup {fm : FloatModel F} {ok c} {m : List (Int × Acc F)} {x}
    (h : (m.map (·.1)).Nodup) : ((addEntry fm ok c m x).map (·.1)).Nodup := by
  unfold addEntry; cases ok x.tweet
  · exact h
  · exact putA_nodup h

theorem accs_nodup (fm : FloatModel F) (ok use weight top) (ix : Index F) :
    ((accs fm ok use weight top ix).map (·.1)).Nodup := by
  have inner (c : F) (l : List (Entry F)) : ∀ m : List (Int × Acc F), (m.map (·.1)).Nodup →
      ((l.foldl (addEntry fm ok c) m).map (·.1)).Nodup := by
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih => exact fun m h => ih _ (addEntry_nodup h)
  have outer : ∀ m : List (Int × Acc F), (m.map (·.1)).Nodup →
      ((ix.foldl (addCluster fm ok use weight top) m).map (·.1)).Nodup := by
    induction ix with
    | nil => exact fun _ h => h
    | cons c ix ih =>
      refine fun m h => ih _ ?_
      unfold addCluster
      split
      · exact h
      · cases use c.1
        · exact h
        · exact inner _ _ m h
  exact outer [] (by simp)

/-! ## Shared steps -/

/-- The loop `for (i <- 0 until n)` over a prefix of `l`. -/
theorem for_spec {α σ} {f : Ap F} (H : σ → Heap F) (step : σ → α → σ) (l : List α) (n : Nat)
    (hn : n ≤ l.length) {L} (hL : L = (List.range n).map fun (i : Nat) => .int false (0 + i))
    (hf : ∀ (i : Nat) (hi : i < l.length) (s : σ),
      f [.int false (0 + i)] (H s) = .ok .unit (H (step s l[i]))) (s : σ) :
    forEach f L (H s) =
      .ok .unit (H ((l.take n).foldl step s)) := by
  have key : (List.range n).foldl (fun s i => if h : i < l.length then step s l[i] else s) s =
      (l.take n).foldl step s := by
    clear hf hL
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.take_add_one,
        List.getElem?_eq_getElem (show n < l.length by omega), List.foldl_append]
      simp [show n < l.length by omega]
  rw [← key]
  refine forEach_spec _ H _ _ hL (fun i hi s => ?_) s
  have hi : i < l.length := by simp at hi; omega
  simp only [hi, dite_true]
  exact hf i hi s

theorem readLen_le (top : Int) (n : Nat) : readLen top n ≤ n := by unfold readLen; omega

def ownId (source : Option Int) (k : Int) : Bool :=
  match source with
  | some t => eqI t k
  | none => false

/-- The original method skips the source post. -/
def okOriginal (W : World F) (source : Option Int) (cfg : Config F) (k : Int) : Bool :=
  bif (bif !ownId source k then leI (oldest W cfg) k else false) then leI k (newest W cfg) else false

/-- The three maps of the original method. -/
def H3 (m : List (Int × Acc F)) : Heap F :=
  [.map false (encM (fun a => .flt a.dot) m), .map false (encM (fun a => .flt a.norm) m),
   .map false (encM (fun a => .flt a.fav) m)]

theorem H3_put (k : Int) (v : Acc F) (m : List (Int × Acc F)) : H3 (putA k v m) =
    [.map false (putK (.int true k) (.flt v.dot) (encM (fun a => .flt a.dot) m)),
     .map false (putK (.int true k) (.flt v.norm) (encM (fun a => .flt a.norm) m)),
     .map false (putK (.int true k) (.flt v.fav) (encM (fun a => .flt a.fav) m))] := by
  simp only [H3, ← putK_enc]

structure Sane (W : World F) (e : Emb F) (w : Nat) : Prop where
  /-- `0.0 >= 0.0` -/
  zero : W.fm.le (W.fm.lit 0 1) (W.fm.lit 0 1) = true
  /-- An iteration order only reorders. -/
  order : ∀ es, (W.order es).Perm es
  size : e.sorted.length < 2^31
  fuel : e.sorted.length < w


/-! ## The original method -/


theorem original_run (W : World F) (w : Nat) (e : Emb F) (source : Option Int) (cfg : Config F)
    (ix : Index F) (d : Details) (hs : Sane W e w) :
    ∃ l : List (Int × Acc F),
      l.Perm (accs W.fm (okOriginal W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix) ∧
      outOf (run (annCtx W w) 60 w annOriginal [] (annArgs W.fm e source cfg ix d)) =
        .ok (replyV (finish W.fm cfg.minScore cfg.maxResults
          (l.map fun p => (p.1, score W.fm e cfg.minScore (W.fm.sqrt (W.fm.ofInt 2)) cfg.algo p.2)))) := by
  have hget (k : Int) := getOrElse_run W w e k _ hs.zero hs.size hs.fuel
  have hnd := accs_nodup W.fm (okOriginal W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix
  obtain ⟨l, hp, hl⟩ := perm_of_map (hs.order (encM (fun a => .flt a.dot)
    (accs W.fm (okOriginal W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix)))
  refine ⟨l, hp, ?_⟩
  have hln : (l.map (·.1)).Nodup := (hp.map _).nodup_iff.2 hnd
  have hmem {b} (hb : b ∈ l) := getA_mem hnd (hp.mem_iff.1 hb)
  cases h : leI 175200 cfg.maxAgeHours
  all_goals
    first
    | have hE : oldest W cfg = W.firstId (W.now - 3600000 * cfg.maxAgeHours) := by
        simp only [oldest, h, Bool.cond_false]
    | have hE : oldest W cfg = 0 := by simp only [oldest, h, Bool.cond_true]
    run_rw forEach_spec
      (fun c : Int × Option (List (Entry F)) =>
        .tup [.int false c.1, optV (fun l => .seq (l.map entryV)) c.2]) H3
      (addCluster W.fm (okOriginal W source cfg) e.has (e.get W.fm) cfg.topPerCluster) ix ?list ?step []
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
          run_rw for_spec H3 (addEntry W.fm (okOriginal W source cfg) (e.get W.fm k)) l
            (readLen cfg.topPerCluster l.length) (readLen_le _ _) ?range ?_ m
          · krfl
          case range => rw [← List.length_map (as := l) entryV]; krfl
          · intro i hi m
            have hn := nth_map0 entryV l i hi
            generalize l[i] = x at hn
            run_rw hn
            cases h1 : ownId source x.tweet <;>
            cases h2 : leI (oldest W cfg) x.tweet <;>
            cases h3 : leI x.tweet (newest W cfg)
            case false.true.true =>
              cases hg : getA x.tweet m
              all_goals
                simp only [addEntry, okOriginal, h1, h2, h3, hg, H3_put, Bool.not_false,
                  Bool.cond_true, Option.getD]
                rw [hE] at h2
                cases source
                all_goals
                  first
                  | run_rw lookupK_none (fun a : Acc F => .flt a.dot) true hg
                    run_rw lookupK_none (fun a : Acc F => .flt a.norm) true hg
                    run_end
                  | run_rw lookupK_some (fun a : Acc F => .flt a.dot) true hg
                    run_rw lookupK_some (fun a : Acc F => .flt a.norm) true hg
                    run_end
            all_goals
              simp only [addEntry, okOriginal, h1, h2, h3, Bool.not_false, Bool.not_true,
                Bool.cond_true, Bool.cond_false]
              rw [hE] at h2
              cases source
              all_goals first | run_end | cases h1
    run_rw mapL_spec (fun p : Int × Acc F => .tup [.int true p.1, .flt p.2.dot])
      (fun p : Int × Acc F => .tup [.int true p.1, .flt
        (score W.fm e cfg.minScore (W.fm.sqrt (W.fm.ofInt 2)) cfg.algo p.2)]) l ?list _ ?step
    case list =>
      refine (congrArg (List.map tupOf) hl).trans ?_
      simp [tupOf]
    case step =>
      intro b hb
      have hg := hmem hb
      cases cfg with
      | mk _ minScore _ _ _ algo _ _ _ =>
      cases algo
      all_goals
        simp only [score]
        repeat' first
          | run_end
          | run_rw lookupK_some (fun a : Acc F => .flt a.norm) true hg
          | run_rw lookupK_some (fun a : Acc F => .flt a.fav) true hg
          | run_split ht
    · run_rw pairsOf_enc Val.flt (l.map fun p => (p.1, score W.fm e cfg.minScore
        (W.fm.sqrt (W.fm.ofInt 2)) cfg.algo p.2)) ?list
      case list => simp
      run_rw filterL_spec (fun p : Int × F => .tup [.int true p.1, .flt p.2])
        (fun p => W.fm.le cfg.minScore p.2) (l.map fun p => (p.1, score W.fm e cfg.minScore
        (W.fm.sqrt (W.fm.ofInt 2)) cfg.algo p.2)) ?list _ ?step
      case list =>
        rw [buildMap_enc _ _ (by rw [List.map_map]; exact hln)]
        simp [encM, tupOf]
      case step => intro b h; krfl
      run_rw mapL_spec (fun p : Int × F => .tup [.int true p.1, .flt p.2])
        (fun p => .flt (W.fm.neg p.2)) (List.filter (fun p => W.fm.le cfg.minScore p.2)
        (l.map fun p => (p.1, score W.fm e cfg.minScore
        (W.fm.sqrt (W.fm.ofInt 2)) cfg.algo p.2))) rfl _ ?step
      case step => intro b _; krfl
      run_rw sortKeyed_spec W.fm (fun p : Int × F => W.fm.neg p.2)
        (fun p => .tup [.int true p.1, .flt p.2]) (List.filter (fun p => W.fm.le cfg.minScore p.2)
        (l.map fun p => (p.1, score W.fm e cfg.minScore
        (W.fm.sqrt (W.fm.ofInt 2)) cfg.algo p.2)))
      rw [finish, replyV, List.map_take]
      krfl

end ScalaSource
