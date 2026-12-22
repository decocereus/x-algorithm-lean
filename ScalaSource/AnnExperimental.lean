import ScalaSource.AnnOptimized

/-!
The experimental approximate cosine search, from its source.

It keeps one mutable `Scores` object for each post. `Hx m` is that heap: the hash map at
address 0, then one record for each entry of `m`.
-/
namespace ScalaSource
variable {F : Type}

/-! ## The cluster filter -/

/-- Share of a cluster's users with a follow score. `0` if the cluster is unknown. -/
def ratio (fm : FloatModel F) (d : Details) (k : Int) : F :=
  match getA k d with
  | some (some p) => bif ltI 0 p.2 then fm.div (fm.ofInt p.1) (fm.ofInt p.2) else fm.lit 0 1
  | _ => fm.lit 0 1

def detailV (p : Int × Int) : Val F := .obj n%"SimplifiedClusterDetails"
  [(n%"numUsersWithNonZeroFollowScore", .int false p.1),
   (n%"numUsersWithAnyNonZeroScore", .int false p.2)]

theorem lookupK_text (d : Details) (k : Int) :
    lookupK (.text k) (d.map fun c => ((.text c.1 : Val F), optV detailV c.2)) =
      (getA k d).map (optV detailV) := by
  rw [lookupK_eq]
  induction d with
  | nil => rfl
  | cons e m ih =>
    simp only [List.map, Raw.lookupK, keyEq, getA]
    cases eqI e.1 k
    · exact ih
    · rfl

theorem ratio_run (W : World F) (w : Nat) (d : Details) (k : Int) :
    outOf (run (base W) 60 w clusterRatio [] [.text k, detailsV d]) =
      .ok (.flt (ratio W.fm d k)) := by
  have hl := lookupK_text (F := F) d k
  cases hg : getA k d with
  | none =>
    rw [hg] at hl
    simp only [ratio, hg]
    repeat run_rw hl
    krfl
  | some o =>
    rw [hg] at hl
    cases o with
    | none =>
      simp only [ratio, hg]
      repeat run_rw hl
      krfl
    | some p =>
      simp only [ratio, hg]
      repeat run_rw hl
      run_split h <;> krfl

/-- Which clusters the scan reads. It does not test whether the source has the cluster. -/
def useDetails (fm : FloatModel F) (cfg : Config F) (d : Details) (k : Int) : Bool :=
  bif cfg.filterClusters.getD false
  then fm.le (cfg.filterThreshold.getD (fm.lit 0 1)) (ratio fm d k) else true

/-! ## The heap -/

def recV (d n f : F) : HObj F :=
  .rcd [(n%"score", .flt d), (n%"norm", .flt n), (n%"favSquaredL2Norm", .flt f)]
def accH (a : Acc F) : HObj F := recV a.dot a.norm a.fav

/-- Each entry with its address. -/
def items (n : Nat) : List (Int × Acc F) → List (Int × Nat × Acc F)
  | [] => []
  | (k, a) :: m => (k, n, a) :: items (n+1) m

def refs (m : List (Int × Nat × Acc F)) : List (Val F × Val F) := encM (fun p => .ref p.1) m

def Hx (m : List (Int × Acc F)) : Heap F := .map true (refs (items 1 m)) :: m.map fun e => accH e.2

theorem items_forget (n : Nat) (m : List (Int × Acc F)) :
    (items n m).map (fun t => (t.1, t.2.2)) = m := by
  induction m generalizing n with
  | nil => rfl
  | cons e m ih => simp [items, ih]

theorem items_get (n : Nat) (m : List (Int × Acc F)) (k : Int) :
    (getA k (items n m)).map (·.2) = getA k m := by
  induction m generalizing n with
  | nil => rfl
  | cons e m ih =>
    simp only [items, getA]
    cases eqI e.1 k
    · exact ih _
    · rfl

theorem getH_items {n : Nat} {m : List (Int × Acc F)} {t : Int × Nat × Acc F}
    (h : t ∈ items n m) (H : Heap F) (hn : H.length = n) :
    getH t.2.1 (H ++ m.map fun e => accH e.2) = some (accH t.2.2) := by
  have get_at (o : HObj F) (t : Heap F) : ∀ H : Heap F, getH H.length (H ++ o :: t) = some o := by
    intro H; induction H with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction m generalizing n H with
  | nil => cases h
  | cons e m ih =>
    rcases List.mem_cons.1 h with rfl | h
    · subst hn; exact get_at _ _ H
    · have := ih (n := n+1) h (H ++ [accH e.2]) (by simp [hn])
      simpa using this

theorem getA_mem_of {α} {k : Int} {v : α} {m : List (Int × α)} (h : getA k m = some v) :
    (k, v) ∈ m := by
  induction m with
  | nil => cases h
  | cons e m ih =>
    simp only [getA] at h
    cases he : eqI e.1 k
    · rw [he] at h; exact .tail _ (ih h)
    · rw [he] at h
      have := eqI_iff.1 he
      cases h; subst this; exact .head _

theorem getH_setH (o o' : HObj F) : ∀ (j : Nat) (h : Heap F), getH j h = some o' →
    getH j (setH j o h) = some o := by
  intro j; induction j with
  | zero => intro h hh; cases h with
    | nil => cases hh
    | cons => rfl
  | succ j ih => intro h hh; cases h with
    | nil => cases hh
    | cons _ h => exact ih h hh

theorem setH_at (x o : HObj F) (t : Heap F) : ∀ H : Heap F,
    setH H.length x (H ++ o :: t) = H ++ x :: t
  | [] => rfl
  | y :: H => congrArg (y :: ·) (setH_at x o t H)

/-- Writing the record of `k` is an update of `m`. -/
theorem Hx_set {m : List (Int × Acc F)} {k : Int} {j : Nat} {a : Acc F} (b o o' : _)
    (h : getA k (items 1 m) = some (j, a)) :
    Hx (putA k b m) = setH j (accH b) (setH j o (setH j o' (Hx m))) := by
  have twice (o o' : HObj F) : ∀ (j : Nat) (h : Heap F), setH j o (setH j o' h) = setH j o h := by
    intro j; induction j with
    | zero => intro h; cases h <;> rfl
    | succ j ih => intro h; cases h with
      | nil => rfl
      | cons x h => exact congrArg (x :: ·) (ih h)
  rw [twice, twice]
  have key : ∀ (m : List (Int × Acc F)) (n : Nat) (H : Heap F), H.length = n →
      getA k (items n m) = some (j, a) →
      refs (items n (putA k b m)) = refs (items n m) ∧
      H ++ (putA k b m).map (fun e => accH e.2) =
        setH j (accH b) (H ++ m.map fun e => accH e.2) := by
    intro m
    induction m with
    | nil => intro _ _ _ h; cases h
    | cons e m ih =>
      intro n H hn h
      simp only [items, getA, putA] at h ⊢
      cases he : eqI e.1 k
      · rw [he] at h
        obtain ⟨h1, h2⟩ := ih (n+1) (H ++ [accH e.2]) (by simp [hn]) h
        refine ⟨?_, by simpa using h2⟩
        simp only [refs, encM] at h1
        simp [items, refs, encM, h1]
      · rw [he] at h
        injection h with h; injection h with hj ha
        subst hj
        subst hn
        exact ⟨rfl, (setH_at _ _ _ H).symm⟩
  obtain ⟨h1, h2⟩ := key m 1 [.map true (refs (items 1 m))] rfl h
  rw [Hx, h1]; exact h2

/-- A new post gets a new record. -/
theorem Hx_new {m : List (Int × Acc F)} {k : Int} (b : Acc F) (h : getA k m = none) :
    Hx (putA k b m) = .map true (putK (.int true k) (.ref (Hx m).length) (refs (items 1 m))) ::
      ((m.map fun e => accH e.2) ++ [accH b]) := by
  have hk := getA_none.1 h
  have hi : ∀ n, items n (m ++ [(k, b)]) = items n m ++ [(k, n + m.length, b)] := by
    clear h hk
    induction m with
    | nil => intro n; rfl
    | cons e m ih => intro n; simp [items, ih]; omega
  have hr : k ∉ (items 1 m).map (·.1) := by
    have : (items 1 m).map (·.1) = m.map (·.1) := by
      conv => rhs; rw [← items_forget 1 m, List.map_map]
      rfl
    rwa [this]
  have := putK_enc (F := F) (fun p : Nat × Acc F => .ref p.1) (items 1 m) k (1 + m.length, b)
  rw [putA_new hr] at this
  have hlen : (Hx m).length = 1 + m.length := by simp [Hx]; omega
  rw [putA_new hk, Hx, hi, hlen]
  simp only [refs] at *
  rw [this]; simp

theorem Hx_get {m : List (Int × Acc F)} {k : Int} {j : Nat} {a : Acc F}
    (h : getA k (items 1 m) = some (j, a)) : getH j (Hx m) = some (recV a.dot a.norm a.fav) :=
  getH_items (getA_mem_of h) [_] rfl

/-! ## The method -/

/-- This method starts a post with the first product, not with `0.0` plus the product. -/
def addEntryX (fm : FloatModel F) (ok : Int → Bool) (c : F) (m : List (Int × Acc F))
    (x : Entry F) : List (Int × Acc F) :=
  bif ok x.tweet then
    putA x.tweet (match getA x.tweet m with
      | none => ⟨fm.mul x.score c, fm.mul x.score x.score, x.fav⟩
      | some a => ⟨fm.add a.dot (fm.mul x.score c), fm.add a.norm (fm.mul x.score x.score), x.fav⟩) m
  else m

def addClusterX (fm : FloatModel F) (ok : Int → Bool) (use : Int → Bool) (weight : Int → F)
    (top : Int) (m : List (Int × Acc F)) (c : Int × Option (List (Entry F))) : List (Int × Acc F) :=
  match c.2 with
  | none => m
  | some l => bif use c.1 then (l.take (readLen top l.length)).foldl (addEntryX fm ok (weight c.1)) m
    else m

def accsX (fm : FloatModel F) (ok : Int → Bool) (use : Int → Bool) (weight : Int → F) (top : Int)
    (ix : Index F) : List (Int × Acc F) :=
  ix.foldl (addClusterX fm ok use weight top) []

/-- The difference is only the sign of zero in IEEE arithmetic. -/
theorem accsX_eq (fm : FloatModel F) (h0 : ∀ x, fm.add (fm.lit 0 1) x = x) :
    accsX fm = accs fm := by
  funext ok use weight top ix
  have he : addEntryX fm = addEntry fm := by
    funext ok c m x
    unfold addEntryX addEntry
    cases ok x.tweet
    · rfl
    · cases getA x.tweet m <;> simp [h0]
  have hc : addClusterX fm = addCluster fm := by
    funext ok use weight top m c
    unfold addClusterX addCluster
    rw [he]
    cases c.2 <;> rfl
  rw [accsX, accs, hc]

/-- What `Comparators.greatest` keeps, given its order among equal scores. -/
def greatest (fm : FloatModel F) (k : Int) (l : List (Int × F)) : List (Int × F) :=
  (l.mergeSort fun a b => fm.cmp b.2 a.2 != .gt).take k.toNat

theorem greatestOf_spec (c : Ctx F) (k : Int) (l : List (Int × F)) (hc : ∀ vs, (c.ties vs).Perm vs) :
    ∃ l' : List (Int × F), l'.Perm l ∧
      greatestOf c k (l.map fun p => .tup [.int true p.1, .flt p.2]) =
        some ((greatest c.fm k l').map fun p => .tup [.int true p.1, .flt p.2]) := by
  obtain ⟨l', hp, hl⟩ := perm_of_map (hc (l.map fun p => .tup [.int true p.1, .flt p.2]))
  refine ⟨l', hp, ?_⟩
  rw [greatestOf_eq, Raw.greatestOf, hl]
  have : ((l.map fun p : Int × F => (.tup [.int true p.1, .flt p.2] : Val F)).all
      fun v => (scoreOf v).isSome) = true := by simp [scoreOf]
  rw [this, Bool.cond_true, greatest, List.map_take, List.map_mergeSort]
  intros; rfl

/-- One accepted cluster. -/
local macro "experimental_scan" W:ident hget:ident hE:ident hS:ident src:ident cfg:ident e:ident
    l:ident k:ident m:ident : tactic => `(tactic| (
  run_call $hget $k
  run_rw for_spec Hx (addEntryX (World.fm $W) (okOptimized $W $src $cfg) (Emb.get (World.fm $W) $e $k)) $l
    (readLen (Config.topPerCluster $cfg) (List.length $l)) (readLen_le _ _) ?range ?_ $m
  · krfl
  case range => rw [← List.length_map (as := $l) entryV]; krfl
  · intro i hi m
    have hn := nth_map0 entryV $l i hi
    generalize $l[i] = x at hn
    run_rw hn
    cases h2 : leI (oldest $W $cfg) x.tweet
    case false =>
      simp only [addEntryX, okOptimized, h2, Bool.cond_false]
      rw [$hE:ident] at h2
      run_end
    cases h3 : leI x.tweet (newest $W $cfg)
    case false =>
      simp only [addEntryX, okOptimized, h2, h3, Bool.cond_true, Bool.cond_false]
      rw [$hE:ident] at h2
      run_end
    cases h1 : eqI x.tweet (Option.getD $src 0)
    case true =>
      simp only [addEntryX, okOptimized, h1, h2, h3, Bool.not_true, Bool.cond_true, Bool.cond_false]
      rw [$hE:ident] at h2; rw [$hS:ident] at h1
      run_end
    case false =>
      simp only [addEntryX, okOptimized, h1, h2, h3, Bool.not_false, Bool.cond_true]
      rw [$hE:ident] at h2; rw [$hS:ident] at h1
      cases hg : getA x.tweet (items 1 m) with
      | none =>
        have hg' : getA x.tweet m = none := by rw [← items_get 1, hg]; rfl
        simp only [hg', Hx_new _ hg']
        run_rw lookupK_none (fun p : Nat × Acc _ => .ref p.1) true hg
        run_end
      | some p =>
        obtain ⟨j, a⟩ := p
        have hg' : getA x.tweet m = some a := by rw [← items_get 1, hg]; rfl
        simp only [hg']
        have g0 := Hx_get hg
        rw [Hx_set _ (recV ((World.fm $W).add a.dot ((World.fm $W).mul x.score
            (Emb.get (World.fm $W) $e $k))) ((World.fm $W).add a.norm
            ((World.fm $W).mul x.score x.score)) a.fav)
          (recV ((World.fm $W).add a.dot ((World.fm $W).mul x.score
            (Emb.get (World.fm $W) $e $k))) a.norm a.fav) hg]
        have g1 := getH_setH (recV ((World.fm $W).add a.dot ((World.fm $W).mul x.score
            (Emb.get (World.fm $W) $e $k))) a.norm a.fav) _ j _ g0
        have g2 := getH_setH (recV ((World.fm $W).add a.dot ((World.fm $W).mul x.score
            (Emb.get (World.fm $W) $e $k))) ((World.fm $W).add a.norm
            ((World.fm $W).mul x.score x.score)) a.fav) _ j _ g1
        repeat first
          | run_end
          | run_rw lookupK_some (fun p : Nat × Acc _ => .ref p.1) true hg
          | run_call g0
          | run_call g1
          | run_call g2
        done))

/-- Everything after the scan, for one algorithm. -/
local macro "experimental_tail" algo:term:max W:ident e:ident t:ident eng:ident l:ident hl:ident
    hg:ident hM:ident : tactic => `(tactic| (
  run_split hk
  · krfl
  run_rw mapL_spec (fun t : Int × Nat × Acc _ => entryOf (.int true t.1, .ref t.2.1))
    (fun t => .tup [.int true t.1, .flt (score (World.fm $W) $e $t
      (Option.getD $eng ((World.fm $W).sqrt ((World.fm $W).ofInt 2))) $algo t.2.2)]) $l ?list _ ?step
  case list => kexact $hl
  case step =>
    intro t ht
    have g := $hM t ht
    simp only [score]
    cases $eng:ident
    all_goals
      repeat' first
        | run_end
        | run_call g
        | run_split hq
  run_rw filterL_spec (fun p : Int × _ => .tup [.int true p.1, .flt p.2])
    (fun p => (World.fm $W).le $t p.2) (List.map (fun t : Int × Nat × Acc _ =>
      (t.1, score (World.fm $W) $e $t
      (Option.getD $eng ((World.fm $W).sqrt ((World.fm $W).ofInt 2))) $algo t.2.2)) $l) ?list _ ?step
  case list => simp
  case step => intro b h; krfl
  run_rw $hg
  krfl))

set_option maxHeartbeats 2000000 in
theorem experimental_run (W : World F) (w : Nat) (e : Emb F) (source : Option Int) (cfg : Config F)
    (ix : Index F) (d : Details) (hs : Sane W e w) (ht : ∀ vs, (W.ties vs).Perm vs) :
    ∃ l : List (Int × F),
      l.Perm (((accsX W.fm (okOptimized W source cfg) (useDetails W.fm cfg d) (e.get W.fm)
        cfg.topPerCluster ix).map fun p => (p.1, score W.fm e cfg.minScore
          (cfg.engagement.getD (W.fm.sqrt (W.fm.ofInt 2))) cfg.algo p.2)).filter
            fun p => W.fm.le cfg.minScore p.2) ∧
      outOf (run (expCtx W w) 60 w annExperimental [] (annArgs W.fm e source cfg ix d)) =
        bif ltI (min cfg.maxResults 1000) 0 then .throw else
        .ok (replyV (greatest W.fm (min cfg.maxResults 1000) l)) := by
  have hget (k : Int) := getOrElse_run W w e k _ hs.zero hs.size hs.fuel
  obtain ⟨M, hM⟩ : ∃ M, accsX W.fm (okOptimized W source cfg) (useDetails W.fm cfg d) (e.get W.fm)
    cfg.topPerCluster ix = M := ⟨_, rfl⟩
  obtain ⟨l', hp, hl⟩ := perm_of_map (hs.order (refs (items 1 M)))
  obtain ⟨l, hp2, hg2⟩ := greatestOf_spec (expCtx W w) (min cfg.maxResults 1000)
    ((l'.map fun t => (t.1, score W.fm e cfg.minScore
      (cfg.engagement.getD (W.fm.sqrt (W.fm.ofInt 2))) cfg.algo t.2.2)).filter
        fun p => W.fm.le cfg.minScore p.2) ht
  have hl2 : (W.order (refs (items 1 M))).map entryOf =
      l'.map fun t => entryOf (.int true t.1, .ref t.2.1) := by rw [hl]; simp
  refine ⟨l, ?_, ?_⟩
  · refine hp2.trans (List.Perm.filter _ ?_)
    rw [hM, ← items_forget 1 M, List.map_map]
    exact hp.map _
  obtain ⟨src, hS⟩ : ∃ src, source = src := ⟨_, rfl⟩
  rw (occs := .pos [1]) [hS]
  cases h : leI 175200 cfg.maxAgeHours <;> cases src
  all_goals
    first
    | have hE : oldest W cfg = W.firstId (W.now - 3600000 * cfg.maxAgeHours) := by
        simp only [oldest, h, Bool.cond_false]
    | have hE : oldest W cfg = 0 := by simp only [oldest, h, Bool.cond_true]
    run_rw forEach_spec
      (fun c : Int × Option (List (Entry F)) =>
        .tup [.int false c.1, optV (fun l => .seq (l.map entryV)) c.2]) Hx
      (addClusterX W.fm (okOptimized W source cfg) (useDetails W.fm cfg d) (e.get W.fm)
        cfg.topPerCluster) ix ?list ?step []
    case list => simp [tupOf]
    case step =>
      intro c _ m
      obtain ⟨k, o⟩ := c
      cases o with
      | none => krfl
      | some l =>
        have hr := ratio_run W w d k
        rcases hf : cfg.filterClusters with _ | _ | _
        case some.true =>
          cases ht : cfg.filterThreshold
          all_goals
            simp only [addClusterX, useDetails, hf, ht, Option.getD, Bool.cond_true]
            generalize hb : W.fm.le _ (ratio W.fm d k) = b
            cases b
          all_goals
            run_rw hf
            run_call hr
            run_rw ht
            first
            | run_end
            | experimental_scan W hget hE hS source cfg e l k m
        all_goals
          simp only [addClusterX, useDetails, hf, Option.getD, Bool.cond_true, Bool.cond_false]
          run_rw hf
          experimental_scan W hget hE hS source cfg e l k m
    cases cfg with
    | mk maxResults minScore _ _ _ algo eng _ _ =>
    have hM' (t) (ht : t ∈ l') : getH t.2.1 (Hx M) =
        some (recV t.2.2.dot t.2.2.norm t.2.2.fav) := getH_items (hp.mem_iff.1 ht) [_] rfl
    subst hM
    cases algo
    case logCosine => experimental_tail .logCosine W e minScore eng l' hl2 hg2 hM'
    case cosine => experimental_tail .cosine W e minScore eng l' hl2 hg2 hM'
    case favL2 => experimental_tail .favL2 W e minScore eng l' hl2 hg2 hM'
    case favL2Explore => experimental_tail .favL2Explore W e minScore eng l' hl2 hg2 hM'
    case noSource => experimental_tail .noSource W e minScore eng l' hl2 hg2 hM'
    case dot => experimental_tail .dot W e minScore eng l' hl2 hg2 hM'

end ScalaSource
