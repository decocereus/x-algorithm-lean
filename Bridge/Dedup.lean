import Bridge.Quota

/-! `deduplicate`, shared by the duplicate-post and duplicate-repost filters. -/
namespace Bridge
open Src
variable {F : Type}

/-- Move the retrieval sources of post `i` to post `j`. -/
def merge (D : List (Cand F)) (j i : Nat) : List (Cand F) :=
  match D[j]?, D[i]? with
  | .some a, .some c => (D.set i { c with retrieval_sources := [] }).set j
      { a with retrieval_sources := a.retrieval_sources ++ c.retrieval_sources }
  | _, _ => D

/-- Posts, first position of each key, and the flags so far. -/
abbrev Dedup (F : Type) := List (Cand F) × List (Nat × Nat) × List Bool

def dedupStep (key : Cand F → Nat) (t : Dedup F) (i : Nat) : Dedup F :=
  match t.1[i]? with
  | .none => t
  | .some c => match t.2.1.find? (·.1 == key c) with
    | .some e => (merge t.1 e.2 i, t.2.1, t.2.2 ++ [false])
    | .none => (t.1, t.2.1 ++ [(key c, i)], t.2.2 ++ [true])

def firstV (e : Nat × Nat) : Val F × Val F := (u64 e.1, usz e.2)

def dedupEnv (s : Env F) (t : Dedup F) : Env F :=
  [("keep", .list (t.2.2.map .bool)), ("first", .map (t.2.1.map firstV)),
   ("key", .closure s), ("candidates", .list (t.1.map Cand.enc))]

theorem lookup_first (fm : FloatModel F) (M : List (Nat × Nat)) (k : Nat) :
    lookupKey fm (u64 k) (M.map firstV) = (M.find? (·.1 == k)).map fun e => usz e.2 := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [List.map_cons, firstV, lookupKey, eqTrue_u64, List.find?_cons]
    cases e.1 == k
    · simpa using ih
    · rfl

theorem write_sources (c : Cand F) (rs : List (Source F)) :
    setAssoc "retrieval_sources" (.list (rs.map Source.enc)) c.fields =
      .some ({ c with retrieval_sources := rs } : Cand F).fields := by
  simp [Cand.fields, setAssoc]

/-- `writeP` into the sources of an encoded post. -/
theorem writeP_sources (fm : FloatModel F) (c : Cand F) (rs : List (Source F)) :
    writeP fm (.list (rs.map Source.enc)) [.fld "retrieval_sources"] c.enc =
      .some ({ c with retrieval_sources := rs } : Cand F).enc := by
  have h := write_sources c rs
  have h2 : assoc "retrieval_sources" c.fields = .some (.list (c.retrieval_sources.map Source.enc)) := by
    simp [Cand.fields, rust]
  simp only [Cand.enc, writeP, h2, Option.bind_some, h, Option.map_some]
theorem readP_sources (fm : FloatModel F) (c : Cand F) :
    readP fm [.fld "retrieval_sources"] c.enc =
      .some (.list (c.retrieval_sources.map Source.enc)) := by
  simp [Cand.enc, readP, Cand.fields, rust]

@[rust] theorem isRef_cand (c : Cand F) : isRef c.enc = false := rfl

@[rust] theorem split_usz (fm : FloatModel F) (l n : Nat) (p : List (Proj F)) (vs : List (Val F))
    (s : Env F) : MM.splitAtMut fm (.some (l, p)) (.list vs) [.val (usz n)] s =
      if n ≤ vs.length then .ok (.list vs, .tup [.ref l (addProj p (.slice 0 n)),
        .ref l (addProj p (.slice n vs.length))]) s else .panic := by
  simp [MM.splitAtMut, usz]

def dedupFn (fm : FloatModel F) := callFn (pctx fm) "Self" deduplicate

/-- What one iteration needs: earlier positions only, all in range. -/
def DedupInv (n : Nat) (t : Dedup F) (l : List Nat) : Prop :=
  t.1.length = n ∧ l.Pairwise (· < ·) ∧ (∀ i ∈ l, i < n) ∧ ∀ e ∈ t.2.1, ∀ i ∈ l, e.2 < i

theorem merge_length (D : List (Cand F)) (j i : Nat) : (merge D j i).length = D.length := by
  unfold merge; split <;> simp

theorem dedup_inv (key : Cand F → Nat) (n : Nat) (t : Dedup F) (i : Nat) (l : List Nat)
    (h : DedupInv n t (i :: l)) : DedupInv n (dedupStep key t i) l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [List.pairwise_cons] at h2
  have h3' := fun k hk => h3 k (List.mem_cons_of_mem _ hk)
  have h4' := fun e he k hk => h4 e he k (List.mem_cons_of_mem _ hk)
  unfold dedupStep
  split
  · exact ⟨h1, h2.2, h3', h4'⟩
  · split
    · exact ⟨by rw [merge_length]; exact h1, h2.2, h3', h4'⟩
    · refine ⟨h1, h2.2, h3', fun e he k hk => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact h4' e he k hk
      · rw [List.mem_singleton.mp he]; exact h2.1 k hk

theorem dedup_flags (key : Cand F → Nat) (l : List Nat) (t : Dedup F) (n : Nat)
    (h : DedupInv n t l) : (l.foldl (dedupStep key) t).1.length = n ∧
      (l.foldl (dedupStep key) t).2.2.length = t.2.2.length + l.length := by
  induction l generalizing t with
  | nil => exact ⟨h.1, rfl⟩
  | cons i l ih =>
    have ⟨h1, h2⟩ := ih _ (dedup_inv key n t i l h)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, List.length_cons]
    have hi : i < t.1.length := h.1 ▸ h.2.2.1 i (by simp)
    have : (dedupStep key t i).2.2.length = t.2.2.length + 1 := by
      simp only [dedupStep, List.getElem?_eq_getElem hi]
      split <;> simp
    omega

/-- The last statement: `partition` with one flag read per post. -/
def restEnv (s : Env F) (t : Dedup F) (bs : List Bool) : Env F :=
  ("keep", .list (bs.map .bool)) :: dedupEnv s t

theorem dedup_eq (fm : FloatModel F) (key : Cand F → Nat) (f : Fun F) (s : Env F)
    (h : ∀ c, f [c.enc] s = .ok (u64 (key c)) s) (cs : List (Cand F)) (b : Bool) :
    dedupFn fm [.val (.list (cs.map Cand.enc)), .fn b f] s =
      let t := (List.range cs.length).foldl (dedupStep key) (cs, [], [])
      .ok (.struct "FilterResult"
        [("kept", .list (((t.1.zip t.2.2).filter (·.2)).map fun x => x.1.enc)),
         ("removed", .list (((t.1.zip t.2.2).filter (!·.2)).map fun x => x.1.enc))]) s := by
  have hr : ∀ n : Nat, (List.range' 0 n).map (fun i => Val.int .usize (i : Nat)) =
      (List.range n).map (usz (F := F)) := fun n => by rw [List.range_eq_range']; rfl
  simp [dedupFn, rust, deduplicate]
  simp only [show (usz cs.length : Val F) = .int .usize (cs.length : Int) from rfl]
  simp [rust]
  rw [show [("keep", .list []), ("first", .map []), ("key", .closure s),
      ("candidates", .list (cs.map Cand.enc))] = dedupEnv s (cs, [], []) from rfl,
    forLoop_inv (st := dedupEnv s) (step := dedupStep key) (Inv := DedupInv cs.length)]
  · rw [show List.range' 0 cs.length = List.range cs.length from List.range_eq_range'.symm]
    have hl := (dedup_flags key (List.range cs.length) (cs, [], []) cs.length
      ⟨rfl, List.pairwise_lt_range, fun i hi => List.mem_range.mp hi, by simp⟩)
    generalize (List.range cs.length).foldl (dedupStep key) (cs, [], []) = t at hl ⊢
    have hl : t.2.2.length = t.1.length := by rw [hl.1, hl.2]; simp
    simp [rust, dedupEnv]
    rw [show [("keep", .list (t.2.2.map .bool)), ("keep", .list (t.2.2.map .bool)),
        ("first", .map (t.2.1.map firstV)), ("key", .closure s),
        ("candidates", .list (t.1.map Cand.enc))] = restEnv s t t.2.2 from rfl,
      partition_state fm _ _ false _ (restEnv s t []) _ _ (by simp [Cand.enc, isRef])
        (splitF_flags _ (restEnv s t) t.2.2 t.1 ?_ hl)]
    · simp [rust, restEnv, dedupEnv]
    · intro c b bs
      simp [rust, restEnv, dedupEnv]
  · intro t i l hi
    refine ⟨?_, dedup_inv key _ t i l hi⟩
    obtain ⟨h1, h2, h3, h4⟩ := hi
    obtain ⟨D, M, K⟩ := t
    have hi := h3 i (by simp)
    simp only at h1 h4
    have hd : i < D.length := h1 ▸ hi
    have hc := List.getElem?_eq_getElem hd
    have hk : keysOk fm (M.map ((fun x => x.1) ∘ firstV)) (u64 (key D[i])) = true := by
      have := keysOk_u64 fm (M.map (·.1)) (key D[i])
      rwa [List.map_map] at this
    have hl := lookup_first fm M (key D[i])
    simp only [dedupStep, hc]
    cases hf : M.find? (·.1 == key D[i]) with
    | none =>
      rw [hf, Option.map_none] at hl
      simp [rust, dedupEnv, hc, h, hk, hl, firstV]
    | some e =>
      rw [hf, Option.map_some] at hl
      have he := h4 e (List.mem_of_find?_eq_some hf) i (by simp)
      have hj : e.2 < D.length := Nat.lt_trans he hd
      have hj' := List.getElem?_eq_getElem hj
      have hp : 0 < D.length - i := by omega
      have w0 := fun c : Cand F => writeP_sources fm c []
      have w1 := fun (c : Cand F) as bs => writeP_sources fm c (as ++ bs)
      simp only [List.map_nil, List.map_append] at w0 w1
      simp [rust, dedupEnv, h, hk, hl, hj, he, hd, Nat.le_of_lt hd, hp, merge,
        readP_sources, w0, w1, Nat.ne_of_gt he]
  · exact List.range_eq_range' ▸
      ⟨rfl, List.pairwise_lt_range, fun i hi => List.mem_range.mp hi, by simp⟩

/-! ### Which posts stay -/

def strip (c : Cand F) : Cand F := { c with retrieval_sources := [] }

/-- True at the first occurrence of each key outside `seen`. -/
def firstFlags (seen : List Nat) : List Nat → List Bool
  | [] => []
  | k :: ks => (!seen.contains k) :: firstFlags (if seen.contains k then seen else seen ++ [k]) ks

theorem merge_strip (D : List (Cand F)) (j i : Nat) : (merge D j i).map strip = D.map strip := by
  unfold merge
  split
  · next a c ha hc =>
    refine List.ext_getElem? fun k => ?_
    simp only [List.getElem?_map, List.getElem?_set, List.length_set]
    have hi := (List.getElem?_eq_some_iff.mp hc)
    have hj := (List.getElem?_eq_some_iff.mp ha)
    by_cases h1 : j = k
    · subst h1; obtain ⟨hj, rfl⟩ := hj; simp [hj, strip]
    · by_cases h2 : i = k
      · subst h2; obtain ⟨hi, rfl⟩ := hi; simp [h1, hi, strip]
      · simp [h1, h2]
  · rfl

theorem dedup_fold (key : Cand F → Nat) (hkey : ∀ c, key (strip c) = key c) (cs : List (Cand F))
    (m i : Nat) (t : Dedup F) (hm : i + m = cs.length) (ht : t.1.map strip = cs.map strip) :
    let r := (List.range' i m).foldl (dedupStep key) t
    r.1.map strip = cs.map strip ∧
      r.2.2 = t.2.2 ++ firstFlags (t.2.1.map (·.1)) ((cs.map key).drop i) := by
  have hks : ∀ D : List (Cand F), D.map key = (D.map strip).map key := by
    intro D; rw [List.map_map]; exact List.map_congr_left fun c _ => (hkey c).symm
  induction m generalizing i t with
  | zero => simp [ht, show (cs.map key).drop i = [] by simp; omega, firstFlags]
  | succ m ih =>
    have hi : i < cs.length := by omega
    have hk : t.1.map key = cs.map key := by rw [hks, ht, ← hks]
    have hl : t.1.length = cs.length := by simpa using congrArg List.length ht
    have hc := List.getElem?_eq_getElem (hl ▸ hi : i < t.1.length)
    have hd : (cs.map key).drop i = key t.1[i] :: (cs.map key).drop (i + 1) := by
      rw [← hk, List.drop_eq_getElem_cons (by simpa [hl] using hi), List.getElem_map]
    rw [List.range'_succ, List.foldl_cons, hd, firstFlags]
    have hf : (t.2.1.map (·.1)).contains (key t.1[i]) =
        (t.2.1.find? (·.1 == key t.1[i])).isSome := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.find?_isSome, List.mem_map]
      simp
    rw [hf]
    cases he : t.2.1.find? (·.1 == key t.1[i]) with
    | none =>
      have hs : dedupStep key t i = (t.1, t.2.1 ++ [(key t.1[i], i)], t.2.2 ++ [true]) := by
        simp only [dedupStep, hc, he]
      have := ih (i + 1) (dedupStep key t i) (by omega) (by rw [hs]; exact ht)
      simpa [hs] using this
    | some e =>
      have hs : dedupStep key t i = (merge t.1 e.2 i, t.2.1, t.2.2 ++ [false]) := by
        simp only [dedupStep, hc, he]
      have := ih (i + 1) (dedupStep key t i) (by omega) (by rw [hs, merge_strip]; exact ht)
      simpa [hs] using this

theorem flags_firstOnly (f : Cand F → ForYou.Item) (key : Cand F → Nat) (key' : ForYou.Item → Nat)
    (hf : ∀ c, key' (f c) = key c) (cs : List (Cand F)) (seen seen' : List Nat)
    (hs : ∀ k, k ∈ seen ↔ k ∈ seen') :
    ((cs.zip (firstFlags seen (cs.map key))).filter (·.2)).map (fun x => f x.1) =
      ForYou.firstOnly key' seen' (cs.map f) := by
  induction cs generalizing seen seen' with
  | nil => rfl
  | cons c cs ih =>
    have h : seen.contains (key c) = seen'.contains (key c) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact hs _
    simp only [List.map_cons, firstFlags, List.zip_cons_cons, ForYou.firstOnly, hf, h]
    cases seen'.contains (key c) with
    | true => simpa using ih seen seen' hs
    | false =>
      have := ih (seen ++ [key c]) (key c :: seen') fun k => by
        simp [hs, or_comm]
      simpa using this

/-- The kept posts are `ForYou.firstOnly`: the first post of each key. `f` reads
anything except the retrieval sources, which move from the removed posts to the kept. -/
theorem dedup_first (key : Cand F → Nat) (hkey : ∀ c, key (strip c) = key c)
    (f : Cand F → ForYou.Item) (hs : ∀ c, f (strip c) = f c) (key' : ForYou.Item → Nat)
    (hf : ∀ c, key' (f c) = key c) (cs : List (Cand F)) :
    let t := (List.range cs.length).foldl (dedupStep key) (cs, [], [])
    ((t.1.zip t.2.2).filter (·.2)).map (fun x => f x.1) =
      ForYou.firstOnly key' [] (cs.map f) := by
  have h := dedup_fold key hkey cs cs.length 0 (cs, [], []) (by omega) rfl
  rw [← List.range_eq_range'] at h
  simp only [List.map_nil, List.nil_append, List.drop_zero] at h ⊢
  generalize (List.range cs.length).foldl (dedupStep key) (cs, [], []) = t at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hz : ∀ (xs : List (Cand F)) (bs : List Bool),
      ((xs.zip bs).filter (·.2)).map (fun x => f x.1) =
        (((xs.map strip).zip bs).filter (·.2)).map (fun x => f x.1) := by
    intro xs bs
    induction xs generalizing bs with
    | nil => rfl
    | cons x xs ih => cases bs with
      | nil => rfl
      | cons b bs => cases b <;> simp [ih, hs]
  rw [hz, h1, ← hz, h2]
  exact flags_firstOnly f key key' hf cs [] [] fun _ => Iff.rfl

/-! ### The two filters -/

def dedupResult (key : Cand F → Nat) (cs : List (Cand F)) : Val F :=
  let t := (List.range cs.length).foldl (dedupStep key) (cs, [], [])
  .struct "FilterResult"
    [("kept", .list (((t.1.zip t.2.2).filter (·.2)).map fun x => x.1.enc)),
     ("removed", .list (((t.1.zip t.2.2).filter (!·.2)).map fun x => x.1.enc))]

def originalId (c : Cand F) : Nat := c.retweeted_tweet_id.getD c.tweet_id

theorem dropDuplicates_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm [("deduplicate", dedupFn fm)]) dropDuplicatesFilter q cs =
      .some (dedupResult (·.tweet_id) cs) := by
  simp [runFilter, rust, dropDuplicatesFilter]
  rw [dedup_eq fm (·.tweet_id)]
  · simp [rust, dedupResult]
  · intro c; simp [rust]

theorem retweetDedup_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm [("deduplicate", dedupFn fm)]) retweetDedupFilter q cs =
      .some (dedupResult originalId cs) := by
  simp [runFilter, rust, retweetDedupFilter]
  rw [dedup_eq fm originalId]
  · simp [rust, dedupResult]
  · intro c; cases h : c.retweeted_tweet_id <;> simp [rust, originalId, h]

end Bridge
