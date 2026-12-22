import ReplyProof.Fetch

/-!
`FollowingRepliedUsersHydrator::hydrate` and its helper `build_reply_author_map`, run from their texts.
-/
namespace ReplyProof
open Bridge (Rs)

/-! ## The map -/

/-- One round of the first loop: a reply of an excluded author is skipped. -/
def addReply (excluded : List Int) (m : List (Int × List Int)) (r : Reply) : List (Int × List Int) :=
  if excluded.contains r.author then m else store r.target (((lookup r.target m).getD []) ++ [r.author]) m

def tidy (m : List (Int × List Int)) : List (Int × List Int) := m.map fun (k, as) => (k, dedup (sortInts as))

def mapV (m : List (Int × List Int)) : List (Int × Val) := m.map fun (k, as) => (k, ints as)

theorem lookup_mapV (k : Int) (m : List (Int × List Int)) : lookup k (mapV m) = (lookup k m).map ints := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    obtain ⟨l, as⟩ := a
    simp only [mapV, List.map_cons, lookup] at ih ⊢
    split
    · rfl
    · exact ih

theorem store_mapV (k : Int) (as : List Int) (m : List (Int × List Int)) : store k (ints as) (mapV m) = mapV (store k as m) := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    obtain ⟨l, bs⟩ := a
    simp only [mapV, List.map_cons, store] at ih ⊢
    split
    · rfl
    · simp only [ih, List.map_cons]

/-- A `for` loop over a list. `st` says what the variables are for a state of the loop. -/
theorem for_run {γ σ : Type} (W : World) (p it b : Rs) (cs : List γ) (k : γ → Val) (st : σ → St) (step : σ → γ → σ) (x : σ)
    (h : eval W it (st x) = .ok (.list (cs.map k)) (st x))
    (one : ∀ x c, let r := inBlock (do bindTo p (k c); let _ ← eval W b; pure ()) (st x)
      r = .ok () (st (step x c)) ∨ r = .cont (st (step x c))) :
    eval W (.forE p it b) (st x) = .ok .unit (st (cs.foldl step x)) := by
  rw [eval_for]
  simp only [bind_run, h]
  suffices ∀ (cs : List γ) x, loop (fun v => do bindTo p v; let _ ← eval W b; pure ()) (cs.map k) (st x) = .ok () (st (cs.foldl step x)) by
    rw [this]; rfl
  intro cs
  induction cs with
  | nil => intro x; rfl
  | cons c cs ih =>
    intro x
    simp only [List.map_cons, loop, List.foldl_cons]
    rcases one x c with e | e <;> simp only [e, ih]

/-- `for x in m.values_mut()`: every value changes on its own. -/
theorem values_run (x : String) (b : M Unit) (f : List Int → List Int) (s : St)
    (one : ∀ as, inBlock (do push [(x, ints as)]; b; get x) s = .ok (ints (f as)) s) (m : List (Int × List Int)) :
    loopValues x b (mapV m) s = .ok (mapV (m.map fun (k, as) => (k, f as))) s := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    simp only [mapV, List.map_cons] at ih ⊢
    simp only [loopValues, bind_run, one, ih, pure_run]

theorem push_slot (o : Option (List Int)) (n : Int) :
    change "push" ((o.map ints).getD (.list [])) [.int n] = some (ints (o.getD [] ++ [n])) := by
  cases o <;> simp [ints, c_push]

theorem build_run (rs : List Reply) (excluded : List Int) :
    run {} Src.buildReplyAuthorMap [.list (rs.map Reply.val), ints excluded] none =
      .gave (.map (mapV (tidy (rs.foldl (addReply excluded) [])))) none := by
  let env : Env := [("excluded_author_ids", ints excluded), ("replies", .list (rs.map Reply.val))]
  have start : run {} Src.buildReplyAuthorMap [.list (rs.map Reply.val), ints excluded] none =
      match inBlock (seq {} (body Src.buildReplyAuthorMap)) ⟨env, 0, none⟩ with
      | .ok v s | .ret v s => .gave v s.cell | .panic s => .panicked s.cell | .never s => .never s.cell | _ => .stuck := rfl
  rw [start]
  unfold inBlock
  simp only [body, Src.buildReplyAuthorMap]
  rw [seq_step (v := .unit) (s' := ⟨("map", .map (mapV [])) :: env, 0, none⟩) (by crunch []; rfl)]
  rw [seq_step (v := .unit) (s' := ⟨("map", .map (mapV (rs.foldl (addReply excluded) []))) :: env, 0, none⟩)]
  rotate_left
  · refine for_run {} _ _ _ rs Reply.val (fun m => ⟨("map", .map (mapV m)) :: env, 0, none⟩) (addReply excluded) [] (by crunch [env]) ?_
    intro m r
    by_cases h : excluded.contains r.author = true
    · right
      crunch [env, Reply.val, as_ints, ints, h, addReply]
    · left
      crunch [env, Reply.val, as_ints, ints, h, addReply, lookup_mapV, push_slot]
      rw [← store_mapV]; rfl
  rw [seq_step (v := .unit) (s' := ⟨("map", .map (mapV (tidy (rs.foldl (addReply excluded) [])))) :: env, 0, none⟩)]
  · crunch []
  · rw [eval_for]
    simp only [bind_run, eval_method, changes, String.reduceEq, decide_false, or_false, Bool.false_eq_true, ite_false, ite_true, place_var, pure_run,
      get, lookup]
    rw [values_run "authors" _ (fun as => dedup (sortInts as)) _ (fun as => by crunch [as_ints, ints])]
    crunch [env]
    rfl

/-! ## What is in it -/

theorem lookup_store {β : Type} (k l : Int) (v : β) (m : List (Int × β)) : lookup k (store l v m) = if k = l then some v else lookup k m := by
  induction m with
  | nil => simp only [store, lookup]
  | cons a m ih =>
    obtain ⟨i, w⟩ := a
    simp only [store]
    by_cases h : l = i
    · subst h; simp only [ite_true, lookup]; split <;> rfl
    · simp only [h, ite_false, lookup, ih]
      by_cases h' : k = i
      · subst h'; simp [Ne.symm h]
      · simp only [h', ite_false]

/-- The authors under a key: those of the replies to it that are not excluded, in order. No such reply, no key. -/
theorem lookup_built (excluded : List Int) (k : Int) (rs : List Reply) (m : List (Int × List Int)) (ne : ∀ as, lookup k m = some as → as ≠ []) :
    let found := (rs.filter fun r => !excluded.contains r.author && r.target == k).map (·.author)
    let all := (lookup k m).getD [] ++ found
    lookup k (rs.foldl (addReply excluded) m) = if all = [] then none else some all := by
  induction rs generalizing m with
  | nil =>
    cases h : lookup k m with
    | none => simp [h]
    | some as => simp [h, ne as h]
  | cons r rs ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases e : excluded.contains r.author = true
    · simp only [addReply, e, ite_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ih m ne
    · simp only [Bool.not_eq_true] at e
      simp only [addReply, e, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, beq_iff_eq]
      by_cases t : r.target = k
      · subst t
        have := ih (store r.target ((lookup r.target m).getD [] ++ [r.author]) m) (by simp [lookup_store])
        simpa [lookup_store] using this
      · have := ih (store r.target ((lookup r.target m).getD [] ++ [r.author]) m) (by simpa [lookup_store, Ne.symm t] using ne)
        simpa [lookup_store, t, Ne.symm t] using this

theorem lookup_tidy (k : Int) (m : List (Int × List Int)) : lookup k (tidy m) = (lookup k m).map fun as => dedup (sortInts as) := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    simp only [tidy, List.map_cons, lookup] at ih ⊢
    split
    · rfl
    · exact ih

/-- **The map holds `authorsOf`.** -/
theorem lookup_map (excluded : List Int) (rs : List Reply) (k : Int) :
    (lookup k (tidy (rs.foldl (addReply excluded) []))).getD [] = authorsOf excluded rs k := by
  rw [lookup_tidy, lookup_built excluded k rs [] (by intro _ h; cases h)]
  unfold authorsOf
  simp only [lookup, Option.getD_none, List.nil_append]
  generalize (rs.filter _).map _ = found
  cases found <;> rfl

/-! ## `hydrate` -/

/-- The loop of `hydrate`: how many slots are taken, and the answers so far. -/
def face (min max : Int) (excluded : List Int) (rs : List Reply) (x : Int × List (List Int)) (c : Seen) : Int × List (List Int) :=
  if eligible min excluded rs c ∧ x.1 < max then (x.1 + 1, x.2 ++ [(othersOf excluded rs c).take 3]) else (x.1, x.2 ++ [[]])

theorem face_fold (min max : Int) (excluded : List Int) (rs : List Reply) (cs : List Seen) (x : Int × List (List Int)) :
    (cs.foldl (face min max excluded rs) x).2 = x.2 ++ faces min max excluded rs x.1 cs := by
  induction cs generalizing x with
  | nil => simp [faces]
  | cons c cs ih =>
    rw [List.foldl_cons, ih, faces, face]
    split <;> simp

theorem flatten_filter (p : Int → Bool) (ns : List Int) :
    (ns.map fun n => if p n then [Val.int n] else []).flatten = (ns.filter p).map .int := by
  induction ns with
  | nil => rfl
  | cons n ns ih => cases h : p n <;> simp [h, ih]

theorem hydrate_run (min max : Int) (hmin : min < two64) (hmax : max < two64) (q : Asked) (cs : List Seen) (cell : Option (List Reply)) :
    run (hydrating min max) Src.hydrate [.unit, q.val, .list (cs.map Seen.val)] (cellV cell) =
      .gave (.list ((faces (Max.max min 0) (Max.max max 0) q.excluded (cell.getD []) 0 cs).map faceV)) (cellV cell) := by
  let W := hydrating min max
  let rs := cell.getD []
  let env : Env := [("candidates", .list (cs.map Seen.val)), ("query", q.val), ("self", .unit)]
  have start : run W Src.hydrate [.unit, q.val, .list (cs.map Seen.val)] (cellV cell) =
      match inBlock (seq W (body Src.hydrate)) ⟨env, 0, cellV cell⟩ with
      | .ok v s | .ret v s => .gave v s.cell | .panic s => .panicked s.cell | .never s => .never s.cell | _ => .stuck := rfl
  rw [start]
  unfold inBlock
  simp only [body, Src.hydrate]
  have cast : ∀ n : Int, n < two64 → u64 (Max.max n 0) = Max.max n 0 := by
    intro n h; unfold u64; exact Int.emod_eq_of_lt (by omega) (by simp only [two64] at h ⊢; omega)
  let env1 : Env := ("empty", .list []) :: ("max_posts", .int (Max.max max 0)) :: ("min_users", .int (Max.max min 0)) :: env
  rw [seq_step (v := .unit) (s' := ⟨("min_users", .int (Max.max min 0)) :: env, 0, cellV cell⟩) (by
    crunch [env, Asked.val, W, hydrating, constant, Src.facepileMaxUsers, cast min hmin])]
  rw [seq_step (v := .unit) (s' := ⟨("max_posts", .int (Max.max max 0)) :: ("min_users", .int (Max.max min 0)) :: env, 0, cellV cell⟩) (by
    crunch [env, Asked.val, W, hydrating, constant, Src.facepileMaxUsers, cast max hmax])]
  rw [seq_step (v := .unit) (s' := ⟨env1, 0, cellV cell⟩) (by crunch []; rfl)]
  rw [seq_step (v := .unit) (s' := ⟨("replies", .list (rs.map Reply.val)) :: env1, 0, cellV cell⟩) (by
    crunch [env1, env, Asked.val]; cases cell <;> rfl)]
  rw [seq_step (v := .unit) (s' := ⟨("excluded_author_ids", ints q.excluded) :: ("replies", .list (rs.map Reply.val)) :: env1, 0, cellV cell⟩) (by
    crunch [env1, env, Asked.val, ints]
    rw [← List.map_append, each_map_run (g := fun n => .int (u64 n)) _ (fun n _ => by crunch [])]
    crunch [Asked.excluded, List.map_map]; rfl)]
  let m := tidy (rs.foldl (addReply q.excluded) [])
  rw [seq_step (v := .unit) (s' := ⟨("reply_author_map", .map (mapV m)) :: ("excluded_author_ids", ints q.excluded) :: ("replies", .list (rs.map Reply.val)) :: env1, 0, cellV cell⟩) (by
    crunch [env1, env, W, hydrating, build_run]; rfl)]
  let env2 : Env := ("reply_author_map", .map (mapV m)) :: ("excluded_author_ids", ints q.excluded) :: ("replies", .list (rs.map Reply.val)) :: env1
  let st (x : Int × List (List Int)) : St := ⟨("selected_count", .int x.1) :: ("results", .list (x.2.map faceV)) :: env2, 0, cellV cell⟩
  rw [seq_step (v := .unit) (s' := ⟨("results", .list []) :: env2, 0, cellV cell⟩) (by crunch [env2, env1, env])]
  rw [seq_step (v := .unit) (s' := st (0, [])) (by crunch [st, List.map_nil])]
  rw [seq_step (v := .unit) (s' := st (cs.foldl (face (Max.max min 0) (Max.max max 0) q.excluded rs) (0, [])))]
  · crunch [st]
    simp only [face_fold, List.nil_append]
    rfl
  · refine for_run W _ _ _ cs Seen.val st _ _ (by crunch [st, env2, env1, env]) ?_
    intro x c
    left
    have au : lookup c.tweet m = none ∧ authorsOf q.excluded rs c.tweet = [] ∨ lookup c.tweet m = some (authorsOf q.excluded rs c.tweet) := by
      have := lookup_map q.excluded rs c.tweet
      cases h : lookup c.tweet m with
      | none => left; rw [show lookup c.tweet (tidy _) = none from h] at this; exact ⟨rfl, this.symm⟩
      | some as => right; rw [show lookup c.tweet (tidy _) = some as from h] at this; exact congrArg some this
    let env3 : Env := ("candidate", c.val) :: (st x).env
    let others := othersOf q.excluded rs c
    let ok := eligible (Max.max min 0) q.excluded rs c
    unfold inBlock
    simp only [bind_run, bindTo, bindPat, push_run, eval_blk]
    unfold inBlock
    rw [seq_step (v := .unit) (s' := ⟨("is_root_tweet", .bool c.replyTo.isNone) :: env3, 0, cellV cell⟩) (by
      crunch [Seen.val, Seen.fields]
      cases h : c.replyTo <;> · crunch [optV]; simp only [env3, Seen.val, Seen.fields, h, optV, Option.isNone, st])]
    rw [seq_step (v := .unit) (s' := ⟨("authors", ints others) :: ("is_root_tweet", .bool c.replyTo.isNone) :: env3, 0, cellV cell⟩) (by
      crunch [env3, st, env2, Seen.val, Seen.fields, lookup_mapV]
      rcases au with ⟨h, h'⟩ | h
      · crunch [h, others, othersOf, h', List.filter_nil, ints, List.map_nil]
      · crunch [h, ints]
        rw [each_map_run (g := fun n : Int => if n != c.author then [Val.int n] else []) _ (fun n _ => by
          crunch []; cases n != c.author <;> crunch [])]
        crunch [flatten_filter, others, othersOf, ints])]
    rw [seq_step (v := .unit) (s' := ⟨("eligible", .bool ok) :: ("authors", ints others) :: ("is_root_tweet", .bool c.replyTo.isNone) :: env3, 0, cellV cell⟩) (by
      crunch [env3, st, env2, env1, ok, eligible, ints]
      cases c.replyTo.isNone <;> crunch [Bool.true_and, Bool.false_and, List.length_map, others])]
    -- The slot, and the answer.
    let env4 : Env := ("eligible", .bool ok) :: ("authors", ints others) :: ("is_root_tweet", .bool c.replyTo.isNone) :: ("candidate", c.val) :: []
    let y := face (Max.max min 0) (Max.max max 0) q.excluded rs x c
    let ids := if ok ∧ x.1 < Max.max max 0 then others.take 3 else []
    rw [seq_step (v := .unit) (s' := ⟨("user_ids", ints ids) :: env4 ++ ("selected_count", .int y.1) :: ("results", .list (x.2.map faceV)) :: env2, 0, cellV cell⟩) (by
      crunch [env3, st, env2, env1, env4]
      by_cases e : ok = true
      · by_cases l : x.1 < Max.max max 0
        · have big : x.1 + 1 < two64 := by have : (0 : Int) < two64 := (by decide); omega
          have hy : y.1 = x.1 + 1 := by simp only [y, face]; rw [ite_eq_left ⟨e, l⟩]
          have hi : ids = others.take 3 := ite_eq_left ⟨e, l⟩
          crunch [e, l, big, hy, hi, W, hydrating, constant, Src.facepileMaxUsers, ints, List.map_take]
          rfl
        · have hy : y.1 = x.1 := by simp only [y, face]; rw [ite_eq_right (fun h => l h.2)]
          have hi : ids = [] := ite_eq_right fun h => l h.2
          crunch [e, l, hy, hi, ints, List.map_nil]
      · have hy : y.1 = x.1 := by simp only [y, face]; rw [ite_eq_right (fun h => e h.1)]
        have hi : ids = [] := ite_eq_right fun h => e h.1
        simp only [Bool.not_eq_true] at e
        crunch [e, hy, hi, ints, List.map_nil])]
    have hy : y.2 = x.2 ++ [ids] := by
      simp only [y, face, ids]
      by_cases h : ok = true ∧ x.1 < Max.max max 0
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    crunch [env4, List.map_append, List.map_cons, List.map_nil]
    show _ = Out.ok () (st y)
    simp only [st, hy, List.map_append, List.map_cons, List.map_nil]
    rfl

end ReplyProof
