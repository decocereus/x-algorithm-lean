import FieldProof.Effect

/-!
One stage of query hydrators, field by field.

`answer` is what a hydrator adds to a stage: the query that its `hydrate` returned, or `none` if it was off or returned an `Err`.
-/
namespace FieldProof
open ServerProof NetworkProof WiringProof
open Delivery (hydrateQuery)
variable {X C : Type}

/-- What `k` returned in a stage that started with `q`. `none` if it is off or `hydrate` failed. -/
def answer (W : Works (Query X) C) (k : Built) (q : Query X) : Option (Query X) :=
  if W.on k q then ((W.query k).hydrate q).bind Except.toOption else none

/-- A stage with the hydrators `ks`, as the runner makes it. -/
def stage (W : Works (Query X) C) (ks : List Built) (q : Query X) : Query X := hydrateQuery (ks.map fun k => (W.queryComp k).toDelivery) q

theorem pipeline_query (W : Works (Query X) C) (w : Wiring) (q : Query X) : (W.pipeline w).query q = stage W w.dependent (stage W w.query q) := rfl

variable {W : Works (Query X) C} {w : Wiring}

/-- The stage goes through the hydrators in order. Each one that answered runs its `update`. -/
theorem stage_fold (ks : List Built) (q : Query X) : stage W ks q =
    ks.foldl (fun acc k => (answer W k q).elim acc ((W.query k).update acc)) q := by
  suffices ∀ acc : Query X, ((ks.map fun k => (W.queryComp k).toDelivery).filter (·.enable q)).foldl (fun acc h => (h.run q).elim acc (h.update acc)) acc =
      ks.foldl (fun acc k => (answer W k q).elim acc ((W.query k).update acc)) acc by
    refine Eq.trans ?_ (this q)
    show List.foldl _ q _ = List.foldl _ q _
    congr 1
    funext acc h
    cases h.run q <;> rfl
  induction ks with
  | nil => exact fun _ => rfl
  | cons k ks ih =>
    intro acc
    rw [List.map_cons, List.filter_cons, List.foldl_cons]
    have same : (W.queryComp k).toDelivery.enable q = W.on k q := rfl
    cases on : W.on k q with
    | false =>
      rw [same, on, ite_eq_right Bool.false_ne_true, ih]
      simp only [answer, on, Bool.false_eq_true, ite_false, Option.elim_none]
    | true =>
      rw [same, on, ite_eq_left rfl, List.foldl_cons, ih]
      simp only [answer, on, ite_true]
      rfl

/-- **A field after a stage.** Only the hydrators that write it matter. -/
theorem get_stage (f : Follows W w) (m : w ∈ pipelines) {ks : List Built} (sub : ∀ k ∈ ks, k ∈ w.query ++ w.dependent) (q : Query X) {p : Path}
    (hp : p ∈ leaves) : get p (stage W ks q) =
      ks.foldl (fun v k => (answer W k q).elim v fun r => merged (how k.type p) v (get p r)) (get p q) := by
  rw [stage_fold]
  suffices ∀ acc : Query X, get p (ks.foldl (fun acc k => (answer W k q).elim acc ((W.query k).update acc)) acc) =
      ks.foldl (fun v k => (answer W k q).elim v fun r => merged (how k.type p) v (get p r)) (get p acc) from this q
  induction ks with
  | nil => exact fun _ => rfl
  | cons k ks ih =>
    intro acc
    rw [List.foldl_cons, List.foldl_cons, ih fun k hk => sub k (List.mem_cons_of_mem _ hk)]
    cases answer W k q with
    | none => rfl
    | some r =>
      simp only [Option.elim_some]
      rw [f.effect m (sub k List.mem_cons_self), get_effect _ (wired_have_text.1 w m k (sub k List.mem_cons_self)) _ _ hp]

/-- No writer in the list that answered: the field stays. -/
theorem fold_quiet {ks : List Built} {q : Query X} {p : Path} (quiet : ∀ k ∈ ks, how k.type p = none ∨ answer W k q = none) (v : V X) :
    ks.foldl (fun v k => (answer W k q).elim v fun r => merged (how k.type p) v (get p r)) v = v := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, ih fun k hk => quiet k (List.mem_cons_of_mem _ hk)]
    rcases quiet k List.mem_cons_self with h | h
    · rw [h]; cases answer W k q <;> rfl
    · rw [h]; rfl

/-- **What nobody writes stays**, and so does what is only written by hydrators that did not answer. -/
theorem stage_quiet (f : Follows W w) (m : w ∈ pipelines) {ks : List Built} (sub : ∀ k ∈ ks, k ∈ w.query ++ w.dependent) {q : Query X} {p : Path}
    (hp : p ∈ leaves) (quiet : ∀ k ∈ ks, how k.type p = none ∨ answer W k q = none) : get p (stage W ks q) = get p q := by
  rw [get_stage f m sub q hp, fold_quiet quiet]

/-- **A field with one writer**: what that one returned, or the value before the stage. -/
theorem stage_single (f : Follows W w) (m : w ∈ pipelines) {ks : List Built} (sub : ∀ k ∈ ks, k ∈ w.query ++ w.dependent) (once : ks.Nodup)
    {k : Built} (hk : k ∈ ks) {p : Path} (hp : p ∈ leaves) (alone : ∀ k' ∈ ks, how k'.type p ≠ none → k' = k) (q : Query X) :
    get p (stage W ks q) = (answer W k q).elim (get p q) fun r => merged (how k.type p) (get p q) (get p r) := by
  rw [get_stage f m sub q hp]
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem hk
  have other : ∀ k' ∈ as ++ bs, how k'.type p = none := by
    intro k' hk'
    cases e : how k'.type p with
    | none => rfl
    | some x =>
      have := alone k' (by simp only [List.mem_append, List.mem_cons] at hk' ⊢; exact hk'.elim .inl (.inr ∘ .inr)) (by rw [e]; exact nofun)
      subst this
      obtain ⟨-, b, c⟩ := List.nodup_append.mp once
      rcases List.mem_append.mp hk' with h | h
      · exact absurd rfl (c k' h k' List.mem_cons_self)
      · exact absurd h (List.nodup_cons.mp b).1
  rw [List.foldl_append, List.foldl_cons, fold_quiet fun k' h => .inl (other k' (List.mem_append_left _ h)),
    fold_quiet fun k' h => .inl (other k' (List.mem_append_right _ h))]

/-- **A flag that several hydrators set with `|=`** is on if it was on before or one of them returned it on. -/
theorem stage_or (f : Follows W w) (m : w ∈ pipelines) {ks : List Built} (sub : ∀ k ∈ ks, k ∈ w.query ++ w.dependent) {q : Query X} {p : Path}
    (hp : p ∈ leaves) (ors : ∀ k ∈ ks, how k.type p = none ∨ how k.type p = some .or) {b : Bool} (start : get p q = .bool b) (said : Built → Bool)
    (typed : ∀ k ∈ ks, how k.type p = some .or → ∀ r, answer W k q = some r → get p r = .bool (said k)) :
    get p (stage W ks q) = .bool (b || ks.any fun k => how k.type p == some .or && (answer W k q).isSome && said k) := by
  rw [get_stage f m sub q hp, start]
  clear start sub
  induction ks generalizing b with
  | nil => simp
  | cons k ks ih =>
    have next : ((answer W k q).elim (.bool b) fun r => merged (how k.type p) (.bool b) (get p r)) =
        .bool (b || (how k.type p == some .or && (answer W k q).isSome && said k)) := by
      cases a : answer W k q with
      | none => simp
      | some r =>
        rcases ors k List.mem_cons_self with h | h
        · rw [h]; simp [merged]
        · rw [Option.elim_some, h, typed k List.mem_cons_self h r a]; simp [merged, V.or]
    rw [List.foldl_cons, next, ih (fun k hk => ors k (List.mem_cons_of_mem _ hk)) fun k hk => typed k (List.mem_cons_of_mem _ hk)]
    simp [Bool.or_assoc]

/-- **A failure is an absence.** A hydrator that is off or returned an `Err` could as well not be in the list, whatever `update` does. -/
theorem stage_absent (ks : List Built) {k : Built} {q : Query X} (none_ : answer W k q = none) :
    stage W ks q = stage W (ks.filter (· ≠ k)) q := by
  rw [stage_fold, stage_fold]
  suffices ∀ start : Query X, ks.foldl (fun acc k => (answer W k q).elim acc ((W.query k).update acc)) start =
      (ks.filter (· ≠ k)).foldl (fun acc k => (answer W k q).elim acc ((W.query k).update acc)) start from this q
  induction ks with
  | nil => exact fun _ => rfl
  | cons j ks ih =>
    intro start
    rw [List.foldl_cons, ih, List.filter_cons]
    by_cases h : j = k
    · subst h; rw [none_]; simp
    · simp [h]

end FieldProof
