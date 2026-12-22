import FieldProof.Failure

/-!
The one field that a clone shares.

`video_carousel_ctr_model` is an `Arc<OnceLock<..>>`. A clone of the query copies the `Arc`, so both queries have the same cell. All other theorems
here copy a query by value, as `NetworkProof` does. In this file a query holds the address of its cell instead, and `Heap` says what is in each.

`put` is one `update` in this model. It writes to the heap where the text calls `set` on the cell, and nowhere else.
-/
namespace FieldProof
open ServerProof NetworkProof WiringProof
variable {X C : Type}

abbrev cellPath : Path := ["video_carousel_ctr_model"]
abbrev Heap (X : Type) := Nat → V X

/-- A query in memory. What `q` itself has in the field is not used. -/
structure Held (X : Type) where
  q : Query X
  cell : Nat

/-- The query that a reader sees. -/
def Held.see (m : Heap X) (a : Held X) : Query X := { a.q with hidden.videoCarouselCtrModel := m a.cell }

/-- `update` of `type` on the query `a` with what `hydrate` returned. -/
def put (type : String) (s : Heap X × Held X) (h : Query X) : Heap X × Held X :=
  if how type cellPath = some .once then
    (fun i => if i = s.2.cell then setOnce (s.1 i) h.hidden.videoCarouselCtrModel else s.1 i, s.2)
  else (s.1, { s.2 with q := effect type s.2.q h })

/-- Only one `update` writes the cell, and it writes nothing else. -/
theorem cell_writer : ((Src.hydrates.map (·.1)).filter fun t => (fields t).contains cellPath) = ["VideoCarouselCtrModelQueryHydrator"] ∧
    writes "VideoCarouselCtrModelQueryHydrator" = [(cellPath, .once)] := by decide +kernel

theorem cell_known {type : String} (known : type ∈ NetworkProof.Src.updates.map (·.1)) :
    how type cellPath = if type = "VideoCarouselCtrModelQueryHydrator" then some .once else none := by
  revert type; decide +kernel

theorem effect_cell {type : String} (n : type ≠ "VideoCarouselCtrModelQueryHydrator") (q h : Query X) (v : V X) :
    effect type { q with hidden.videoCarouselCtrModel := v } h = { effect type q h with hidden.videoCarouselCtrModel := v } := by
  unfold effect
  split <;> first | rfl | exact absurd rfl n

/-- **One query alone looks as it does by value.** -/
theorem put_sees {type : String} (known : type ∈ NetworkProof.Src.updates.map (·.1)) (s : Heap X × Held X) (h : Query X) :
    (put type s h).2.see (put type s h).1 = effect type (s.2.see s.1) h ∧ (put type s h).2.cell = s.2.cell := by
  unfold put
  rw [cell_known known]
  by_cases e : type = "VideoCarouselCtrModelQueryHydrator"
  · subst e
    rw [ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨?_, rfl⟩
    simp only [Held.see, ite_true]
    rfl
  · rw [ite_eq_right e, ite_eq_right (by exact nofun)]
    exact ⟨(effect_cell e _ _ _).symm, rfl⟩

/-- One stage in this model. As in the runner, all hydrators read the query first. -/
def heldStage (W : Works (Query X) C) (ks : List Built) (s : Heap X × Held X) : Heap X × Held X :=
  ks.foldl (fun acc k => (answer W k (s.2.see s.1)).elim acc (put k.type acc)) s

/-- **A stage on the heap**: its own query looks as in `stage`. A query `b` with the same cell gets what is in the cell and keeps all else. A query with
another cell does not change. -/
theorem held_stage {W : Works (Query X) C} {w : Wiring} (f : Follows W w) (m : w ∈ pipelines) {ks : List Built} (sub : ∀ k ∈ ks, k ∈ w.query ++ w.dependent)
    (s : Heap X × Held X) :
    let t := heldStage W ks s
    t.2.see t.1 = stage W ks (s.2.see s.1) ∧ t.2.cell = s.2.cell ∧ ∀ i, i ≠ s.2.cell → t.1 i = s.1 i := by
  intro t
  rw [stage_fold]
  show (heldStage W ks s).2.see (heldStage W ks s).1 = _ ∧ (heldStage W ks s).2.cell = _ ∧ ∀ i, _ → (heldStage W ks s).1 i = _
  unfold heldStage
  generalize e : s.2.see s.1 = q
  suffices ∀ acc : Heap X × Held X,
      let t := ks.foldl (fun acc k => (answer W k q).elim acc (put k.type acc)) acc
      t.2.see t.1 = ks.foldl (fun acc k => (answer W k q).elim acc ((W.query k).update acc)) (acc.2.see acc.1) ∧ t.2.cell = acc.2.cell ∧
        ∀ i, i ≠ acc.2.cell → t.1 i = acc.1 i by
    have := this s; rw [e] at this; exact this
  clear e
  induction ks with
  | nil => exact fun acc => ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons k ks ih =>
    intro acc
    have hk := sub k List.mem_cons_self
    simp only [List.foldl_cons]
    cases answer W k q with
    | none => exact ih (fun k hk => sub k (List.mem_cons_of_mem _ hk)) acc
    | some r =>
      have known := wired_have_text.1 w m k hk
      obtain ⟨a, b, c⟩ := ih (fun k hk => sub k (List.mem_cons_of_mem _ hk)) (put k.type acc r)
      obtain ⟨a', b'⟩ := put_sees known acc r
      simp only [Option.elim_some]
      refine ⟨by rw [a, a', f.effect m hk], b.trans b', fun i hi => (c i (by rw [b']; exact hi)).trans ?_⟩
      unfold put
      split
      · exact ite_eq_right hi
      · rfl

/-- **Phoenix fills a field of the query of For You.** `a` is that query, and Phoenix gets a clone, which has the same cell. After the two query stages
of Phoenix the original has what the clone has in this field. All its other fields are as before. -/
theorem clone_shares {W : Works (Query X) C} (f : Follows W phoenix) (m : Heap X) (a : Held X) :
    let t := heldStage W phoenix.dependent (heldStage W phoenix.query (m, a))
    let inner := (W.pipeline phoenix).query (a.see m)
    t.2.see t.1 = inner ∧ a.see t.1 = { a.see m with hidden.videoCarouselCtrModel := inner.hidden.videoCarouselCtrModel } := by
  intro t inner
  have p : phoenix ∈ pipelines := by decide +kernel
  obtain ⟨a₁, b₁, -⟩ := held_stage f p (fun _ => in_first) (m, a)
  obtain ⟨a₂, b₂, -⟩ := held_stage f p (fun _ => in_second) (heldStage W phoenix.query (m, a))
  rw [a₁] at a₂
  have all : t.2.see t.1 = inner := a₂
  refine ⟨all, ?_⟩
  have cell : t.1 a.cell = inner.hidden.videoCarouselCtrModel := by
    rw [← all]
    show t.1 a.cell = t.1 t.2.cell
    rw [show t.2.cell = a.cell from b₂.trans b₁]
  show ({ a.q with hidden.videoCarouselCtrModel := t.1 a.cell } : Query X) = _
  rw [cell]; rfl

/-- What is then in the cell: the first model that was ever put there. If the one hydrator that writes it is off or finds no model, nothing changes. -/
theorem cell_value {W : Works (Query X) C} (f : Follows W phoenix) (q : Query X) {k : Built} (hk : k ∈ phoenix.query)
    (type : k.type = "VideoCarouselCtrModelQueryHydrator") : ((W.pipeline phoenix).query q).hidden.videoCarouselCtrModel =
      (said W phoenix k q).elim q.hidden.videoCarouselCtrModel fun r => setOnce q.hidden.videoCarouselCtrModel r.hidden.videoCarouselCtrModel := by
  have p : phoenix ∈ pipelines := by decide +kernel
  have mine : cellPath ∈ fields k.type := by rw [type]; decide +kernel
  have := alone_value f p (by decide +kernel) (alone_but_two _ p k (in_first hk) cellPath mine (by decide) (by decide)) q
  rw [type, show how "VideoCarouselCtrModelQueryHydrator" cellPath = some .once from by decide +kernel] at this
  exact this

end FieldProof
