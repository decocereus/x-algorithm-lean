import RequestPathProof.Link

/-! The lists that `score` hands to `build`, as the lists of `Model.lean`, and the answer of the parsed `build` on them. -/
namespace RequestPathProof
open Bridge (Val FloatModel assoc optV)
open ForYou.Scoring (Arith Post')
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
variable {α : Type} [Arith α] {fm : FloatModel α}

theorem Quality.enc_inj {a b : Quality} (h : (a.enc : Val α) = b.enc) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  simp only [Quality.enc, Val.struct.injEq, List.cons.injEq, Prod.mk.injEq, Val.bool.injEq, true_and, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

theorem map_at {β γ δ : Type} {f : β → δ} {g : γ → δ} {l : List β} {l' : List γ} (e : l.map f = l'.map g) {i : Nat} {y : γ} (h : l'[i]? = some y) :
    ∃ x, l[i]? = some x ∧ f x = g y := by
  have := congrArg (·[i]?) e
  simp only [List.getElem?_map, h, Option.map_some] at this
  exact Option.map_eq_some_iff.mp this

/-- The candidates of a pool. -/
theorem givens : ∀ (cs : List (OutcomeProof.Cand α)) (ps : List (Post' α × Extras α)), ps.length = cs.length →
    (∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → LocalValueProof.Holds c p.1 ∧ Rest c p.1 p.2) →
    ∃ gs : List (Given α), gs.map Given.enc = cs.map OutcomeProof.Cand.enc ∧ gs.map (fun g => (g.post, g.more)) = ps
  | [], [], _, _ => ⟨[], rfl, rfl⟩
  | c :: cs, p :: ps, len, h => by
    obtain ⟨gs, a, b⟩ := givens cs ps (by simpa using len) fun i c p x y => h (i + 1) c p x y
    obtain ⟨h1, h2⟩ := h 0 c p rfl rfl
    obtain ⟨fc, e, k⟩ := carries_of h1 h2
    exact ⟨⟨fc, p.1, p.2, k⟩ :: gs, by rw [List.map_cons, a, List.map_cons, e]; rfl, by rw [List.map_cons, b]⟩
  | [], _ :: _, len, _ => by cases len
  | _ :: _, [], len, _ => by cases len

/-- The local results. -/
theorem nears : ∀ (out : List (OutcomeProof.Cand α)), (∀ c ∈ out, ∃ q : Quality, c.quality = q.enc) →
    ∃ ns : List (Near α), ns.map Near.enc = out.map OutcomeProof.Cand.enc ∧
      ns.map (fun n => (n.score, n.lift, n.negative, (n.quality.enc : Val α))) = out.map fun c => (c.score, c.lift, c.negative, c.quality)
  | [], _ => ⟨[], rfl, rfl⟩
  | c :: out, h => by
    obtain ⟨ns, a, b⟩ := nears out fun c m => h c (List.mem_cons_of_mem _ m)
    obtain ⟨q, e⟩ := h c List.mem_cons_self
    obtain ⟨fl, e', k⟩ := computed_of c q e
    exact ⟨⟨fl, c.score, c.lift, c.negative, q, k⟩ :: ns, by rw [List.map_cons, a, List.map_cons, e']; rfl, by rw [List.map_cons, b, List.map_cons, e]⟩

/-- The labels, with their marks. -/
theorem labels_given (marks : Nat → Marks) : ∀ (ls : List (OutcomeProof.Label α)) (i : Nat), (∀ l ∈ ls, ∃ q : Quality, l.quality = q.enc) →
    ∃ Ls : List Labels, marked marks (ls.map OutcomeProof.Label.enc) i = Ls.map Labels.enc ∧
      Ls.map (fun l => (l.negative, (l.quality.enc : Val α))) = (ls.map fun l => (l.negative, l.quality)) ∧ ∀ j L, Ls[j]? = some L → L.marks = marks (i + j)
  | [], _, _ => ⟨[], rfl, rfl, fun _ _ h => by simp at h⟩
  | l :: ls, i, h => by
    obtain ⟨Ls, a, b, d⟩ := labels_given marks ls (i + 1) fun l m => h l (List.mem_cons_of_mem _ m)
    obtain ⟨q, e⟩ := h l List.mem_cons_self
    refine ⟨⟨marks i, l.negative, q⟩ :: Ls, by simp only [List.map_cons, ← a, OutcomeProof.Label.enc, marked, e]; rfl, by rw [List.map_cons, b, List.map_cons, e], fun j L h => ?_⟩
    cases j with
    | zero => cases h; rfl
    | succ j => rw [d j L h]; congr 1; omega

/-! ## The two loops of `score` -/

theorem labelled_at (O : OutcomeProof.Outside α) : ∀ (out : List (OutcomeProof.Cand α)) (ls : List (OutcomeProof.Label α)) (i : Nat),
    (OutcomeProof.labelled O out ls)[i]? = out[i]?.map fun c => match ls[i]? with | some l => c.label O l | none => c
  | [], ls, i => by cases ls <;> simp [OutcomeProof.labelled]
  | c :: out, [], i => by simp [OutcomeProof.labelled]
  | c :: out, l :: ls, 0 => rfl
  | c :: out, l :: ls, i + 1 => by simpa [OutcomeProof.labelled] using labelled_at O out ls i

theorem local_at' (O : OutcomeProof.Outside α) (q : OutcomeProof.Req α) (cs : List (OutcomeProof.Cand α)) (o : ColdProof.Outcome α) (i : Nat) :
    (OutcomeProof.locals O q cs o)[i]? = cs[i]?.map (OutcomeProof.localOne O q cs o i) := by simp [OutcomeProof.locals]

theorem union_text (a b : Quality) : unionText fm a.enc b.enc = (a.union b).enc := by rw [unionText, union_run]

/-! ## The open functions -/

/-- **The parsed `from_query`** answers the three questions of `score`. -/
theorem shape_text {q : OutcomeProof.Req α} {f : Flags} {a : Ask α} (h : Reads' q f a) :
    shapeText fm q.enc = ⟨(shapeOf f a).postTopics, (shapeOf f a).dppHistory, (shapeOf f a).ineligible⟩ := by
  obtain ⟨fq, e, A⟩ := h.has
  rw [e, shapeText, shape_run fm h.flags A]; rfl

/-- **The parsed `build`** answers with the request of `Model.lean`. -/
theorem build_text (E : Elsewhere α) (marks : List (Val α) → List (OutcomeProof.Event α) → Nat → Marks) {q : OutcomeProof.Req α} {f : Flags} {a : Ask α} (h : Reads' q f a)
    (x : Val α) (gs : List (Given α)) (ns : List (Near α)) (ts : List (Option (Val α))) (ls : List (Val α)) (Ls : List Labels) (past : List (OutcomeProof.Event α))
    (e : let vs := [x, q.enc, .list (gs.map Given.enc), .list (ns.map Near.enc), .list (ts.map (optV id)), .list ls]
      marked (marks vs past) ls 0 = Ls.map Labels.enc) :
    buildText fm E marks [x, q.enc, .list (gs.map Given.enc), .list (ns.map Near.enc), .list (ts.map (optV id)), .list ls] past =
      .gave (requestOf E (shapeOf f a) f a q.enc gs ns ts Ls).enc := by
  obtain ⟨fq, e', A⟩ := h.has
  simp only at e
  simp only [buildText]
  rw [e, e', shape_run fm h.flags A]
  simp only
  rw [build_run fm E (shapeOf f a) h.flags A]

end RequestPathProof
