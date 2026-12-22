import RunnerProof.Link

/-!
What each stage was given and what it answered, for components with state.

`StageRunner.Returns` and `RunnerProof.Gives` fix one answer for each argument. A released component can break that:
`ThunderSource` writes `query.in_network_replies`, and `FollowingRepliedUsersHydrator` reads it one stage later. Here
a stage may answer differently at every moment. The moment is the list of calls made before it.
-/
namespace RunnerProof
open StageProof
variable {Q C K α β : Type}

/-- In a request that began after `h` and made the calls `t`, the call `e` was made and `m` answered it with `a`.
`m` saw exactly the calls up to and including `e`. -/
def Made (h t : Trace Q C K) (e : Event Q C K) (m : M Q C K α) (a : α) : Prop :=
  ∃ before inner rest, t = before ++ e :: inner ++ rest ∧ m (h ++ before ++ [e]) = .ok a inner

theorem Made.more {h t : Trace Q C K} {e : Event Q C K} {m : M Q C K α} {a : α} (x : Made h t e m a) (u : Trace Q C K) :
    Made h (t ++ u) e m a := by
  obtain ⟨before, inner, rest, rfl, y⟩ := x
  exact ⟨before, inner, rest ++ u, by simp, y⟩

/-- One call at the front of a sequence that came back. `past` are the calls of the request before it. -/
theorem Made.step {h t past now : Trace Q C K} {e : Event Q C K} {m : M Q C K α} {f : α → M Q C K β} {b : β}
    (x : (call e m >>= f) (h ++ past) = .ok b now) (s : t = past ++ now) :
    ∃ a past' now', Made h t e m a ∧ f a (h ++ past') = .ok b now' ∧ t = past' ++ now' := by
  rw [bind_def, M.bind, call] at x
  cases c : m (h ++ past ++ [e]) with
  | ok a inner =>
    simp only [c, after_ok] at x
    cases d : f a (h ++ past ++ ([e] ++ inner)) with
    | ok b' now' =>
      rw [d] at x
      injection x with x1 x2
      subst x1 x2 s
      exact ⟨a, past ++ e :: inner, now', ⟨past, inner, now', by simp, c⟩, by simpa using d, by simp⟩
    | _ => rw [d] at x; cases x
  | _ => simp only [c, Out.after] at x; cases x

/-- **The stages, in the order of the data.** If `prepare` came back, each stage was given what the ones before it
answered. Nothing is assumed about the answers. -/
theorem prepare_flow (S : Stages Q C K) (q : Q) {h t : Trace Q C K} {r : Delivery.Result Q C} (done : S.prepare q h = .ok r t) :
    ∃ q₁ q₂ fetched hydrated retain f scored s post g n final,
      Made h t (onSelf "hydrate_query" [.query q]) (S.hydrateQuery q) q₁ ∧
      Made h t (onSelf "hydrate_dependent_query" [.query q₁]) (S.hydrateDependentQuery q₁) q₂ ∧
      Made h t (onSelf "fetch_candidates" [.query q₂]) (S.fetchCandidates q₂) fetched ∧
      Made h t (onSelf "hydrate" [.query q₂, .cands fetched]) (S.hydrate q₂ fetched) hydrated ∧
      Made h t (onSelf "retain_retrieved_candidates" [.query q₂]) (S.retain q₂) retain ∧
      Made h t (onSelf "filter" [.query q₂, .cands hydrated]) (S.filter q₂ hydrated) f ∧
      Made h t (onSelf "score" [.query q₂, .cands f.1]) (S.score q₂ f.1) scored ∧
      Made h t (onSelf "select" [.query q₂, .cands scored]) (S.select q₂ scored) s ∧
      Made h t (onSelf "hydrate_post_selection" [.query q₂, .cands s.1]) (S.hydratePost q₂ s.1) post ∧
      Made h t (onSelf "filter_post_selection" [.query q₂, .cands post]) (S.filterPost q₂ post) g ∧
      Made h t (onSelf "result_size_for" [.query q₂]) (S.resultSize q₂) n ∧
      Made h t (onSelf "finalize" [.query q₂, .cands (g.1.take n)]) (S.finalize q₂ (g.1.take n)) final ∧
      r = { query := q₂, retrieved := if retain then hydrated else [], filtered := f.2 ++ g.2,
            selected := final, nonSelected := s.2 ++ g.1.drop n } := by
  have done : S.prepare q (h ++ []) = .ok r t := by simpa using done
  unfold Stages.prepare at done
  obtain ⟨_, _, _, -, done, s⟩ := Made.step done rfl
  obtain ⟨q₁, _, _, m1, done, s⟩ := Made.step done s
  obtain ⟨q₂, _, _, m2, done, s⟩ := Made.step done s
  obtain ⟨fetched, _, _, m3, done, s⟩ := Made.step done s
  obtain ⟨hydrated, _, _, m4, done, s⟩ := Made.step done s
  obtain ⟨retain, _, _, m5, done, s⟩ := Made.step done s
  obtain ⟨f, _, _, m6, done, s⟩ := Made.step done s
  obtain ⟨scored, _, _, m7, done, s⟩ := Made.step done s
  obtain ⟨sel, _, _, m8, done, s⟩ := Made.step done s
  obtain ⟨post, _, _, m9, done, s⟩ := Made.step done s
  obtain ⟨g, _, _, m10, done, s⟩ := Made.step done s
  obtain ⟨n, _, _, m11, done, s⟩ := Made.step done s
  obtain ⟨final, _, _, m12, done, s⟩ := Made.step done s
  obtain ⟨_, _, _, -, done, s⟩ := Made.step done s
  obtain ⟨_, _, _, -, done, s⟩ := Made.step done s
  obtain ⟨_, _, _, -, done, s⟩ := Made.step done s
  injection done with done _
  exact ⟨q₁, q₂, fetched, hydrated, retain, f, scored, sel, post, g, n, final,
    m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, done.symm⟩

/-! ## What a hydration stage answered

The components, the cancelled tasks and the finish order are those of the moment `h` at which the stage was called. -/

theorem ends_ok {α : Type} {d c : Bool} {a b : α} {h t : Trace Q C K} :
    (ends d c a : M Q C K α) h = .ok b t ↔ d = false ∧ c = true ∧ b = a ∧ t = [] := by
  cases d <;> cases c <;> simp [ends, eq_comm]

theorem ask_ok {H : Crew Q C K} {list : Team Q C → List (HydrationProof.QueryComp Q)} {q r : Q} {h t : Trace Q C K} :
    H.ask list q h = .ok r t ↔
      H.dropped h = false ∧ answered (list (H.team h)) q = true ∧ r = asked (list (H.team h)) q ∧ t = [] := ends_ok (h := h)

theorem hydrate_ok {H : Crew Q C K} {q : Q} {cs r : List C} {h t : Trace Q C K} :
    H.hydrate q cs h = .ok r t ↔
      H.dropped h = false ∧ Hydration.calm (H.sched h) (H.team h).hydrators ((H.team h).spawned q) q cs = true ∧
      r = Hydration.after (H.sched h) (H.team h).hydrators ((H.team h).spawned q) q cs ∧ t = [] := ends_ok (h := h)

theorem post_ok {H : Crew Q C K} {q : Q} {cs r : List C} {h t : Trace Q C K} :
    H.hydratePost q cs h = .ok r t ↔
      H.dropped h = false ∧ Hydration.calm (H.sched h) (H.team h).post false q cs = true ∧
      r = Hydration.after (H.sched h) (H.team h).post false q cs ∧ t = [] := ends_ok (h := h)

end RunnerProof
