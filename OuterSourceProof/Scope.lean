import OuterSourceProof.Wired

/-!
`SharedTimeline.Passes` for the sources that are wired.

`Passes.others` speaks of every list `ks` of components. The runner only joins components that the constructor lists, so nothing follows from the seven texts about the others, and a server
may break `Passes` with a component that it never runs (`Example.unwired`). `onlyWired s` is `s` with a join that refuses every other call. It is the same server (`only_server`), and
`Passes` holds for it. So all theorems with the premise `Passes` apply to `s`.
-/
namespace OuterSource
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open StageProof (sourceCall Fetches Trace)
open StageRunner (KeepsOrder)
open ForYou

section
variable {Q C K α β : Type}

/-- The calls are of sources in `ks`. -/
def Within_ (ks : List K) (vs : List (StageProof.Val Q C K)) : Prop := ∀ v ∈ vs, ∃ q, ∃ k ∈ ks, v = sourceCall q k

open Classical in
/-- The same join. It refuses calls of other sources. -/
noncomputable def only (ks : List K) (F : Fetches Q C K) : Fetches Q C K := { F with join := fun vs => if Within_ ks vs then F.join vs else StageProof.stuck }

theorem only_same {ks l : List K} (F : Fetches Q C K) (q : Q) (sub : ∀ k ∈ l, k ∈ ks) : (only ks F).join (l.map (sourceCall q)) = F.join (l.map (sourceCall q)) := by
  unfold only
  refine ite_eq_left fun v m => ?_
  obtain ⟨k, mk, rfl⟩ := List.mem_map.1 m
  exact ⟨q, k, sub k mk, rfl⟩

theorem only_ran {ks l : List K} {F : Fetches Q C K} {q : Q} {h t : Trace Q C K} {rs : List (Option (List C))} (ran : (only ks F).join (l.map (sourceCall q)) h = .ok rs t) :
    (∀ k ∈ l, k ∈ ks) ∧ F.join (l.map (sourceCall q)) h = .ok rs t := by
  unfold only at ran
  dsimp only at ran
  split at ran
  · next w =>
    refine ⟨fun k mk => ?_, ran⟩
    obtain ⟨_, k', mk', e⟩ := w _ (List.mem_map_of_mem mk)
    injection e with a
    injection a with _ a
    exact a ▸ mk'
  · cases ran

theorem only_join {ks : List K} {F : Fetches Q C K} {vs : List (StageProof.Val Q C K)} {h t : Trace Q C K} {rs : List (Option (List C))} (ran : (only ks F).join vs h = .ok rs t) :
    F.join vs h = .ok rs t := by
  unfold only at ran
  dsimp only at ran
  split at ran
  · exact ran
  · cases ran

theorem bind_same {m : StageProof.M Q C K α} {f g : α → StageProof.M Q C K β} (e : ∀ h a t, m h = .ok a t → f a = g a) : (m >>= f) = (m >>= g) := by
  funext h
  show (match m h with | .ok a t => _ | .panic t => _ | .never t => _ | .stuck => _) = (match m h with | .ok a t => _ | .panic t => _ | .never t => _ | .stuck => _)
  cases x : m h with
  | ok a t => dsimp only; rw [e h a t x]
  | _ => rfl

theorem keep_sub {f : K → StageProof.M Q C K Bool} {ks l : List K} {h t : Trace Q C K} (e : StageProof.keep f ks h = .ok l t) : ∀ k ∈ l, k ∈ ks := by
  have a : StageRunner.Ensures (StageProof.keep f ks) fun l => ∀ k ∈ l, k ∈ ks := by
    clear e
    induction ks with
    | nil => exact .pure fun _ m => m
    | cons k ks ih =>
      refine .bind (fun _ => True) (fun _ _ _ _ => trivial) fun b _ => .bind _ ih fun r c => .pure ?_
      intro k' m
      split at m
      · rcases List.mem_cons.1 m with rfl | m
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (c _ m)
      · exact List.mem_cons_of_mem _ (c _ m)
  exact a _ _ _ e

/-- **`fetch_candidates` cannot tell the two joins apart.** -/
theorem only_fetch (ks : List K) (F : Fetches Q C K) (src : F.sources = pure ks) (tel : StageProof.Event Q C K → StageProof.M Q C K Unit) :
    (only ks F).fetch tel = F.fetch tel := by
  funext q
  unfold Fetches.fetch
  refine bind_same fun _ _ _ _ => bind_same fun _ ks' _ e => bind_same fun _ on _ e' => bind_same fun _ _ _ _ => ?_
  have same : ks' = ks := by
    change StageProof.call _ F.sources _ = _ at e
    rw [src] at e
    injection e with e
    exact e.symm
  rw [only_same F q fun k m => same ▸ keep_sub e' k m]
end

variable {X : Type}

/-- The server `s`, whose join refuses to run what the constructor does not list. -/
noncomputable def onlyWired (s : Live X) : Live X := { s with outerRun := fun h => { s.outerRun h with fetches := only forYou.sources (s.outerRun h).fetches } }

/-- **It answers every request as `s` does.** -/
theorem only_server {s : Live X} (sorts : ∀ h, (forYou.crew (s.outerQuery h) (s.outerPart h) (s.outerRun h).sched (s.outerRun h).dropped).Sorts) : (onlyWired s).server = s.server := by
  have e : (onlyWired s).forYouStages = s.forYouStages := by
    funext q h
    unfold Live.forYouStages ServerProof.onRunner
    have a := RunnerProof.execute_composed (forYou.leaves (s.outer h).flag (s.outerRun h).leaves) (forYou.fetches (s.outerRun h).fetches) _ (sorts h) q
    have b := RunnerProof.execute_composed (forYou.leaves (s.outer h).flag (s.outerRun h).leaves) (only forYou.sources (forYou.fetches (s.outerRun h).fetches)) _ (sorts h) q
    unfold StageProof.Leaves.sourced at a b
    rw [only_fetch _ _ rfl, ← a] at b
    have b : StageProof.run (RunnerProof.composed (forYou.leaves ((onlyWired s).outer h).flag ((onlyWired s).outerRun h).leaves) (forYou.fetches ((onlyWired s).outerRun h).fetches)
        (forYou.crew ((onlyWired s).outerQuery h) ((onlyWired s).outerPart h) ((onlyWired s).outerRun h).sched ((onlyWired s).outerRun h).dropped)) StageProof.Src.executeStages [.self, .query q] [] =
      _ := congrFun b []
    rw [b]
  unfold Live.server
  rw [e]
  rfl

/-- And its finished requests did the same. -/
theorem only_did {s : Live X} {h : History X Built} {q : Query X} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} :
    (onlyWired s).ForYouDid h q t r ↔ s.ForYouDid h q t r := by
  have j : ∀ (on : Built → Bool) q₂, (only forYou.sources (s.outerRun h).fetches).join ((forYou.sources.filter on).map (sourceCall q₂)) = (s.outerRun h).fetches.join ((forYou.sources.filter on).map (sourceCall q₂)) :=
    fun on q₂ => only_same _ q₂ fun k m => (List.mem_filter.1 m).1
  show Did _ _ _ _ (only forYou.sources (s.outerRun h).fetches) _ _ _ _ _ _ _ _ ∧ (∀ q₂ rs, Within [] t ((only forYou.sources (s.outerRun h).fetches).join _) rs → _) ↔ _
  unfold Live.ForYouDid Did
  simp only [j]
  exact Iff.rfl

theorem only_sound {s : Live X} (d : s.Sound) : (onlyWired s).Sound where
  outer h := ⟨(d.outer h).filterOn, (d.outer h).scorerOn, (d.outer h).selectorOn, (d.outer h).sourceOn, (d.outer h).queryOn, (d.outer h).partOn⟩
  inner := d.inner
  join h vs h' rs t e := d.join h vs h' rs t (only_join e)
  enable := d.enable
  outerSorts := d.outerSorts
  innerSorts := d.innerSorts

/-- What `Passes` asks of filters and selector. The sources are not in it. -/
structure After (s : Live X) : Prop where
  filters : ∀ h, ∀ k ∈ forYou.filters ++ forYou.postFilters, ∀ q cs st h' r t, (s.outerRun h).leaves.filterRun k q cs st h' = .ok r t →
    ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p
  selector : ∀ h q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t →
    ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p

/-- **`Passes`, with both conditions on sources from the texts.** -/
theorem only_passes {D : Reads X} {s : Live X} (F : FromText Kind.text D s) (A : After s) : SharedTimeline.Passes (onlyWired s) where
  others h ks q h' rs ran e := F.others h ks (only_ran e).1 q h' rs ran (only_ran e).2
  answers h ks q h' rs ran e := answers_of F h ks q h' rs ran (only_ran e).2
  filters := A.filters
  selector := A.selector

/-- **The scoped form of `Passes.others`, and its use.** For `s` itself: posts of For You's answer are posts of its first source. -/
theorem selected_from {D : Reads X} {s : Live X} (d : s.Sound) (F : FromText Kind.text D s) (A : After s) {h : History X Built} {q : Query X}
    {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : s.ForYouDid h q t r) :
    (∀ x ∈ r.selected, ∀ p, x.item ≠ .post p) ∨
    ∃ items, s.ads.only r.query = false ∧ s.Fetched h r.query items ∧ ∀ x ∈ r.selected, ∀ p, x.item = .post p → ∃ y ∈ items, y.item = .post p :=
  SharedTimeline.selected_from (only_sound d) (only_passes F A) (only_did.2 did)

end OuterSource
