import VisibilityStageProof.Filters
import VisibilityStageProof.Plain

/-!
# Why two fields are not enough, and a stage that meets the premises

* `accepts_exactly`: what the conversion needs of a post. The action and the flag, which `FilterMissing.failed_through_stage` speaks about, are only a part of it.
* `two_fields_not_enough`: a stage that leaves both fields alone and returns, and whose post the conversion refuses.
* `kept_and_removed`, `one_panics`: twelve hydrators that meet every premise of `stage_returns`, with a post that stays and one that goes after a failed lookup, and the same stage
  with a panic.

The clients and what the eleven others answer are made up. They say nothing about X's services.
-/
namespace VisibilityStage
open TimelineProof (World Val Cand selfV queryV optAct optBool)
open Bridge (Rs)
open FilterMissing (Reads seen broken forYou forYouReply)
open VisibilityTransfer (Shown look look_iff convert convert_exact carried post)
open HydrationProof.Fields (Rec ApplyMay RunsAll)
set_option autoImplicit false

/-! ## What the conversion needs -/

/-- **The conversion accepts a value exactly if** it is a `PostCandidate`, has a reason, and holds an action and a flag that can be read. `seen` has the last part only. -/
theorem accepts_exactly {F : Type} (base : Val → Bridge.Cand F) (v : Val) :
    (∃ b, convert base v = some b) ↔ Post v ∧ (∃ r, view v "visibility_reason" = some r) ∧ ∃ a d, seen v = (some (optAct a), some (optBool d)) := by
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨a, d, r, _⟩ := (convert_exact base v b).mp h
    have s := r.seen
    obtain ⟨fs, e, k⟩ := r
    subst e
    exact ⟨⟨fs, rfl⟩, k.reason, a, d, s⟩
  · rintro ⟨⟨fs, e⟩, ⟨r, hr⟩, a, d, s⟩
    subst e
    exact ⟨_, (convert_exact base _ _).mpr ⟨a, d, ⟨fs, rfl, ⟨congrArg Prod.fst s, ⟨r, hr⟩, congrArg Prod.snd s⟩⟩, rfl⟩⟩

/-- A post without a reason. The two fields are there, and the conversion refuses it. -/
theorem reason_needed {F : Type} (base : Val → Bridge.Cand F) :
    let v : Val := .struct "PostCandidate" [("visibility_action", .none), ("drop_ancillary_posts", .none)]
    seen v = (some (optAct none), some (optBool none)) ∧ convert base v = none := ⟨rfl, rfl⟩

/-- A plain hydrator whose `update` gives a value of another type, with the same fields. Rust's types do not allow it. The type `Hyd Val Val` of the model does. -/
def renaming : HydrationProof.Hyd Val Val where
  hydrate _ cs := some (cs.map fun c => .ok c)
  update c _ := match c with
    | .struct _ fs => .struct "Post" fs
    | v => v

theorem renaming_keeps : (Hydration.Part.one renaming : Hydration.Part Val Val).Keeps seen := by
  show ∀ c x : Val, seen (renaming.update c x) = seen c
  intro c _
  cases c <;> rfl

/-- `VFCandidateHydrator` with a client that fails for every post. -/
abbrev failing : HydrationProof.Hyd Val Val := forYou broken (fun _ => "") (selfV .none .none) (fun _ => true)

abbrev query : Val := queryV 0 false [] []

theorem failing_failed (p : Shown) : Hydration.Failed (.one failing) query ([post p].map Cand.enc) := by
  have a : FilterMissing.answer broken (fun _ => "") (forYouReply broken .none .none 0 false [] [] [post p]) (post p) = .error "" := rfl
  exact ⟨_, FilterMissing.hydrate_answers broken (fun _ => "") .none .none 0 false [] [] [post p], .inr fun _ m => ⟨"", (List.mem_singleton.mp m).trans a⟩⟩

/-- **The two fields alone are not enough.** Both hydrators meet the premise of `FilterMissing.failed_through_stage`, the lookup failed, and the parsed stage returns a post with the same
action and flag as before. The conversion refuses that post, so neither filter decides on it. This is for every earlier pair `p`. What is missing is that each hydrator gives a
`PostCandidate` and leaves the reason in place. -/
theorem two_fields_not_enough {F : Type} (base : Val → Bridge.Cand F) (fm : Bridge.FloatModel F) (fq : Bridge.Query F) (S : HydrationProof.Sched Val Val)
    (s : HydrationProof.St Val Val) (p : Shown) :
    (forYouReply broken .none .none 0 false [] [] [post p]).get 1 = some (.err (.str "down")) ∧
    (Hydration.Part.one renaming : Hydration.Part Val Val).Keeps seen ∧
    ∃ v, Hydration.hydratePost S [.one failing, .one renaming] query ([post p].map Cand.enc) s = .ok (.fut (HydrationProof.cands [v])) s ∧
      seen v = seen (post p).enc ∧ convert base v = none ∧
      toFilters base fm fq (Hydration.hydratePost S [.one failing, .one renaming] query ([post p].map Cand.enc) s) = .refused := by
  have e : Hydration.inOrder query ([post p].map Cand.enc) [.one failing, .one renaming] ([post p].map Cand.enc) = some [.struct "Post" (post p).fields] :=
    (Hydration.failed_left_out [] [.one renaming] (.one failing) query ([post p].map Cand.enc) ([post p].map Cand.enc) (failing_failed p)).trans rfl
  have run : Hydration.hydratePost S [.one failing, .one renaming] query ([post p].map Cand.enc) s =
      .ok (.fut (HydrationProof.cands [.struct "Post" (post p).fields])) s :=
    (post_in_order S [.one failing, .one renaming] query ([post p].map Cand.enc) s).trans
      (congrArg (fun o : Option (List Val) => (.ok (HydrationProof.futOf (o.map HydrationProof.cands)) s : HydrationProof.Res Val Val (HydrationProof.Val Val Val))) e)
  have c : convert base (.struct "Post" (post p).fields) = none := rfl
  exact ⟨rfl, renaming_keeps, _, run, rfl, c, (congrArg (toFilters base fm fq) run).trans ((toFilters_posts base fm fq _ s).trans
    (fromPosts_refused base fm fq (VisibilityTransfer.late_refuses base fm fq List.mem_cons_self ((VisibilityTransfer.refused_exact base _).mp c))))⟩

/-! ## Eleven hydrators with the texts of `others` -/

/-- A plain hydrator with the text `f`, run by the evaluator. It answers `true` for the fields `ws` of every post. -/
def plain (f : Rs) (ws : List String) : Hydration.Part Val Val := .one {
  hydrate := fun _ cs => some (cs.map fun _ => .ok (.struct "PostCandidate" (ws.map fun g => (g, .some (.bool true)))))
  update := runText {} f .none }

/-- A two-phase hydrator that fetches `r` and writes nothing. `none` is a panic. -/
def idle (r : Option (Except String (HydrationProof.Val Val Val))) : Hydration.Part Val Val := .two {
  fetch := fun _ _ => r
  apply := fun _ cs _ => cs
  len := fun _ _ _ => rfl }

theorem plain_ok {f : Rs} {ws : List String} (h : Copies f ws) (aw : ∀ g ∈ ws, g ≠ "await") : Follows (.one f) (plain f ws) :=
  plain_follows h aw {} .none (fun _ => true) _

theorem idle_ok {f : Rs} (m : ∀ rs : List (Rec (Option Val)), ApplyMay f rs rs) (r : Option (Except String (HydrationProof.Val Val Val))) : Follows (.two f) (idle r) := by
  show ∀ (_ : Val) (cs : List Val) (_ : HydrationProof.Val Val Val), (∀ c ∈ cs, Post c) → (∀ c ∈ cs, Post c) ∧ ApplyMay f (cs.map view) (cs.map view)
  exact fun _ cs _ h => ⟨h, m (cs.map view)⟩

/-- Eleven hydrators in X's order. The last one fetches `last`. -/
def company (last : Option (Except String (HydrationProof.Val Val Val))) : List (Hydration.Part Val Val) := [
  plain HydrationProof.Published.adsBrandSafetyVfUpdate ["brand_safety_verdict", "sfa_score", "safety_labels"],
  plain HydrationProof.Published.tweetTypeMetricsUpdate ["tweet_type_metrics"],
  plain HydrationProof.Published.followingRepliedUsersUpdate ["following_replied_user_ids"],
  idle (some (.ok .unit)), idle (some (.ok .unit)), idle (some (.ok .unit)), idle (some (.ok .unit)), idle (some (.ok .unit)),
  plain HydrationProof.Published.ancestorVideoUpdate ["ancestor_has_video"],
  idle (some (.ok .unit)), idle last]

/-- **`Wired others` can be met.** The four plain ones run their text. The seven others write nothing, which their texts allow. -/
theorem company_wired (last : Option (Except String (HydrationProof.Val Val Val))) : Wired others (company last) :=
  Wired.next (plain_ok adsBrandSafety_copies (by decide)) <| Wired.next (plain_ok tweetTypeMetrics_copies (by decide)) <|
  Wired.next (plain_ok followingRepliedUsers_copies (by decide)) <|
  Wired.next (idle_ok (fun _ => RunsAll.stop _ _) _) <| Wired.next (idle_ok (fun _ => RunsAll.stop _ _) _) <| Wired.next (idle_ok (fun _ => RunsAll.stop _ _) _) <|
  Wired.next (idle_ok (fun _ => RunsAll.stop _ _) _) <| Wired.next (idle_ok (fun _ => RunsAll.stop _ _) _) <|
  Wired.next (plain_ok ancestorVideo_copies (by decide)) <|
  Wired.next (idle_ok (fun _ => RunsAll.stop _ _) _) <| Wired.next (idle_ok (fun _ => RunsAll.stop _ _) _) Wired.done

theorem plain_returns (f : Rs) (ws : List String) (q : Val) (cs : List Val) : (plain f ws).comp.fetch q cs ≠ none :=
  fun h => Option.some_ne_none _ (show some _ = none from h)

theorem idle_returns (r : Except String (HydrationProof.Val Val Val)) (q : Val) (cs : List Val) : (idle (some r)).comp.fetch q cs ≠ none :=
  fun h => Option.some_ne_none _ (show some _ = none from h)

theorem company_returns (r : Except String (HydrationProof.Val Val Val)) (q : Val) (cs : List Val) : ∀ p ∈ company (some r), p.comp.fetch q cs ≠ none := by
  intro p m
  simp only [company, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact plain_returns _ _ _ _
    | exact idle_returns _ _ _

/-! ## Three posts -/

/-- Post `i`, which holds `p`. -/
def item (i : Nat) (p : Shown) : Cand :=
  { id := i, inNetwork := some true,
    rest := [("visibility_action", optAct p.1), ("visibility_reason", .none), ("drop_ancillary_posts", optBool p.2), ("ancestor_has_video", .none)] }

/-- Before the stage, post 1 holds nothing. Posts 2 and 3 still hold a `Drop`. -/
def before : List Shown := [(none, none), (some .Drop, none), (some .Drop, none)]
def page : List Cand := [item 1 (none, none), item 2 (some .Drop, none), item 3 (some .Drop, none)]
def afterwards : List Shown := [(none, none), (some .Drop, none), (some .Allow, some false)]

theorem item_look (i : Nat) (p : Shown) : look (item i p).enc = some p :=
  look_iff.mpr ⟨(item i p).fields, rfl, ⟨rfl, ⟨.none, rfl⟩, rfl⟩⟩

theorem page_looks : (page.map Cand.enc).map look = before.map some := by
  show [look (item 1 (none, none)).enc, look (item 2 (some .Drop, none)).enc, look (item 3 (some .Drop, none)).enc] = _
  rw [item_look, item_look, item_look]
  rfl

/-- A client that says `Allow` for post 3 and fails for every other post. -/
def mixed : World := { broken with ask := fun _ is _ _ _ => is.map fun i => (i, if i = 3 then .ok .Allow .none else .err (.str "down")) }

/-- The lookups of posts 1 and 2 fail. Post 3 gets an answer. -/
theorem page_replies :
    (forYouReply mixed .none .none 0 false [] [] page).get 1 = some (.err (.str "down")) ∧
    (forYouReply mixed .none .none 0 false [] [] page).get 2 = some (.err (.str "down")) ∧
    (forYouReply mixed .none .none 0 false [] [] page).get 3 = some (.ok .Allow .none) := ⟨rfl, rfl, rfl⟩

theorem page_after : afterStage mixed .none .none (fun _ => true) 0 false [] [] page before = afterwards := rfl

theorem three {α : Type} {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := ⟨_, _, _, List.eq_getElem_of_length_eq_three l h⟩

section
variable {F : Type} (base : Val → Bridge.Cand F) (fm : Bridge.FloatModel F) (fq : Bridge.Query F) (S : HydrationProof.Sched Val Val) (s : HydrationProof.St Val Val)

/-- **One stage, two failed lookups, one post kept and one removed.** Post 1 held nothing and stays. Post 2 still held a `Drop` and goes. Post 3 held one too, but its lookup was
answered with `Allow`, and it stays. -/
theorem kept_and_removed : ∃ v₁ v₂ v₃,
    Hydration.hydratePost S (hydrators mixed (fun _ => "") .none .none (fun _ => true) (company (some (.ok .unit)))) query (page.map Cand.enc) s =
      .ok (.fut (HydrationProof.cands [v₁, v₂, v₃])) s ∧
    [v₁, v₂, v₃].map look = afterwards.map some ∧
    toFilters base fm fq (Hydration.hydratePost S (hydrators mixed (fun _ => "") .none .none (fun _ => true) (company (some (.ok .unit)))) query (page.map Cand.enc) s) =
      .filtered [(carried base v₁ none none).enc, (carried base v₃ (some .Allow) (some false)).enc] [(carried base v₂ (some .Drop) none).enc] := by
  obtain ⟨out, run, l, f⟩ := stage_returns mixed (fun _ => "") .none .none (fun _ => true) 0 false [] [] base fm fq (company_wired (some (.ok .unit))) S s page before
    page_looks fun p m _ => company_returns (.ok .unit) query (page.map Cand.enc) p m
  rw [page_after] at l f
  obtain ⟨v₁, v₂, v₃, e⟩ := three (show out.length = 3 from VisibilityTransfer.looks_length l)
  subst e
  exact ⟨v₁, v₂, v₃, run, l, f⟩

/-- **The same stage with a panic.** The last hydrator panics, although it has nothing to do with visibility. There is no list, and no filter runs. -/
theorem one_panics :
    Hydration.hydratePost S (hydrators mixed (fun _ => "") .none .none (fun _ => true) (company none)) query (page.map Cand.enc) s = .ok .futPanic s ∧
    toFilters base fm fq (Hydration.hydratePost S (hydrators mixed (fun _ => "") .none .none (fun _ => true) (company none)) query (page.map Cand.enc) s) = .panicked :=
  stage_panics mixed (fun _ => "") .none .none (fun _ => true) 0 false [] [] base fm fq S s page
    (List.mem_of_getElem? (show (company none)[10]? = some (idle none) from rfl)) rfl rfl
end

/-- The evaluator does run the text: the `update` of `AncestorVideoHydrator` sets its field. -/
theorem video_written : view (runText {} HydrationProof.Published.ancestorVideoUpdate .none (item 1 (none, none)).enc
    (.struct "PostCandidate" [("ancestor_has_video", .some (.bool true))])) "ancestor_has_video" = some (.some (.bool true)) := rfl

end VisibilityStage
