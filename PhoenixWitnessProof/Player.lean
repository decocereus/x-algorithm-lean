import PhoenixToFeedProof.Example
import PhoenixWitnessProof.Notes

/-!
A server whose Phoenix plays a script on `Entry.Candidate`.

`Script` says which posts arrive and, for each component, the notes that it leaves. `player` is a Phoenix that does this. It is made up, and it runs none of X's texts for filters, scorers or the selector.
Everything around it is the server of `OuterComposition.Example`: the handler, both parsed runners, the components of For You, `ThunderSource` and `FollowingRepliedUsersHydrator`. The conditions of the
components are the parsed texts of their `enable`.

Nothing here says where a script comes from. `Script.lean` reads it off a run on full posts.
-/
namespace PhoenixWitnessProof
open StageProof RunnerProof
open StageRunner (Ensures)
open WiringProof (Built Works phoenix scoredPosts condition)
open PathProof (Site Live calmRun)
open OuterComposition (FromTexts assembled assembled_meets)
open OuterComposition.Example (U Z Case inner outer site world clients noReplies conditions agrees rest_)
open SharedTimeline (pairOf askedIn liveLinked serverOf server_met)
open ServerProof (Query)
open PhoenixToFeedProof
open PhoenixToFeedProof.Example (pair ends_known after_keep thunder_none)

structure Script where
  /-- The posts that the sources give. -/
  arrived : List Note
  /-- What a filter or the selector keeps, and what a scorer leaves, in this order. -/
  turn : Built → List Note

/-- **The Phoenix that plays `p`.** Its conditions and its query hydrators are those of `OuterComposition.Example.inner`. -/
def player (o : Case) (p : Script) : Works (Query Z) Z := { inner o with
  source := fun k _ => some (if k.type = "PopularPostsSource" then p.arrived.map Note.post else [])
  filter := fun k _ cs => (pick (p.turn k) cs, cs.filter fun x => !(p.turn k).contains (noteOf x))
  score := fun k _ _ => (p.turn k).map fun n => some n.post
  update := fun _ => rescore
  select := fun k _ cs => (pick (p.turn k) cs, cs.filter fun x => !(p.turn k).contains (noteOf x)) }

def playerSite (o : Case) (p : Script) : Site Z := { site o with
  inner := fun _ => player o p
  innerRun := fun _ => calmRun (player o p) }

def playerBase (o : Case) (p : Script) : Live Z := serverOf U (fun _ => noReplies) (playerSite o p)

/-- **The server**, with X's texts of For You in it. -/
def server (o : Case) (p : Script) : Live Z := assembled (fun _ => world o) (fun _ _ => clients o) 1000 (playerBase o p)

/-! ## It meets every assumption on the server -/

theorem base_sound (o : Case) (p : Script) :
    (liveLinked U (playerBase o p)).Sound ∧ ReplyProof.Pair.InPhoenix (fun _ => pairOf U noReplies) (liveLinked U (playerBase o p)) := by
  refine server_met (U := U) (K := fun _ => noReplies) (s := playerSite o p) (fun _ q => ?_) (fun _ k q e => ?_) (fun _ k q e => ?_) (fun _ k mk _ q cs d => ?_) fun _ _ _ _ _ _ m => pick_mem m
  · exact conditions o.adjacent q.isBottomRequest (rest_ o scoredPosts q) o.look o.posts o.ads o.prompts o.answers o.video
  · show (SharedTimeline.Example.text _ _ _ k).getD false = _
    unfold SharedTimeline.Example.text condition
    rw [e]
    exact ReplyProof.Example.text_thunder _ _ _
  · show (SharedTimeline.Example.text _ _ _ k).getD false = _
    unfold SharedTimeline.Example.text condition
    rw [e, ReplyProof.Example.text_reader]
    exact (Bool.and_false _).symm
  · exact congrArg _ (ReplyProof.Example.idle_applies _ (fun _ _ => rfl) q cs d)

/-- **Every assumption of `PhoenixToFeed.request_to_feed` on the server holds**, for every script. -/
theorem met (o : Case) (p : Script) : (liveLinked U (server o p)).Sound ∧ FromTexts OuterComposition.Example.forms (fun _ => world o) (server o p) ∧
    ReplyProof.Pair.InPhoenix (fun _ => pairOf U noReplies) (liveLinked U (server o p)) ∧ SharedTimeline.Quiet (server o p) := by
  have b := base_sound o p
  have m := assembled_meets (W := fun _ => world o) (C := fun _ _ => clients o) (n := 1000) (s := liveLinked U (playerBase o p)) b.1 fun _ => agrees o
  have z : SharedTimeline.Quiet (playerBase o p) := SharedTimeline.server_quiet (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact ⟨m.1, ⟨m.2.sources, m.2.filters, m.2.selector⟩, b.2, ⟨z.outer, z.inner⟩⟩

/-! ## Which components are on -/

/-- Whether the parsed `enable` of a component says yes when the request has no cached posts and every other answer is `false` or the published default. -/
def isOn (k : Built) : Bool := (SharedTimeline.Example.text false false false k).getD false

section
variable (o : Case) (p : Script) {q : Query Z}

theorem on_is (fresh : (askedIn q).cached = false) (k : Built) : (player o p).on k q = isOn k := by
  show (SharedTimeline.Example.text (askedIn q).cached false false k).getD false = _
  rw [fresh]
  rfl

theorem on_list (fresh : (askedIn q).cached = false) (ks : List Built) : ks.filter (fun k => (player o p).on k q) = ks.filter isOn :=
  List.filter_congr fun k _ => on_is o p fresh k
end

/-! ## The query

`ThunderSource` is off for a request with cached posts. A script has no place for that, so the query has to lose them. Each query hydrator of this Phoenix that is on clears the mark, and one is on. -/

abbrev liveCrew (o : Case) (p : Script) : Crew (Query Z) Z Built :=
  phoenix.crew (fun _ => (player o p).queryComp) (fun past k => pair.part (player o p) past k) (fun _ => { unstable := RunnerComposition.sortKeys }) fun _ => false

theorem some_on : (phoenix.query.any fun k => (SharedTimeline.Example.text true false false k).getD false) = true := by decide +kernel

/-- If each step clears the mark, so does the loop. `step` is a variable because a `match` that is written out here is another one than that of `Delivery.hydrateQuery`. -/
theorem cleared (o : Case) (p : Script) {step : Query Z → Delivery.QueryHydrator (Query Z) → Query Z}
    (each : ∀ acc k, (askedIn (step acc (HydrationProof.QueryComp.toDelivery ((player o p).queryComp k)))).cached = false) (ks : List Built) :
    ∀ acc : Query Z, (askedIn acc).cached = false → (askedIn (((ks.map (player o p).queryComp).map HydrationProof.QueryComp.toDelivery).foldl step acc)).cached = false := by
  induction ks with
  | nil => exact fun _ e => e
  | cons k ks ih =>
    intro acc _
    simp only [List.map_cons, List.foldl_cons]
    exact ih _ (each acc k)

theorem fresh_after (o : Case) (p : Script) (ks : List Built) (q : Query Z) (ready : (askedIn q).cached = false ∨ (ks.any fun k => (player o p).on k q) = true) :
    (askedIn (asked (ks.map (player o p).queryComp) q)).cached = false := by
  have e : ((ks.map (player o p).queryComp).map HydrationProof.QueryComp.toDelivery).filter (·.enable q) =
      ((ks.filter fun k => (player o p).on k q).map (player o p).queryComp).map HydrationProof.QueryComp.toDelivery := by
    rw [List.map_map, List.map_map, List.filter_map]
    rfl
  show (askedIn ((((ks.map (player o p).queryComp).map HydrationProof.QueryComp.toDelivery).filter (·.enable q)).foldl _ q)).cached = false
  rw [e]
  rcases ready with fresh | one
  · refine cleared o p ?_ _ q fresh
    exact fun _ _ => rfl
  · obtain ⟨k, mk, on⟩ := List.any_eq_true.mp one
    have mk : k ∈ ks.filter fun k => (player o p).on k q := List.mem_filter.mpr ⟨mk, on⟩
    generalize ks.filter (fun k => (player o p).on k q) = js at mk ⊢
    cases js with
    | nil => exact absurd mk List.not_mem_nil
    | cons j js =>
      simp only [List.map_cons, List.foldl_cons]
      refine cleared o p ?_ js _ ?_
      · exact fun _ _ => rfl
      · rfl

theorem live_ask (o : Case) (p : Script) {list : Team (Query Z) Z → List (HydrationProof.QueryComp (Query Z))} (ks : List Built)
    (e : ∀ h, list ((liveCrew o p).team h) = ks.map (player o p).queryComp) (q : Query Z) (ready : (askedIn q).cached = false ∨ (ks.any fun k => (player o p).on k q) = true) :
    Ensures ((liveCrew o p).ask list q) fun b => (askedIn b).cached = false := by
  intro h b t x
  have x : (RunnerProof.ends false (answered (list ((liveCrew o p).team h)) q) (asked (list ((liveCrew o p).team h)) q) : M (Query Z) Z Built (Query Z)) h = .ok b t := x
  have y : b = asked (ks.map (player o p).queryComp) q := (ends_known x).trans (congrArg (asked · q) (e h))
  rw [y]
  exact fresh_after o p ks q ready

/-- The first round of query hydrators clears the mark, whatever the request says. -/
theorem first_ready (o : Case) (p : Script) (q : Query Z) : (askedIn q).cached = false ∨ (phoenix.query.any fun k => (player o p).on k q) = true := by
  cases c : (askedIn q).cached with
  | false => exact .inl rfl
  | true =>
    refine .inr ?_
    show (phoenix.query.any fun k => (SharedTimeline.Example.text (askedIn q).cached false false k).getD false) = true
    rw [c]
    exact some_on

/-! ## The hydrators keep the notes

One of the late ones runs X's text, `FollowingRepliedUsersHydrator`. It writes a field that is not in a note. -/

theorem live_part (o : Case) (p : Script) (past : Trace (Query Z) Z Built) (k : Built) (q : Query Z) (cs : List Z) (d : HydrationProof.Val (Query Z) Z) :
    ((pair.part (player o p) past k).comp.apply q cs d).map noteOf = cs.map noteOf := by
  unfold ReplyProof.Pair.part
  split
  · exact SharedTimeline.applies_keep (pair.reader past) noteOf (fun _ _ => rfl) q cs d
  · exact congrArg (List.map noteOf) (ReplyProof.Example.idle_applies _ (fun _ _ => rfl) q cs d)

theorem live_after (o : Case) (p : Script) (past : Trace (Query Z) Z Built) (ks : List Built) (S : HydrationProof.Sched (Query Z) Z) (sp : Bool) (q : Query Z) (cs : List Z) :
    (Hydration.after S (ks.map (pair.part (player o p) past)) sp q cs).map noteOf = cs.map noteOf := after_keep noteOf S _ (fun _ m q cs d => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp m
  exact live_part o p past k q cs d) sp q cs

theorem live_hydrate (o : Case) (p : Script) (q : Query Z) (cs : List Z) : Ensures ((liveCrew o p).hydrate q cs) fun b => b.map noteOf = cs.map noteOf := by
  intro h b t x
  have e := ends_known (h := h) x
  exact (congrArg (List.map noteOf) e).trans (live_after o p h phoenix.hydrators _ _ q cs)

theorem live_post (o : Case) (p : Script) (q : Query Z) (cs : List Z) : Ensures ((liveCrew o p).hydratePost q cs) fun b => b.map noteOf = cs.map noteOf := by
  intro h b t x
  have e := ends_known (h := h) x
  exact (congrArg (List.map noteOf) e).trans (live_after o p h phoenix.post _ _ q cs)

/-! ## The join -/

/-- If one component of a list is `PopularPostsSource`, and the others give nothing, then all that comes together is what that one gives. -/
theorem only_popular {β : Type} (ks : List Built) (one : (ks.filter fun k => decide (k.type = "PopularPostsSource")).length = 1) (l : List β) :
    (ks.flatMap fun k => if k.type = "PopularPostsSource" then l else []) = l := by
  have a : (ks.flatMap fun k => if k.type = "PopularPostsSource" then l else []) = (ks.filter fun k => decide (k.type = "PopularPostsSource")).flatMap fun _ => l := by
    clear one
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [List.flatMap_cons, List.filter_cons, ih]
      by_cases e : k.type = "PopularPostsSource"
      · rw [ite_eq_left e, ite_eq_left (decide_eq_true e), List.flatMap_cons]
      · have no : ¬decide (k.type = "PopularPostsSource") = true := by simpa using e
        rw [ite_eq_right e, ite_eq_right no, List.nil_append]
  rw [a]
  generalize (ks.filter fun k => decide (k.type = "PopularPostsSource")) = js at one ⊢
  match js, one with
  | [_], _ => exact List.append_nil l

theorem one_popular : ((phoenix.sources.filter isOn).filter fun k => decide (k.type = "PopularPostsSource")).length = 1 := by decide +kernel

/-- **The join of the server**, with X's text of `ThunderSource` in it. Thunder has no posts here. -/
theorem live_join (o : Case) (p : Script) (q : Query Z) (ks : List Built) : Ensures (StageProof.each (pair.ask (player o p)) (ks.map (sourceCall q)))
    fun rs => (rs.flatMap (·.getD [])).map noteOf = ks.flatMap fun k => if k.type = "PopularPostsSource" then p.arrived else [] := by
  induction ks with
  | nil => exact Ensures.pure rfl
  | cons k ks ih =>
    have one : Ensures (pair.ask (player o p) (sourceCall q k)) fun r => (r.getD []).map noteOf = if k.type = "PopularPostsSource" then p.arrived else [] := by
      show Ensures (StageProof.call _ (if k.type = "ThunderSource" then pair.fetching q else Pure.pure ((player o p).source k q))) _
      refine Ensures.call _ ?_
      split
      · next thunder =>
        intro h r t e
        have no : ¬"ThunderSource" = "PopularPostsSource" := by decide
        have none_ : (r.getD []).map noteOf = [] := congrArg (List.map noteOf) (thunder_none e)
        rw [thunder]
        exact none_.trans (ite_eq_right no).symm
      · refine Ensures.pure ?_
        show (if k.type = "PopularPostsSource" then p.arrived.map Note.post else []).map noteOf = _
        split
        · exact notes_posts _
        · rfl
    show Ensures (pair.ask (player o p) (sourceCall q k) >>= fun v => StageProof.each (pair.ask (player o p)) (ks.map (sourceCall q)) >>= fun rs => Pure.pure (v :: rs)) _
    refine Ensures.bind _ one fun r a => Ensures.bind _ ih fun rs b => Ensures.pure ?_
    show (r.getD [] ++ rs.flatMap (·.getD [])).map noteOf = (if k.type = "PopularPostsSource" then p.arrived else []) ++ ks.flatMap _
    have a : (r.getD []).map noteOf = if k.type = "PopularPostsSource" then p.arrived else [] := a
    have b : (rs.flatMap (·.getD [])).map noteOf = ks.flatMap fun k => if k.type = "PopularPostsSource" then p.arrived else [] := b
    rw [List.map_append, a, b]

end PhoenixWitnessProof
