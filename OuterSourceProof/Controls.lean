import OuterSourceProof.Finished
import OuterSourceProof.Lost

/-!
What the theorems on the pushed post do not say, shown by the server of `Example.lean`.
-/
namespace OuterSource.Example
open ServerProof (Query FeedItem)
open WiringProof PathProof
open ForYou
open SharedTimeline.Example (Z)
open OuterFilter.Example (reads)

/-! ## The premises of `lost` can be met -/

theorem tells : forms.Tells := by
  intro p tag v e
  have l : forms.hold "Item::PushToHome" (pushedV p) = .timeline (.con "Item::PushToHome" (.int p.post)) := rfl
  rw [l] at e
  unfold forms at e
  dsimp only at e
  split at e
  · cases e
  · injection e with e; injection e with e; exact e.symm
  · injection e with e; injection e with e; exact e.symm

theorem carousel (v : List Z) (p : Pushed) : base.carousel v ≠ forms.hold "Item::PushToHome" (pushedV p) := fun e => by cases e

/-- The selector gives only payloads that it got. -/
theorem payloads (h : ServerProof.History Z Built) (q : Query Z) (cs : List (FeedItem Z)) (h' : StageProof.Trace (Query Z) (FeedItem Z) Built) (r : List (FeedItem Z) × List (FeedItem Z))
    (t : StageProof.Trace (Query Z) (FeedItem Z) Built) (e : (base.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t) : ∀ x ∈ r.1, ∃ y ∈ cs, y.item = x.item := by
  injection e with e _
  subst e
  intro x mx
  have a : x.item ∈ (OuterFilter.numbered _).map (·.item) := List.mem_map_of_mem mx
  rw [OuterFilter.numbered_items] at a
  obtain ⟨y, my, e⟩ := List.mem_map.1 a
  refine ⟨y, ?_, e⟩
  rcases List.mem_append.1 my with my | my
  · rcases List.mem_append.1 my with my | my
    · exact (List.mem_filter.1 (List.mem_of_mem_take my)).1
    · exact (List.mem_filter.1 my).1
  · exact (List.mem_filter.1 (List.mem_of_mem_drop my)).1

/-- **`lost` for each finished request to this server**, if the lookup does not find the post. `finished` is one. -/
theorem lost_here {look : Look} (no : look ≠ .found) {h : ServerProof.History Z Built} {q : Query Z} {t : StageProof.Trace (Query Z) (FeedItem Z) Built} {r : Delivery.Result (Query Z) (FeedItem Z)}
    (did : (server look).ForYouDid h q t r) {id : Nat} (pushed : r.query.pushToHomePostId = some id) : ∀ x ∈ r.selected, ¬ Copy id x ∧ ¬ forms.IsPush x := by
  refine OuterSource.lost base_sound runs push_enable tells carousel (payloads h) did pushed fun _ m c e there => ?_
  cases look with
  | found => exact no rfl
  | missing => injection e with e; subst e; simp [lookup] at there
  | absent => injection e with e; subst e; cases there
  | failed => injection e with e; subst e; simp [lookup] at there
  | panics => cases e
  | never => cases e

/-- **No answer at all if the lookup panics or never ends.** -/
theorem no_answer {look : Look} (bad : look = .panics ∨ look = .never) {h : ServerProof.History Z Built} {q : Query Z} {t : StageProof.Trace (Query Z) (FeedItem Z) Built}
    {r : Delivery.Result (Query Z) (FeedItem Z)} (did : (server look).ForYouDid h q t r) : r.query.pushToHomePostId = none := by
  cases on : r.query.pushToHomePostId with
  | none => rfl
  | some id =>
    exfalso
    obtain ⟨k, mk, tk⟩ : ∃ k ∈ forYou.sources, k.type = "PushToHomeSource" := by decide +kernel
    have act : (base.outer h).on k r.query = true := by
      have a := push_enable k tk r.query
      rw [same_enable, OuterFilter.push_on] at a
      exact (OuterFilter.gives_inj a).symm.trans (by unfold OuterFilter.pushOn; rw [on]; rfl)
    obtain ⟨_, x, e⟩ := unanswered (kind := .push) mk (by rw [tk]; rfl) did act
    have asks : (forms.asked r.query).pushedPost = some id := on
    change OuterSource.pushed _ _ = _ at e
    unfold OuterSource.pushed at e
    rw [asks] at e
    rcases bad with rfl | rfl <;> cases e

/-! ## A selector that makes a push item -/

/-- The server `s`, whose selector puts `y` in front of what it chose. -/
def inserts (y : FeedItem Z) (s : Live Z) : Live Z := { s with
  outerRun := fun h => { s.outerRun h with leaves := { (s.outerRun h).leaves with
    selectorRun := fun k q cs h' => match (s.outerRun h).leaves.selectorRun k q cs h' with | .ok r t => .ok (y :: r.1, r.2) t | o => o } } }

/-- A push item for post 6 that no source gave. -/
def forged : FeedItem Z := forms.feed { piece := .push ⟨6, 12, 0, 0, []⟩ }

def forger : Live Z := inserts forged (server .missing)

theorem inserts_sound {y : FeedItem Z} {s : Live Z} (d : s.Sound) : (inserts y s).Sound where
  outer h := let d := d.outer h; ⟨d.filterOn, d.scorerOn, d.selectorOn, d.sourceOn, d.queryOn, d.partOn⟩
  inner := d.inner
  join := d.join
  enable := d.enable
  outerSorts := d.outerSorts
  innerSorts := d.innerSorts

theorem forger_sound : forger.Sound := inserts_sound (met .missing).1

/-- It makes no post, so it meets the premise of `pushed_request`. -/
theorem forger_posts (h : ServerProof.History Z Built) (q : Query Z) (cs : List (FeedItem Z)) (h' : StageProof.Trace (Query Z) (FeedItem Z) Built) (r : List (FeedItem Z) × List (FeedItem Z))
    (t : StageProof.Trace (Query Z) (FeedItem Z) Built) (e : (forger.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t) : ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p := by
  injection e with e _
  subst e
  intro x mx p hx
  rcases List.mem_cons.1 mx with rfl | mx
  · cases hx
  · exact selects q cs x mx p hx

/-- What it answers when the request names post 6 and the lookup finds nothing. -/
def forgery : Option (List (Int × String × Int) × Option Nat) := match forger.server.stages (asked (some 6)) [] with
  | .ok a _ => some (a.selected.map shown, a.query.pushToHomePostId)
  | _ => none

-- As in `Finished.lean`, this takes the kernel some gigabytes.
theorem forgery_is : forgery = some ((0, "Item::PushToHome", 6) :: without6, some 6) := by decide +kernel

/-- **A finished request with a push item for post 6, though the lookup found nothing.** The server meets every premise of `pushed_request`: its sources and filters are X's texts, and its selector
makes no posts. So that theorem does not rule out a push item, and `lost` has to ask more of the selector. -/
theorem forged_push : (∀ h, OuterFilter.FromText (reads false) (forger.outer h).on (forger.outerRun h).leaves) ∧ FromText Kind.text forms forger ∧ After forger ∧
    ∃ t r, forger.ForYouDid [] (asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧ (∀ x ∈ r.selected, ¬ Copy 6 x) ∧ r.selected.map shown = (0, "Item::PushToHome", 6) :: without6 := by
  have T : ∀ h, OuterFilter.FromText (reads false) (forger.outer h).on (forger.outerRun h).leaves := fun h => ⟨((met .missing).2.2.2.1 h).body, ((met .missing).2.2.2.1 h).on⟩
  refine ⟨T, (met .missing).2.1, after T forger_posts, ?_⟩
  have e := forgery_is
  unfold forgery at e
  split at e
  · next a t done =>
    obtain ⟨u, r, did, rfl, -⟩ := Live.for_you_did forger_sound done
    have e := Option.some.inj e
    have on : r.query.pushToHomePostId = some 6 := congrArg (·.2) e
    obtain ⟨_, -, -, -, -, none_⟩ := pushed_request (T []) (met .missing).2.1 push_enable (forger_posts []) did on
    exact ⟨u, r, did, on, none_, congrArg (·.1) e⟩
  · cases e

/-! ## Other items that have the post -/

/-- Post 6 as an ordinary post, a plain repost of it, an answer to it with post 6 as its ancestor, an ad for it, and a carousel. -/
def around6 : List (FeedItem Z) := [⟨0, .post { tweetId := 6, authorId := 12 }⟩, ⟨0, .post { tweetId := 7, authorId := 13, retweetedTweetId := 6 }⟩,
  ⟨0, .post { tweetId := 8, authorId := 14, inReplyToTweetId := 6, ancestors := [6] }⟩, ⟨0, .other (.candidate { tweetId := 6, authorId := 900 })⟩, ⟨0, .other (.other ())⟩]

/-- **The filter takes out the first two and leaves the rest.** So the feed can still have post 6 above an answer to it, as an ad, or in a carousel, also when the lookup found nothing. -/
theorem still_there : let e := OuterFilter.early (reads false) (asked (some 6)) around6
    e.1.map shown = [(0, "post", 8), (0, "ad", 6), (0, "?", 0)] ∧ e.2.map shown = [(0, "post", 6), (0, "post", 7)] ∧
    (e.1.filterMap OuterFilter.postOf).map (·.ancestors) = [[6]] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end OuterSource.Example
