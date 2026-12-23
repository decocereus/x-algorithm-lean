import OuterFilterProof.Passes
import SharedTimelineProof.Example

/-!
A server whose filters of For You give what the three texts give, and requests to it that the kernel runs.

The rest is the server of `SharedTimeline.Example`: X's texts for the method, both pipelines and the source between them, and made-up components. `AdsSource` gives an ad of
account 900 and one of account 10, who wrote post 1. The selector puts the ads after the first post and numbers the places. It is made up too: X's blender is not here.
Phoenix's filters do nothing here. In the release its `PreviouslyServedPostsFilter` would already have dropped a served post (`notes/OuterFilters.md`).
-/
namespace OuterFilter.Example
open ServerProof (Query FeedItem requestV)
open WiringProof PathProof RouteProof
open ForYou
open SharedTimeline (askedIn pairOf serverOf server_met)
open SharedTimeline.Example (Z knobs U more text_first)
open ReplyProof.Example (text_thunder text_reader)

/-- An ad is a candidate. `EnableAdAdjacentServedFilter` is `adj`, and the other switch is as published. -/
def reads (adj : Bool) : Reads Z where
  ad | .candidate c => some ⟨c.tweetId, c.authorId⟩ | _ => none
  avoid p := p.brandSafetyVerdict == 4
  refuses _ _ _ := false
  flag _ p := if p = "EnableAdAdjacentServedFilter" then adj else true
  context s := if s = "launch" then "RequestContext::Launch" else "RequestContext::Other"

/-- The fields and switches that `enable` reads. -/
def store (adj bottom : Bool) : Store where
  field f := .ofBool (f == "is_bottom_request" && bottom)
  switch p := if p = "EnableAdAdjacentServedFilter" then .ofBool adj else (Activation.published p).getD (.ofBool false)

/-- What else it reads: the pushed post, and the context of the request. -/
def rest_ (R : Reads Z) (k : Built) (q : Query Z) : Bool :=
  if k.type = "PushToHomeDedupFilter" then pushOn q else k.type = "AdAdjacentServedFilter" && quiet.contains (R.context q.requestContext)

def text (adj bottom rest : Bool) (k : Built) : Option Bool := (condition k).bind ((store adj bottom).enabled fun _ => .ofBool rest)

/-- The components of For You. The three filters are the functions that their texts give on every feed (`organic_text`, `push_text`, `adjacent_enough`), so that the kernel need not
run the evaluator inside the evaluator. `runs` says that these are the texts. -/
def outer (adj : Bool) : Works (Query Z) (FeedItem Z) := { SharedTimeline.Example.works (FeedItem Z) with
  store q := store adj q.isBottomRequest
  other k q _ := .ofBool (rest_ (reads adj) k q)
  on k q := (text adj q.isBottomRequest (rest_ (reads adj) k q) k).getD false
  on_text k c q b h e := by simp only [text, h, Option.bind_some, e, Option.getD_some]
  flag f q := f == "is_bottom_request" && q.isBottomRequest
  flag_store f q b h := by injection h with h; injection h
  source := fun k _ => some (if k.type = "PromptsSource" then [⟨7, .other (.other ())⟩]
    else if k.type = "AdsSource" then [⟨0, .other (.candidate { tweetId := 100, authorId := 900 })⟩, ⟨0, .other (.candidate { tweetId := 101, authorId := 10 })⟩] else [])
  filter := fun k q cs => if k.type = "OrganicSameAuthorAdFilter" then organic (reads adj) cs else if k.type = "PushToHomeDedupFilter" then push_ q cs
    else if k.type = "AdAdjacentServedFilter" then adjacent (reads adj) q cs else (cs, [])
  select := fun _ _ cs =>
    let ads := cs.filter (isAd (reads adj))
    let others := cs.filter (!isAd (reads adj) ·)
    (numbered (others.take 1 ++ ads ++ others.drop 1), []) }

def site (adj : Bool) : Site Z := { SharedTimeline.Example.site with outer := fun _ => outer adj, outerRun := fun _ => calmRun (outer adj) }
def server (adj : Bool) : Live Z := serverOf U (fun _ => knobs) (site adj)

/-- The items in the answer of `get_for_you_feed`, from its text: position, kind and ID. Account 5 asks. -/
def feed (adj : Bool) (p : Entry.ProtoQuery) : Option (List (Int × String × Int)) :=
  match ServerProof.run ((server adj).server.world 6) ServerProof.Src.forYouHandler [(server adj).server.server, requestV (.other ()) (some { p with viewerId := 5 }) none] [] with
  | .ok (.ok (.struct "Response" ((_, .struct "ForYouFeedResponse" ((_, v) :: _)) :: _)), _) _ =>
    (ServerProof.asItems v).map (·.map fun i => (i.position, match i.item with
      | .post p => ("post", p.tweetId) | .other (.candidate c) => ("ad", c.tweetId) | .other _ => ("other", 0) | _ => ("?", 0)))
  | _ => none

/-- The entry IDs of the timeline in the answer of `get_for_you_feed_urt`, from its text, from top to bottom. -/
def timeline (adj : Bool) (p : Entry.ProtoQuery) : Option (List String) :=
  match OutputProof.Linked.settled U [] (ServerProof.run ((server adj).server.world 6) ServerProof.Src.forYouUrtHandler
    [(server adj).server.server, requestV (.other ()) (some { p with viewerId := 5 }) none] []) with
  | .ok (.ok (.struct "Response" ((_, .struct _ ((_, .con "bytes" (.ext (.timeline (.struct "TimelineResponse" [_, (_, .struct "Timeline" [_, (_, .list is), _, _])])))) :: _)) :: _)), _) _ =>
    match is.getLast? with
    | some (.con "TimelineInstruction::AddEntries" (.struct _ [(_, .list es)])) => es.mapM fun | .struct _ ((_, .str id) :: _) => some id | _ => none
    | _ => none
  | _ => none

/-! ## It is one of the servers that the theorems are about -/

/-- The conditions, for all values of what they read. -/
theorem conditions (adj bottom rest : Bool) : ∀ k ∈ forYou.filters ++ forYou.postFilters, (text adj bottom rest k).getD false =
    if k.type = "OrganicSameAuthorAdFilter" then true else if k.type = "PushToHomeDedupFilter" then rest else adj && !bottom && !rest := by
  cases adj <;> cases bottom <;> cases rest <;> decide +kernel

theorem by_type {k k' : Built} (e : k.type = k'.type) (adj bottom rest : Bool) : text adj bottom rest k = text adj bottom rest k' := by unfold text condition; rw [e]

/-- **The three filters are the texts, and are on when the texts of `enable` say so.** -/
theorem runs (adj : Bool) : FromText (reads adj) (outer adj).on (outer adj).leaves where
  body k f e known q cs st h r t ran := by
    injection ran with ran _
    change (if k.type = _ then _ else if k.type = _ then _ else if k.type = _ then _ else _) = r at ran
    refine ⟨enough cs, ?_⟩
    unfold textOf at known
    split at known
    · next t => cases known; rw [ite_eq_left t] at ran; rw [← ran]; exact organic_text ..
    split at known
    · next n t => cases known; rw [ite_eq_right n, ite_eq_left t] at ran; rw [← ran]; exact push_text ..
    split at known
    · next n n' t => cases known; rw [ite_eq_right n, ite_eq_right n', ite_eq_left t] at ran; rw [← ran]; exact adjacent_enough _ _ _ (Nat.le_refl _)
    · cases known
  on k f e known q := by
    show _ = Ran.gives ((text adj q.isBottomRequest (rest_ (reads adj) k q) k).getD false)
    have as_ {type : String} (t : k.type = type) (m : type ∈ (forYou.filters ++ forYou.postFilters).map (·.type)) (rest : Bool) :
        (text adj q.isBottomRequest rest k).getD false = if type = "OrganicSameAuthorAdFilter" then true else if type = "PushToHomeDedupFilter" then rest else adj && !q.isBottomRequest && !rest := by
      obtain ⟨k', mk, e'⟩ := List.mem_map.1 m
      rw [by_type (t.trans e'.symm), conditions _ _ _ k' mk, e']
    unfold textOf at known
    split at known
    · next t => cases known; rw [organic_on, as_ t (by decide +kernel)]; rfl
    split at known
    · next t => cases known; rw [push_on, as_ t (by decide +kernel)]; unfold rest_; rw [t]; rfl
    split at known
    · next t => cases known; rw [adjacent_on, as_ t (by decide +kernel)]; unfold rest_; rw [t]; rfl
    · cases known

/-- **Every assumption can be met together**: this server is `Sound`, its filters are the three texts, and it meets `Passes` and `NoNew`. -/
theorem met (adj : Bool) : (server adj).Sound ∧ (∀ h, FromText (reads adj) ((server adj).outer h).on ((server adj).outerRun h).leaves) ∧ SharedTimeline.Passes (server adj) ∧
    ∀ h, NetworkProof.NoNew (((server adj).outer h).pipeline forYou) NetworkProof.IsPost := by
  have chosen (q : Query Z) (cs : List (FeedItem Z)) : ∀ x ∈ ((outer adj).select forYou.selector q cs).1, ∃ y ∈ cs, y.item = x.item := by
    intro x mx
    have a : x.item ∈ (numbered _).map (·.item) := List.mem_map_of_mem mx
    rw [numbered_items] at a
    obtain ⟨y, my, e⟩ := List.mem_map.1 a
    refine ⟨y, ?_, e⟩
    rcases List.mem_append.1 my with my | my
    · rcases List.mem_append.1 my with my | my
      · exact (List.mem_filter.1 (List.mem_of_mem_take my)).1
      · exact (List.mem_filter.1 my).1
    · exact (List.mem_filter.1 (List.mem_of_mem_drop my)).1
  refine ⟨?_, fun _ => runs adj, server_passes (fun _ => runs adj) (fun _ k q items _ e x mx p hx => ?_) (fun _ q cs x mx p hx => ?_), fun _ => noNew (runs adj) fun q cs x mx i is => ?_⟩
  · refine (server_met (U := U) (K := fun _ => knobs) (s := site adj) (fun _ q => ?_) (fun _ k q e => ?_) (fun _ k q e => ?_) (fun _ k mk _ q cs o => ?_) fun _ _ _ _ _ _ h => h).1
    · show (text adj q.isBottomRequest (rest_ (reads adj) scoredPosts q) scoredPosts).getD false = true
      generalize q.isBottomRequest = b; generalize rest_ _ _ _ = r
      cases adj <;> cases b <;> cases r <;> decide +kernel
    · show (SharedTimeline.Example.text _ _ _ k).getD false = _
      unfold SharedTimeline.Example.text condition
      rw [e]
      exact text_thunder _ _ _
    · show (SharedTimeline.Example.text _ _ _ k).getD false = _
      unfold SharedTimeline.Example.text condition more
      rw [e, text_reader, ite_eq_left rfl]
      rfl
    · have part : SharedTimeline.Example.inner.hydrator k = (SharedTimeline.Example.works Z).hydrator k := by
        show withEnable _ (ite _ _ _) = _
        rw [ite_eq_right (ReplyProof.one_writer.2.2.2 k mk)]
        rfl
      show List.map _ ((SharedTimeline.Example.inner.hydrator k).comp.apply q cs o) = _
      rw [part]
      exact congrArg _ (ReplyProof.Example.idle_applies _ (fun _ _ => rfl) q cs o)
  · change (some (ite _ _ (ite _ _ _)) : Option (List (FeedItem Z))) = some items at e
    injection e with e
    subst e
    split at mx
    · rw [List.mem_singleton.1 mx] at hx; cases hx
    split at mx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mx
      rcases mx with rfl | rfl <;> cases hx
    · cases mx
  · obtain ⟨y, my, e⟩ := chosen q cs x mx
    exact ⟨y, my, e.trans hx⟩
  · obtain ⟨y, my, e⟩ := chosen q cs x mx
    obtain ⟨p, hp, hi⟩ := is
    exact ⟨y, my, p, e.trans hp, hi⟩

/-! ## The condition on whole items fails -/

/-- What the selector gives in `switched_on` (`Requests.lean`), cut to the first four items. -/
def choice : List (FeedItem Z) := [⟨0, .post { tweetId := 1 }⟩, ⟨1, .other (.candidate { tweetId := 100, authorId := 900 })⟩, ⟨2, .post { tweetId := 5 }⟩, ⟨3, .post { tweetId := 6 }⟩]

/-- There is a post at position 1. -/
def second (cs : List (FeedItem Z)) : Bool := cs.any fun i => i.position == 1 && (postOf i).isSome

/-- **The condition that `Passes` once had is false for the release**, whether the switch is on or not, as it does not ask if a filter is on. The third filter keeps post 6 and
gives it position 1, and no item that it got was that. The conditions on payloads hold for the same server (`met`). -/
theorem not_whole (adj : Bool) : ¬ WholeItems (server adj) := by
  intro all
  obtain ⟨k, mk, tk⟩ := List.mem_map.1 (show "AdAdjacentServedFilter" ∈ (forYou.filters ++ forYou.postFilters).map (·.type) by decide +kernel)
  let q : Query Z := Small.queryOf (.other ()) [1]
  have sub : ∀ c ∈ ((outer adj).filter k q choice).1, c ∈ choice := all [] k mk q choice "" [] _ [] rfl
  rw [(runs adj).adjacent tk (q := q) (cs := choice) (r := (outer adj).filter k q choice) (st := "") (h := []) (t := []) rfl] at sub
  have yes : second (adjacent (reads adj) q choice).1 = true := by cases adj <;> decide +kernel
  have no : second choice = false := by decide +kernel
  obtain ⟨i, mi, hi⟩ := List.any_eq_true.1 yes
  have yes : second choice = true := List.any_eq_true.2 ⟨i, sub i mi, hi⟩
  rw [no] at yes
  cases yes

end OuterFilter.Example
