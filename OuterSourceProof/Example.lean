import OuterSourceProof.Path
import OuterSourceProof.Into
import OuterSourceProof.Push
import OuterFilterProof.Example

/-!
A server in which the seven sources and the three filters of For You run X's texts, and requests to it.

The rest is the server of `OuterFilter.Example`: X's texts for the method, both pipelines and `ScoredPostsSource`, and made-up components. The clients are made up too. All seven sources
are on. `Look` is what the service answers for the pushed post, so the same request can be followed when the post is there and when it is not.
-/
namespace OuterSource.Example
open ServerProof (Query FeedItem)
open WiringProof PathProof RouteProof
open StageProof (sourceCall)
open ForYou
open SharedTimeline (pairOf serverOf server_met)
open SharedTimeline.Example (Z knobs U)
open OuterFilter.Example (reads)

/-- The answer of the core data service for the pushed post. -/
inductive Look | found | missing | absent | failed | panics | never
  deriving DecidableEq, Repr

/-- The clients. The recommendation service gives four users, and one frame of two can be fetched. -/
def clients (look : Look) : Clients where
  ads _ _ := .gave (.ok [.int 100, .int 101])
  recommend _ := .gave (.ok ([.int 31, .int 32, .int 33, .int 34], .unit))
  injections _ := .gave (.ok [.str "prompt"])
  serialize v := .ok v
  core ids := match look with
    | .found => .gave (ids.map fun i => (i, .ok (some { author := 12 })))
    | .missing => .gave (ids.map fun i => (i, .ok none))
    | .absent => .gave []
    | .failed => .gave (ids.map fun i => (i, .error (.str "down")))
    | .panics => .panics
    | .never => .never
  replies _ _ _ _ := .gave (.ok [some 21, some 12, none, some 22, some 23, some 24])
  strato _ _ _ := .gave (.ok (some ("card", 80)))
  jetfuel _ _ _ := .gave (.error (.str "down"))
  eligible := [{ route := "scores", height := none, placement := .pinned 1 }, { route := "tasks", height := some 120, placement := .atSlot 4 }]

/-- How this server writes the items: an ad is a candidate of account 900, and any other one keeps its kind and, for a pushed post, its ID. -/
def forms : Reads Z where
  hold tag v := match v with
    | .int n => .candidate { tweetId := n.toNat, authorId := 900 }
    | .struct _ ((_, .int id) :: _) => .timeline (.con tag (.int id))
    | _ => .timeline (.con tag (.int 0))
  post v := match v with | .struct _ ((_, .int id) :: _) => { tweetId := id.toNat } | _ => {}
  dsp _ := { google := none }
  enabled _ _ := false
  cursor _ := .unit
  history _ := []

/-! ## The conditions -/

/-- The switches and fields under which all seven sources are on. The others are as published. -/
def store (bottom : Bool) : Store where
  field f := .ofBool (f == "who_to_follow_eligible" || f == "feed_survey_eligible" || f == "is_bottom_request" && bottom)
  switch p := if ["EnableAdsSource", "EnableWhoToFollowModule", "EnablePrompts", "EnableFeedSurvey"].contains p then .ofBool true else (Activation.published p).getD (.ofBool false)

/-- What else the conditions read: the pushed post, the frames, and the context of the request. -/
def rest_ (k : Built) (q : Query Z) : Bool :=
  if k.type = "PushToHomeSource" ∨ k.type = "PushToHomeDedupFilter" then OuterFilter.pushOn q
  else if k.type = "JetfuelFrameSource" ∨ k.type = "JetfuelDirectFrameSource" then true
  else k.type = "AdAdjacentServedFilter" && OuterFilter.quiet.contains ((reads false).context q.requestContext)

def text (bottom rest : Bool) (k : Built) : Option Bool := (condition k).bind ((store bottom).enabled fun _ => .ofBool rest)

/-- The components of For You outside the seven sources. A component that is no source of For You would give a post if it were asked. -/
def outer : Works (Query Z) (FeedItem Z) := { OuterFilter.Example.outer false with
  store q := store q.isBottomRequest
  other k q _ := .ofBool (rest_ k q)
  on k q := (text q.isBottomRequest (rest_ k q) k).getD false
  on_text k c q b h e := by simp only [text, h, Option.bind_some, e, Option.getD_some]
  flag f q := f == "who_to_follow_eligible" || f == "feed_survey_eligible" || f == "is_bottom_request" && q.isBottomRequest
  flag_store f q b h := by injection h with h; injection h
  source := fun k _ => some (if k ∈ forYou.sources then [] else [⟨0, .post { tweetId := 9 }⟩]) }

def site : Site Z := { SharedTimeline.Example.site with outer := fun _ => outer, outerRun := fun _ => calmRun outer }
def base : Live Z := serverOf U (fun _ => knobs) site

/-- **The server.** `T` is the table of texts, X's or edited ones. -/
def server (look : Look) (T : Kind → Bridge.Rs := Kind.text) : Live Z := withTexts T forms (fun _ _ => clients look) false base

/-! ## It meets every assumption -/

theorem conditions (bottom rest : Bool) : (text bottom rest scoredPosts).getD false = true ∧ (∀ k ∈ forYou.filters ++ forYou.postFilters, (text bottom rest k).getD false =
    if k.type = "OrganicSameAuthorAdFilter" then true else if k.type = "PushToHomeDedupFilter" then rest else false) ∧
    ∀ k ∈ forYou.sources, (text bottom rest k).getD false = if k.type = "PushToHomeSource" ∨ k.type = "JetfuelFrameSource" ∨ k.type = "JetfuelDirectFrameSource" then rest else true := by
  cases bottom <;> cases rest <;> decide +kernel

theorem by_type {k k' : Built} (e : k.type = k'.type) (bottom rest : Bool) : text bottom rest k = text bottom rest k' := by unfold text condition; rw [e]

/-- The filters are X's texts. -/
theorem runs : OuterFilter.FromText (reads false) outer.on outer.leaves where
  body := (OuterFilter.Example.runs false).body
  on k f e known q := by
    show _ = OuterFilter.Ran.gives ((text q.isBottomRequest (rest_ k q) k).getD false)
    have as_ {type : String} (t : k.type = type) (m : type ∈ (forYou.filters ++ forYou.postFilters).map (·.type)) (rest : Bool) :
        (text q.isBottomRequest rest k).getD false = if type = "OrganicSameAuthorAdFilter" then true else if type = "PushToHomeDedupFilter" then rest else false := by
      obtain ⟨k', mk, e'⟩ := List.mem_map.1 m
      rw [by_type (t.trans e'.symm), (conditions _ _).2.1 k' mk, e']
    unfold OuterFilter.textOf at known
    split at known
    · next t => cases known; rw [OuterFilter.organic_on, as_ t (by decide +kernel)]; rfl
    split at known
    · next t => cases known; rw [OuterFilter.push_on, as_ t (by decide +kernel)]; unfold rest_; rw [t]; rfl
    split at known
    · next t => cases known; rw [OuterFilter.adjacent_on, as_ t (by decide +kernel)]; unfold OuterFilter.adjacentOn OuterFilter.Example.reads; rfl
    · cases known

/-- The push source is on when its text says so. -/
theorem push_enable (k : Built) (e : k.type = "PushToHomeSource") (q : Query Z) : OuterFilter.runEnable (reads false) Activation.Src.PushToHomeSource q = .gives (outer.on k q) := by
  rw [same_enable, OuterFilter.push_on]
  obtain ⟨k', mk, e'⟩ : ∃ k' ∈ forYou.sources, k'.type = "PushToHomeSource" := by decide +kernel
  show _ = OuterFilter.Ran.gives ((text q.isBottomRequest (rest_ k q) k).getD false)
  rw [by_type (e.trans e'.symm), (conditions _ _).2.2 k' mk, e']
  unfold rest_
  rw [e]
  rfl

theorem selects (q : Query Z) (cs : List (FeedItem Z)) : ∀ x ∈ (outer.select forYou.selector q cs).1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p :=
  fun x mx p hx => (OuterFilter.Example.met false).2.2.1.selector [] q cs [] (outer.select forYou.selector q cs) [] rfl x mx p hx

theorem base_sound : base.Sound := by
  refine (server_met (U := U) (K := fun _ => knobs) (s := site) (fun _ q => ?_) (fun _ k q e => ?_) (fun _ k q e => ?_) (fun _ k mk _ q cs o => ?_) fun _ _ _ _ _ _ h => h).1
  · exact (conditions q.isBottomRequest (rest_ scoredPosts q)).1
  · show (SharedTimeline.Example.text _ _ _ k).getD false = _
    unfold SharedTimeline.Example.text condition
    rw [e]
    exact ReplyProof.Example.text_thunder _ _ _
  · show (SharedTimeline.Example.text _ _ _ k).getD false = _
    unfold SharedTimeline.Example.text condition SharedTimeline.Example.more
    rw [e, ReplyProof.Example.text_reader, ite_eq_left rfl]
    rfl
  · have part : SharedTimeline.Example.inner.hydrator k = (SharedTimeline.Example.works Z).hydrator k := by
      show withEnable _ (ite _ _ _) = _
      rw [ite_eq_right (ReplyProof.one_writer.2.2.2 k mk)]
      rfl
    show List.map _ ((SharedTimeline.Example.inner.hydrator k).comp.apply q cs o) = _
    rw [part]
    exact congrArg _ (ReplyProof.Example.idle_applies _ (fun _ _ => rfl) q cs o)

/-- **Every assumption of `pushed_request` and of `Passes` holds for this server**, whatever the lookup gives. -/
theorem met (look : Look) : (server look).Sound ∧ FromText Kind.text forms (server look) ∧ After (server look) ∧
    (∀ h, OuterFilter.FromText (reads false) ((server look).outer h).on ((server look).outerRun h).leaves) ∧ SharedTimeline.Passes (onlyWired (server look)) := by
  have a : After (server look) := after (R := fun _ => reads false) (fun _ => runs) fun _ q cs h' r t e x mx p hx => by
    injection e with e _
    rw [← e] at mx
    exact selects q cs x mx p hx
  exact ⟨texts_sound base_sound, texts_in, a, fun _ => runs, only_passes texts_in a⟩

/-! ## `Passes` itself is too much to ask -/

/-- **`Passes` fails for this server, though it is sound and all its sources are X's texts.** The reason is a component that For You does not list: `Passes.others` asks about it too. -/
theorem unwired (look : Look) : ¬ SharedTimeline.Passes (server look) := by
  intro P
  let k : Built := .made "Elsewhere" "{}" .nil
  have no : k ∉ forYou.sources := by decide +kernel
  have ne : k ≠ scoredPosts := by decide +kernel
  have kind : kindOf k.type = none := by decide +kernel
  let q : Query Z := OuterFilter.Small.queryOf (.other ()) []
  have one : alone base [] (sourceCall q k) [] = .ok (some [⟨0, .post { tweetId := 9 }⟩]) [⟨.comp .source k, "run", [.query q, .tag "PipelineStage::Source"]⟩] := by
    have a : outer.source k q = some [⟨0, .post { tweetId := 9 }⟩] := by show some (ite _ _ _) = _; rw [ite_eq_right no]
    have b : (base.outerRun []).fetches.join [sourceCall q k] [] = .ok [outer.source k q] [⟨.comp .source k, "run", [.query q, .tag "PipelineStage::Source"]⟩] := by
      show StageRunner.inTurn (Live.ask _ _ _) false [sourceCall q k] [] = _
      simp only [StageRunner.inTurn, Bool.false_eq_true, ite_false, StageProof.each, Live.ask, ite_eq_right ne]
      rfl
    unfold alone
    rw [b, a]
  have ran : ((server look).outerRun []).fetches.join ([k].map (sourceCall q)) [] = .ok [some [⟨0, .post { tweetId := 9 }⟩]] [⟨.comp .source k, "run", [.query q, .tag "PipelineStage::Source"]⟩] := by
    show StageRunner.inTurn (oneOf Kind.text forms _ base []) false [sourceCall q k] [] = _
    have o : oneOf Kind.text forms (fun _ _ => clients look) base [] (sourceCall q k) = alone base [] (sourceCall q k) := by simp only [oneOf, sourceCall, kind]
    simp only [StageRunner.inTurn, Bool.false_eq_true, ite_false, StageProof.each, o]
    show StageProof.M.bind _ _ [] = _
    unfold StageProof.M.bind
    rw [one]
    rfl
  exact P.others [] [k] q [] _ _ ran 0 k _ rfl ne rfl _ (List.mem_singleton.2 rfl) _ rfl

end OuterSource.Example
