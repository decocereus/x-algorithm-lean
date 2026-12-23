import OuterCompositionProof.Stages

/-!
Whole requests, from the message to the response, so that `request_to_response` speaks of something. Its premise is that a method came back.
-/
namespace OuterComposition.Example
open ServerProof (Query FeedItem requestV)
open WiringProof PathProof

def message (id : Nat) : ForYou.Entry.ProtoQuery := { viewerId := 5, pushToHomePostId := id }
def caller : Z := .other ⟨"", 0, 0, 0⟩

/-- With the two conversions in it. -/
def linked_ (c : Case) := SharedTimeline.liveLinked U (server c)

/-- The method `e` from its text, for a viewer whose request names this pushed post. 0 is no post. -/
def answer (c : Case) (e : Method) (id : Nat) :=
  ends U e [] (ServerProof.run ((linked_ c).server.world 6) e.text [(linked_ c).server.server, requestV caller (some (message id)) (e.given [])] [])

/-- Kind and ID of the items in a response of a plain method. -/
def itemsIn : ServerProof.V Z → Option (List (String × Int))
  | .ok (.struct "Response" ((_, .struct "ForYouFeedResponse" ((_, v) :: _)) :: _)) => some (((ServerProof.asItems v).getD []).map shown)
  | _ => none

def response (c : Case) (id : Nat) : Option (List (String × Int)) := match answer c .plain id with | .ok (v, _) _ => itemsIn v | _ => none

/-- The items without post 6. -/
def without6 : List (String × Int) := [("Item::Prompt", 0), ("Item::Post", 1), ("Item::Ad", 100), ("Item::Post", 2), ("Item::Post", 3), ("Item::Post", 4), ("Item::Post", 5), ("Item::Post", 7)]

/-- **`get_for_you_feed` for the pushed post 6, which the service does not know.** Phoenix gave it as post 6 of seven. This response has neither a push item 6 nor a post 6. -/
theorem lost_response : response { look := .missing } 6 = some without6 := by decide +kernel

/-- The IDs of the posts in a response of a plain method. -/
def postsIn : ServerProof.V Z → Option (List Nat)
  | .ok (.struct "Response" ((_, .struct "ForYouFeedResponse" ((_, v) :: _)) :: _)) => (ServerProof.asItems v).map ServerProof.tweets
  | _ => none

theorem posts_in (header : Z) (f : ServerProof.Feed Z) : postsIn (.ok (ServerProof.respondV header (ServerProof.feedMessage f))) = some (ServerProof.tweets f.items) := by
  show (ServerProof.asItems (ServerProof.itemsV f.items)).map _ = _
  rw [ServerProof.asItems_enc]; rfl

/-- The same with a carousel that starts with post 6: the handler, both pipelines and the texts of the sources, filters and selector leave it there. -/
theorem carousel_response : response { look := .missing, ads := [], video := [6, 8, 9] } 6 = some [("Item::Prompt", 0), ("Item::Post", 1), ("Item::Post", 2), ("Item::Post", 3), ("Item::Post", 4),
    ("Item::VideoCarousel", 6), ("Item::Post", 5), ("Item::Post", 7)] := by decide +kernel

/-- ID and ancestors of the posts in a response of a plain method. -/
def threadsIn : ServerProof.V Z → Option (List (Nat × List Nat))
  | .ok (.struct "Response" ((_, .struct "ForYouFeedResponse" ((_, v) :: _)) :: _)) => (ServerProof.asItems v).map fun is => (BlenderProof.postsOf is).map fun p => (p.tweetId, p.ancestors)
  | _ => none

def threads (c : Case) (id : Nat) : Option (List (Nat × List Nat)) := match answer c .plain id with | .ok (v, _) _ => threadsIn v | _ => none

/-- When post 7 answers post 6, the ordinary post 6 goes and post 7 stays, with post 6 as its ancestor. -/
theorem answered_response : threads { look := .missing, answers := true } 6 =
    some [(1, []), (2, []), (3, []), (4, []), (5, []), (7, [6])] := by decide +kernel

/-- What a plain method answered, with the posts apart. -/
theorem lost_posts : (match answer { look := .missing } .plain 6 with | .ok (v, _) _ => postsIn v | _ => none) = some [1, 2, 3, 4, 5, 7] := by decide +kernel

/-- **That request finished, and all that `request_to_response` says is true of it.** The server meets every assumption (`met`). Its feed has six posts, so `Served` names the run of Phoenix that they
are from, and does not say that there are none. -/
theorem finished : ∃ v outs t, answer { look := .missing } .plain 6 = .ok (v, outs) t ∧ itemsIn v = some without6 ∧
    ∃ q f t₀, q.userId ∉ ForYou.Entry.testUsers ∧ ServerProof.tweets f.items = [1, 2, 3, 4, 5, 7] ∧ Served U (fun _ => noReplies) (world { look := .missing }) (server { look := .missing }) t₀ q f ∧
      v = .ok (ServerProof.respondV (Method.plain.header (linked_ { look := .missing }).server caller) (ServerProof.feedMessage f)) := by
  have e := lost_response
  have ids := lost_posts
  unfold response at e
  split at e
  · next v outs t done =>
    rw [done] at ids
    change postsIn v = _ at ids
    obtain ⟨d, T, J, z⟩ := met { look := .missing }
    refine ⟨v, outs, t, done, e, ?_⟩
    rcases request_to_response U (fun _ => noReplies) (server _) d T J z .plain 0 caller (some (message 6)) [] done with ⟨err, rfl, -⟩ | ⟨p, q₀, f, t₀, t₁, t₂, -, -, -, -, who, shows⟩
    · cases e
    · rcases who with ⟨-, rfl⟩ | ⟨user, S⟩
      · change v = _ at shows
        rw [shows] at e
        cases e
      · have shows' : v = _ := shows
        rw [shows', posts_in] at ids
        exact ⟨_, f, _, user, Option.some.inj ids, S, shows⟩
  · cases e

end OuterComposition.Example
