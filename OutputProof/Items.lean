import OutputProof.Ads
import OutputProof.Carousel
import OutputProof.Convo
import OutputProof.Cursors
import OutputProof.Frames
import OutputProof.People
import OutputProof.Prompts
import OutputProof.Pushed

/-! The input of `make_urt_timeline`, the world it runs in, and how both relate to the timelines of `Entry.lean`. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64 enc)
open ForYou

variable {X : Type}

/-- The arguments of `make_urt_timeline` other than the items. -/
structure Asked where
  cursor : Option Entry.Cursor := none
  context : String := ""
  app : Int := 0
  viewer : Nat := 0
  language : String := ""
  country : Option String := none
  nonce : Option Nat := none
  type : Entry.RequestType := .forYou
  id : Nat := 0
  icon : Bool := false
  seeLess : Bool := false

def Asked.args (r : Asked) (items : List (Placed X)) : List (V X) :=
  [.list (items.map Placed.v), enc r.cursor, .str r.context, .int r.app, .nat r.viewer, .str r.language, optV .str r.country, optV .nat r.nonce,
   enc r.type, .nat r.id, .bool r.icon, .bool r.seeLess]

/-- `urt_page` -/
def pageOf : Entry.RequestType → String
  | .forYou => "for_you" | .rankedFollowing => "ranked_following" | .following => "following"
  | .scoredPosts => "scored_posts" | .phoenixScores => "phoenix_scores"

def Asked.input (r : Asked) (context : Entry.Context) : Entry.TimelineInput :=
  { cursor := r.cursor, context, clientAppId := r.app, viewerId := r.viewer, nonce := r.nonce, page := pageOf r.type }

/-- IDs are `u64`. -/
def Kind.Wide : Kind X → Prop
  | .post p => p.tweetId < 2 ^ 64 ∧ ∀ a ∈ p.ancestors, a < 2 ^ 64
  | .push p => p.tweetId < 2 ^ 64 ∧ p.inReplyToTweetId < 2 ^ 64 ∧ p.conversationId < 2 ^ 64
  | .carousel vs => ∀ p ∈ vs, p.tweetId < 2 ^ 64 ∧ p.retweetedTweetId < 2 ^ 64
  | _ => True

namespace Outside
variable (O : Outside X)

/-- What `Entry.lean` keeps of an item. -/
def item : Kind X → Entry.Item
  | .post p => .post p
  | .push p => .pushToHome ⟨p.tweetId, p.inReplyToTweetId, p.conversationId⟩
  | .ad a => .ad a.entryId
  | .persons r => .whoToFollow r.isSome
  | .prompt b => .prompt (match O.injection b with
    | .ok i => (match i.entryId with | some id => .entry id | none => .cover)
    | .error _ => .invalid)
  | .frame f => .frame f
  | .survey _ => .survey
  | .carousel vs => .carousel vs
  | .unset => .unset

def feedItem (x : Placed X) : Entry.FeedItem := ⟨x.position, O.item x.kind⟩

/-- What an entry of `Entry.lean` shows. -/
def shown (e : Entry.Entry) : Shown :=
  { tweets := e.tweets, conversation := e.conversation, frame := e.frame.map (·.payload), cursor := e.cursor.bind fun c => O.cursorText (cursorV c) }

/-- The world of `urt/mod.rs`: every marshaller is its text in the world of its own file. -/
def timelineFns : List (String × Rs × World X) :=
  [("urt_page", Src.urtPage, O.file [] []), ("cursor_post_ids", Src.cursorPostIds, O.file [] []),
   ("cursors::initial_sort_index", Src.initialSortIndex, O.file [] []), ("cursors::build_cursors", Src.buildCursors, O.cursorsFile),
   ("post_marshaller::marshal_post", Src.marshalPost, O.postFile), ("convo_marshaller::marshal_conversation_module", Src.marshalConversation, O.convoFile),
   ("push_to_home_marshaller::marshal_push_to_home", Src.marshalPush, O.pushFile), ("ad_marshaller::marshal_ad", Src.marshalAd, O.adFile),
   ("wtf_marshaller::marshal_wtf", Src.marshalWtf, O.peopleFile), ("prompt_marshaller::marshal_prompt", Src.marshalPrompt, O.promptsFile),
   ("frame_marshaller::marshal_frame", Src.marshalFrame, O.frameFile), ("feed_survey_marshaller::marshal_feed_survey", Src.marshalSurvey, O.surveyFile),
   ("video_carousel_marshaller::marshal_video_carousel", Src.marshalCarousel, O.carouselFile)]
def timelineFile : World X := O.file [("HEADS_CARD_ROUTE", Src.cardRoute)] O.timelineFns

theorem timeline_checks : O.timelineFile.checks = O.checks := rfl
theorem timeline_const (p : String) : O.timelineFile.const p =
    match lookup p [("HEADS_CARD_ROUTE", (.str Entry.headsRoute : V X))] with
    | .some c => .some c | .none => if isText p then .some (.str (O.text p)) else .none := by
  by_cases h0 : "HEADS_CARD_ROUTE" = p
  · subst h0; rfl
  simp only [timelineFile, file, lookup, h0, ite_false]
theorem timeline_call (f : String) (as : List (V X)) : O.timelineFile.call f as =
    match lookup f O.timelineFns with | .some (r, W) => run W r as | .none => O.reach f as := rfl

theorem page_run (t : Entry.RequestType) : run (O.file [] []) Src.urtPage [enc t] = .ok (.str (pageOf t)) := by cases t <;> rfl

theorem tail_or {α : Type} (l : List α) : l.tail.getLast?.or l.head? = l.getLast? := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: l =>
    rw [List.tail_cons, List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil b l)]; rfl

theorem ids_run (items : List (Placed X)) (wide : ∀ x ∈ items, x.kind.Wide) :
    run (O.file [] []) Src.cursorPostIds [.list (items.map Placed.v)] =
      .ok (.tup [optV .int (Entry.postIds (items.map fun x => O.item x.kind)).head?, optV .int (Entry.postIds (items.map fun x => O.item x.kind)).getLast?]) := by
  unfold Src.cursorPostIds
  goes [call_file, const_file, checks_file]
  rw [eachSome_map _ Placed.v .int (fun x => match O.item x.kind with | .post p => if 0 < p.tweetId then some (Entry.i64 p.tweetId) else none | _ => none)
    _ items (fun x mem => by
      obtain ⟨position, kind⟩ := x
      cases kind with
      | post p =>
        have w := (wide _ mem).1
        goes [Placed.v, Kind.v, fieldOf_post, postV, item, wrap_i64 _ w]
        split <;> rfl
      | _ => goes [Placed.v, Kind.v, item, optV])]
  have ids : items.filterMap (fun x => match O.item x.kind with | .post p => if 0 < p.tweetId then some (Entry.i64 p.tweetId) else none | _ => none) =
      Entry.postIds (items.map fun x => O.item x.kind) := by rw [Entry.postIds, List.filterMap_map]; rfl
  rw [ids]
  generalize Entry.postIds (items.map fun x => O.item x.kind) = l
  rw [← tail_or l]
  cases l with
  | nil => rfl
  | cons a l =>
    goes [List.map_cons, List.head?_cons, List.tail_cons, List.getLast?_map, optV]
    cases l.getLast? <;> rfl

end Outside
end OutputProof
