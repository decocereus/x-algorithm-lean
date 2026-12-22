import OutputProof.Outside

/-! The entry of a post, from the text of `post_marshaller.rs`, and what the proofs about the other marshallers share. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

variable {X : Type}

/-! ## Tweets -/

/-- The `Tweet` of `make_tweet_helper`. -/
def tweetV (id : Int) (facepile context : V X) : V X := .struct "Tweet"
  [("id", .int id), ("display_type", .tag "TweetDisplayType::TWEET"), ("promoted_metadata", .none), ("social_context", .none), ("highlights", .none),
   ("campaign_metadata", .none), ("display_size", .none), ("inner_tombstone_info", .none), ("follow_prompt", .none), ("tweet_composer", .none),
   ("timelines_score_info", .none), ("preroll_metadata", .none), ("quote_pivot", .none), ("preview_metadata", .none), ("min_spacing", .none),
   ("reply_badge", .none), ("has_moderated_replies", .none), ("tweet_context", context), ("tweet_social_proof", .none), ("forward_pivot", .none),
   ("education_prompt", .none), ("rux_context", .none), ("inner_forward_pivot", .none), ("reactive_triggers", .none), ("topic_follow_prompt", .none),
   ("conversation_annotation", .none), ("contextual_tweet_ref", .none), ("reactive_triggers_v2", .none), ("destination", .none),
   ("ssp_metadata", .none), ("tweet_facepile", facepile), ("supplementary_frame", .none)]

def itemOf (tweet cei fi : V X) : V X := .struct "TimelineItem"
  [("content", .con "TimelineItemContent::Tweet" tweet), ("client_event_info", cei), ("feedback_info", fi), ("prompt", .none), ("reactive_triggers", .none)]

theorem makes_of {r : Ans X} {id id' : String} {sort : Int} {c : V X} {s : Shown} (h : r = .ok (entryV id' sort c)) (e : id' = id)
    (h' : showing c = s) : Makes r id sort s := ⟨c, e ▸ h, h'⟩

/-- `makes_of` for a marshaller that gives an `Option`. -/
theorem some_of {r : Ans X} {id id' : String} {sort : Int} {c : V X} {s : Shown} (h : r = .ok (.some (entryV id' sort c))) (e : id' = id)
    (h' : showing c = s) : ∃ content, r = .ok (.some (entryV id sort content)) ∧ showing content = s := ⟨c, e ▸ h, h'⟩

theorem glue_eq {a b : String} (h : a.toList = b.toList) : a = b := String.toList_injective h

theorem str_str (s : String) : toString s = s := rfl

/-- Two ways to put the same text together. -/
macro "glue" : tactic => `(tactic| (refine glue_eq ?_; simp [String.toList_append, str_str]))

theorem filterMap_map_some {α β γ : Type} (g : α → β) (h : β → Option γ) (f : α → γ) (each : ∀ a, h (g a) = some (f a)) (as : List α) :
    (as.map g).filterMap h = as.map f := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.map_cons, List.filterMap_cons_some (each a), ih, List.map_cons]

theorem ints_map {α : Type} (f : α → Int) (as : List α) : ints (X := X) (.list (as.map fun a => .int (f a))) = as.map f :=
  filterMap_map_some (fun a => V.int (X := X) (f a)) (number (X := X)) f (fun _ => rfl) as
theorem ints_of (is : List Int) : ints (X := X) (intsV is) = is := (ints_map id is).trans (List.map_id is)

namespace Outside
variable (O : Outside X)

/-- `post_marshaller.rs`, whose functions the other files use. -/
def helpers : List (String × Rs × World X) :=
  [("make_tweet_helper", Src.makeTweetHelper, O.file [] []),
   ("make_tweet", Src.makeTweet, O.file [] [("make_tweet_helper", Src.makeTweetHelper, O.file [] [])]),
   ("make_tweet_item", Src.makeTweetItem, O.file [] [])]

theorem const_file (cs : List (String × Rs)) (fs : List (String × Rs × World X)) (p : String) : (O.file cs fs).const p =
    match lookup p cs with | .some c => constant c | .none => if isText p then .some (.str (O.text p)) else .none := rfl
theorem call_file (cs : List (String × Rs)) (fs : List (String × Rs × World X)) (f : String) (as : List (V X)) : (O.file cs fs).call f as =
    match lookup f fs with | .some (r, W) => run W r as | .none => O.reach f as := rfl
theorem checks_file (cs : List (String × Rs)) (fs : List (String × Rs × World X)) : (O.file cs fs).checks = O.checks := rfl

theorem helper_run (id : Nat) (fp ctx : V X) :
    run (O.file [] []) Src.makeTweetHelper [.nat id, fp, ctx] = .ok (tweetV (wrap64 id) fp ctx) := rfl
theorem tweet_run (id : Nat) : run (O.file [] [("make_tweet_helper", Src.makeTweetHelper, O.file [] [])]) Src.makeTweet [.nat id] =
    .ok (tweetV (wrap64 id) .none .none) := rfl
theorem item_run (t cei fi : V X) : run (O.file [] []) Src.makeTweetItem [t, cei, fi] = .ok (itemOf t cei fi) := rfl

/-- `map(f)` for a function `f` that is not read. -/
theorem each_content (W : World X) (deep : Rs → Env X → Res X (V X)) (f : String) (vs : List (V X)) (env : Env X) (c : isContent f = true)
    (h : found f env = .none) (h' : W.call f = O.reach f) (h'' : ∀ v : V X, func f [v] = .none) :
    each (fun w => named W deep f [w]) vs env = .ok (vs.map fun v => O.content f [v]) env := by
  have one (v : V X) : named W deep f [v] env = .ok (O.content f [v]) env := by
    simp only [named, h, h', h'', Outside.reach, c, ite_true, ok_res]
  clear h''
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [each, one, ok_bind, ih, List.map_cons]

/-- `steps` in the world of a file. -/
macro "goes" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  steps [Outside.reach, each_ids, helper_run, tweet_run, item_run, $ls,*])

/-! ## Posts -/

def postFile : World X := O.file [("ENTRY_NAMESPACE_TWEET", Src.tweetNamespace)] O.helpers

/-- `frame::Frame::new`, whose height is an `i16`. -/
def frameNew (f : Entry.Frame) : V X := .struct "Frame::new"
  [("payload", .str f.payload), ("height", .int (f.height.bmod (2 ^ 16))), ("is_dismissible", .bool f.dismissible), ("placement_id", .int f.placementId)]

/-- `marshal_post` -/
theorem post_makes (p : Entry.Post) (sort : Int) (fi : V X) :
    Makes (run O.postFile Src.marshalPost [.post p, .int sort, fi]) s!"tweet-{p.tweetId}" sort
      { tweets := [wrap64 p.tweetId], frame := p.supplementaryFrame.map (·.payload) } := by
  obtain ⟨id, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f⟩ := p
  cases f <;> refine makes_of rfl ?_ rfl <;> glue

end Outside
end OutputProof
