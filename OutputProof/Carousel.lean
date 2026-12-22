import OutputProof.Marshal

/-! The entry of a video carousel, from the text of `video_carousel_marshaller.rs`. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

variable {X : Type}
namespace Outside
variable (O : Outside X)

def carouselFile : World X := O.file
  [("ENTRY_NAMESPACE_TWEET", Src.tweetNamespace), ("ENTRY_NAMESPACE_VIDEO_CAROUSEL", Src.carouselNamespace)]
  (("as_source_tweet", Src.asSourceTweet, O.file [] []) :: O.helpers)

theorem carousel_checks : O.carouselFile.checks = O.checks := rfl
theorem carousel_const (p : String) : O.carouselFile.const p =
    match lookup p [("ENTRY_NAMESPACE_TWEET", (.str "tweet" : V X)), ("ENTRY_NAMESPACE_VIDEO_CAROUSEL", (.str "video-carousel" : V X))] with
    | .some c => .some c | .none => if isText p then .some (.str (O.text p)) else .none := by
  by_cases h0 : "ENTRY_NAMESPACE_TWEET" = p
  · subst h0; rfl
  by_cases h1 : "ENTRY_NAMESPACE_VIDEO_CAROUSEL" = p
  · subst h1; rfl
  simp only [carouselFile, file, lookup, h0, h1, ite_false]
theorem carousel_call (f : String) (as : List (V X)) : O.carouselFile.call f as =
    match lookup f (("as_source_tweet", Src.asSourceTweet, O.file [] []) :: O.helpers) with | .some (r, W) => run W r as | .none => O.reach f as := rfl


/-- `as_source_tweet`: the post that a repost shows. -/
def sourced (p : Entry.Post) : V X := if p.retweetedTweetId = 0 then .post p else
  postV { p with tweetId := p.retweetedTweetId, authorId := p.retweetedUserId, retweetedTweetId := 0, retweetedUserId := 0 }

theorem sourced_run (p : Entry.Post) : run (O.file [] []) Src.asSourceTweet [.post p] = .ok (sourced p) := by
  unfold Src.asSourceTweet sourced
  by_cases h : p.retweetedTweetId = 0
  · goes [fieldOf_post, postV, h]
  · goes [fieldOf_post, postV, h, opened]

theorem sourced_id (p : Entry.Post) : fieldOf (X := X) "tweet_id" (sourced p) = .some (.nat (Entry.sourceTweetId p)) := by
  unfold sourced Entry.sourceTweetId Entry.cardTweetId
  split <;> rfl

def shortTweet (id : Int) : V X :=
  match withField "display_type" (.tag "TweetDisplayType::MEDIA_SHORT") (tweetV id .none .none) with
  | .some t => t
  | .none => .unit

theorem short_tweet (id : Int) :
    withField "display_type" (.tag "TweetDisplayType::MEDIA_SHORT") (tweetV (X := X) id .none .none) = .some (shortTweet id) := rfl

theorem short_id (id : Int) (cei : V X) : tweetOf (itemOf (shortTweet id) cei .none) = some id := rfl
theorem short_frame (id : Int) (cei : V X) : frameOf (itemOf (shortTweet id) cei .none) = none := rfl

/-- One video, at place `n`. -/
def videoInner (n : Nat) (p : Entry.Post) : V X := itemOf
  (shortTweet (wrap64 (Entry.sourceTweetId p)))
  (.some (O.content "video_carousel_item_client_event_info" [sourced p, .int ((n : Int).bmod (2 ^ 32))])) .none

def videoItem (page : Int) (p : Entry.Post × Nat) : V X := .struct "ModuleItem"
  [("entry_id", .str ("video-carousel" ++ ("-" ++ (toString page ++ "")) ++ ("-" ++ ("tweet" ++ ("-" ++ (toString (Entry.sourceTweetId p.1) ++ "")))))),
   ("item", O.videoInner p.2 p.1), ("dispensable", .none), ("tree_display", .none), ("pill_group", .none)]

theorem carousel_none (sort page : Int) (language country icon fi : V X) :
    run O.carouselFile Src.marshalCarousel [.struct "VideoCarouselModule" [("videos", .list [])], .int sort, .int page, language, country, icon, fi] =
      .ok .none := by
  unfold Src.marshalCarousel
  goes [carousel_call, carousel_const, carousel_checks, List.isEmpty_nil]

theorem carousel_makes (vs : List Entry.Post) (sort page : Int) (language country icon fi : V X) (some_ : vs ≠ []) :
    ∃ content, run O.carouselFile Src.marshalCarousel
        [.struct "VideoCarouselModule" [("videos", .list (vs.map .post))], .int sort, .int page, language, country, icon, fi] =
      .ok (.some (entryV s!"video-carousel-{page}" sort content)) ∧
      showing content = { tweets := vs.map fun p => wrap64 (Entry.sourceTweetId p) } := by
  have full : (vs.map (V.post (X := X))).isEmpty = false := by cases vs <;> simp_all
  have pairs : ((vs.map (V.post (X := X))).zipIdx.map fun p => V.tup [.nat p.2, p.1]) = vs.zipIdx.map fun p => .tup [.nat p.2, .post p.1] := by
    rw [List.zipIdx_map, List.map_map]; rfl
  unfold Src.marshalCarousel
  goes [carousel_call, carousel_const, carousel_checks, helpers, full, pairs]
  rw [each_map _ _ (O.videoItem page) _ _ (fun p _ => by
    goes [carousel_call, carousel_const, carousel_checks, helpers, sourced_run, sourced_id, short_tweet]
    rfl)]
  goes [carousel_call, carousel_const, carousel_checks, helpers]
  refine some_of rfl (by glue) ?_
  refine Eq.trans (b := { tweets := (moduleItems _).filterMap tweetOf, frame := (moduleItems _).getLast?.bind frameOf }) rfl ?_
  have inner : ∀ v : V X, fieldOf "items" v = .some (.list (vs.zipIdx.map (O.videoItem page))) →
      moduleItems v = vs.zipIdx.map fun p => O.videoInner p.2 p.1 := fun v h => by
    simp only [moduleItems, h]
    exact filterMap_map_some (O.videoItem page) (fieldOf "item") (fun p => O.videoInner p.2 p.1) (fun _ => rfl) _
  rw [inner _ rfl, filterMap_map_some (fun p : Entry.Post × Nat => O.videoInner p.2 p.1) tweetOf (fun p => wrap64 (Entry.sourceTweetId p.1))
    fun p => short_id _ _]
  have names : vs.zipIdx.map (fun p => wrap64 (Entry.sourceTweetId p.1)) = vs.map fun p => wrap64 (Entry.sourceTweetId p) := by
    rw [← List.zipIdx_map_fst 0 vs, List.map_map]; simp [Function.comp_def]
  have frame : (vs.zipIdx.map fun p => O.videoInner p.2 p.1).getLast?.bind frameOf = none := by
    rw [List.getLast?_map]
    cases vs.zipIdx.getLast? <;> rfl
  rw [names, frame]

end Outside
end OutputProof
