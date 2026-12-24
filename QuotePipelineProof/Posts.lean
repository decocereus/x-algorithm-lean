import FreshQuotesProof.Run
import FiveProof.Order
import FiveProof.Whole

/-!
One encoded post for the filters, the scorer and the selector.

The texts of the three were run on three lists of fields. `AttachProof` writes `continuous_values` as a map, and `RequestPathProof` needs a list, so **no post of `FiveProof.Whole` meets, as it is, the conditions that the request of
the ranker is proved for**. Instead of a translation there is one encoding here. The post is the `OutcomeProof.Cand` of the scorer, with the fields that the filters and the selector read added to it. `seat` proves for this one encoding
what `FiveProof/Select.lean` needs of a post.
-/
namespace QuotePipelineProof
open Bridge (Val FloatModel Source assoc optV u64 i64V i32V boolV ctorV usz)
open Bridge.Machine (f64 floatLibm f64_reads unit_float)
open ForYou.Scoring (Arith Post' Payload)
open RequestPathProof (Extras Flags Ask Rest Reads' Marks named asking)
open LocalValueProof (Holds Asks homeS)
open LocalValueProof.Witness (pow knobs PoolOf sentPool)
open OutcomeProof (Req Cand Event)
open RoundTripProof (Client Site plainMarks)
open FreshQuotesProof (near far quoting freshRequest sending payloadFor items quotes final weight)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Lean Elab Tactic Meta in
/-- Close `a = b` with `Eq.refl`. The kernel runs both sides and checks it, so a mistake in this tactic can prove nothing false. -/
elab "same_run" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType')
    let some (α, a, _) := t.eq? | throwError "not an equation"
    g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α a)

/-! ## 1. A post -/

/-- The fields that the filters and the selector read and the scorer does not. -/
structure Side where
  /-- `served_type` -/
  served : String
  /-- `retrieval_sources` -/
  sources : List (Source Float)
  /-- `quoted_user_id` -/
  quotedAuthor : Option Nat := none
  /-- `quoted_author_blocks_viewer` -/
  quotedBlocks : Option Bool := none
  /-- `retweeted_user_id` -/
  repostedAuthor : Option Nat := none
  /-- `page_decode_slot` -/
  slot : Option Nat := none
  /-- `has_video` and `media_count` -/
  video : Option Bool := none
  media : Option Int := none
  /-- `page_rl_exploration_prob` -/
  prob : Option Float := none
  /-- `carousel_only` and `video_carousel_extra` -/
  only : Bool := false
  extra : Bool := false

def Side.fields (d : Side) : List (String × Val Float) := [("served_type", optV ctorV (some d.served)), ("retrieval_sources", .list (d.sources.map Source.enc)), ("conversation_id", .none), ("ancestors", .list []),
  ("nsfw_author", .none), ("subscription_author_id", .none), ("author_blocks_viewer", .none), ("quoted_author_blocks_viewer", optV boolV d.quotedBlocks), ("quoted_user_id", optV u64 d.quotedAuthor),
  ("retweeted_user_id", optV u64 d.repostedAuthor), ("page_decode_slot", optV PageProof.u32 d.slot), ("page_rl_exploration_prob", PageProof.oflt d.prob), ("has_video", optV boolV d.video),
  ("media_count", optV i32V d.media), ("carousel_only", .bool d.only), ("video_carousel_extra", .bool d.extra)]

/-- **The candidate of the scorer with these fields as well.** It has no score and no marks. -/
def seated (p : Post' Float) (x : Extras Float) (d : Side) : Cand Float :=
  { RequestPathProof.whole p x false {} with
    post := { (RequestPathProof.whole p x false {}).post with rest := (RequestPathProof.whole p x false {}).post.rest ++ d.fields } }

theorem seated_holds (p : Post' Float) (x : Extras Float) (d : Side) : Holds (seated p x d) p ∧ Rest (seated p x d) p x :=
  ⟨by constructor <;> first | rfl | exact ⟨_, rfl⟩, by constructor <;> first | rfl | exact ⟨_, rfl⟩ | exact ⟨_, rfl, rfl⟩⟩

/-- The fields of a structure. -/
def fieldsOf : Val Float → List (String × Val Float)
  | .struct _ fs => fs
  | _ => []

/-- The names of its fields, in their order here. -/
def layout : List String := ["tweet_id", "author_id", "in_reply_to_tweet_id", "retweeted_tweet_id", "author_followers_count", "view_count_on_home", "fav_count", "language_code",
  "weighted_score", "score", "cold_start_lift_to_rank", "negative_sentiment", "video_quality", "slate_context", "served_slate_context", "top_heads", "ranker_vm_rank",
  "phoenix_scores", "in_network", "is_mutual_follow_author", "min_video_duration_ms", "quoted_video_duration_ms", "semantic_ids", "repost_count", "quoted_tweet_id", "content_media", "quoted_content_media",
  "has_media", "view_count", "served_type", "retrieval_sources", "conversation_id", "ancestors", "nsfw_author", "subscription_author_id", "author_blocks_viewer", "quoted_author_blocks_viewer", "quoted_user_id",
  "retweeted_user_id", "page_decode_slot", "page_rl_exploration_prob", "has_video", "media_count", "carousel_only", "video_carousel_extra"]

/-- **Each field is there once**, as in a Rust structure. So no reader can see another value than the one that is written here. -/
theorem fields_once (p : Post' Float) (x : Extras Float) (d : Side) : (fieldsOf (seated p x d).enc).map (·.1) = layout ∧ layout.Nodup := ⟨rfl, by decide +kernel⟩

/-! ## 2. The same post for the selector -/

/-- A post as the selector gets it: what came in, and `out` with the seven fields that `VMRanker::update` writes. -/
structure Seat where
  post : Post' Float
  more : Extras Float
  side : Side
  out : Cand Float

def Seat.cand (s : Seat) : Cand Float := (seated s.post s.more s.side).keep s.out
abbrev Seat.id (s : Seat) : Nat := s.post.tweet_id

def Seat.view (s : Seat) : PageProof.Cand Float where
  post := { tweet_id := s.post.tweet_id, retweeted_tweet_id := s.post.retweeted, in_reply_to_tweet_id := s.post.in_reply_to, score := s.out.score, has_video := s.side.video, media_count := s.side.media
            carousel_only := s.side.only, video_carousel_extra := s.side.extra, retrieval_sources := s.side.sources, video_open_score := s.post.phoenix_scores.video_open_score }
  slot := s.side.slot
  prob := s.side.prob

/-- **The selector can read the value that the scorer leaves.** Each law is a read or a write of one field of `Seat.cand`. -/
def seat : FiveProof.Lens Float Seat where
  fields s := fieldsOf s.cand.enc
  view := Seat.view
  id_ _ := rfl
  repost_ s := (rfl : assoc "retweeted_tweet_id" (fieldsOf s.cand.enc) = some (ColdProof.optV ColdProof.u64 s.post.retweeted)).trans (congrArg some (FiveProof.cold_same _ _))
  reply_ s := (rfl : assoc "in_reply_to_tweet_id" (fieldsOf s.cand.enc) = some (ColdProof.optV ColdProof.u64 s.post.in_reply_to)).trans (congrArg some (FiveProof.cold_same _ _))
  score_ s := (rfl : assoc "score" (fieldsOf s.cand.enc) = some (OutcomeProof.optV .flt s.out.score)).trans (congrArg some (FiveProof.optV_same _ _))
  slot_ _ := rfl
  video_ _ := rfl
  media_ _ := rfl
  only_ _ := rfl
  sources_ _ := rfl
  predictions s := (ScoringInputs.ofS s.post.phoenix_scores).fields ++ [("continuous_values", .list (s.more.extra.map .flt))]
  predictions_ _ := rfl
  open_ _ := rfl
  page s x y := { s with side := { s.side with prob := y }, out := { s.out with score := x } }
  page_score := by
    intro s x
    rw [show (PageProof.oflt x : Val Float) = OutcomeProof.optV .flt x from (FiveProof.optV_same _ _).symm] <;> rfl
  page_prob _ _ := rfl
  page_view _ _ _ := rfl
  page_page _ _ _ _ _ := rfl
  page_self _ := rfl
  clear s := { s with side := { s.side with only := true }, out := { s.out with score := none } }
  clear_ _ := rfl
  clear_view _ := rfl
  mark s := { s with side := { s.side with extra := true } }
  mark_ _ := rfl
  mark_view _ := rfl

/-- **Nothing is translated between the two.** -/
theorem seat_enc (s : Seat) : seat.enc s = s.cand.enc := rfl

/-! ## 3. The request -/

/-- What the viewer has done before, as far as the filters read it. All of it is made up. -/
structure Habits where
  blocked : List Int := [77]
  muted : List Int := [66]
  subscribed : List Int := []
  served : List Nat := [500]
  impressed : List Nat := [501]

/-- The switches of `OONRetweetReplyFilter`, `FairShareRankingFilter` and the selector, at their published values. -/
def moreSwitches : List (String × Val Float) := [("EnablePhoenixOonReplies", .bool false), ("PhoenixOonRepliesRootOnly", .bool false), ("EnableVideoCarousel", .bool false), ("EnableVideoCarouselMoeSource", .bool false),
  ("EnablePhoenixMOESource", .bool false), ("EnableSidSource", .bool false), ("EnableVideoCarouselMoeOnly", .bool false), ("EnableVideoCarouselPopularOnly", .bool false), ("VideoCarouselExtraCandidates", usz 30), ("PhoenixScoresResultSize", .int .u32 2800)]

/-- The query of `RequestPathProof`, with the fields and the switches that the filters and the selector read as well. -/
def asked (f : Flags) (a : Ask Float) (h : Habits := {}) : Req Float where
  base := { params := (asking f a).base.params ++ moreSwitches, topic_ids := a.topicIds, rest := [
    ("user_features", .struct "UserFeatures" [("follower_count", optV i64V (some 120)), ("subscribed_user_ids", .list (h.subscribed.map i64V)), ("blocked_user_ids", .list (h.blocked.map i64V)),
      ("muted_user_ids", .list (h.muted.map i64V))]),
    ("served_ids", .list (h.served.map u64)), ("impressed_post_ids", .list (h.impressed.map u64)), ("video_carousel_eligible", .bool false), ("video_carousel_hidden", .bool false),
    ("is_bottom_request", .bool false), ("seen_carousel_video_ids", .set [])] ++ (asking f a).base.rest.tail }
  hasCached := a.cached
  rescore := a.rescore

theorem asked_reads (f : Flags) (a : Ask Float) (h : Habits) : Reads' (asked f a h) f a := by constructor <;> first | rfl | (constructor <;> rfl)
theorem asked_asks (f : Flags) (a : Ask Float) (h : Habits) : Asks (asked f a h) (knobs (f64 pow) f.mode) (some 120) := by
  constructor
  · constructor <;> rfl
  · exact ⟨_, _, rfl, rfl⟩
theorem asked_set {O : OutcomeProof.Outside Float} (same : O.cold = LocalValueProof.Witness.outside.cold) (E : RequestPathProof.Elsewhere Float) (marks : List (Val Float) → List (Event Float) → Nat → Marks)
    (f : Flags) (a : Ask Float) (h : Habits) (cs : List (Cand Float)) (c : ColdProof.Counts (cs.map Cand.full)) :
    RankerOutcome.Setting (RequestPathProof.withRequest (f64 pow) (LocalValueProof.withText (f64 pow) O) E marks) (asked f a h) cs (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm)
      (RankerOutcome.defaults LocalValueProof.Witness.outside) where
  laws := by show ColdProof.Laws O.cold; rw [same]; exact LocalValueProof.Witness.machine.laws
  cold := by constructor <;> first | rfl | simp [ColdStartSelection.published]
  knobs := by constructor <;> rfl
  counts := c

/-- The request of this file, for the two switches of the home mixer. -/
abbrev query (dedup debias : Bool) (h : Habits := {}) : Req Float := asked (sending dedup debias) freshRequest h

/-- What the selector reads of it: a For You request without the carousel. -/
theorem query_wants (dedup debias : Bool) (h : Habits) :
    FiveProof.Wants (fieldsOf (query dedup debias h).enc) (query dedup debias h).base.params ({} : TopKProof.Request Float) := by constructor <;> rfl
theorem query_enc (dedup debias : Bool) (h : Habits) : (query dedup debias h).enc = PageProof.queryV (fieldsOf (query dedup debias h).enc) := rfl

/-! ## 4. The two posts -/

/-- What `QuoteHydrator` leaves of the quote: the id of post 99, or nothing if the lookup failed. -/
def quoteOf (found : Bool) : Extras Float := if found then quoting else {}
/-- A post from this source. The quoted author 13 is known if the lookup succeeded. -/
def from_ (served : String) (found : Bool) : Side := { served := served, sources := [{ served := served }], quotedAuthor := if found then some 13 else none }
abbrev inside : String := "ServedType::ForYouInNetwork"
abbrev retrieval : String := "ServedType::ForYouPhoenixRetrieval"

/-- Post 1 of a followed author, from `ThunderSource`, and post 2 from out of network, from `PhoenixSource`. Both quote post 99. The posts and the predictions are those of `FreshQuotesProof`. -/
def given (found : Bool) : List (Post' Float × Extras Float × Side) := [(near (f64 pow), quoteOf found, from_ inside found), (far (f64 pow), quoteOf found, from_ retrieval found)]
def cands (found : Bool) : List (Cand Float) := (given found).map fun r => seated r.1 r.2.1 r.2.2
def asks (found : Bool) : List (Post' Float × Extras Float) := (given found).map fun r => (r.1, r.2.1)
/-- The two posts with what the scorer wrote into them. -/
def placed (found : Bool) (x y : Cand Float) : List Seat := [⟨near (f64 pow), quoteOf found, from_ inside found, x⟩, ⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩]

/-- **The conditions of the round trip hold for these posts and this request**, whatever server it meets. -/
theorem quotes_client (at' : List (Val Float) → List (Event Float) → Site Float) (found dedup debias : Bool) (h : Habits) :
    Client (f64 pow) at' LocalValueProof.Witness.outside named plainMarks (query dedup debias h) (sending dedup debias) freshRequest (cands found) (asks found)
      (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) (RankerOutcome.defaults LocalValueProof.Witness.outside) where
  setting := asked_set (O := RoundTripProof.wired (f64 pow) at' LocalValueProof.Witness.outside) rfl named plainMarks (sending dedup debias) freshRequest h _ (by
    intro c m n e
    unfold cands at m
    simp only [List.map_map, List.mem_map] at m
    obtain ⟨p, hp, rfl⟩ := m
    have none' : p.2.1.followers = none := by
      simp only [given, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> cases found <;> rfl
    have e : p.2.1.followers = some n := e
    rw [none'] at e
    cases e)
  typed := ⟨fun _ _ _ e => by cases e; exact ⟨[], rfl⟩, fun _ _ _ e => by cases e; exact fun _ m => nomatch m⟩
  reads := asked_reads _ _ _
  length := rfl
  holds i c p hc hp := by
    unfold cands at hc
    unfold asks at hp
    rw [List.getElem?_map] at hc hp
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [hx] at hp; cases hp
    exact seated_holds ..
  no_reply := rfl
  no_critic := by unfold OutcomeProof.wants RankerOutcome.defaults; simp
  answers := by constructor <;> intro _ _ <;> exact ⟨_, rfl⟩
  once := by show ([1, 2] : List Nat).Nodup; decide

/-- **The local score of any such post**, for any network, switches and request. It is computed from the predictions if there is no cached one. -/
theorem local_any (O : OutcomeProof.Outside Float) (f : Flags) (a : Ask Float) (h : Habits) (y : Post' Float) (x : Extras Float) (d : Side) :
    OutcomeProof.weigh (RequestPathProof.withRequest (f64 pow) (LocalValueProof.withText (f64 pow) O) named plainMarks) (asked f a h) (seated y x d) =
      ForYou.Scoring.localWeighted (floatLibm pow) (homeS (knobs (f64 pow) f.mode)) false y := by
  have w := LocalValueProof.weigh_text (f64_reads pow) (unit_float pow) O (asked_asks f a h) (seated_holds y x d).1
  rw [show LocalValueProof.big (some 120) = false from by decide] at w
  exact (FreshQuotesProof.weigh_request (f64 pow) (LocalValueProof.withText (f64 pow) O) named plainMarks (asked f a h) (seated y x d)).trans w

/-! ## 5. The numbers, for each payload that can be sent -/

/-- What the ranker decodes of a row. Without the quoted id, debias inputs still give a payload, and it has no key. -/
def payloadOf (found dedup debias : Bool) : Option (Payload Float) := if found then payloadFor (dedup || debias) else if debias then some { quoted_tweet_id := 0 } else none
def pool (found dedup debias : Bool) : PoolOf Float := quotes.map fun p => (p.1, payloadOf found dedup debias)
/-- The two posts with a payload that has no quoted id. -/
def blank : PoolOf Float := quotes.map fun p => (p.1, some { quoted_tweet_id := 0 })
/-- The posts of such a request as the ranker reads them. -/
def readOf (is : PoolOf Float) : List (ForYou.Scoring.RankCand Float) := LocalValueProof.rows (knobs (f64 pow) "weighted") (sentPool (floatLibm pow) (knobs (f64 pow) "weighted") is)

/-- **What is computed from such a pool.** The value model gives the numbers `final` and `weight` of `FreshQuotesProof`. Content dedup takes the score of post 2 if `sent`. -/
structure Numbers (is : PoolOf Float) (sent : Bool) : Prop where
  scores : (ReplyPathProof.Witness.out "weighted" is).scores = [final 0, final 1]
  weighted : (ReplyPathProof.Witness.out "weighted" is).weighted = [weight 0, weight 1]
  locals : (sentPool (floatLibm pow) (knobs (f64 pow) "weighted") is).map (·.score) = [weight 0, weight 1]
  calm : ReplyPathProof.Witness.tame "weighted" is = true
  keys : (readOf is).map ContentProof.quotedOf = if sent then [99, 99] else [0, 0]
  cleared : ReplyPathProof.filled (f64 pow) (ContentProof.cleared true (readOf is) (([final 0, final 1] : List Float).map some)) = [final 0, if sent then (f64 pow).lit 0 1 else final 1]

theorem items_numbers (sent : Bool) : Numbers (items sent) sent :=
  ⟨(FreshQuotesProof.numbers sent).1, (FreshQuotesProof.numbers sent).2, FreshQuotesProof.sent_scores sent, FreshQuotesProof.calm sent, FreshQuotesProof.keys_quoted sent, FreshQuotesProof.cleared_is sent⟩
theorem blank_numbers : Numbers blank false where
  scores := by unfold final; count
  weighted := by unfold weight; count
  locals := by unfold weight; count
  calm := by count
  keys := by decide +kernel
  cleared := by unfold final; count

/-- **The quoted id is sent if the lookup succeeded and one of the two switches is on.** -/
theorem pool_numbers : ∀ found dedup debias, Numbers (pool found dedup debias) (found && (dedup || debias))
  | true, true, true => items_numbers true
  | true, true, false => items_numbers true
  | true, false, true => items_numbers true
  | true, false, false => items_numbers false
  | false, true, true => blank_numbers
  | false, false, true => blank_numbers
  | false, true, false => items_numbers false
  | false, false, false => items_numbers false

/-- How the numbers compare with each other, with 0 and with the 0.1 of the made-up posts in `Select.lean`. None is NaN. -/
theorem compared : ((f64 pow).le (final 1) (final 0) = true ∧ (f64 pow).le ((f64 pow).lit 0 1) (final 0) = true ∧ (f64 pow).le (final 0) ((f64 pow).lit 0 1) = false ∧
      (f64 pow).le ((f64 pow).lit 1 1) (final 0) = true ∧ (f64 pow).le ((f64 pow).lit 1 1) (final 1) = true) ∧
    ((f64 pow).le (weight 1) (weight 0) = false) ∧ ((f64 pow).nan (final 0) = false ∧ (f64 pow).nan (final 1) = false ∧ (f64 pow).nan (weight 0) = false ∧ (f64 pow).nan (weight 1) = false) := by
  unfold final weight; count
theorem constants : (f64 pow).nan ((f64 pow).lit 0 1) = false ∧ (f64 pow).nan ((f64 pow).lit 1 1) = false ∧ (f64 pow).le ((f64 pow).lit 1 1) ((f64 pow).lit 0 1) = false ∧
    (f64 pow).le ((f64 pow).lit 1 1) ((f64 pow).lit 1 1) = true := by decide +kernel

end QuotePipelineProof
