import RequestPathProof.Build
import RequestPathProof.Facts
import LocalValueProof.Stage

/-!
The parsed request inside the parsed `VMRanker::score`.

`RankerOutcome.lean` leaves `RequestShape::from_query`, `RequestShape::build` and `VideoQualityLabels::union` open. `withRequest` fills them
with the parsed ones.
-/
namespace RequestPathProof
open Bridge (Val FloatModel assoc u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Post' Payload RankCand)
open LocalValueProof (homeScoresV)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {α : Type} [Arith α] (fm : FloatModel α)

/-! ## 1. The open functions, from their texts -/

def flagOf (n : String) : Val α → Bool
  | .struct _ fs => match assoc n fs with | some (.bool b) => b | _ => false
  | _ => false
/-- `RequestShape::from_query`, as far as `score` asks about it. -/
def shapeText (q : Val α) : OutcomeProof.Shape := match shapeFn fm [.val q] [] with
  | .ok h _ => ⟨flagOf "post_topics" h, flagOf "dpp_history" h, flagOf "engagement_ineligible" h⟩
  | _ => ⟨false, false, false⟩
def unionText (a b : Val α) : Val α := match unionFn fm [.val a, .val b] [] with
  | .ok v _ => v
  | _ => a

/-- `RankerOutcome.lean` has no marks in its labels, because `score` does not read them. `marks` gives them back: any marks for label `i`. -/
def marked (marks : Nat → Marks) : List (Val α) → Nat → List (Val α)
  | [], _ => []
  | .struct n fs :: r, i => .struct n (("ineligible", (marks i).enc) :: fs) :: marked marks r (i + 1)
  | v :: r, i => v :: marked marks r (i + 1)

/-- `shape.build(query, candidates, &scored, &topics, &labels)`, with the parsed shape of the same query. It never comes back where the texts have
no value. -/
def buildText (E : Elsewhere α) (marks : List (Val α) → List (OutcomeProof.Event α) → Nat → Marks) (vs : List (Val α)) (past : List (OutcomeProof.Event α)) :
    OutcomeProof.Reply (Val α) :=
  match vs with
  | [_, q, .list cs, .list ns, .list ts, .list ls] => match shapeFn fm [.val q] [] with
    | .ok h _ => match buildFn fm E [.val h, .val q, .val (.list cs), .val (.list ns), .val (.list ts), .val (.list (marked (marks vs past) ls 0))] [] with
      | .ok r _ => .gave r
      | _ => .silent
    | _ => .silent
  | _ => .silent

/-- **`O` with the parsed request.** -/
def withRequest (O : OutcomeProof.Outside α) (E : Elsewhere α) (marks : List (Val α) → List (OutcomeProof.Event α) → Nat → Marks) : OutcomeProof.Outside α :=
  { O with shape := shapeText fm, union := unionText fm, build := buildText fm E marks }

/-! ## 2. What a pool and a query must hold -/

/-- The fields of a candidate that `RankerOutcome.lean` and `LocalValue.lean` do not read. -/
structure Rest (c : OutcomeProof.Cand α) (p : Post' α) (x : Extras α) : Prop where
  scores : ∃ more, assoc "phoenix_scores" c.post.rest = some (homeScoresV p.phoenix_scores more) ∧ assoc "continuous_values" more = some (.list (x.extra.map .flt))
  favs : x.favs = c.post.fav_count
  followers : x.followers = c.post.author_followers_count
  ids : assoc "semantic_ids" c.post.rest = some (optV (fun l : List Int => .list (l.map i32V)) x.ids)
  reposts : assoc "repost_count" c.post.rest = some (optV i64V x.reposts)
  quoted : assoc "quoted_tweet_id" c.post.rest = some (optV u64 x.quoted)
  media : assoc "content_media" c.post.rest = some (optV Media.enc x.media)
  quotedMedia : assoc "quoted_content_media" c.post.rest = some (optV Media.enc x.quotedMedia)
  hasMedia : assoc "has_media" c.post.rest = some (optV boolV x.hasMedia)
  views : assoc "view_count" c.post.rest = some (optV u64 x.views)
  quality : ∃ q : Quality, c.quality = q.enc

/-- What the request reads of a query beyond the switches of `RankerOutcome.lean`. -/
structure Reads' (q : OutcomeProof.Req α) (f : Flags) (a : Ask α) : Prop where
  flags : f.In q.base.params
  topicIds : a.topicIds = q.base.topic_ids
  cached : a.cached = q.hasCached
  rescore : a.rescore = q.rescore
  user : assoc "user_id" q.base.rest = some (u64 a.user)
  time : assoc "request_time_ms" q.base.rest = some (i64V a.time)
  hoodRequest : assoc "is_under_the_hood_request" q.base.rest = some (.bool a.hoodRequest)
  hoodSetting : assoc "under_the_hood_setting_enabled" q.base.rest = some (.bool a.hoodSetting)
  kind : assoc "request_type" q.base.rest = some (.ctor a.kind [])
  historyTopics : assoc "history_topics" q.base.rest = some (optV id a.historyTopics)
  recentViews : assoc "recent_views" q.base.rest = some (.list a.recentViews)
  viewer : assoc "fs_recipient_inputs" q.base.rest = some (optV Viewer.enc a.viewer)

theorem Reads'.has {q : OutcomeProof.Req α} {f : Flags} {a : Ask α} (h : Reads' q f a) :
    ∃ fq, q.enc = .struct "ScoredPostsQuery" fq ∧ a.In q.base.params fq := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  constructor <;>
    simp only [OutcomeProof.Req.full, List.cons_append, List.nil_append, assoc, String.reduceEq, ite_true, ite_false, h1, h2, h3] <;>
    first | assumption | rfl

theorem carries_of {c : OutcomeProof.Cand α} {p : Post' α} {x : Extras α} (h : LocalValueProof.Holds c p) (r : Rest c p x) :
    ∃ fc, c.enc = .struct "PostCandidate" fc ∧ Carries fc p x := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, -⟩ := h
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, -⟩ := r
  constructor <;>
    simp only [OutcomeProof.Cand.full, OutcomeProof.Cand.fields, List.cons_append, List.nil_append, assoc, String.reduceEq, ite_true, ite_false,
      LocalValueProof.opt_same, LocalValueProof.opt_same', h1, h2, h3, h4, h5, r2, r3] <;>
    first | assumption | rfl

theorem computed_of (c : OutcomeProof.Cand α) (q : Quality) (h : c.quality = q.enc) :
    ∃ fl, c.enc = .struct "PostCandidate" fl ∧ Computed fl c.score c.lift c.negative q := by
  refine ⟨_, rfl, ?_⟩
  constructor <;>
    simp only [OutcomeProof.Cand.full, OutcomeProof.Cand.fields, List.cons_append, List.nil_append, assoc, String.reduceEq, ite_true, ite_false, LocalValueProof.opt_same', h] <;> rfl

end RequestPathProof
