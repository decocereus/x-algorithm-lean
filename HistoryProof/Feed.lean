import HistoryProof.Write

/-!
Which history a request reads, from the text of `TimelineType::for_request`.

`Bridge.eval` has a fixed list of the variants that a pattern may name, without those of `RequestType`. So the `match` is run here, on the parsed tree as it is. Nothing
is rewritten before. What `feedText` covers is a function whose body is one `match` on its parameter, with arms without a guard whose pattern is a variant without data
or `_`. The first arm that fits decides. Everything else gives `none`, also a variant that is not in the lists below. **This meaning of `match` is by hand.** The check
compares it with `rustc`, on the published text and on two edited ones, and compares both lists with upstream.
-/
namespace HistoryProof
open Bridge hiding asU64

/-- The variants of `RequestType` in `home-mixer/models/query.rs`. -/
def requests : List String := ["RequestType::ForYou", "RequestType::RankedFollowing", "RequestType::Following", "RequestType::ScoredPosts", "RequestType::PhoenixScores"]
/-- The variants of `TimelineType` in `home-mixer/clients/served_history_client.rs`. -/
def feeds : List String := ["TimelineType::Home", "TimelineType::HomeLatest", "TimelineType::RankedFollowing", "TimelineType::Communities", "TimelineType::Reply"]

/-- Whether a pattern fits the variant `v`. -/
def fitsVariant (v : String) : Rs → Option Bool
  | .wild => some true
  | .path p => if requests.contains p then some (v == p) else none
  | _ => none

/-- The body of the first arm that fits. -/
def firstArm (v : String) : Rs → Option Rs
  | .cons (.arm p .nil b) r => match fitsVariant v p with
    | some true => some b
    | some false => firstArm v r
    | none => none
  | _ => none

/-- **`for_request` on a variant of `RequestType`**, by its tree. -/
def feedText (text : Rs) (request : String) : Option String := match text with
  | .fn _ (.cons (.param (.var x) (.ty "RequestType" .nil)) .nil) (.ty "Self" .nil) (.blk (.cons (.mtch (.var y) as) .nil)) =>
    if x == y && requests.contains request then match firstArm request as with
      | some (.path f) => if feeds.contains f then some f else none
      | _ => none
    else none
  | _ => none

/-- **Ranked Following and Following each have their own history.** Every other request reads that of For You. -/
theorem feeds_apart : feedText Src.forRequest "RequestType::RankedFollowing" = some "TimelineType::RankedFollowing" ∧
    feedText Src.forRequest "RequestType::Following" = some "TimelineType::HomeLatest" ∧
    ∀ r ∈ requests, r ≠ "RequestType::RankedFollowing" → r ≠ "RequestType::Following" → feedText Src.forRequest r = some "TimelineType::Home" := by decide +kernel

-- Following gets `Home` here, and `HomeLatest` in the published text.
rust_item Edited.oneFeed r##"    pub fn for_request(request_type: RequestType) -> Self {
        match request_type {
            RequestType::RankedFollowing => TimelineType::RankedFollowing,
            RequestType::Following => TimelineType::Home,
            _ => TimelineType::Home,
        }
    }"##

-- The published text has the arm `_` only at the end.
rust_item Edited.wildFirst r##"    pub fn for_request(request_type: RequestType) -> Self {
        match request_type {
            _ => TimelineType::Home,
            RequestType::RankedFollowing => TimelineType::RankedFollowing,
            RequestType::Following => TimelineType::HomeLatest,
            _ => TimelineType::Home,
        }
    }"##

/-- **The arms and their order matter.** In the first text Following shares the history of For You. In the second every request does. -/
theorem edited_feeds : feedText Edited.oneFeed "RequestType::Following" = some "TimelineType::Home" ∧
    feedText Edited.oneFeed "RequestType::RankedFollowing" = some "TimelineType::RankedFollowing" ∧
    ∀ r ∈ requests, feedText Edited.wildFirst r = some "TimelineType::Home" := by decide +kernel

/-- What the tree does not cover is refused: an unknown variant as the argument or in a pattern, and a guard. -/
theorem unknown_refused : feedText Src.forRequest "RequestType::Other" = none ∧ firstArm "RequestType::ForYou" (.cons (.arm (.path "RequestType::Other") .nil .wild) .nil) = none ∧
    firstArm "RequestType::ForYou" (.cons (.arm .wild (.bool true) .wild) .nil) = none := by decide +kernel

end HistoryProof
