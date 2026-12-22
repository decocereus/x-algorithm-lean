import OutputProof.Source

/-! Upstream texts with one edit each, for the negative controls in `OutputProof.Example`. None of them is X's code. -/
namespace OutputProof

open Lean Elab Command Term Meta in
/-- `edited_output g of f, "old" => "new"` is `output_item g` for the text of `f` with `old` replaced. `old` must occur once. -/
elab "edited_output " id:ident " of " src:ident ", " old:str " => " new:str : command => do
  let f ← liftCoreM (realizeGlobalConstNoOverload src)
  let some text := (← getEnv).find? (f ++ `src) |>.bind (·.value?) | throwError "{f}: no text"
  let .lit (.strVal text) := text | throwError "{f}: no literal"
  let parts := text.splitOn old.getString
  unless parts.length == 2 do throwError "{id}: found {parts.length - 1} times"
  elabCommand (← `(output_item $id $(Syntax.mkStrLit (new.getString.intercalate parts))))

namespace Edited

-- The posts from last to first.
edited_output reversed of Src.candidatesToScoredPosts, "        .iter()
        .map(|candidate|" => "        .iter()
        .rev()
        .map(|candidate|"

-- A post under the ID of its author.
edited_output byAuthor of Src.candidatesToScoredPosts, "tweet_id: candidate.tweet_id," => "tweet_id: candidate.author_id,"

-- Sort indexes that rise.
edited_output ascending of Src.makeUrtTimeline, "initial_sort_index - i as i64" => "initial_sort_index + i as i64"

-- A carousel shows the repost itself.
edited_output reposts of Src.asSourceTweet, "tweet_id: video.retweeted_tweet_id," => "tweet_id: video.tweet_id,"

end Edited
end OutputProof
