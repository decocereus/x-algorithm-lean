import HandlerProof.Source

/-!
Copies of the text with one deliberate change each, for the negative controls in `HandlerQueries.lean`. None of this is
X's code as published. Each copy goes through the same parser.
-/
namespace HandlerProof
open Bridge (Rs)

open Lean Elab Command Term Meta in
/-- `edited_handler g of f, "old" => "new"` is `handler_item` for the text of `f` with `old` replaced. `old` must occur once. -/
elab "edited_handler " id:ident " of " src:ident ", " old:str " => " new:str : command => do
  let f ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (src.getId ++ `src))
  let some (.lit (.strVal text)) := (← getConstInfo f).value? | throwError "{f}: not a string"
  let [a, b] := text.splitOn old.getString | throwError "the old text must occur once"
  elabCommand (← `(handler_item $id $(Syntax.mkStrLit (a ++ new.getString ++ b))))

namespace Edited

-- The Following feed no longer limits its query to the network.
edited_handler openFollowing of Src.followingUrtHandler, "        query.in_network_only = true;\n" => ""
edited_handler openRanked of Src.rankedUrtHandler, "query.in_network_only = true" => "query.in_network_only = false"
edited_handler openDebugFollowing of Src.debugFollowingHandler, "        query.in_network_only = true;\n" => ""
edited_handler openDebugRanked of Src.debugRankedHandler, "        query.in_network_only = true;\n" => ""
-- The posts to score are lost.
edited_handler noSeeds of Src.phoenixScoresHandler, "        query.seed_candidate_post_ids = candidate_tweet_ids;\n" => ""
-- The debug method does not ask for the scores, or drops the overrides.
edited_handler noScores of Src.debugScoredPostsHandler, "        query.return_backbone_scores = true;\n" => ""
edited_handler noOverrides of Src.debugPhoenixScoresHandler, "                fs_overrides,\n" => "                Default::default(),\n"
-- Test users are like everybody else.
edited_handler noTestUsers of Src.runScoredPosts, "params::TEST_USER_IDS.contains(&query.user_id)" => "false"
-- Everybody else is like a test user.
edited_handler turned of Src.getFollowingFeed, "if params::TEST_USER_IDS" => "if !params::TEST_USER_IDS"

end Edited
end HandlerProof
