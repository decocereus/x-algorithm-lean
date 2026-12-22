import ServerProof.Source

/-!
Copies of the text with one deliberate change each, for the negative controls in `ServerPath.lean`. None of this is X's
code as published. Each copy goes through the same parser.
-/
namespace ServerProof
open Bridge (Rs)

open Lean Elab Command Term Meta in
/-- `edited_item g of f, "old" => "new"` is `server_item` for the text of `f` with `old` replaced. `old` must occur once. -/
elab "edited_item " id:ident " of " src:ident ", " old:str " => " new:str : command => do
  let f ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (src.getId ++ `src))
  let some (.lit (.strVal text)) := (← getConstInfo f).value? | throwError "{f}: not a string"
  let [a, b] := text.splitOn old.getString | throwError "the old text must occur once"
  elabCommand (← `(server_item $id $(Syntax.mkStrLit (a ++ new.getString ++ b))))

namespace Edited

-- The profile service gets a second.
edited_item patient of Src.fetchViewerData, "VIEWER_ROLES_TIMEOUT_MS" => "1000"
-- The setting of the account is ignored.
edited_item deaf of Src.build, "proto_query.in_network_only || viewer_data.allow_for_you_recommendations == Some(false)" =>
  "proto_query.in_network_only"
-- The trace frame goes below the first item.
edited_item second of Src.getForYouFeed, "                0,\n" => "                1,\n"
-- The trace frame is asked for whether it is shown or not.
edited_item eager of Src.getForYouFeed, "filter(|_| show_frame)" => "filter(|_| true)"
-- Every other user counts as a test user.
edited_item turned of Src.getForYouFeed, "if params::TEST_USER_IDS" => "if !params::TEST_USER_IDS"
-- The card of a post is one row lower.
edited_item lower of Src.addCards, "|&(j, _)| j == i" => "|&(j, _)| j + 1 == i"

end Edited
end ServerProof
