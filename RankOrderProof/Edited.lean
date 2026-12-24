import ReplyPathProof.Source

/-!
Two copies of the text of `rank` that upstream does not have. In each, content dedup and the critic change places on one of the two paths. Each is
made here from the literal in `ReplyPathProof/Source.lean` and goes through the same parser, so nothing else can differ. The short fragments are
from `vm-ranker/scoring/mod.rs` in [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122)
at `706805eb64838b32149655d53aad106794f71122` (Apache-2.0, see `licenses/`).
-/
namespace RankOrderProof

open Lean Elab Command Term Meta in
/-- `edited_rank g of f, "old" => "new"` is `reply_item` for the text of `f` with `old` replaced. `old` must occur once. -/
elab "edited_rank " id:ident " of " src:ident ", " old:str " => " new:str : command => do
  let f ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (src.getId ++ `src))
  let some (.lit (.strVal text)) := (← getConstInfo f).value? | throwError "{f}: not a string"
  let [a, b] := text.splitOn old.getString | throwError "the old text must occur once"
  elabCommand (← `(reply_item $id $(Syntax.mkStrLit (a ++ new.getString ++ b))))

namespace Edited

-- Without DPP the critic runs before content dedup.
edited_rank plainSwapped of ReplyPathProof.Src.rank, "    content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);
    critic::apply(&req, params.as_ref(), &mut served_pre_dpp);
    let served =" => "    critic::apply(&req, params.as_ref(), &mut served_pre_dpp);
    content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);
    let served ="

-- With DPP the critic runs before content dedup.
edited_rank dppSwapped of ReplyPathProof.Src.rank, "            content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);
            critic::apply(&req, params.as_ref(), &mut served_pre_dpp);
            let mut memo" => "            critic::apply(&req, params.as_ref(), &mut served_pre_dpp);
            content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);
            let mut memo"

end Edited
end RankOrderProof
