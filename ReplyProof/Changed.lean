import ReplyProof.Example

/-!
The two bodies one after the other, without the pipeline: `hydrate` gets the posts that `source` returned and the cell that
it left. Edge cases, and the texts of `ReplyProof.Edited`, which upstream does not have.
-/
namespace ReplyProof.Example
open Bridge (Rs)

/-- The outside of `hydrate` with another `build_reply_author_map`. -/
def mapped (map : Rs) (min max : Int) : World := { hydrating min max with
  own := fun f vs => if f = "Self::build_reply_author_map" then
    match run {} map vs none with | .gave v _ => some v | _ => none
    else none }

structure Case where
  answer : Answer := .posts network
  cell : Option (List Reply) := none
  min : Int := 1
  max : Int := 2
  source : Rs := Src.source
  hydrate : Rs := Src.hydrate
  map : Rs := Src.buildReplyAuthorMap
  query : Asked := { blocked := [40] }

namespace Case
variable (c : Case)

def fetched : Done := run ({ rpc := fun _ _ => c.answer } : Outside).world c.source [thunder true, c.query.val] (cellV c.cell)

/-- The replies in the cell after `source`. -/
def left : Option (List (Int × Int)) := match c.fetched.cell with
  | some (.list vs) => some (vs.map fun v => match v with | .struct _ [(_, .int a), (_, .int t)] => (a, t) | _ => (0, 0))
  | _ => none

/-- The posts with a face, and their faces. `none`: `source` gave no posts, or `hydrate` did not end. -/
def faces : Option (List (Int × List Int)) := match c.fetched with
  | .gave (.ok (.list ps)) cell => match run (mapped c.map c.min c.max) c.hydrate [.unit, c.query.val, .list ps] cell with
    | .gave (.list rs) _ => some (((ps.map fun p => (seenIn (fieldsOf p)).tweet).zip (rs.map fun r => match r with | .ok d => shownIn (fieldsOf d) | _ => [])).filter (·.2 ≠ []))
    | _ => none
  | _ => none
end Case

/-- The published texts. -/
theorem published : ({} : Case).left = some [(30, 1), (20, 1), (20, 1), (40, 1), (10, 1), (20, 6), (20, 7), (50, 99)] ∧
    ({} : Case).faces = some [(1, [20, 30]), (6, [20])] := by decide +kernel

/-! ### Edge cases of the published texts -/

/-- **The first write stays.** A cell that is already set keeps its content, and the faces are those of the old replies. -/
theorem first_write : ({ cell := some [⟨77, 1⟩] } : Case).left = some [(77, 1)] ∧ ({ cell := some [⟨77, 1⟩] } : Case).faces = some [(1, [77])] := by
  decide +kernel

/-- No replies among the posts: the cell is set to an empty list. An error leaves it as it was. -/
theorem empty_and_error : ({ answer := .posts [{ post := 1, author := 10 }] } : Case).left = some [] ∧
    ({ answer := .posts [{ post := 1, author := 10 }] } : Case).faces = some [] ∧
    ({ answer := .refused (.str "down") } : Case).left = none ∧ ({ answer := .refused (.str "down"), cell := some [⟨77, 1⟩] } : Case).left = some [(77, 1)] := by
  decide +kernel

/-- **A minimum of 0**, which is the published default. Every root post takes a slot, also one that nobody replied to. So
with two slots post 5 takes the second and post 6 has no face. A limit of 0, also a default, and a negative one show nobody. -/
theorem slots : ({ min := 0 } : Case).faces = some [(1, [20, 30])] ∧ ({ min := 1 } : Case).faces = some [(1, [20, 30]), (6, [20])] ∧
    ({ max := 0 } : Case).faces = some [] ∧ ({ max := -1 } : Case).faces = some [] ∧ ({ min := -5, max := 3 } : Case).faces = some [(1, [20, 30]), (6, [20])] := by
  decide +kernel

/-- **A negative id is read in two ways.** The cell has it as an `u64`. The candidate has no parent then, so it counts as a
root post and shows the reply to it. -/
theorem negative_id : ({ answer := .posts [{ post := 1, author := 10, replyTo := some (-1) }, { post := 2, author := 20, replyTo := some 1 }] } : Case).left =
      some [(10, 18446744073709551615), (20, 1)] ∧
    ({ answer := .posts [{ post := 1, author := 10, replyTo := some (-1) }, { post := 2, author := 20, replyTo := some 1 }] } : Case).faces = some [(1, [20])] := by
  decide +kernel

/-! ### Other texts -/

/-- **Without the write there are no faces.** And with a write before the call, the replies that come later are lost. -/
theorem other_source : ({ source := Edited.noWrite } : Case).left = none ∧ ({ source := Edited.noWrite } : Case).faces = some [] ∧
    ({ source := Edited.earlyWrite } : Case).left = some [] ∧ ({ source := Edited.earlyWrite } : Case).faces = some [] ∧
    ({ source := Edited.earlyWrite, answer := .refused (.str "down") } : Case).left = some [] ∧
    ({ source := Edited.rootTarget } : Case).left = some [(30, 1), (20, 1), (20, 1), (40, 1), (10, 1), (20, 6), (20, 7), (50, 98)] := by decide +kernel

/-- **Three changes in the hydrator.** The other parameter as the minimum: post 6 falls out. Without the test for the own author: 10 is on
their own post. Without the exclusion: 40, whom the viewer blocked, is shown. -/
theorem other_hydrate : ({ hydrate := Edited.wrongLimit } : Case).faces = some [(1, [20, 30])] ∧
    ({ hydrate := Edited.withSelf } : Case).faces = some [(1, [10, 20, 30]), (6, [20])] ∧
    ({ map := Edited.withBlocked } : Case).faces = some [(1, [20, 30, 40]), (6, [20])] := by decide +kernel

/-- So `source_run` is about this text and not about any text. -/
theorem source_run_needs_text : ¬ ∀ (o : Outside) (capi : Bool) (q : Asked) (cell : Option (List Reply)),
    run o.world Edited.noWrite [thunder capi, q.val] (cellV cell) = fetches q cell (answered o capi q) := by
  intro h
  have x := congrArg Done.cell (h { rpc := fun _ _ => .posts network } true {} none)
  exact absurd (congrArg Option.isSome x) (by decide +kernel)

end ReplyProof.Example
