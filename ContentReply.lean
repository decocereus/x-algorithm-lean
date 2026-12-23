import ContentReplyProof.Examples

/-!
# The reply of the ranker after content dedup

`RankReplyPath.lean` runs the parsed `rank` of `vm-ranker/scoring/mod.rs` and takes the body of content dedup as a parameter. `RankContentDedup.lean` runs the parsed `content_dedup::apply` alone. Here one
runs inside the other: `rank` calls the parsed `apply` on the message that `rank` got and on the scores that it has at that point.

**The case.** A server with a config. DPP does not run, negativity demotion is off, the critic does nothing, and content dedup is on. With the declared parameters and without `--dpp-enabled` that is so.

**What comes back.** One row for each post, in the order of the message. A post that repeats a better one has the score 0. Every other post has the score from before content dedup, or 0 if it had none. The
weighted scores, the ids and the heads are the same as without content dedup.

* `runs_the_text`: the `rank` here is that of `RankReplyPath.lean` with another function for content dedup. `holds_posts`: every message that the home mixer makes has its own posts for it, without a condition.
* `reply`: what `rank` returns. `one_each`: no post is lost. `replaces_parameter`: with the rule for this message as its parameter, `rankFn` of `RankReplyPath.lean` returns the same.
* `one_row`: the two cases of a row. `scores_after`, `weighted_stays`, `rest_stays`: the columns. `missing_is_zero`: a missing score is sent as 0, but takes no part in content dedup. `none_missing_before`: with an answer of
  the value model there is none, so this is about a value model that fails.
* `parsed_value_model`: the same with the parsed value model, so that its answer is no assumption.
* `two_quotes`, `shared_media`, `no_shared_key`, `tie`, `order_changes`, `below_zero`, `repeat_blocks_none`, `zero_and_missing`: small messages with made-up scores. `quotes_on_f64`: one on `f64` with the parsed value model.

**The assumptions** are the fields of `Setting`, or of `Values` with the parsed value model. None of them is about content dedup or about the reply. `Setting` needs an answer of the value model with one number for
each post. The scores may be anything, also NaN: content dedup leaves those that are not finite as they are.

What stays open: the evaluators are written by hand, and `checks/ContentReply.py` compares them with rustc on samples only. That `decode` undoes `encode_to_vec` is assumed in the message. A digest is a string, and
only equality counts. All of this ends with the rows that `rank` returns. It says nothing about the merge at home, the feed, or how often a post repeats another. The limits are in `notes/ContentReply.md`.
-/
namespace ContentReply
open ContentReplyProof
open Bridge (Val FloatModel UnitOrdered)
open Bridge.Machine (Totals Reads f64)
open ReplyPathProof (Outside Server Switches OneEach rowAt' before filled rankFn)
open ContentProof (applyFn cleared Above Stays Shares)
open ForYou.Scoring (Arith Libm VmOut Cand RankCand)
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {v : Server α} {r : Wire α} {D : Val α} {k : Switches α} {vm : Option (VmOut α)}

/-! ## 1. The run -/

/-- **Only the function for content dedup differs.** With the one of `RankReplyPath.lean` in its place, `rankWith` is its `rank`. -/
theorem runs_the_text (fm : FloatModel α) (O : Outside α) : rankWith fm O (ReplyPathProof.dedupFn fm O) = rankFn fm O := parameter_link fm O

/-- **Every message holds its posts**, in the sense in which `RankContentDedup.lean` reads them. -/
theorem holds_posts (r : Wire α) : ContentProof.Message r.seen (keys r) := message_holds r

/-- **The parsed `rank` with the parsed `content_dedup::apply`.** `F` and `T`: `is_finite` and `total_cmp` are those of `Scoring.lean`. The rows are `answer`: the scores of the value model, or those of the message if it
gave none, then the rule of content dedup for the posts of this message, then 0 for each score that is missing. -/
theorem reply (F : fm.finite = Arith.fin) (T : Totals fm) (S : Setting fm O v r D k vm) :
    rankWith fm O (applyFn fm) [r.seen, v.enc D] = .ok (.ctor "Ok" [.list ((answer fm k.md5 vm r).map OutcomeProof.Row.enc)], [none, none]) := rank_dedups F T S

/-- **One row for each post**, with its id, in the order of the message. A post that repeats another is not left out. -/
theorem one_each (S : Setting fm O v r D k vm) : OneEach (posts r) (answer fm k.md5 vm r) := answer_each S.even

/-- **The parameter of `RankReplyPath.lean` is gone.** Its `rank` with the rule for this message returns what `rank` returns with the parsed text. -/
theorem replaces_parameter (F : fm.finite = Arith.fin) (T : Totals fm) (S : Setting fm O v r D k vm) :
    rankFn fm { O with dedup := fun l => .ok (cleared k.md5 (keys r) l) } [r.seen, v.enc D] = rankWith fm O (applyFn fm) [r.seen, v.enc D] := rank_is_rule F T S

/-! ## 2. The rows -/

/-- **One row.** `c` is post `i`, and `s` is its score before content dedup. If a row above it keeps its own score and shares a key with it, the score is 0. If not, it is `s`, or 0 if there is none. All else in the row
is what `ranked_candidates` takes from the message and from the value model. -/
theorem one_row (T : Totals fm) (md5 : Bool) {i : Nat} {c : Line α} {s : Option α} (hc : r.rows[i]? = some c) (hs : (before vm (posts r))[i]? = some s) :
    (Repeats md5 (keys r) (before vm (posts r)) i → (answer fm md5 vm r)[i]? = some (rowAt' vm i (posted c) (fm.lit 0 1))) ∧
      (¬Repeats md5 (keys r) (before vm (posts r)) i → (answer fm md5 vm r)[i]? = some (rowAt' vm i (posted c) (s.getD (fm.lit 0 1)))) := row_is T hc hs

/-- What `Repeats` says. -/
theorem repeats_is (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) (i : Nat) : Repeats md5 cs l i ↔
    ∃ x c j d, l[i]? = some (some x) ∧ Arith.fin x = true ∧ cs[i]? = some c ∧ Above l j i ∧ Stays md5 cs l j ∧ cs[j]? = some d ∧ Shares md5 c d := Iff.rfl

/-- The column of the scores. -/
theorem scores_after (S : Setting fm O v r D k vm) : (answer fm k.md5 vm r).map (·.score) = filled fm (cleared k.md5 (keys r) (before vm (posts r))) := answer_scores S.even

/-- **The weighted scores are those of the value model**, also for a post that lost its score. -/
theorem weighted_stays {o : VmOut α} (S : Setting fm O v r D k (some o)) : (answer fm k.md5 (some o) r).map (·.weighted) = o.weighted.map some := answer_weighted S.even

/-- **Ids, weighted scores and heads are the same as without content dedup.** -/
theorem rest_stays (S : Setting fm O v r D k vm) : (answer fm k.md5 vm r).map (fun w => (w.id, w.weighted, w.heads)) = (undeduped fm vm r).map (fun w => (w.id, w.weighted, w.heads)) :=
  answer_rest S.even

/-- **If the value model answers, no score is missing before content dedup.** By the source it always answers for a server with a config, because the message asks for it. So in this case the only scores that are
missing after it are those that content dedup took. -/
theorem none_missing_before (o : VmOut α) (r : Wire α) (i : Nat) : (before (some o) (posts r))[i]? ≠ some none := by
  show (o.scores.map some)[i]? ≠ some none
  rw [List.getElem?_map]
  cases o.scores[i]? <;> simp

/-- **A missing score is sent as 0 and takes no part.** The post repeats no other, and no other loses its score because of it. A real 0 does take part: see `zero_and_missing`. -/
theorem missing_is_zero (T : Totals fm) (md5 : Bool) {i : Nat} {c : Line α} (hc : r.rows[i]? = some c) (hs : (before vm (posts r))[i]? = some none) :
    (answer fm md5 vm r)[i]? = some (rowAt' vm i (posted c) (fm.lit 0 1)) ∧ ∀ j, ¬Above (before vm (posts r)) i j ∧ ¬Above (before vm (posts r)) j i := by
  obtain ⟨a, b⟩ := missing_is_out (md5 := md5) (keys r) (before vm (posts r)) hs
  exact ⟨(row_is T hc hs).2 a, b⟩

/-! ## 3. With the parsed value model -/

/-- **The answer of the value model is no assumption here.** `Values` has the conditions on the parameters and the numbers, and `valued` is what the parsed value model gives under them. -/
theorem parsed_value_model {m : Libm α} (F : fm.finite = Arith.fin) (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) {H : ScoringInputs.Host α} {K : LocalValueProof.Knobs α}
    {w : α} {x : Bool} {is : List (LocalValueProof.Item α)} {head : Cand α → List (String × α × α)} (V : Values fm m O H v r K k w x is head) (D : Val α) :
    rankWith fm O (applyFn fm) [r.seen, v.enc D] = .ok (.ctor "Ok" [.list ((answer fm k.md5 (some (valued m K w x H.rules is head r)) r).map OutcomeProof.Row.enc)], [none, none]) ∧
      (answer fm k.md5 (some (valued m K w x H.rules is head r)) r).map (·.weighted) = (valued m K w x H.rules is head r).weighted.map some :=
  have S := values_set R T h01 V D; ⟨rank_dedups F T S, answer_weighted S.even⟩
end

/-! ## 4. Small messages

`ask o posts` is the parsed `rank` with the parsed content dedup, on exact fractions, at the declared parameters. `model scores weighted` is a made-up answer of the value model. Each row shows the id, the score, the
weighted score and the names of the heads. -/

open ContentReplyProof.Examples

/-- The posts of these messages have different ids and authors, and none is a repost. So none of them is a repeat for a filter that looks at ids and originals only. -/
theorem ordinary : Ordinary twoQuotes ∧ Ordinary oneMedia ∧ Ordinary oneDigest ∧ Ordinary noKey ∧ Ordinary quotes.rows :=
  ⟨all_ordinary.1, all_ordinary.2.1, all_ordinary.2.2.1, all_ordinary.2.2.2, quotes_ordinary⟩

/-- **Two quotes of post 99**, which is not in the message. The lower score becomes 0, whichever post has it. In the first run that post has the higher weighted score, and it keeps it. -/
theorem two_quotes : ask (model [5, 3] [7, 9] (some [[("like", 1, 1)], [("reply", 2, 1)]])) twoQuotes = .rows [(21, 5, some 7, ["like"]), (22, 0, some 9, ["reply"])] ∧
    ask (model [3, 5] [7, 9]) twoQuotes = .rows [(21, 0, some 7, []), (22, 5, some 9, [])] := quotes_of_one
/-- **Two posts with one media id in common**, and two with one digest in common. -/
theorem shared_media : ask (model [5, 3] [7, 9]) oneMedia = .rows [(31, 5, some 7, []), (32, 0, some 9, [])] ∧
    ask (model [5, 3] [7, 9]) oneDigest = .rows [(31, 5, some 7, []), (32, 0, some 9, [])] := media_of_one
/-- **No key in common**: quotes of 99 and 98, and different media. A media id with the number of a quoted post is another key. All scores stay. -/
theorem no_shared_key : ask (model [5, 3, 4, 2] [1, 2, 3, 4]) noKey = .rows [(21, 5, some 1, []), (22, 3, some 2, []), (31, 4, some 3, []), (32, 2, some 4, [])] := nothing_in_common
/-- On a tie the first post stays. -/
theorem tie : ask (model [5, 5] [7, 9]) twoQuotes = .rows [(21, 5, some 7, []), (22, 0, some 9, [])] := first_of_equals
/-- **The order can change.** Post 22 had 3 and post 11 has 1. Now post 11 is ahead. -/
theorem order_changes : ask (model [5, 3, 1] [5, 3, 1]) (twoQuotes ++ [plain 11]) = .rows [(21, 5, some 5, []), (22, 0, some 3, []), (11, 1, some 1, [])] := falls_behind
/-- **Below zero the repeat ends up ahead**, because 0 is more than -1. -/
theorem below_zero : ask (model [-1, -2] [-1, -2]) twoQuotes = .rows [(21, -1, some (-1), []), (22, 0, some (-2), [])] := climbs_from_below
/-- A repeat blocks no other post. -/
theorem repeat_blocks_none : ask (model [9, 5, 3] [9, 5, 3]) [shows 31 [701], shows 32 [701, 702], shows 33 [702]] = .rows [(31, 9, some 9, []), (32, 0, some 5, []), (33, 3, some 3, [])] := no_chain
/-- **Zero and missing look the same in the reply and act differently before it.** Here the value model is made to give nothing, so the scores are those of the message. The parsed one does not do that with a config: see `none_missing_before`. In both runs post 21 comes back with 0. A 0 takes the score of
post 22, which is -1. A missing score leaves it. -/
theorem zero_and_missing : ask none [quote 21 99 (some 0), quote 22 99 (some (-1))] = .rows [(21, 0, none, []), (22, 0, none, [])] ∧
    ask none [quote 21 99, quote 22 99 (some (-1))] = .rows [(21, 0, none, []), (22, -1, none, [])] := zero_or_missing

/-- **On `f64` with the parsed value model.** Two quotes of post 99 at the published parameters, with the cached weighted scores 3.5 and 3.3. The first is from out of network, so its final score is 2.625, and content dedup
clears it. The reply has 0 and 3.3 as scores, and 3.5 and 3.3 as weighted scores. So the post with the higher weighted score is the one with 0. Every condition of `parsed_value_model` holds here. -/
theorem quotes_on_f64 (D : Val Float) : ∃ rs : List (OutcomeProof.Row Float),
    rankWith (f64 LocalValueProof.Witness.pow) ranker (applyFn (f64 LocalValueProof.Witness.pow)) [quotes.seen, server.enc D] = .ok (.ctor "Ok" [.list (rs.map OutcomeProof.Row.enc)], [none, none]) ∧
    rs.map (·.id) = [21, 22] ∧ rs.map (·.score) = [(f64 LocalValueProof.Witness.pow).lit 0 1, (f64 LocalValueProof.Witness.pow).lit 33 1] ∧
    rs.map (·.weighted) = [some ((f64 LocalValueProof.Witness.pow).lit 35 1), some ((f64 LocalValueProof.Witness.pow).lit 33 1)] := quotes_reply D

end ContentReply
