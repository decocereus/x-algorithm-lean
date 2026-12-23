import ContentReplyProof.Value
import ReplyPathProof.Examples
import ReplyPathProof.Witness

/-!
Small messages through the parsed `rank` with the parsed content dedup.

All posts of a message have different ids and authors, and none is a repost. In sections 2 to 4 the numbers are exact fractions and the answer of the value model is made up. In section 5 the value model is
the parsed one, on `f64` and at the published parameters. `ask_is` and `rank_dedups` turn a run into the formula, which the kernel computes.
-/
namespace ContentReplyProof.Examples
open Bridge (Val FloatModel rat)
open Bridge.Machine (f64 floatLibm ctxS totals_rat totals_float f64_reads unit_float sortable_float)
open ReplyPathProof
open ReplyPathProof.Examples (Shown shown Seen)
open ReplyPathProof.Witness (switches published)
open ForYou.Scoring (Arith VmOut Post')
open ContentProof (applyFn)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## 1. Messages -/

section
variable {α : Type} [Arith α]
/-- A post with the score that is sent for it, and what the payload holds. -/
def line (id : Nat) (sheet : RequestPathProof.Sheet α) (score : Option α := none) : Line α where
  post := { tweet_id := id, author_id := id + 1000 }
  score := score
  lift := none
  extra := []
  weighted := none
  ids := []
  favs := none
  reposts := none
  sheet := sheet
def plain (id : Nat) (score : Option α := none) : Line α := line id {} score
/-- Post `id` quotes post `target`. -/
def quote (id target : Nat) (score : Option α := none) : Line α := line id { quoted := target } score
/-- A post with media: their ids and their digests. -/
def shows (id : Nat) (media : List Nat) (md5s : List String := []) (score : Option α := none) : Line α := line id { mediaIds := media, md5s := md5s } score

/-- A request without a viewer context. -/
def wire (rows : List (Line α)) : Wire α where
  viewerId := 7
  time := 0
  rows := rows
  viewer := none
  topicRequest := false
  topHeads := false
  allHeads := false
  history := []
  servedType := .none
  payload := none

/-- No two posts have one id or one author, and none is a repost. So the filters of the home mixer that look at the ids of posts and of originals find no repeat among them. -/
abbrev Ordinary (ls : List (Line α)) : Prop := (ls.map (·.post.tweet_id)).Nodup ∧ (ls.map (·.post.author_id)).Nodup ∧ ls.all (·.post.retweeted.isNone) = true

def headsFit {β : Type} (n : Nat) : Option (List β) → Bool
  | none => true
  | some h => decide (h.length = n)
/-- The value model has `n` numbers of each kind. -/
def fits (n : Nat) : Option (VmOut α) → Bool
  | none => true
  | some v => decide (v.scores.length = n) && decide (v.weighted.length = n) && headsFit n v.top_heads
theorem even_of {n : Nat} : ∀ {vm : Option (VmOut α)}, fits n vm = true → Even vm n
  | none, _ => Even.none n
  | some v, h => by
    have h : (decide (v.scores.length = n) && decide (v.weighted.length = n) && headsFit n v.top_heads) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨a, b⟩, c⟩ := h
    refine ⟨fun w e => ?_, fun w e => ?_, fun w hs e t => ?_⟩
    · cases e; exact of_decide_eq_true a
    · cases e; exact of_decide_eq_true b
    · cases e
      rw [t] at c
      exact of_decide_eq_true (show decide (hs.length = n) = true from c)
end

/-! ## 2. The server -/

/-- The value model gives `vm`. The parameters are the published ones. Demotion, the rest of the critic, DPP and the parameter for content dedup are never used, and here each stops the run. -/
def outside (vm : Option (VmOut Rat)) : Outside Rat where
  compute vs := match vs with
    | [_, _, _, _, _] => .ok (modelV vm, [none, none, none, none, none])
    | _ => .stuck "compute"
  resolve _ := LocalValueProof.Witness.table rat "weighted"
  anonymous := LocalValueProof.Witness.table rat "weighted"
  demote _ := .stuck "demotion"
  dedup _ := .stuck "the parameter"
  critic _ := .stuck "critic"
  diversify _ _ _ := .stuck "DPP"
  history _ := []
  codes _ := []
  dropped := false
/-- A config and no DPP. -/
def server {α : Type} : Server α := ⟨none, false, true⟩

theorem made (vm : Option (VmOut Rat)) (ls : List (Line Rat)) (E : fits ls.length vm = true) (few : ls.length < 2 ^ 64) : Setting rat (outside vm) server (wire ls) .none (switches rat) vm where
  config := rfl
  no_dpp := rfl
  has := published rat "weighted"
  demotion := rfl
  critic := Or.inr (Or.inl (show rat.eq (rat.lit 0 1) (rat.lit 0 1) = true by decide +kernel))
  dedup := rfl
  model := rfl
  even := even_of E
  few := few

/-- `rank` with the parsed content dedup, as id, score, weighted score and names of the heads. -/
def ask (vm : Option (VmOut Rat)) (ls : List (Line Rat)) : Shown := shown (rankWith rat (outside vm) (applyFn rat) [(wire ls).seen, server.enc .none])
/-- The value model gives these final and weighted scores. -/
def model (scores weighted : List Rat) (heads : Option (List (List (String × Rat × Rat))) := none) : Option (VmOut Rat) := some ⟨⟨weighted, scores⟩, false, heads⟩

theorem ask_is {vm : Option (VmOut Rat)} {ls : List (Line Rat)} {out : List Seen} (E : fits ls.length vm = true) (few : ls.length < 2 ^ 64)
    (h : shown (.ok (.ctor "Ok" [.list ((answer rat true vm (wire ls)).map OutcomeProof.Row.enc)], [none, none])) = .rows out) : ask vm ls = .rows out := by
  unfold ask
  rw [rank_dedups (fm := rat) rfl totals_rat (made vm ls E few)]
  exact h

local macro "by_formula" : tactic => `(tactic| exact ask_is (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-! ## 3. Two posts with one key -/

def twoQuotes : List (Line Rat) := [quote 21 99, quote 22 99]
def oneMedia : List (Line Rat) := [shows 31 [701], shows 32 [702, 701]]
def oneDigest : List (Line Rat) := [shows 31 [701] ["d1"], shows 32 [702] ["d2", "d1"]]
/-- Two quotes of different posts, and two posts with different media. One media id has the number of a quoted post. -/
def noKey : List (Line Rat) := [quote 21 99, quote 22 98, shows 31 [701] ["d1"], shows 32 [99] ["d2"]]

theorem all_ordinary : Ordinary twoQuotes ∧ Ordinary oneMedia ∧ Ordinary oneDigest ∧ Ordinary noKey := by decide +kernel

/-- Two quotes of post 99, which is not in the request. The one with the lower score is sent back with 0, whichever it is. Its weighted score and its heads are as before. In the first run that is the
higher weighted score. -/
theorem quotes_of_one : ask (model [5, 3] [7, 9] (some [[("like", 1, 1)], [("reply", 2, 1)]])) twoQuotes = .rows [(21, 5, some 7, ["like"]), (22, 0, some 9, ["reply"])] ∧
    ask (model [3, 5] [7, 9]) twoQuotes = .rows [(21, 0, some 7, []), (22, 5, some 9, [])] := ⟨by by_formula, by by_formula⟩
/-- One media id in common, and then one digest. -/
theorem media_of_one : ask (model [5, 3] [7, 9]) oneMedia = .rows [(31, 5, some 7, []), (32, 0, some 9, [])] ∧
    ask (model [5, 3] [7, 9]) oneDigest = .rows [(31, 5, some 7, []), (32, 0, some 9, [])] := ⟨by by_formula, by by_formula⟩
/-- No key in common: each row has the score of the value model. -/
theorem nothing_in_common : ask (model [5, 3, 4, 2] [1, 2, 3, 4]) noKey = .rows [(21, 5, some 1, []), (22, 3, some 2, []), (31, 4, some 3, []), (32, 2, some 4, [])] := by by_formula
/-- On a tie the first of the two keeps its score. -/
theorem first_of_equals : ask (model [5, 5] [7, 9]) twoQuotes = .rows [(21, 5, some 7, []), (22, 0, some 9, [])] := by by_formula

/-- **The order changes.** Before content dedup post 22 has a higher score than post 11. After it post 11 has. -/
theorem falls_behind : ask (model [5, 3, 1] [5, 3, 1]) (twoQuotes ++ [plain 11]) = .rows [(21, 5, some 5, []), (22, 0, some 3, []), (11, 1, some 1, [])] := by by_formula
/-- **Below zero it is the other way.** The repeat gets 0, and that is more than the score of the post that it repeats. -/
theorem climbs_from_below : ask (model [-1, -2] [-1, -2]) twoQuotes = .rows [(21, -1, some (-1), []), (22, 0, some (-2), [])] := by by_formula
/-- A post without its score blocks no other. Post 32 shares one media id with post 31 and another with post 33. -/
theorem no_chain : ask (model [9, 5, 3] [9, 5, 3]) [shows 31 [701], shows 32 [701, 702], shows 33 [702]] = .rows [(31, 9, some 9, []), (32, 0, some 5, []), (33, 3, some 3, [])] := by by_formula

/-! ## 4. Zero and missing -/

/-- **A zero and a missing score look the same in the reply, but only the zero takes part.** Here the value model is made to give nothing, so the scores are those that were sent. The parsed one always answers here. The post with 0 is above the one with
-1 and takes its score. A missing score takes nothing. -/
theorem zero_or_missing : ask none [quote 21 99 (some 0), quote 22 99 (some (-1))] = .rows [(21, 0, none, []), (22, 0, none, [])] ∧
    ask none [quote 21 99, quote 22 99 (some (-1))] = .rows [(21, 0, none, []), (22, -1, none, [])] := ⟨by by_formula, by by_formula⟩

/-! ## 5. The parsed value model -/

section
open LocalValueProof (rows Item)
open LocalValueProof.Witness (pow knobs PoolOf sentPool)
open ReplyPathProof.Witness (out tame)

/-- Two quotes of post 99 with cached weighted scores: one from out of network with 3.5, and one of a followed author with 3.3. -/
def pool : PoolOf Float := [
  ({ tweet_id := 21, author_id := 1021, in_network := some false, weighted_score := some ((f64 pow).lit 35 1) }, some { quoted_tweet_id := 99 }),
  ({ tweet_id := 22, author_id := 1022, in_network := some true, weighted_score := some ((f64 pow).lit 33 1) }, some { quoted_tweet_id := 99 })]
def sent : List (Item Float) := sentPool (floatLibm pow) (knobs (f64 pow) "weighted") pool
/-- The row of the message for a post. The payload holds the quoted post and nothing else. In the multiplicative mode the cached score would stay at home. -/
def asLine (i : Item Float) : Line Float where
  post := i.post
  score := some i.score
  lift := i.lift
  extra := []
  weighted := if (LocalValueProof.homeS (knobs (f64 pow) "weighted")).multiplicative then none else i.post.weighted_score
  ids := []
  favs := none
  reposts := none
  sheet := { quoted := 99 }
def quotes : Wire Float := wire (sent.map asLine)
/-- The parsed value model at the published parameters, without debias. Everything else stops the run. -/
def ranker : Outside Float where
  compute := ScoringInputs.computeFn (f64 pow) LocalValueProof.Witness.host
  resolve _ := LocalValueProof.Witness.table (f64 pow) "weighted"
  anonymous := LocalValueProof.Witness.table (f64 pow) "weighted"
  demote _ := .stuck "demotion"
  dedup _ := .stuck "the parameter"
  critic _ := .stuck "critic"
  diversify _ _ _ := .stuck "DPP"
  history _ := []
  codes _ := []
  dropped := false

theorem quotes_ordinary : Ordinary quotes.rows := by decide +kernel
theorem quotes_calm : tame "weighted" pool = true := by count
/-- The final and the weighted scores of the value model. -/
theorem quotes_valued : (out "weighted" pool).scores = [2.625, (f64 pow).lit 33 1] ∧ (out "weighted" pool).weighted = [(f64 pow).lit 35 1, (f64 pow).lit 33 1] := by count

theorem quotes_pool : quotes.req.candidates.map (·.2) = rows (knobs (f64 pow) "weighted") sent := by
  have each : ∀ i ∈ sent, (asLine i).rank = Item.row (knobs (f64 pow) "weighted") i := by
    intro i h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  show ((sent.map asLine).map fun x => (x.sheet.blank, x.rank)).map (·.2) = sent.map (Item.row _)
  simp only [List.map_map]
  exact List.map_congr_left each

/-- **Every condition of `Values` holds** for this server and this message. -/
theorem quotes_values : Values (f64 pow) (floatLibm pow) ranker LocalValueProof.Witness.host server quotes (knobs (f64 pow) "weighted") (switches (f64 pow)) ((f64 pow).lit 75 2) true sent (fun _ => []) where
  link := rfl
  weights := rfl
  scores := rfl
  debias := rfl
  heads _ := rfl
  config := rfl
  no_dpp := rfl
  full := LocalValueProof.Witness.full _ _
  has := published _ _
  context := ⟨ScoringInputs.publishedCtx (f64 pow), LocalValueProof.Witness.context _ _, by
    show RequestPathProof.plainContext _ = _
    unfold RequestPathProof.plainContext ScoringInputs.publishedCtx ctxS ForYou.Scoring.classFactors
    simp only [show Arith.le (ForYou.Scoring.zero : Float) ((f64 pow).neg ((f64 pow).lit 10 1)) = false from by decide +kernel, Bool.and_false, Bool.not_false, Bool.and_self, ite_true]⟩
  demotion := rfl
  critic := Or.inr (Or.inl (show (f64 pow).eq ((f64 pow).lit 0 1) ((f64 pow).lit 0 1) = true by decide +kernel))
  dedup := rfl
  sigma := by show (f64 pow).le ((f64 pow).lit 0 1) ((f64 pow).lit 0 1) = true; decide +kernel
  pool := quotes_pool
  viewer := by decide +kernel
  now := by decide +kernel
  size := by decide +kernel
  pre := rfl
  diversity := rfl
  authors _ := Nat.lt_of_le_of_lt List.count_le_length (by decide +kernel)
  lifts i hi n hn := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hi
    cases hn
  sorts := sortable_float pow _ (by
    intro x hx
    have := List.all_eq_true.mp quotes_calm x hx
    simpa using this)

/-- **The whole run on `f64`.** The value model gives 2.625 to post 21 and 3.3 to post 22. Content dedup takes the score of post 21, because both quote post 99. In the reply post 21 has 0 and still its weighted
score of 3.5, which is the higher one. The `rank` that runs is the parsed one, with the parsed value model and the parsed content dedup. -/
theorem quotes_reply (D : Val Float) : ∃ rs : List (OutcomeProof.Row Float), rankWith (f64 pow) ranker (applyFn (f64 pow)) [quotes.seen, server.enc D] = .ok (.ctor "Ok" [.list (rs.map OutcomeProof.Row.enc)], [none, none]) ∧
    rs.map (·.id) = [21, 22] ∧ rs.map (·.score) = [(f64 pow).lit 0 1, (f64 pow).lit 33 1] ∧ rs.map (·.weighted) = [some ((f64 pow).lit 35 1), some ((f64 pow).lit 33 1)] := by
  have S := values_set (f64_reads pow) (totals_float pow) (unit_float pow) quotes_values D
  refine ⟨_, rank_dedups (fm := f64 pow) rfl (totals_float pow) S, ?_, ?_, ?_⟩
  · exact (answer_each S.even).2.trans rfl
  · refine (answer_scores S.even).trans ?_
    show filled (f64 pow) (ContentProof.cleared true (keys quotes) ((out "weighted" pool).scores.map some)) = _
    rw [quotes_valued.1]; decide +kernel
  · refine (answer_weighted S.even).trans ?_
    show (out "weighted" pool).weighted.map some = _
    rw [quotes_valued.2]; rfl
end

end ContentReplyProof.Examples
