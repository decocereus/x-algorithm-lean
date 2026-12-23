import RequestPathProof.Model
import ScoringInputs

/-!
What the ranker's value model reads in the request: the parsed `from_rank_candidate`, `exclude_ineligible_heads`, `candidate_inputs` and
`scoring_context` of `vm-ranker/scoring/value_model.rs`, run on the messages of `Model.lean`.

`ScoringInputs` runs them on an encoding with fewer fields. Here the message has every field that the home mixer sets.
-/
namespace RequestPathProof
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open Bridge.Machine (Reads toW)
open ForYou.Scoring (Arith Libm Post' Payload RankCand CtxParams)
open LocalValueProof (sourceV sentScoresV proto_read)
open ScoringInputs (ofS ofC candV ctxV paramsV fromRankFn excludeFn candidateFn contextFn flags Table)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- What the ranker decodes from the bytes, as far as `Scoring.lean` has it. No bytes are no payload. -/
def Row.payload (r : Row α) : Option (Payload α) := if r.sheet.blank then none else some {
  reply_ineligible := r.sheet.labels.marks.reply, share_ineligible := r.sheet.labels.marks.share, click_ineligible := r.sheet.labels.marks.click,
  quoted_tweet_id := r.sheet.quoted, source_post_ids := r.sheet.sources, media_ids := r.sheet.mediaIds, md5s := r.sheet.md5s }
/-- A row in the terms of `Scoring.lean`. The value model does not read the two counts, so they are left out, as in `LocalValue.lean`. -/
def Row.rank (r : Row α) : RankCand α where
  tweet_id := r.post.tweet_id
  author_id := r.post.author_id
  retweeted_tweet_id := r.post.retweeted.getD 0
  score := r.score
  in_network := r.post.in_network.getD false
  is_reply := r.post.in_reply_to.isSome
  is_retweet := r.post.retweeted.isSome
  is_mutual_follow_author := r.post.mutual_follow == some true
  cold_start_lift_to_rank := r.lift
  min_video_duration_ms := r.post.min_video_duration_ms
  phoenix_scores := some r.post.phoenix_scores
  weighted_score := r.weighted
  payload := r.payload
/-- The request as `ScoringInputs` has it. -/
def Request.req (r : Request α) : ScoringInputs.Req α where
  viewer_id := r.viewerId
  viewer := r.viewer.map (·.now)
  following := 0
  topic := r.topicRequest
  include_top_heads := r.topHeads
  include_all_heads := r.allHeads
  candidates := r.rows.map fun x => (x.sheet.blank, x.rank)

/-- The message under the name that the ranker's texts give its type. All fields are the same. -/
def Request.seen (r : Request α) : Val α := match r.enc with
  | .struct _ fs => .struct "RankRequest" fs
  | v => v

/-- **The parsed `from_rank_candidate`** on a row of the message. -/
theorem row_read (R : Reads fm m) (r : Row α) (W : Bridge.Weights α) : fromRankFn fm [r.enc, i32V W.min_video_duration_ms] =
    .ok (candV (ForYou.Scoring.candInput (toW W) false r.rank), [none, none]) := by
  have e := proto_read (fm := fm) r.post.phoenix_scores r.extra
  cases hd : r.post.min_video_duration_ms <;>
    simp [fromRankFn, sir, ScoringInputs.enclose, ScoringInputs.Src.fromRankCandidate, Row.enc, e, hd, optV, i32V, boolV, candV, ofC,
      Bridge.Inputs.enc, Bridge.Inputs.fields, ForYou.Scoring.candInput, Row.rank, toW, R.lit, R.zero]

/-- **The parsed `exclude_ineligible_heads`** on a row of the message clears what the marks of the row say. -/
theorem row_exclude (r : Row α) (s : ForYou.Scoring.Scores α) : excludeFn fm [r.enc, (ofS s).enc] =
    .ok (.list ((flags r.rank.payload).map .bool), [none, some (ofS (ForYou.Scoring.excludeHeads r.rank.payload s)).enc]) := by
  have p : r.rank.payload = r.payload := rfl
  rw [p, Row.payload]
  cases hb : r.sheet.blank with
  | true => simp [excludeFn, sir, ScoringInputs.Src.excludeHeads, Row.enc, Sheet.bytes, hb, ScoringInputs.decodeFn, flags, ForYou.Scoring.excludeHeads]
  | false =>
    cases h1 : r.sheet.labels.marks.reply <;> cases h2 : r.sheet.labels.marks.share <;> cases h3 : r.sheet.labels.marks.click <;>
      simp [excludeFn, sir, Bridge.Scores.fields, Bridge.Scores.enc, ScoringInputs.Src.excludeHeads, Row.enc, Sheet.bytes, Sheet.enc, Sheet.fields, hb,
        ScoringInputs.decodeFn, flags, ForYou.Scoring.excludeHeads, h1, h2, h3, ofS]

open ScoringInputs in
/-- **The parsed `candidate_inputs`** on the message gives one input per row, in the order of the rows. -/
theorem inputs_read (h : Reads fm m) {t : List (String × Val α)} {p : CtxParams α} {x : Bool} (ht : Table t p x)
    (r : Request α) (W : Bridge.Weights α) (hl : r.rows.length < 2 ^ 64) :
    candidateFn fm [r.seen, paramsV t, W.enc] = .ok (.list ((r.rows.map fun c =>
      ForYou.Scoring.candInput (toW W) x c.rank).map candV), [none, none, none]) := by
  simp [candidateFn, sir, Src.candidateInputs, Request.seen, Request.enc, paramsV, ht.exclude]
  generalize hf : enclose _ _ = f
  generalize hr : ("exclude_ineligible", Ent.val (Val.bool x)) :: _ = rest
  obtain ⟨s, q, a, b, d, rfl, -⟩ := mapF_inv (f := f) (e := Row.enc) (g := fun c => candV (ForYou.Scoring.candInput (toW W) x c.rank))
    (P := fun n s => ∃ a b d : Nat, s = ("excluded", Ent.val (Val.list
      [Val.int .u64 (a : Int), Val.int .u64 (b : Int), Val.int .u64 (d : Int)])) :: rest ∧
      a + n < 2 ^ 64 ∧ b + n < 2 ^ 64 ∧ d + n < 2 ^ 64)
    (by
      rintro n s c ⟨a, b, d, rfl, ha, hb, hd⟩
      have w : W.enc = .struct "ValueModelWeights" W.fields := rfl
      have ms : Bridge.assoc "min_video_duration_ms" W.fields = some (i32V W.min_video_duration_ms) := by
        simp [Bridge.Weights.fields, sir]
      have e := row_read h c W
      cases x with
      | false =>
        refine ⟨_, ?_, a, b, d, rfl, by omega, by omega, by omega⟩
        subst hf hr
        simp [enclose, sir, w, ms, e]
      | true =>
        have g := row_exclude (fm := fm) c (c.rank.phoenix_scores.getD {})
        have ks : ∃ p q r, flags c.rank.payload = [p, q, r] := by cases c.rank.payload <;> exact ⟨_, _, _, rfl⟩
        obtain ⟨p, q, r, k⟩ := ks
        have one : ∀ (a : Nat) (p : Bool), a + (n + 1) < 2 ^ 64 → (Bridge.mkInt .u64 ((a : Int) + if p then 1 else 0) : Option (Val α)) =
            some (.int .u64 ((a + if p then 1 else 0 : Nat) : Int)) := by
          intro a p h; rw [fits]
          · cases p <;> simp
          · cases p <;> simp [Bridge.IntTy.lo, Bridge.IntTy.hi] <;> omega
        refine ⟨_, ?_, a + (if p then 1 else 0), b + (if q then 1 else 0), d + (if r then 1 else 0), rfl,
          by split <;> omega, by split <;> omega, by split <;> omega⟩
        subst hf hr
        rw [k] at g
        simp [enclose, sir, w, ms, e, candV, ofC, Bridge.Inputs.enc, Bridge.Inputs.fields, ForYou.Scoring.candInput, g, roundW, one, ha, hb, hd])
    r.rows 0 _ ⟨0, 0, 0, rfl, by simpa using hl, by simpa using hl, by simpa using hl⟩
  rw [show ((0 : Nat) : Int) = 0 from rfl] at q
  rw [q]
  subst hr
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> by_cases hd : 0 < d <;>
    simp [sir, round, ha, hb, hd]

end RequestPathProof
