import ContentProof.Parts

/-! The first part of a pass: which keys the post has. -/
namespace ContentProof
open Bridge
open ForYou.Scoring (Arith RankCand Payload)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α]

def first1 : Rs := reduced% takeS 2 first
def first2 : Rs := reduced% dropS 2 first
theorem first_parts : first = first1.app first2 := rfl

/-- The field may hold a literal zero without its type. -/
theorem own_run (fm : FloatModel α) {n : String} {fs : List (String × Val α)} {vs : List (Val α)} (hq : assoc "candidates" fs = some (.list vs)) (P : Val α) (md5 : Bool)
    (o : List (Val α)) (t : State α) {i : Nat} (r : Nat) {m : String} {gs : List (String × Val α)} (hv : vs[i]? = some (.struct m gs)) {c : RankCand α}
    (id : assoc "tweet_id" gs = some (u64 c.tweet_id))
    (repost : assoc "retweeted_tweet_id" gs = some (u64 c.retweeted_tweet_id) ∨ (c.retweeted_tweet_id = 0 ∧ assoc "retweeted_tweet_id" gs = some (.int .lit 0))) (X Y : Rs) :
    stmts (library fm) (first1.app (.cons X Y)) (("idx", usz i) :: ("rank", usz r) :: t.env (.struct n fs) P md5 o) =
      stmts (library fm) (.cons X Y) (("orig_post_id", u64 (own c)) :: ("candidate", .struct m gs) :: ("idx", usz i) :: ("rank", usz r) :: t.env (.struct n fs) P md5 o) := by
  by_cases z : c.retweeted_tweet_id = 0
  · rcases repost with h | ⟨-, h⟩ <;> simp [rust, first1, Rs.app, library, State.env, hq, hv, id, h, own, z, is_zero]
  · rcases repost with h | h
    · simp [rust, first1, Rs.app, library, State.env, hq, hv, id, h, own, z, is_zero]
    · exact absurd h.1 z

theorem payload_run (fm : FloatModel α) (q P : Val α) (md5 : Bool) (o : List (Val α)) (t : State α) (r i : Nat) (m : String) (gs : List (String × Val α)) (c : RankCand α)
    (b : Val α) (payload : assoc "experiment_payload" gs = some b) (bytes : Decodes b c.payload) (few : t.withMedia + 1 < 2 ^ 64) (X Y : Rs) :
    ∃ pv, stmts (library fm) (first2.app (.cons X Y)) (("orig_post_id", u64 (own c)) :: ("candidate", .struct m gs) :: ("idx", usz i) :: ("rank", usz r) :: t.env q P md5 o) =
      stmts (library fm) (.cons X Y) (rowEnv (.struct m gs) pv c r i
        ({ t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 }.env q P md5 o)) := by
  have fit := count_fits (α := α) t.withMedia .u64 (.inl rfl) few
  simp only [rowEnv]
  generalize (u64 (own c) : Val α) = w
  generalize hp : c.payload = p at bytes
  cases bytes with
  | empty k d => exact ⟨.none, by simp [rust, first2, Rs.app, library, isEmpty, State.env, payload, list, quotedV, hp]⟩
  | broken k e => exact ⟨.none, by simp [rust, first2, Rs.app, library, isEmpty, decode, resultOk, State.env, payload, list, quotedV, hp]⟩
  | message k m fs p K =>
    refine ⟨.some (.struct m fs), ?_⟩
    cases em : p.media_ids <;>
      simp [rust, first2, Rs.app, library, isEmpty, decode, resultOk, asSlice, State.env, payload, list, quotedV, hp, K.quoted, K.sources, K.media, K.md5s, em, fit]

/-- **The keys of the post**, as the text reads them. -/
theorem first_run (fm : FloatModel α) {n : String} {fs : List (String × Val α)} {vs : List (Val α)} (hq : assoc "candidates" fs = some (.list vs)) (P : Val α) (md5 : Bool)
    (o : List (Val α)) (t : State α) {i : Nat} {v : Val α} (r : Nat) (hv : vs[i]? = some v) {c : RankCand α} (H : Post v c) (few : t.withMedia + 1 < 2 ^ 64) (X Y : Rs) :
    ∃ pv, stmts (library fm) (first.app (.cons X Y)) (("idx", usz i) :: ("rank", usz r) :: t.env (.struct n fs) P md5 o) =
      stmts (library fm) (.cons X Y) (rowEnv v pv c r i
        ({ t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 }.env (.struct n fs) P md5 o)) := by
  obtain ⟨m, gs, c, b, id, repost, payload, bytes⟩ := H
  obtain ⟨pv, e⟩ := payload_run fm (.struct n fs) P md5 o t r i m gs c b payload bytes few X Y
  refine ⟨pv, Eq.trans ?_ e⟩
  exact own_run fm hq P md5 o t r hv id repost _ _

end ContentProof
