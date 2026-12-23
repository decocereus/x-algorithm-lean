import ContentProof.Model

/-!
The parts of the parsed `apply`, and the variables that it has. `First.lean`, `Tests.lean` and `Adds.lean` run one pass of the loop symbolically, and
`Loop.lean` puts the passes together.
-/
namespace ContentProof
open Bridge
open ForYou.Scoring (Arith RankCand Payload)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α]

/-! ## 1. The parts of the text -/

def ssOf : Rs → Rs
  | .fn _ _ _ (.blk ss) => ss
  | .forE _ _ (.blk ss) => ss
  | _ => .nil
def dropS : Nat → Rs → Rs
  | 0, r => r
  | n+1, .cons _ r => dropS n r
  | _, _ => .nil
def takeS : Nat → Rs → Rs
  | n+1, .cons s r => .cons s (takeS n r)
  | _, _ => .nil
def headS : Rs → Rs
  | .cons s _ => s
  | _ => .nil

open Lean Elab Term Meta in
/-- The normal form of a tree. Every use below is checked by the kernel (`main_is`, `main_parts`, `body_parts`). -/
elab "reduced% " t:term : term => do
  let e ← elabTerm t (some (mkConst ``Rs))
  synthesizeSyntheticMVarsNoPostponing
  withTransparency .default <| reduce (← instantiateMVars e) (explicitOnly := false) (skipTypes := false) (skipProofs := false)

def main : Rs := reduced% ssOf text
/-- Up to the loop, the loop, and the metrics after it. -/
def setup : Rs := reduced% takeS 14 main
def loopText : Rs := reduced% headS (dropS 14 main)
def after : Rs := reduced% dropS 15 main
def body : Rs := reduced% ssOf loopText
/-- The keys of the post, the three tests, what happens to a repeated post, and what happens to another one. -/
def first : Rs := reduced% takeS 8 body
def hits : Rs := reduced% takeS 3 (dropS 8 body)
def drop : Rs := reduced% headS (dropS 11 body)
def adds : Rs := reduced% dropS 12 body
def params : Rs := reduced% match text with | .fn _ p _ _ => p | _ => .nil

theorem main_parts : main = setup.app (.cons loopText after) := rfl
theorem body_parts : body = first.app (hits.app (.cons drop adds)) := rfl

/-! ## 2. The state -/

/-- The variables that the loop changes. The sets are lists in the order of insertion. -/
structure State (α : Type) where
  scores : List (Option α)
  posts : List Nat := []
  media : List Nat := []
  md5s : List String := []
  nPost : Nat := 0
  nMedia : Nat := 0
  nMd5 : Nat := 0
  top50 : Nat := 0
  top150 : Nat := 0
  withMedia : Nat := 0

def State.env (q P : Val α) (md5 : Bool) (o : List (Val α)) (t : State α) : Env α :=
  [("candidates_with_media", .int .u64 t.withMedia), ("dropped_top_150", usz t.top150), ("dropped_top_50", usz t.top50), ("dropped_md5", .int .u64 t.nMd5),
   ("dropped_media", .int .u64 t.nMedia), ("dropped_post", .int .u64 t.nPost), ("seen_md5s", .set (t.md5s.map .str)), ("seen_media", .set (t.media.map u64)),
   ("seen_posts", .set (t.posts.map u64)), ("order", .list o), ("use_md5", .bool md5), ("params", P), ("scores", ReplyPathProof.slotsV t.scores), ("params", .some P), ("req", q)]

def list {β : Type} (f : Payload α → List β) (c : RankCand α) : List β := (c.payload.map f).getD []
def own (c : RankCand α) : Nat := if c.retweeted_tweet_id ≠ 0 then c.retweeted_tweet_id else c.tweet_id
def quotedOf (c : RankCand α) : Nat := (c.payload.map (·.quoted_tweet_id)).getD 0
/-- `map_or(0, ..)` keeps the literal without its type. -/
def quotedV (c : RankCand α) : Val α := match c.payload with
  | some p => u64 p.quoted_tweet_id
  | none => .int .lit 0

/-- The variables of one pass, after `md5s` is bound. -/
def rowEnv (v pv : Val α) (c : RankCand α) (r i : Nat) (e : Env α) : Env α :=
  ("md5s", .list ((list (·.md5s) c).map .str)) :: ("media_ids", .list ((list (·.media_ids) c).map u64)) :: ("source_post_ids", .list ((list (·.source_post_ids) c).map u64)) ::
  ("quoted_post_id", quotedV c) :: ("payload", pv) :: ("orig_post_id", u64 (own c)) :: ("candidate", v) :: ("idx", usz i) :: ("rank", usz r) :: e

/-! ## 3. Leaves -/

def isLet : Rs → Bool
  | .letS .. => true
  | _ => false
/-- One statement and then the others, for a statement that is no `let`. -/
theorem seq {G : Ctx α} {h a b : Rs} (n : isLet h = false) (s : Env α) :
    stmts G (.cons h (.cons a b)) s = (eval G h s).bind fun _ s => stmts G (.cons a b) s := by
  cases h <;> first | cases n; done | simp only [stmts]

theorem last {G : Ctx α} {h : Rs} (n : isLet h = false) (s : Env α) : stmts G (.cons h .nil) s = eval G h s := by
  cases h <;> first | cases n; done | simp only [stmts]

theorem str_contains (fm : FloatModel α) (xs : List String) (x : String) : containsV fm (xs.map .str) (.str x) = xs.contains x :=
  contains_map fm .str (fun a b => by simp only [eqTrue, valEq]; by_cases h : a = b <;> simp [h]) xs x
theorem str_keys (fm : FloatModel α) (xs : List String) (x : String) : keysOk fm (xs.map .str) (.str x) = true :=
  keysOk_map fm .str (fun a b => by simp [valEq]) xs x
theorem is_zero (fm : FloatModel α) (n : Nat) : valEq fm (u64 n) (.int .lit 0) = some (decide (n = 0)) := by
  simp [u64, valEq, unify]
theorem count_fits (n : Nat) (t : IntTy) (ht : t = .u64 ∨ t = .usize) (h : n + 1 < 2 ^ 64) : (mkInt t ((n : Int) + 1) : Option (Val α)) = some (.int t ((n + 1 : Nat) : Int)) := by
  have : t.lo ≤ (n : Int) + 1 ∧ (n : Int) + 1 < t.hi := by rcases ht with rfl | rfl <;> simp [IntTy.lo, IntTy.hi] <;> omega
  unfold mkInt; rw [ite_eq_left this]; simp

end ContentProof
