import ContentProof.Semantics
import MachineBridge

/-!
The rule of content dedup, and what a message must hold.

`Scoring.lean` already has the rule as a program, `Scoring.dedup`. It is reused: `cleared` is its body, with the order written as an insertion sort, which
the kernel can run. `cleared_is` says that they are the same.
-/
namespace ContentProof
open Bridge (Val FloatModel assoc u64 optV)
open Bridge.Machine (Totals)
open ForYou.Scoring (Arith RankCand Payload postIds mediaIds hashes hit dropScan presentDesc VmParams)
set_option autoImplicit false
variable {α : Type} [Arith α]

/-! ## 1. What a message holds -/

/-- The four fields of a decoded payload that content dedup reads. -/
structure Holds (fs : List (String × Val α)) (p : Payload α) : Prop where
  quoted : assoc "quoted_tweet_id" fs = some (u64 p.quoted_tweet_id)
  sources : assoc "content_media_source_post_ids" fs = some (.list (p.source_post_ids.map u64))
  media : assoc "content_media_ids" fs = some (.list (p.media_ids.map u64))
  md5s : assoc "content_media_md5s" fs = some (.list (p.md5s.map .str))

/-- The bytes `v` decode to `p`. No bytes, and bytes that cannot be decoded, are no payload. -/
inductive Decodes : Val α → Option (Payload α) → Prop
  | empty (n : String) (d : Val α) : Decodes (.ctor n [.bool true, d]) none
  | broken (n : String) (e : Val α) : Decodes (.ctor n [.bool false, .ctor "Err" [e]]) none
  | message (n m : String) (fs : List (String × Val α)) (p : Payload α) (h : Holds fs p) : Decodes (.ctor n [.bool false, .ctor "Ok" [.struct m fs]]) (some p)

/-- A `RankCandidate` holds the ids and the payload of `c`. It may have any other fields. -/
inductive Post : Val α → RankCand α → Prop
  | mk (n : String) (fs : List (String × Val α)) (c : RankCand α) (b : Val α) (id : assoc "tweet_id" fs = some (u64 c.tweet_id))
      (repost : assoc "retweeted_tweet_id" fs = some (u64 c.retweeted_tweet_id) ∨ (c.retweeted_tweet_id = 0 ∧ assoc "retweeted_tweet_id" fs = some (.int .lit 0)))
      (payload : assoc "experiment_payload" fs = some b) (bytes : Decodes b c.payload) : Post (.struct n fs) c

/-- `vs` hold the posts `cs`, in order. -/
inductive Posts : List (Val α) → List (RankCand α) → Prop
  | nil : Posts [] []
  | cons {v : Val α} {c : RankCand α} {vs : List (Val α)} {cs : List (RankCand α)} (h : Post v c) (t : Posts vs cs) : Posts (v :: vs) (c :: cs)

omit [Arith α] in
theorem Posts.length {vs : List (Val α)} {cs : List (RankCand α)} (h : Posts vs cs) : vs.length = cs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
omit [Arith α] in
theorem Posts.at {vs : List (Val α)} {cs : List (RankCand α)} (h : Posts vs cs) {i : Nat} {c : RankCand α} (e : cs[i]? = some c) :
    ∃ v, vs[i]? = some v ∧ Post v c := by
  induction h generalizing i with
  | nil => simp at e
  | cons h _ ih => cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at e ⊢; subst e; exact ⟨_, rfl, h⟩
    | succ i => simp only [List.getElem?_cons_succ] at e ⊢; exact ih e
omit [Arith α] in
theorem posts_map {β : Type} (e : β → Val α) (g : β → RankCand α) (l : List β) (h : ∀ x ∈ l, Post (e x) (g x)) : Posts (l.map e) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (h x (by simp)) (ih fun y m => h y (by simp [m]))

/-- The message `Q` has the posts `cs`. -/
inductive Message : Val α → List (RankCand α) → Prop
  | mk (n : String) (fs : List (String × Val α)) (vs : List (Val α)) (cs : List (RankCand α)) (field : assoc "candidates" fs = some (.list vs))
      (posts : Posts vs cs) : Message (.struct n fs) cs

/-! ## 2. The order -/

/-- The posts with a finite score: index and score. -/
def present (l : List (Option α)) : List (Nat × α) := l.zipIdx.filterMap fun (s, i) => (s.filter Arith.fin).map (i, ·)
/-- The higher score first under `total_cmp`, and on a tie the smaller index. -/
def before (a b : Nat × α) : Bool := Arith.totalLe b.2 a.2 && (!Arith.totalLe a.2 b.2 || decide (a.1 ≤ b.1))
def insert (x : Nat × α) : List (Nat × α) → List (Nat × α)
  | [] => [x]
  | y :: l => if before x y then x :: y :: l else y :: insert x l
def ranked (l : List (Option α)) : List (Nat × α) := (present l).foldr insert []
def order (l : List (Option α)) : List Nat := (ranked l).map (·.1)

/-! ## 3. The rule -/

/-- The posts whose score is cleared, best first. -/
def dropped (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) : List Nat := dropScan md5 cs {} (order l)
/-- **The scores after content dedup.** -/
def cleared (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) : List (Option α) :=
  l.zipIdx.map fun (s, i) => if (dropped md5 cs l).contains i then none else s

/-- `c` and `d` have a key of the same kind in common: a post id, a media id, or with the switch an md5. Zero and the empty string are no keys. -/
def Shares (md5 : Bool) (c d : RankCand α) : Prop :=
  (∃ k ∈ postIds c, k ∈ postIds d) ∨ (∃ k ∈ mediaIds c, k ∈ mediaIds d) ∨ ∃ k ∈ hashes md5 c, k ∈ hashes md5 d

end ContentProof
