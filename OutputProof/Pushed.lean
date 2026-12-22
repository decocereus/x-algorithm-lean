import OutputProof.Marshal

/-! The entry of a pushed post, from the text of `push_to_home_marshaller.rs`. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

-- `simp` must not decide an equation of wrapped numbers by computing with them.
attribute [local irreducible] ServerProof.wrap64

variable {X : Type}
namespace Outside
variable (O : Outside X)

def pushFile : World X := O.file
  [("ENTRY_NAMESPACE_TWEET", Src.tweetNamespace), ("ENTRY_NAMESPACE", Src.pushNamespace)]
  (("build_all_tweet_ids", Src.allTweetIds, O.file [] []) :: O.helpers)

theorem push_checks : O.pushFile.checks = O.checks := rfl
theorem push_const (p : String) : O.pushFile.const p =
    match lookup p [("ENTRY_NAMESPACE_TWEET", (.str "tweet" : V X)), ("ENTRY_NAMESPACE", (.str "push-to-home" : V X))] with
    | .some c => .some c | .none => if isText p then .some (.str (O.text p)) else .none := by
  by_cases h0 : "ENTRY_NAMESPACE_TWEET" = p
  · subst h0; rfl
  by_cases h1 : "ENTRY_NAMESPACE" = p
  · subst h1; rfl
  simp only [pushFile, file, lookup, h0, h1, ite_false]
theorem push_call (f : String) (as : List (V X)) : O.pushFile.call f as =
    match lookup f (("build_all_tweet_ids", Src.allTweetIds, O.file [] []) :: O.helpers) with | .some (r, W) => run W r as | .none => O.reach f as := rfl


/-- `build_all_tweet_ids`: the conversation, the parent and the post, each once. -/
def allIds (p : Push) : List Int :=
  let ids := if p.conversationId = 0 then [] else [wrap64 p.conversationId]
  let ids := if p.inReplyToTweetId ≠ 0 ∧ wrap64 p.inReplyToTweetId ∉ ids then ids ++ [wrap64 p.inReplyToTweetId] else ids
  if wrap64 p.tweetId ∈ ids then ids else ids ++ [wrap64 p.tweetId]

theorem ite_env {α : Type} (c : Prop) [Decidable c] (a : α) (x : String) (v w : V X) (env : Env X) :
    (if c then .ok a ((x, v) :: env) else .ok a ((x, w) :: env) : Res X α) = .ok a ((x, if c then v else w) :: env) := by split <;> rfl
theorem ite_list (c : Prop) [Decidable c] (a b : List (V X)) : (if c then .list a else .list b : V X) = .list (if c then a else b) := by
  split <;> rfl
theorem among_zero (v : V X) : among [] v = false := rfl
theorem among_one (a i : Int) : among (X := X) [.int a] (.int i) = decide (i = a) := by simp [among, same_int]
theorem among_two (a b i : Int) : among (X := X) [.int a, .int b] (.int i) = (decide (i = a) || decide (i = b)) := by simp [among, same_int]

theorem allIds_run (p : Push) : run (O.file [] []) Src.allTweetIds [p.v] = .ok (intsV (allIds p)) := by
  unfold Src.allTweetIds
  goes [Push.v, ite_env, ite_list]
  simp only [allIds]
  generalize wrap64 p.tweetId = t
  generalize wrap64 p.inReplyToTweetId = r
  generalize wrap64 p.conversationId = c
  by_cases c0 : p.conversationId = 0 <;> by_cases r0 : p.inReplyToTweetId = 0 <;> simp [c0, r0, among_zero, among_one]
  · by_cases h : t = r <;> simp [h]
  · by_cases h : t = c <;> simp [h]
  · by_cases h : r = c
    · by_cases h' : t = c <;> simp [h, h', among_one]
    · by_cases h' : t = c <;> by_cases h'' : t = r <;> simp [h, h', h'', among_two]
      all_goals simp_all

theorem ite_tweet (c : Prop) [Decidable c] (i : Int) (a b : V X) : (if c then tweetV i a .none else tweetV i b .none) =
    tweetV i (if c then a else b) .none := by split <;> rfl

/-- The conversation root is shown above the post, unless it is the post. -/
theorem push_makes (p : Push) (sort : Int) :
    Makes (run O.pushFile Src.marshalPush [p.v, .int sort]) s!"push-to-home-{p.tweetId}" sort
      { tweets := (if p.conversationId = 0 ∨ p.conversationId = p.tweetId then [] else [wrap64 p.conversationId]) ++ [wrap64 p.tweetId]
        conversation := allIds p } := by
  unfold Src.marshalPush
  have root : (p.conversationId = 0 ∨ p.conversationId = p.tweetId) ∨ (p.conversationId ≠ 0 ∧ p.conversationId ≠ p.tweetId) := by omega
  have ids := O.allIds_run p
  rw [Push.v] at ids
  rcases root with root | ⟨c, d⟩
  · have r : (if (!decide (p.conversationId = 0)) = true then !decide (p.conversationId = p.tweetId) else false) = false := by
      rcases root with h | h <;> simp [h]
    goes [push_call, push_const, push_checks, helpers, Push.v, r, ite_tweet, ids]
    refine makes_of rfl (by glue) ?_
    rw [ite_eq_left root]
    exact (rfl : _ = Shown.mk _ (ints (X := X) (intsV (allIds p))) none none).trans (by rw [ints_of]; rfl)
  · goes [push_call, push_const, push_checks, helpers, Push.v, c, d, decide_false, or_self, ite_tweet, ids]
    refine makes_of rfl (by glue) ?_
    exact (rfl : _ = Shown.mk _ (ints (X := X) (intsV (allIds p))) none none).trans (by rw [ints_of]; rfl)

end Outside
end OutputProof
