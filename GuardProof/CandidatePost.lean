import GuardProof.Candidate

/-! # `candidate_facts`: the facts about the post -/
namespace GuardProof
open Visibility
open Bridge (Rs)
set_option maxRecDepth 20000

def rawEmpty (r : RawSet) : Bool :=
  ((r.w0 ||| r.w1 ||| r.w2 ||| r.w3) == 0) && (r.overflow.map fun k => wrap "SafetyLabelType" (.i32 k)).isEmpty
theorem rawEmpty_set (w : World) (ls : List Label) : rawEmpty (w.set ls) = ls.isEmpty := by
  rw [rawEmpty, List.isEmpty_map]; exact set_isEmpty w ls
theorem superseded (n : Nat) (t : Tweet) (id : Nat) :
    (G (n + 2)).call "TweetFeatures::is_superseded_edit" [tweetV t, .int id] = some (.bool (t.superseded id)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, latest⟩ := t
  cases latest <;> krfl

variable (w : World) (c : Ctx) (used : Nat)

def thenOf : Rs → Rs | .ite _ (.blk b) _ => b | r => r
abbrev P : Rs := thenOf (headOf (C 21))
abbrev Q : Rs := thenOf (headOf (dropS 1 P))
literal postFlags1 := flags (dropS 2 Q)
literal postFlags2 := flags (dropS 7 Q)
literal nsfwFlags := flags (dropS 2 P)

def anyEnv (a : Bool) (b : Nat) : Env := ("any_nsfw", .bool a) :: labelEnv w c used b
def postEnv (p : Post) (a : Bool) (b : Nat) : Env :=
  ("post_has_label", .bool (!p.labels.types.isEmpty)) :: ("tf", tweetV p.tweet) :: ("post", postV w p) ::
    anyEnv w c used a b
theorem anyEnv_bits (a : Bool) : HasBits (anyEnv w c used a) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ f => by cases f <;> krfl⟩
theorem postEnv_bits (p : Post) (a : Bool) : HasBits (postEnv w c used p a) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ f => by cases f <;> krfl⟩

theorem post_flags1 (n : Nat) (p : Post) (hp : c.post = some p) (a : Bool) : Each (fun x => ∀ b,
    val (exec (G (n + 5)) [] x.1 (postEnv w c used p a b)) = some (.bool (c.fact x.2))) postFlags1 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c; cases (show c5 = some p from hp)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro b <;> krfl

theorem isSome_flag {α} (o : Option α) (f : α → Val) (r : Option Val) (h : r = some (.bool (o.map f).isSome)) :
    r = some (.bool o.isSome) := by rw [h, Option.isSome_map]
theorem post_flags2 (n : Nat) (p : Post) (hp : c.post = some p) (a : Bool) : Each (fun x => ∀ b,
    val (exec (G (n + 5)) [] x.1 (postEnv w c used p a b)) = some (.bool (c.fact x.2))) postFlags2 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c; cases (show c5 = some p from hp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro b
  · krfl
  · exact isSome_flag p.source .int _ (by krfl)
  · exact isSome_flag p.tweet.community .int _ (by krfl)
  · exact isSome_flag p.tweet.exclusiveAuthor .int _ (by krfl)
  · exact isSome_flag p.tweet.trustedFriends .int _ (by krfl)
  · exact isSome_flag p.tweet.article .int _ (by krfl)
  · exact isSome_flag p.tweet.narrowcast .int _ (by krfl)
  · exact isSome_flag p.control controlV _ (by krfl)
  · exact of_call (g := "TweetFeatures::is_superseded_edit") (vs := [tweetV p.tweet, .int p.id]) (by krfl)
      (superseded (n + 3) p.tweet p.id)
  · exact Eq.trans (b := some (.bool (!(p.tweet.takedowns.map takedownV).isEmpty))) (by krfl)
      (by rw [List.isEmpty_map]; rfl)
  · krfl
  · exact Eq.trans (b := some (.bool (!(p.tweet.geoAllow.map Val.str).isEmpty || !(p.tweet.geoDeny.map Val.str).isEmpty)))
      (by krfl) (by rw [List.isEmpty_map, List.isEmpty_map]; rfl)
  · krfl
  · exact Eq.trans (b := some (.bool (!rawEmpty (w.set p.reactedLabels.types)))) (by krfl)
      (by rw [rawEmpty_set]; rfl)
  · krfl
  · krfl

def postFacts : List Fact := postFlags1.map (·.2) ++ postFlags2.map (·.2)
/-- The block that runs if there is a post. -/
theorem post_block (n : Nat) (p : Post) (hp : c.post = some p) (a : Bool) (b : Nat) :
    exec (G (n + 5)) [] (headOf (dropS 1 P)) (anyEnv w c used a b) =
      some (.go unit (anyEnv w c used (a || (p.tweet.nsfwUser || p.tweet.nsfwAdmin))
        (b ||| bits (postFacts.filter c.fact)))) := by
  have e : exec (G (n + 5)) [] (headOf (dropS 1 P)) (anyEnv w c used a b) =
      ((stmts (G (n + 5)) [] (dropS 2 Q) (postEnv w c used p a b)).map (·.pop 12)).map (·.pop 11) := by
    rw [postEnv, ← rawEmpty_set w]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c; cases (show c5 = some p from hp)
    krfl
  have m (b : Nat) : stmts (G (n + 5)) [] (afterFlags (dropS 2 Q)) (postEnv w c used p a b) =
      stmts (G (n + 5)) [] (dropS 7 Q) (postEnv w c used p (a || (p.tweet.nsfwUser || p.tweet.nsfwAdmin)) b) := by
    krfl
  have z (a : Bool) (b : Nat) : ((stmts (G (n + 5)) [] (afterFlags (dropS 7 Q)) (postEnv w c used p a b)).map
      (·.pop 12)).map (·.pop 11) = some (.go unit (anyEnv w c used a b)) := by krfl
  rw [e, run_flags_of (postEnv_bits w c used p a) rfl c.fact (dropS 2 Q) postFlags1 (postFlags1.map (·.2))
    (by krfl) rfl (post_flags1 w c used n p hp a), m,
    run_flags_of (postEnv_bits w c used p _) rfl c.fact (dropS 7 Q) postFlags2 (postFlags2.map (·.2))
    (by krfl) rfl (post_flags2 w c used n p hp _), z, postFacts, List.filter_append, bits_append, Nat.or_assoc]

def nsfwOf (c : Ctx) : Bool := c.author.nsfwUser || c.author.nsfwAdmin
theorem fact_any (c : Ctx) : c.fact .ANY_NSFW_FLAG =
    (nsfwOf c || c.post.any fun p => p.tweet.nsfwUser || p.tweet.nsfwAdmin) := rfl
theorem nsfw_flag (n : Nat) (a : Bool) (h : a = c.fact .ANY_NSFW_FLAG) : Each (fun x => ∀ b,
    val (exec (G (n + 5)) [] x.1 (anyEnv w c used a b)) = some (.bool (c.fact x.2))) nsfwFlags := by
  subst h; intro b; krfl

/-- The block that runs if a fact about posts is asked for. -/
theorem post_part (n b : Nat) : stmts (G (n + 5)) [] P (labelEnv w c used b) =
    some (.go unit (anyEnv w c used (c.fact .ANY_NSFW_FLAG)
      (b ||| bits (((if c.post.isSome then postFacts else []) ++ nsfwFlags.map (·.2)).filter c.fact)))) := by
  have s0 : stmts (G (n + 5)) [] P (labelEnv w c used b) =
      stmts (G (n + 5)) [] (dropS 1 P) (anyEnv w c used (nsfwOf c) b) := by krfl
  have s1 : dropS 1 P = .cons (headOf (dropS 1 P)) (dropS 2 P) := by krfl
  have s2 (a : Bool) (h : a = c.fact .ANY_NSFW_FLAG) (b : Nat) :
      stmts (G (n + 5)) [] (dropS 2 P) (anyEnv w c used a b) =
      some (.go unit (anyEnv w c used a (b ||| bits ((nsfwFlags.map (·.2)).filter c.fact)))) := by
    rw [run_flags_of (anyEnv_bits w c used a) rfl c.fact (dropS 2 P) nsfwFlags (nsfwFlags.map (·.2)) (by krfl) rfl
      (nsfw_flag w c used n a h)]
    krfl
  rw [s0, s1]
  cases hp : c.post with
  | none =>
    have e : exec (G (n + 5)) [] (headOf (dropS 1 P)) (anyEnv w c used (nsfwOf c) b) =
        some (.go unit (anyEnv w c used (nsfwOf c) b)) := by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c; cases (show c5 = none from hp); krfl
    have h : nsfwOf c = c.fact .ANY_NSFW_FLAG := by rw [fact_any, hp]; simp
    rw [stmts_go e, s2 _ h, ← h]; rfl
  | some p =>
    have h : (nsfwOf c || (p.tweet.nsfwUser || p.tweet.nsfwAdmin)) = c.fact .ANY_NSFW_FLAG := by
      rw [fact_any, hp]; rfl
    rw [stmts_go (post_block w c used n p hp _ b), s2 _ h, h]
    simp only [Option.isSome_some, ite_true, List.filter_append, bits_append, Nat.or_assoc]

/-! ## The function -/

abbrev postMask : Nat := (2 ^ 64 - 1 - (2 ^ 42 - 1)) &&& (2 ^ 64 - 1 - 2 ^ 63)
def authorFacts : List Fact := authorFlags.map (·.2) ++ labelFlags.map (·.2)
abbrev candidateTest : Rs := .bin "==" (.var "wanted") (.int 0 "")
abbrev candidateStop : Rs := .blk (.cons (.semi (.ret (.int 0 ""))) .nil)
abbrev postTest : Rs := .bin "!=" (.bin "&" (.var "wanted") (.path "POST_FACT_MASK")) (.int 0 "")
theorem candidate_start (n : Nat) :
    runFn (G (n + 5)) Src.candidateFacts.code [optV .int c.facts.viewer.id, authorV c.author, edgesV c.edges,
        optV (postV w) c.post, placementV c.placement, .int used] =
      ((stmts (G (n + 5)) [] (C 1) (candidateBase w c used)).map (·.pop 6)).map result := by krfl
theorem candidate_second : C 1 = .cons (.ite candidateTest candidateStop (.tup .nil)) (C 2) := by krfl
theorem candidate_test (n : Nat) : exec (G (n + 5)) [] candidateTest (candidateBase w c used) =
    some (.go (.bool (used &&& notRequest == 0)) (candidateBase w c used)) := by krfl
theorem candidate_lets (n : Nat) : stmts (G (n + 5)) [] (C 2) (candidateBase w c used) =
    stmts (G (n + 5)) [] (C 4) (authorEnv w c used 0) := by krfl
theorem candidate_post : afterFlags (C 18) = .cons (.ite postTest (.blk P) (.tup .nil)) (C 22) := by krfl
theorem post_test (n b : Nat) : exec (G (n + 5)) [] postTest (labelEnv w c used b) =
    some (.go (.bool (!((used &&& notRequest) &&& postMask == 0))) (labelEnv w c used b)) := by krfl
theorem candidate_end (n b : Nat) : (stmts (G (n + 5)) [] (C 22) (labelEnv w c used b)).map result =
    some (.int (b &&& (used &&& notRequest))) := by krfl

/-- `candidate_facts` is the word of the facts that hold, cut to the facts asked for after the first 27. -/
theorem candidate_facts (n : Nat) :
    (G (n + 6)).call "candidate_facts" [optV .int c.facts.viewer.id, authorV c.author, edgesV c.edges,
        optV (postV w) c.post, placementV c.placement, .int used] =
      some (.int (word c.fact &&& (used &&& notRequest))) := by
  have late (f : Fact) (h : (used &&& notRequest).testBit f.ctorIdx = true) : 27 ≤ f.ctorIdx := by
    have : notRequest.testBit f.ctorIdx = true := by
      rw [Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
    revert this; clear h; cases f <;> decide
  rw [call_eq (n + 5) _ (r := Src.candidateFacts.code) (by krfl), candidate_start, candidate_second]
  by_cases z : used &&& notRequest = 0
  · rw [stmts_return (candidate_test w c used n) (by simp [z]) (v := .int 0) rfl, z]
    simp only [Option.map_some, Out.pop, result, Nat.and_zero]
  rw [stmts_go (exec_skip (candidate_test w c used n) (by simp [z]) rfl), candidate_lets, Option.map_map]
  have r (o : Option Out) : o.map (result ∘ (·.pop 6)) = o.map result := by congr 1; funext o; cases o <;> rfl
  rw [r, run_flags_of (authorEnv_bits w c used) rfl c.fact (C 4) authorFlags (authorFlags.map (·.2)) (by krfl) rfl
      (author_flags w c used n), author_label,
    run_flags_of (labelEnv_bits w c used) rfl c.fact (C 18) labelFlags (labelFlags.map (·.2)) (by krfl) rfl
      (label_flags w c used n), candidate_post, Nat.zero_or, ← bits_append, ← List.filter_append]
  by_cases y : (used &&& notRequest) &&& postMask = 0
  · rw [stmts_go (exec_skip (post_test w c used n _) (by simp [y]) rfl), candidate_end]
    rw [word_mask c.fact _ _ fun f h _ => ?_]
    have a := late f h
    have b : postMask.testBit f.ctorIdx = false := by
      have := congrArg (·.testBit f.ctorIdx) y
      simp only [Nat.testBit_and _ postMask, h, Bool.true_and, Nat.zero_testBit] at this
      exact this
    revert a b; clear h; cases f <;> decide
  · have e : ∀ b, exec (G (n + 5)) [] (.ite postTest (.blk P) (.tup .nil)) (labelEnv w c used b) =
        some (.go unit (labelEnv w c used (b |||
          bits (((if c.post.isSome then postFacts else []) ++ nsfwFlags.map (·.2)).filter c.fact)))) := fun b => by
      have t : (!((used &&& notRequest) &&& postMask == 0)) = true := by simp [y]
      rw [exec, post_test, t]; simp only [exec, post_part w c used n b]; rfl
    rw [stmts_go (e _), candidate_end, ← bits_append, ← List.filter_append]
    rw [word_mask c.fact _ _ fun f h k => ?_]
    have a := late f h
    clear h
    cases hp : c.post with
    | some p =>
      simp only [Option.isSome_some, ite_true]
      revert a; clear k; cases f <;> decide
    | none =>
      cases f <;> first
        | (exfalso; revert a; decide)
        | (simp [Ctx.fact, hp] at k; done)
        | (simp only [Option.isSome_none, Bool.false_eq_true, ite_false]; decide)
end GuardProof
