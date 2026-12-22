import ColdProof.Model

/-! The small functions of `author_cold_start.rs`, run from source. -/
namespace ColdProof
open Bridge (Val FloatModel)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
variable {F : Type} (W : World F)

/-- The constants of the file, kept folded. -/
def consts : List (String × Val F) := (link W []).consts
@[cold] theorem link_world (fns self) : (link W fns self).world = W := rfl
@[cold] theorem link_consts (fns self) : (link W fns self).consts = consts W := rfl
@[cold] theorem link_fns (fns self) : (link W fns self).fns = fns := rfl
@[cold] theorem link_meths (fns self) : (link W fns self).meths = [] := rfl
@[cold] theorem link_self (fns self) : (link W fns self).self = self := rfl
@[cold] theorem consts_max : Bridge.assoc "usize::MAX" (consts W) = some (usz (2 ^ 64 - 1)) := rfl

cold_eqns fromSecs ageFn rngFn betaNew mapNew metric optV Arm.enc Corpus.enc
attribute [cold] u64 usz

theorem wrap_fits (t : Bridge.IntTy) (n : Int) (h : t.lo ≤ n ∧ n < t.hi) : Bridge.wrap t n = n := by
  unfold Bridge.wrap; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-! ### Constants -/

theorem textless_const : constV W Src.textless = strs textless := by
  simp [cold, Src.textless, strs, textless]
theorem aliases_const : constV W Src.aliases = .list (aliases.map fun a => .tup [.str a.1, .str a.2]) := by
  simp [cold, Src.aliases, aliases]
@[cold] theorem consts_textless : Bridge.assoc "TEXTLESS_LANGUAGES" (consts W) = some (.list (textless.map .str)) :=
  congrArg some (textless_const W)
@[cold] theorem consts_aliases : Bridge.assoc "TWEET_LANGUAGE_ALIASES" (consts W) =
    some (.list (aliases.map fun a => .tup [.str a.1, .str a.2])) := congrArg some (aliases_const W)

/-! ### Parameters -/

theorem topic_run (q : Query F) (t : Nat) : topicFn W [q.enc] t = .ok (.bool (!q.topic_ids.isEmpty)) t := by
  simp [topicFn, cold, Src.isTopicRequest, Query.enc]

theorem viewer_arm_run {p : Switches F} {q : Query F} (h : Table q.params p) (t : Nat) :
    viewerArmFn W [q.enc] t = .ok (arm p).enc t := by
  unfold arm
  cases a : p.viewerTreatment <;> cases b : p.viewerControl <;>
    simp [viewerArmFn, cold, Src.viewerArm, Query.enc, h.viewerTreatment, h.viewerControl, a, b]

theorem anyF_pure {β} (f : Fun F) (e : β → Val F) (p : β → Bool) (s : Env F) (t : Nat)
    (h : ∀ v, f [e v] s t = .ok (.bool (p v)) s t) (l : List β) : anyF f (l.map e) s t = .ok (.bool (l.any p)) s t := by
  induction l with
  | nil => rfl
  | cons v l ih => cases k : p v <;> simp [anyF, h, k, cold, ih]

theorem contains_strs (fm : FloatModel F) (xs : List String) (x : String) :
    Bridge.keysOk fm (xs.map .str) (.str x) = true ∧ Bridge.containsV fm (xs.map .str) (.str x) = xs.contains x := by
  constructor
  · simp [Bridge.keysOk, Bridge.valEq]
  · induction xs with
    | nil => rfl
    | cons a l ih =>
      simp only [Bridge.containsV, List.map_cons, List.any_cons, List.contains_cons] at ih ⊢
      rw [ih]; congr 1
      by_cases e : a = x
      · simp [Bridge.eqTrue, Bridge.valEq, e]
      · have e' : ¬ x = a := fun h => e h.symm
        simp [Bridge.eqTrue, Bridge.valEq, e, e']

theorem viewer_languages_run (q : Query F) (t : Nat) :
    viewerLanguagesFn W [q.enc] t = .ok (optV strs (viewerLanguages q.understood_languages)) t := by
  cases h : q.understood_languages with
  | none => simp [viewerLanguagesFn, cold, Src.viewerLanguages, Query.enc, h, viewerLanguages]
  | some ls =>
    simp only [viewerLanguagesFn, cold, Src.viewerLanguages, Query.enc, h, strs]
    simp [cold]
    rw [anyF_pure _ _ (fun l => !textless.contains l)]
    · have v : viewerLanguages (some ls) = if ls.any (fun l => !textless.contains l) then some ls else none := rfl
      rw [v]
      cases ls.any (fun l => !textless.contains l) <;> simp [cold, strs, enclose]
    · intro v
      have c := contains_strs W.fm textless v
      simp [enclose, cold, c]

theorem read_run {p : Switches F} {q : Query F} (h : Table q.params p) (t : Nat) :
    readFn W [q.enc] t = .ok (knobs p q.understood_languages) t := by
  have ⟨a, b, c, d⟩ := h.small
  have w1 := wrap_fits .u64 p.impressions (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
  have w2 := wrap_fits .usize p.slotMin (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
  have w3 := wrap_fits .usize p.slotMax (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
  have w4 := wrap_fits .usize p.topK (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
  have v1 := viewer_arm_run W h t
  have v2 := viewer_languages_run W q t
  have e : (Query.enc q) = .struct "ScoredPostsQuery" ([("topic_ids", .list (q.topic_ids.map (.int .i64))),
    ("understood_languages", optV strs q.understood_languages), ("params", .struct "Params" q.params)] ++ q.rest) := rfl
  rw [e] at v1 v2 ⊢
  simp only [List.cons_append, List.nil_append] at v1 v2 ⊢
  simp only [readFn, cold, Src.read]
  simp [cold, v1, v2, h.enabled, h.tracked, h.followerCap, h.impressions, h.maxAge, h.ratio, h.slotMin, h.slotMax,
    h.thompson, h.alpha0, h.beta0, h.scale, h.topK, w1, w2, w3, w4, knobs]

/-! ### Gates of one post -/

theorem base_run (p : Switches F) (c : Post F) (t : Nat)
    (h : ∀ f, c.author_followers_count = some f → -2 ^ 31 ≤ f ∧ f < 2 ^ 31) :
    baseFn W [c.enc, .int .i64 p.followerCap] t = .ok (.bool (original c && smallAuthor p c)) t := by
  unfold original smallAuthor
  cases a : c.in_reply_to_tweet_id <;> cases b : c.retweeted_tweet_id <;> cases f : c.author_followers_count <;>
    simp [baseFn, cold, Src.baseEligible, Post.enc, a, b, f, enclose]
  next f' =>
    have := h f' f
    rw [wrap_fits .i64 f' (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)]

theorem corpus_eligible_run (p : Switches F) (c : Post F) (t : Nat) :
    corpusEligibleFn W [(arm p).enc, (corpusOf W c.author_id).enc] t = .ok (.bool (rightArm W p c)) t := by
  unfold rightArm
  cases arm p <;> cases corpusOf W c.author_id <;> simp [corpusEligibleFn, cold, Src.corpusEligible] <;> decide

theorem readable_run (ls : List String) (c : Post F) (t : Nat) :
    readableFn W [strs ls, c.enc] t = .ok (.bool (c.language_code.all fun l => ls.contains (normal l))) t := by
  cases h : c.language_code with
  | none => simp [readableFn, cold, Src.readable, Post.enc, h, strs]
  | some l =>
    have fnd : ∀ (f : Fun F) (as : List (String × String)) (s : Env F),
        (∀ a : String × String, f [.tup [.str a.1, .str a.2]] s t = .ok (.bool (a.1 == M.lower l)) s t) →
        findF f (as.map fun a => .tup [.str a.1, .str a.2]) s t =
          .ok (optV (fun a : String × String => .tup [.str a.1, .str a.2]) (as.find? fun a => a.1 == M.lower l)) s t := by
      intro f as s hf
      induction as with
      | nil => rfl
      | cons a as ih => cases k : (a.1 == M.lower l) <;> simp [findF, hf, k, cold, ih, List.find?]
    simp only [readableFn, cold, Src.readable, Post.enc, h, strs]
    simp [cold, enclose]
    rw [fnd]
    · have c' := fun x => contains_strs W.fm ls x
      cases k : aliases.find? (fun a => a.1 == M.lower l) <;> simp [cold, enclose, k, normal, c']
    · intro a
      simp [cold, enclose]
end ColdProof
