import VisibilityStageProof.Published

/-!
# Four of the eleven, run from their text

`Follows` is a premise on the eleven other hydrators. Four of them are plain hydrators whose `update` only copies fields (`candidate.f = hydrated.f;`). For these the evaluator that
runs `VFCandidateHydrator::update` runs the text, and `plain_follows` proves the premise for what it computes. For the other seven the premise stays: their `apply` functions are not
run here.
-/
namespace VisibilityStage
open TimelineProof (Val Env Ctx assoc put eval stmts run)
open Bridge (Rs)
open HydrationProof.Fields (Rec UpdateMay Runs)
set_option autoImplicit false

/-- `candidate.f = hydrated.f;` -/
abbrev copy (f : String) : Rs := .semi (.assign (.field (.var "candidate") f) (.field (.var "hydrated") f))

def copies : List String → Rs
  | [] => .nil
  | f :: fs => .cons (copy f) (copies fs)

/-- A function `(&self, candidate, hydrated)` that copies the fields `ws` and does nothing else. `n` is its name, and the other arguments are the types. -/
def copyFn (n : String) (t₀ t₁ t₂ r : Rs) (ws : List String) : Rs :=
  .fn n (.cons (.param (.var "self") t₀) (.cons (.param (.var "candidate") t₁) (.cons (.param (.var "hydrated") t₂) .nil))) r (.blk (copies ws))

/-- The text `f` copies the fields `ws` and does nothing else. -/
def Copies (f : Rs) (ws : List String) : Prop := ∃ n t₀ t₁ t₂ r, f = copyFn n t₀ t₁ t₂ r ws

theorem adsBrandSafety_copies : Copies HydrationProof.Published.adsBrandSafetyVfUpdate ["brand_safety_verdict", "sfa_score", "safety_labels"] := ⟨_, _, _, _, _, rfl⟩
theorem tweetTypeMetrics_copies : Copies HydrationProof.Published.tweetTypeMetricsUpdate ["tweet_type_metrics"] := ⟨_, _, _, _, _, rfl⟩
theorem followingRepliedUsers_copies : Copies HydrationProof.Published.followingRepliedUsersUpdate ["following_replied_user_ids"] := ⟨_, _, _, _, _, rfl⟩
theorem ancestorVideo_copies : Copies HydrationProof.Published.ancestorVideoUpdate ["ancestor_has_video"] := ⟨_, _, _, _, _, rfl⟩

/-- The four plain hydrators among the eleven, and all that their texts do. -/
theorem four_copy : Copies HydrationProof.Published.adsBrandSafetyVfUpdate ["brand_safety_verdict", "sfa_score", "safety_labels"] ∧
    Copies HydrationProof.Published.tweetTypeMetricsUpdate ["tweet_type_metrics"] ∧ Copies HydrationProof.Published.followingRepliedUsersUpdate ["following_replied_user_ids"] ∧
    Copies HydrationProof.Published.ancestorVideoUpdate ["ancestor_has_video"] :=
  ⟨adsBrandSafety_copies, tweetTypeMetrics_copies, followingRepliedUsers_copies, ancestorVideo_copies⟩

/-- **The parsed `update` with the text `f`**, as a function of the post and of what was hydrated. If the evaluator is stuck, for example because the post has no such field, the post
stays as it was. -/
def runText (G : Ctx) (f : Rs) (self c x : Val) : Val := ((run G f [self, c, x]).bind fun r => assoc "candidate" r.2.2).getD c

/-! ## One assignment -/

/-- What a write leaves in every field. -/
theorem put_exact {k : String} {v : Val} {xs : List (String × Val)} : ∀ {ys : List (String × Val)}, put k v xs = some ys →
    ∀ j, assoc j ys = if j = k then some v else assoc j xs := by
  induction xs with
  | nil =>
    intro ys h
    have h' : (none : Option (List (String × Val))) = some ys := h
    cases h'
  | cons p xs ih =>
    obtain ⟨x, w⟩ := p
    intro ys h
    have h' : (if x = k then some ((x, v) :: xs) else (put k v xs).map fun t => (x, w) :: t) = some ys := h
    by_cases e : x = k
    · rw [ite_eq_left e] at h'
      cases h'
      intro j
      show (if x = j then some v else assoc j xs) = if j = k then some v else if x = j then some w else assoc j xs
      by_cases q : x = j
      · have q' : j = k := q.symm.trans e
        rw [ite_eq_left q, ite_eq_left q']
      · have q' : ¬ j = k := fun r => q (e.trans r.symm)
        rw [ite_eq_right q, ite_eq_right q', ite_eq_right q]
    · rw [ite_eq_right e] at h'
      obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h'
      intro j
      show (if x = j then some w else assoc j zs) = if j = k then some v else if x = j then some w else assoc j xs
      rw [ih hz j]
      by_cases q : x = j
      · have q' : ¬ j = k := fun r => e (q.trans r)
        rw [ite_eq_left q, ite_eq_right q', ite_eq_left q]
      · rw [ite_eq_right q, ite_eq_right q]

/-- One assignment works and writes one field, or the evaluator is stuck. -/
theorem copy_step (G : Ctx) (self x : Val) (n f : String) (hf : f ≠ "await") (fs : List (String × Val)) :
    (∃ v gs, put f v fs = some gs ∧
      eval G (.semi (.assign (.field (.var "candidate") f) (.field (.var "hydrated") f))) [("hydrated", x), ("candidate", .struct n fs), ("self", self)] [] =
        .ok TimelineProof.unit [("hydrated", x), ("candidate", .struct n gs), ("self", self)] []) ∨
    ∃ why, eval G (.semi (.assign (.field (.var "candidate") f) (.field (.var "hydrated") f))) [("hydrated", x), ("candidate", .struct n fs), ("self", self)] [] =
      .stuck why := by
  cases x with
  | struct m hs =>
    cases a : assoc f hs with
    | none => exact .inr ⟨f, by simp [tl, hf, a]⟩
    | some v =>
      cases p : put f v fs with
      | none => exact .inr ⟨"=", by simp [tl, hf, a, p]⟩
      | some gs => exact .inl ⟨v, gs, p, by simp [tl, hf, a, p]⟩
  | _ => exact .inr ⟨f, by simp [tl, hf]⟩

/-! ## All assignments -/

theorem stmts_ok {G : Ctx} {f : String} {ws : List String} {s t : Env} {l k : List Val} (e : eval G (copy f) s l = .ok TimelineProof.unit t k) :
    stmts G (copies (f :: ws)) s l = stmts G (copies ws) t k := by
  cases ws with
  | nil => exact e
  | cons g gs => exact congrArg (fun r => TimelineProof.Res.bind r fun _ s l => stmts G (copies (g :: gs)) s l) e

theorem stmts_stuck {G : Ctx} {f : String} {ws : List String} {s : Env} {l : List Val} {why : String} (e : eval G (copy f) s l = .stuck why) :
    stmts G (copies (f :: ws)) s l = .stuck why := by
  cases ws with
  | nil => exact e
  | cons g gs => exact congrArg (fun r => TimelineProof.Res.bind r fun _ s l => stmts G (copies (g :: gs)) s l) e

/-- The assignments work and do what the text may do, or the evaluator is stuck. -/
theorem copies_run (G : Ctx) (self x : Val) (n : String) (ws : List String) (aw : ∀ f ∈ ws, f ≠ "await") : ∀ fs : List (String × Val),
    (∃ gs, stmts G (copies ws) [("hydrated", x), ("candidate", .struct n fs), ("self", self)] [] =
        .ok TimelineProof.unit [("hydrated", x), ("candidate", .struct n gs), ("self", self)] [] ∧
      Runs ["candidate"] "candidate" (copies ws) (view (.struct n fs)) (view (.struct n gs))) ∨
    ∃ why, stmts G (copies ws) [("hydrated", x), ("candidate", .struct n fs), ("self", self)] [] = .stuck why := by
  induction ws with
  | nil => exact fun fs => .inl ⟨fs, rfl, .stop _ _⟩
  | cons f ws ih =>
    intro fs
    rcases copy_step G self x n f (aw f List.mem_cons_self) fs with ⟨v, gs, hp, e⟩ | ⟨why, e⟩
    · have g : view (.struct n gs) = fun j => if j = f then some v else view (.struct n fs) j := funext (put_exact hp)
      have first : Runs ["candidate"] "candidate" (copy f) (view (.struct n fs)) (view (.struct n gs)) := by
        rw [g]
        exact .semi (.set f _ (view (.struct n fs)) (some v))
      rcases ih (fun j m => aw j (List.mem_cons_of_mem _ m)) gs with ⟨ks, e', r⟩ | ⟨why, e'⟩
      · exact .inl ⟨ks, (stmts_ok e).trans e', .seq first r⟩
      · exact .inr ⟨why, (stmts_ok e).trans e'⟩
    · exact .inr ⟨why, stmts_stuck e⟩

/-! ## The whole function -/

theorem runText_ok {G : Ctx} {self x : Val} {n : String} {fs gs : List (String × Val)} {m : String} {t₀ t₁ t₂ r : Rs} {ws : List String}
    (e : stmts G (copies ws) [("hydrated", x), ("candidate", .struct n fs), ("self", self)] [] =
      .ok TimelineProof.unit [("hydrated", x), ("candidate", .struct n gs), ("self", self)] []) :
    runText G (copyFn m t₀ t₁ t₂ r ws) self (.struct n fs) x = .struct n gs := by
  have e1 : eval G (.blk (copies ws)) [("hydrated", x), ("candidate", .struct n fs), ("self", self)] [] =
      .ok TimelineProof.unit [("hydrated", x), ("candidate", .struct n gs), ("self", self)] [] := by
    first
      | exact congrArg (TimelineProof.Res.pop 3) e
      | simp [tl, e]
  have e2 : run G (copyFn m t₀ t₁ t₂ r ws) [self, .struct n fs, x] =
      some (TimelineProof.unit, [], [("hydrated", x), ("candidate", .struct n gs), ("self", self)]) := by
    simp only [copyFn, run, TimelineProof.frame, e1]
  exact congrArg (fun o : Option (Val × List Val × Env) => (o.bind fun r => assoc "candidate" r.2.2).getD (.struct n fs)) e2

theorem runText_stuck {G : Ctx} {self x : Val} {n : String} {fs : List (String × Val)} {m : String} {t₀ t₁ t₂ r : Rs} {ws : List String} {why : String}
    (e : stmts G (copies ws) [("hydrated", x), ("candidate", .struct n fs), ("self", self)] [] = .stuck why) :
    runText G (copyFn m t₀ t₁ t₂ r ws) self (.struct n fs) x = .struct n fs := by
  have e1 : eval G (.blk (copies ws)) [("hydrated", x), ("candidate", .struct n fs), ("self", self)] [] = .stuck why := by
    first
      | exact congrArg (TimelineProof.Res.pop 3) e
      | simp [tl, e]
  have e2 : run G (copyFn m t₀ t₁ t₂ r ws) [self, .struct n fs, x] = none := by
    simp only [copyFn, run, TimelineProof.frame, e1]
  exact congrArg (fun o : Option (Val × List Val × Env) => (o.bind fun r => assoc "candidate" r.2.2).getD (.struct n fs)) e2

/-- **The premise `Follows`, proven for a plain hydrator that copies fields.** Its `update` is the parsed text, run by the evaluator, for any post and any hydrated value. What it
fetches and when it is on may be anything. -/
theorem plain_follows {Q : Type} {f : Rs} {ws : List String} (h : Copies f ws) (aw : ∀ g ∈ ws, g ≠ "await") (G : Ctx) (self : Val) (en : Q → Bool)
    (ask : Q → List Val → Option (List (HydrationProof.Answer Val))) :
    Follows (.one f) (.one { enable := en, hydrate := ask, update := runText G f self }) := by
  obtain ⟨m, t₀, t₁, t₂, r, rfl⟩ := h
  show ∀ c x : Val, Post c → Post (runText G (copyFn m t₀ t₁ t₂ r ws) self c x) ∧
    Runs ["candidate"] "candidate" (.blk (copies ws)) (view c) (view (runText G (copyFn m t₀ t₁ t₂ r ws) self c x))
  rintro c x ⟨fs, rfl⟩
  rcases copies_run G self x "PostCandidate" ws aw fs with ⟨gs, e, k⟩ | ⟨why, e⟩
  · rw [runText_ok e]
    exact ⟨⟨gs, rfl⟩, .blk k⟩
  · rw [runText_stuck e]
    exact ⟨⟨fs, rfl⟩, .stop _ _⟩

end VisibilityStage
