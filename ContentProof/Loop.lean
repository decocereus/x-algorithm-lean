import ContentProof.First
import ContentProof.Adds

/-! One whole pass of the loop, and all passes. -/
namespace ContentProof
open Bridge
open ForYou.Scoring (Arith RankCand Payload)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α]


/-! ## 1. One pass -/

/-- What one pass does to the variables: post `c` has place `r` in the order and index `i` in the request. -/
def pass (md5 : Bool) (t : State α) (c : RankCand α) (r i : Nat) : State α :=
  let t := { t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 }
  if postHit t c || mediaHit t c || md5Hit md5 t c then t.clear (postHit t c) (mediaHit t c) r i else t.keep md5 c

/-- No counter is above `n`, and at most `n` posts were cleared. -/
structure State.Upto (t : State α) (n : Nat) : Prop where
  all : t.nPost + t.nMedia + t.nMd5 ≤ n
  top50 : t.top50 ≤ n
  top150 : t.top150 ≤ n
  withMedia : t.withMedia ≤ n

theorem pass_upto {md5 : Bool} {t : State α} {n : Nat} (h : t.Upto n) (c : RankCand α) (r i : Nat) : (pass md5 t c r i).Upto (n + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold pass
  simp only
  generalize postHit _ c = b; generalize mediaHit _ c = b'; generalize md5Hit md5 _ c = b''
  split
  · constructor <;> simp only [State.clear]
    · cases b <;> cases b' <;> simp <;> omega
    all_goals split <;> omega
  · constructor <;> simp only [State.keep]
    any_goals split
    all_goals omega

theorem pass_length (md5 : Bool) (t : State α) (c : RankCand α) (r i : Nat) : (pass md5 t c r i).scores.length = t.scores.length := by
  unfold pass
  simp only
  generalize postHit _ c = b; generalize mediaHit _ c = b'; generalize md5Hit md5 _ c = b''
  split <;> simp [State.clear, State.keep]

def pat : Rs := reduced% match loopText with | .forE p _ _ => p | _ => .nil
def iter : Rs := reduced% match loopText with | .forE _ i _ => i | _ => .nil
theorem loop_parts : loopText = .forE pat iter (.blk body) := rfl

/-- The body of the loop as a function of the element and the variables. -/
def once (fm : FloatModel α) : Val α → Env α → Res α (Val α) := fun v s => match bindPat fm s pat v with
  | .some (.some bs) => Res.pop s.length (eval (library fm) (.blk body) (bs ++ s))
  | _ => .stuck "for"
/-- Post `i` with score `x` in place `r`. -/
def item (r i : Nat) (x : α) : Val α := .tup [usz r, .tup [usz i, .flt x]]

theorem once_is (fm : FloatModel α) (r i : Nat) (x : α) (s : Env α) :
    once fm (item r i x) s = Res.pop s.length (eval (library fm) (.blk body) (("idx", usz i) :: ("rank", usz r) :: s)) := by
  simp [once, item, pat, bindPat, bindPats, Bind.seq]

variable (fm : FloatModel α) {n : String} {fs : List (String × Val α)} {vs : List (Val α)} (hq : assoc "candidates" fs = some (.list vs)) (P : Val α) (md5 : Bool) (o : List (Val α))
include hq

theorem once_run (t : State α) {i : Nat} {v : Val α} (r : Nat) (x : α) (hv : vs[i]? = some v) {c : RankCand α} (H : Post v c) {k : Nat} (up : t.Upto k) (few : k + 1 < 2 ^ 64)
    (lt : i < t.scores.length) :
    once fm (item r i x) (t.env (.struct n fs) P md5 o) = .ok .unit ((pass md5 t c r i).env (.struct n fs) P md5 o) ∨
      once fm (item r i x) (t.env (.struct n fs) P md5 o) = .cont ((pass md5 t c r i).env (.struct n fs) P md5 o) := by
  obtain ⟨u1, u2, u3, u4⟩ := up
  obtain ⟨pv, e⟩ := first_run fm hq P md5 o t r hv H (by omega) test1 (.cons test2 (.cons test3 (.cons drop adds)))
  have room : { t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 }.Room := ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
  have lt' : i < { t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 }.scores.length := lt
  rw [once_is]
  unfold pass
  simp only
  generalize { t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 } = t' at e room lt' ⊢
  have h := hits_run fm (.struct n fs) P md5 o t' v pv c r i drop adds
  have run : stmts (library fm) body (("idx", usz i) :: ("rank", usz r) :: t.env (.struct n fs) P md5 o) =
      (eval (library fm) drop (testEnv (.struct n fs) P md5 o t' v pv c r i (postHit t' c) (mediaHit t' c) (md5Hit md5 t' c))).bind fun _ s => stmts (library fm) adds s :=
    e.trans (h.trans (by rw [adds_parts]; exact seq rfl _))
  have len : ∀ u : State α, (testEnv (.struct n fs) P md5 o u v pv c r i (postHit t' c) (mediaHit t' c) (md5Hit md5 t' c)).length = 27 := fun _ => rfl
  rw [eval, run]
  by_cases b : (postHit t' c || mediaHit t' c || md5Hit md5 t' c) = true
  · rw [repeat_run fm _ P md5 o t' v pv c r i _ _ _ room lt' b, ite_eq_left b]
    exact .inr rfl
  · have b' := Bool.eq_false_iff.mpr b
    simp only [Bool.or_eq_false_iff] at b'
    have a := adds_run fm (.struct n fs) P md5 o t' v pv c r i (postHit t' c) (mediaHit t' c) (md5Hit md5 t' c)
    rw [ite_eq_right b]
    rw [b'.1.1, b'.1.2, b'.2] at a ⊢
    rw [fresh_run, bind_ok, a]
    exact .inl rfl

omit hq in
theorem once_out (hq : assoc "candidates" fs = some (.list vs)) (t : State α) {i : Nat} (r : Nat) (x : α) (hv : vs[i]? = none) :
    once fm (item r i x) (t.env (.struct n fs) P md5 o) = .panic := by
  rw [once_is]
  simp [rust, body, library, State.env, hq, hv]

/-! ## 2. All passes -/

/-- The posts `ps` in their order, from place `r`. -/
def items (r : Nat) : List (Nat × α) → List (Val α)
  | [] => []
  | p :: ps => item r p.1 p.2 :: items (r + 1) ps
def passes (md5 : Bool) (cs : List (RankCand α)) : Nat → State α → List (Nat × α) → State α
  | _, t, [] => t
  | r, t, p :: ps => passes md5 cs (r + 1) (match cs[p.1]? with | some c => pass md5 t c r p.1 | none => t) ps

theorem loop_run {cs : List (RankCand α)} (M : Posts vs cs) (ps : List (Nat × α)) : ∀ (t : State α) (r k : Nat), t.Upto k → k + ps.length < 2 ^ 64 →
    (∀ p ∈ ps, p.1 < cs.length ∧ p.1 < t.scores.length) →
    forLoop (once fm) (items r ps) (t.env (.struct n fs) P md5 o) = .ok .unit ((passes md5 cs r t ps).env (.struct n fs) P md5 o) ∧
      (passes md5 cs r t ps).Upto (k + ps.length) ∧ (passes md5 cs r t ps).scores.length = t.scores.length := by
  induction ps with
  | nil => intro t r k h _ _; exact ⟨rfl, h, rfl⟩
  | cons p ps ih =>
    intro t r k h few inside
    obtain ⟨lt, lt'⟩ := inside p (by simp)
    have e := List.getElem?_eq_getElem lt
    obtain ⟨v, hv, H⟩ := M.at e
    simp only [List.length_cons] at few
    have step := once_run fm (n := n) hq P md5 o t r p.2 hv H h (by omega) lt'
    have next := ih (pass md5 t cs[p.1] r p.1) (r + 1) (k + 1) (pass_upto h _ _ _) (by omega)
      (fun x m => ⟨(inside x (by simp [m])).1, by rw [pass_length]; exact (inside x (by simp [m])).2⟩)
    simp only [passes, e, List.length_cons]
    rw [pass_length] at next
    refine ⟨?_, by rw [show k + (ps.length + 1) = k + 1 + ps.length by omega]; exact next.2.1, next.2.2⟩
    simp only [items, forLoop]
    rcases step with h | h <;> simp only [h] <;> exact next.1

/-- **An index without a post stops the loop.** The earlier passes end, because they are in range. -/
theorem loop_out {cs : List (RankCand α)} (M : Posts vs cs) (ps : List (Nat × α)) : ∀ (t : State α) (r k : Nat), t.Upto k → k + ps.length < 2 ^ 64 →
    (∀ p ∈ ps, p.1 < t.scores.length) → (∃ p ∈ ps, cs.length ≤ p.1) → forLoop (once fm) (items r ps) (t.env (.struct n fs) P md5 o) = .panic := by
  induction ps with
  | nil => intro _ _ _ _ _ _ h; obtain ⟨_, h, _⟩ := h; cases h
  | cons p ps ih =>
    intro t r k h few inside bad
    simp only [List.length_cons] at few
    simp only [items, forLoop]
    by_cases lt : p.1 < cs.length
    · obtain ⟨v, hv, H⟩ := M.at (List.getElem?_eq_getElem lt)
      have step := once_run fm (n := n) hq P md5 o t r p.2 hv H h (by omega) (inside p (by simp))
      have next := ih (pass md5 t cs[p.1] r p.1) (r + 1) (k + 1) (pass_upto h _ _ _) (by omega)
        (fun x m => by rw [pass_length]; exact inside x (by simp [m]))
        (by obtain ⟨x, m, b⟩ := bad
            rcases List.mem_cons.mp m with rfl | m
            · omega
            · exact ⟨x, m, b⟩)
      rcases step with h | h <;> simp only [h] <;> exact next
    · have : vs[p.1]? = none := by rw [List.getElem?_eq_none_iff, M.length]; omega
      rw [once_out fm P md5 o hq t r p.2 this]

end ContentProof
