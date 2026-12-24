import ColdStartClosureProof.InCall

/-!
Which post reads the clock at which tick, when `filter` walks over a list of posts.

The reading belongs to a place in the list and not to a post ID: a list may hold the same ID twice. A post that fails a gate before
the age reads nothing and takes no tick. `walk` proves this about any closure that behaves as `Step` says, by running the evaluator's
own `filterF`. `ColdStartTraceProof/Alarm.lean` proves `Step` for the parsed closure.
-/
namespace ColdStartTraceProof
open ColdProof
open ColdStartClosureProof (asks)

/-- Whether `bell` rings at one of the readings, if the posts are walked from tick `t` on. -/
def rings {F : Type} (W : World F) (p : Switches F) (bell : Nat → Nat → Bool) : List (Post F) → Nat → Bool
  | [], _ => false
  | c :: cs, t => if asks W p c then bell t c.tweet_id || rings W p bell cs (t + 1) else rings W p bell cs t

variable {F : Type} (W : World F)

/-- The tick at which the walk comes to the age gate of the post at place `i`: one tick for each earlier post that got that far. -/
def turn (p : Switches F) (cs : List (Post F)) (t i : Nat) : Nat := t + (cs.take i).countP (asks W p)

/-- In a walk from tick `t` the clock is read at tick `u` for the post `c` at place `i`. -/
structure ReadAt (p : Switches F) (cs : List (Post F)) (t u i : Nat) (c : Post F) : Prop where
  post : cs[i]? = some c
  /-- It passed the gates that come before the age. Any other post reads nothing. -/
  asked : asks W p c = true
  tick : u = turn W p cs t i

/-- The age that the post at place `i` gets from its own reading. -/
def own (p : Switches F) (cs : List (Post F)) (t i : Nat) : Option Nat :=
  cs[i]?.bind fun c => W.age (turn W p cs t i) c.tweet_id

theorem own_at {p : Switches F} {cs : List (Post F)} {t i : Nat} {c : Post F} (h : cs[i]? = some c) :
    own W p cs t i = W.age (turn W p cs t i) c.tweet_id := by
  unfold own
  rw [h]
  rfl

/-! ## Ticks of a walk -/

theorem turn_zero {p : Switches F} {cs : List (Post F)} {t : Nat} : turn W p cs t 0 = t := by simp [turn]

theorem turn_ask {p : Switches F} {c : Post F} {cs : List (Post F)} {t i : Nat} (a : asks W p c = true) :
    turn W p (c :: cs) t (i + 1) = turn W p cs (t + 1) i := by
  unfold turn
  rw [List.take_succ_cons, List.countP_cons_of_pos a]
  omega

theorem turn_skip {p : Switches F} {c : Post F} {cs : List (Post F)} {t i : Nat} (a : asks W p c = false) :
    turn W p (c :: cs) t (i + 1) = turn W p cs t i := by
  have n : ¬ asks W p c = true := by rw [a]; decide
  unfold turn
  rw [List.take_succ_cons, List.countP_cons_of_neg n]

/-- A post that reads the clock does so before every later post. -/
theorem turn_lt {p : Switches F} {c : Post F} (a : asks W p c = true) (cs : List (Post F)) (t i j : Nat) (hc : cs[i]? = some c)
    (lt : i < j) : turn W p cs t i < turn W p cs t j := by
  induction cs generalizing t i j with
  | nil => simp at hc
  | cons d cs ih =>
    cases j with
    | zero => exact absurd lt (Nat.not_lt_zero _)
    | succ j =>
      cases i with
      | zero =>
        have e : d = c := by simpa using hc
        have a' : asks W p d = true := by rw [e]; exact a
        rw [turn_zero, turn_ask W a']
        unfold turn
        omega
      | succ i =>
        have next : ∀ s, turn W p cs s i < turn W p cs s j := fun s => ih s i j hc (Nat.lt_of_succ_lt_succ lt)
        cases b : asks W p d with
        | false => rw [turn_skip W b, turn_skip W b]; exact next t
        | true => rw [turn_ask W b, turn_ask W b]; exact next (t + 1)

/-- **One tick, one post.** Two readings at the same tick are the same reading, also if the list holds an ID twice. -/
theorem ReadAt.one {p : Switches F} {cs : List (Post F)} {t u i j : Nat} {c d : Post F} (x : ReadAt W p cs t u i c)
    (y : ReadAt W p cs t u j d) : i = j ∧ c = d := by
  have ij : i = j := by
    rcases Nat.lt_trichotomy i j with l | l | l
    · have := turn_lt W x.asked cs t i j x.post l
      rw [← x.tick, ← y.tick] at this
      exact absurd this (Nat.lt_irrefl _)
    · exact l
    · have := turn_lt W y.asked cs t j i y.post l
      rw [← x.tick, ← y.tick] at this
      exact absurd this (Nat.lt_irrefl _)
  have yp := y.post
  rw [← ij] at yp
  exact ⟨ij, Option.some.inj (x.post.symm.trans yp)⟩

theorem ReadAt.first {p : Switches F} {cs : List (Post F)} {t u i : Nat} {c : Post F} (x : ReadAt W p cs t u i c) : t ≤ u := by
  rw [x.tick]
  exact Nat.le_add_right _ _

theorem ReadAt.last {p : Switches F} {cs : List (Post F)} {t u i : Nat} {c : Post F} (x : ReadAt W p cs t u i c) :
    u < t + cs.countP (asks W p) := by
  have l : i < cs.length := (List.getElem?_eq_some_iff.mp x.post).1
  have b := turn_lt W x.asked cs t i cs.length x.post l
  rw [← x.tick] at b
  unfold turn at b
  rw [List.take_length] at b
  exact b

/-- `rings`, by place and post. -/
theorem rings_iff {p : Switches F} {bell : Nat → Nat → Bool} (cs : List (Post F)) (t : Nat) :
    rings W p bell cs t = true ↔ ∃ u i c, ReadAt W p cs t u i c ∧ bell u c.tweet_id = true := by
  induction cs generalizing t with
  | nil =>
    constructor
    · intro h
      simp [rings] at h
    · rintro ⟨u, i, c, r, _⟩
      have := r.post
      simp at this
  | cons d cs ih =>
    cases a : asks W p d with
    | false =>
      have e : rings W p bell (d :: cs) t = rings W p bell cs t := by simp [rings, a]
      rw [e, ih t]
      constructor
      · rintro ⟨u, i, c, r, b⟩
        exact ⟨u, i + 1, c, ⟨r.post, r.asked, r.tick.trans (turn_skip W a).symm⟩, b⟩
      · rintro ⟨u, i, c, r, b⟩
        cases i with
        | zero =>
          have e' : d = c := by simpa using r.post
          have k := r.asked
          rw [← e', a] at k
          cases k
        | succ i => exact ⟨u, i, c, ⟨r.post, r.asked, r.tick.trans (turn_skip W a)⟩, b⟩
    | true =>
      have e : rings W p bell (d :: cs) t = (bell t d.tweet_id || rings W p bell cs (t + 1)) := by simp [rings, a]
      rw [e, Bool.or_eq_true, ih (t + 1)]
      constructor
      · rintro (b | ⟨u, i, c, r, b⟩)
        · exact ⟨t, 0, d, ⟨rfl, a, (turn_zero W).symm⟩, b⟩
        · exact ⟨u, i + 1, c, ⟨r.post, r.asked, r.tick.trans (turn_ask W a).symm⟩, b⟩
      · rintro ⟨u, i, c, r, b⟩
        cases i with
        | zero =>
          have e' : d = c := by simpa using r.post
          have z : u = t := r.tick.trans (turn_zero W)
          rw [z, ← e'] at b
          exact Or.inl b
        | succ i => exact Or.inr ⟨u, i, c, ⟨r.post, r.asked, r.tick.trans (turn_ask W a)⟩, b⟩

/-! ## The walk of `filterF` -/

/-- What the closure `f` does with the post `x.1` at place `x.2`, starting at tick `t`. A post that fails before the age takes no tick.
Any other reads its age at `t` and takes one tick, unless the bell rings for that reading. `ok x a` is the answer for the age `a`. -/
abbrev Step (p : Switches F) (bell : Nat → Nat → Bool) (ok : Post F × Nat → Option Nat → Bool) (f : Fun F)
    (e : Post F × Nat → Bridge.Val F) (s : Env F) (x : Post F × Nat) (t : Nat) : Prop :=
  (asks W p x.1 = false ∧ f [e x] s t = .ok (.bool (ok x (W.age t x.1.tweet_id))) s t) ∨
  (asks W p x.1 = true ∧ bell t x.1.tweet_id = false ∧ f [e x] s t = .ok (.bool (ok x (W.age t x.1.tweet_id))) s (t + 1)) ∨
  (asks W p x.1 = true ∧ bell t x.1.tweet_id = true ∧ f [e x] s t = .panic)

private theorem filter_ok {f : Fun F} {x : Bridge.Val F} {xs us : List (Bridge.Val F)} {s : Env F} {t t₁ t₂ : Nat} {v : Bool}
    (h : f [x] s t = .ok (.bool v) s t₁) (w : filterF f xs s t₁ = .ok us s t₂) :
    filterF f (x :: xs) s t = .ok (if v then x :: us else us) s t₂ := by
  simp only [filterF, h, cold, w]

private theorem filter_later {f : Fun F} {x : Bridge.Val F} {xs : List (Bridge.Val F)} {s : Env F} {t t₁ : Nat} {v : Bool}
    (h : f [x] s t = .ok (.bool v) s t₁) (w : filterF f xs s t₁ = .panic) : filterF f (x :: xs) s t = .panic := by
  simp only [filterF, h, cold, w]

private theorem filter_now {f : Fun F} {x : Bridge.Val F} {xs : List (Bridge.Val F)} {s : Env F} {t : Nat}
    (h : f [x] s t = .panic) : filterF f (x :: xs) s t = .panic := by
  simp only [filterF, h, cold]

private theorem filter_head {α β : Type} (e : α → β) (q r : α → Bool) (x : α) (l : List α) (v : Bool) (hx : q x = v)
    (hl : ∀ y ∈ l, q y = r y) :
    ((x :: l).filter q).map e = if v then e x :: (l.filter r).map e else (l.filter r).map e := by
  rw [List.filter_cons, List.filter_congr hl, hx]
  cases v <;> rfl

private theorem patched (a : Option Nat) (g : Nat → Option Nat) (k : Nat) :
    ∃ g' : Nat → Option Nat, g' k = a ∧ ∀ j, j ≠ k → g' j = g j :=
  ⟨fun j => if j = k then a else g j, by simp, fun j h => by simp [h]⟩

/-- The evaluator's `filterF` over posts with their places, counted from `k`. Either the bell rings at a reading and the run panics, or
every post gets the age of its own reading and the walk takes one tick for each reading. -/
theorem walk {p : Switches F} {bell : Nat → Nat → Bool} {ok : Post F × Nat → Option Nat → Bool} {f : Fun F}
    {e : Post F × Nat → Bridge.Val F} {s : Env F} (cs : List (Post F)) (k t : Nat)
    (step : ∀ x ∈ cs.zipIdx k, ∀ t, Step W p bell ok f e s x t) :
    (rings W p bell cs t = true ∧ filterF f ((cs.zipIdx k).map e) s t = .panic) ∨
    (rings W p bell cs t = false ∧ ∃ g : Nat → Option Nat,
      (∀ i c, cs[i]? = some c → g (k + i) = W.age (turn W p cs t i) c.tweet_id) ∧
      filterF f ((cs.zipIdx k).map e) s t =
        .ok (((cs.zipIdx k).filter fun x => ok x (g x.2)).map e) s (t + cs.countP (asks W p))) := by
  induction cs generalizing k t with
  | nil => exact Or.inr ⟨rfl, fun _ => none, by simp, rfl⟩
  | cons c cs ih =>
    have here := step (c, k) (by simp) t
    have rest : ∀ x ∈ cs.zipIdx (k + 1), ∀ t, Step W p bell ok f e s x t := fun x hx =>
      step x (by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ hx)
    have above : ∀ y ∈ cs.zipIdx (k + 1), y.2 ≠ k := fun y hy => by
      have := List.le_snd_of_mem_zipIdx hy
      omega
    rw [List.zipIdx_cons, List.map_cons]
    rcases here with ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩
    · replace a : asks W p c = false := a
      have r : rings W p bell (c :: cs) t = rings W p bell cs t := by simp [rings, a]
      rcases ih (k + 1) t rest with ⟨r', w⟩ | ⟨r', g, hg, w⟩
      · exact Or.inl ⟨r.trans r', filter_later h w⟩
      · obtain ⟨g', g1, g2⟩ := patched (W.age t c.tweet_id) g k
        refine Or.inr ⟨r.trans r', g', ?_, ?_⟩
        · intro i d hd
          cases i with
          | zero =>
            have ed : c = d := by simpa using hd
            rw [turn_zero, ← ed]
            exact g1
          | succ i =>
            have j : k + (i + 1) ≠ k := by omega
            have m : k + (i + 1) = k + 1 + i := by omega
            rw [g2 _ j, turn_skip W a, m]
            exact hg i d hd
        · have n : ¬ asks W p c = true := by rw [a]; decide
          have hl : ∀ y ∈ cs.zipIdx (k + 1), ok y (g' y.2) = ok y (g y.2) := fun y hy => by rw [g2 _ (above y hy)]
          have hx : ok (c, k) (g' k) = ok (c, k) (W.age t c.tweet_id) := by rw [g1]
          have flt := filter_head e (fun x => ok x (g' x.2)) (fun x => ok x (g x.2)) (c, k) (cs.zipIdx (k + 1)) _ hx hl
          rw [List.countP_cons_of_neg n]
          exact (filter_ok h w).trans (congrArg (fun us => Res.ok us s _) flt.symm)
    · replace a : asks W p c = true := a
      replace b : bell t c.tweet_id = false := b
      have r : rings W p bell (c :: cs) t = rings W p bell cs (t + 1) := by simp [rings, a, b]
      rcases ih (k + 1) (t + 1) rest with ⟨r', w⟩ | ⟨r', g, hg, w⟩
      · exact Or.inl ⟨r.trans r', filter_later h w⟩
      · obtain ⟨g', g1, g2⟩ := patched (W.age t c.tweet_id) g k
        refine Or.inr ⟨r.trans r', g', ?_, ?_⟩
        · intro i d hd
          cases i with
          | zero =>
            have ed : c = d := by simpa using hd
            rw [turn_zero, ← ed]
            exact g1
          | succ i =>
            have j : k + (i + 1) ≠ k := by omega
            have m : k + (i + 1) = k + 1 + i := by omega
            rw [g2 _ j, turn_ask W a, m]
            exact hg i d hd
        · have n : t + (c :: cs).countP (asks W p) = t + 1 + cs.countP (asks W p) := by
            rw [List.countP_cons_of_pos a]
            omega
          have hl : ∀ y ∈ cs.zipIdx (k + 1), ok y (g' y.2) = ok y (g y.2) := fun y hy => by rw [g2 _ (above y hy)]
          have hx : ok (c, k) (g' k) = ok (c, k) (W.age t c.tweet_id) := by rw [g1]
          have flt := filter_head e (fun x => ok x (g' x.2)) (fun x => ok x (g x.2)) (c, k) (cs.zipIdx (k + 1)) _ hx hl
          rw [n]
          exact (filter_ok h w).trans (congrArg (fun us => Res.ok us s _) flt.symm)
    · replace a : asks W p c = true := a
      replace b : bell t c.tweet_id = true := b
      exact Or.inl ⟨by simp [rings, a, b], filter_now h⟩

/-- `walk` about a named result, with places from zero. -/
theorem walk_eq {f : Fun F} {e : Post F × Nat → Bridge.Val F} {s : Env F} {t : Nat} {cs : List (Post F)} {m}
    (hm : filterF f (cs.zipIdx.map e) s t = m) (p : Switches F) (bell : Nat → Nat → Bool)
    (ok : Post F × Nat → Option Nat → Bool) (step : ∀ x ∈ cs.zipIdx, ∀ t, Step W p bell ok f e s x t) :
    (rings W p bell cs t = true ∧ m = .panic) ∨
    (rings W p bell cs t = false ∧ ∃ (ages : Nat → Option Nat) (t₁ : Nat), t₁ = t + cs.countP (asks W p) ∧
      (∀ i c, cs[i]? = some c → ages i = W.age (turn W p cs t i) c.tweet_id) ∧
      m = .ok ((cs.zipIdx.filter fun x => ok x (ages x.2)).map e) s t₁) := by
  subst hm
  rcases walk W cs 0 t step with ⟨r, w⟩ | ⟨r, g, hg, w⟩
  · exact Or.inl ⟨r, w⟩
  · refine Or.inr ⟨r, g, _, rfl, fun i c hi => ?_, w⟩
    have := hg i c hi
    rw [Nat.zero_add] at this
    exact this
end ColdStartTraceProof
