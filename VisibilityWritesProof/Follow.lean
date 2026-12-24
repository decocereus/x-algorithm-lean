import VisibilityStageProof.Plain
import VisibilityWritesProof.Run

/-!
# What the evaluator does, the text may do

`HydrationProof.Fields` says what a text may do to a post, without running it. Here `runApply` runs the text, and `text_may` proves that what it computes is among that: every post stays a
`PostCandidate`, and `ApplyMay` holds between the posts before and after.

The post is one of the variables of the evaluator, and any statement could write to it. That only `c.f = e;` does is what `expr_keeps` and `exec_may` prove, from the check
`HydrationProof.Fields.covered`. `exec_may` is by induction on the text and holds for every covered loop body, not only for the seven published ones.
-/
namespace VisibilityWrites
open TimelineProof (Val Env assoc put store)
open Bridge (Rs)
open VisibilityStage (Post view put_exact)
open HydrationProof.Fields (Runs RunsAll ApplyMay quiet covered loopVar)
set_option autoImplicit false

/-! ## Variables -/

def keys (s : Env) : List String := s.map Prod.fst

theorem lost {α : Type} {P : Prop} {a : α} (h : (none : Option α) = some a) : P := by cases h

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := Bool.and_eq_true_iff.mp h

theorem keys_append (s t : Env) : keys (s ++ t) = keys s ++ keys t := List.map_append

theorem assoc_skip {c : String} {bs s : Env} (h : c ∉ keys bs) : assoc c (bs ++ s) = assoc c s := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    obtain ⟨x, w⟩ := p
    have h' : c ∉ x :: keys bs := h
    have n : ¬ x = c := fun e => h' (List.mem_cons.mpr (.inl e.symm))
    show (if x = c then some w else assoc c (bs ++ s)) = assoc c s
    rw [ite_eq_right n]
    exact ih fun m => h' (List.mem_cons_of_mem _ m)

theorem drop_keys {c : String} {ks : List String} : ∀ {rest : List String} {t : Env}, keys t = ks ++ rest → c ∉ ks →
    keys (t.drop ks.length) = rest ∧ assoc c (t.drop ks.length) = assoc c t := by
  induction ks with
  | nil => exact fun h _ => ⟨h, rfl⟩
  | cons k ks ih =>
    intro rest t h n
    cases t with
    | nil =>
      have h' : ([] : List String) = k :: (ks ++ rest) := h
      cases h'
    | cons p t =>
      obtain ⟨x, w⟩ := p
      have h' : x :: keys t = k :: (ks ++ rest) := h
      obtain ⟨hx, h2⟩ := List.cons.inj h'
      have n1 : ¬ x = c := fun e => n (List.mem_cons.mpr (.inl (e.symm.trans hx)))
      obtain ⟨a, b⟩ := ih h2 fun m => n (List.mem_cons_of_mem _ m)
      refine ⟨a, b.trans ?_⟩
      show assoc c t = if x = c then some w else assoc c t
      rw [ite_eq_right n1]

/-- Leaving a block forgets the variables `ks` that it declared, and nothing else. -/
theorem leave_exact {c : String} {ks rest : List String} {t : Env} {m : Nat} (h : keys t = ks ++ rest) (n : c ∉ ks) (e : m = rest.length) :
    keys (leave m t) = rest ∧ assoc c (leave m t) = assoc c t := by
  have l : t.length = ks.length + rest.length := by
    have k := congrArg List.length h
    simpa [keys] using k
  have d : t.length - m = ks.length := by omega
  unfold leave
  rw [d]
  exact drop_keys h n

theorem put_keys {k : String} {v : Val} {xs : Env} : ∀ {ys : Env}, put k v xs = some ys → keys ys = keys xs := by
  induction xs with
  | nil =>
    intro ys h
    exact lost (show (none : Option Env) = some ys from h)
  | cons p xs ih =>
    obtain ⟨x, w⟩ := p
    intro ys h
    have h' : (if x = k then some ((x, v) :: xs) else (put k v xs).map fun t => (x, w) :: t) = some ys := h
    by_cases e : x = k
    · rw [ite_eq_left e] at h'
      cases h'
      rfl
    · rw [ite_eq_right e] at h'
      obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h'
      exact congrArg (List.cons x) (ih hz)

theorem put_keeps {x c : String} {v : Val} {s s' : Env} (n : ¬ x = c) (h : put x v s = some s') : keys s' = keys s ∧ assoc c s' = assoc c s :=
  ⟨put_keys h, (put_exact h c).trans (ite_eq_right fun e => n e.symm)⟩

/-- A write to a field of a variable. -/
theorem store_field {x f : String} {v : Val} {s s' : Env} (h : store (.field (.var x) f) v s = some s') :
    ∃ n fs gs, assoc x s = some (.struct n fs) ∧ put f v fs = some gs ∧ put x (.struct n gs) s = some s' := by
  cases a : assoc x s with
  | none => simp [store, a] at h
  | some u =>
    cases u with
    | struct n fs =>
      have h' : (put f v fs).bind (fun gs => put x (.struct n gs) s) = some s' := by simpa only [store, a] using h
      obtain ⟨gs, h1, h2⟩ := Option.bind_eq_some_iff.mp h'
      exact ⟨n, fs, gs, rfl, h1, h2⟩
    | _ => simp [store, a] at h

/-! ## Expressions -/

section
variable {ban : List String} {c : String}

/-- A text that is quiet about `c` does not name it. -/
theorem not_it {x : String} (m : c ∈ ban) (q : quiet ban (.var x) = true) : ¬ x = c := by
  intro e
  have q' : (!ban.contains x) = true := q
  rw [e] at q'
  simp [m] at q'

theorem store_keeps (m : c ∈ ban) {p : Rs} {v : Val} {s s' : Env} (q : quiet ban p = true) (h : store p v s = some s') :
    keys s' = keys s ∧ assoc c s' = assoc c s := by
  cases p with
  | var x => exact put_keeps (not_it m q) (show put x v s = some s' from h)
  | field a f =>
    cases a with
    | var x =>
      obtain ⟨n, fs, gs, _, _, h'⟩ := store_field h
      exact put_keeps (not_it m (show quiet ban (.var x) = true from q)) h'
    | _ => exact lost h
  | _ => exact lost h

theorem take_keeps (m : c ∈ ban) {p : Rs} {k : Option Val} {s : Env} {r : Val × Env} (q : quiet ban p = true) (h : take p k s = some r) :
    keys r.2 = keys s ∧ assoc c r.2 = assoc c s := by
  unfold take at h
  split at h
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    exact store_keeps m q ht
  · exact lost h

theorem value_keeps {o : Option Val} {s : Env} {r : Val × Env} (h : o.map (fun v => (v, s)) = some r) : keys r.2 = keys s ∧ assoc c r.2 = assoc c s := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl⟩

/-- **An expression that does not name `c` leaves it alone**, also if it takes entries out of a map. -/
theorem expr_keeps (m : c ∈ ban) {e : Rs} : ∀ {s : Env} {r : Val × Env}, quiet ban e = true → expr e s = some r →
    keys r.2 = keys s ∧ assoc c r.2 = assoc c s := by
  induction e with
  | mcall a n _ as iha _ _ =>
    intro s r q h
    have q' := (both (show (quiet ban a && quiet ban as) = true from q)).1
    have h' : (if n = "remove" then take a (value as s) s else if n = "map_or" then (expr a s).bind fun o => (mapOr as o.1 o.2).map fun v => (v, o.2) else none) = some r := h
    split at h'
    · exact take_keeps m q' h'
    · split at h'
      · obtain ⟨o, ho, h2⟩ := Option.bind_eq_some_iff.mp h'
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h2
        have k := iha q' ho
        exact k
      · exact lost h'
  | _ =>
    intro s r _ h
    first
      | exact value_keeps h
      | (simp only [expr] at h; exact value_keeps h)

/-! ## Patterns -/

theorem seq_some {a b : TimelineProof.Match} {t : Env} (h : TimelineProof.Match.seq a b = some (some t)) :
    ∃ x y, a = some (some x) ∧ b = some (some y) ∧ t = y ++ x := by
  rcases a with _ | _ | x <;> rcases b with _ | _ | y <;> simp [TimelineProof.Match.seq] at h
  exact ⟨x, y, rfl, rfl, h.symm⟩

/-- A pattern that does not name `c` does not declare it. -/
theorem hit_quiet (m : c ∈ ban) {p : Rs} : ∀ {vs : List Val} {bs : Env}, quiet ban p = true → hit p vs = some (some bs) → c ∉ keys bs := by
  induction p with
  | nil =>
    intro vs bs _ h
    cases vs with
    | nil =>
      have h' : some (some ([] : Env)) = some (some bs) := h
      cases h'
      exact List.not_mem_nil
    | cons _ _ => exact lost h
  | cons p ps ihp ihs =>
    intro vs bs q h
    obtain ⟨q1, q2⟩ := both (show (quiet ban p && quiet ban ps) = true from q)
    cases vs with
    | nil => exact lost h
    | cons v vs =>
      obtain ⟨x, y, hx, hy, rfl⟩ := seq_some (show TimelineProof.Match.seq (hit p [v]) (hit ps vs) = some (some bs) from h)
      rw [keys_append]
      exact List.not_mem_append (ihs q2 hy) (ihp q1 hx)
  | wild =>
    intro vs bs _ h
    have h' : some (some ([] : Env)) = some (some bs) := h
    cases h'
    exact List.not_mem_nil
  | var x =>
    intro vs bs q h
    cases vs with
    | nil => exact lost h
    | cons v vs =>
      cases vs with
      | nil =>
        have h' : some (some [(x, v)]) = some (some bs) := h
        cases h'
        intro k
        exact not_it m q (List.mem_singleton.mp (show c ∈ [x] from k)).symm
      | cons _ _ => exact lost h
  | tup ps ih =>
    intro vs bs q h
    cases vs with
    | nil => exact lost h
    | cons v vs =>
      cases v with
      | tup us =>
        cases vs with
        | nil => exact ih (show quiet ban ps = true from q) (show hit ps us = some (some bs) from h)
        | cons _ _ => exact lost h
      | _ => cases vs <;> exact lost h
  | call f ps _ ih =>
    intro vs bs q h
    have q2 := (both (show (quiet ban f && quiet ban ps) = true from q)).2
    cases f with
    | path g =>
      cases vs with
      | nil => exact lost h
      | cons v vs =>
        cases v with
        | ctor n us =>
          cases vs with
          | nil =>
            have h' : (if g = "Some" then if n = "Some" then hit ps us else if n = "None" then some none else none else none) = some (some bs) := h
            split at h'
            · split at h'
              · exact ih q2 h'
              · split at h' <;> cases h'
            · exact lost h'
          | cons _ _ => exact lost h
        | _ => cases vs <;> exact lost h
    | _ => cases vs <;> exact lost h
  | _ =>
    intro vs bs _ h
    exact lost h

theorem declare_some {m : TimelineProof.Match} {s t : Env} (h : declare m s = some t) : ∃ bs, m = some (some bs) ∧ bs ++ s = t := by
  cases m with
  | none => exact lost h
  | some b =>
    cases b with
    | none => exact lost h
    | some bs => exact ⟨bs, rfl, Option.some.inj (show some (bs ++ s) = some t from h)⟩

theorem enter_some {f g : Env → Option Env} {m : TimelineProof.Match} {s s' : Env} (h : enter f g m s = some s') :
    (∃ bs u, m = some (some bs) ∧ f (bs ++ s) = some u ∧ leave s.length u = s') ∨ g s = some s' := by
  cases m with
  | none => exact lost h
  | some b =>
    cases b with
    | none => exact .inr h
    | some bs =>
      obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp (show (f (bs ++ s)).map (leave s.length) = some s' from h)
      exact .inl ⟨bs, u, rfl, hu, e⟩

/-! ## Statements -/

/-- What `e` did to the variables `s`, where the post `c` was `v`. It declared `ks`, the post is now `w`, still a `PostCandidate`, and `e` may do that to its fields. -/
abbrev Did (ban : List String) (c : String) (e : Rs) (s s' : Env) (v : Val) : Prop :=
  ∃ ks w, keys s' = ks ++ keys s ∧ c ∉ ks ∧ assoc c s' = some w ∧ Post w ∧ Runs ban c e (view v) (view w)

/-- Nothing happened. -/
theorem did_nothing {e : Rs} {s : Env} {v : Val} (a : assoc c s = some v) (p : Post v) : Did ban c e s s v :=
  ⟨[], v, rfl, List.not_mem_nil, a, p, .stop _ _⟩

/-- `c.f = e;` -/
theorem write_may (m : c ∈ ban) {f : String} {e : Rs} {s s' : Env} {v : Val} (q : quiet ban e = true) (r : exec (.assign (.field (.var c) f) e) s = some s')
    (a : assoc c s = some v) (p : Post v) : Did ban c (.assign (.field (.var c) f) e) s s' v := by
  obtain ⟨o, ho, hs⟩ := Option.bind_eq_some_iff.mp (show (expr e s).bind (fun r => store (.field (.var c) f) r.1 r.2) = some s' from r)
  obtain ⟨k, a'⟩ := expr_keeps m q ho
  obtain ⟨n, fs, gs, h1, h2, h3⟩ := store_field hs
  obtain ⟨xs, rfl⟩ := p
  obtain ⟨hn, hf⟩ := TimelineProof.Val.struct.inj (Option.some.inj (h1.symm.trans (a'.trans a)))
  rw [hf] at h2
  rw [hn] at h3
  have g : view (.struct "PostCandidate" gs) = fun j => if j = f then some o.1 else view (.struct "PostCandidate" xs) j := funext (put_exact h2)
  refine ⟨[], .struct "PostCandidate" gs, (put_keys h3).trans k, List.not_mem_nil, (put_exact h3 c).trans (ite_eq_left rfl), ⟨gs, rfl⟩, ?_⟩
  rw [g]
  exact .set f e (view (.struct "PostCandidate" xs)) (some o.1)

/-- **What a covered statement computes, it may do.** By induction on the text. -/
theorem exec_may (m : c ∈ ban) {e : Rs} : ∀ {s s' : Env} {v : Val}, covered ban c e = true → exec e s = some s' → assoc c s = some v → Post v → Did ban c e s s' v := by
  induction e with
  | nil =>
    intro s s' v _ r a p
    have r' : some s = some s' := r
    cases r'
    exact did_nothing a p
  | cons h t ih₁ ih₂ =>
    intro s s' v ok r a p
    obtain ⟨o₁, o₂⟩ := both (show (covered ban c h && covered ban c t) = true from ok)
    obtain ⟨s₁, r₁, r₂⟩ := Option.bind_eq_some_iff.mp (show (exec h s).bind (fun s => exec t s) = some s' from r)
    obtain ⟨k₁, w₁, e₁, n₁, a₁, p₁, d₁⟩ := ih₁ o₁ r₁ a p
    obtain ⟨k₂, w₂, e₂, n₂, a₂, p₂, d₂⟩ := ih₂ o₂ r₂ a₁ p₁
    exact ⟨k₂ ++ k₁, w₂, by rw [e₂, e₁, List.append_assoc], List.not_mem_append n₂ n₁, a₂, p₂, .seq d₁ d₂⟩
  | blk ss ih =>
    intro s s' v ok r a p
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp (show (exec ss s).map (leave s.length) = some s' from r)
    obtain ⟨ks, w, e, n, a', p', d⟩ := ih (show covered ban c ss = true from ok) ht a p
    obtain ⟨e₁, a₁⟩ := leave_exact (m := s.length) e n (by simp [keys])
    exact ⟨[], w, e₁, List.not_mem_nil, a₁.trans a', p', .blk d⟩
  | semi e ih =>
    intro s s' v ok r a p
    obtain ⟨ks, w, e₁, n, a', p', d⟩ := ih (show covered ban c e = true from ok) (show exec e s = some s' from r) a p
    exact ⟨ks, w, e₁, n, a', p', .semi d⟩
  | tup es _ =>
    intro s s' v _ r a p
    have r' : (if es = .nil then some s else none) = some s' := r
    split at r'
    · cases r'
      exact did_nothing a p
    · exact lost r'
  | letS q _ e els _ _ _ _ =>
    intro s s' v ok r a p
    obtain ⟨q1, q2⟩ := both (both (show ((quiet ban q && quiet ban e) && covered ban c els) = true from ok)).1
    have r' : (if els = .nil then (expr e s).bind fun r => declare (hit q [r.1]) r.2 else none) = some s' := r
    split at r'
    · obtain ⟨o, ho, hd⟩ := Option.bind_eq_some_iff.mp r'
      obtain ⟨bs, hb, rfl⟩ := declare_some hd
      obtain ⟨k, a'⟩ := expr_keeps m q2 ho
      have n := hit_quiet m q1 hb
      exact ⟨keys bs, v, by rw [keys_append, k], n, (assoc_skip n).trans (a'.trans a), p, .stop _ _⟩
    · exact lost r'
  | ite b t e _ iht ihe =>
    intro s s' v ok r a p
    cases b with
    | letc q x =>
      obtain ⟨o₁, o₃⟩ := both (show ((quiet ban (.letc q x) && covered ban c t) && covered ban c e) = true from ok)
      obtain ⟨o₁, o₂⟩ := both o₁
      obtain ⟨q1, q2⟩ := both (show (quiet ban q && quiet ban x) = true from o₁)
      obtain ⟨o, ho, hd⟩ := Option.bind_eq_some_iff.mp (show (expr x s).bind (fun r => enter (exec t) (exec e) (hit q [r.1]) r.2) = some s' from r)
      obtain ⟨k, a'⟩ := expr_keeps m q2 ho
      rcases enter_some hd with ⟨bs, u, hb, hu, rfl⟩ | hu
      · have n := hit_quiet m q1 hb
        obtain ⟨ks, w, e₁, n₁, a₁, p₁, d⟩ := iht o₂ hu ((assoc_skip n).trans (a'.trans a)) p
        have e₂ : keys u = (ks ++ keys bs) ++ keys o.2 := by rw [e₁, keys_append, List.append_assoc]
        obtain ⟨e₃, a₃⟩ := leave_exact (m := o.2.length) e₂ (List.not_mem_append n₁ n) (by simp [keys])
        exact ⟨[], w, e₃.trans k, List.not_mem_nil, a₃.trans a₁, p₁, .then_ d⟩
      · obtain ⟨ks, w, e₁, n₁, a₁, p₁, d⟩ := ihe o₃ hu (a'.trans a) p
        exact ⟨ks, w, by rw [e₁, k], n₁, a₁, p₁, .else_ d⟩
    | _ => exact lost r
  | assign q e _ _ =>
    intro s s' v ok r a p
    cases q with
    | field b f =>
      cases b with
      | var x =>
        obtain ⟨hx, q⟩ := both (show (x == c && quiet ban e) = true from ok)
        rw [eq_of_beq hx] at r ⊢
        exact write_may m q r a p
      | _ => exact lost r
    | _ => exact lost r
  | _ =>
    intro s s' v _ r _ _
    exact lost r

/-! ## The loop -/

/-- **Each round may do what it does.** `b` is the body, `p` the pattern of the item. -/
theorem rounds_may (m : c ∈ ban) {p b : Rs} (q : quiet ban p = true) (ok : covered ban c b = true) {vs : List Val} : ∀ {us : List Val} {s : Env} {ws : List Val},
    rounds c p (exec b) vs us s = some ws → (∀ v ∈ vs, Post v) →
      (∀ w ∈ ws, Post w) ∧ ws.length = vs.length ∧ ∀ (i : Nat) r r', (vs.map view)[i]? = some r → (ws.map view)[i]? = some r' → Runs ban c b r r' := by
  induction vs with
  | nil =>
    intro us s ws h ps
    have h' : some ([] : List Val) = some ws := h
    cases h'
    refine ⟨ps, rfl, fun i r r' g g' => ?_⟩
    rw [g] at g'
    cases g'
    exact .stop _ _
  | cons v vs ih =>
    intro us s ws h ps
    cases us with
    | nil =>
      have h' : some (v :: vs) = some ws := h
      cases h'
      refine ⟨ps, rfl, fun i r r' g g' => ?_⟩
      rw [g] at g'
      cases g'
      exact .stop _ _
    | cons u us =>
      obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp (show (declare (hit p [u]) ((c, v) :: s)).bind (fun t => (exec b t).bind fun t =>
        onward (rounds c p (exec b) vs us) (leave (s.length + 1) t)) = some ws from h)
      obtain ⟨t', ht', h₀⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs, hb, rfl⟩ := declare_some ht
      have n := hit_quiet m q hb
      have a : assoc c (bs ++ (c, v) :: s) = some v :=
        (assoc_skip n).trans (show (if c = c then some v else assoc c s) = some v from ite_eq_left rfl)
      obtain ⟨ks, w, e₁, n₁, a₁, p₁, d⟩ := exec_may m ok ht' a (ps v List.mem_cons_self)
      have k₀ : keys ((c, v) :: s) = c :: keys s := rfl
      have e₂ : keys t' = (ks ++ keys bs) ++ (c :: keys s) := by rw [e₁, keys_append, k₀, List.append_assoc]
      obtain ⟨e₃, a₃⟩ := leave_exact (m := s.length + 1) e₂ (List.not_mem_append n₁ n) (by simp [keys])
      have h : onward (rounds c p (exec b) vs us) (leave (s.length + 1) t') = some ws := h₀
      cases hl : leave (s.length + 1) t' with
      | nil =>
        rw [hl] at h
        exact lost h
      | cons x s₁ =>
        obtain ⟨y, w'⟩ := x
        rw [hl] at h e₃ a₃
        have e₄ : y :: keys s₁ = c :: keys s := e₃
        have a₄ : (if y = c then some w' else assoc c s₁) = some w := a₃.trans a₁
        rw [ite_eq_left (List.cons.inj e₄).1] at a₄
        have a₅ : w' = w := Option.some.inj a₄
        obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp (show (rounds c p (exec b) vs us s₁).map (fun ws => w' :: ws) = some ws from h)
        obtain ⟨i₁, i₂, i₃⟩ := ih hz fun x hx => ps x (List.mem_cons_of_mem _ hx)
        refine ⟨?_, congrArg Nat.succ i₂, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with e | hx
          · rw [e, a₅]
            exact p₁
          · exact i₁ x hx
        · intro i r r' g g'
          cases i with
          | zero =>
            have g₁ : some (view v) = some r := g
            have g₂ : some (view w') = some r' := g'
            rw [← Option.some.inj g₁, ← Option.some.inj g₂, a₅]
            exact d
          | succ i => exact i₃ i r r' g g'
end

/-! ## No post is lost, for any text -/

theorem rounds_length {c : String} {p : Rs} {body : Env → Option Env} {vs : List Val} : ∀ {us : List Val} {s : Env} {ws : List Val},
    rounds c p body vs us s = some ws → ws.length = vs.length := by
  induction vs with
  | nil =>
    intro us s ws h
    have h' : some ([] : List Val) = some ws := h
    cases h'
    rfl
  | cons v vs ih =>
    intro us s ws h
    cases us with
    | nil =>
      have h' : some (v :: vs) = some ws := h
      cases h'
      rfl
    | cons u us =>
      obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp (show (declare (hit p [u]) ((c, v) :: s)).bind (fun t => (body t).bind fun t =>
        onward (rounds c p body vs us) (leave (s.length + 1) t)) = some ws from h)
      obtain ⟨t', _, h⟩ := Option.bind_eq_some_iff.mp h
      have h : onward (rounds c p body vs us) (leave (s.length + 1) t') = some ws := h
      cases hl : leave (s.length + 1) t' with
      | nil =>
        rw [hl] at h
        exact lost h
      | cons x s₁ =>
        obtain ⟨y, w⟩ := x
        rw [hl] at h
        obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp (show (rounds c p body vs us s₁).map (fun ws => w :: ws) = some ws from h)
        exact congrArg Nat.succ (ih hz)

theorem runApply_length {f : Rs} {self query fetched : Val} {vs ws : List Val} (h : runApply f self query fetched vs = some ws) : ws.length = vs.length := by
  unfold runApply at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    unfold over at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact rounds_length h
  · exact lost h

theorem applyText_length (f : Rs) (self query fetched : Val) (vs : List Val) : (applyText f self query fetched vs).length = vs.length := by
  unfold applyText
  cases h : runApply f self query fetched vs with
  | none => rfl
  | some ws => exact runApply_length h

/-! ## The whole function -/

/-- An `apply` whose body is one loop. -/
def applyFn (n a q cs : String) (z t₁ t₂ t₃ t₄ r p it b : Rs) : Rs :=
  .fn n (.cons (.param (.var a) t₁) (.cons (.param (.var q) t₂) (.cons (.param (.var cs) t₃) (.cons (.param z t₄) .nil)))) r (.blk (.cons (.forE p it b) .nil))

/-- **What is asked of a text, and `decide` can check it.** It is one loop, `Fields` and `header` read the same name `c` of the post off it, and the pattern of the item and the body are
covered. This speaks about the tree only, and not about what the text does. -/
def Fits (f : Rs) : Prop :=
  ∃ n a q cs z t₁ t₂ t₃ t₄ r p it b c e x, f = applyFn n a q cs z t₁ t₂ t₃ t₄ r p it b ∧
    header cs p it = some (c, e, x) ∧ loopVar cs p it = some c ∧ quiet [c, cs] e = true ∧ covered [c, cs] c b = true

/-- **What a parsed `apply` computes, its text may do**, for any fetched value and any posts. -/
theorem text_may {f : Rs} (h : Fits f) (self query fetched : Val) {vs : List Val} (ps : ∀ v ∈ vs, Post v) :
    (∀ w ∈ applyText f self query fetched vs, Post w) ∧ ApplyMay f (vs.map view) ((applyText f self query fetched vs).map view) := by
  obtain ⟨n, a, q, cs, z, t₁, t₂, t₃, t₄, r, p, it, b, c, e, x, rfl, h1, h2, h3, h4⟩ := h
  cases o : runApply (applyFn n a q cs z t₁ t₂ t₃ t₄ r p it b) self query fetched vs with
  | none =>
    have g : applyText (applyFn n a q cs z t₁ t₂ t₃ t₄ r p it b) self query fetched vs = vs := congrArg (fun x : Option (List Val) => x.getD vs) o
    rw [g]
    show (∀ w ∈ vs, Post w) ∧ RunsAll cs (.blk (.cons (.forE p it b) .nil)) (vs.map view) (vs.map view)
    exact ⟨ps, .stop _ _⟩
  | some ws =>
    have g : applyText (applyFn n a q cs z t₁ t₂ t₃ t₄ r p it b) self query fetched vs = ws := congrArg (fun x : Option (List Val) => x.getD vs) o
    obtain ⟨z', _, k⟩ := Option.bind_eq_some_iff.mp (show (paramName z).bind (fun z => over cs p it (exec b) vs [(z, fetched), (q, query), (a, self)]) = some ws from o)
    have k : over cs p it (exec b) vs [(z', fetched), (q, query), (a, self)] = some ws := k
    unfold over at k
    rw [h1] at k
    obtain ⟨us, _, k⟩ := Option.bind_eq_some_iff.mp (show (items x vs.length [(z', fetched), (q, query), (a, self)]).bind
      (fun us => rounds c e (exec b) vs us [(z', fetched), (q, query), (a, self)]) = some ws from k)
    obtain ⟨i₁, i₂, i₃⟩ := rounds_may (ban := [c, cs]) List.mem_cons_self h3 h4 k ps
    rw [g]
    show (∀ w ∈ ws, Post w) ∧ RunsAll cs (.blk (.cons (.forE p it b) .nil)) (vs.map view) (ws.map view)
    exact ⟨i₁, .blk (.seq (.loop h2 (by simpa using i₂) i₃) (.stop _ _))⟩

end VisibilityWrites
