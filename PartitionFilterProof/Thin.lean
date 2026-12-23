import PartitionFilterProof.Meaning

/-!
Which texts only leave posts out.

`Code.check` goes through a `Code` once and notes for each variable whether its list is known to be a sublist of the input. `sound` proves that it is right in every world:
**if `Read.thin` holds, each result has some of the posts it got as `kept`, in the same order and unchanged**, or the call panicked or never came back.

Nothing is assumed about the text. `check` gives `none` or no knowledge for a list that something was added to, so it fails for a filter that puts removed posts back.
-/
namespace PartitionFilterProof
variable {C : Type}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Partitions -/

theorem cut_kept (keep : Nat → C → Bool) : ∀ (n : Nat) (xs : List C), (cut keep n xs).1.Sublist xs
  | _, [] => List.Sublist.refl _
  | n, x :: xs => by
    have h := cut_kept keep (n+1) xs
    by_cases k : keep n x = true
    · rw [cut_cons, ite_eq_left k]; exact List.Sublist.cons_cons x h
    · rw [cut_cons, ite_eq_right k]; exact List.Sublist.cons x h
theorem cut_removed (keep : Nat → C → Bool) : ∀ (n : Nat) (xs : List C), (cut keep n xs).2.Sublist xs
  | _, [] => List.Sublist.refl _
  | n, x :: xs => by
    have h := cut_removed keep (n+1) xs
    by_cases k : keep n x = true
    · rw [cut_cons, ite_eq_left k]; exact List.Sublist.cons x h
    · rw [cut_cons, ite_eq_right k]; exact List.Sublist.cons_cons x h

/-! ## What is known -/

/-- `true` says that the list is a sublist of the input. `false` says nothing. -/
inductive Tag
  | unit
  | one (t : Bool)
  | two (t u : Bool)
abbrev Known := List (String × Tag)
/-- `leaves`: every way through ends in a `return` whose `kept` is a sublist. -/
inductive Abs
  | falls (t : Tag) (s : Known)
  | leaves

def Slot.tag (s : Known) : Slot → Option Bool
  | .empty => some true
  | .var x => match get x s with
    | some (.one t) => some t
    | _ => none

/-- What is known after either of two branches. -/
def Tag.meet : Tag → Tag → Option Tag
  | .unit, .unit => some .unit
  | .one a, .one b => some (.one (a && b))
  | .two a b, .two c d => some (.two (a && c) (b && d))
  | _, _ => none
def meets : Known → Known → Option Known
  | [], [] => some []
  | (x, t) :: a, (y, u) :: b => if x = y then match Tag.meet t u, meets a b with
      | some t, some s => some ((x, t) :: s)
      | _, _ => none
    else none
  | _, _ => none
def Abs.meet : Abs → Abs → Option Abs
  | .leaves, r => some r
  | .falls t a, .leaves => some (.falls t a)
  | .falls t a, .falls u b => match Tag.meet t u, meets a b with
    | some t, some s => some (.falls t s)
    | _, _ => none
def Abs.drop (n : Nat) : Abs → Abs
  | .falls t s => .falls t (List.drop n s)
  | .leaves => .leaves

/-- **The analysis.** `none` if a text has no meaning or gives back something that is not known to be a sublist. -/
def Code.check : Code → Known → Option Abs
  | .unit, s => some (.falls .unit s)
  | .skip _, s => some (.falls .unit s)
  | .split x _, s => match get x s with
    | some (.one t) => some (.falls (.two t t) s)
    | _ => none
  | .pair a b, s => match Slot.tag s a, Slot.tag s b with
    | some t, some u => some (.falls (.two t u) s)
    | _, _ => none
  | .held x, s => match get x s with
    | some t => some (.falls t s)
    | none => none
  | .ret c, s => match Code.check c s with
    | some (.falls (.two true _) _) => some .leaves
    | some .leaves => some .leaves
    | _ => none
  | .seq a k, s => match Code.check a s with
    | some (.falls _ s) => Code.check k s
    | some .leaves => some .leaves
    | none => none
  | .letTwo x y e k, s => match Code.check e s with
    | some (.falls (.two t u) s) => (Code.check k ((y, .one u) :: (x, .one t) :: s)).map (Abs.drop 2)
    | some .leaves => some .leaves
    | _ => none
  | .letOne x e k, s => match Code.check e s with
    | some (.falls t s) => (Code.check k ((x, t) :: s)).map (Abs.drop 1)
    | some .leaves => some .leaves
    | none => none
  | .set x y, s => match get x s, Slot.tag s y with
    | some (.one _), some t => some (.falls .unit (put x (.one t) s))
    | _, _ => none
  | .extend x y, s => match get x s, Slot.tag s y with
    | some (.one _), some _ => some (.falls .unit (put x (.one false) s))
    | _, _ => none
  | .ite _ t e, s => match Code.check t s, Code.check e s with
    | some a, some b => Abs.meet a b
    | _, _ => none

/-- **The text only leaves posts out**, as far as `check` can tell. -/
def Read.thin (r : Read) : Bool := match Code.check r.body [(r.input, .one true)] with
  | some (.falls (.two true _) _) => true
  | some .leaves => true
  | _ => false

/-! ## Its equations -/

theorem meets_cons (x y : String) (t u : Tag) (a b : Known) : meets ((x, t) :: a) ((y, u) :: b) = if x = y then (match Tag.meet t u, meets a b with
      | some t, some s => some ((x, t) :: s)
      | _, _ => none) else none := rfl
theorem meet_falls (t u : Tag) (a b : Known) : Abs.meet (.falls t a) (.falls u b) = match Tag.meet t u, meets a b with
    | some t, some s => some (.falls t s)
    | _, _ => none := rfl

section
variable (s : Known)
theorem tag_var (x : String) : Slot.tag s (.var x) = match get x s with
    | some (.one t) => some t
    | _ => none := rfl
theorem check_split (x : String) (p : List Bridge.Tok) : Code.check (.split x p) s = match get x s with
    | some (.one t) => some (.falls (.two t t) s)
    | _ => none := rfl
theorem check_pair (a b : Slot) : Code.check (.pair a b) s = match Slot.tag s a, Slot.tag s b with
    | some t, some u => some (.falls (.two t u) s)
    | _, _ => none := rfl
theorem check_held (x : String) : Code.check (.held x) s = match get x s with
    | some t => some (.falls t s)
    | none => none := rfl
theorem check_ret (c : Code) : Code.check (.ret c) s = match Code.check c s with
    | some (.falls (.two true _) _) => some .leaves
    | some .leaves => some .leaves
    | _ => none := rfl
theorem check_seq (a k : Code) : Code.check (.seq a k) s = match Code.check a s with
    | some (.falls _ s) => Code.check k s
    | some .leaves => some .leaves
    | none => none := rfl
theorem check_letTwo (x y : String) (e k : Code) : Code.check (.letTwo x y e k) s = match Code.check e s with
    | some (.falls (.two t u) s) => (Code.check k ((y, .one u) :: (x, .one t) :: s)).map (Abs.drop 2)
    | some .leaves => some .leaves
    | _ => none := rfl
theorem check_letOne (x : String) (e k : Code) : Code.check (.letOne x e k) s = match Code.check e s with
    | some (.falls t s) => (Code.check k ((x, t) :: s)).map (Abs.drop 1)
    | some .leaves => some .leaves
    | none => none := rfl
theorem check_set (x : String) (y : Slot) : Code.check (.set x y) s = match get x s, Slot.tag s y with
    | some (.one _), some t => some (.falls .unit (put x (.one t) s))
    | _, _ => none := rfl
theorem check_extend (x : String) (y : Slot) : Code.check (.extend x y) s = match get x s, Slot.tag s y with
    | some (.one _), some _ => some (.falls .unit (put x (.one false) s))
    | _, _ => none := rfl
theorem check_ite (c : List Bridge.Tok) (t e : Code) : Code.check (.ite c t e) s = match Code.check t s, Code.check e s with
    | some a, some b => Abs.meet a b
    | _, _ => none := rfl
end
theorem thin_eq (r : Read) : r.thin = match Code.check r.body [(r.input, .one true)] with
    | some (.falls (.two true _) _) => true
    | some .leaves => true
    | _ => false := rfl

/-! ## What the notes mean -/

def Tag.Has (cs : List C) : Tag → Held C → Prop
  | .unit, .unit => True
  | .one t, .one xs => t = true → xs.Sublist cs
  | .two t u, .two xs ys => (t = true → xs.Sublist cs) ∧ (u = true → ys.Sublist cs)
  | _, _ => False
def Fits (cs : List C) : Known → Store C → Prop
  | [], [] => True
  | (x, t) :: a, (y, v) :: s => x = y ∧ Tag.Has cs t v ∧ Fits cs a s
  | _, _ => False
/-- An outcome is as noted. A `return` always has a sublist as `kept`, and `wrong` does not happen. -/
def Good (cs : List C) (r : Abs) : Out C → Prop
  | .ok v s => match r with
    | .falls t a => Tag.Has cs t v ∧ Fits cs a s
    | .leaves => False
  | .ret v => ∃ xs ys, v = Held.two xs ys ∧ xs.Sublist cs
  | .panic => True
  | .never => True
  | .wrong => False

theorem no {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) : P := by cases h
theorem both {a b : Bool} (e : (a && b) = true) : a = true ∧ b = true := by simpa using e

section
variable {cs : List C}

theorem get_fits {x : String} : ∀ (a : Known) (s : Store C) (t : Tag), Fits cs a s → get x a = some t → ∃ v, get x s = some v ∧ Tag.Has cs t v
  | [], _, _, _, h => no h
  | (_, _) :: _, [], _, f, _ => False.elim f
  | (y, u) :: a, (z, v) :: s, t, f, h => by
    have f : y = z ∧ Tag.Has cs u v ∧ Fits cs a s := f
    by_cases n : y = x
    · rw [get_cons, ite_eq_left n] at h
      cases h
      exact ⟨v, by rw [get_cons, ite_eq_left (f.1.symm.trans n)], f.2.1⟩
    · rw [get_cons, ite_eq_right n] at h
      obtain ⟨v', g, k⟩ := get_fits a s t f.2.2 h
      exact ⟨v', by rw [get_cons, ite_eq_right fun m => n (f.1.trans m)]; exact g, k⟩

theorem put_fits {x : String} {t : Tag} {v : Held C} (h : Tag.Has cs t v) : ∀ (a : Known) (s : Store C), Fits cs a s → Fits cs (put x t a) (put x v s)
  | [], [], _ => True.intro
  | [], (_, _) :: _, f => False.elim f
  | (_, _) :: _, [], f => False.elim f
  | (y, u) :: a, (z, w) :: s, f => by
    have f : y = z ∧ Tag.Has cs u w ∧ Fits cs a s := f
    by_cases n : y = x
    · rw [put_cons, put_cons, ite_eq_left n, ite_eq_left (f.1.symm.trans n)]
      exact show y = z ∧ Tag.Has cs t v ∧ Fits cs a s from ⟨f.1, h, f.2.2⟩
    · rw [put_cons, put_cons, ite_eq_right n, ite_eq_right fun m => n (f.1.trans m)]
      exact show y = z ∧ Tag.Has cs u w ∧ Fits cs (put x t a) (put x v s) from ⟨f.1, f.2.1, put_fits h a s f.2.2⟩

theorem drop_fits : ∀ (n : Nat) (a : Known) (s : Store C), Fits cs a s → Fits cs (List.drop n a) (List.drop n s)
  | 0, _, _, f => f
  | _+1, [], [], _ => True.intro
  | _+1, [], (_, _) :: _, f => False.elim f
  | _+1, (_, _) :: _, [], f => False.elim f
  | n+1, (x, t) :: a, (y, v) :: s, f => by
    have f : x = y ∧ Tag.Has cs t v ∧ Fits cs a s := f
    exact drop_fits n a s f.2.2

theorem look_fits {a : Known} {s : Store C} (f : Fits cs a s) : ∀ (y : Slot) (t : Bool), Slot.tag a y = some t → ∃ xs, Slot.look s y = some xs ∧ (t = true → xs.Sublist cs)
  | .empty, _, _ => ⟨[], rfl, fun _ => List.nil_sublist _⟩
  | .var x, t, h => by
    cases g : get x a with
    | none => rw [tag_var, g] at h; exact no h
    | some u =>
      obtain ⟨v, gv, i⟩ := get_fits a s u f g
      cases u with
      | unit => rw [tag_var, g] at h; exact no h
      | two _ _ => rw [tag_var, g] at h; exact no h
      | one t' =>
        rw [tag_var, g] at h
        have h : some t' = some t := h
        have h : t' = t := Option.some.inj h
        subst h
        cases v with
        | unit => exact False.elim i
        | two _ _ => exact False.elim i
        | one xs =>
          have l := congrArg (fun o : Option (Held C) => match o with | some (.one xs) => some xs | _ => none) gv
          exact ⟨xs, l, i⟩

theorem meet_has : ∀ (t u m : Tag) (v : Held C), Tag.meet t u = some m → (Tag.Has cs t v → Tag.Has cs m v) ∧ (Tag.Has cs u v → Tag.Has cs m v)
  | .unit, .unit, m, _, h => by
    have h : some Tag.unit = some m := h
    cases h
    exact ⟨id, id⟩
  | .one a, .one b, m, v, h => by
    have h : some (Tag.one (a && b)) = some m := h
    cases h
    cases v with
    | unit => exact ⟨False.elim, False.elim⟩
    | two _ _ => exact ⟨False.elim, False.elim⟩
    | one xs =>
      exact show ((a = true → xs.Sublist cs) → (a && b) = true → xs.Sublist cs) ∧ ((b = true → xs.Sublist cs) → (a && b) = true → xs.Sublist cs) from
        ⟨fun k e => k (both e).1, fun k e => k (both e).2⟩
  | .two a b, .two c d, m, v, h => by
    have h : some (Tag.two (a && c) (b && d)) = some m := h
    cases h
    cases v with
    | unit => exact ⟨False.elim, False.elim⟩
    | one _ => exact ⟨False.elim, False.elim⟩
    | two xs ys =>
      exact show ((a = true → xs.Sublist cs) ∧ (b = true → ys.Sublist cs) → ((a && c) = true → xs.Sublist cs) ∧ ((b && d) = true → ys.Sublist cs)) ∧
          ((c = true → xs.Sublist cs) ∧ (d = true → ys.Sublist cs) → ((a && c) = true → xs.Sublist cs) ∧ ((b && d) = true → ys.Sublist cs)) from
        ⟨fun k => ⟨fun e => k.1 (both e).1, fun e => k.2 (both e).1⟩, fun k => ⟨fun e => k.1 (both e).2, fun e => k.2 (both e).2⟩⟩
  | .unit, .one _, _, _, h => no h
  | .unit, .two _ _, _, _, h => no h
  | .one _, .unit, _, _, h => no h
  | .one _, .two _ _, _, _, h => no h
  | .two _ _, .unit, _, _, h => no h
  | .two _ _, .one _, _, _, h => no h

theorem meets_fits : ∀ (a b m : Known) (s : Store C), meets a b = some m → (Fits cs a s → Fits cs m s) ∧ (Fits cs b s → Fits cs m s)
  | [], [], m, _, h => by
    have h : some [] = some m := h
    cases h
    exact ⟨id, id⟩
  | [], (_, _) :: _, _, _, h => no h
  | (_, _) :: _, [], _, _, h => no h
  | (x, t) :: a, (y, u) :: b, m, s, h => by
    by_cases e : x = y
    · cases ht : Tag.meet t u with
      | none => rw [meets_cons, ite_eq_left e, ht] at h; exact no h
      | some t' => cases hm : meets a b with
        | none => rw [meets_cons, ite_eq_left e, ht, hm] at h; exact no h
        | some m' =>
          rw [meets_cons, ite_eq_left e, ht, hm] at h
          have h : some ((x, t') :: m') = some m := h
          cases h
          cases s with
          | nil => exact ⟨False.elim, False.elim⟩
          | cons p s =>
            obtain ⟨z, v⟩ := p
            have i := meet_has (cs := cs) t u t' v ht
            have j := meets_fits a b m' s hm
            constructor
            · intro f
              have f : x = z ∧ Tag.Has cs t v ∧ Fits cs a s := f
              exact show x = z ∧ Tag.Has cs t' v ∧ Fits cs m' s from ⟨f.1, i.1 f.2.1, j.1 f.2.2⟩
            · intro f
              have f : y = z ∧ Tag.Has cs u v ∧ Fits cs b s := f
              exact show x = z ∧ Tag.Has cs t' v ∧ Fits cs m' s from ⟨e.trans f.1, i.2 f.2.1, j.2 f.2.2⟩
    · rw [meets_cons, ite_eq_right e] at h
      exact no h

theorem good_leaves {r : Abs} {o : Out C} (g : Good cs .leaves o) : Good cs r o := by
  cases o with
  | ok _ _ => exact False.elim g
  | ret _ => exact g
  | panic => exact True.intro
  | never => exact True.intro
  | wrong => exact False.elim g

theorem good_meet : ∀ (a b r : Abs) (o : Out C), Abs.meet a b = some r → (Good cs a o → Good cs r o) ∧ (Good cs b o → Good cs r o)
  | .leaves, b, r, _, h => by
    have h : some b = some r := h
    cases h
    exact ⟨good_leaves, id⟩
  | .falls t a, .leaves, r, _, h => by
    have h : some (Abs.falls t a) = some r := h
    cases h
    exact ⟨id, good_leaves⟩
  | .falls t a, .falls u b, r, o, h => by
    cases ht : Tag.meet t u with
    | none => rw [meet_falls, ht] at h; exact no h
    | some t' => cases hm : meets a b with
      | none => rw [meet_falls, ht, hm] at h; exact no h
      | some m' =>
        rw [meet_falls, ht, hm] at h
        have h : some (Abs.falls t' m') = some r := h
        cases h
        cases o with
        | ok v s =>
          have i := meet_has (cs := cs) t u t' v ht
          have j := meets_fits (cs := cs) a b m' s hm
          constructor
          · intro g
            have g : Tag.Has cs t v ∧ Fits cs a s := g
            exact show Tag.Has cs t' v ∧ Fits cs m' s from ⟨i.1 g.1, j.1 g.2⟩
          · intro g
            have g : Tag.Has cs u v ∧ Fits cs b s := g
            exact show Tag.Has cs t' v ∧ Fits cs m' s from ⟨i.2 g.1, j.2 g.2⟩
        | ret _ => exact ⟨id, id⟩
        | panic => exact ⟨id, id⟩
        | never => exact ⟨id, id⟩
        | wrong => exact ⟨id, id⟩

theorem good_drop (n : Nat) {r : Abs} {o : Out C} (g : Good cs r o) : Good cs (Abs.drop n r) (Out.drop n o) := by
  cases o with
  | ok v s => cases r with
    | leaves => exact False.elim g
    | falls t a =>
      have g : Tag.Has cs t v ∧ Fits cs a s := g
      exact show Tag.Has cs t v ∧ Fits cs (List.drop n a) (List.drop n s) from ⟨g.1, drop_fits n a s g.2⟩
  | ret _ => exact g
  | panic => exact True.intro
  | never => exact True.intro
  | wrong => exact False.elim g

theorem good_after (A : Answers C) {r : Abs} {o : Out C} (g : Good cs r o) : Good cs r (Answers.after A o) := by
  obtain ⟨t, k, stop⟩ := A
  cases stop with
  | none => exact g
  | some b => cases b with
    | true => exact True.intro
    | false => exact True.intro

/-! ## The analysis is right -/

/-- **For every world.** -/
theorem sound : ∀ (c : Code) (w : World C) (a : Known) (s : Store C) (r : Abs), Fits cs a s → Code.check c a = some r → Good cs r (Code.exec c w s)
  | .unit, _, a, s, r, f, h => by
    have h : some (Abs.falls .unit a) = some r := h
    cases h
    exact show True ∧ Fits cs a s from ⟨True.intro, f⟩
  | .skip _, w, a, s, r, f, h => by
    have h : some (Abs.falls .unit a) = some r := h
    cases h
    show Good cs (.falls .unit a) (Answers.after (w []) (.ok .unit s))
    exact good_after _ (show True ∧ Fits cs a s from ⟨True.intro, f⟩)
  | .split x p, w, a, s, r, f, h => by
    cases g : get x a with
    | none => rw [check_split, g] at h; exact no h
    | some t =>
      obtain ⟨v, gv, i⟩ := get_fits a s t f g
      cases t with
      | unit => rw [check_split, g] at h; exact no h
      | two _ _ => rw [check_split, g] at h; exact no h
      | one t =>
        rw [check_split, g] at h
        have h : some (Abs.falls (.two t t) a) = some r := h
        cases h
        cases v with
        | unit => exact False.elim i
        | two _ _ => exact False.elim i
        | one xs =>
          have i : t = true → xs.Sublist cs := i
          rw [exec_split, gv]
          show Good cs (.falls (.two t t) a) (Answers.after (w []) (.ok (.two (cut (w []).keep 0 xs).1 (cut (w []).keep 0 xs).2) s))
          exact good_after _ (show ((t = true → (cut (w []).keep 0 xs).1.Sublist cs) ∧ (t = true → (cut (w []).keep 0 xs).2.Sublist cs)) ∧ Fits cs a s from
            ⟨⟨fun e => (cut_kept _ 0 xs).trans (i e), fun e => (cut_removed _ 0 xs).trans (i e)⟩, f⟩)
  | .pair x y, w, a, s, r, f, h => by
    cases p : Slot.tag a x with
    | none => rw [check_pair, p] at h; exact no h
    | some t => cases q : Slot.tag a y with
      | none => rw [check_pair, p, q] at h; exact no h
      | some u =>
        rw [check_pair, p, q] at h
        have h : some (Abs.falls (.two t u) a) = some r := h
        cases h
        obtain ⟨xs, lx, ix⟩ := look_fits f x t p
        obtain ⟨ys, ly, iy⟩ := look_fits f y u q
        rw [exec_pair, lx, ly]
        exact show ((t = true → xs.Sublist cs) ∧ (u = true → ys.Sublist cs)) ∧ Fits cs a s from ⟨⟨ix, iy⟩, f⟩
  | .held x, w, a, s, r, f, h => by
    cases g : get x a with
    | none => rw [check_held, g] at h; exact no h
    | some t =>
      rw [check_held, g] at h
      have h : some (Abs.falls t a) = some r := h
      cases h
      obtain ⟨v, gv, i⟩ := get_fits a s t f g
      rw [exec_held, gv]
      exact show Tag.Has cs t v ∧ Fits cs a s from ⟨i, f⟩
  | .ret c, w, a, s, r, f, h => by
    cases g : Code.check c a with
    | none => rw [check_ret, g] at h; exact no h
    | some r' =>
      have k := sound c (w.sub 0) a s r' f g
      -- What the inner expression gives is a pair with a sublist, or it has returned already.
      have pair : ∀ v s', Good cs r' (.ok v s') → ∃ xs ys, v = Held.two xs ys ∧ xs.Sublist cs := by
        intro v s' k
        cases r' with
        | leaves => exact False.elim k
        | falls t b =>
          have k : Tag.Has cs t v ∧ Fits cs b s' := k
          cases t with
          | unit => rw [check_ret, g] at h; exact no h
          | one _ => rw [check_ret, g] at h; exact no h
          | two t u => cases t with
            | false => rw [check_ret, g] at h; exact no h
            | true => cases v with
              | unit => exact False.elim k.1
              | one _ => exact False.elim k.1
              | two xs ys =>
                have i : (true = true → xs.Sublist cs) ∧ (u = true → ys.Sublist cs) := k.1
                exact ⟨xs, ys, rfl, i.1 rfl⟩
      rw [exec_ret]
      cases e : Code.exec c (w.sub 0) s with
      | ok v s' => rw [e] at k; exact pair v s' k
      | ret v => rw [e] at k; exact k
      | panic => exact True.intro
      | never => exact True.intro
      | wrong => rw [e] at k; exact False.elim k
  | .seq p k, w, a, s, r, f, h => by
    cases g : Code.check p a with
    | none => rw [check_seq, g] at h; exact no h
    | some r' =>
      have i := sound p (w.sub 0) a s r' f g
      rw [exec_seq]
      cases e : Code.exec p (w.sub 0) s with
      | ok v s' =>
        rw [e] at i
        cases r' with
        | leaves => exact False.elim i
        | falls t b =>
          have i : Tag.Has cs t v ∧ Fits cs b s' := i
          rw [check_seq, g] at h
          have h : Code.check k b = some r := h
          exact sound k (w.sub 1) b s' r i.2 h
      | ret v => rw [e] at i; exact i
      | panic => exact True.intro
      | never => exact True.intro
      | wrong => rw [e] at i; exact False.elim i
  | .letTwo x y e k, w, a, s, r, f, h => by
    cases g : Code.check e a with
    | none => rw [check_letTwo, g] at h; exact no h
    | some r' =>
      have i := sound e (w.sub 0) a s r' f g
      rw [exec_letTwo]
      cases o : Code.exec e (w.sub 0) s with
      | ok v s' =>
        rw [o] at i
        cases r' with
        | leaves => exact False.elim i
        | falls t b =>
          have i : Tag.Has cs t v ∧ Fits cs b s' := i
          cases t with
          | unit => rw [check_letTwo, g] at h; exact no h
          | one _ => rw [check_letTwo, g] at h; exact no h
          | two t u =>
            rw [check_letTwo, g] at h
            have h : (Code.check k ((y, .one u) :: (x, .one t) :: b)).map (Abs.drop 2) = some r := h
            cases v with
            | unit => exact False.elim i.1
            | one _ => exact False.elim i.1
            | two xs ys =>
              have i₁ : (t = true → xs.Sublist cs) ∧ (u = true → ys.Sublist cs) := i.1
              cases q : Code.check k ((y, .one u) :: (x, .one t) :: b) with
              | none => rw [q] at h; exact no h
              | some r'' =>
                rw [q] at h
                have h : some (Abs.drop 2 r'') = some r := h
                cases h
                have n : Fits cs ((y, .one u) :: (x, .one t) :: b) ((y, .one ys) :: (x, .one xs) :: s') :=
                  show y = y ∧ (u = true → ys.Sublist cs) ∧ x = x ∧ (t = true → xs.Sublist cs) ∧ Fits cs b s' from ⟨rfl, i₁.2, rfl, i₁.1, i.2⟩
                exact good_drop 2 (sound k (w.sub 1) _ _ r'' n q)
      | ret v => rw [o] at i; exact i
      | panic => exact True.intro
      | never => exact True.intro
      | wrong => rw [o] at i; exact False.elim i
  | .letOne x e k, w, a, s, r, f, h => by
    cases g : Code.check e a with
    | none => rw [check_letOne, g] at h; exact no h
    | some r' =>
      have i := sound e (w.sub 0) a s r' f g
      rw [exec_letOne]
      cases o : Code.exec e (w.sub 0) s with
      | ok v s' =>
        rw [o] at i
        cases r' with
        | leaves => exact False.elim i
        | falls t b =>
          have i : Tag.Has cs t v ∧ Fits cs b s' := i
          rw [check_letOne, g] at h
          have h : (Code.check k ((x, t) :: b)).map (Abs.drop 1) = some r := h
          cases q : Code.check k ((x, t) :: b) with
          | none => rw [q] at h; exact no h
          | some r'' =>
            rw [q] at h
            have h : some (Abs.drop 1 r'') = some r := h
            cases h
            have n : Fits cs ((x, t) :: b) ((x, v) :: s') := show x = x ∧ Tag.Has cs t v ∧ Fits cs b s' from ⟨rfl, i.1, i.2⟩
            exact good_drop 1 (sound k (w.sub 1) _ _ r'' n q)
      | ret v => rw [o] at i; exact i
      | panic => exact True.intro
      | never => exact True.intro
      | wrong => rw [o] at i; exact False.elim i
  | .set x y, w, a, s, r, f, h => by
    cases g : get x a with
    | none => rw [check_set, g] at h; exact no h
    | some t =>
      obtain ⟨v, gv, i⟩ := get_fits a s t f g
      cases t with
      | unit => rw [check_set, g] at h; exact no h
      | two _ _ => rw [check_set, g] at h; exact no h
      | one t => cases q : Slot.tag a y with
        | none => rw [check_set, g, q] at h; exact no h
        | some u =>
          rw [check_set, g, q] at h
          have h : some (Abs.falls .unit (put x (.one u) a)) = some r := h
          cases h
          obtain ⟨ys, ly, iy⟩ := look_fits f y u q
          cases v with
          | unit => exact False.elim i
          | two _ _ => exact False.elim i
          | one xs =>
            rw [exec_set, gv, ly]
            have n : Tag.Has cs (.one u) (.one ys) := iy
            exact show True ∧ Fits cs (put x (.one u) a) (put x (.one ys) s) from ⟨True.intro, put_fits n a s f⟩
  | .extend x y, w, a, s, r, f, h => by
    cases g : get x a with
    | none => rw [check_extend, g] at h; exact no h
    | some t =>
      obtain ⟨v, gv, i⟩ := get_fits a s t f g
      cases t with
      | unit => rw [check_extend, g] at h; exact no h
      | two _ _ => rw [check_extend, g] at h; exact no h
      | one t => cases q : Slot.tag a y with
        | none => rw [check_extend, g, q] at h; exact no h
        | some u =>
          rw [check_extend, g, q] at h
          have h : some (Abs.falls .unit (put x (.one false) a)) = some r := h
          cases h
          obtain ⟨ys, ly, -⟩ := look_fits f y u q
          cases v with
          | unit => exact False.elim i
          | two _ _ => exact False.elim i
          | one xs =>
            rw [exec_extend, gv, ly]
            have n : Tag.Has cs (.one false) (.one (xs ++ ys)) := show false = true → (xs ++ ys).Sublist cs from fun e => by cases e
            exact show True ∧ Fits cs (put x (.one false) a) (put x (.one (xs ++ ys)) s) from ⟨True.intro, put_fits n a s f⟩
  | .ite c t e, w, a, s, r, f, h => by
    cases p : Code.check t a with
    | none => rw [check_ite, p] at h; exact no h
    | some r₁ => cases q : Code.check e a with
      | none => rw [check_ite, p, q] at h; exact no h
      | some r₂ =>
        rw [check_ite, p, q] at h
        have h : Abs.meet r₁ r₂ = some r := h
        rw [exec_ite]
        refine good_after _ ?_
        by_cases b : (w []).test = true
        · rw [ite_eq_left b]; exact (good_meet r₁ r₂ r _ h).1 (sound t (w.sub 0) a s r₁ f p)
        · rw [ite_eq_right b]; exact (good_meet r₁ r₂ r _ h).2 (sound e (w.sub 1) a s r₂ f q)
end

/-- **What a call of a thin filter gives**: a result whose `kept` is a sublist of the input, a panic, or nothing. It is never `wrong`. -/
theorem thin_result {r : Read} (h : r.thin = true) (w : World C) (cs : List C) :
    (∃ out, (r.exec w cs).lists = some out ∧ out.1.Sublist cs) ∨ r.exec w cs = .panic ∨ r.exec w cs = .never := by
  have start : Fits cs [(r.input, Tag.one true)] [(r.input, Held.one cs)] :=
    show r.input = r.input ∧ (true = true → cs.Sublist cs) ∧ True from ⟨rfl, fun _ => List.Sublist.refl cs, True.intro⟩
  cases e : Code.check r.body [(r.input, Tag.one true)] with
  | none => rw [thin_eq, e] at h; exact absurd (show false = true from h) Bool.false_ne_true
  | some a =>
    have g : Good cs a (r.exec w cs) := sound r.body w _ _ a start e
    cases o : r.exec w cs with
    | ok v s =>
      rw [o] at g
      cases a with
      | leaves => exact False.elim g
      | falls t b =>
        have g : Tag.Has cs t v ∧ Fits cs b s := g
        cases t with
        | unit => rw [thin_eq, e] at h; exact absurd (show false = true from h) Bool.false_ne_true
        | one _ => rw [thin_eq, e] at h; exact absurd (show false = true from h) Bool.false_ne_true
        | two t u => cases t with
          | false => rw [thin_eq, e] at h; exact absurd (show false = true from h) Bool.false_ne_true
          | true => cases v with
            | unit => exact False.elim g.1
            | one _ => exact False.elim g.1
            | two xs ys =>
              have i : (true = true → xs.Sublist cs) ∧ (u = true → ys.Sublist cs) := g.1
              exact .inl ⟨(xs, ys), rfl, i.1 rfl⟩
    | ret v =>
      rw [o] at g
      have g : ∃ xs ys, v = Held.two xs ys ∧ xs.Sublist cs := g
      obtain ⟨xs, ys, rfl, k⟩ := g
      exact .inl ⟨(xs, ys), rfl, k⟩
    | panic => exact .inr (.inl rfl)
    | never => exact .inr (.inr rfl)
    | wrong => rw [o] at g; exact False.elim g

/-- **The kept posts are a sublist.** -/
theorem keeps_sublist {r : Read} (h : r.thin = true) (w : World C) {cs : List C} {out : List C × List C} (e : (r.exec w cs).lists = some out) : out.1.Sublist cs := by
  rcases thin_result h w cs with ⟨out', e', k⟩ | p | p
  · rw [e'] at e; cases e; exact k
  · rw [p] at e; exact no e
  · rw [p] at e; exact no e
end PartitionFilterProof
