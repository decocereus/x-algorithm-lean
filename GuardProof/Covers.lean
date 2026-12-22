import GuardProof.LabelSets
import GuardProof.Written

/-!
# What the encoding reaches

Three things about a request are not run from their text: the numbers of the post labels, how labels get
into a `LabelSet`, and `CountryLists::match_viewer`. The theorems about guards and levels hold for every
`World` and every context. Here is why those include what a service can hold, whatever these three are:

* `any_numbering`: every numbering of the named labels without repeats, with every other number a label too,
* `any_labelSet`: every `LabelSet` whose overflow has no repeats and no label that belongs in the words,
* `any_countries`: every answer for the two country fields, as long as a request without a two-letter
  country is on no list and a viewer who is logged out has no account country.
-/
namespace GuardProof
open Visibility
set_option autoImplicit false

/-! ## Numbers of the labels -/

/-- The integers can be renumbered so that exactly those in `S` are left out. -/
theorem skip_codes (S : List Int) (d : S.Nodup) :
    ∃ g : Int → Int, (∀ i j, g i = g j → i = j) ∧ ∀ k, (∃ i, g i = k) ↔ k ∉ S := by
  induction S with
  | nil => exact ⟨id, fun _ _ h => h, fun k => by simp⟩
  | cons s S ih =>
    obtain ⟨m, d⟩ := List.nodup_cons.1 d
    obtain ⟨g, inj, onto⟩ := ih d
    obtain ⟨t, ht⟩ := (onto s).2 m
    refine ⟨fun i => g (if i < t then i else i + 1), fun i j h => ?_, fun k => ?_⟩
    · have := inj _ _ h; split at this <;> split at this <;> omega
    · rw [List.mem_cons, not_or]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨fun h => ?_, (onto _).1 ⟨_, rfl⟩⟩
        have := inj _ _ (h.trans ht.symm); split at this <;> omega
      · rintro ⟨a, b⟩
        obtain ⟨i, rfl⟩ := (onto k).2 b
        have ne : i ≠ t := fun h => a (by rw [h, ht])
        by_cases h : i < t
        · exact ⟨i, by simp only [h, ite_true]⟩
        · exact ⟨i - 1, by simp only [show ¬ i - 1 < t by omega, ite_false]; congr 1; omega⟩

def isOther : Label → Bool | .other _ => true | _ => false
theorem named_mem (l : Label) : isOther l = true ∨ l ∈ namedLabels := by
  cases l <;> first | exact .inl rfl | exact .inr (by decide)
theorem named_not_other : ∀ l ∈ namedLabels, isOther l = false := by decide

/-- For every numbering of the named labels without repeats there is a `World` with it in which every
integer is the number of a label. -/
theorem any_numbering (num : Label → Int) (d : (namedLabels.map num).Nodup) (bare : Bool) :
    ∃ w : World, w.bare = bare ∧ (∀ l ∈ namedLabels, w.code l = num l) ∧ ∀ i, ∃ l, w.code l = i := by
  obtain ⟨g, inj, onto⟩ := skip_codes _ d
  have named : ∀ a ∈ namedLabels, ∀ b ∈ namedLabels, num a = num b → a = b := by
    have go : ∀ ls : List Label, (ls.map num).Nodup → ∀ a ∈ ls, ∀ b ∈ ls, num a = num b → a = b := by
      intro ls; induction ls with
      | nil => intro _ a m; cases m
      | cons x t ih =>
        intro d a ma b mb e
        obtain ⟨nx, d⟩ := List.nodup_cons.1 d
        rcases List.mem_cons.1 ma with ea | ma <;> rcases List.mem_cons.1 mb with eb | mb
        · rw [ea, eb]
        · refine absurd ?_ nx; rw [← ea, e]; exact List.mem_map_of_mem mb
        · refine absurd ?_ nx; rw [← eb, ← e]; exact List.mem_map_of_mem ma
        · exact ih d a ma b mb e
    exact go _ d
  let code : Label → Int := fun l => match l with | .other i => g i | l => num l
  have cn : ∀ l ∈ namedLabels, code l = num l := by
    intro l m; have := named_not_other l m; cases l <;> first | rfl | cases this
  have out (i : Int) : g i ∉ namedLabels.map num := (onto _).1 ⟨i, rfl⟩
  refine ⟨⟨code, fun a b h => ?_, bare⟩, rfl, cn, fun i => ?_⟩
  · rcases named_mem a with oa | ma <;> rcases named_mem b with ob | mb
    · cases a <;> first | cases oa | skip
      cases b <;> first | cases ob | skip
      exact congrArg _ (inj _ _ h)
    · cases a <;> first | cases oa | skip
      rw [cn b mb] at h; exact absurd (h ▸ List.mem_map_of_mem (f := num) mb) (out _)
    · cases b <;> first | cases ob | skip
      rw [cn a ma] at h; exact absurd (h ▸ List.mem_map_of_mem (f := num) ma) (out _)
    · rw [cn a ma, cn b mb] at h; exact named a ma b mb h
  · by_cases m : i ∈ namedLabels.map num
    · obtain ⟨l, n, rfl⟩ := List.mem_map.1 m; exact ⟨l, cn l n⟩
    · obtain ⟨j, rfl⟩ := (onto i).2 m; exact ⟨.other j, rfl⟩

/-! ## Label sets -/

def RawSet.setWord (r : RawSet) (i n : Nat) : RawSet :=
  match i with | 0 => { r with w0 := n } | 1 => { r with w1 := n } | 2 => { r with w2 := n } | _ => { r with w3 := n }

theorem insert_word (r : RawSet) (i j : Nat) (hi : i < 4) (hj : j < 64) :
    r.insert ((64 * i + j : Nat) : Int) = r.setWord i (r.word i ||| 2 ^ j) := by
  have a : (((64 * i + j : Nat) : Int)).toNat / 64 = i := by omega
  have b : (((64 * i + j : Nat) : Int)).toNat % 64 = j := by omega
  unfold RawSet.insert
  rw [ite_eq_left (show 0 ≤ ((64 * i + j : Nat) : Int) ∧ ((64 * i + j : Nat) : Int) < 2 ^ 32 ∧ _ by
    rw [a]; exact ⟨by omega, by omega, hi⟩), a, b]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
theorem insert_words (i : Nat) (hi : i < 4) (js : List Nat) (h : ∀ j ∈ js, j < 64) (r : RawSet) :
    (js.map fun j => ((64 * i + j : Nat) : Int)).foldl RawSet.insert r = r.setWord i (r.word i ||| bitsOf id js) := by
  induction js generalizing r with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, bitsOf, List.foldr_nil, Nat.or_zero]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  | cons j js ih =>
    rw [List.map_cons, List.foldl_cons, insert_word r i j hi (h j (List.mem_cons_self ..)),
      ih (fun k m => h k (List.mem_cons_of_mem _ m))]
    have : bitsOf id (j :: js) = 2 ^ j ||| bitsOf id js := rfl
    rw [this, ← Nat.or_assoc]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
def onesOf (n : Nat) : List Nat := (List.range 64).filter n.testBit
theorem bits_ones {n : Nat} (h : n < 2 ^ 64) : bitsOf id (onesOf n) = n := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_bitsOf, Bool.eq_iff_iff, List.any_eq_true]
  simp only [onesOf, List.mem_filter, List.mem_range, id, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨_, t⟩, rfl⟩; exact t
  · intro t
    refine ⟨i, ⟨?_, t⟩, rfl⟩
    rcases Nat.lt_or_ge i 64 with l | l
    · exact l
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) l))] at t; cases t
theorem insert_overflow (ks : List Int) (r : RawSet) (n : ∀ k ∈ ks, ¬ fits k) (d : (r.overflow ++ ks).Nodup) :
    ks.foldl RawSet.insert r = { r with overflow := r.overflow ++ ks } := by
  induction ks generalizing r with
  | nil => simp
  | cons k ks ih =>
    have nk : ¬ (0 ≤ k ∧ k < 2 ^ 32 ∧ k.toNat / 64 < 4) := n k (List.mem_cons_self ..)
    have out : r.overflow.contains k = false := by
      rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]
      intro m; exact (List.nodup_append.1 d).2.2 k m k (List.mem_cons_self ..) rfl
    have e : r.insert k = { r with overflow := r.overflow ++ [k] } := by
      unfold RawSet.insert; rw [ite_eq_right nk, out]; rfl
    rw [List.foldl_cons, e, ih _ (fun j m => n j (List.mem_cons_of_mem _ m)) (by simpa using d)]
    simp

/-- What `LabelSet::insert` keeps: words of 64 bits, and an overflow without repeats that has only labels
without a place in the words. -/
def RawSet.Kept (r : RawSet) : Prop :=
  (r.w0 < 2 ^ 64 ∧ r.w1 < 2 ^ 64 ∧ r.w2 < 2 ^ 64 ∧ r.w3 < 2 ^ 64) ∧ r.overflow.Nodup ∧ ∀ k ∈ r.overflow, ¬ fits k

/-- Every such `LabelSet` is that of some list of labels, if every number is the number of a label. -/
theorem any_labelSet (w : World) (onto : ∀ i, ∃ l, w.code l = i) (r : RawSet) (h : r.Kept) :
    ∃ ls, w.set ls = r := by
  obtain ⟨⟨h0, h1, h2, h3⟩, d, n⟩ := h
  have pull : ∀ ks : List Int, ∃ ls : List Label, ls.map w.code = ks := by
    intro ks; induction ks with
    | nil => exact ⟨[], rfl⟩
    | cons k ks ih => obtain ⟨ls, rfl⟩ := ih; obtain ⟨l, rfl⟩ := onto k; exact ⟨l :: ls, rfl⟩
  let row (i n : Nat) : List Int := (onesOf n).map fun j => ((64 * i + j : Nat) : Int)
  obtain ⟨ls, e⟩ := pull (row 0 r.w0 ++ row 1 r.w1 ++ row 2 r.w2 ++ row 3 r.w3 ++ r.overflow)
  have small (n : Nat) : ∀ j ∈ onesOf n, j < 64 := fun j m => List.mem_range.1 (List.mem_filter.1 m).1
  refine ⟨ls, ?_⟩
  have : w.set ls = (ls.map w.code).foldl RawSet.insert ⟨0, 0, 0, 0, []⟩ := by rw [World.set, List.foldl_map]
  rw [this, e]
  simp only [List.foldl_append, row]
  rw [insert_words 0 (by decide) _ (small _), insert_words 1 (by decide) _ (small _),
    insert_words 2 (by decide) _ (small _), insert_words 3 (by decide) _ (small _),
    bits_ones h0, bits_ones h1, bits_ones h2, bits_ones h3, insert_overflow _ _ n (by simpa [RawSet.setWord] using d)]
  simp [RawSet.setWord, RawSet.word]

/-! ## Country lists -/

/-- For any two answers `A` and `B` about the country lists there is a request that differs from `f` only in
its lists and its account country, and that has these answers. `Viewer` is encoded without the account
country, so both requests have the same Rust value apart from the two answers. -/
theorem any_countries (f : Facts) (A B : CountryList → Bool)
    (hA : (∃ l, A l = true) → ∃ s, f.country = some s ∧ isCode s = true) (hB : f.viewer = .LoggedOut → B = A) :
    ∃ g : Facts, (∀ w, viewerFeaturesV w g = viewerFeaturesV w f) ∧
      countriesV g = .data "ViewerCountryMatch" "ViewerCountryMatch" [("request", listsV A), ("account_or_request", listsV B)] := by
  let other := if f.country = some "aa" then "bb" else "aa"
  have oc : isCode other = true := by show isCode (if _ then _ else _) = true; split <;> decide
  have ne : f.country ≠ some other := by
    show f.country ≠ some (if _ then _ else _); split
    · next h => rw [h]; decide
    · next h => exact h
  let ls (l : CountryList) : List String := (if A l then f.country.toList else []) ++ (if B l then [other] else [])
  have one (l : CountryList) (s : String) (e : f.country = some s) (b : Bool) (hb : b = true → s ≠ other) (t : List String)
      (ht : t = [] ∨ (t = [other] ∧ b = true)) : ((if A l then f.country.toList else []) ++ t).contains s = A l := by
    rw [e]; rcases ht with rfl | ⟨rfl, hb'⟩
    · cases A l <;> simp
    · have := hb hb'; cases A l <;> simp [this]
  have reqA (lists : CountryList → List String) (hl : ∀ l s, f.country = some s → (lists l).contains s = A l) (l : CountryList) :
      (f.country.any fun c => isCode c && (lists l).contains c) = A l := by
    cases e : f.country with
    | none =>
      cases a : A l with
      | false => rfl
      | true => obtain ⟨s, h, _⟩ := hA ⟨l, a⟩; rw [e] at h; cases h
    | some s =>
      rw [Option.any_some, hl l s e]
      cases a : A l with
      | false => simp
      | true => obtain ⟨s', h, c⟩ := hA ⟨l, a⟩; rw [e] at h; cases h; rw [c]; rfl
  have hl (l : CountryList) (s : String) (e : f.country = some s) : (ls l).contains s = A l := by
    refine one l s e (B l) (fun _ h => ne (by rw [e, h])) _ ?_
    cases B l
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl⟩
  cases v : f.viewer with
  | LoggedOut =>
    refine ⟨{ f with lists := ls }, fun w => rfl, ?_⟩
    have a : (fun l => Facts.listed { f with lists := ls } l f.country) = A := funext fun l => reqA ls hl l
    have b : Facts.accountOrRequest { f with lists := ls } = B := by
      rw [hB v, ← a]; funext l; simp only [Facts.accountOrRequest, v, Viewer.profile]; rfl
    show Val.data _ _ [("request", listsV fun l => Facts.listed { f with lists := ls } l f.country), _] = _
    rw [a, b]
  | LoggedIn i p b' =>
    refine ⟨{ f with lists := ls, viewer := .LoggedIn i { p with accountCountry := some other } b' }, fun w => ?_, ?_⟩
    · unfold viewerFeaturesV; rw [v]; rfl
    · have a : (fun l => Facts.listed { f with lists := ls, viewer := .LoggedIn i { p with accountCountry := some other } b' } l f.country) = A :=
        funext fun l => reqA ls hl l
      have b : Facts.accountOrRequest { f with lists := ls, viewer := .LoggedIn i { p with accountCountry := some other } b' } = B := by
        funext l
        show (isCode other && (ls l).contains other) = B l
        rw [oc, Bool.true_and]
        show ((if A l then f.country.toList else []) ++ (if B l then [other] else [])).contains other = B l
        have no : ¬ other ∈ (if A l then f.country.toList else []) := by
          split
          · intro m; exact ne (by simpa using m)
          · exact List.not_mem_nil
        cases B l <;> simp [no]
      show Val.data _ _ [("request", listsV fun l => Facts.listed { f with lists := ls, viewer := _ } l f.country), _] = _
      rw [a, b]
end GuardProof
