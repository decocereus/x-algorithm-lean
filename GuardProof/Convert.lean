import GuardProof.Encode
import DecisionProof.Round

/-!
# Values of the engine's evaluator as values of this one

`DecisionProof` runs `engine.rs` on the values of `TimelineProof`. `conv` reads such a value as a value of
`GuardProof/Semantics.lean`. It only changes the notation: `X(a)` and `X { f: a }` become `data`.

Two things have no notation there. An `i32` is written `i32(n)` or `-i32(n)`. What the unpublished matcher
says about a value of `NotificationMutedKeywords` is the parameter `k`: the value, whether accounts that
the viewer follows are excluded, and the text.

`conv_rule` and the lemmas before it say that a rule, a condition or a leaf that decodes as one of the
model is read as the Rust value that `GuardProof/Encode.lean` gives it.
-/
namespace GuardProof
open Visibility
open TimelineProof (enumOf plainCtor decodeUser decodePost decodeCond decodeConds decodeRule)

abbrev TVal := TimelineProof.Val
abbrev Matcher := TVal → Bool → String → Bool

variable (w : World) (k : Matcher)

def i32Of (sign : Int) : List Val → Val | [.int n] => .i32 (sign * n) | _ => .tup []
/-- `X(vs)`. -/
def convCtor (n : String) (vs : List Val) : Val :=
  if n = "None" then .opt none
  else if n = "Some" then .opt vs.head?
  else if n = "i32" then i32Of 1 vs
  else if n = "-i32" then i32Of (-1) vs
  else match TimelineProof.assoc n TimelineProof.labels with
    | some l => labelV w l
    | none => .data (enumOf n) n (numbered vs)
mutual
def conv : TVal → Val
  | .nat n => .int n
  | .bool b => .bool b
  | .str s => .str s
  | .list vs => .list (convs vs)
  | .tup vs => .tup (convs vs)
  | .ctor n vs => convCtor w n (convs vs)
  | .struct n fs => if n = "NotificationMutedKeywords" then
      .data n n [("from_anyone", .pred (k (.struct n fs) false)), ("excluding_followed", .pred (k (.struct n fs) true))]
    else .data (enumOf n) n (convFields fs)
  | .map _ | .fut .. => .tup []
def convs : List TVal → List Val
  | [] => []
  | v :: vs => conv v :: convs vs
def convFields : List (String × TVal) → List (String × Val)
  | [] => []
  | (f, v) :: vs => (f, conv v) :: convFields vs
end

/-! ## Leaves -/

/-- Checks a statement for every entry of a table of names. -/
macro "entries " t:ident : tactic => `(tactic|
  (simp only [$t:ident, List.forall_mem_cons]
   repeat' first | exact fun _ m => nomatch m | refine ⟨by krfl, ?_⟩))

theorem conv_label {n : String} {l : Label} (h : TimelineProof.assoc n TimelineProof.labels = some l) :
    conv w k (.ctor n []) = labelV w l := by
  have all : ∀ e ∈ TimelineProof.labels, (n == e.1) = true →
      n ≠ "None" ∧ n ≠ "Some" ∧ n ≠ "i32" ∧ n ≠ "-i32" := by
    intro e m q
    have : TimelineProof.labels.all (fun e => e.1 != "None" && e.1 != "Some" && e.1 != "i32" && e.1 != "-i32") = true := by
      decide +kernel
    have := List.all_eq_true.1 this e m
    simp only [Bool.and_eq_true, bne_iff_ne] at this
    rw [beq_iff_eq.1 q]; exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  obtain ⟨a, b, c, d⟩ := all _ (DecisionProof.assoc_mem h) (by simp)
  simp only [conv, convs, convCtor, a, b, c, d, ite_false, h]
theorem conv_authorLabel {n : String} {l : AuthorLabel} (h : TimelineProof.assoc n TimelineProof.authorLabels = some l) :
    conv w k (.ctor n []) = authorLabelV l := by
  have all : ∀ e ∈ TimelineProof.authorLabels, conv w k (.ctor e.1 []) = authorLabelV e.2 := by entries TimelineProof.authorLabels
  exact all _ (DecisionProof.assoc_mem h)
theorem conv_countryList {n : String} {l : CountryList} (h : TimelineProof.assoc n TimelineProof.countryLists = some l) :
    conv w k (.ctor n []) = countryListV l := by
  have all : ∀ e ∈ TimelineProof.countryLists, conv w k (.ctor e.1 []) = countryListV e.2 := by entries TimelineProof.countryLists
  exact all _ (DecisionProof.assoc_mem h)
theorem conv_ruleSwitch {n : String} {l : RuleSwitch} (h : TimelineProof.assoc n TimelineProof.ruleSwitches = some l) :
    conv w k (.ctor n []) = ruleSwitchV l := by
  have all : ∀ e ∈ TimelineProof.ruleSwitches, conv w k (.ctor e.1 []) = ruleSwitchV e.2 := by entries TimelineProof.ruleSwitches
  exact all _ (DecisionProof.assoc_mem h)
theorem conv_audience {n : String} {a : Audience} (h : TimelineProof.assoc n TimelineProof.audiences = some a) :
    conv w k (.ctor n []) = audienceV a := by
  have all : ∀ e ∈ TimelineProof.audiences, conv w k (.ctor e.1 []) = audienceV e.2 := by entries TimelineProof.audiences
  exact all _ (DecisionProof.assoc_mem h)

theorem plain {α} {t : List (String × α)} {v : TVal} {a : α} (h : plainCtor t v = some a) :
    ∃ n, v = .ctor n [] ∧ TimelineProof.assoc n t = some a := by
  unfold plainCtor at h; split at h
  · exact ⟨_, rfl, h⟩
  · cases h

theorem conv_user {v : TVal} {l : UserLeaf} (h : decodeUser v = some l) : conv w k v = userLeafV l := by
  have all : ∀ e ∈ TimelineProof.userLeaves, conv w k (.ctor e.1 []) = userLeafV e.2 := by entries TimelineProof.userLeaves
  unfold decodeUser at h
  split at h
  · next n a =>
    split at h
    · next e =>
      subst e; obtain ⟨x, p, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨m, rfl, q⟩ := plain p
      have := conv_authorLabel w k q
      rw [conv, convs, convs, this]; krfl
    split at h
    · next e =>
      subst e; obtain ⟨x, p, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨m, rfl, q⟩ := plain p
      have := conv_countryList w k q
      rw [conv, convs, convs, this]; krfl
    split at h
    · next e =>
      subst e; obtain ⟨x, p, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨m, rfl, q⟩ := plain p
      have := conv_ruleSwitch w k q
      rw [conv, convs, convs, this]; krfl
    split at h
    · next e =>
      subst e; split at h
      · cases h; krfl
      · cases h
    · cases h
  · obtain ⟨m, rfl, q⟩ := plain h; exact all _ (DecisionProof.assoc_mem q)
theorem conv_post {v : TVal} {l : PostLeaf} (h : decodePost v = some l) : conv w k v = postLeafV w l := by
  have all : ∀ e ∈ TimelineProof.postLeaves, conv w k (.ctor e.1 []) = postLeafV w e.2 := by entries TimelineProof.postLeaves
  unfold decodePost at h
  split at h
  · next n a =>
    split at h
    · next e =>
      subst e; obtain ⟨x, p, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨m, rfl, q⟩ := plain p
      have := conv_label w k q
      rw [conv, convs, convs, this]; krfl
    split at h
    · next e =>
      subst e; split at h
      · cases h; krfl
      · cases h
    · cases h
  · obtain ⟨m, rfl, q⟩ := plain h; exact all _ (DecisionProof.assoc_mem q)

/-! ## Rules -/

theorem conv_leaf {v : TVal} {l : Leaf} (h : DecisionProof.LeafV v l) : conv w k v = leafV w l := by
  cases h with
  | user h => rw [conv, convs, convs, conv_user w k h]; krfl
  | post h => rw [conv, convs, convs, conv_post w k h]; krfl

mutual
theorem conv_cond : (v : TVal) → {c : Cond} → decodeCond v = some c → ∃ s : SCond, s.cond = c ∧ conv w k v = s.val w
  | .ctor n vs, c, h => by
    cases DecisionProof.condV h with
    | leaf q => exact ⟨.leaf _, rfl, by rw [conv, convs, convs, conv_leaf w k q]; krfl⟩
    | @no v c q =>
      obtain ⟨s, rfl, e⟩ := conv_cond v q
      exact ⟨.no s, rfl, by rw [conv, convs, convs, e]; krfl⟩
    | @named m v c q =>
      obtain ⟨s, rfl, e⟩ := conv_cond v q
      refine ⟨.named m s, rfl, ?_⟩
      rw [conv, convs, convs, conv, convFields, convFields, convFields, conv, e]; krfl
    | @all vs cs q =>
      obtain ⟨s, rfl, e⟩ := conv_conds vs q
      exact ⟨.all s, rfl, by rw [conv, convs, convs, conv, e]; krfl⟩
    | @any vs cs q =>
      obtain ⟨s, rfl, e⟩ := conv_conds vs q
      exact ⟨.any s, rfl, by rw [conv, convs, convs, conv, e]; krfl⟩
  | .nat _, _, h | .bool _, _, h | .str _, _, h | .list _, _, h | .tup _, _, h | .map _, _, h | .struct .., _, h
  | .fut .., _, h => by unfold decodeCond at h; cases h
theorem conv_conds : (vs : List TVal) → {cs : List Cond} → decodeConds vs = some cs →
    ∃ ss : List SCond, SCond.conds ss = cs ∧ convs w k vs = SCond.vals w ss
  | [], _, h => by cases DecisionProof.conds_nil h; exact ⟨[], rfl, rfl⟩
  | v :: vs, _, h => by
    obtain ⟨c, ds, rfl, a, b⟩ := DecisionProof.conds_cons h
    obtain ⟨s, rfl, e⟩ := conv_cond v a
    obtain ⟨ss, rfl, e'⟩ := conv_conds vs b
    exact ⟨s :: ss, rfl, by rw [convs, e, e', SCond.vals]⟩
end

/-- A rule that decodes as `r` is read as a Rust value of `r`. -/
theorem conv_rule {v : TVal} {r : Rule} (h : decodeRule v = some r) : ∃ s : SRule, s.rule = r ∧ conv w k v = s.val w := by
  obtain ⟨i, a, c, x, rfl, -, ha, hc, hx⟩ := DecisionProof.ruleV h
  obtain ⟨s, e, ec⟩ := conv_cond w k c hc
  have ea : conv w k (.ctor a []) = audienceV r.audience := conv_audience w k ha
  obtain ⟨p, ex⟩ : ∃ p, conv w k x = actionV r.action p := by
    generalize r.action = y at hx
    cases DecisionProof.actionV hx with
    | @drop a _ _ => exact ⟨conv w k (.ctor a []), by krfl⟩
    | @blur a _ _ => exact ⟨conv w k (DecisionProof.restrictionVal a), by krfl⟩
  refine ⟨⟨r, conv w k (.ctor i []), s, p, e⟩, rfl, ?_⟩
  have : conv w k (DecisionProof.ruleVal i a c x) = .data "Rule" "Rule" [("id", conv w k (.ctor i [])),
      ("audience", conv w k (.ctor a [])), ("when", conv w k c), ("action", conv w k x)] := by krfl
  rw [this, ea, ec, ex]; rfl
end GuardProof
