import DecisionEngine
import GuardProof.Bits
import GuardProof.Contexts
import GuardProof.Covers
import GuardProof.Patterns
import GuardProof.Registration
import GuardProof.Requests
import GuardProof.Written
import TimelineProof.Levels

/-!
Visibility rules are compiled to guards at startup, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122. A guard is two 64-bit words, up to two labels and an `exact`
bit. The engine skips a rule whose guard rejects the post, and never looks at the rule itself.

Can a guard reject a post that its rule should act on? No: `never_rejects`. This is about the published
Rust of `compiled.rs`, `observed.rs`, `predicates.rs` and what they call. The kernel checks the parse of
every function, and each is run in full, down to the bits. `post_pass` and `author_pass` say it for
the two passes over a post, with the masks and failures that each of them uses, and
`timeline_home` and `timeline_home_recommendations` for the rules that the published lists give those levels.

`DecisionEngine.lean` runs the loop that uses the guards, `fold_from` in `engine.rs`, and assumes things
about guards and conditions. `agrees` proves all of them for the text embedded here, and `timelines_linked`
is the result for both levels. `recommendations_drop_home_drops` says it from start-up to the verdict and
assumes nothing about start-up, and `served_recommendations_drop_home_drops` that X's start-up gets there. See notes/VisibilityGuards.md.
-/
namespace VisibilityGuards
open Visibility GuardProof
set_option autoImplicit false

/-- `f(vs)` returns `v`, for every large enough bound on the depth of calls. -/
abbrev Returns (f : String) (vs : List Val) (v : Val) : Prop := Runs f vs v

/-- A call has at most one result. -/
theorem returns_unique {f : String} {vs : List Val} {v v' : Val} (h : Returns f vs v) (h' : Returns f vs v') :
    v = v' := by
  obtain ⟨k, h⟩ := h; obtain ⟨k', h'⟩ := h'
  have a := h k'; have b := h' k
  rw [Nat.add_comm] at a; rw [a] at b; exact Option.some.inj b

variable (w : World)

/-- What the engine computes for one rule and one context, with every part of it a result of the Rust:
the masks and the guard, both words of facts, the label test and the full evaluation of the rule.
`used₁` and `used₂` are the masks that `request_facts` and `candidate_facts` are called with. -/
structure Computed (r : SRule) (c : Ctx) (used₁ used₂ : Nat) where
  mask : Nat
  expected : Nat
  guard : Val
  request : Nat
  candidate : Nat
  rejects : Bool
  truth : Truth
  compile : Returns "RuleGuard::compile" [r.val w] (.tup [.tup [.int mask, .int expected], guard])
  request_facts : Returns "request_facts" [viewerFeaturesV w c.facts, countriesV c.facts, .int used₁] (.int request)
  candidate_facts : Returns "candidate_facts" [optV .int c.facts.viewer.id, authorV c.author, edgesV c.edges,
    optV (postV w) c.post, placementV c.placement, .int used₂] (.int candidate)
  rejects_labels : Returns "RuleGuard::rejects_labels" [guard, authorV c.author, optV (postV w) c.post] (.bool rejects)
  evaluate_rule : Returns "evaluate_rule" [r.val w, ctxV w c] (truthV truth)

variable {w} {r : SRule} {c : Ctx} {used₁ used₂ : Nat}

/-- A field of a struct. -/
def field (f : String) : Val → Option Val | .data _ _ fs => assoc f fs | _ => none
/-- `((facts ^ expected) & mask) != 0 || guard.rejects_labels(author, post)`: the engine skips the rule. -/
def Computed.Skips (x : Computed w r c used₁ used₂) : Prop :=
  ((x.request ||| x.candidate) ^^^ x.expected) &&& x.mask ≠ 0 ∨ x.rejects = true
/-- `failed.intersection(guard.requirements).is_empty()`: nothing the rule reads failed to load. The
engine lets a guard skip a rule only then. -/
def Computed.InputsOk (x : Computed w r c used₁ used₂) : Prop :=
  ∃ q : Hydrators, field "requirements" x.guard = some (hydratorsV q) ∧ c.failed &&& q = 0
/-- `guard.exact`: a rule that is not skipped is taken to be true, and not evaluated. -/
def Computed.Exact (x : Computed w r c used₁ used₂) : Prop := field "exact" x.guard = some (.bool true)
/-- The two words of facts were asked for every bit of the mask. -/
def Computed.Covered (x : Computed w r c used₁ used₂) : Prop :=
  x.mask &&& used₁ = x.mask ∧ x.mask &&& used₂ = x.mask

/-! ## One rule -/

/-- The Rust computes all of it, for every rule and every context whose post ID is a `u64`. -/
theorem computed (w : World) (r : SRule) (c : Ctx) (v : Valid c) (used₁ used₂ : Nat) :
    Nonempty (Computed w r c used₁ used₂) :=
  ⟨{ mask := _, expected := _, guard := _, request := _, candidate := _, rejects := _, truth := _
     compile := rule_guard_compile w r
     request_facts := ⟨6, request_facts w c used₁⟩
     candidate_facts := ⟨6, candidate_facts w c used₂⟩
     rejects_labels := ⟨5, fun n => rejects_labels w n r.rule r.rule.guard c.author c.post⟩
     evaluate_rule := evaluate_rule w c v r }⟩

theorem truthV_inj {a b : Truth} (h : truthV a = truthV b) : a = b := by
  cases a <;> cases b <;> simp_all [truthV, hydratorsV, wrap, BitVec.toNat_inj]
theorem hydratorsV_inj {a b : Hydrators} (h : hydratorsV a = hydratorsV b) : a = b := by
  simpa [hydratorsV, wrap, BitVec.toNat_inj] using h

/-- The computed values are those of the model `Visibility.lean`. -/
theorem computed_model (v : Valid c) (x : Computed w r c used₁ used₂) :
    x.mask = Guard.mask r.rule.guard ∧ x.expected = Guard.expected r.rule.guard ∧
    x.guard = ruleGuardV w r.rule r.rule.guard ∧
    x.request = word c.fact &&& (used₁ &&& (2 ^ 27 - 1)) ∧
    x.candidate = word c.fact &&& (used₂ &&& notRequest) ∧
    x.rejects = !hasLabels r.rule.guard c.author c.post ∧ x.truth = r.rule.truth c := by
  have a := returns_unique x.compile (rule_guard_compile w r)
  simp only [compiledV, Val.tup.injEq, List.cons.injEq, Val.int.injEq, and_true] at a
  obtain ⟨⟨a₁, a₂⟩, a₃⟩ := a
  have d := x.rejects_labels
  rw [a₃] at d
  exact ⟨a₁, a₂, a₃, Val.int.inj (returns_unique x.request_facts ⟨6, request_facts w c used₁⟩),
    Val.int.inj (returns_unique x.candidate_facts ⟨6, candidate_facts w c used₂⟩),
    Val.bool.inj (returns_unique d ⟨5, fun n => rejects_labels w n r.rule r.rule.guard c.author c.post⟩),
    truthV_inj (returns_unique x.evaluate_rule (evaluate_rule w c v r))⟩

/-- The engine's test on words and labels is the model's test on facts. -/
theorem skips_iff (v : Valid c) (x : Computed w r c used₁ used₂) (u : x.Covered) :
    x.Skips ↔ r.rule.guard.passes c = false := by
  obtain ⟨m, e, _, q, k, j, _⟩ := computed_model v x
  obtain ⟨u₁, u₂⟩ := u
  rw [Computed.Skips, xor_mask, q, k, halves (by rw [m]; exact mask_lt _) u₁ u₂, ← xor_mask, m, e, j,
    passes_split, Ne, mask_test _ (guard_disjoint _)]
  cases (r.rule.guard.must.all c.fact && r.rule.guard.mustNot.all (!c.fact ·)) <;>
    cases hasLabels r.rule.guard c.author c.post <;> simp

theorem inputs_iff (v : Valid c) (x : Computed w r c used₁ used₂) :
    x.InputsOk ↔ c.failed &&& r.rule.requirements = 0 := by
  have g := (computed_model v x).2.2.1
  rw [Computed.InputsOk, g]
  constructor
  · rintro ⟨q, h, z⟩; rwa [← hydratorsV_inj (Option.some.inj h)] at z
  · exact fun z => ⟨_, rfl, z⟩

/-- **A guard never rejects a rule that holds.** If everything the rule reads was loaded and its
guard skips it, then evaluating the rule in full gives `Truth::False`. -/
theorem never_rejects (v : Valid c) (x : Computed w r c used₁ used₂) (u : x.Covered) (ok : x.InputsOk)
    (s : x.Skips) : x.truth = .no := by
  rw [(computed_model v x).2.2.2.2.2.2, truth_settled ((inputs_iff v x).1 ok)]
  have p := (skips_iff v x u).1 s
  cases f : r.rule.fires c with
  | false => rfl
  | true => rw [(guard_sound r.rule c).1 f] at p; cases p

/-- If a guard is `exact` and does not skip its rule, evaluating the rule in full gives `Truth::True`.
So the engine may leave the evaluation out. -/
theorem exact_holds (v : Valid c) (x : Computed w r c used₁ used₂) (u : x.Covered) (ok : x.InputsOk)
    (e : x.Exact) (s : ¬ x.Skips) : x.truth = .yes := by
  have m := computed_model v x
  rw [m.2.2.2.2.2.2, truth_settled ((inputs_iff v x).1 ok)]
  have e : r.rule.guard.exact = true := by
    rw [Computed.Exact, m.2.2.1] at e; exact Val.bool.inj (Option.some.inj e)
  have p : r.rule.guard.passes c = true := by
    cases h : r.rule.guard.passes c with
    | true => rfl
    | false => exact absurd ((skips_iff v x u).2 h) s
  rw [(guard_sound r.rule c).2 e p]; rfl

/-! ## Two passes over a post -/

/-- `used_facts |= hot_mask.0;` over the rules of a policy. -/
def usedFacts (rs : List Rule) : Nat := rs.foldl (fun u r => u ||| Guard.mask r.guard) 0
theorem usedFacts_covers {rs : List Rule} {r : Rule} (m : r ∈ rs) :
    Guard.mask r.guard &&& usedFacts rs = Guard.mask r.guard := by
  have keep (a u : Nat) (rs : List Rule) (h : a &&& u = a) :
      a &&& rs.foldl (fun u r => u ||| Guard.mask r.guard) u = a := by
    induction rs generalizing u with
    | nil => exact h
    | cons r rs ih => exact ih _ (by rw [Nat.and_or_distrib_left, h]; exact or_and_self a _)
  have all (u : Nat) : Guard.mask r.guard &&& rs.foldl (fun u r => u ||| Guard.mask r.guard) u =
      Guard.mask r.guard := by
    induction rs generalizing u with
    | nil => cases m
    | cons r' rs ih =>
      rcases List.mem_cons.1 m with rfl | m
      · exact keep _ (u ||| _) rs (by rw [Nat.and_or_distrib_left, Nat.and_self, Nat.or_comm]; exact or_and_self _ _)
      · exact ih m _
  exact all 0
where
  or_and_self (a b : Nat) : a ||| (a &&& b) = a := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_and]; cases a.testBit i <;> simp
theorem covers_or {a u v : Nat} (h : a &&& u = a ∨ a &&& v = a) : a &&& (u ||| v) = a := by
  rw [Nat.and_or_distrib_left]
  rcases h with h | h <;> rw [h]
  · exact usedFacts_covers.or_and_self _ _
  · rw [Nat.or_comm]; exact usedFacts_covers.or_and_self _ _

/-- What must hold of one rule in one context: the Rust computes a guard test and a truth, a guard that
skips the rule is right to, and an exact guard that does not skip it is right too. -/
def Sound (w : World) (r : SRule) (c : Ctx) (used₁ used₂ : Nat) : Prop :=
  Nonempty (Computed w r c used₁ used₂) ∧ ∀ x : Computed w r c used₁ used₂, x.InputsOk →
    (x.Skips → x.truth = .no) ∧ (x.Exact → ¬ x.Skips → x.truth = .yes)

theorem sound_of (v : Valid c) (h₁ : Guard.mask r.rule.guard &&& used₁ = Guard.mask r.rule.guard)
    (h₂ : Guard.mask r.rule.guard &&& used₂ = Guard.mask r.rule.guard) : Sound w r c used₁ used₂ := by
  refine ⟨computed w r c v used₁ used₂, fun x ok => ?_⟩
  have u : x.Covered := by rw [Computed.Covered, (computed_model v x).1]; exact ⟨h₁, h₂⟩
  exact ⟨never_rejects v x u ok, exact_holds v x u ok⟩

/-- The post rules `ps` next to the author rules `us`. `request_facts` is called once, with the masks
of both. `candidate_facts` gets the post and the masks of `ps`. -/
theorem post_pass (w : World) (us ps : List Rule) (r : SRule) (m : r.rule ∈ ps) (c : Ctx) (p : Post)
    (h : p.id < 2 ^ 64) :
    ∃ c', c' = { c with quote := none, post := some p } ∧
      Returns "RuleContext::for_post"
        [viewerFeaturesV w c.facts, candidateV w c p, placementV c.placement, countriesV c.facts] (ctxV w c') ∧
      Sound w r c' (usedFacts us ||| usedFacts ps) (usedFacts ps) :=
  ⟨_, rfl, ⟨2, for_post w c p⟩, sound_of (fun q e => by cases e; exact h)
    (covers_or (.inr (usedFacts_covers m))) (usedFacts_covers m)⟩

/-- The author rules `us` next to the post rules `ps`. They see no post, and only the failures of what
some author rule reads. -/
theorem author_pass (w : World) (us ps : List Rule) (r : SRule) (m : r.rule ∈ us) (c : Ctx) (p : Post) :
    ∃ c', c' = c.authorView us ∧
      Returns "RuleContext::for_post_author" [viewerFeaturesV w c.facts, candidateV w c p, hydratorsV (reads us),
        placementV c.placement, countriesV c.facts] (ctxV w c') ∧
      Sound w r c' (usedFacts us ||| usedFacts ps) (usedFacts us) :=
  ⟨_, rfl, ⟨3, for_post_author w c p us⟩, sound_of (fun q e => by cases e)
    (covers_or (.inl (usedFacts_covers m))) (usedFacts_covers m)⟩

/-! ## The two timeline levels -/

/-- No guard of these rules rejects a rule that holds, in either pass, for any request, author, post,
placement and set of failures. A rule is any `SRule` with the model rule as its content, so whatever
names its conditions carry. -/
def NeverRejects (p : PostRules) : Prop :=
  ∀ (w : World) (r : SRule) (c : Ctx) (t : Post), t.id < 2 ^ 64 →
    let used := usedFacts (rank p.user) ||| usedFacts (rank p.post)
    (r.rule ∈ p.user → Sound w r (c.authorView (rank p.user)) used (usedFacts (rank p.user))) ∧
    (r.rule ∈ p.post → Sound w r { c with quote := none, post := some t } used (usedFacts (rank p.post)))
theorem neverRejects (p : PostRules) : NeverRejects p := by
  intro w r c t h
  constructor
  · intro m; obtain ⟨_, rfl, _, s⟩ := author_pass w (rank p.user) (rank p.post) r (mem_rank.2 m) c t; exact s
  · intro m; obtain ⟨_, rfl, _, s⟩ := post_pass w (rank p.user) (rank p.post) r (mem_rank.2 m) c t h; exact s

/-- How many rules, how many exact guards, and whether every guard tests at least one fact. -/
def guardCounts (rs : List Rule) : Nat × Nat × Bool :=
  (rs.length, (rs.filter (·.guard.exact)).length, rs.all fun r => Guard.mask r.guard != 0)

/-- The published lists of `SafetyLevel::TimelineHome` have 7 author and 34 post rules. -/
theorem timeline_home : ∃ p, TimelineProof.level "SafetyLevel::TimelineHome" = some p ∧
    guardCounts (p.user ++ p.post) = (41, 20, true) ∧ NeverRejects p :=
  ⟨_, TimelineProof.home_level, by decide +kernel, neverRejects _⟩
/-- The published lists of `SafetyLevel::TimelineHomeRecommendations` have 20 author and 46 post rules. -/
theorem timeline_home_recommendations :
    ∃ p, TimelineProof.level "SafetyLevel::TimelineHomeRecommendations" = some p ∧
    guardCounts (p.user ++ p.post) = (66, 44, true) ∧ NeverRejects p :=
  ⟨_, TimelineProof.recommendations_level, by decide +kernel, neverRejects _⟩

/-! ## The statements are not empty -/

/-- Every rule of the model is written by some Rust value, and the post labels have some numbering. So
the theorems above are about at least one value for each rule. -/
theorem covered : (∀ r : Rule, ∃ s : SRule, s.rule = r) ∧ Nonempty World := ⟨fun r => ⟨written r, rfl⟩, ⟨someWorld⟩⟩

/-- The variants that a value of each enum can have are those of the published declarations, in order. -/
theorem enum_variants : enums.map (fun e => (e.1, variantsOf e.2)) = enumVariants := enumVariants_eq

/-! ## With the loop of the engine

`DecisionEngine.lean` runs `fold_from` and what calls it, and assumes of the guards and conditions what
`Agrees` lists. `linked` puts their text in: each of these functions returns what `Returns` says. -/

open TimelineProof (decodeRules)
open TimelineRules (Published Applies)
open DecisionEngine (Agrees Compiles GuardRight foldPost levelLists)

/-- All that `DecisionEngine.lean` assumes holds of the embedded text. `used` is the field `used_facts` of
the compiled policy, and the request facts are what `request_facts` returns for it. -/
theorem agrees {w : World} {k : Matcher} {start : DecisionProof.World} {lists pol : TimelineProof.Val} {p : PostRules}
    (h : decodeRules lists = some p) (hc : Compiles (linked w k start) lists pol) :
    ∃ used, DecisionProof.project "used_facts" pol = some (DecisionProof.word used) ∧
      ∀ q c, Shows w k q true c → Valid c → Agrees (linked w k start) q (requestFacts w k q used) p c := by
  obtain ⟨us, ps, Du, Dp, mu, mp, rfl⟩ := ((DecisionEngine.named_policy_built h).2 pol hc).rows
  let W := linked w k start
  refine ⟨DecisionProof.usedFacts W us 0 ||| DecisionProof.usedFacts W ps 0, rfl, fun q c s v => ?_⟩
  have wide {x a b : BitVec 64} (h : x &&& a = x ∨ x &&& b = x) : x &&& (a ||| b) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_or]
    exact covers_or (h.imp (fun h => by rw [← BitVec.toNat_and, h]) fun h => by rw [← BitVec.toNat_and, h])
  have mask {rows : List DecisionProof.Row} {rs : List Rule} (D : DecisionProof.Decodes rows)
      (m : rows.map (·.2.2) = rank rs) {r : Rule} (hr : r ∈ rs) {x : TimelineProof.Val}
      (hx : TimelineProof.decodeRule x = some r) :
      (W.compile x).mask &&& DecisionProof.usedFacts W rows 0 = (W.compile x).mask := by
    have : r ∈ rows.map (·.2.2) := by rw [m]; exact mem_rank.2 hr
    obtain ⟨row, i, rfl⟩ := List.mem_map.1 this
    have e : (W.compile x).mask = (W.compile row.2.1).mask := by rw [linked_compile hx, linked_compile (D row i)]
    rw [e]; exact DecisionEngine.mask_used i
  exact {
    reads := linked_reads
    author := linked_sees (s.authorPass p.user) fun _ e => nomatch e
    post := linked_sees s v
    authorGuards := fun r m => .of_guard fun x used₂ hx h₂ =>
      linked_guard (s.authorPass p.user) hx (wide (.inl (mask Du mu m hx))) h₂
    postGuards := fun r m => .of_guard fun x used₂ hx h₂ => linked_guard s hx (wide (.inr (mask Dp mp m hx))) h₂ }

/-- `fold_post`, run with the guards and conditions of the text, returns `PostRules.evaluate`. Any
lookup may have failed. -/
theorem fold_post_linked (w : World) (k : Matcher) (start : DecisionProof.World) {lists pol : TimelineProof.Val} {p : PostRules}
    (h : decodeRules lists = some p) (hc : Compiles (linked w k start) lists pol) :
    ∃ used, DecisionProof.project "used_facts" pol = some (DecisionProof.word used) ∧
      ∃ N, ∀ n ≥ N, ∀ q c, Shows w k q true c → Valid c →
        DecisionEngine.Returns (foldPost (linked w k start) n pol q c.failed (requestFacts w k q used)) (p.evaluate c) := by
  obtain ⟨used, e, A⟩ := agrees h hc
  obtain ⟨N, F⟩ := DecisionEngine.fold_post_source h hc
  exact ⟨used, e, N, fun n hn q c s v => F n hn q _ c (A q c s v)⟩

/-- **The two timeline levels, with the text of the loop, the guards and the conditions.** A post is
withheld exactly when one of the drops of its level applies to it, and what `TimelineHome` withholds
`TimelineHomeRecommendations` withholds. The two runs may have failed on different lookups. -/
theorem timelines_linked (w : World) (k : Matcher) (start : DecisionProof.World) {lh lr ph pr : TimelineProof.Val} {h r : PostRules}
    (hh : Published .TimelineHome h) (hr : Published .TimelineHomeRecommendations r)
    (eh : levelLists "SafetyLevel::TimelineHome" = some lh)
    (er : levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr)
    (ch : Compiles (linked w k start) lh ph) (cr : Compiles (linked w k start) lr pr) :
    ∃ used used', DecisionProof.project "used_facts" ph = some (DecisionProof.word used) ∧
      DecisionProof.project "used_facts" pr = some (DecisionProof.word used') ∧
      ∃ N, ∀ n ≥ N, ∀ q q' c f, Shows w k q true c → Shows w k q' true { c with failed := f } → Valid c → ∃ a b,
        DecisionEngine.Returns (foldPost (linked w k start) n ph q c.failed (requestFacts w k q used)) a ∧
        DecisionEngine.Returns (foldPost (linked w k start) n pr q' f (requestFacts w k q' used')) b ∧
        (a.verdict.withheld = true ↔ Applies h c) ∧
        (b.verdict.withheld = true ↔ Applies r { c with failed := f }) ∧
        (a.verdict.withheld = true → b.verdict.withheld = true) := by
  obtain ⟨used, e, N, H⟩ := fold_post_linked w k start (DecisionEngine.decodes_level eh hh) ch
  obtain ⟨used', e', M, R⟩ := fold_post_linked w k start (DecisionEngine.decodes_level er hr) cr
  have plain' := (TimelineRules.published_prefix hh hr).2.2
  have plain : (h.user ++ h.post).all Rule.plain = true := by rw [TimelineRules.published_home.1 hh]; decide +kernel
  exact ⟨used, used', e, e', max N M, fun n hn q q' c f s s' v => ⟨_, _, H n (by omega) q c s v,
    R n (by omega) q' { c with failed := f } s' v, TimelineRules.withheld_applies plain c,
    TimelineRules.withheld_applies plain' _, TimelineRules.home_subset hh hr c f⟩⟩

/-! ### Its assumptions can hold -/

/-- For every context with a post and without a quoting author, and every set of failed lookups, there are
start-up functions, compiled policies and requests that meet every assumption of `timelines_linked`. -/
theorem linked_met (w : World) (c : Ctx) (p : Post) (hq : c.quote = none) (hp : c.post = some p) :
    ∃ k start lh lr ph pr, levelLists "SafetyLevel::TimelineHome" = some lh ∧
      levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr ∧
      Compiles (linked w k start) lh ph ∧ Compiles (linked w k start) lr pr ∧
      ∀ f, ∃ q, Shows w k q true { c with failed := f } := by
  let start := DecisionEngine.starts (DecisionEngine.plainWorld c)
  obtain ⟨lh, ph, a, b⟩ := DecisionEngine.buildsIn_compiles (W := linked w (matcherOf c) start)
    (congrFun DecisionEngine.home_starts (linked w (matcherOf c) start))
  obtain ⟨lr, pr, d, e⟩ := DecisionEngine.buildsIn_compiles (W := linked w (matcherOf c) start)
    (congrFun DecisionEngine.recommendations_starts (linked w (matcherOf c) start))
  exact ⟨matcherOf c, start, lh, lr, ph, pr, a, d, b, e, fun f => ⟨_, shows_requestOf { c with failed := f } p hq hp⟩⟩

/-! ### Requests of the timeline

Both timeline levels are served by `FilterTweets` and `EvaluateTweets` only. Those never call `with_search`,
so the field `search` of their requests is `None`. The theorems above hold for such requests: they are for
every `World`, and one with `bare` writes them that way. -/

/-- With `bare`, a request with the default search facts has `search: None`. -/
theorem no_search {w : World} (h : w.bare = true) {f : Facts} (n : Facts.noSearch f = true) :
    field "search" (requestV w f) = some (.opt none) := by
  show some (searchV w f) = _
  rw [searchV, h, n]; rfl

/-- For any numbering of the labels, and for every context of a timeline request, there is a request of the
engine with `search: None` that is this context. -/
theorem timeline_request (num : Label → Int) (d : (namedLabels.map num).Nodup) :
    ∃ w : World, (∀ l ∈ namedLabels, w.code l = num l) ∧ (∀ i, ∃ l, w.code l = i) ∧
      ∀ (c : Ctx) (p : Post), c.quote = none → c.post = some p → Facts.noSearch c.facts = true →
        ∃ k q, Shows w k q true c ∧
          field "search" ((field "facts" (conv w k q.features)).getD (.tup [])) = some (.opt none) := by
  obtain ⟨w, b, e, o⟩ := any_numbering num d true
  refine ⟨w, e, o, fun c p hq hp n => ?_⟩
  have s := shows_requestOf (w := w) c p hq hp
  refine ⟨_, _, s, ?_⟩
  rw [s.features]; exact no_search b n

/-! ## The obligation, from start-up to the verdict -/

def isPartial : Evaluation → Bool | .Partial .. => true | _ => false
theorem partial_evaluate (p : PostRules) (c : Ctx) : isPartial (p.evaluate c) = hasMustHave c.failed := by
  simp only [PostRules.evaluate, finish]; cases hasMustHave c.failed <;> rfl

/-- The service calls `named_policy` on the two published lists. `T` and `T'` are the names that were handed
out before. -/
noncomputable def starting (w : World) (k : Matcher) (start : DecisionProof.World) (n : Nat) (T : List TimelineProof.Val) (lists : TimelineProof.Val) :
    DecisionProof.Out := DecisionProof.call (linked w k start) n "named_policy" [.list T, lists]

/-- **`TimelineHomeRecommendations` drops every post that `TimelineHome` drops on equal facts.** The published
text of `levels.rs` gives the two lists `lh` and `lr`. Whatever the checks and names at start-up are, the
published `named_policy` panics on one of them, and then nothing is served, or it returns two policies. Then,
for one request `q` with the values and the failed lookups of `c`, the published `fold_post` returns for both. If
the first is `Withheld`, so is the second, and both are complete or both are partial.

Nothing is assumed about guards, conditions, start-up, the search context or which lookups failed. -/
theorem recommendations_drop_home_drops : ∃ lh lr,
    levelLists "SafetyLevel::TimelineHome" = some lh ∧ levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr ∧
    ∀ (w : World) (k : Matcher) (start : DecisionProof.World), ∀ n ≥ 6, ∀ m ≥ 6, ∀ T T',
      starting w k start n T lh = .panic ∨ starting w k start m T' lr = .panic ∨
      ∃ ph pr S S' used used', starting w k start n T lh = .ok ph [.list S] ∧ starting w k start m T' lr = .ok pr [.list S'] ∧
        DecisionProof.project "used_facts" ph = some (DecisionProof.word used) ∧
        DecisionProof.project "used_facts" pr = some (DecisionProof.word used') ∧
        ∃ N, ∀ i ≥ N, ∀ q c, Shows w k q true c → Valid c → ∃ a b,
          DecisionEngine.Returns (foldPost (linked w k start) i ph q c.failed (requestFacts w k q used)) a ∧
          DecisionEngine.Returns (foldPost (linked w k start) i pr q c.failed (requestFacts w k q used')) b ∧
          (a.verdict.withheld = true → b.verdict.withheld = true) ∧ isPartial a = isPartial b := by
  have hh : Published .TimelineHome TIMELINE_HOME := TimelineProof.home_level
  have hr : Published .TimelineHomeRecommendations TIMELINE_HOME_RECOMMENDATIONS := TimelineProof.recommendations_level
  obtain ⟨lh, eh⟩ : ∃ lh, levelLists "SafetyLevel::TimelineHome" = some lh := by
    have h := TimelineProof.home_level; rw [DecisionEngine.level_lists] at h
    obtain ⟨l, e, _⟩ := Option.bind_eq_some_iff.1 h; exact ⟨l, e⟩
  obtain ⟨lr, er⟩ : ∃ lr, levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr := by
    have h := TimelineProof.recommendations_level; rw [DecisionEngine.level_lists] at h
    obtain ⟨l, e, _⟩ := Option.bind_eq_some_iff.1 h; exact ⟨l, e⟩
  have dh := DecisionEngine.decodes_level eh hh
  have dr := DecisionEngine.decodes_level er hr
  refine ⟨lh, lr, eh, er, fun w k start n hn m hm T T' => ?_⟩
  rcases (DecisionEngine.named_policy_built (W := linked w k start) dh).1 n hn T with x | ⟨ph, S, x⟩
  · exact .inl x
  rcases (DecisionEngine.named_policy_built (W := linked w k start) dr).1 m hm T' with y | ⟨pr, S', y⟩
  · exact .inr (.inl y)
  obtain ⟨used, e, N, H⟩ := fold_post_linked w k start dh ⟨n, hn, T, _, x⟩
  obtain ⟨used', e', M, R⟩ := fold_post_linked w k start dr ⟨m, hm, T', _, y⟩
  exact .inr (.inr ⟨ph, pr, S, S', used, used', x, y, e, e', max N M, fun i hi q c s v =>
    ⟨_, _, H i (by omega) q c s v, R i (by omega) q c s v, TimelineRules.home_subset hh hr c c.failed,
      by rw [partial_evaluate, partial_evaluate]⟩⟩)

/-- **The same without a panic.** `registered` gives `named_policy` X's own checks and names. The levels are
registered in the order of the service, `T` being the names after `TimelineHome`. Both policies are then
built, so the inclusion holds of every request `q`. -/
theorem served_recommendations_drop_home_drops (w : World) (k : Matcher) (start : DecisionProof.World) :
    ∃ lh lr ph pr T T' used used', levelLists "SafetyLevel::TimelineHome" = some lh ∧
      levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr ∧
      starting w k (registered start) 6 afterFilterAll lh = .ok ph [.list T] ∧
      starting w k (registered start) 6 T lr = .ok pr [.list T'] ∧
      DecisionProof.project "used_facts" ph = some (DecisionProof.word used) ∧
      DecisionProof.project "used_facts" pr = some (DecisionProof.word used') ∧
      ∃ N, ∀ i ≥ N, ∀ q c, Shows w k q true c → Valid c → ∃ a b,
        DecisionEngine.Returns (foldPost (linked w k (registered start)) i ph q c.failed (requestFacts w k q used)) a ∧
        DecisionEngine.Returns (foldPost (linked w k (registered start)) i pr q c.failed (requestFacts w k q used')) b ∧
        (a.verdict.withheld = true → b.verdict.withheld = true) ∧ isPartial a = isPartial b := by
  obtain ⟨lh, lr, ph, pr, T, T', eh, er, ch, cr⟩ := registered_returns (linked w k start)
  have ch : starting w k (registered start) 6 afterFilterAll lh = .ok ph [.list T] := ch
  have cr : starting w k (registered start) 6 T lr = .ok pr [.list T'] := cr
  obtain ⟨lh', lr', eh', er', H⟩ := recommendations_drop_home_drops
  cases eh.symm.trans eh'; cases er.symm.trans er'
  rcases H w k (registered start) 6 (Nat.le_refl _) 6 (Nat.le_refl _) afterFilterAll T with
    x | x | ⟨ph', pr', S, S', used, used', x, y, u, u', R⟩
  · rw [ch] at x; cases x
  · rw [cr] at x; cases x
  · rw [ch] at x; cases x; rw [cr] at y; cases y
    exact ⟨lh, lr, ph, pr, T, T', used, used', eh, er, ch, cr, u, u', R⟩

/-! ### Both sides occur, on requests of the timeline -/

/-- For every context of a timeline request there is a request `q` with `search: None` that is this context.
With X's own checks and names at start-up, both levels are built and return what `PostRules.evaluate` says. -/
theorem both_levels_run (c : Ctx) (p : Post) (hq : c.quote = none) (hp : c.post = some p) (hi : p.id < 2 ^ 64)
    (hs : Facts.noSearch c.facts = true) (start : DecisionProof.World) :
    ∃ w k lh lr ph pr T T' q used used', field "search" (requestV w c.facts) = some (.opt none) ∧ Shows w k q true c ∧
      levelLists "SafetyLevel::TimelineHome" = some lh ∧ levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr ∧
      starting w k (registered start) 6 afterFilterAll lh = .ok ph [.list T] ∧
      starting w k (registered start) 6 T lr = .ok pr [.list T'] ∧
      DecisionProof.project "used_facts" ph = some (DecisionProof.word used) ∧
      DecisionProof.project "used_facts" pr = some (DecisionProof.word used') ∧ ∃ N, ∀ n ≥ N,
        DecisionEngine.Returns (foldPost (linked w k (registered start)) n ph q c.failed (requestFacts w k q used))
          (TIMELINE_HOME.evaluate c) ∧
        DecisionEngine.Returns (foldPost (linked w k (registered start)) n pr q c.failed (requestFacts w k q used'))
          (TIMELINE_HOME_RECOMMENDATIONS.evaluate c) := by
  let k := matcherOf c
  have s : Shows someWorld k (requestOf someWorld c p) true c := shows_requestOf c p hq hp
  have v : Valid c := fun x h => by rw [hp] at h; cases h; exact hi
  obtain ⟨lh, lr, ph, pr, T, T', eh, er, ch, cr⟩ := registered_returns (linked someWorld k start)
  obtain ⟨used, u, N, H⟩ := fold_post_linked someWorld k (registered start)
    (DecisionEngine.decodes_level eh TimelineProof.home_level) ⟨6, Nat.le_refl _, _, _, ch⟩
  obtain ⟨used', u', M, R⟩ := fold_post_linked someWorld k (registered start)
    (DecisionEngine.decodes_level er TimelineProof.recommendations_level) ⟨6, Nat.le_refl _, _, _, cr⟩
  exact ⟨someWorld, k, lh, lr, ph, pr, T, T', _, used, used', no_search rfl hs, s, eh, er, ch, cr, u, u', max N M,
    fun n hn => ⟨H n (by omega) _ c s v, R n (by omega) _ c s v⟩⟩

/-- A post by an author whom the viewer blocks. -/
def blocked : Ctx := { TimelineRules.blocking with post := some { id := 5 } }
/-- A post by an author who is flagged as adult. -/
def adult : Ctx := { author := { id := 2, nsfwUser := true }, post := some { id := 5 } }
/-- `blocked` and `adult` are contexts of `both_levels_run`. Both levels drop the first. Only
`TimelineHomeRecommendations` drops the second, so the inclusion has content and does not hold the other way. -/
theorem both_occur : (∀ c ∈ [blocked, adult], c.quote = none ∧ (∃ p, c.post = some p ∧ p.id < 2 ^ 64) ∧ Facts.noSearch c.facts = true) ∧
    (TIMELINE_HOME.evaluate blocked).verdict.withheld = true ∧ (TIMELINE_HOME_RECOMMENDATIONS.evaluate blocked).verdict.withheld = true ∧
    (TIMELINE_HOME.evaluate adult).verdict.withheld = false ∧ (TIMELINE_HOME_RECOMMENDATIONS.evaluate adult).verdict.withheld = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp only [List.forall_mem_cons]
  exact ⟨⟨rfl, ⟨_, rfl, by decide⟩, rfl⟩, ⟨rfl, ⟨_, rfl, by decide⟩, rfl⟩, fun _ m => nomatch m⟩

/-- The published recommendations lists without the drop of authors the viewer blocks. -/
def withoutBlock : PostRules := { TIMELINE_HOME_RECOMMENDATIONS with
  user := TIMELINE_HOME_RECOMMENDATIONS.user.filter fun r => match r.id with | .ViewerBlocksAuthor => false | _ => true }
/-- The inclusion depends on the lists: with that one drop removed it is false. -/
theorem needs_block_drop : withoutBlock.user.length + 1 = TIMELINE_HOME_RECOMMENDATIONS.user.length ∧
    ¬ ∀ c, (TIMELINE_HOME.evaluate c).verdict.withheld = true → (withoutBlock.evaluate c).verdict.withheld = true :=
  ⟨by decide +kernel, fun h => absurd (h blocked (by decide +kernel)) (by decide +kernel)⟩

end VisibilityGuards
