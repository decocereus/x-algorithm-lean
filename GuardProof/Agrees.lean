import GuardProof.Linked
import DecisionProof.FoldPost

/-!
# `Reads`, `Sees` and the guards for the engine

`linked` is the engine's `World` with the text of the guards and the leaves in it. `Shows q b c` says that
the request `q` of the engine is the context `c`.
-/
namespace GuardProof
open Visibility
open DecisionProof (Req Compiled hyd word kindVal optVal)
open TimelineProof (decodeRule decodeUser decodePost)
set_option autoImplicit false

def isTrue : Val → Bool | .bool b => b | _ => false
def wordOf : Val → BitVec 64 | .int n => .ofNat 64 n | _ => 0
def hydOf : Val → Hydrators | .data _ _ [(_, .int n)] => .ofNat 64 n | _ => 0
def idOf : Val → Option Nat | .opt (some (.int n)) => some n | _ => none
/-- What `RuleGuard::compile` returned, as the engine takes it. -/
def compiledOf : Val → Compiled
  | .tup [.tup [.int m, .int e], .data _ _ [(_, q), (_, t), (_, a), (_, d), (_, .bool x)]] =>
    { mask := .ofNat 64 m, expected := .ofNat 64 e, requirements := hydOf q, tweet := back t, author := back a
      kind := back d, exact := x }
  | _ => { mask := 0, expected := 0, requirements := 0, tweet := .tup [], author := .tup [], kind := .tup [], exact := false }

variable (w : World) (k : Matcher)

/-- The functions of `start` that check and name the rules at start-up, and for the rest what the parsed
text returns. -/
noncomputable def linked (start : DecisionProof.World) : DecisionProof.World := { start with
  compile := fun v => compiledOf (ret "RuleGuard::compile" [conv w k v])
  rejects := fun g a p => isTrue (ret "RuleGuard::rejects_labels" [conv w k g, conv w k a, conv w k p])
  facts := fun v a e p l u => wordOf (ret "candidate_facts"
    [conv w k v, conv w k a, conv w k e, conv w k p, conv w k l, .int u.toNat])
  userReads := fun l => hydOf (ret "UserLeaf::requirements" [conv w k l])
  postReads := fun l => hydOf (ret "PostLeaf::requirements" [conv w k l])
  userHolds := fun l c => isTrue (ret "UserLeaf::holds" [conv w k l, conv w k c])
  postHolds := fun l c => isTrue (ret "PostLeaf::holds" [conv w k l, conv w k c])
  viewerId := fun v => idOf (ret "Viewer::user_id" [conv w k v]) }
/-- `compiled::request_facts(viewer, countries, used)`. -/
noncomputable def requestFacts (q : Req) (used : BitVec 64) : BitVec 64 :=
  wordOf (ret "request_facts" [conv w k q.features, conv w k q.countriesVal, .int used.toNat])

/-- The engine's request `q`, with its post or without, is the context `c`. -/
structure Shows (q : Req) (post : Bool) (c : Ctx) : Prop where
  features : conv w k q.features = viewerFeaturesV w c.facts
  author : conv w k q.authorVal = authorV c.author
  edges : q.edges = c.edges
  post : conv w k (q.postOpt post) = optV (postV w) c.post
  placement : q.placement = c.placement
  countries : conv w k q.countriesVal = countriesV c.facts
  quote : c.quote = none

variable {w k} {start : DecisionProof.World} {q : Req} {b : Bool} {c : Ctx}

theorem Shows.authorPass (s : Shows w k q true c) (us : List Rule) : Shows w k q false (c.authorView us) :=
  ⟨s.features, s.author, s.edges, rfl, s.placement, s.countries, rfl⟩

theorem conv_hyd (h : Hydrators) : conv w k (hyd h) = hydratorsV h := by krfl
theorem conv_edges (s : Shows w k q b c) : conv w k q.edgesVal = edgesV c.edges := by
  rw [← s.edges]; krfl
theorem conv_place (s : Shows w k q b c) : conv w k q.placeVal = placementV c.placement := by
  rw [← s.placement]; unfold DecisionProof.Req.placeVal; cases q.placement <;> krfl
theorem conv_ctx (s : Shows w k q b c) : conv w k (q.ctx b c.failed) = ctxV w c := by
  have e : conv w k (q.ctx b c.failed) = .data "RuleContext" "RuleContext"
      [("viewer", conv w k q.features), ("author", conv w k q.authorVal), ("edges", conv w k q.edgesVal),
       ("quote", .opt none), ("post", conv w k (q.postOpt b)), ("failed", conv w k (hyd c.failed)),
       ("placement", conv w k q.placeVal), ("countries", conv w k q.countriesVal)] := by krfl
  rw [e, s.features, s.author, conv_edges s, s.post, conv_hyd, conv_place s, s.countries, ctxV, s.quote]; rfl

theorem hydOf_eq (h : Hydrators) : hydOf (hydratorsV h) = h := by simp [hydOf, hydratorsV, wrap]

/-- What a leaf reads is the set of `Visibility.lean`. -/
theorem linked_reads : DecisionProof.Reads (linked w k start) where
  user h := by
    simp only [linked, conv_user w k h, ret_eq ⟨5, fun n => user_requirements n _⟩, hydOf_eq]
  post h := by
    simp only [linked, conv_post w k h, ret_eq ⟨5, fun n => post_requirements w n _⟩, hydOf_eq]
/-- On the engine's context, each leaf holds when it holds on `c`. -/
theorem linked_sees (s : Shows w k q b c) (v : Valid c) : DecisionProof.Sees (linked w k start) (q.ctx b c.failed) c where
  user h := by
    simp only [linked, conv_user w k h, conv_ctx s]
    rw [ret_eq ⟨9, fun n => user_holds w n c _⟩]; rfl
  post h := by
    simp only [linked, conv_post w k h, conv_ctx s]
    rw [ret_eq ⟨9, fun n => post_holds w n c v _⟩]; rfl

/-! ## Guards -/

theorem label_good (l : Label) : Good w k (labelV w l) :=
  good_data (by decide +kernel) (by decide +kernel) fun f m => by cases List.mem_singleton.1 m; exact good_i32 _
theorem authorLabel_good (l : AuthorLabel) : Good w k (authorLabelV l) := by unfold Good; cases l <;> krfl
theorem back_kind (a : ActionKind) : back (kindV a) = kindVal a := by cases a <;> rfl

theorem linked_compile {v : TVal} {r : Rule} (h : decodeRule v = some r) : (linked w k start).compile v =
    { mask := .ofNat 64 (Guard.mask r.guard), expected := .ofNat 64 (Guard.expected r.guard), requirements := r.requirements
      tweet := back (optV (labelV w) r.guard.tweet), author := back (optV authorLabelV r.guard.author)
      kind := kindVal r.action.kind, exact := r.guard.exact } := by
  obtain ⟨s, rfl, e⟩ := conv_rule w k h
  simp only [linked, e]
  rw [ret_eq (rule_guard_compile w s)]
  simp only [compiledV, ruleGuardV, compiledOf, hydOf_eq, back_kind]; rfl
theorem conv_guard {v : TVal} {r : Rule} (h : decodeRule v = some r) :
    conv w k ((linked w k start).compile v).guard = ruleGuardV w r r.guard := by
  have e (x : Compiled) : conv w k x.guard = .data "RuleGuard" "RuleGuard"
      [("requirements", conv w k (hyd x.requirements)), ("required_tweet_label", conv w k x.tweet),
       ("required_author_label", conv w k x.author), ("kind", conv w k x.kind), ("exact", .bool x.exact)] := by krfl
  rw [e, linked_compile h]
  have a : conv w k (kindVal r.action.kind) = kindV r.action.kind := by cases r.action.kind <;> krfl
  have t := good_opt (w := w) (k := k) (o := r.guard.tweet) label_good
  have u := good_opt (w := w) (k := k) (o := r.guard.author) authorLabel_good
  rw [Good] at t u
  rw [conv_hyd, a, t, u]; rfl

theorem user_id (v : Viewer) (n : Nat) : (G (n + 2)).call "Viewer::user_id" [viewerV v] = some (optV .int v.id) := by
  cases v <;> krfl
theorem linked_viewer (s : Shows w k q b c) : (linked w k start).viewerId q.viewerVal = c.facts.viewer.id := by
  have e : conv w k q.features = .data "ViewerFeatures" "ViewerFeatures"
      [("viewer", conv w k q.viewerVal), ("facts", conv w k q.facts)] := by krfl
  have := s.features
  rw [e, viewerFeaturesV] at this
  simp only [Val.data.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at this
  simp only [linked, this.1]
  rw [ret_eq ⟨2, user_id _⟩]
  cases c.facts.viewer.id <;> rfl
theorem conv_id (o : Option Nat) : conv w k (optVal (o.map .nat)) = optV .int o := by cases o <;> krfl

/-- The shape that `GuardRight.of_guard` of `DecisionEngine.lean` asks for. `used₁` are the used facts of
the whole policy, that `request_facts` gets, and `used₂` those that `candidate_facts` gets. -/
theorem linked_guard (s : Shows w k q b c) {v : TVal} {r : Rule} (h : decodeRule v = some r) {used₁ used₂ : BitVec 64}
    (h₁ : ((linked w k start).compile v).mask &&& used₁ = ((linked w k start).compile v).mask)
    (h₂ : ((linked w k start).compile v).mask &&& used₂ = ((linked w k start).compile v).mask) :
    ((linked w k start).compile v).requirements = r.requirements ∧
    ((linked w k start).compile v).kind = kindVal r.action.kind ∧
    ((linked w k start).compile v).exact = r.guard.exact ∧
    ((linked w k start).compile v).blocks (linked w k start) q b
      ((linked w k start).passFacts q b (requestFacts w k q used₁) used₂) = !r.guard.passes c := by
  have m : ((linked w k start).compile v).mask = .ofNat 64 (Guard.mask r.guard) := by rw [linked_compile h]
  have x : ((linked w k start).compile v).expected = .ofNat 64 (Guard.expected r.guard) := by rw [linked_compile h]
  refine ⟨by rw [linked_compile h], by rw [linked_compile h], by rw [linked_compile h], ?_⟩
  have M : (BitVec.ofNat 64 (Guard.mask r.guard)).toNat = Guard.mask r.guard := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mask_lt _)]
  have X : (BitVec.ofNat 64 (Guard.expected r.guard)).toNat = Guard.expected r.guard := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (expected_lt _)]
  have small {a b : Nat} (h : b < 2 ^ 64) : (BitVec.ofNat 64 (a &&& b)).toNat = a &&& b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right h)]
  rw [m] at h₁ h₂
  have g₁ := congrArg BitVec.toNat h₁
  have g₂ := congrArg BitVec.toNat h₂
  rw [BitVec.toNat_and, M] at g₁ g₂
  have req : (requestFacts w k q used₁).toNat = word c.fact &&& (used₁.toNat &&& (2 ^ 27 - 1)) := by
    rw [requestFacts, s.features, s.countries, ret_eq ⟨6, request_facts w c used₁.toNat⟩]
    exact small (Nat.lt_of_le_of_lt Nat.and_le_left used₁.isLt)
  have cand : ((linked w k start).facts (optVal (((linked w k start).viewerId q.viewerVal).map .nat)) q.authorVal q.edgesVal
      (q.postOpt b) q.placeVal used₂).toNat = word c.fact &&& (used₂.toNat &&& notRequest) := by
    rw [linked_viewer s]
    simp only [linked, conv_id, s.author, conv_edges s, s.post, conv_place s]
    rw [ret_eq ⟨6, candidate_facts w c used₂.toNat⟩]
    exact small (Nat.lt_of_le_of_lt Nat.and_le_left used₂.isLt)
  have rej : (linked w k start).rejects ((linked w k start).compile v).guard q.authorVal (q.postOpt b) =
      !hasLabels r.guard c.author c.post := by
    show isTrue (ret _ [conv w k ((linked w k start).compile v).guard, _, _]) = _
    rw [conv_guard h, s.author, s.post, ret_eq ⟨5, fun n => rejects_labels w n r r.guard c.author c.post⟩]; rfl
  have test : decide (((linked w k start).passFacts q b (requestFacts w k q used₁) used₂ ^^^
      .ofNat 64 (Guard.expected r.guard)) &&& .ofNat 64 (Guard.mask r.guard) = 0) = (r.guard.must.all c.fact && r.guard.mustNot.all (!c.fact ·)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_xor,
      DecisionProof.World.passFacts, BitVec.toNat_or, req, cand, M, X, xor_mask, halves (mask_lt _) g₁ g₂, ← xor_mask]
    exact mask_test _ (guard_disjoint r) c.fact
  rw [Compiled.blocks, rej, m, x, passes_split, test]
  cases (r.guard.must.all c.fact && r.guard.mustNot.all (!c.fact ·)) <;> cases hasLabels r.guard c.author c.post <;> rfl

end GuardProof
