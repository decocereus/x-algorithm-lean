import GuardProof.Flags

/-! # `candidate_facts` -/
namespace GuardProof
open Visibility
open Bridge (Rs)
set_option maxRecDepth 20000

/-! ## Label sets and edges -/

def RawSet.isEmpty (r : RawSet) : Bool := ((r.w0 ||| r.w1 ||| r.w2 ||| r.w3) == 0) && r.overflow.isEmpty
theorem insert_nonempty (r : RawSet) (k : Int) : (r.insert k).isEmpty = false := by
  have h (a b c d e k : Nat) (x : Nat) (hx : x.testBit k = true) (hd : x = a ||| b ||| c ||| d) : (x == 0) = false := by
    cases x with
    | zero => simp at hx
    | succ => rfl
  unfold RawSet.insert
  split
  · have t (n : Nat) : (n ||| 2 ^ (k.toNat % 64)).testBit (k.toNat % 64) = true := by
      rw [Nat.testBit_or]; simp
    simp only [RawSet.isEmpty]
    split <;> rw [h _ _ _ _ 0 (k.toNat % 64) _ (by simp [Nat.testBit_or]) rfl] <;> rfl
  · split
    next c => 
      have : r.overflow.isEmpty = false := by cases e : r.overflow <;> simp_all
      simp [RawSet.isEmpty, this]
    next => simp [RawSet.isEmpty]
theorem set_isEmpty (w : World) (ls : List Label) : (w.set ls).isEmpty = ls.isEmpty := by
  rcases List.eq_nil_or_concat ls with rfl | ⟨ls, l, rfl⟩
  · simp [World.set, RawSet.isEmpty]
  · simp only [World.set, List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil, insert_nonempty]
    simp
theorem edge_test (e : Hydrators) (h : Hydrator) : (!(e.toNat &&& 2 ^ h.ctorIdx == 0)) = hasEdge e h := by
  have lt : h.ctorIdx < 64 := by cases h <;> decide
  have : (e &&& h.bit).toNat = e.toNat &&& 2 ^ h.ctorIdx := by
    rw [BitVec.toNat_and, Hydrator.bit, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) lt)]; simp
  rw [← this, hasEdge, Bool.eq_iff_iff]
  simp [BitVec.toNat_eq]

/-! ## The author part -/

variable (w : World) (c : Ctx) (used : Nat)

/-- All bits but the first 27, and the facts about posts. -/
abbrev notRequest : Nat := 2 ^ 64 - 1 - (2 ^ 27 - 1)
def candidateBase : Env :=
  [("wanted", .int (used &&& notRequest)), ("used_mask", .int used), ("placement", placementV c.placement),
   ("post", optV (postV w) c.post), ("edges", edgesV c.edges), ("author", authorV c.author),
   ("viewer_id", optV .int c.facts.viewer.id)]
def featuresV (a : Author) : Val := .data "AuthorFeatures" "AuthorFeatures"
     [("is_suspended", .bool a.suspended), ("is_deactivated", .bool a.deactivated),
      ("is_protected", .bool a.protected_), ("is_nsfw_user", .bool a.nsfwUser),
      ("is_nsfw_admin", .bool a.nsfwAdmin), ("is_erased", .bool a.erased),
      ("is_offboarded", .bool a.offboarded)]
def authorEnv (b : Nat) : Env := ("af", featuresV c.author) :: ("bits", .int b) :: candidateBase w c used
def labelEnv (b : Nat) : Env := ("author_has_label", .bool (!c.author.labels.isEmpty)) :: authorEnv w c used b
theorem authorEnv_bits : HasBits (authorEnv w c used) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ f => by cases f <;> krfl⟩
theorem labelEnv_bits : HasBits (labelEnv w c used) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ f => by cases f <;> krfl⟩

abbrev C (k : Nat) : Rs := after k Src.candidateFacts.code
literal authorFlags := flags (C 4)
literal labelFlags := flags (C 18)

theorem author_flags (n : Nat) : Each (fun x => ∀ b,
    val (exec (G (n + 5)) [] x.1 (authorEnv w c used b)) = some (.bool (c.fact x.2))) authorFlags := by
  have h (e : Hydrator) := edge_test c.edges e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro b
  · obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ := c
    cases viewer <;> krfl
  iterate 5 exact Eq.trans (by krfl) (congrArg (fun b => some (Val.bool b)) (h _))
  all_goals krfl
theorem label_flags (n : Nat) : Each (fun x => ∀ b,
    val (exec (G (n + 5)) [] x.1 (labelEnv w c used b)) = some (.bool (c.fact x.2))) labelFlags := by
  refine ⟨?_, ?_, ?_⟩ <;> intro b
  · krfl
  · krfl
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
    cases c7 <;> krfl
theorem author_label (n b : Nat) : stmts (G (n + 5)) [] (afterFlags (C 4)) (authorEnv w c used b) =
    stmts (G (n + 5)) [] (C 18) (labelEnv w c used b) := by
  rw [labelEnv, ← bitsOf_zero (·.ctorIdx) c.author.labels]; krfl
end GuardProof
