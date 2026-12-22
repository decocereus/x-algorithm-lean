import ReplyProof.Order
import ReplyProof.Faces
import ReplyProof.Fetch
import ReplyProof.Gate

/-!
The cell `in_network_replies` during one request, next to a runner that does not know it.

The runner of `StageProof` passes the query as a value and has no memory for its fields. The calls that a request made are
in its trace. So the cell is computed from the trace: at each call of `ThunderSource` the text of `source` runs on the cell
as it is then (`Pair.cell`). `FollowingRepliedUsersHydrator` runs its text on what is there at its own moment
(`Pair.reader`). Both use the texts, not the models of them.
-/
namespace ReplyProof
open StageProof (Trace Event Fetches sourceCall)
open WiringProof
variable {Q C : Type}

/-- The cell after a run. -/
def Done.cell : Done → Option Val | .gave _ c | .panicked c | .never c => c | .stuck => none

/-- **All that stays open about the two components**, for a pipeline with queries `Q` and candidates `C`. -/
structure Pair (Q C : Type) where
  /-- The fields of a query that the two bodies read. -/
  asked : Q → Asked
  /-- What the cell of a query holds when the pipeline has not fetched yet. -/
  start : Q → Option (List Reply)
  /-- `ThunderSource` has a capi client. -/
  capi : Bool
  /-- What Thunder and the rest of the outside answer after these calls. -/
  outside : Trace Q C Built → Q → Outside
  /-- The three parameters of the hydrator. -/
  switch : Q → Bool
  min : Q → Int
  max : Q → Int
  /-- A candidate as its fields. -/
  fields : C → List (String × Val)
  /-- The candidate that a value of the evaluator is. -/
  read : Val → C
  update : C → C → C

namespace Pair
variable (P : Pair Q C)

/-- A run of the text of `source`. -/
def source (past : Trace Q C Built) (q : Q) (cell : Option Val) : Done :=
  run (P.outside past q).world Src.source [thunder P.capi, (P.asked q).val] cell

/-- What the calls `t` leave in the cell, if `past` came before them. -/
def cell (past : Trace Q C Built) (c : Option Val) : Trace Q C Built → Option Val
  | [] => c
  | e :: t => cell (past ++ [e]) (match asksThunder e with | some q => (P.source (past ++ [e]) q c).cell | none => c) t

/-- What the answer of `source` is for the pipeline. None if it did not return. -/
def reply : Done → Option (Option (List C))
  | .gave (.ok (.list vs)) _ => some (some (vs.map P.read))
  | .gave (.err _) _ => some none
  | _ => none

theorem cell_append (t u past : Trace Q C Built) (c : Option Val) : P.cell past c (t ++ u) = P.cell (past ++ t) (P.cell past c t) u := by
  induction t generalizing past c with
  | nil => rw [List.nil_append, List.append_nil]; rfl
  | cons e t ih => simp only [List.cons_append, cell, ih, List.append_assoc, List.nil_append]

/-- **Nobody else writes it.** -/
theorem cell_quiet {t : Trace Q C Built} (k : Quiet t) (past : Trace Q C Built) (c : Option Val) : P.cell past c t = c := by
  induction t generalizing past with
  | nil => rfl
  | cons e t ih => simp only [cell, k e (by simp), ih fun d m => k d (by simp [m])]

/-! ## What a call of the source did -/

/-- The posts that Thunder gave. None if there was an error. -/
def got (past : Trace Q C Built) (q : Q) : Option (List Light) := match answered (P.outside past q) P.capi (P.asked q) with
  | .posts ps => some ps
  | _ => none

/-- What is in the cell afterwards. -/
def leave (c : Option (List Reply)) : Option (List Light) → Option (List Reply) | some ps => writeOnce c (repliesOf ps) | none => c

/-- **One answer, two places.** If `source` returned, its candidates and the content of the cell are made of the same posts. -/
theorem source_did (past : Trace Q C Built) (q : Q) (c : Option (List Reply)) {r : Option (List C)}
    (x : P.reply (P.source past q none) = some r) :
    r = (P.got past q).map (·.map fun p => P.read (candidateV (P.asked q) p)) ∧
      (P.source past q (cellV c)).cell = cellV (leave c (P.got past q)) := by
  unfold source at x ⊢
  rw [source_run, show (none : Option Val) = cellV none from rfl, source_run] at *
  unfold got
  cases e : answered (P.outside past q) P.capi (P.asked q) with
  | posts ps => rw [e] at x; injection x with x; exact ⟨by rw [← x, List.map_map]; rfl, rfl⟩
  | refused v => rw [e] at x; injection x with x; exact ⟨x.symm, rfl⟩
  | _ => rw [e] at x; cases x

/-- What is in the cell afterwards are `u64` ids too. -/
theorem leave_are {c : Option (List Reply)} {g : Option (List Light)} (h : ∀ rs, c = some rs → ∀ r ∈ rs, IsU64 r.author) :
    ∀ r ∈ (leave c g).getD [], IsU64 r.author := by
  intro r m
  cases c with
  | some rs => cases g <;> exact h rs rfl r m
  | none => cases g with
    | some ps => exact replies_are m
    | none => cases m

/-! ## The join -/

/-- **What is assumed about the join of the sources.** A join with `ThunderSource` in front calls it once, and the first
answer is that of the text of `source` at this call. Its answer does not depend on the cell. Without `ThunderSource` it
does not call it. If the text panics or hangs, the join does not return. -/
structure Asks (F : Fetches Q C Built) : Prop where
  quiet : ∀ (ks : List Built) q h rs ran, (∀ k ∈ ks, k.type ≠ "ThunderSource") → F.join (ks.map (sourceCall q)) h = .ok rs ran → Quiet ran
  once : ∀ (k : Built) (ks : List Built) q h rs ran, k.type = "ThunderSource" → (∀ k ∈ ks, k.type ≠ "ThunderSource") →
    F.join ((k :: ks).map (sourceCall q)) h = .ok rs ran →
    ∃ a e b r rest, ran = a ++ e :: b ∧ Quiet a ∧ Quiet b ∧ asksThunder e = some q ∧ rs = r :: rest ∧
      P.reply (P.source (h ++ a ++ [e]) q none) = some r

/-- **The write.** -/
theorem wrote {F : Fetches Q C Built} (x : P.Asks F) {k : Built} {ks : List Built} {q : Q} {h ran : Trace Q C Built} {rs : List (Option (List C))}
    (hk : k.type = "ThunderSource") (hks : ∀ k ∈ ks, k.type ≠ "ThunderSource") (j : F.join ((k :: ks).map (sourceCall q)) h = .ok rs ran)
    (c : Option (List Reply)) :
    ∃ past, h <+: past ∧ past <+: h ++ ran ∧ rs.head? = some ((P.got past q).map (·.map fun p => P.read (candidateV (P.asked q) p))) ∧
      P.cell h (cellV c) ran = cellV (leave c (P.got past q)) := by
  obtain ⟨a, e, b, r, rest, rfl, qa, qb, he, rfl, x⟩ := x.once k ks q h rs ran hk hks j
  obtain ⟨y, z⟩ := P.source_did _ q c x
  refine ⟨h ++ a ++ [e], ⟨a ++ [e], by simp⟩, ⟨b, by simp⟩, by rw [y]; rfl, ?_⟩
  rw [cell_append, P.cell_quiet qa]
  simp only [cell, he]
  rw [P.cell_quiet qb, z]

end Pair
end ReplyProof
