import PartitionFilterProof.Published
import EarlySelectionProof.Wired

/-!
The 19 filters inside the runner.

`EarlySelectionProof` asks of them that they only leave posts out (`Thins`). `partitionLeaves` answers the runner's calls to them with their own texts, as `earlyLeaves` does for the
other three, and `Follows.thins` derives `Thins`.
-/
namespace PartitionFilterProof
open Bridge (Val FloatModel)
open EarlySelectionProof (Thins Wrap earlyFilter filterStage dropName oonName retweetName)
open FiveProof (Components History Run)
open WiringProof (Built phoenix)
variable {F : Type}
set_option linter.unusedVariables false

/-- How a call of a filter ends for the runner. -/
abbrev Answer (F : Type) := StageProof.Out (AttachProof.Query F) (Val F) Built (List (Val F) × List (Val F))
def outcome (o : Out (Val F)) : Answer F := match o.lists with
  | some r => .ok r []
  | none => match o with
    | .panic => .panic []
    | .never => .never []
    | _ => .stuck

theorem outcome_ok {o : Out (Val F)} {r : List (Val F) × List (Val F)} {u : History F} (h : outcome o = StageProof.Out.ok r u) : o.lists = some r := by
  unfold outcome at h
  cases e : o.lists with
  | some a =>
    rw [e] at h
    have h : (StageProof.Out.ok a [] : Answer F) = .ok r u := h
    injection h with h _
    rw [h]
  | none =>
    rw [e] at h
    have h : (match o with
      | .panic => .panic []
      | .never => .never []
      | _ => .stuck : Answer F) = .ok r u := h
    cases o with
    | panic =>
      have h : (StageProof.Out.panic [] : Answer F) = .ok r u := h
      cases h
    | never =>
      have h : (StageProof.Out.never [] : Answer F) = .ok r u := h
      cases h
    | ok _ _ =>
      have h : (StageProof.Out.stuck : Answer F) = .ok r u := h
      cases h
    | ret _ =>
      have h : (StageProof.Out.stuck : Answer F) = .ok r u := h
      cases h
    | wrong =>
      have h : (StageProof.Out.stuck : Answer F) = .ok r u := h
      cases h

/-- What the world answers in one call: to which filter, for which query and posts, and after which calls. -/
abbrev Worlds (F : Type) := Built → AttachProof.Query F → List (Val F) → History F → World (Val F)

/-- `Filter::run` of a filter whose text was read. Any other one is left to `L`. -/
def partitionRun (wrap : Built → History F → Wrap) (w : Worlds F) (L : Components F) (k : Built) (q : AttachProof.Query F) (cs : List (Val F)) (stage : String) :
    Run F (List (Val F) × List (Val F)) := match readOf k.type with
  | some r => fun h => (wrap k h).around (fun h => outcome (r.exec (w k q cs h) cs)) h
  | none => L.filterRun k q cs stage

def withRun (L : Components F) (run : Built → AttachProof.Query F → List (Val F) → String → Run F (List (Val F) × List (Val F))) : Components F := { L with filterRun := run }

/-- **The components `L`, with the 19 filters answered by their texts.** The world and what `Filter::run` does around `filter` are arbitrary. -/
def partitionLeaves (wrap : Built → History F → Wrap) (w : Worlds F) (L : Components F) : Components F := withRun L (partitionRun wrap w L)

/-- **Each finished call of one of the 19 is a run of its text**, in some world. This asks nothing about which posts are kept. -/
def Follows (fm : FloatModel F) (L : Components F) : Prop := ∀ k ∈ phoenix.filters, earlyFilter fm k.type = none →
  ∀ q cs h r u, L.filterRun k q cs filterStage h = StageProof.Out.ok r u → ∃ (rd : Read) (w : World (Val F)), readOf k.type = some rd ∧ (rd.exec w cs).lists = some r

theorem not_three {fm : FloatModel F} {t : String} (n : earlyFilter fm t = none) : t ∉ three := by
  intro m
  have m : t = dropName ∨ t = oonName ∨ t = retweetName := by
    rcases List.mem_cons.mp m with e | m
    · exact .inl e
    · rcases List.mem_cons.mp m with e | m
      · exact .inr (.inl e)
      · rcases List.mem_cons.mp m with e | m
        · exact .inr (.inr e)
        · cases m
  rcases m with e | e | e
  · rw [e] at n; exact no (n.symm.trans (EarlySelectionProof.early_drop fm))
  · rw [e] at n; exact no (n.symm.trans (EarlySelectionProof.early_oon fm))
  · rw [e] at n; exact no (n.symm.trans (EarlySelectionProof.early_retweet fm))

/-- **The assumption of `EarlySelectionProof` about the 19 filters follows from their texts.** -/
theorem Follows.thins {fm : FloatModel F} {L : Components F} (f : Follows fm L) : Thins fm L := by
  intro k m n q cs h r u z
  obtain ⟨rd, w, e, x⟩ := f k m n q cs h r u z
  obtain ⟨rd', e', -, t⟩ := listed_thin k m (not_three n)
  have same : rd = rd' := Option.some.inj (e.symm.trans e')
  rw [← same] at t
  exact keeps_sublist t w x

theorem leaves_follow (fm : FloatModel F) (wrap : Built → History F → Wrap) (w : Worlds F) (L : Components F) : Follows fm (partitionLeaves wrap w L) := by
  intro k m n q cs h r u z
  obtain ⟨rd, e, -, -⟩ := listed_thin k m (not_three n)
  have z : partitionRun wrap w L k q cs filterStage h = StageProof.Out.ok r u := z
  unfold partitionRun at z
  rw [e] at z
  have z : (wrap k h).around (fun h => outcome (rd.exec (w k q cs h) cs)) h = StageProof.Out.ok r u := z
  have z : outcome (rd.exec (w k q cs h) cs) = StageProof.Out.ok r u := Wrap.ok z
  exact ⟨rd, w k q cs h, e, outcome_ok z⟩

theorem leaves_thin (fm : FloatModel F) (wrap : Built → History F → Wrap) (w : Worlds F) (L : Components F) : Thins fm (partitionLeaves wrap w L) := (leaves_follow fm wrap w L).thins
end PartitionFilterProof
