import RequestPathProof.Model

/-! The helpers for labels, run from their texts, and why two texts are read with `read_item`. -/
namespace RequestPathProof
open Bridge
open ForYou.Scoring (Arith Post')
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {α : Type} (fm : FloatModel α)

/-! ## 1. Why two texts need `read_item` -/

namespace Refused
/-- The same tree with other names for two methods and, for `build`, the type that `collect` gets from its later use. -/
def renamed : Rs → Rs
  | .fn n ps rt b => .fn n ps rt (go b)
  | e => e
where go : Rs → Rs
  | .mcall r m ts as => .mcall (match r with | .var "self" => if m = "candidate" then .addr r else r | _ => go r) (if m = "any" then "labels_any" else m) ts (go as)
  | .cons a b => .cons (go a) (go b)
  | .or a b => .or (go a) (go b)
  | .not a => .not (go a)
  | .clos ps b => .clos ps (go b)
  | .blk a => .blk (go a)
  | .letS (.var "proto_candidates") .nil c d => .letS (.var "proto_candidates") (.ty "Vec" (.cons (.ty "pb::RankCandidate" .nil) .nil)) (go c) (go d)
  | .letS a b c d => .letS a b (go c) (go d)
  | e => e
end Refused

/-- **What the check of `parseItem` refuses here.** `any` of a label record has the name of `Iterator::any`. In `build`, `collect` has no type
where it stands, and a closure calls a method of `self` that the check does not know. With another name, the type `Vec` and `(&self)`, it
accepts the same trees. `Vec` is the type of the field `candidates`, and `candidate` takes `&self`. -/
theorem only_names : accepts Src.labelsAny = false ∧ accepts (Refused.renamed Src.labelsAny) = true ∧
    accepts Src.build = false ∧ accepts (Refused.renamed Src.build) = true := by decide +kernel

/-! ## 2. Labels -/

/-- `any` of `EngagementIneligible` and `is_empty` of `VideoQualityLabels`, as `PostLabels::any` calls them. -/
def marksFn := callFn { fm } "EngagementIneligible" Src.ineligibleAny
def qualityFn := callFn { fm } "VideoQualityLabels" Src.qualityEmpty
def labelsCtx : Ctx α where
  fm := fm
  meths := [("any", false, marksFn fm), ("is_empty", false, qualityFn fm)]
def labelsAnyFn := callFn (labelsCtx fm) "PostLabels" Src.labelsAny
def unionFn := callFn { fm } "VideoQualityLabels" Src.qualityUnion

theorem marks_run (m : Marks) (s : Env α) : marksFn fm [.val m.enc] s = .ok (.bool m.any) s := by
  obtain ⟨a, b, c⟩ := m
  cases a <;> cases b <;> cases c <;> simp [marksFn, rust, Src.ineligibleAny, Marks.enc, Marks.any]
theorem quality_run (q : Quality) (s : Env α) : qualityFn fm [.val q.enc] s = .ok (.bool q.isEmpty) s := by
  obtain ⟨a, b, c⟩ := q
  cases a <;> cases b <;> cases c <;> simp [qualityFn, rust, Src.qualityEmpty, Quality.enc, Quality.isEmpty]
/-- **The parsed `PostLabels::any`.** -/
theorem labels_run (l : Labels) (s : Env α) : labelsAnyFn fm [.val l.enc] s = .ok (.bool l.any) s := by
  have a := marks_run fm l.marks
  have b := quality_run fm l.quality
  obtain ⟨m, n, q⟩ := l
  simp only [Marks.enc, Quality.enc] at a b
  cases ha : m.any <;> cases n <;> cases hb : q.isEmpty <;>
    simp [labelsAnyFn, labelsCtx, rust, Src.labelsAny, Labels.enc, Labels.any, Marks.enc, Quality.enc, a, b, ha, hb]
/-- **The parsed `VideoQualityLabels::union`.** -/
theorem union_run (a b : Quality) (s : Env α) : unionFn fm [.val a.enc, .val b.enc] s = .ok (a.union b).enc s := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  cases a1 <;> cases a2 <;> cases a3 <;> simp [unionFn, rust, Src.qualityUnion, Quality.enc, Quality.union]

end RequestPathProof
