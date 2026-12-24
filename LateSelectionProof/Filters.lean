import LateSelectionProof.Context

/-!
The parsed `filter` of the first four late filters, on any posts whose fields can be found by name. The proofs are those of `Bridge.Filters`,
`Bridge.Filters2` and `Bridge.Stateful`, which are about another encoding of a post. The loop rule, the maps from keys to places and the parsed functions
that the filters call are theirs.
-/
namespace LateSelectionProof
open Bridge SelectorProof
open PageProof (queryV)
variable {F : Type}
set_option linter.unusedSimpArgs false

abbrev encs (ps : List (Late F)) : Val F := .list (ps.map Late.enc)
/-- A `FilterResult`. -/
def filterV (r : List (Late F) × List (Late F)) : Val F := .struct "FilterResult" [("kept", encs r.1), ("removed", encs r.2)]
@[rust] theorem coerce_filterV (n : String) (as : Rs) (r : List (Late F) × List (Late F)) : coerce (.ty n as) (filterV r) = filterV r := rfl

/-- What a filter keeps and removes that looks at one post at a time. Both lists are in the order of the input. -/
def splits (p : Late F → Bool) (cs : List (Late F)) : List (Late F) × List (Late F) := (cs.filter p, cs.filter fun c => !p c)

theorem split_late (cs : List (Late F)) (p d : Late F → Bool) (f : Fun F) (s : Env F) (hd : ∀ c, d c = !p c)
    (h : ∀ c ∈ cs, f [c.enc] s = .ok (.bool (d c)) s) :
    splitF f (cs.map Late.enc) s = .ok ((splits p cs).2.map Late.enc, (splits p cs).1.map Late.enc) s := by
  rw [splitF_eq f _ d s cs h]
  simp [splits, funext hd]

/-! ## Three filters that look at one post -/

/-- `VFFilter` keeps a post without an action. -/
def Late.visible (p : Late F) : Bool := p.facts.visibility_action.all fun a => !dropAction a.1
def Late.wanted (p : Late F) : Bool := !p.facts.drop_ancillary_posts.getD false
def Late.noVideoAbove (p : Late F) : Bool := p.facts.ancestor_has_video != some true

section
variable (fm : FloatModel F) (fs : List (String × Val F)) (cs : List (Late F)) (s : Env F)

theorem vf_run : vfFn fm [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV (splits Late.visible cs)) s := by
  simp [vfFn, Bridge.Src.vfFilter, rust, me, encs]
  rw [split_late cs Late.visible (fun c => c.facts.visibility_action.any fun a => dropAction a.1)]
  · simp [rust, filterV, encs]
  · intro c; cases h : c.facts.visibility_action <;> simp [Late.visible, h]
  · intro c _
    cases h : c.facts.visibility_action with
    | none => simp [rust, h]
    | some a => simp [rust, h, shouldDrop_eq fm a _ (c.has.known a h)]

theorem ancillary_run : ancillaryFn fm [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV (splits Late.wanted cs)) s := by
  simp [ancillaryFn, Bridge.Src.ancillaryVfFilter, rust, me, encs]
  rw [split_late cs Late.wanted (·.facts.drop_ancillary_posts.getD false)]
  · simp [rust, filterV, encs]
  · intro c; simp [Late.wanted]
  · intro c _; simp [rust]

theorem ancestor_run : ancestorFn fm [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV (splits Late.noVideoAbove cs)) s := by
  simp [ancestorFn, Bridge.Src.ancestorVideoFilter, rust, me, encs]
  rw [split_late cs Late.noVideoAbove (·.facts.ancestor_has_video == some true)]
  · simp [rust, filterV, encs]
  · intro c; simp [Late.noVideoAbove, bne]
  · intro c _; simp [rust]
end

/-! ## One post per conversation -/

/-- The score as the filter reads it. **A missing score is 0 here.** `select` reads it as negative infinity (`TopKProof.scoreOf`). -/
def Late.scoreIn (fm : FloatModel F) (p : Late F) : F := p.facts.score.getD (fm.lit 0 1)

/-- `kept` and `removed` after one more post. A later post wins only with a strictly higher score, and then takes the place of the earlier one. -/
def dedupStep (fm : FloatModel F) (t : List (Late F) × List (Late F)) (c : Late F) : List (Late F) × List (Late F) :=
  match t.1.findIdx? (·.convo == c.convo) with
  | none => (t.1 ++ [c], t.2)
  | some i => match t.1[i]? with
    | none => t
    | some old => if fm.lt (old.scoreIn fm) (c.scoreIn fm) then (t.1.set i c, t.2 ++ [old]) else (t.1, t.2 ++ [c])
def dedup (fm : FloatModel F) (cs : List (Late F)) : List (Late F) × List (Late F) := cs.foldl (dedupStep fm) ([], [])

/-- The post as `Bridge` has it, with the five fields that this filter reads. -/
def Late.cand (p : Late F) : Cand F :=
  { tweet_id := p.facts.tweet_id, author_id := 0, retweeted_tweet_id := p.facts.retweeted_tweet_id, ancestors := p.facts.ancestors, score := p.facts.score }
theorem cand_convo (p : Late F) : Bridge.convo p.cand = p.convo := rfl
theorem cand_score (fm : FloatModel F) (p : Late F) : Bridge.scoreOf fm p.cand = p.scoreIn fm := rfl
/-- **It is the step of `Bridge.dedupConversation_source`.** -/
theorem dedup_bridge (fm : FloatModel F) (cs : List (Late F)) :
    (cs.map Late.cand).foldl (convoStep fm) ([], []) = ((dedup fm cs).1.map Late.cand, (dedup fm cs).2.map Late.cand) := by
  suffices ∀ t : List (Late F) × List (Late F), (cs.map Late.cand).foldl (convoStep fm) (t.1.map Late.cand, t.2.map Late.cand) =
      ((cs.foldl (dedupStep fm) t).1.map Late.cand, (cs.foldl (dedupStep fm) t).2.map Late.cand) from this ([], [])
  induction cs with
  | nil => intro t; rfl
  | cons c cs ih =>
    intro t
    simp only [List.map_cons, List.foldl_cons]
    rw [← ih]
    congr 1
    simp only [convoStep, dedupStep, List.findIdx?_map, Function.comp_def, cand_convo, List.getElem?_map]
    cases t.1.findIdx? (·.convo == c.convo) with
    | none => simp
    | some i =>
      cases h : t.1[i]? with
      | none => simp [h]
      | some old =>
        dsimp only
        rw [h, Option.map_some]
        dsimp only
        by_cases l : fm.lt (old.scoreIn fm) (c.scoreIn fm) = true
        · rw [ite_eq_left l, ite_eq_left (show fm.lt (scoreOf fm old.cand) (scoreOf fm c.cand) = true from l)]; simp [List.map_set]
        · rw [ite_eq_right l, ite_eq_right (show ¬fm.lt (scoreOf fm old.cand) (scoreOf fm c.cand) = true from l)]; simp

theorem late_original (fm : FloatModel F) (p : Late F) (s : Env F) : originalFn fm [.val p.enc] s = .ok (u64 p.original) s := by
  unfold Late.original
  cases h : p.facts.retweeted_tweet_id <;> simp [originalFn, rust, Bridge.Src.getOriginalTweetId, h]
theorem late_convo (fm : FloatModel F) (p : Late F) (s : Env F) : convoFn fm [.val p.enc] s = .ok (u64 p.convo) s := by
  have hm := minInt_u64 (F := F) p.facts.ancestors
  unfold Late.convo
  cases h : p.facts.ancestors.min? <;> simp [convoFn, rust, Bridge.Src.getConversationId, h, hm, late_original, u64]

/-- The map from conversation to place and score, read off the kept posts. -/
abbrev entries (fm : FloatModel F) (ks : List (Late F)) : List (Val F × Val F) := ent fm 0 (ks.map Late.cand)

def dedupEnv (fm : FloatModel F) (fs : List (String × Val F)) (cs : List (Late F)) (t : List (Late F) × List (Late F)) : Env F :=
  [("best_per_convo", .map (entries fm t.1)), ("removed", encs t.2), ("kept", encs t.1), ("candidates", encs cs), ("_query", queryV fs), ("self", me)]

theorem dedup_run (fm : FloatModel F) (fs : List (String × Val F)) (cs : List (Late F)) (s : Env F) :
    dedupFn fm [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV (dedup fm cs)) s := by
  simp [dedupFn, Bridge.Src.dedupConversationFilter, rust, me, encs]
  rw [show [("best_per_convo", .map []), ("removed", .list []), ("kept", .list []), ("candidates", .list (cs.map Late.enc)), ("_query", queryV fs),
      ("self", .ctor "Self" [])] = dedupEnv fm fs cs ([], []) from rfl,
    forLoop_inv' (st := dedupEnv fm fs cs) (step := dedupStep fm) (Inv := fun _ _ => True)]
  · simp [rust, dedupEnv, filterV, dedup, encs]
  · rintro ⟨ks, rs⟩ c l _
    refine ⟨.inl ?_, trivial⟩
    have hk := keysOk_u64 fm ((ks.map Late.cand).map Bridge.convo) c.convo
    rw [← ent_keys fm 0] at hk
    have find : (ks.map Late.cand).findIdx? (Bridge.convo · == c.convo) = ks.findIdx? (·.convo == c.convo) := by
      rw [List.findIdx?_map]; rfl
    simp only [dedupStep]
    cases h : ks.findIdx? (·.convo == c.convo) with
    | none =>
      have hl := ent_none fm _ 0 _ (find.trans h)
      have ha := ent_append fm 0 (ks.map Late.cand) c.cand
      rw [cand_convo, cand_score] at ha
      rw [Nat.zero_add, List.length_map] at ha
      simp [rust, dedupEnv, encs, entries, me, late_convo, hk, hl, ha, Late.scoreIn]
    | some i =>
      have hi : i < ks.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
      have ho := List.getElem?_eq_getElem hi
      obtain ⟨hl, hs⟩ := ent_some fm _ 0 i _ ks[i].cand (find.trans h) (by rw [List.getElem?_map, ho]; rfl)
      replace hs := hs c.cand rfl
      have hr : List.range 2 = [0, 1] := rfl
      rw [← List.map_set] at hs
      simp only [Nat.zero_add, cand_score, Late.scoreIn] at hl hs
      simp only [ho, Late.scoreIn]
      by_cases hc : fm.lt (ks[i].facts.score.getD (fm.lit 0 1)) (c.facts.score.getD (fm.lit 0 1)) = true
      · simp [rust, dedupEnv, encs, entries, me, late_convo, hk, hl, hs, hc, hi, hr]
      · simp [rust, dedupEnv, encs, entries, me, late_convo, hk, hl, hc, hr]
  · trivial
end LateSelectionProof
