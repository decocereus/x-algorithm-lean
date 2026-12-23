import FiveProof.Request
import LateSelectionProof.Run
import LateSelectionProof.Stage

/-!
The five late filters inside a whole Phoenix request.

The parsed constructor of `PhoenixCandidatePipeline` lists the filters after the selection. `lateLeaves` answers the runner's questions to these five with
their own parsed texts, by type name: `enable`, and `Filter::run` around `filter`. It is a definition and not a hypothesis. The other components stay arbitrary.
-/
namespace LateSelectionProof
open Bridge SelectorProof
open PageProof (queryV)
open TopKProof (Request)
open FiveProof (Whole Outer Fits Passed Selected wanted whole Components History Run Arrives queryFields)
open AttachProof (Dials RankSetting)
open WiringProof (Built Within phoenix)
variable {F : Type}

/-! ## The filters by type name -/

/-- A filter: its parsed `enable` and its parsed `filter`. -/
structure Late.Filter (F : Type) where
  on : List (Arg F) → Env F → Res F (Val F)
  filter : List (Arg F) → Env F → Res F (Val F)

/-- **The parsed text for each type name.** -/
def lateFilter (fm : FloatModel F) (P : Picker F) : String → Option (Late.Filter F)
  | "VFFilter" => some ⟨alwaysFn fm, vfFn fm⟩
  | "AncillaryVFFilter" => some ⟨alwaysFn fm, ancillaryFn fm⟩
  | "AncestorVideoFilter" => some ⟨ancestorOnFn fm, ancestorFn fm⟩
  | "DedupConversationFilter" => some ⟨alwaysFn fm, dedupFn fm⟩
  | "VideoCarouselFilter" => some ⟨carouselOnFn fm, carouselFn fm P⟩
  | _ => none

/-- A finished call as an answer in the runner. -/
def answer {α : Type} (r : Res F (Val F)) (read : Val F → Option α) : Run F α := match r with
  | .ok v _ => match read v with
    | some a => fun _ => .ok a []
    | none => fun _ => .stuck
  | .panic => fun _ => .panic []
  | _ => fun _ => .stuck

/-- The two lists of a `FilterResult`. -/
def pairOf : Val F → Option (List (Val F) × List (Val F))
  | .struct "FilterResult" [("kept", .list a), ("removed", .list b)] => some (a, b)
  | _ => none

theorem answer_ok {α : Type} {v : Val F} {read : Val F → Option α} {a : α} (h : read v = some a) (s : Env F) (u : History F) : 
    answer (.ok v s) read u = StageProof.Out.ok a [] := by
  unfold answer; dsimp only; rw [h]
theorem answer_panic {α : Type} (read : Val F → Option α) (u : History F) : answer (.panic : Res F (Val F)) read u = StageProof.Out.panic [] := rfl

/-- **The components `L`, with the five late filters answered by their parsed texts.** Statistics and tracing (`meters`) may depend on all that happened. -/
def lateLeaves (fm : FloatModel F) (P : Picker F) (meters : History F → Meters F) (L : Components F) : Components F := { L with
  filterOn := fun k q => match lateFilter fm P k.type with
    | some f => answer (f.on [.val me, .val q.enc] []) FiveProof.boolOf
    | none => L.filterOn k q
  filterRun := fun k q cs stage => match lateFilter fm P k.type with
    | some f => fun h => answer ((meters h).run fm f.filter [.val me, .val q.enc, .val (.list cs), .val (ctorV stage)] []) pairOf h
    | none => L.filterRun k q cs stage }

theorem late_filterOn {fm : FloatModel F} {P : Picker F} (meters : History F → Meters F) (L : Components F) {k : Built} {f : Late.Filter F}
    (known : lateFilter fm P k.type = some f) (q : AttachProof.Query F) :
    (lateLeaves fm P meters L).filterOn k q = answer (f.on [.val me, .val q.enc] []) FiveProof.boolOf := by
  simp only [lateLeaves, known]
theorem late_filterRun {fm : FloatModel F} {P : Picker F} (meters : History F → Meters F) (L : Components F) {k : Built} {f : Late.Filter F}
    (known : lateFilter fm P k.type = some f) (q : AttachProof.Query F) (cs : List (Val F)) (stage : String) (h : History F) :
    (lateLeaves fm P meters L).filterRun k q cs stage h =
      answer ((meters h).run fm f.filter [.val me, .val q.enc, .val (.list cs), .val (ctorV stage)] []) pairOf h := by
  simp only [lateLeaves, known]
theorem live_filterOn (X : Outer F) (b : OutcomeProof.Built) (past : History F → OutcomeProof.Past F) (L : Components F) : (X.live b past L).filterOn = L.filterOn := rfl
theorem live_filterRun (X : Outer F) (b : OutcomeProof.Built) (past : History F → OutcomeProof.Past F) (L : Components F) : (X.live b past L).filterRun = L.filterRun := rfl

/-- The kernel reads the order of the five from the text of the constructor. -/
theorem late_filters_listed : ∃ a b c d e : Built, phoenix.postFilters = [a, b, c, d, e] ∧ a.type = "VFFilter" ∧ b.type = "AncillaryVFFilter" ∧
    c.type = "AncestorVideoFilter" ∧ d.type = "DedupConversationFilter" ∧ e.type = "VideoCarouselFilter" :=
  ⟨phoenix.postFilters[0]'(by decide +kernel), phoenix.postFilters[1]'(by decide +kernel), phoenix.postFilters[2]'(by decide +kernel),
    phoenix.postFilters[3]'(by decide +kernel), phoenix.postFilters[4]'(by decide +kernel), by decide +kernel⟩

/-! ## One turn of the runner's loop -/

abbrev lateStage : String := "PipelineStage::PostSelectionFilter"
/-- Both lists as values. -/
def both (t : List (Late F) × List (Late F)) : List (Val F) × List (Val F) := (t.1.map Late.enc, t.2.map Late.enc)
theorem pairOf_filterV (r : List (Late F) × List (Late F)) : pairOf (filterV r) = some (both r) := rfl

section
variable {X : Outer F} {b : OutcomeProof.Built} {past : History F → OutcomeProof.Past F} {P : Picker F} {meters : History F → Meters F} {L : Components F}
variable {on : Built → AttachProof.Query F → Bool} {q : AttachProof.Query F}

theorem late_on (ho : ∀ k q, RunnerProof.Gives ((X.live b past (lateLeaves X.fm P meters L)).filterOn k q) (on k q)) {k : Built} {f : Late.Filter F}
    (known : lateFilter X.fm P k.type = some f) {o : Bool} (e : f.on [.val me, .val q.enc] [] = .ok (.bool o) []) : on k q = o := by
  refine (ho k q [] o [] ?_).symm
  rw [live_filterOn, late_filterOn meters L known, e]
  exact answer_ok (read := FiveProof.boolOf) rfl _ _

/-- The first filter of a list, and the others on what it left. -/
theorem fold_late (ho : ∀ k q, RunnerProof.Gives ((X.live b past (lateLeaves X.fm P meters L)).filterOn k q) (on k q)) {k : Built} {ks : List Built}
    {f : Late.Filter F} (known : lateFilter X.fm P k.type = some f) {o : Bool} (e : f.on [.val me, .val q.enc] [] = .ok (.bool o) [])
    {g : List (Late F) → List (Late F) × List (Late F)} {t : List (Late F) × List (Late F)}
    (run : o = true → ∀ s, f.filter [.val me, .val (queryV (queryFields q)), .val (encs t.1)] s = .ok (filterV (g t.1)) s) (small : (g t.1).1.length + (g t.1).2.length < 2 ^ 64)
    {h u : History F} {out : List (Val F) × List (Val F)}
    (x : Within h u (((k :: ks).filter (on · q)).foldlM ((X.live b past (lateLeaves X.fm P meters L)).filterStep q lateStage) (both t)) out) :
    Within h u ((ks.filter (on · q)).foldlM ((X.live b past (lateLeaves X.fm P meters L)).filterStep q lateStage) (both (turn o g t))) out := by
  rw [List.filter_cons, late_on ho known e] at x
  cases o with
  | false => exact x
  | true =>
    simp only [ite_true, List.foldlM_cons] at x
    obtain ⟨mid, x1, x2⟩ := x.bind
    obtain ⟨r, y1, y2⟩ := x1.bind
    obtain ⟨before, inner, _, _, z⟩ := y1.call.2
    rw [live_filterRun, late_filterRun meters L known] at z
    have z : answer ((meters (h ++ before)).run X.fm f.filter [.val me, .val q.enc, .val (encs t.1), .val (ctorV lateStage)] []) pairOf (h ++ before) = StageProof.Out.ok r inner := z
    have done := run_ends (meters (h ++ before)) X.fm f.filter (queryFields q) lateStage t.1 (g t.1) small (run rfl) []
    rw [← FiveProof.query_enc] at done
    rcases done with done | done <;> rw [done] at z
    · rw [answer_ok (pairOf_filterV _)] at z
      injection z with z _
      subst z
      rw [y2.pure] at x2
      have m : both (turn true g t) = ((both (g t.1)).1, (both t).2 ++ (both (g t.1)).2) := by simp [both, turn]
      rw [m]; exact x2
    · rw [answer_panic] at z; cases z

/-- What the five filters read of the request in the terms of `Stage.lean`. -/
def rules (P : Picker F) (fs : List (String × Val F)) (r : Request F) (noVideos : Bool) (k : Tuning F) (pick : List (Late F) → List (Late F) → List (Late F)) : Rules F :=
  { request := r, noVideos, tuning := k, excluded := P.excluded (queryV fs), pick }

theorem small_split {f : List (Late F) → List (Late F) × List (Late F)} (h : ∀ cs, ((f cs).1 ++ (f cs).2).Perm cs) {cs : List (Late F)} (n : cs.length < 2 ^ 64) :
    (f cs).1.length + (f cs).2.length < 2 ^ 64 := by
  have := (h cs).length_eq; rw [List.length_append] at this; omega
theorem small_turn {o : Bool} {f : List (Late F) → List (Late F) × List (Late F)} (h : ∀ cs, ((f cs).1 ++ (f cs).2).Perm cs) {t : List (Late F) × List (Late F)}
    (n : t.1.length < 2 ^ 64) : (turn o f t).1.length < 2 ^ 64 := by
  cases o
  · exact n
  · have := small_split h n; show (f t.1).1.length < _; omega

/-- **The runner's loop over the published late filters** leaves what `Rules.after` says, if it returns. `hs` are the posts after the late hydrators. -/
theorem runner_late (ho : ∀ k q, RunnerProof.Gives ((X.live b past (lateLeaves X.fm P meters L)).filterOn k q) (on k q)) {ps : List (String × Val F)} {r : Request F}
    {noVideos : Bool} {k : Tuning F} {cell : Option (Val F)} (a : Asks (queryFields q) ps r noVideos k cell) {pick : List (Late F) → List (Late F) → List (Late F)}
    (p : Picks P (queryFields q) k pick) (hs : List (Late F)) (n : hs.length < 2 ^ 64) {h u : History F} {out : List (Val F) × List (Val F)}
    (x : Within h u ((phoenix.postFilters.filter (on · q)).foldlM ((X.live b past (lateLeaves X.fm P meters L)).filterStep q lateStage) (hs.map Late.enc, [])) out) :
    out = both ((rules P (queryFields q) r noVideos k pick).after X.fm hs) := by
  obtain ⟨k1, k2, k3, k4, k5, list, t1, t2, t3, t4, t5⟩ := late_filters_listed
  rw [list, show ((hs.map Late.enc, []) : List (Val F) × List (Val F)) = both (hs, []) from rfl] at x
  have n1 := small_turn (o := true) (splits_perm Late.visible) (t := (hs, [])) n
  have n2 := small_turn (o := true) (splits_perm Late.wanted) n1
  have n3 := small_turn (o := noVideos) (splits_perm Late.noVideoAbove) n2
  have n4 := small_turn (o := true) (dedup_perm X.fm) n3
  replace x := fold_late ho (o := true) (g := splits Late.visible) (known := by rw [t1]; rfl) (always_run (fs := queryFields q) X.fm []) (fun _ s => vf_run X.fm _ _ s)
    (small_split (splits_perm _) n) x
  replace x := fold_late ho (o := true) (g := splits Late.wanted) (known := by rw [t2]; rfl) (always_run (fs := queryFields q) X.fm []) (fun _ s => ancillary_run X.fm _ _ s)
    (small_split (splits_perm _) n1) x
  replace x := fold_late ho (o := noVideos) (g := splits Late.noVideoAbove) (known := by rw [t3]; rfl) (ancestorOn_run X.fm a []) (fun _ s => ancestor_run X.fm _ _ s)
    (small_split (splits_perm _) n2) x
  replace x := fold_late ho (o := true) (g := dedup X.fm) (known := by rw [t4]; rfl) (always_run (fs := queryFields q) X.fm []) (fun _ s => dedup_run X.fm _ _ s)
    (small_split (dedup_perm _) n3) x
  replace x := fold_late ho (o := r.carousel) (g := fun cs => ((rules P (queryFields q) r noVideos k pick).step cs).1) (known := by rw [t5]; rfl) (carouselOn_run X.fm a [])
    (fun _ s => carousel_run a p _ s) (small_split (step_perm _) n4) x
  exact x.pure
end
end LateSelectionProof
