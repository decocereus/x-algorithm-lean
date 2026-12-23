import EarlySelectionProof.Filters
import WiringProof.Published

/-!
The filters before the scorers, inside the runner.

The parsed constructor of `PhoenixCandidatePipeline` lists 22 of them. `earlyLeaves` answers the runner's questions to three of the 22 with their own parsed texts, by type
name. It is a definition and not a hypothesis. The other 19 are arbitrary programs. All that is asked of them is `Thins`: what one keeps is some of what it
got, in the same order and unchanged.

`Filter::run` is not parsed here. It calls `filter`, sends counts to statistics and tracing, and gives back what `filter` gave. `Wrap` says for each call whether it does
that, panics or waits forever.
-/
namespace EarlySelectionProof
open Bridge SelectorProof
open PageProof (queryV)
open FiveProof (Whole Outer Components History Run queryFields)
open WiringProof (Built Within phoenix)
variable {F : Type}
set_option linter.unusedSimpArgs false

/-! ## The three filters by type name -/

/-- A filter: its parsed `enable` and its parsed `filter`. -/
structure Parsed (F : Type) where
  on : List (Arg F) → Env F → Res F (Val F)
  filter : List (Arg F) → Env F → Res F (Val F)

abbrev dropName : String := "DropDuplicatesFilter"
abbrev oonName : String := "OONRetweetReplyFilter"
abbrev retweetName : String := "RetweetDeduplicationFilter"

/-- **The parsed text for each of the three names.** -/
def earlyFilter (fm : FloatModel F) (t : String) : Option (Parsed F) :=
  if t = dropName then some ⟨alwaysFn fm, dropFn fm⟩
  else if t = oonName then some ⟨alwaysFn fm, oonFn fm⟩
  else if t = retweetName then some ⟨alwaysFn fm, retweetFn fm⟩
  else none

theorem early_drop (fm : FloatModel F) : earlyFilter fm dropName = some ⟨alwaysFn fm, dropFn fm⟩ := by simp [earlyFilter, dropName, oonName, retweetName]
theorem early_oon (fm : FloatModel F) : earlyFilter fm oonName = some ⟨alwaysFn fm, oonFn fm⟩ := by simp [earlyFilter, dropName, oonName, retweetName]
theorem early_retweet (fm : FloatModel F) : earlyFilter fm retweetName = some ⟨alwaysFn fm, retweetFn fm⟩ := by simp [earlyFilter, dropName, oonName, retweetName]
theorem early_other (fm : FloatModel F) {t : String} (a : t ≠ dropName) (b : t ≠ oonName) (c : t ≠ retweetName) : earlyFilter fm t = none := by
  simp [earlyFilter, a, b, c]

/-- **The constructor lists the three, in this order**, among 22 filters. The kernel reads the names from its text. -/
theorem early_listed : (phoenix.filters.map (·.type)).filter (· ∈ [dropName, oonName, retweetName]) = [dropName, oonName, retweetName] ∧
    phoenix.filters.length = 22 ∧ (phoenix.filters.map (·.type)).head? = some dropName := by decide +kernel
/-- The text of `enable` that `WiringProof.table_is_text` finds for the three is the default of the trait. -/
theorem early_enabled : (phoenix.filters.filter fun k => k.type ∈ [dropName, oonName, retweetName]).map (fun k => (WiringProof.condition k).map (·.enable)) =
    [some Activation.Src.defaultFilter, some Activation.Src.defaultFilter, some Activation.Src.defaultFilter] := by decide +kernel
theorem drop_listed : ∃ k ∈ phoenix.filters, k.type = dropName := by decide +kernel
theorem retweet_listed : ∃ k ∈ phoenix.filters, k.type = retweetName := by decide +kernel

/-! ## The components -/

/-- A finished call as an answer in the runner. -/
def answer {α : Type} (r : Res F (Val F)) (read : Val F → Option α) : Run F α := match r with
  | .ok v _ => match read v with
    | some a => fun _ => .ok a []
    | none => fun _ => .stuck
  | .panic => fun _ => .panic []
  | _ => fun _ => .stuck
theorem answer_ok {α : Type} {v : Val F} {read : Val F → Option α} {a : α} (h : read v = some a) (s : Env F) (u : History F) :
    answer (.ok v s) read u = StageProof.Out.ok a [] := by
  unfold answer; dsimp only; rw [h]

/-- The two lists of a `FilterResult`. -/
def pairOf : Val F → Option (List (Val F) × List (Val F))
  | .struct "FilterResult" [("kept", .list a), ("removed", .list b)] => some (a, b)
  | _ => none
theorem pairOf_filterV (r : List (Early F) × List (Early F)) : pairOf (filterV r) = some (r.1.map Early.enc, r.2.map Early.enc) := rfl

/-- What `Filter::run` does around `filter` in one call: it passes the result on, or statistics or tracing panic or never return. -/
inductive Wrap | passes | panics | waits
def Wrap.around {α : Type} (w : Wrap) (m : Run F α) : Run F α := match w with
  | .passes => m
  | .panics => fun _ => .panic []
  | .waits => fun _ => .never []
theorem Wrap.ok {α : Type} {w : Wrap} {m : Run F α} {h u : History F} {a : α} (x : w.around m h = StageProof.Out.ok a u) : m h = StageProof.Out.ok a u := by
  cases w with
  | passes => exact x
  | panics =>
    have x : (StageProof.Out.panic [] : StageProof.Out (AttachProof.Query F) (Val F) Built α) = .ok a u := x
    cases x
  | waits =>
    have x : (StageProof.Out.never [] : StageProof.Out (AttachProof.Query F) (Val F) Built α) = .ok a u := x
    cases x

/-- **The components `L`, with the three filters answered by their parsed texts.** What the wrapper does may depend on all that happened. -/
def earlyLeaves (fm : FloatModel F) (wrap : Built → History F → Wrap) (L : Components F) : Components F := { L with
  filterOn := fun k q => match earlyFilter fm k.type with
    | some f => answer (f.on [.val me, .val q.enc] []) FiveProof.boolOf
    | none => L.filterOn k q
  filterRun := fun k q cs stage => match earlyFilter fm k.type with
    | some f => fun h => (wrap k h).around (answer (f.filter [.val me, .val q.enc, .val (.list cs)] []) pairOf) h
    | none => L.filterRun k q cs stage }

abbrev filterStage : String := "PipelineStage::Filter"

/-- **What is asked of the other 19 filters.** If a call comes back, the posts it kept are some of those it got, in the same order and unchanged. Nothing is said about
which ones, about what it calls, or about whether it is on. All 19 published texts end in `partition` or return their list, but no theorem here is about those texts. -/
def Thins (fm : FloatModel F) (L : Components F) : Prop := ∀ k ∈ phoenix.filters, earlyFilter fm k.type = none →
  ∀ q cs h r u, L.filterRun k q cs filterStage h = StageProof.Out.ok r u → r.1.Sublist cs

theorem live_filterOn (X : Outer F) (b : OutcomeProof.Built) (past : History F → OutcomeProof.Past F) (L : Components F) : (X.live b past L).filterOn = L.filterOn := rfl
theorem live_filterRun (X : Outer F) (b : OutcomeProof.Built) (past : History F → OutcomeProof.Past F) (L : Components F) : (X.live b past L).filterRun = L.filterRun := rfl

/-! ## One filter -/

section
variable {X : Outer F} {b : OutcomeProof.Built} {past : History F → OutcomeProof.Past F} {wrap : Built → History F → Wrap} {L : Components F}
variable {on : Built → AttachProof.Query F → Bool} {q : AttachProof.Query F}

/-- The three are on in every request. -/
theorem early_on (ho : ∀ k q, RunnerProof.Gives ((X.live b past (earlyLeaves X.fm wrap L)).filterOn k q) (on k q)) {k : Built} {f : Parsed F}
    (known : earlyFilter X.fm k.type = some f) (e : f.on [.val me, .val (queryV (queryFields q))] [] = .ok (.bool true) []) : on k q = true := by
  refine (ho k q [] true [] ?_).symm
  rw [live_filterOn]
  simp only [earlyLeaves, known]
  rw [FiveProof.query_enc, e]
  exact answer_ok (read := FiveProof.boolOf) rfl _ _

/-- A call that came back gave what the parsed `filter` gives. -/
theorem early_gave {k : Built} {f : Parsed F} (known : earlyFilter X.fm k.type = some f) {cs : List (Early F)} {out : List (Early F) × List (Early F)}
    (run : f.filter [.val me, .val (queryV (queryFields q)), .val (.list (cs.map Early.enc))] [] = .ok (filterV out) []) {h u : History F} {r : List (Val F) × List (Val F)}
    (z : (earlyLeaves X.fm wrap L).filterRun k q (cs.map Early.enc) filterStage h = StageProof.Out.ok r u) : r = (out.1.map Early.enc, out.2.map Early.enc) := by
  simp only [earlyLeaves, known] at z
  have z := Wrap.ok z
  rw [FiveProof.query_enc, run, answer_ok (pairOf_filterV _)] at z
  injection z with z _
  exact z.symm

/-- **One turn of the runner's loop over the filters**, whichever of the 22 it is. -/
theorem early_step (thin : Thins X.fm L) {allow rootOnly : Bool} (sw : Replies q.req.base.params allow rootOnly) {k : Built} (mine : k ∈ phoenix.filters)
    {es : List (Early F)} {d : List (Val F)} {h t : History F} {out : List (Val F) × List (Val F)}
    (x : Within h t ((X.live b past (earlyLeaves X.fm wrap L)).filterStep q filterStage (es.map Early.enc, d) k) out) :
    ∃ ds : List (Early F), out.1 = ds.map Early.enc ∧ Came es ds ∧ (k.type = dropName → (ds.map Early.id).Nodup) ∧ (k.type = retweetName → (ds.map Early.original).Nodup) := by
  obtain ⟨r, x1, x2⟩ := x.bind
  obtain ⟨before, inner, _, _, z⟩ := x1.call.2
  rw [live_filterRun] at z
  have first : out.1 = r.1 := (congrArg Prod.fst x2.pure).trans rfl
  rw [first]
  by_cases a : k.type = dropName
  · have e := early_gave (q := q) (f := ⟨alwaysFn X.fm, dropFn X.fm⟩) (by rw [a]; exact early_drop X.fm) (drop_run X.fm (queryFields q) es []) z
    refine ⟨(firsts Early.id es).1, congrArg Prod.fst e, firsts_came Early.id Whole.id (fun _ => rfl) es, fun _ => firsts_distinct Early.id Whole.id (fun _ => rfl) es, fun n => ?_⟩
    exact absurd (a.symm.trans n) (by simp [dropName, retweetName])
  by_cases c : k.type = retweetName
  · have e := early_gave (q := q) (f := ⟨alwaysFn X.fm, retweetFn X.fm⟩) (by rw [c]; exact early_retweet X.fm) (retweet_run X.fm (queryFields q) es []) z
    exact ⟨(firsts Early.original es).1, congrArg Prod.fst e, firsts_came Early.original Whole.original (fun _ => rfl) es, fun n => absurd n a,
      fun _ => firsts_distinct Early.original Whole.original (fun _ => rfl) es⟩
  by_cases o : k.type = oonName
  · have e := early_gave (q := q) (f := ⟨alwaysFn X.fm, oonFn X.fm⟩) (by rw [o]; exact early_oon X.fm) (oon_run X.fm (query_params q) sw es []) z
    exact ⟨es.filter (Early.passes allow rootOnly), congrArg Prod.fst e, Came.of_sublist List.filter_sublist, fun n => absurd n a, fun n => absurd n c⟩
  · have none_ := early_other X.fm a o c
    simp only [earlyLeaves, none_] at z
    obtain ⟨ds, s, e⟩ := List.sublist_map_iff.mp (thin k mine none_ _ _ _ _ _ z)
    exact ⟨ds, e, Came.of_sublist s, fun n => absurd n a, fun n => absurd n c⟩

/-! ## All of them -/

/-- The runner's loop over any of the listed filters, in any order. **What one of the two deduplicating filters makes distinct stays distinct**, because no later filter
adds a post or writes an id. -/
theorem early_loop (thin : Thins X.fm L) {allow rootOnly : Bool} (sw : Replies q.req.base.params allow rootOnly) {h t : History F} {out : List (Val F) × List (Val F)} :
    ∀ (ks : List Built), (∀ k ∈ ks, k ∈ phoenix.filters) → ∀ (es : List (Early F)) (d : List (Val F)),
      Within h t (ks.foldlM ((X.live b past (earlyLeaves X.fm wrap L)).filterStep q filterStage) (es.map Early.enc, d)) out →
      ∃ ds : List (Early F), out.1 = ds.map Early.enc ∧ Came es ds ∧ ((∃ k ∈ ks, k.type = dropName) → (ds.map Early.id).Nodup) ∧
        ((∃ k ∈ ks, k.type = retweetName) → (ds.map Early.original).Nodup)
  | [], _, es, d, x => by
    have e := x.pure
    exact ⟨es, congrArg Prod.fst e, Came.refl es, fun ⟨_, m, _⟩ => (by cases m), fun ⟨_, m, _⟩ => (by cases m)⟩
  | k :: ks, mine, es, d, x => by
    rw [List.foldlM_cons] at x
    obtain ⟨mid, x1, x2⟩ := x.bind
    obtain ⟨as, e1, c1, i1, o1⟩ := early_step thin sw (mine k (by simp)) x1
    obtain ⟨m1, m2⟩ := mid
    have e1 : m1 = as.map Early.enc := e1
    subst e1
    obtain ⟨ds, e2, c2, i2, o2⟩ := early_loop thin sw ks (fun k m => mine k (by simp [m])) as m2 x2
    refine ⟨ds, e2, c1.trans c2, fun ⟨k', m, n⟩ => ?_, fun ⟨k', m, n⟩ => ?_⟩
    · rcases List.mem_cons.mp m with e | m
      · exact c2.ids (i1 (e ▸ n))
      · exact i2 ⟨k', m, n⟩
    · rcases List.mem_cons.mp m with e | m
      · exact c2.originals (o1 (e ▸ n))
      · exact o2 ⟨k', m, n⟩

/-- **The runner's loop over the published filters.** Whatever posts it starts with, what it leaves has no id twice and no original twice. -/
theorem runner_early (ho : ∀ k q, RunnerProof.Gives ((X.live b past (earlyLeaves X.fm wrap L)).filterOn k q) (on k q)) (thin : Thins X.fm L) {allow rootOnly : Bool}
    (sw : Replies q.req.base.params allow rootOnly) (es : List (Early F)) {h t : History F} {out : List (Val F) × List (Val F)}
    (x : Within h t ((phoenix.filters.filter (on · q)).foldlM ((X.live b past (earlyLeaves X.fm wrap L)).filterStep q filterStage) (es.map Early.enc, [])) out) :
    ∃ ds : List (Early F), out.1 = ds.map Early.enc ∧ Came es ds ∧ (ds.map Early.id).Nodup ∧ (ds.map Early.original).Nodup := by
  obtain ⟨ds, e, c, i, o⟩ := early_loop thin sw (phoenix.filters.filter (on · q)) (fun k m => (List.mem_filter.mp m).1) es [] x
  refine ⟨ds, e, c, i ?_, o ?_⟩
  · obtain ⟨k, m, n⟩ := drop_listed
    exact ⟨k, List.mem_filter.mpr ⟨m, early_on (f := ⟨alwaysFn X.fm, dropFn X.fm⟩) ho (by rw [n]; exact early_drop X.fm) (always_run X.fm (queryFields q) [])⟩, n⟩
  · obtain ⟨k, m, n⟩ := retweet_listed
    exact ⟨k, List.mem_filter.mpr ⟨m, early_on (f := ⟨alwaysFn X.fm, retweetFn X.fm⟩) ho (by rw [n]; exact early_retweet X.fm) (always_run X.fm (queryFields q) [])⟩, n⟩
end
end EarlySelectionProof
