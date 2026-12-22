import FollowingProof.World
import FollowingProof.Cells
import ServerProof.Placement

/-!
A whole request of `FollowingCandidatePipeline`, with its first source run from its text.

`WiringProof.wired_stages` says what the parsed runner did with the parsed lists of the pipeline. Here the source
`ReverseChronPostsSource` is the parsed `Source::run` of `World.lean`. Everything else may be any program that keeps the written assumptions.
-/
namespace FollowingProof
open StageProof StageRunner RunnerProof RunnerComposition WiringProof
open HydrationProof (QueryComp Comp Sched)
variable {X K : Type}

/-! ## What a run of the source gives to `join_all` -/

/-- An event of the source that sets a page cell. -/
def callWrite : ServerProof.Event X K → Option Write
  | .call ⟨.con c (.nat a), n, [v]⟩ => if c = "OnceLock" ∧ n = "set" then (asMeta v).map (a, ·) else none
  | _ => none

def callWrites (t : ServerProof.History X K) : List Write := t.filterMap callWrite

theorem callWrites_append (t u : ServerProof.History X K) : callWrites (t ++ u) = callWrites t ++ callWrites u := List.filterMap_append

theorem callWrite_set (a : Nat) (p : ForYou.Entry.Pagination) : callWrite (K := K) (.call (setCall (X := X) a (metaV p))) = some (a, p) := by
  simp (decide := true) only [callWrite, ite_true, asMeta_enc, Option.map_some]

/-- `Result<Vec<FeedItem>, String>` as the runner sees it. The message of an `Err` is only logged. -/
def Replied (v : ServerProof.V X) : Option (List (ServerProof.FeedItem X)) → Prop
  | some is => v = .ok (ServerProof.itemsV is)
  | none => ∃ e, v = .err e

namespace Around
variable (A : Around X K)

/-- **A run of the text of `Source::run` on `q`** came back with `r` and wrote `w`. It may have begun at any moment. -/
def Ran (q : ServerProof.Query X) (r : Option (List (ServerProof.FeedItem X))) (w : List Write) : Prop :=
  ∃ g v outs u, ServerProof.run (A.world 6) PathProof.Src.sourceRun [self, ServerProof.queryV q, .tag "PipelineStage::Source"] g = .ok (v, outs) u ∧
    Replied v r ∧ w = callWrites u

/-- The inner pipeline does not write to the page cell of the query. In upstream only the source does. -/
def Leaves : Prop := ∀ q g c u, A.chron q g = .ok c u → callWrites u = []

variable {A}

/-- **What the source can answer.** It ran the inner pipeline once on the same query. It gives one item for each selected candidate, in order, and
wrote the page of that run once, to the cell of the query. -/
theorem ran_text (published : A.source = Src.source ∧ A.post = Src.toScoredPost) (leaves : A.Leaves) {q : ServerProof.Query X} {a : Nat}
    (cell : CellAt q a) {r : Option (List (ServerProof.FeedItem X))} {w : List Write} (ran : A.Ran q r w) :
    ∃ g c u, A.chron q (g ++ [.call (chronCall q)]) = .ok c u ∧ r = some (c.selected.map (itemOf A.facts)) ∧ w = [(a, pageOf c)] := by
  obtain ⟨g, v, outs, u, e0, reply, rfl⟩ := ran
  rw [run_text A published 0 cell] at e0
  obtain ⟨is, u1, u2, e1, e2, rfl⟩ := ServerProof.ok_bind.mp e0
  obtain ⟨e3, rfl⟩ := ServerProof.ok_pure.mp e2
  injection e3 with ev _
  obtain ⟨c, u3, u4, e4, e', rfl⟩ := ServerProof.ok_bind.mp e1
  obtain ⟨c', u5, u6, e, f1, rfl⟩ := ServerProof.ok_bind.mp e4
  obtain ⟨t, u7, u8, f2, f3, rfl⟩ := ServerProof.ok_bind.mp f1
  obtain ⟨-, rfl⟩ := ServerProof.ok_observed.mp f2
  obtain ⟨rfl, rfl⟩ := ServerProof.ok_pure.mp f3
  clear e0 e1 e2 e4 f1 f2 f3
  simp only [ServerProof.record, ServerProof.Out.after] at e e'
  cases k : A.chron q (g ++ [.call (chronCall q)]) with
  | ok d u9 =>
    rw [k] at e
    injection e with d1 d2
    subst d1 d2
    injection e' with d1 d2
    subst d1 d2 ev
    refine ⟨g, d, u9, k, ?_, ?_⟩
    · cases r with
      | none => obtain ⟨_, h⟩ := reply; cases h
      | some js =>
        injection (show ServerProof.V.ok _ = ServerProof.V.ok _ from reply) with h
        have h := congrArg ServerProof.asItems h
        rw [ServerProof.asItems_enc, ServerProof.asItems_enc] at h
        exact h.symm
    · have none1 : callWrites (K := K) [.call (chronCall q)] = [] := rfl
      have none2 : callWrites (X := X) (K := K) [.call ServerProof.Services.summaryCall] = [] := rfl
      have one : callWrites (K := K) [.call (setCall (X := X) a (metaV (pageOf d)))] = [(a, pageOf d)] := by
        simp only [callWrites, List.filterMap_cons, callWrite_set, List.filterMap_nil]
      simp only [callWrites_append, none1, none2, leaves _ _ _ _ k, List.append_nil, List.nil_append]
      exact one
  | _ => rw [k] at e; cases e
end Around

/-! ## The runner -/

/-- **The contract of `join_all`**, as in `StageRunner.KeepsOrder`, with what the futures wrote: one answer for each future, in order. Each answer
and its writes come from a run of that future, and nothing else wrote. The futures may run and finish in any order. Every query has a cell. -/
def Joined (join : List (Val (ServerProof.Query X) (ServerProof.FeedItem X) Built) →
      M (ServerProof.Query X) (ServerProof.FeedItem X) Built (List (Option (List (ServerProof.FeedItem X)))))
    (gave : Built → ServerProof.Query X → Option (List (ServerProof.FeedItem X)) → List Write → Prop) : Prop :=
  ∀ (ks : List Built) q a h rs t, CellAt q a → join (ks.map (sourceCall q)) h = .ok rs t → ∃ ws : List (List Write), rs.length = ks.length ∧ ws.length = ks.length ∧
    (∀ (i : Nat) k r w, ks[i]? = some k → rs[i]? = some r → ws[i]? = some w → gave k q r w) ∧ (writesOf t).Perm ws.flatten

/-- The first source is the parsed one. The three others may answer anything, but they do not write to the cell. -/
def Gave (A : Around X K) (k : Built) (q : ServerProof.Query X) (r : Option (List (ServerProof.FeedItem X))) (w : List Write) : Prop :=
  if k = reversePosts then A.Ran q r w else w = []

/-- What the first source must have done if it was on: `c` is the finished run of the inner pipeline. -/
def Fetched (A : Around X K) (q : ServerProof.Query X) (c : Chron X) : Prop :=
  ∃ g u, A.chron q (g ++ [.call (chronCall q)]) = .ok c u

theorem flatten_nil {α : Type} : ∀ {ws : List (List α)}, (∀ w ∈ ws, w = []) → ws.flatten = []
  | [], _ => rfl
  | w :: ws, h => by rw [List.flatten_cons, h w (List.mem_cons_self ..), flatten_nil fun w m => h w (List.mem_cons_of_mem _ m)]; rfl

theorem rest_quiet {A : Around X K} {ks : List Built} (new : reversePosts ∉ ks) {q : ServerProof.Query X} {rs : List (Option (List (ServerProof.FeedItem X)))}
    {ws : List (List Write)} (len : rs.length = ks.length) (len' : ws.length = ks.length)
    (each : ∀ (i : Nat) k r w, ks[i]? = some k → rs[i]? = some r → ws[i]? = some w → Gave A k q r w) : ws.flatten = [] := by
  refine flatten_nil fun w m => ?_
  obtain ⟨i, l, e⟩ := List.getElem_of_mem m
  have lk : i < ks.length := by omega
  have x := each i ks[i] (rs[i]'(by omega)) w (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _) (by rw [List.getElem?_eq_getElem l, e])
  have other : ks[i] ≠ reversePosts := fun e => new (e ▸ List.getElem_mem lk)
  rw [Gave, ite_eq_right other] at x
  exact x

/-- **The sources of Following.** If the first one is on, its answer and its one write are those of one finished run of the inner pipeline on `q`, and
no other source wrote. If it is off, nothing was written. -/
theorem sources_join {A : Around X K} (published : A.source = Src.source ∧ A.post = Src.toScoredPost) (leaves : A.Leaves)
    {F : Fetches (ServerProof.Query X) (ServerProof.FeedItem X) Built} (join : Joined F.join (Gave A)) {on : Built → ServerProof.Query X → Bool}
    {q : ServerProof.Query X} {a : Nat} (cell : CellAt q a) {h t : Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built}
    {rs : List (Option (List (ServerProof.FeedItem X)))} (done : F.join ((following.sources.filter (on · q)).map (sourceCall q)) h = .ok rs t) :
    if on reversePosts q then ∃ c rest, Fetched A q c ∧ rs = some (c.selected.map (itemOf A.facts)) :: rest ∧ writesOf t = [(a, pageOf c)]
    else writesOf t = [] := by
  obtain ⟨ws, len, len', each, perm⟩ := join _ _ _ _ _ _ cell done
  have src : following.sources = reversePosts :: following.sources.tail := by decide +kernel
  have new : reversePosts ∉ following.sources.tail := by decide +kernel
  have new : reversePosts ∉ following.sources.tail.filter (on · q) := fun m => new (List.mem_filter.mp m).1
  rw [src, List.filter_cons] at len len' each
  cases o : on reversePosts q with
  | false =>
    simp only [o, Bool.false_eq_true, ite_false] at len len' each ⊢
    rw [rest_quiet new len len' each] at perm
    exact List.perm_nil.mp perm
  | true =>
    simp only [o, ite_true] at len len' each ⊢
    match rs, ws, len, len', each, perm with
    | r :: rs, w :: ws, len, len', each, perm =>
      have first := each 0 _ r w rfl rfl rfl
      rw [Gave, ite_eq_left rfl] at first
      obtain ⟨g, c, u, ran, rfl, rfl⟩ := A.ran_text published leaves cell first
      have others := rest_quiet new (by simpa using len) (by simpa using len') fun i k r w x y z => each (i + 1) k r w (by simpa using x) (by simpa using y) (by simpa using z)
      rw [List.flatten_cons, others, List.append_nil] at perm
      exact ⟨c, rs, ⟨g, u, ran⟩, rfl, List.perm_singleton.mp perm⟩

/-! ## The request -/

section
variable {A : Around X K} {on : Built → ServerProof.Query X → Bool} {flag : String → ServerProof.Query X → Bool}
  {L : StageProof.Leaves (ServerProof.Query X) (ServerProof.FeedItem X) Built} {F : Fetches (ServerProof.Query X) (ServerProof.FeedItem X) Built}
  {query : Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built → Built → QueryComp (ServerProof.Query X)}
  {part : Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built → Built → Hydration.Part (ServerProof.Query X) (ServerProof.FeedItem X)}
  {sched : Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built → Sched (ServerProof.Query X) (ServerProof.FeedItem X)}
  {dropped : Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built → Bool}

/-- What this file assumes about a server that runs Following. -/
structure Assumed (A : Around X K) (on : Built → ServerProof.Query X → Bool)
    (L : StageProof.Leaves (ServerProof.Query X) (ServerProof.FeedItem X) Built) (F : Fetches (ServerProof.Query X) (ServerProof.FeedItem X) Built)
    (query : Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built → Built → QueryComp (ServerProof.Query X))
    (part : Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built → Built → Hydration.Part (ServerProof.Query X) (ServerProof.FeedItem X)) : Prop where
  /-- The source and its conversion are the published texts. -/
  published : A.source = Src.source ∧ A.post = Src.toScoredPost
  /-- The inner pipeline does not write to the page cell. -/
  inner : A.Leaves
  /-- `enable` of each component is a function of the query. -/
  enable : Conditioned on L F query part
  /-- Outside of the sources, no component writes to the page cell. -/
  silent : Silent L F
  /-- `join_all` keeps its contract, the first source is the parsed one, and the others do not write to the cell. -/
  join : Joined F.join (Gave A)
  /-- `update` of the three query hydrators is their text. -/
  updates : ∀ h, ∃ fns, Updates A.facts fns (query h)

/-- **A finished request of Following.** The query of the result is the one that came in, merged with what the query hydrators gave for it. `m` is the moment at which
they ran. Outside of the eight fields that they write it is the one that came in.
If `ReverseChronPostsSource` is on for it, then the inner pipeline received exactly that query and came back with some `c`. The retrieved
items begin with one post for each candidate that `c` selected, in order. In the whole request the page cell was written once, with the page of `c`. If the source is off, it was never
written. -/
theorem following_request (assumed : Assumed A on L F query part) (sorts : (following.crew query part sched dropped).Sorts)
    {q : ServerProof.Query X} {a : Nat} (cell : CellAt q a) {h t : Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built}
    {v : Val (ServerProof.Query X) (ServerProof.FeedItem X) Built} {outs : List (Val (ServerProof.Query X) (ServerProof.FeedItem X) Built)}
    (done : StageProof.run (composed (following.leaves flag L) (following.fetches F) (following.crew query part sched dropped))
      StageProof.Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ r : Delivery.Result (ServerProof.Query X) (ServerProof.FeedItem X), v = ResponseV r ∧ strip r.query = strip q ∧
      (∃ m, r.query = Delivery.hydrateQuery ((following.query.filter (on · q)).map fun k => (query m k).toDelivery) q) ∧
      if on reversePosts r.query then ∃ c others, Fetched A r.query c ∧ r.retrieved = c.selected.map (itemOf A.facts) ++ others ∧ writesOf t = [(a, pageOf c)]
      else writesOf t = [] := by
  have did := wired_stages assumed.enable following flag sorts done
  obtain ⟨q₁, q₂, rs, hydrated, f, scored, s, post, g, ⟨m, -, e1⟩, ⟨m', -, e2⟩, joined, ⟨m'', lost, -, -, e3⟩, -, -, -, -, -, hv, -⟩ := did
  obtain ⟨fns, u⟩ := assumed.updates (h ++ m)
  have same : strip q₂ = strip q := by
    have x : q₂ = q₁ := e2
    rw [x, e1]
    exact hydrated_strip u (fun k mem => (List.mem_filter.mp mem).1) q
  have cell₂ : CellAt q₂ a := (strip_cell same).trans cell
  refine ⟨_, hv, same, ⟨h ++ m, (e2 : q₂ = q₁).trans e1⟩, ?_⟩
  -- The number of writes of the whole request.
  have count : (writesOf t).length = if on reversePosts q₂ then 1 else 0 := by
    have writes := runner_writes (w := following) (flag := flag) (query := query) (part := part) (sched := sched) (dropped := dropped) assumed.silent assumed.enable.sourceOn
      (J := fun q w => CellAt q a → w.length = if on reversePosts q then 1 else 0) (fun q h rs t e cell => by
        have x := sources_join assumed.published assumed.inner assumed.join cell e
        cases o : on reversePosts q <;> simp only [o, Bool.false_eq_true, ite_true, ite_false] at x ⊢
        · rw [x]; rfl
        · obtain ⟨_, _, _, _, x⟩ := x
          rw [x]; rfl) q
    rw [composed_source _ _ _ sorts] at done
    simp only [gives, ← bind_pure_comp, bind_def, StageProof.M.bind] at done
    cases k : (((following.leaves flag L).sourced (following.fetches F)).hydrated (following.crew query part sched dropped)).stages.execute q h with
    | ok r u =>
      rw [k] at done
      injection done with d1 d2
      injection d1 with d1 _
      rw [List.append_nil] at d2
      subst d2
      have x := writes _ _ _ k
      have e : r.query = q₂ := by
        have y := d1.trans hv
        injection y with _ y
        injection y with _ y
        injection y with _ y
        injection y with _ y
        injection y with y _
        injection y with _ y
        injection y with y
        injection y
      simp only [e] at x
      exact x cell₂
    | _ => rw [k] at done; cases done
  obtain ⟨before, inner, rest, rfl, j⟩ := joined
  have x := sources_join assumed.published assumed.inner assumed.join cell₂ j
  rw [writesOf_append, writesOf_append] at count ⊢
  cases o : on reversePosts q₂ with
  | false =>
    simp only [o, Bool.false_eq_true, ite_false] at count ⊢
    exact List.eq_nil_of_length_eq_zero count
  | true =>
    simp only [o, ite_true] at x count ⊢
    obtain ⟨c, more, ran, rfl, w⟩ := x
    refine ⟨c, more.flatMap (·.getD []), ran, ?_, ?_⟩
    · show hydrated = _
      rw [e3]
      show Delivery.runHydrators (disable lost []) q₂ _ = _
      simp [disable, Delivery.runHydrators]
    · rw [w] at count ⊢
      have l1 : writesOf before = [] := List.eq_nil_of_length_eq_zero (by simp at count; omega)
      have l2 : writesOf rest = [] := List.eq_nil_of_length_eq_zero (by simp at count; omega)
      rw [l1, l2]; rfl
end
end FollowingProof
