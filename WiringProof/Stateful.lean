import WiringProof.Deliver
import WiringProof.Decided
import WiringProof.LeftOut

/-!
Components with state, each under the condition in its text.

`wired_response` needs components that answer the same for the same arguments. Some real ones do not: `ThunderSource`
writes the `OnceLock` cell `in_network_replies` of the query, and `FollowingRepliedUsersHydrator` reads it after
selection. `wired_flow` allows that but says nothing about `enable`.

`wired_stages` has both. Only `enable` is fixed (`Conditioned`). All bodies are programs that see every earlier call, so
they may read cells, draw random numbers, panic or never return. In a request that comes back, each stage ran the
components of `w` that are on for the query it was given, in the order of `w`, and no other.
-/
namespace WiringProof
open StageProof StageRunner RunnerProof RunnerComposition
open HydrationProof (QueryComp Comp Sched)
variable {Q C : Type}

/-- In the request that began after `h` and made the calls `t`, the piece `m` ran and gave `a`. -/
def Within {K α : Type} (h t : Trace Q C K) (m : M Q C K α) (a : α) : Prop :=
  ∃ before inner rest, t = before ++ inner ++ rest ∧ m (h ++ before) = .ok a inner

section
variable {K α β : Type} {h t : Trace Q C K}

theorem _root_.RunnerProof.Made.within {e : Event Q C K} {m : M Q C K α} {a : α} (x : Made h t e m a) : Within h t m a := by
  obtain ⟨before, inner, rest, rfl, y⟩ := x
  exact ⟨before ++ [e], inner, rest, by simp, by simpa using y⟩

theorem Within.pure {a b : α} (x : Within h t (pure a : M Q C K α) b) : b = a := by
  obtain ⟨_, _, _, _, y⟩ := x
  injection y with y _
  exact y.symm

theorem Within.gives {m : M Q C K α} {a b : α} (x : Within h t m b) (g : Gives m a) : b = a :=
  let ⟨_, _, _, _, y⟩ := x
  g _ _ _ y

theorem Within.bind {m : M Q C K α} {f : α → M Q C K β} {b : β} (x : Within h t (m >>= f) b) :
    ∃ a, Within h t m a ∧ Within h t (f a) b := by
  obtain ⟨before, inner, rest, rfl, y⟩ := x
  rw [bind_def, M.bind] at y
  cases c : m (h ++ before) with
  | ok a one =>
    simp only [c] at y
    cases d : f a (h ++ before ++ one) with
    | ok b' two =>
      rw [d] at y
      injection y with y1 y2
      subst y1 y2
      exact ⟨a, ⟨before, one, two ++ rest, by simp, c⟩, ⟨before ++ one, two, rest, by simp, by simpa using d⟩⟩
    | _ => rw [d] at y; cases y
  | _ => rw [c] at y; cases y

theorem Within.call {e : Event Q C K} {m : M Q C K α} {a : α} (x : Within h t (call e m) a) : e ∈ t ∧ Within h t m a := by
  obtain ⟨before, inner, rest, rfl, y⟩ := x
  unfold StageProof.call at y
  cases c : m (h ++ before ++ [e]) with
  | ok b u =>
    rw [c] at y
    injection y with y1 y2
    subst y1 y2
    exact ⟨by simp, before ++ [e], u, rest, by simp, by simpa using c⟩
  | _ => rw [c] at y; cases y

end

/-- `enable` of every component gives `on`, whatever happened before. Nothing is said about the bodies. -/
structure Conditioned (on : Built → Q → Bool) (L : Leaves Q C Built) (F : Fetches Q C Built)
    (query : Trace Q C Built → Built → QueryComp Q) (part : Trace Q C Built → Built → Hydration.Part Q C) : Prop where
  filterOn : ∀ k q, Gives (L.filterOn k q) (on k q)
  scorerOn : ∀ k q, Gives (L.scorerOn k q) (on k q)
  selectorOn : ∀ k q, Gives (L.selectorOn k q) (on k q)
  sourceOn : ∀ k q, Gives (F.sourceOn k q) (on k q)
  queryOn : ∀ h k, (query h k).enable = on k
  partOn : ∀ h k, (part h k).comp.enable = on k

/-- **What a finished request did**, for components with state. It began after `h`, made the calls `t` and gave `v`.
The query stages and the late hydrators ran those that are on, in list order, as they were at a moment `m` of the
request. Sources, filters and scorers: the same list, as one `join_all` and as two loops. The selector ran if it is on.
The early hydrators are given by position, since a cancelled task drops one: `runHydrators` runs those that are on and
not lost. Then came the limit and hooks of `w`, and the side effects of `w` were spawned with the response. -/
def Did (on : Built → Q → Bool) (w : Wiring) (flag : String → Q → Bool) (L : Leaves Q C Built) (F : Fetches Q C Built)
    (query : Trace Q C Built → Built → QueryComp Q) (part : Trace Q C Built → Built → Hydration.Part Q C)
    (sched : Trace Q C Built → Sched Q C) (dropped : Trace Q C Built → Bool) (q : Q) (h t : Trace Q C Built)
    (v : Val Q C Built) : Prop :=
    ∃ q₁ q₂ rs hydrated f scored s post g,
      (∃ m, m <+: t ∧ q₁ = Delivery.hydrateQuery ((w.query.filter (on · q)).map fun k => (query (h ++ m) k).toDelivery) q) ∧
      (∃ m, m <+: t ∧ q₂ = Delivery.hydrateQuery ((w.dependent.filter (on · q₁)).map fun k => (query (h ++ m) k).toDelivery) q₁) ∧
      Within h t (F.join ((w.sources.filter (on · q₂)).map (sourceCall q₂))) rs ∧
      (∃ m lost, m <+: t ∧ (∀ i, lost i = true ↔ Cancelled (sched (h ++ m)) ((w.crew query part sched dropped).team (h ++ m)) q₂ i) ∧
        hydrated = Delivery.runHydrators (disable lost (w.hydrators.map fun k => (part (h ++ m) k).comp.toDelivery)) q₂
          (rs.flatMap (·.getD []))) ∧
      Within h t ((w.filters.filter (on · q₂)).foldlM (L.filterStep q₂ "PipelineStage::Filter") (hydrated, [])) f ∧
      Within h t ((w.scorers.filter (on · q₂)).foldlM (L.scoreStep q₂) f.1) scored ∧
      (if on w.selector q₂ then Within h t (L.selectorRun w.selector q₂ scored) s else s = (scored, [])) ∧
      (∃ m, m <+: t ∧ post = Delivery.runHydrators ((w.post.filter (on · q₂)).map fun k => (part (h ++ m) k).comp.toDelivery) q₂ s.1) ∧
      Within h t ((w.postFilters.filter (on · q₂)).foldlM (L.filterStep q₂ "PipelineStage::PostSelectionFilter") (post, [])) g ∧
      let r : Delivery.Result Q C := {
        query := q₂
        retrieved := if (match w.retain with | .always => true | .field f => flag f q₂) then hydrated else []
        filtered := f.2 ++ g.2, selected := g.1.take w.size, nonSelected := s.2 ++ g.1.drop w.size }
      v = ResponseV r ∧ ⟨.unit, "tokio::spawn", [taskOf w.effects r]⟩ ∈ t

universe u

theorem filter_on {α : Type u} {f : Built → α} {enable : α → Bool} {on : Built → Bool} (e : ∀ k, enable (f k) = on k) (ks : List Built) :
    ((ks.filter on).map f).filter enable = (ks.map f).filter enable := by
  rw [List.filter_map, List.filter_map, List.filter_filter]
  congr 2
  funext k
  simp [e]

section
variable {on : Built → Q → Bool} {L : Leaves Q C Built} {F : Fetches Q C Built}
  {query : Trace Q C Built → Built → QueryComp Q} {part : Trace Q C Built → Built → Hydration.Part Q C}
  (o : Conditioned on L F query part) {h t : Trace Q C Built} {q : Q}
include o

omit o in
theorem kept {α : Type} {f : Built → M Q C Built Bool} (g : ∀ k, Gives (f k) (on k q)) {ks : List Built} {rest : List Built → M Q C Built α}
    {a : α} (x : Within h t (StageProof.keep f ks >>= rest) a) : Within h t (rest (ks.filter (on · q))) a := by
  obtain ⟨on', x, y⟩ := x.bind
  exact x.gives (Ensures.keep f _ g ks) ▸ y

/-- A stage of filters runs the filters that are on, from first to last. -/
theorem filters_within {list stage : String} {ks : List Built} {cs : List C} {r : List C × List C}
    (x : Within h t (L.filterStage list (pure ks) stage q cs) r) :
    Within h t ((ks.filter (on · q)).foldlM (L.filterStep q stage) (cs, [])) r := by
  obtain ⟨ks', a, x⟩ := x.bind
  cases a.call.2.pure
  obtain ⟨_, _, x⟩ := x.call.2.bind
  obtain ⟨_, _, x⟩ := (kept (fun k => Gives.call _ (o.filterOn k q)) x).bind
  obtain ⟨r', m, x⟩ := x.bind
  obtain ⟨_, _, x⟩ := x.bind
  exact x.pure ▸ m

theorem scorers_within {w : Wiring} {flag : String → Q → Bool} {cs r : List C} (x : Within h t ((w.leaves flag L).score q cs) r) :
    Within h t ((w.scorers.filter (on · q)).foldlM (L.scoreStep q) cs) r := by
  obtain ⟨_, _, x⟩ := x.bind
  obtain ⟨ks', a, x⟩ := x.bind
  cases a.call.2.pure
  obtain ⟨_, _, x⟩ := (kept (fun k => Gives.call _ (o.scorerOn k q)) x).bind
  obtain ⟨r', m, x⟩ := x.bind
  obtain ⟨_, _, x⟩ := x.bind
  exact x.pure ▸ m

theorem selector_within {w : Wiring} {flag : String → Q → Bool} {cs : List C} {r : List C × List C}
    (x : Within h t ((w.leaves flag L).select q cs) r) :
    if on w.selector q then Within h t (L.selectorRun w.selector q cs) r else r = (cs, []) := by
  obtain ⟨_, _, x⟩ := x.bind
  obtain ⟨k, a, x⟩ := x.bind
  cases a.call.2.pure
  obtain ⟨b, a, x⟩ := x.bind
  cases a.gives (Gives.call _ (o.selectorOn w.selector q))
  obtain ⟨_, _, x⟩ := x.bind
  cases b : on w.selector q
  · simp only [b, Bool.false_eq_true, ite_false] at x ⊢
    obtain ⟨r', m, x⟩ := x.bind
    obtain ⟨_, _, x⟩ := x.bind
    exact x.pure.trans m.pure
  · simp only [b, ite_true] at x ⊢
    obtain ⟨k, a, x⟩ := x.bind
    cases a.call.2.pure
    obtain ⟨r', m, x⟩ := x.bind
    obtain ⟨_, _, x⟩ := x.bind
    exact x.pure ▸ m.call.2

theorem sources_within {w : Wiring} {tell : Event Q C Built → M Q C Built Unit} {cs : List C}
    (x : Within h t ((w.fetches F).fetch tell q) cs) :
    ∃ rs, ⟨.unit, "join_all", [.list ((w.sources.filter (on · q)).map (sourceCall q))]⟩ ∈ t ∧
      Within h t (F.join ((w.sources.filter (on · q)).map (sourceCall q))) rs ∧ cs = rs.flatMap (·.getD []) := by
  obtain ⟨_, _, x⟩ := x.bind
  obtain ⟨ks, a, x⟩ := x.bind
  cases a.call.2.pure
  obtain ⟨_, _, x⟩ := (kept (fun k => Gives.call _ (o.sourceOn k q)) x).bind
  obtain ⟨rs, m, x⟩ := x.bind
  obtain ⟨_, _, x⟩ := x.bind
  obtain ⟨_, _, x⟩ := x.bind
  obtain ⟨_, _, x⟩ := x.bind
  exact ⟨rs, m.call.1, m.call.2, x.pure⟩

omit o in
theorem query_on {g : Built → QueryComp Q} (e : ∀ k, (g k).enable = on k) (ks : List Built) (q : Q) :
    asked (ks.map g) q = Delivery.hydrateQuery ((ks.filter (on · q)).map fun k => (g k).toDelivery) q := by
  rw [asked, List.map_map]
  unfold Delivery.hydrateQuery
  exact congrArg (List.foldl _ q) (filter_on (fun k => congrFun (e k) q) ks).symm

omit o in
theorem parts_on {g : Built → Hydration.Part Q C} (e : ∀ k, (g k).comp.enable = on k) (ks : List Built) (q : Q) (cs : List C) :
    Delivery.runHydrators (ks.map fun k => (g k).comp.toDelivery) q cs =
      Delivery.runHydrators ((ks.filter (on · q)).map fun k => (g k).comp.toDelivery) q cs := by
  unfold Delivery.runHydrators
  exact congrArg (List.foldl _ cs) (filter_on (fun k => congrFun (e k) q) ks).symm

/-- **Each stage of a finished request, for components with state.** See `Did`. -/
theorem wired_stages (w : Wiring) (flag : String → Q → Bool) {sched : Trace Q C Built → Sched Q C} {dropped : Trace Q C Built → Bool}
    (sorts : (w.crew query part sched dropped).Sorts) {v : Val Q C Built} {outs : List (Val Q C Built)}
    (done : run (composed (w.leaves flag L) (w.fetches F) (w.crew query part sched dropped)) Src.executeStages
      [.self, .query q] h = .ok (v, outs) t) :
    Did on w flag L F query part sched dropped q h t v := by
  obtain ⟨r, before, inner, pr, hv, ht, sent⟩ := dispatch_last _ _ (composed_serves _ _ _ sorts) q done
  obtain ⟨q₁, q₂, fetched, hydrated, retain, f, scored, s, post, g, n, final,
    m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, e⟩ := prepare_flow _ q pr
  cases m5.within.pure
  cases m11.within.pure
  cases m12.within.pure
  have more : ∀ {ev : Event Q C Built} {α : Type} {m : M Q C Built α} {a : α}, Made h before ev m a → Made h t ev m a :=
    fun x => ht ▸ x.more _
  replace m1 := more m1; replace m2 := more m2; replace m3 := more m3; replace m4 := more m4; replace m6 := more m6
  replace m7 := more m7; replace m8 := more m8; replace m9 := more m9; replace m10 := more m10
  -- What `run_side_effects` did.
  have task : ⟨.unit, "tokio::spawn", [taskOf w.effects r]⟩ ∈ t := by
    have x : Within h t ((((w.leaves flag L).sourced (w.fetches F)).hydrated (w.crew query part sched dropped)).dispatch r.query r.selected r.nonSelected) () :=
      ⟨before ++ [dispatched r], inner, [], by rw [ht]; simp, by rw [← List.append_assoc]; exact sent⟩
    obtain ⟨ks, a, x⟩ := x.bind
    cases a.call.2.pure
    obtain ⟨_, _, x⟩ := x.bind
    exact x.call.1
  subst e
  obtain ⟨rs, -, n3, e3⟩ := sources_within o m3.within
  subst e3
  obtain ⟨b1, i1, r1, e1, n1⟩ := m1.within
  obtain ⟨-, -, n1, -⟩ := ask_ok.mp n1
  obtain ⟨b2, i2, r2, e2, n2⟩ := m2.within
  obtain ⟨-, -, n2, -⟩ := ask_ok.mp n2
  obtain ⟨b4, i4, r4, e4, n4⟩ := m4.within
  obtain ⟨-, -, n4, -⟩ := hydrate_ok.mp n4
  obtain ⟨b8, i8, r8, e8, n8⟩ := m9.within
  obtain ⟨-, -, n8, -⟩ := post_ok.mp n8
  refine ⟨q₁, q₂, rs, hydrated, f, scored, s, post, g, ⟨b1, ⟨i1 ++ r1, by rw [e1]; simp⟩, ?_⟩, ⟨b2, ⟨i2 ++ r2, by rw [e2]; simp⟩, ?_⟩, n3, ?_,
    filters_within o m6.within, scorers_within o (flag := flag) m7.within, selector_within o (flag := flag) m8.within, ⟨b8, ⟨i8 ++ r8, by rw [e8]; simp⟩, ?_⟩,
    filters_within o m10.within, hv, task⟩
  · exact n1.trans (query_on (o.queryOn _) w.query q)
  · exact n2.trans (query_on (o.queryOn _) w.dependent q₁)
  · obtain ⟨lost, a, b⟩ := after_without (sched (h ++ b4)) ((w.crew query part sched dropped).team (h ++ b4)) q₂ (rs.flatMap (·.getD []))
    refine ⟨b4, lost, ⟨i4 ++ r4, by rw [e4]; simp⟩, a, n4.trans (b.trans ?_)⟩
    simp only [Wiring.crew, List.map_map]
    rfl
  · have k := (HydrationProof.merge_enabled ((w.post.map (part (h ++ b8))).map Hydration.Part.comp) q₂ s.1)
    refine n8.trans (Eq.trans k ?_)
    rw [List.map_map, List.map_map]
    exact parts_on (o.partOn _) w.post q₂ s.1

omit o in
/-- **The side effects**, for any response `r` and so also for components with state. When the runtime runs the task that
`Did` ends with, one `join_all` gets the side effects of `w` that are on for the query of `r`, in the order of `w`. -/
theorem effects_started (w : Wiring) (flag : String → Q → Bool) (effectOn : ∀ k q, Returns (L.effectOn k q) (on k q))
    (join : ∀ vs h, L.joinAll vs h = .ok () []) (H : Crew Q C Built) (r : Delivery.Result Q C) (h : Trace Q C Built) :
    ∃ before, runTask (composed (w.leaves flag L) (w.fetches F) H) (taskOf w.effects r) h =
      .ok .unit (before ++ [⟨.unit, "join_all", [.list ((w.effects.filter (on · r.query)).map fun k =>
        .fut (.comp .effect k) "run" [InputV r.query r.selected r.nonSelected, .tag "PipelineStage::SideEffect"])]⟩]) :=
  composed_effects (w.leaves flag L) (w.fetches F) H on effectOn join w.effects r h

end

/-! ## A cell that one component writes and another reads

Phoenix with three of its components. `ThunderSource` is on if there are no cached posts, and its run is in the trace, as
its write to `in_network_replies` is in the cell. `FollowingRepliedUsersHydrator` marks each post with what it finds
there. So its answer depends on what ran before, and no `Works` describes it for all moments (`cell_is_state`). -/

namespace Cell
open RouteProof Activation

def cellWiring : Wiring :=
  phoenix.prune fun k => ["ThunderSource", "CachedPostsSource", "FollowingRepliedUsersHydrator"].contains k.type

/-- A query is the field `has_cached_posts`. Every other field and switch is `true`. -/
def cellStore (cached : Bool) : Store := ⟨fun f => .ofBool (f != "has_cached_posts" || cached), fun _ => .ofBool true⟩

def on (k : Built) (q : Bool) : Bool := ((condition k).bind ((cellStore q).enabled fun _ => .ofBool true)).getD false

/-- Whether `ThunderSource` ran. -/
def written (h : Trace Bool (String × String) Built) : Bool := h.any fun e => match e.who, e.name with
  | .comp .source k, "run" => k.type == "ThunderSource"
  | _, _ => false

def query (_ : Trace Bool (String × String) Built) (k : Built) : QueryComp Bool :=
  { enable := on k, hydrate := fun q => some (.ok q), update := fun q _ => q }

def part (h : Trace Bool (String × String) Built) (k : Built) : Hydration.Part Bool (String × String) :=
  .one { enable := on k, hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => (c.1, if written h then "found" else "empty") }

/-- The other components. Only their `enable` and the answer of a source matter. -/
def works : Works Bool (String × String) where
  store := cellStore
  other _ _ _ := .ofBool true
  on := on
  on_text k c q b h e := by simp only [on, h, Option.bind_some, e, Option.getD_some]
  flag f q := f != "has_cached_posts" || q
  flag_store f q b h := by injection h with h; injection h
  query := query []
  part := part []
  source k _ := some [(k.type, "")]
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

theorem conditioned : Conditioned on works.leaves (works.fetches false) query part where
  filterOn _ _ := .pure _
  scorerOn _ _ := .pure _
  selectorOn _ _ := .pure _
  sourceOn _ _ := .pure _
  queryOn _ _ := rfl
  partOn _ _ := rfl

/-- The selected posts of the text on the query `cached`. -/
def selected (cached : Bool) : Option (List (String × String)) :=
  match run (composed (cellWiring.leaves works.flag works.leaves) (cellWiring.fetches (works.fetches false))
      (cellWiring.crew query part (fun _ => { unstable := sortKeys }) fun _ => false)) Src.executeStages [.self, .query cached] [] with
  | .ok (.struct _ [_, _, (_, .cands s), _], _) _ => some s
  | _ => none

/-- **The text runs with a shared cell**, and `wired_stages` is about these runs. The hydrator finds what `ThunderSource`
wrote, or an empty cell if that source was off. -/
theorem cell_runs : selected false = some [("ThunderSource", "found")] ∧ selected true = some [("CachedPostsSource", "empty")] := by
  decide +kernel

/-- For the same query and post the hydrator answers in two ways. So no `Works` describes it, and `wired_response` does not
apply. -/
theorem cell_is_state :
    let answer := fun h => Delivery.runHydrators (cellWiring.post.map fun k => (part h k).comp.toDelivery) false [("", "")]
    answer [] = [("", "empty")] ∧
      answer (cellWiring.sources.map fun k => ⟨.comp .source k, "run", []⟩) = [("", "found")] := by decide +kernel

end Cell
end WiringProof
