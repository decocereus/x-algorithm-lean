import FollowingProof.Inner
import HandlerQueries

/-!
The Following server on top of this runner.

`HandlerQueries.lean` runs the text of the two Following methods, and there `execute_stages` of `FollowingCandidatePipeline` is a parameter. Here
it is the parsed runner with the parsed source.
-/
namespace FollowingProof
open WiringProof (Built reversePosts following)
open HydrationProof (QueryComp Sched)
open HandlerProof (Found Servers Quiet)
variable {X K : Type}

/-- All that the runner of Following leaves open, and how the server sees its results. -/
structure Host (X K : Type) where
  around : Around X K
  on : Built → ServerProof.Query X → Bool
  flag : String → ServerProof.Query X → Bool
  L : StageProof.Leaves (ServerProof.Query X) (ServerProof.FeedItem X) Built
  F : StageProof.Fetches (ServerProof.Query X) (ServerProof.FeedItem X) Built
  query : StageProof.Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built → Built → QueryComp (ServerProof.Query X)
  part : StageProof.Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built → Built → Hydration.Part (ServerProof.Query X) (ServerProof.FeedItem X)
  sched : StageProof.Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built → Sched (ServerProof.Query X) (ServerProof.FeedItem X)
  dropped : StageProof.Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built → Bool
  /-- `HandlerProof` treats feed items and pages as opaque. -/
  item : ServerProof.FeedItem X → X
  page : ForYou.Entry.Pagination → X

namespace Host
variable (H : Host X K)

structure Good : Prop where
  assumed : Assumed H.around H.on H.L H.F H.query H.part
  sorts : (following.crew H.query H.part H.sched H.dropped).Sorts

/-- `QueryBuilder` puts a new empty cell into the query. In `ServerProof` a query holds the content of the cell and not its address. This is the only step
between the two readings: the new cell gets the address 0. -/
def start (q : ServerProof.Query X) : ServerProof.Query X := { q with hidden := { q.hidden with followingPaginationMeta := .con "OnceLock" (.nat 0) } }

theorem start_cell (q : ServerProof.Query X) : CellAt (start q) 0 := rfl

/-- The text of `execute_stages` with the lists of Following. -/
def runs (q : ServerProof.Query X) :=
  StageProof.run (RunnerProof.composed (following.leaves H.flag H.L) (following.fetches H.F) (following.crew H.query H.part H.sched H.dropped))
    StageProof.Src.executeStages [.self, .query (start q)] []

/-- The result as the server sees it. The page is what `get()` finds in the cell of the returned query. -/
def found (r f s : List (ServerProof.FeedItem X)) (q : ServerProof.Query X) (t : StageProof.Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built) : Found X where
  retrieved := r.map H.item
  filtered := f.map H.item
  selected := s.map H.item
  query := q
  page := (pageAt 0 t).map H.page

/-- `execute_stages` of Following. Its events join those of the request, as in `ServerProof.onRunner`. -/
def stages (q : ServerProof.Query X) : ServerProof.M (ServerProof.Event X Built) Empty (Found X) := fun _ =>
  match H.runs q with
  | .ok (.struct _ [(_, .cands r), (_, .cands f), (_, .cands s), (_, .arc (.query q))], _) t => .ok (H.found r f s q t) (t.map .stage)
  | .ok _ _ => .stuck
  | .panic t => .panic (t.map .stage)
  | .never t => .never (t.map .stage)
  | .stuck => .stuck

variable {H}

/-- What `FollowedUserIdsQueryHydrator` gives for `q` at the moment `m`. `none` stands for an `Err`. -/
def answer (H : Host X K) (m : StageProof.Trace (ServerProof.Query X) (ServerProof.FeedItem X) Built) (q : ServerProof.Query X) : Option (ServerProof.Query X) :=
  (H.query m followedHydrator).toDelivery.run q

/-- `followed_user_ids` is a `Vec` in Rust, so what that hydrator gives holds a list. -/
def Lists (H : Host X K) : Prop := ∀ m q d, H.answer m q = some d → ∃ ids, followed d = .list ids

/-- **What the server gets.** `r.query` is the query that went in, outside of the eight hydrated fields, with the new cell. These come
from the query hydrators, which ran on the query that went in. The page is that of the inner run on `r.query` if the source is on, and there is none if it is off. -/
def Paged (H : Host X K) (q : ServerProof.Query X) (r : Found X) : Prop :=
  strip r.query = strip (start q) ∧
    (∃ m, r.query = Delivery.hydrateQuery ((following.query.filter (H.on · (start q))).map fun k => (H.query m k).toDelivery) (start q)) ∧
    if H.on reversePosts r.query then ∃ c others, Fetched H.around r.query c ∧
      r.retrieved = c.selected.map (fun p => H.item (itemOf H.around.facts p)) ++ others ∧ r.page = some (H.page (pageOf c))
    else r.page = none

theorem stages_paged (good : H.Good) {q : ServerProof.Query X} {h t : ServerProof.History X Built} {r : Found X} (done : H.stages q h = .ok r t) :
    Paged H q r := by
  unfold stages at done
  cases e : H.runs q with
  | ok v u =>
    obtain ⟨v, outs⟩ := v
    obtain ⟨res, rfl, same, merged, x⟩ := following_request good.assumed good.sorts (start_cell q) e
    rw [e] at done
    injection done with d1 d2
    subst d1
    refine ⟨same, merged, ?_⟩
    show if H.on reversePosts res.query then _ else _
    cases o : H.on reversePosts res.query with
    | false =>
      simp only [o, Bool.false_eq_true, ite_false] at x ⊢
      simp only [found, pageAt, x]; rfl
    | true =>
      simp only [o, ite_true] at x ⊢
      obtain ⟨c, others, ran, ret, w⟩ := x
      refine ⟨c, others.map H.item, ran, ?_, ?_⟩
      · simp only [found, ret, List.map_append, List.map_map]; rfl
      · simp only [found, pageAt, w, List.lookup, beq_self_eq_true, Option.map_some]
  | _ => rw [e] at done; cases done

/-- **The followed accounts of the query that the inner pipeline gets.** A query without followed accounts goes in. The hydrator is on for it, and the accounts are those that
it gave. After an `Err` there are none. -/
theorem paged_followed (good : H.Good) (reads : Reads H.around.facts followedHydrator Src.followedEnable H.on) {q : ServerProof.Query X} {r : Found X}
    (none_yet : followed q = .list []) (x : H.Paged q r) :
    ∃ m, followed r.query = match H.answer m (start q) with | some d => followed d | none => .list [] := by
  obtain ⟨-, ⟨m, e⟩, -⟩ := x
  obtain ⟨fns, u⟩ := good.assumed.updates m
  have empty : followed (start q) = .list [] := none_yet
  have is : H.on followedHydrator (start q) = true := reads _ [] _ empty (followed_text _ _ .unit _ empty)
  refine ⟨m, ?_⟩
  rw [e, hydrated_followed u (good.assumed.enable.queryOn m) is, empty]
  rfl

/-- `HandlerQueries.received` asks this of a pipeline, and the runner has it: it records no query of its own for another pipeline of a server. The inner
pipeline is not one of those that `HandlerProof` counts. -/
theorem stages_quiet (H : Host X K) (q : ServerProof.Query X) : Quiet (H.stages q) := by
  intro h
  unfold stages
  split <;> first | exact HandlerProof.receptions_stage _ | rfl
end Host

/-! ## A request -/

section
variable {H : ServerProof.History X Built → Host X K} {T : Servers X Built}

/-- The Following pipeline of the server is this runner. Its components may depend on what the request did before. -/
def Serves (T : Servers X Built) (H : ServerProof.History X Built → Host X K) : Prop := ∀ q h, T.stages .following q h = (H h).stages q h

/-- **The query of `GetFollowingFeedUrt` is fresh.** It has no followed accounts, and its cell for the page is empty. So the hydrator has to find the accounts, and no page is
there before the source writes one. -/
theorem sent_fresh {T : Servers X Built} {m : X} {a : HandlerProof.Ask} {h : ServerProof.History X Built} {q : ServerProof.Query X}
    (sent : T.sent .followingUrt m a h = some q) : followed q = .list [] ∧ q.hidden.followingPaginationMeta = .list [] := by
  obtain ⟨p, v, r, -, -, -, -, -, rfl⟩ := T.sent_iff.mp sent
  show followed (T.S.withCursor _ _) = _ ∧ (T.S.withCursor _ _).hidden.followingPaginationMeta = _
  unfold ServerProof.Services.withCursor
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- **The Following timeline, from the gRPC request to `make_urt_timeline`.** Say the pipeline of the method receives `q`, as `HandlerQueries.received` computes it, and the method
comes back. Then the calls of the method were these: those of `build`, the call in which the pipeline receives `q`, those of the pipeline, one for the trace, and `make_urt_timeline`.
The pipeline began after the first two groups and came back with `r`, as in `Host.Paged`. The timeline is made once, from the selected items of `r` and its page. With no page it
gets `FollowingPaginationMeta::default()`. -/
theorem following_served (serves : Serves T H) (good : ∀ h, (H h).Good) (n : Nat) (m : X) (a : HandlerProof.Ask) {h t : ServerProof.History X Built}
    {q : ServerProof.Query X} (sent : T.sent .followingUrt m a h = some q) {v : ServerProof.V X × List (ServerProof.V X)}
    (done : T.handle n .followingUrt m a h = .ok v t) :
    ∃ r before u, HandlerProof.receptions before = [] ∧
      let g := h ++ (before ++ [.call (HandlerProof.stagesCall .following q)])
      T.stages .following q g = .ok r u ∧ (H g).Paged q r ∧
      t = before ++ [.call (HandlerProof.stagesCall .following q)] ++ u ++ [.call ServerProof.Services.summaryCall,
        .call (Servers.chronologicalCall (Servers.followingArgs q (r.selected, r.page.getD T.noPage)))] := by
  obtain ⟨before, quiet, eq⟩ := T.around_call (n := n) sent
  rw [eq] at done
  change (T.reply .followingUrt m (T.answered .followingUrt q) (h ++ (before ++ [.call (HandlerProof.stagesCall .following q)]))).after
    (before ++ [.call (HandlerProof.stagesCall .following q)]) = _ at done
  obtain ⟨w, u, k, rfl⟩ : ∃ w u, T.reply .followingUrt m (T.answered .followingUrt q) (h ++ (before ++ [.call (HandlerProof.stagesCall .following q)])) = .ok w u ∧
      t = before ++ [.call (HandlerProof.stagesCall .following q)] ++ u := by
    cases k : T.reply .followingUrt m (T.answered .followingUrt q) (h ++ (before ++ [.call (HandlerProof.stagesCall .following q)])) with
    | ok w u => rw [k] at done; injection done with _ d; exact ⟨w, u, rfl, d.symm⟩
    | _ => rw [k] at done; cases done
  obtain ⟨_, u1, u2, k1, e2, rfl⟩ := ServerProof.ok_bind.mp k
  obtain ⟨-, rfl⟩ := ServerProof.ok_pure.mp e2
  obtain ⟨found, u3, u4, k2, k3, rfl⟩ := ServerProof.ok_bind.mp k1
  obtain ⟨res, u5, u6, k4, k5, rfl⟩ := ServerProof.ok_bind.mp k2
  obtain ⟨_, u7, u8, k8, k6, rfl⟩ := ServerProof.ok_bind.mp k5
  obtain ⟨-, rfl⟩ := ServerProof.ok_observed.mp k8
  obtain ⟨rfl, rfl⟩ := ServerProof.ok_pure.mp k6
  obtain ⟨_, u9, u10, k7, e3, rfl⟩ := ServerProof.ok_bind.mp k3
  obtain ⟨-, rfl⟩ := ServerProof.ok_observed.mp k7
  obtain ⟨-, rfl⟩ := ServerProof.ok_pure.mp e3
  exact ⟨res, before, u5, quiet, k4, Host.stages_paged (good _) (serves q _ ▸ k4), by simp⟩
end
end FollowingProof
