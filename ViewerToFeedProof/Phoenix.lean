import FullPostFeedProof.Example
import EarlySelectionProof.Wired
import ViewerToFeedProof.Lookup

/-!
A Phoenix on full posts whose query is made from the query of the server.

It is the Phoenix of `PhoenixSelectionProof.Examples` with three changes.

* `Full.enter` puts the `user_id` and the `muted_user_ids` of the server's query into the query of the run. In `FullPostFeed.Example.full` it gives the query of the case, whatever the request is.
* `MutedUserIdsQueryHydrator` is on, with its two texts (`Lookup.lean`). The other query hydrators are off, as before.
* `AuthorSocialgraphFilter` is X's whole parsed `filter`, on the query and the posts of the run. In `PhoenixSelectionProof` a table in the case says which authors it rejects.

**The step from one query to the other is no text of X**, where both are one `ScoredPostsQuery`. Two fields are carried. All others are those of the case.
-/
namespace ViewerToFeed
open Bridge (i64V u64 assoc fieldV)
open FiveProof (Whole Components)
open WiringProof (Built phoenix)
open OutputProof.Linked (Held)
open LateSelectionProof.Examples (V idOf)
open PhoenixSelectionProof.Examples (Case Row live)
open FullPostFeed (Full)

/-! ## The query -/

/-- `UserFeatures` as the parsed filter reads it. Nobody is blocked. -/
def features (ids : List Int) : V := .struct "UserFeatures" [("blocked_user_ids", .list []), ("muted_user_ids", .list (ids.map i64V))]

/-- **The query of the case, for the viewer `n` with the muted accounts `ids`.** -/
def entered (c : Case) (n : Nat) (ids : List Int) : AttachProof.Query Float :=
  let q := c.query
  { q with req := { q.req with base := { q.req.base with rest := ("user_id", u64 n) :: ("user_features", features ids) :: q.req.base.rest } } }

def numbers : V → List Int
  | .list vs => vs.filterMap fun v => match v with | .int _ n => some n | _ => none
  | _ => []
/-- `user_id` -/
def viewerOf (q : AttachProof.Query Float) : Nat := match assoc "user_id" q.req.base.rest with | some (.int _ n) => n.toNat | _ => 0
/-- `user_features.muted_user_ids` -/
def mutedOf (q : AttachProof.Query Float) : List Int := match (assoc "user_features" q.req.base.rest).bind (fieldV "muted_user_ids") with | some v => numbers v | none => []
/-- The same query with this list. -/
def withMuted (q : AttachProof.Query Float) (ids : List Int) : AttachProof.Query Float :=
  { q with req := { q.req with base := { q.req.base with rest := q.req.base.rest.map fun f => if f.1 = "user_features" then (f.1, features ids) else f } } }

theorem numbers_are (ids : List Int) : numbers (.list (ids.map i64V)) = ids := by
  induction ids with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

section
set_option maxRecDepth 100000
variable (c : Case) (n : Nat) (ids new : List Int)

theorem viewer_entered : viewerOf (entered c n ids) = n := by computes
theorem muted_entered : mutedOf (entered c n ids) = ids := by
  have e : mutedOf (entered c n ids) = numbers (.list (ids.map i64V)) := by computes
  exact e.trans (numbers_are ids)
theorem muted_with : mutedOf (withMuted (entered c n ids) new) = new := by
  have e : mutedOf (withMuted (entered c n ids) new) = numbers (.list (new.map i64V)) := by computes
  exact e.trans (numbers_are new)
end

/-! ## The components -/

/-- **`MutedUserIdsQueryHydrator` from its texts, and no other query hydrator.** It asks for the `user_id` of the query that it gets. -/
def lookups (g : Graph) (_ : FiveProof.History Float) (k : Built) : HydrationProof.QueryComp (AttachProof.Query Float) where
  enable _ := g.asked && k.type == "MutedUserIdsQueryHydrator"
  hydrate q := (looked g.muted (viewerOf q)).map fun r => r.map (withMuted q)
  update q r := withMuted q ((written (mutedOf q) (mutedOf r)).getD (mutedOf q))

/-- **The components of the case, with the text of `AuthorSocialgraphFilter`** on the query `q` and the posts `cs` that the runner gives it. -/
def leaves (c : Case) : Components Float := { live c with
  filterRun := fun k q cs stage => if k.type = "AuthorSocialgraphFilter" then
      EarlySelectionProof.answer (Bridge.callFn (Bridge.pctx c.outer.fm) "Self" Bridge.Src.socialgraphFilter [.val SelectorProof.me, .val q.enc, .val (.list cs)] []) EarlySelectionProof.pairOf
    else (live c).filterRun k q cs stage }

/-- The four fields that this text reads and that the posts of the case do not have. They are all `None`: nobody blocks the viewer, and no post quotes another. For a repost the author of the original
is not known here. With an empty list of blocked accounts that makes no difference to the filter. -/
def filled : V → V
  | .struct name fs => .struct name (fs ++ [("author_blocks_viewer", .none), ("quoted_author_blocks_viewer", .none), ("quoted_user_id", .none), ("retweeted_user_id", .none)])
  | v => v
def fetched (c : Case) : StageProof.Fetches (AttachProof.Query Float) V Built := { PhoenixSelectionProof.Examples.fetches c with
  join := fun vs => pure (vs.map fun _ => some ((c.rows.map Row.whole).map fun w => filled w.enc)) }

/-- **The Phoenix of this part.** Only `enter` sees the query of the server. -/
def viewed {A : Type} (g : Graph) (c : Case) : Full (AttachProof.Query Float) V A where
  flag _ _ _ := true
  leaves _ := leaves c
  fetches _ := fetched c
  query _ := lookups g
  part _ := PhoenixSelectionProof.Examples.part c
  sched _ _ := { unstable := RunnerComposition.sortKeys }
  dropped _ _ := false
  sorts _ := fun _ => RunnerComposition.sortKeys_sorts
  enter _ q := entered c q.userId (OutputProof.ints q.userFeatures.mutedUserIds)
  back q _ := q
  read := FullPostFeed.Example.seen

/-- **What the hydrator does in the run**, for any answers `f` of a service that never fails: the list of the query becomes `f n`, where `n` is the viewer of the query. -/
theorem lookup_gives (f : Nat → List Int) (c : Case) (n : Nat) (ids : List Int) (h : FiveProof.History Float) (k : Built) :
    let x := lookups { muted := fun n => .ok (f n) } h k
    let q := entered c n ids
    x.hydrate q = some (.ok (withMuted q (f n))) ∧ x.update q (withMuted q (f n)) = withMuted q (f n) ∧ mutedOf (withMuted q (f n)) = f n := by
  refine ⟨?_, ?_, muted_with c n ids (f n)⟩
  · show (looked (fun n => .ok (f n)) (viewerOf (entered c n ids))).map (fun r => r.map (withMuted (entered c n ids))) = _
    rw [viewer_entered, looked_ok]
    rfl
  · show withMuted (entered c n ids) ((written (mutedOf (entered c n ids)) (mutedOf (withMuted (entered c n ids) (f n)))).getD _) = _
    rw [written_is, muted_with]
    rfl

/-! ## Its run -/

/-- The parsed `execute_stages` of this Phoenix on the query `q`. -/
def runOn (g : Graph) (c : Case) (q : AttachProof.Query Float) :=
  StageProof.run (RunnerProof.composed (phoenix.leaves (fun _ _ => true) (leaves c)) (phoenix.fetches (fetched c))
    (phoenix.crew (lookups g) (PhoenixSelectionProof.Examples.part c) (fun _ => { unstable := RunnerComposition.sortKeys }) fun _ => false)) StageProof.Src.executeStages [.self, .query q] []

/-- **The run depends on the request through these two fields**, and on nothing else of it. -/
theorem same_run {A : Type} (g : Graph) (c : Case) (h : ServerProof.History (Held A) Built) (q : ServerProof.Query (Held A)) :
    (viewed g c).run h q = runOn g c (entered c q.userId (OutputProof.ints q.userFeatures.mutedUserIds)) := rfl

/-- What a run shows: the ids that it selected and those that the filters removed, and the viewer and the muted accounts in the query of its response. -/
def report (o : StageProof.Out (AttachProof.Query Float) V Built (StageProof.Val (AttachProof.Query Float) V Built × List (StageProof.Val (AttachProof.Query Float) V Built))) :
    Option (List Nat × List Nat × Nat × List Int) := match o with
  | .ok (.struct _ [_, (_, .cands f), (_, .cands s), (_, .arc (.query q))], _) _ => some (s.map idOf, f.map idOf, viewerOf q, mutedOf q)
  | _ => none

theorem report_is {o : StageProof.Out (AttachProof.Query Float) V Built (StageProof.Val (AttachProof.Query Float) V Built × List (StageProof.Val (AttachProof.Query Float) V Built))}
    {r : Delivery.Result (AttachProof.Query Float) V} {outs t} (done : o = .ok (StageProof.ResponseV r, outs) t) :
    report o = some (r.selected.map idOf, r.filtered.map idOf, viewerOf r.query, mutedOf r.query) := by
  subst done
  rfl

end ViewerToFeed
