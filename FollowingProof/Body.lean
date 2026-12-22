import FollowingProof.Posts
import Delivery

/-!
`ReverseChronPostsSource::source`, run from its text, for every answer of the pipeline inside.
-/
namespace FollowingProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type} (F : Facts X)

/-- What `ReverseChronPostsPipeline` gives. The candidates that were not selected are not in the Rust struct. -/
abbrev Chron (X : Type) := Delivery.Result (Query X) Entry.Candidate

def resultV (r : Chron X) : V X := .struct "PipelineResult"
  [("retrieved_candidates", .list (r.retrieved.map candV)), ("filtered_candidates", .list (r.filtered.map candV)),
   ("selected_candidates", .list (r.selected.map candV)), ("query", queryV r.query)]

/-- **The metadata of the page.** Whether the inner pipeline fetched as many posts as the source asks for, and the smallest ID above 0
among the posts that it selected. -/
def pageOf (r : Chron X) : Entry.Pagination where
  truncated := decide (r.retrieved.length ≥ 101)
  bottomTweetId := ((r.selected.map (·.tweetId)).filter fun id => decide (id > 0)).min?

def metaV (p : Entry.Pagination) : V X := .struct "FollowingPaginationMeta"
  [("response_truncated", .bool p.truncated), ("bottom_tweet_id", optV .nat p.bottomTweetId)]

def asMeta : V X → Option Entry.Pagination
  | .struct _ [(_, .bool t), (_, .none)] => some ⟨t, none⟩
  | .struct _ [(_, .bool t), (_, .some (.nat n))] => some ⟨t, some n⟩
  | _ => none

@[simp] theorem asMeta_enc (p : Entry.Pagination) : asMeta (metaV (X := X) p) = some p := by
  rcases p with ⟨t, _ | n⟩ <;> rfl

/-- The feed item for a candidate: its post, at position 0. -/
def itemOf (c : Entry.Candidate) : FeedItem X := ⟨0, .post (followingPost F c)⟩

/-- `ReverseChronPostsSource`. -/
def self : V X := .struct "ReverseChronPostsSource" [("pipeline", .obj "ReverseChronPostsPipeline")]

/-- The call that the source awaits. -/
abbrev executeCall (q : Query X) : Call X := ⟨.obj "ReverseChronPostsPipeline", "execute", [queryV q]⟩

/-- The cell for the page is a `OnceLock` at the address `a`. -/
def CellAt (q : Query X) (a : Nat) : Prop := q.hidden.followingPaginationMeta = .con "OnceLock" (.nat a)

/-! ## One statement at a time -/

section
variable {F} {fns : Fns X} {ask : Call X → M (Event X K) Empty (V X)} {s rest r as e : Rs} {env : Env X}

theorem exec_await {p : Rs} {m : String} {who : V X} {vs : List (V X)} (is : kindOf s = .await p r m as) (recv : ev F fns r env = some (who, env))
    (given : evs F fns as env = some (vs, env)) : exec F fns ask (.cons s rest) env =
      ask ⟨who, m, vs⟩ >>= fun v => orStuck (matchPat p v .none) >>= fun b => exec F fns ask rest (b ++ env) := by
  simp only [exec, is, recv, given, orStuck_some, pure_bind]

theorem exec_set {a : Rs} {n : Nat} {v : V X} (is : kindOf s = .set r a) (recv : ev F fns r env = some (.con "OnceLock" (.nat n), env))
    (given : ev F fns a env = some (v, env)) : exec F fns ask (.cons s rest) env = record (.call (setCall n v)) (exec F fns ask rest env) := by
  simp only [exec, is, recv, given, orStuck_some, pure_bind, asCell, ite_true]

theorem exec_let {x : String} {ty : Rs} {v : V X} (is : kindOf (.letS (.var x) ty e .nil) = .plain) (more : rest ≠ .nil) (value : ev F fns e env = some (v, env)) :
    exec F fns ask (.cons (.letS (.var x) ty e .nil) rest) env = exec F fns ask rest ((x, v) :: env) := by
  simp only [exec, is, ev, value, matchPat, bound, Option.bind_some, Option.map_some, orStuck_some, pure_bind, more, ite_false, List.cons_append, List.nil_append]

theorem exec_last {v : V X} {env' : Env X} (is : kindOf s = .plain) (value : ev F fns s env = some (v, env')) :
    exec F fns ask (.cons s .nil) env = pure v := by
  simp only [exec, is, value, orStuck_some, pure_bind, ite_true]
end

theorem ok_text {F : Facts X} {fns : Fns X} {r : Rs} {env : Env X} {v : V X} (value : ev F fns r env = some (v, env)) :
    ev F fns (.call (.path "Ok") (.cons r .nil)) env = some (.ok v, env) := by evals [value]

/-- `min` of an iterator over IDs. -/
theorem min_text {F : Facts X} {fns : Fns X} {r : Rs} {env : Env X} {ids : List Nat} {vs : List (V X)} (recv : ev F fns r env = some (.list vs, env))
    (is : vs = ids.map .nat) : ev F fns (.mcall r "min" .nil .nil) env = some (optV .nat ids.min?, env) := by
  subst is
  have e : minOf (ids.map (V.nat (X := X))) = some (optV .nat ids.min?) := by
    show (asNats (natsV ids)).map _ = _
    rw [asNats_enc]; rfl
  evals [recv, e]

/-- **The source, from its text.** It runs the inner pipeline once, on the query that it was given, whatever that pipeline then does. If the
pipeline comes back with `r`, the source sets the cell of the query once, to `pageOf r`, and gives `Ok` with one item for each selected
candidate, in order. If the pipeline panics or hangs, so does the source, and the cell is not set. -/
theorem source_text {ask : Call X → M (Event X K) Empty (V X)} {q : Query X} {a : Nat} (cell : CellAt q a) {m : M (Event X K) Empty (Chron X)}
    (inner : ask (executeCall q) = m >>= fun r => pure (resultV r)) :
    runText F Src.toScoredPost ask Src.source [self, queryV q] = m >>= fun r =>
      record (.call (setCall a (metaV (pageOf r)))) (pure (.ok (itemsV (r.selected.map (itemOf F))))) := by
  have limit := limit_text F Src.toScoredPost 1
  have convert : ∀ c, level F Src.toScoredPost 3 "post_candidate_to_scored_post" [candV c] = some (.post (followingPost F c)) :=
    fun c => level_call F Src.toScoredPost rfl (post_text F Src.toScoredPost 1 c)
  obtain ⟨fs, gs, h⟩ := read q
  have cell := h.cell.trans (congrArg some cell)
  unfold executeCall at inner
  rw [h.eq] at inner ⊢
  show exec F (level F Src.toScoredPost 3) ask _ [("self", self), ("query", .struct "ScoredPostsQuery" fs)] = _
  generalize level F Src.toScoredPost 3 = fns at limit convert ⊢
  refine (exec_await (who := .obj "ReverseChronPostsPipeline") (vs := [.struct "ScoredPostsQuery" fs]) rfl (by evals [self]) (by evals [])).trans ?_
  rw [inner, bind_assoc]
  refine step_congr rfl fun r => ?_
  simp only [pure_bind, matchPat, bound, orStuck_some, List.cons_append, List.nil_append]
  have tweet : ∀ c, fieldOf (X := X) "tweet_id" (candV c) = some (.nat c.tweetId) := fun c => rfl
  have selected : fieldOf "selected_candidates" (resultV r) = some (.list (r.selected.map candV)) := rfl
  have retrieved : fieldOf "retrieved_candidates" (resultV r) = some (.list (r.retrieved.map candV)) := rfl
  generalize resultV r = result at selected retrieved ⊢
  refine (exec_let (v := .bool (pageOf r).truncated) rfl (by simp) ?_).trans ?_
  · simp (decide := true) only [ev, evs, lookup, ite_true, ite_false, Option.map_some, Option.bind_some, retrieved, lib, limit, List.length_map, natOp, Option.some_or]
    rfl
  refine (exec_let (v := optV .nat (pageOf r).bottomTweetId) rfl (by simp) (min_text (filter_text (as := r.selected) (g := fun c : Entry.Candidate => .nat c.tweetId)
    (h := fun c => decide (c.tweetId > 0)) (map_text (g := candV) (same_text (by simp) ?_) fun c => ?_) fun c => ?_) ?_)).trans ?_
  · simp (decide := true) only [ev, lookup, ite_true, ite_false, Option.map_some, Option.bind_some, selected]
  · simp (decide := true) only [applied, bindParams, matchPat, bound, ev, List.cons_append, List.nil_append, lookup, ite_true, ite_false,
      Option.map_some, Option.bind_some, tweet]
  · evals [applied]
  · rw [List.filter_map, List.map_map]; rfl
  refine (exec_set (n := a) (v := metaV (pageOf r)) rfl (by evals [cell]) (by evals []; rfl)).trans (congrArg _ ?_)
  have items : itemsV (r.selected.map (itemOf F)) = V.list (X := X) (r.selected.map fun c => itemV (itemOf F c)) := by
    show V.list (List.map _ (List.map _ _)) = _
    rw [List.map_map]; rfl
  rw [items]
  refine exec_last rfl (ok_text (same_text (by simp) (map_text (g := candV) (same_text (by simp) ?_) fun c => ?_)))
  · simp (decide := true) only [ev, lookup, ite_true, ite_false, Option.map_some, Option.bind_some, selected]
  · evals [applied, convert]
    rfl

end FollowingProof
