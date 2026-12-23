import FollowingProof.Example
import FollowingProof.Edited

/-! What other texts would give, and what has no meaning here. -/
namespace FollowingProof.Example
open ForYou
open Bridge (Rs)

/-- **Each change of `source` shows.** Compare with `full_page`, `zero_id`, `two_posts`, `kept_id` and `emptied_page`. -/
theorem edited_source :
    request { posts := some (posts 101 200), blocked := [11] } (source := Edited.strictly) = .found [1070] (some (pageCode ⟨false, none⟩)) [2] ∧
    request { posts := some [post 30, post 0] } (source := Edited.withZero) = .found [30, 0, 1070] (some (pageCode ⟨false, some 0⟩)) [2] ∧
    request { posts := some [post 30, post 20] } (source := Edited.topId) = .found [30, 20, 1070] (some (pageCode ⟨false, some 30⟩)) [2] ∧
    request { posts := some [post 30, post 20 12], blocked := [12] } (source := Edited.fetchedIds) = .found [30, 1070] (some (pageCode ⟨false, some 20⟩)) [2] ∧
    request { posts := some [post 30, post 20] } (source := Edited.noPage) = .found [30, 20, 1070] none [2] ∧
    request { posts := some [post 30, post 20 12], blocked := [12] } (source := Edited.allPosts) = .found [30, 20, 1070] (some (pageCode ⟨false, some 30⟩)) [2] := by
  decide +kernel

/-- The query of viewer 5, who follows account 11. -/
def asked : Q Nat := let q := ask 5; { q with userFeatures := { q.userFeatures with followedUserIds := natsV [11] } }

/-- **`Reads` fails for another text of `enable`.** On an ads-only timeline the edited text says `true`, and the source is off. -/
theorem edited_enable : ¬ Reads (facts { adsOnly := some [5] }) WiringProof.reversePosts Edited.noGuard (host { adsOnly := some [5] }).on := fun h =>
  absurd (h asked [.nat 11] true rfl (by computes)) (by decide +kernel)

/-- Another field for the score gives another post. -/
theorem edited_post :
    let F := facts {}
    let c : Entry.Candidate := { tweetId := 1, score := some 0x3FF0000000000000 }
    let score := fun t => (fnRun F (level F t 3) t [candV c]).bind fun r => match r.1 with | .post p => some p.score | _ => none
    score Src.toScoredPost = some 0x3F800000 ∧ score Edited.otherScore = some 0 := by decide +kernel

/-! ## Refused -/

/-- What `source` with another text does. The inner pipeline selected one post. -/
def outcome (s : String) (cell : ServerProof.V Nat := .con "OnceLock" (.nat 0)) : Option String := (ServerProof.parseItem s).map fun f =>
  match runText (K := Unit) (facts {}) Src.toScoredPost (fun _ => pure (resultV ⟨ask 5, [post 3], [], [post 3], []⟩)) f
    [self, ServerProof.queryV { ask 5 with hidden := { (ask 5).hidden with followingPaginationMeta := cell } }] [] with
  | .ok _ _ => "ok" | .stuck => "stuck" | _ => "other"

/-- **What this evaluator does not read.** The published text has an outcome. A method that it does not know, a second `.await` inside an expression, `?` and a
write to something that is not a cell are `stuck`, so no theorem speaks of them. A struct pattern with `..` has no tree. -/
theorem refused :
    outcome Src.source.src = some "ok" ∧ outcome Src.source.src (cell := .list []) = some "stuck" ∧
    outcome "async fn source(&self, query: &Q) -> R { let result = self.pipeline.execute(query.clone()).await; Ok(result.selected_candidates.iter().rev().collect()) }" = some "stuck" ∧
    outcome "async fn source(&self, query: &Q) -> R { Ok(self.pipeline.execute(query.clone()).await) }" = some "stuck" ∧
    outcome "async fn source(&self, query: &Q) -> R { let result = self.pipeline.execute(query.clone()).await?; Ok(result) }" = some "stuck" ∧
    outcome "async fn source(&self, query: &Q) -> R { let S { a, .. } = query; Ok(a) }" = none := by decide +kernel

/-- What a function of one argument returns. -/
def answer (s : String) (v : ServerProof.V Nat) : Option String := (ServerProof.parseItem s).map fun f =>
  match fnRun (facts {}) (fun _ _ => none) f [v] with | some (.nat n, _) => toString n | some _ => "other" | none => "stuck"

/-- **`if let` goes to `else` only if the value certainly fails the pattern.** With a constant or an imported name it is `stuck`, also
below `Some` and in a pair. Before 2026-12-23 it went to `else`, where compiled Rust takes the first branch.
`checks/FollowingPath.py` runs each line in Rust. -/
theorem patterns :
    let one := fun s vs => vs.map (answer ("fn f(x: T) -> u64 { if let " ++ s ++ " = x { 1 } else { 2 } }"))
    one "Some(n)" [.some (.nat 3), .none] = [some "1", some "2"] ∧
    one "None" [.none, .some (.nat 3)] = [some "1", some "2"] ∧
    one "Some(3)" [.some (.nat 3), .some (.nat 4), .none] = [some "1", some "2", some "2"] ∧
    one "(Some(a), Some(b))" [.tup [.some (.nat 3), .some (.nat 4)], .tup [.some (.nat 3), .none], .tup [.none, .none]] =
      [some "1", some "2", some "2"] ∧
    one "LIMIT" [.nat 3] = [some "stuck"] ∧
    one "Kind::FIRST" [.tag "Kind::DEFAULT"] = [some "stuck"] ∧
    one "Some(LIMIT)" [.some (.nat 3), .none] = [some "stuck", some "2"] ∧
    one "Some(Following)" [.some (.tag "RequestType::Following")] = [some "stuck"] ∧
    one "(LIMIT, Some(b))" [.tup [.nat 3, .some (.nat 4)], .tup [.nat 3, .none]] = [some "stuck", some "2"] := by decide +kernel

/-- The same for every such pattern and value. -/
theorem if_let_unread {X : Type} (F : Facts X) (fns : Fns X) {x : String} {v : ServerProof.V X} {p : Rs} (t f : Rs) {env : ServerProof.Env X}
    (is : ServerProof.lookup x env = some v) (none_ : ServerProof.matchPat p v none = none)
    (unread : ServerProof.matchPat p v (some .fails) = none) : ev F fns (.ite (.letc p (.var x)) t f) env = none := by
  simp only [ev, is, Option.map_some, Option.bind_some, none_, unread, Option.bind_none]

end FollowingProof.Example
