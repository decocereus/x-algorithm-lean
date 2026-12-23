import OuterSourceProof.Model

/-!
`PushToHomeSource` does what `pushed` says, for every query and every answer of its two clients.
-/
namespace OuterSource
open ForYou
open Bridge (Rs)
set_option maxRecDepth 100000

variable (C : Clients) (a : Asked)

theorem face_items (author : Nat) (viewer post l : Val) (rs : List (Option Int)) : let s : St := { env := [("replies", l), ("author_id", nat author), ("focal_tweet_id", post), ("viewer_id", viewer), ("self", .tag "self")] }
    each (fun x => do match ← closureAt (leaf C a) Src.topRepliers 0 [x] with | .some y => pure [y] | .none => pure [] | _ => stuck) (rs.map replyV) s =
      .ok (rs.map fun r => ((face author r).map Val.int).toList) s := by
  intro s
  refine each_run _ fun r _ => ?_
  cases r with
  | none => by_kernel
  | some n =>
    cases e : u64 n == (author : Int) <;> simp only [face, bne, e] <;> resume e <;> by_kernel

theorem faces_flat (author : Nat) (rs : List (Option Int)) : (rs.map fun r => ((face author r).map Val.int).toList).flatten = (rs.filterMap (face author)).map .int := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases h : face author r <;> simp_all

theorem faces_text (viewer post author : Nat) : run (leaf C a) Src.topRepliers [.tag "self", nat viewer, nat post, nat author] =
    (faces C viewer post author).done fun l => .list (l.map .int) := by
  unfold faces
  cases h : C.replies viewer post post author with
  | gave r =>
    resume h
    cases r with
    | error e => by_kernel
    | ok rs =>
      resume face_items C a author (nat viewer) (nat post) (.list (rs.map replyV)) rs
      show _ = Done.gave (.list (((rs.filterMap (face author)).take 3).map .int))
      rw [List.map_take, ← faces_flat]
      by_kernel
  | _ => resume h; by_kernel

theorem lookup_core (id : Nat) (m : List (Nat × Except Val (Option Core))) :
    lookup (id : Int) (m.map fun (k, r) => ((k : Int), result (opt coreV) r)) = (lookup id m).map (result (opt coreV)) := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨k, r⟩ := p
    simp only [List.map_cons, lookup, Int.natCast_inj, ih]
    split <;> rfl

section
variable {C a} {id : Nat} (p : a.pushedPost = some id) {m : List (Nat × Except Val (Option Core))} (h : C.core [id] = .gave m)
include p h

theorem push_missing (e : lookup id m = none) : sourceOf C a Src.pushSource = .gave (.ok (.list [])) := by
  have e := (lookup_core id m).trans (congrArg _ e)
  resume p; resume h; repeat resume e
  by_kernel

theorem push_failed {x : Val} (e : lookup id m = some (.error x)) :
    sourceOf C a Src.pushSource = .gave (.err (message "PushToHomeSource: TES error for tweet {focal_tweet_id}: {e}")) := by
  have e := (lookup_core id m).trans (congrArg _ e)
  resume p; resume h; repeat resume e
  by_kernel

theorem push_empty (e : lookup id m = some (.ok none)) : sourceOf C a Src.pushSource = .gave (.ok (.list [])) := by
  have e := (lookup_core id m).trans (congrArg _ e)
  resume p; resume h; repeat resume e
  by_kernel

theorem push_reply {author n : Nat} {c : Option Nat} (e : lookup id m = some (.ok (some ⟨author, some n, c⟩))) :
    sourceOf C a Src.pushSource = .gave (.ok (.list [madeV { piece := .push ⟨id, author, n, c.getD 0, []⟩ }])) := by
  have e := (lookup_core id m).trans (congrArg _ e)
  resume p; resume h; repeat resume e
  cases c <;> by_kernel

theorem push_root {author : Nat} {c : Option Nat} (e : lookup id m = some (.ok (some ⟨author, none, c⟩))) :
    sourceOf C a Src.pushSource =
      (faces C a.userId id author).done fun fs => .ok (.list [madeV { piece := .push ⟨id, author, 0, c.getD 0, fs⟩ }]) := by
  have e := (lookup_core id m).trans (congrArg _ e)
  have f := faces_text C a a.userId id author
  cases r : faces C a.userId id author <;> rw [r] at f <;> resume p <;> resume h <;> (repeat resume e) <;> resume f <;> cases c <;> by_kernel
end

theorem push_text : sourceOf C a Src.pushSource = (pushed C a).done itemsV := by
  unfold pushed
  cases p : a.pushedPost with
  | none =>
    repeat resume p
    by_kernel
  | some id =>
    cases h : C.core [id] with
    | gave m =>
      cases e : lookup id m with
      | none => exact (push_missing p h e).trans (by simp only [h, e, Call.then]; rfl)
      | some r =>
        rcases r with x | _ | ⟨author, _ | n, c⟩
        · exact (push_failed p h e).trans (by simp only [h, e, Call.then]; rfl)
        · exact (push_empty p h e).trans (by simp only [h, e, Call.then]; rfl)
        · refine (push_root p h e).trans ?_
          cases f : faces C a.userId id author <;> simp only [h, e, f, Call.then] <;> rfl
        · exact (push_reply p h e).trans (by simp only [h, e, Call.then]; rfl)
    | _ => simp only [h, Call.then]; resume p; resume h; by_kernel

end OuterSource
