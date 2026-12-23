import OuterFilterProof.Helpers

/-!
`OrganicSameAuthorAdFilter` and `PushToHomeDedupFilter`: their texts give `organic` and `push_`, on every feed.
-/
namespace OuterFilter
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type}

theorem as_result (a b : List (FeedItem X)) : asResult (.struct "FilterResult" [("kept", .list (a.map .item)), ("removed", .list (b.map .item))]) = some (a, b) := by
  simp only [asResult, as_items]; rfl

theorem pushed_or (R : Reads X) (q : Query X) (s : St X) : method R "unwrap_or" (optInt q.pushToHomePostId) [.int 18446744073709551615] s = .ok (.int (pushId q)) s := by
  unfold pushId; cases q.pushToHomePostId <;> rfl

theorem int_ne (a b : Nat) : ((a : Int) != (b : Int)) = (a != b) := by
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne]; omega

theorem push_text (T : Texts) (R : Reads X) (n : Nat) (q : Query X) (cs : List (FeedItem X)) : runFilter T R Src.push n q cs = .gives (push_ q cs) := by
  unfold runFilter asRan Src.push
  crunch [linked_reads, pushed_or]
  rw [split_run (p := notPushed (pushId q)) cs]
  · crunch [linked_reads, as_result]; rfl
  · intro c _
    obtain ⟨at_, k⟩ := c
    unfold notPushed postOf
    cases k with
    | post p => crunch [int_ne]; cases p.tweetId != pushId q <;> crunch [int_ne]
    | _ => crunch []

theorem has_u64 {n : Int} (ns : List Nat) (h : isU64 n = true) : hasInt (X := X) n (ns.map fun (m : Nat) => .int m) = ns.contains n.toNat := by
  unfold isU64 at h
  rw [← has_ints (X := X), Int.toNat_of_nonneg (of_decide_eq_true h).1]

theorem flat_posts {α β : Type} (g : α → Option β) (f : β → Val X) (cs : List α) :
    (cs.map fun c => (g c).toList.map f).flatten = (cs.filterMap g).map f := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.flatten_cons, ih, List.filterMap_cons]; cases g c <;> rfl

theorem flat_ints {α : Type} (g : α → List Nat) (ps : List α) :
    (ps.map fun p => (g p).map fun (n : Nat) => (.int n : Val X)).flatten = (ps.flatMap g).map fun (n : Nat) => .int n := by
  rw [List.map_flatMap, List.flatMap_def]

theorem organic_text (T : Texts) (R : Reads X) (n : Nat) (q : Query X) (cs : List (FeedItem X)) : runFilter T R Src.organic n q cs = .gives (organic R cs) := by
  have authors : ((cs.filterMap postOf).flatMap fun p => p.authorId :: p.retweetedUserId :: p.ancestorUsers).filter (fun x => decide (0 < x)) = organicAuthors cs := rfl
  unfold runFilter asRan Src.organic
  crunch [linked_reads]
  rw [each_run (h := fun c => ((postOf c).toList.map .post)) cs]
  · crunch [linked_reads, flat_posts]
    rw [each_run (h := fun (p : Entry.Post) => ([p.authorId, p.retweetedUserId] ++ p.ancestorUsers).map fun (n : Nat) => (.int n : Val X))]
    · crunch [flat_ints]
      rw [split_run (p := (0 < ·))]
      · crunch [authors]
        rw [split_run (p := freshAuthor R (organicAuthors cs)) cs]
        · crunch [as_result]; rfl
        · intro c _
          obtain ⟨at_, k⟩ := c
          unfold freshAuthor adOf
          cases k with
          | other x =>
            rcases h : R.ad x with _ | a
            · crunch [h]
            · obtain ⟨id, author⟩ := a
              cases i : isU64 author
              · crunch [h, i]
              · crunch [h, i, has_u64 _ i]
          | _ => crunch []
      · intro m _
        crunch [Int.natCast_pos]
    · intro p _
      crunch [List.map_cons]
  · intro c _
    obtain ⟨at_, k⟩ := c
    unfold postOf
    cases k with
    | post p => crunch []; rfl
    | _ => crunch []; rfl
end OuterFilter
