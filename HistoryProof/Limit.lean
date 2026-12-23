import HistoryProof.Facts
import HistoryProof.Witness

/-!
What the limit on the number of IDs does to a post that was served.

The limit counts IDs, not posts. A repost takes two places: its own ID and then that of the original. A reply that was stored with ancestors takes one place for each. So
the limit can fall inside one served item. `repost_split` says what happens for a repost, for every history. If its own ID has the last place, the repost is listed and
**the original is not**.
-/
namespace HistoryProof
open Bridge hiding asU64
variable {F : Type}

/-- What the limit leaves, if the IDs in the window are known. -/
theorem cut_at {h : List Response} {now : Int} {minutes : Nat} {a b : List Nat} (w : windowIds h now minutes = a ++ b) : recentList h now minutes a.length = a := by
  rw [capped, w, List.take_left']; rfl

theorem blocked_any (ids : List Nat) (c : Cand F) : blocked ids c = true ↔ ∃ x ∈ related c, x ∈ ids := by
  simp only [blocked, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq]

/-- **The limit around a repost**, for every history. `r` is the ID of the repost and `o` that of its original. `newer` are the IDs that come before them.

1. If `newer` fills the list, neither counts.
2. **If one place is left, only the repost counts.** The original, its other reposts and its direct replies stay, unless they are blocked by an ID in `newer`.
3. If two places are left, both count. -/
theorem repost_split {h : List Response} {now : Int} {minutes : Nat} {newer older : List Nat} {r o : Nat} (w : windowIds h now minutes = newer ++ r :: o :: older) (c : Cand F) :
    (blocked (recentList h now minutes newer.length) c = true ↔ ∃ x ∈ related c, x ∈ newer) ∧
    (blocked (recentList h now minutes (newer.length + 1)) c = true ↔ ∃ x ∈ related c, x ∈ newer ∨ x = r) ∧
    ∀ max, newer.length + 2 ≤ max → r ∈ related c ∨ o ∈ related c → blocked (recentList h now minutes max) c = true := by
  refine ⟨by rw [cut_at w, blocked_any], ?_, fun max room is => ?_⟩
  · have := cut_at (a := newer ++ [r]) (b := o :: older) (by simpa using w)
    rw [List.length_append, List.length_singleton] at this
    rw [this, blocked_any]; simp
  · rw [blocked_any]
    have two : ∀ x, x = r ∨ x = o → x ∈ recentList h now minutes max := by
      intro x e
      have : x ∈ recentList h now minutes (newer.length + 2) := by
        have := cut_at (a := newer ++ [r, o]) (b := older) (by simpa using w)
        rw [List.length_append] at this
        rw [show newer.length + 2 = newer.length + [r, o].length from rfl, this]
        rcases e with rfl | rfl <;> simp
      rw [capped] at this ⊢
      exact List.mem_of_mem_take (by rwa [List.take_take, Nat.min_eq_left room])
    rcases is with m | m
    · exact ⟨r, m, two r (.inl rfl)⟩
    · exact ⟨o, m, two o (.inr rfl)⟩

/-- **The places that one served post takes, in order**, from the text that stores it: the post, or its ancestors and it by number, and after each of these the original of a
repost. -/
theorem stored_order (fm : FloatModel F) (name : String) (p : Post F) (position : Int) (small : ∀ id ∈ p.original :: p.id :: p.ancestors, id < 2 ^ 64) :
    ∃ es, (runWrite fm name Src.buildPostEntries p position).bind readEntries = .some es ∧
      (∀ t, (⟨t, es⟩ : Response).list = (shown p).flatMap fun id => id :: if p.original = 0 then [] else [p.original]) ∧
      (∀ t, (⟨t, es⟩ : Response).list.length = (p.ancestors.length + 1) * if p.original = 0 then 1 else 2) ∧
      (p.ancestors = [] → p.original ≠ 0 → ∀ t, (⟨t, es⟩ : Response).list = [p.id, p.original]) := by
  have o : p.original < 2 ^ 64 := small _ (by simp)
  have lt : ∀ y ∈ shown p, y < 2 ^ 64 := by
    intro y m
    by_cases h : p.ancestors = []
    · simp only [shown, h, ite_true, List.mem_singleton] at m; exact small y (by simp [m])
    · simp only [shown, h, ite_false, List.mem_mergeSort, List.mem_append, List.mem_singleton] at m
      exact small y (by rcases m with m | m <;> simp [m])
  have all : ∀ t, (⟨t, (shown p).map (tweetEntry p)⟩ : Response).list = (shown p).flatMap fun id => id :: if p.original = 0 then [] else [p.original] := by
    intro t
    have kept : ((shown p).map (tweetEntry p)).filter (·.kind != "EntityIdType::VIDEO_CAROUSEL_MODULE") = (shown p).map (tweetEntry p) := by
      rw [List.filter_eq_self]; intro e m
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 m
      show ("EntityIdType::TWEET" != "EntityIdType::VIDEO_CAROUSEL_MODULE") = true
      decide
    rw [Response.list, kept, List.flatMap_map]
    have each : ∀ l : List Nat, (∀ y ∈ l, y < 2 ^ 64) → l.flatMap (fun id => (tweetEntry p id).list) = l.flatMap fun id => id :: if p.original = 0 then [] else [p.original] := by
      intro l
      induction l with
      | nil => intro _; simp only [List.flatMap_nil]
      | cons a l ih => intro h; rw [List.flatMap_cons, List.flatMap_cons, entry_list p (h a (by simp)) o, ih fun y m => h y (by simp [m])]
    exact each _ lt
  refine ⟨(shown p).map (tweetEntry p), by rw [post_run, Option.bind_some, entries_read], all, fun t => ?_, fun none some t => ?_⟩
  · have count : (shown p).length = p.ancestors.length + 1 := by
      by_cases h : p.ancestors = [] <;> simp [shown, h]
    rw [all, ← count]
    generalize shown p = l
    induction l with
    | nil => simp
    | cons a l ih => by_cases z : p.original = 0 <;> simp only [z, ite_true, ite_false, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢ <;> omega
  · rw [all]; simp [shown, none, some]

namespace Example

/-- Post 10, its reposts 11 and 16, and the direct reply 12. -/
def family : List (Cand F) := [post, { tweet_id := 11, author_id := 2, retweeted_tweet_id := some 10 }, { tweet_id := 16, author_id := 3, retweeted_tweet_id := some 10 },
  { tweet_id := 12, author_id := 2, in_reply_to_tweet_id := some 10 }]
/-- `n` other posts a minute ago, and before them the repost 11 of post 10. -/
def before (n : Nat) : List Response := [showed 60000 ((List.range n).map fun i => ((i + 1000 : Nat) : Int)), reposted 60001 11 10]
def stay (h : List Response) : List Nat := (family.filter fun c : Cand Unit => !blocked (list h) c).map (·.tweet_id)

/-- **The edge at 100**, with the published settings. After 98 newer IDs the repost blocks the whole family. **After 99 it blocks only itself**: post 10, its other repost
and its reply stay. After 100 it blocks nothing. -/
theorem cut : stay (before 98) = [] ∧ stay (before 99) = [10, 16, 12] ∧ stay (before 100) = [10, 11, 16, 12] := by simp only [stay, list_quick]; decide +kernel

/-- **One response can be longer than the list.** 35 replies, each stored with its parent and its root, are 105 IDs. Of the 34th thread only the root 1033 is listed. The
replies 3033 and 3034 were served in the newest response and are not listed. -/
theorem long_page : let page := showed 1 ((List.range 35).flatMap fun i => [((1000 + i : Nat) : Int), ((2000 + i : Nat) : Int), ((3000 + i : Nat) : Int)])
    page.list.length = 105 ∧ (list [page]).length = 100 ∧ (list [page]).contains 3032 = true ∧ (list [page]).contains 1033 = true ∧
    (list [page]).contains 3033 = false ∧ (list [page]).contains 3034 = false := by simp only [list_quick]; decide +kernel

end Example

theorem keeps_congr {p q : Cand F → Bool} {cs : List (Cand F)} (h : ∀ c ∈ cs, p c = q c) : keeps p cs = keeps q cs := by
  have r : (cs.filter fun c => !p c) = cs.filter fun c => !q c := List.filter_congr fun c m => by rw [h c m]
  rw [keeps, keeps, List.filter_congr h, r]

open FieldProof ServerProof NetworkProof WiringProof ForYou in
open FieldProof.Example (X inner) in
/-- **The edge, from the history through both pipelines to the parsed filter.** All assumptions of `history_decides` are met here by stand-ins for the components. 99 newer
IDs, then the repost 11: of the family the filter removes only the repost. -/
theorem cut_in_feed (fm : FloatModel F) (q : ServerProof.Query X) (at_ : q.requestTimeMs = Example.now) (b : Bridge.Query F) :
    let O := looking (textHelpers fm .int id {}) (some (Example.before 99)) []
    b.served_ids = (((inner none).pipeline phoenix).query ((O.pipeline forYou).query q)).servedIds →
      servedFilter fm b Example.family = some (keeps (fun c => c.tweet_id != 11) Example.family) := by
  intro O same
  obtain ⟨fo, f, switches, ⟨k, hk, type, text⟩, g, hg, gate⟩ := history_applies fm {} (some (Example.before 99)) id (fun _ => .ok []) 0
  have r := (history_decides (.inl rfl) fo f switches hk type hg gate fm (S := {}) (by decide) (by rw [InRange, at_]; decide) (text q) b Example.family same).2.2 _ _ _ rfl
  rw [r]
  refine congrArg some (keeps_congr fun c m => ?_)
  have ids : recentList (Example.before 99 ++ elsewhere false id (fun _ => .ok []) 0) q.requestTimeMs 10 100 = quick (Example.before 99) Example.now 10 100 := by
    rw [at_, recent_quick]; rfl
  show (!blocked (recentList (Example.before 99 ++ elsewhere false id (fun _ => .ok []) 0) q.requestTimeMs 10 100) c) = _
  rw [ids]
  simp only [Example.family, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> kernel_rfl

end HistoryProof
