import HistoryProof.Decide

/-! What follows from the texts, and runs on concrete histories. -/
namespace HistoryProof
open Bridge hiding asU64
variable {F : Type}

/-! ## Which posts are in the list -/

/-- All IDs in the window, before the limit. -/
def windowIds (h : List Response) (now : Int) (minutes : Nat) : List Nat := ((h.filter (inWindow now minutes)).mergeSort newer).flatMap Response.list

/-- The limit cuts the end of this list, so the oldest responses. -/
theorem capped (h : List Response) (now : Int) (minutes max : Nat) : recentList h now minutes max = (windowIds h now minutes).take max := rfl

theorem in_window (h : List Response) (now : Int) (minutes : Nat) (x : Nat) :
    x ∈ windowIds h now minutes ↔ ∃ r ∈ h, (∃ t, r.time = some t ∧ now - minutes * 60000 ≤ t) ∧ x ∈ r.list := by
  have w : ∀ r, inWindow now minutes r = true ↔ ∃ t, r.time = some t ∧ now - minutes * 60000 ≤ t := by
    intro r
    rcases r with ⟨_ | t, es⟩ <;> simp [inWindow]
  simp only [windowIds, List.mem_flatMap, List.mem_mergeSort, List.mem_filter, w, and_assoc]

/-- An item puts in its post and, for a repost, the original, unless it is part of a video carousel. -/
theorem in_response (r : Response) (x : Nat) : x ∈ r.list ↔
    ∃ e ∈ r.entries, e.kind ≠ "EntityIdType::VIDEO_CAROUSEL_MODULE" ∧ ∃ is, e.ids = some is ∧ ∃ i ∈ is, i.tweet.map asU64 = some x ∨ i.source.map asU64 = some x := by
  simp only [Response.list, List.mem_flatMap, List.mem_filter, bne_iff_ne, ne_eq, and_assoc]
  refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_
  rcases e with ⟨k, _ | is⟩
  · simp [Entry.list]
  · simp only [Entry.list, Option.getD_some, List.mem_flatMap, Option.some.injEq, exists_eq_left']
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rcases i with ⟨_ | a, _ | b⟩ <;> simp [Ids.list, eq_comm]

/-- **Listed exactly if shown in the window**, as long as the window does not hold more than `max` IDs. A post counts each time it was shown. -/
theorem listed_iff {h : List Response} {now : Int} {minutes max : Nat} (few : (windowIds h now minutes).length ≤ max) (x : Nat) :
    x ∈ recentList h now minutes max ↔ ∃ r ∈ h, (∃ t, r.time = some t ∧ now - minutes * 60000 ≤ t) ∧ x ∈ r.list := by
  rw [capped, List.take_of_length_le few, in_window]

/-- Without the condition on the number one direction is left: what is listed was shown in the window. -/
theorem listed_shown {h : List Response} {now : Int} {minutes max : Nat} {x : Nat} (m : x ∈ recentList h now minutes max) :
    ∃ r ∈ h, (∃ t, r.time = some t ∧ now - minutes * 60000 ≤ t) ∧ x ∈ r.list := (in_window ..).1 (List.mem_of_mem_take m)

theorem blocked_iff (ids : List Nat) (c : Cand F) : blocked ids c = true ↔
    c.tweet_id ∈ ids ∨ (∃ o, c.retweeted_tweet_id = some o ∧ o ∈ ids) ∨ ∃ p, c.in_reply_to_tweet_id = some p ∧ p ∈ ids := by
  simp only [blocked, related, List.any_cons, List.any_append, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
  cases c.retweeted_tweet_id <;> cases c.in_reply_to_tweet_id <;> simp

/-! ## A post that the server showed -/

/-- **What one served post blocks**, from the text that stores it to the filter. The response held only the post `p`, at the time `t`, and nothing else is in the
history. A candidate is dropped exactly if it, its original or its direct parent is `p`, an ID in the `ancestors` of `p`, or the original of `p`. After the window it is dropped by
nothing here. -/
theorem after_serving (fm : FloatModel F) (name : String) (p : Post F) (position : Int) (small : ∀ id ∈ p.original :: p.id :: p.ancestors, id < 2 ^ 64) (t now : Int) (minutes max : Nat) :
    ∃ es, (runWrite fm name Src.buildPostEntries p position).bind readEntries = .some es ∧
      ∀ c : Cand F, (now - minutes * 60000 ≤ t → (windowIds [⟨some t, es⟩] now minutes).length ≤ max →
          (blocked (recentList [⟨some t, es⟩] now minutes max) c = true ↔ ∃ x ∈ related c, x = p.id ∨ x ∈ p.ancestors ∨ (p.original ≠ 0 ∧ x = p.original))) ∧
        (t < now - minutes * 60000 → blocked (recentList [⟨some t, es⟩] now minutes max) c = false) := by
  obtain ⟨es, run, ids⟩ := stored_ids fm name p position small
  refine ⟨es, run, fun c => ⟨fun recent few => ?_, fun old => ?_⟩⟩
  · simp only [blocked, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq, listed_iff few, List.mem_singleton, exists_eq_left, ids]
    refine exists_congr fun x => and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨⟨t, rfl, recent⟩, h⟩⟩
  · rw [← Bool.not_eq_true, blocked, List.any_eq_true]
    rintro ⟨x, _, m⟩
    rw [List.contains_eq_mem, decide_eq_true_eq] at m
    obtain ⟨r, mr, ⟨t', e, h⟩, _⟩ := listed_shown m
    rw [List.mem_singleton] at mr
    subst mr
    cases e
    omega

/-! ## The published settings -/

def flagged (n : String) (v : Val F) : List (String × Val F) → Prop := fun l => assoc n l = some v

/-- **The defaults in the release**: 10 minutes, 100 IDs, only this platform, the lookup on, the filter on for every request, and the three intervals of the modules.
What X runs with is not in the release. -/
theorem published_settings (fm : FloatModel F) : let S : Settings := {}
    featureTable fm Src.declarations = [("ExcludeServedTweetIdsDuration", .int .u32 S.minutes), ("ExcludeServedTweetIdsNumber", usz S.max), ("EnableCrossPlatformServedIds", .bool S.cross),
      ("EnableUrtMigrationComponents", .bool true), ("EnableServedFilterAllRequests", .bool true), ("WhoToFollowFatigueHours", .int .u32 S.followHours),
      ("FeedSurveyFatigueMinutes", .int .u32 S.surveyMinutes), ("VideoCarouselFatigueMinutes", .int .u32 S.carouselMinutes)] := by dsimp only; kernel_rfl

/-! ## Runs of the kernel

The kernel cannot run `List.mergeSort`. `sort_insert` says that it is the same as putting one element after the other in its place. -/

def putIn (r : Response) : List Response → List Response
  | [] => [r]
  | a :: l => if newer r a then r :: a :: l else a :: putIn r l

theorem newer_trans (a b c : Response) : newer a b = true → newer b c = true → newer a c = true := by
  rcases a with ⟨_ | a, _⟩ <;> rcases b with ⟨_ | b, _⟩ <;> rcases c with ⟨_ | c, _⟩ <;> simp [newer, optLe]
  omega
theorem newer_total (a b : Response) : (newer a b || newer b a) = true := by
  rcases a with ⟨_ | a, _⟩ <;> rcases b with ⟨_ | b, _⟩ <;> simp [newer, optLe]
  omega

theorem putIn_at (r : Response) : ∀ l₁ l₂ : List Response, (∀ a ∈ l₁, newer r a = false) → (∀ a ∈ l₂, newer r a = true) → putIn r (l₁ ++ l₂) = l₁ ++ r :: l₂
  | [], [], _, _ => rfl
  | [], a :: l, _, h => by simp [putIn, h a]
  | a :: l₁, l₂, h, h' => by
    rw [List.cons_append, putIn, h a (by simp), putIn_at r l₁ l₂ (fun b m => h b (by simp [m])) h']; rfl

theorem sort_insert (l : List Response) : l.mergeSort newer = l.foldr putIn [] := by
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨l₁, l₂, whole, rest, before⟩ := List.mergeSort_cons newer_trans newer_total r l
    have sorted := List.pairwise_mergeSort newer_trans newer_total (r :: l)
    rw [whole] at sorted
    have after := (List.pairwise_cons.1 (List.pairwise_append.1 sorted).2.1).1
    rw [List.foldr_cons, ← ih, whole, rest, putIn_at r l₁ l₂ (fun a m => by simpa using before a m) after]

/-- `recentList` in a form that the kernel runs. -/
def quick (h : List Response) (now : Int) (minutes max : Nat) : List Nat := (((h.filter (inWindow now minutes)).foldr putIn []).flatMap Response.list).take max
theorem recent_quick : recentList = quick := by funext h now minutes max; rw [recentList, quick, sort_insert]

namespace Example

def now : Int := 1700000000000
/-- A response that showed these posts, `ago` milliseconds before the request. -/
def showed (ago : Int) (ids : List Int) : Response := ⟨some (now - ago), ids.map fun i => ⟨"EntityIdType::TWEET", some [⟨some i, none⟩]⟩⟩
def reposted (ago : Int) (post original : Int) : Response := ⟨some (now - ago), [⟨"EntityIdType::TWEET", some [⟨some post, some original⟩]⟩]⟩
def carousel (ago : Int) (ids : List Int) : Response := ⟨some (now - ago), [⟨"EntityIdType::VIDEO_CAROUSEL_MODULE", some (ids.map fun i => ⟨some i, none⟩)⟩]⟩
/-- With the published settings. -/
def list (h : List Response) : List Nat := recentList h now 10 100
theorem list_quick : list = fun h => quick h now 10 100 := by funext h; rw [list, recent_quick]

/-- **The window**: 10 minutes ago to the millisecond counts, one millisecond more does not. A response without a time does not count, one from the future does. -/
theorem window : list [showed 600000 [1]] = [1] ∧ list [showed 600001 [1]] = [] ∧ list [⟨none, (showed 0 [1]).entries⟩] = [] ∧ list [showed (-5) [1]] = [1] := by simp only [list_quick]; decide +kernel

/-- **The limit**: the 100th ID counts and the 101st does not. The newest response comes first, whatever the order in the history. A post that was shown twice takes two places. -/
theorem limit : let many := (List.range 100).map fun n => ((n + 1 : Nat) : Int)
    (list [showed 1 (many ++ [101])]).contains 100 = true ∧ (list [showed 1 (many ++ [101])]).contains 101 = false ∧
    (list [showed 9 [101], showed 1 many]).contains 101 = false ∧ (list [showed 1 [101], showed 9 many]).contains 100 = false ∧
    (list [showed 1 (List.replicate 100 7), showed 2 [8]]).contains 8 = false ∧ (list [showed 1 (List.replicate 99 7), showed 2 [8]]).contains 8 = true := by simp only [list_quick]; decide +kernel

/-- **A repost takes two places**: 50 reposts fill the list. -/
theorem reposts_fill : let fifty : Response := ⟨some now, (List.range 50).map fun n => ⟨"EntityIdType::TWEET", some [⟨some (n + 1000 : Nat), some (n + 2000 : Nat)⟩]⟩⟩
    (list [fifty, showed 1 [1]]).length = 100 ∧ (list [fifty, showed 1 [1]]).contains 1 = false := by simp only [list_quick]; decide +kernel

/-- **The order**: newest first, and at equal times as given. So this platform is before the others. -/
theorem order : list [showed 5 [1], showed 1 [2], showed 5 [3], showed 1 [4]] = [2, 4, 1, 3] := by simp only [list_quick]; decide +kernel

/-- **A post seen only in the video carousel is not listed**, but it does not hide the posts beside it. A sponsored post is listed and takes a place. No item IDs give nothing. -/
theorem kinds_differ : list [carousel 1 [1, 2], showed 2 [3]] = [3] ∧ list [⟨some now, [⟨"EntityIdType::PROMOTED_TWEET", some [⟨some 4, none⟩]⟩, ⟨"EntityIdType::WHO_TO_FOLLOW", some [⟨none, none⟩]⟩,
    ⟨"EntityIdType::PROMPT", none⟩]⟩] = [4] := by simp only [list_quick]; decide +kernel

/-- A negative number becomes a large one. The writer stores an ID from 2^63 like that, and `u64_back` says that it comes back. -/
theorem negative : list [showed 1 [-1]] = [18446744073709551615] := by simp only [list_quick]; decide +kernel

def post : Cand F := { tweet_id := 10, author_id := 1 }
/-- Posts around post 10. -/
def around : List (Cand F) := [
  post,
  { tweet_id := 11, author_id := 2, retweeted_tweet_id := some 10 },
  { tweet_id := 12, author_id := 2, in_reply_to_tweet_id := some 10 },
  { tweet_id := 13, author_id := 2, in_reply_to_tweet_id := some 12, conversation_id := some 10, ancestors := [12, 10] },
  { tweet_id := 14, author_id := 2, rest := [("quoted_tweet_id", .some (u64 10))] },
  { tweet_id := 15, author_id := 1 }]
def left (h : List Response) : List Nat := (around.filter fun c : Cand Unit => !blocked (list h) c).map (·.tweet_id)

/-- **What a served post takes with it.** After post 10 was shown, the filter drops it, its reposts and its direct replies. A reply to a reply stays, a quote stays, and so does
another post of the author. If instead the repost 11 was shown, the original is stored too, so the same are dropped, as
long as both IDs are within the limit: see `cut` in `HistoryProof/Limit.lean`. If the reply 12 was shown alone, post 10 stays. After the window all are back. -/
theorem relatives : left [showed 60000 [10]] = [13, 14, 15] ∧ left [reposted 60000 11 10] = [13, 14, 15] ∧ left [showed 60000 [12]] = [10, 11, 14, 15] ∧
    left [showed 60000 [14]] = [10, 11, 12, 13, 15] ∧ left [showed 600001 [10]] = [10, 11, 12, 13, 14, 15] := by simp only [left, list_quick]; decide +kernel

def platform : Int → Int := fun app => if app = 258901 then 2 else if app = 129032 then 1 else 3
/-- The other platforms: 1 is down, 2 showed post 20 and 3 showed post 30. -/
def scan : Int → Scan := fun p => if p = 1 then .error "down" else .ok [showed 5 [p * 10]]

/-- **Another platform**: with the switch at its default `false` what it showed does not count. With `true` it does. A platform that fails is left out without an error.
Two devices with the same platform share one history: the key has the platform and no device. -/
theorem platforms : list (elsewhere false platform scan 3) = [] ∧ list (elsewhere true platform scan 3) = [20] ∧ list (elsewhere true platform scan 1) = [20, 30] ∧
    list (elsewhere true platform (fun _ => .error "down") 3) = [] := by simp only [list_quick]; decide +kernel

/-- **When a module may be shown again**: exactly at the end of its interval, or if it was never in the history. Only the last time counts, and there is no limit of 100. -/
theorem modules : let gap := 60 * 60000
    let may := fun h => FieldProof.eligible (h.map Response.batch) "EntityIdType::VIDEO_CAROUSEL_MODULE" gap now
    may [carousel 3600000 [1]] = true ∧ may [carousel 3599999 [1]] = false ∧ may [showed 1 [1]] = true ∧ may [carousel 9000000 [1], carousel 5 []] = false ∧
    may [⟨none, (carousel 1 [1]).entries⟩] = true := by decide +kernel

end Example

/-! ## The text matters -/

-- `>` is `>=` in the published text.
rust_item Edited.strict r##"fn recently_served_ids<'a>(
    history: impl IntoIterator<Item = &'a ServedHistory>,
    now_ms: i64,
    duration_minutes: u32,
    max_items: usize,
) -> Vec<u64> {
    let min_time_ms = now_ms - (duration_minutes as i64 * 60_000);
    let mut recent: Vec<&ServedHistory> = history
        .into_iter()
        .filter(|sh| sh.served_time_ms.is_some_and(|t| t > min_time_ms))
        .collect();
    recent.sort_by_key(|sh| Reverse(sh.served_time_ms));

    recent
        .into_iter()
        .flat_map(|sh| {
            sh.entries
                .iter()
                .filter(|entry| entry.entity_type != EntityIdType::VIDEO_CAROUSEL_MODULE)
                .flat_map(|entry| {
                    entry.item_ids.iter().flatten().flat_map(|ids| {
                        [ids.tweet_id, ids.source_tweet_id]
                            .into_iter()
                            .flatten()
                            .map(|id| id as u64)
                    })
                })
        })
        .take(max_items)
        .collect()
}"##

/-- **An edited text gives another answer** for the same history, by a run of each text. -/
theorem edited_window (fm : FloatModel F) : runRecent fm Src.recentlyServedIds [Example.showed 600000 [1]] Example.now 10 100 = some (listV u64 [1]) ∧
    runRecent fm Edited.strict [Example.showed 600000 [1]] Example.now 10 100 = some (listV u64 []) := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl

end HistoryProof
