import OutputProof.Edited
import OutputProof.Posts
import OutputProof.Panics

/-!
Runs of the two texts by the kernel: one timeline with every kind of item, and inputs for which something is lost.

The functions that are not published are made up here. Their results are only stored in an entry, except for the encoded
cursor, which is written so that it can be read, and the decoded prompts.
-/
namespace OutputProof.Example
open Bridge (Rs)
open ServerProof (V enc lookup)
open ForYou

abbrev X := Nat

/-! ## Posts -/

def needs : PostNeeds := ⟨some, false, "vm_ranker"⟩

/-- What the examples look at in a post. -/
structure Seen where
  id : Nat
  score : Nat
  original : Nat := 0
  dwell : Option Nat := none
  deriving DecidableEq, Repr

def seen (v : V X) : Option Seen :=
  match fieldOf "tweet_id" v, fieldOf "score" v, fieldOf "retweeted_tweet_id" v, fieldOf "predicted_dwell_sec" v with
  | .some (.nat id), .some (.con _ (.nat score)), .some (.nat original), .some d =>
    some { id, score, original, dwell := match d with | .some (.con _ (.nat d)) => some d | _ => none }
  | _, _, _, _ => none

/-- The posts that a text of `candidates_to_scored_posts` gives. -/
def posts (cs : List Entry.Candidate) (text : Rs := Src.candidatesToScoredPosts) : Option (List Seen) :=
  match run (needs.full (X := X)) text [.unit, .list (cs.map candV)] with
  | .ok (.list vs) => vs.mapM seen
  | _ => none

def one : Nat := 0x3FF0000000000000
def one32 : Nat := 0x3F800000

/-! ## Timelines -/

def rich (t : String) : Rich X := ⟨.str t, .unit⟩
def cover : Cover X := { primaryText := .str "cover", primary := .unit, dismissible := .bool true, clientEvent := .unit }

/-- What is made up, without a prompt. The clock says 1000. -/
def plain {X : Type} (checks : Bool := true) : Outside X where
  checks
  text p := p
  content f _ := .handle f
  component _ := "component"
  adEvent _ := (.unit, .unit, .unit)
  survey _ f := f
  feedback _ := some ⟨.handle "feedback", []⟩
  android _ := false
  navigation _ := []
  pill _ := none
  now := 1000
  cursorText
    | .con _ (.struct _ [(_, .int i), (_, .some (.int p)), _, _]) => some s!"{i}/{p}"
    | _ => none
  injection _ := .error .unit

def outside (checks : Bool := true) : Outside X := { plain checks with injection := fun
    | .ext 0 => .ok (.inline { id := some "hello", headerText := rich "Hello" })
    | .ext 1 => .ok (.full cover)
    | _ => .error .unit }

/-- The entries of a timeline: ID, sort index and what it shows. -/
def lines {X : Type} : V X → Option (List Outside.Line)
  | .struct "TimelineResponse" [_, (_, .struct "Timeline" [_, (_, .list is), _, _])] => match is.getLast? with
    | .some (.con "TimelineInstruction::AddEntries" (.struct _ [(_, .list es)])) => es.mapM Outside.line
    | _ => none
  | _ => none

inductive Got
  | entries (ls : List Outside.Line)
  | panicked
  | stuck
  deriving DecidableEq, Repr

/-- What a text of `make_urt_timeline` gives in a world. -/
def got (items : List (Kind X)) (r : Asked := {}) (W : World X := outside.timelineFile) (text : Rs := Src.makeUrtTimeline) : Got :=
  match run W text (r.args (items.map (⟨0, ·⟩))) with
  | .ok v => match lines v with | some ls => .entries ls | none => .stuck
  | .panic => .panicked
  | .stuck => .stuck

def thread : Entry.Post := { tweetId := 12, ancestors := [9, 3, 7] }
def post (id : Nat) : Kind X := .post { tweetId := id }
def ad : Ad X := { postId := 77, impression := .nat 171, hex := "ab", prints := by decide +kernel, authorId := .int 1, skan := .none, salesCta := .bool false,
                   quickPromote := .bool false, externalBrowser := .bool false, overlayOnFirst := .bool false, spineClicks := .bool false }

/-- Every kind of item, those that give no entry too. -/
def all : List (Kind X) :=
  [post 11, .frame (Entry.cardFrame Entry.headsRoute "card" 0), .post thread,
   .push { tweetId := 13, conversationId := 2 }, .ad ad, .persons (some { persons := [{ userId := 5 }] }), .persons none, .prompt (.ext 0), .prompt (.ext 1),
   .prompt (.ext 2), .survey .unit, .carousel [{ tweetId := 14, retweetedTweetId := 4 }, { tweetId := 15 }], .carousel [], .unset, post 10]

/-! ## A timeline of every kind -/

instance (init : Int) (n : Nat) : Decidable (Outside.Room init n) := inferInstanceAs (Decidable (_ ∧ _))

theorem works_all : outside.Works {} (all.map (⟨0, ·⟩)) := by
  refine ⟨?_, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro x mem
  simp only [all, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Kind.Wide, post, thread]

theorem works_next : outside.Works { nonce := some 5, cursor := some ⟨988, some 10, some .bottom, none⟩ } ((all.take 4).map (⟨0, ·⟩)) :=
  ⟨fun x mem => works_all.wide x (List.mem_map.2 (by
    obtain ⟨k, m, e⟩ := List.mem_map.1 mem
    exact ⟨k, List.mem_of_mem_take m, e⟩)), by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def client : Entry.Client := ⟨fun _ => .other, fun _ => false, fun _ => false⟩

/-- Where the text works, the timeline of `Entry.lean` can be run instead. -/
theorem got_model {items : List (Kind X)} {r : Asked} (works : outside.Works r (items.map (⟨0, ·⟩))) : got items r =
    .entries ((Entry.timeline client 1000 .home (r.input .other) ((items.map fun k => (⟨0, k⟩ : Placed X)).map outside.feedItem)).entries.map outside.lineOf) := by
  obtain ⟨covers, entries, acts, ran, e, -⟩ := outside.timeline_run r _ works client .other
  have all {ls : List Outside.Line} : ∀ {vs : List (V X)}, vs.map Outside.line = ls.map some → vs.mapM Outside.line = some ls := by
    induction ls with
    | nil => intro vs e; rw [List.map_nil, List.map_eq_nil_iff] at e; rw [e]; rfl
    | cons l ls ih =>
      intro vs e
      cases vs with
      | nil => cases e
      | cons v vs =>
        injection e with a b
        rw [List.mapM_cons, a, ih b]
        rfl
  simp only [got, ran, lines, Outside.responseV, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rw [all (e.trans (List.map_map (g := some)).symm)]
  rfl

/-- The kernel does not run `mergeSort`. -/
theorem sorted : [9, 3, 7].mergeSort (fun a b : Nat => decide (a ≤ b)) = [3, 7, 9] ∧
    [9, 3, 7, 12].mergeSort (fun a b : Nat => decide (a ≤ b)) = [3, 7, 9, 12] := by
  constructor <;> simp [List.mergeSort, List.MergeSort.Internal.splitInTwo]

theorem conversation (nonce : Option Nat) : Entry.renderPost .home nonce thread =
    { id := Entry.withNonce nonce "home-conversation-12", kind := .conversation, tweets := [3, 9, 12], conversation := [3, 7, 9, 12] } := by
  have ids : Entry.moduleIds thread = [3, 9, 12] := by simp only [thread, Entry.moduleIds, sorted.1]; decide
  have m : Entry.isModule .home thread = true := rfl
  have all : (thread.ancestors ++ [thread.tweetId]).mergeSort (fun a b : Nat => decide (a ≤ b)) = [3, 7, 9, 12] := sorted.2
  simp only [Entry.renderPost, m, ite_true, ids, all]
  rfl

def cursorLine (name : String) (sort : Int) (text : String) : Outside.Line := ⟨s!"{name}-{sort}", sort, { cursor := some text }⟩

/-- **The text gives this timeline.** Nine of the fifteen items have an entry. The conversation leaves out ancestor 7. The
carousel shows the original of its repost. -/
theorem every_kind : got all = .entries
    [cursorLine "cursor-top" 1001 "11001/11",
     ⟨"tweet-11", 1000, { tweets := [11] }⟩,
     ⟨"frame-cards-under_the_hood-heads-tweet-11", 999, { frame := some "card" }⟩,
     ⟨"home-conversation-12", 998, { tweets := [3, 9, 12], conversation := [3, 7, 9, 12] }⟩,
     ⟨"push-to-home-13", 997, { tweets := [2, 13], conversation := [2, 13] }⟩,
     ⟨"promoted-tweet-77-ab", 996, {}⟩,
     ⟨"who-to-follow-1000", 995, {}⟩,
     ⟨"flip-prompt-message-hello", 994, {}⟩,
     ⟨"relevanceprompt-feed-survey-prompt", 993, {}⟩,
     ⟨"video-carousel-1000", 992, { tweets := [4, 15] }⟩,
     ⟨"tweet-10", 991, { tweets := [10] }⟩,
     cursorLine "cursor-bottom" 990 "988/10"] := by
  rw [got_model works_all]
  simp only [Entry.timeline]
  rw [show Entry.renderAll _ _ _ _ _ = [Entry.renderPost .home none { tweetId := 11 }, ⟨"frame-cards-under_the_hood-heads-tweet-11", .frame, 0, [], [], some (Entry.cardFrame Entry.headsRoute "card" 0), none⟩,
    Entry.renderPost .home none thread, Entry.renderPush { tweetId := 13, conversationId := 2 }, { id := "promoted-tweet-77-ab", kind := .ad }, { id := "who-to-follow-1000", kind := .whoToFollow },
    { id := "flip-prompt-message-hello", kind := .prompt }, { id := "relevanceprompt-feed-survey-prompt", kind := .survey },
    { id := "video-carousel-1000", kind := .carousel, tweets := [4, 15] }, Entry.renderPost .home none { tweetId := 10 }] from rfl, conversation]
  decide +kernel

/-- With a nonce, posts and conversations get it. A card is named after the post with it. The next page counts on from its cursor. -/
theorem next_page : got (all.take 4) { nonce := some 5, cursor := some ⟨988, some 10, some .bottom, none⟩ } = .entries
    [cursorLine "cursor-top" 989 "10989/11",
     ⟨"tweet-11-5", 988, { tweets := [11] }⟩,
     ⟨"frame-cards-under_the_hood-heads-tweet-11-5", 987, { frame := some "card" }⟩,
     ⟨"home-conversation-12-5", 986, { tweets := [3, 9, 12], conversation := [3, 7, 9, 12] }⟩,
     ⟨"push-to-home-13", 985, { tweets := [2, 13], conversation := [2, 13] }⟩,
     cursorLine "cursor-bottom" 984 "982/12"] := by
  rw [got_model works_next]
  simp only [Entry.timeline]
  rw [show Entry.renderAll _ _ _ _ _ = [Entry.renderPost .home (some 5) { tweetId := 11 },
    ⟨"frame-cards-under_the_hood-heads-tweet-11-5", .frame, 0, [], [], some (Entry.cardFrame Entry.headsRoute "card" 0), none⟩,
    Entry.renderPost .home (some 5) thread, Entry.renderPush { tweetId := 13, conversationId := 2 }] from rfl, conversation]
  decide +kernel

theorem empty_timeline : got [] = .entries [cursorLine "cursor-top" 1001 "11001/0", cursorLine "cursor-bottom" 1000 "998/0"] := by decide +kernel

/-! ## What scores lose -/

/-- **Two scores in a strict order become one.** The posts keep their places, but the scores no longer tell which is first. -/
theorem scores_tie : Entry.order 63 one < Entry.order 63 (one + 1) ∧
    posts [{ tweetId := 1, score := some (one + 1) }, { tweetId := 2, score := some one }] = some [⟨1, one32, 0, none⟩, ⟨2, one32, 0, none⟩] ∧
    posts [{ tweetId := 1, score := some one }, { tweetId := 2, score := some (one + 1) }] = some [⟨1, one32, 0, none⟩, ⟨2, one32, 0, none⟩] := by decide +kernel

/-- The largest finite score becomes infinity, the smallest positive one 0, and a NaN a NaN. A dwell time that was finite may
become infinity too, though the text only lets finite ones through. -/
theorem scores_at_the_edge :
    posts [{ tweetId := 1, score := some 0x7FEFFFFFFFFFFFFF, dwellTime := some 0x7FEFFFFFFFFFFFFF }, { tweetId := 2, score := some 1, dwellTime := some 1 },
      { tweetId := 3, score := some 0x7FF8000000000000, dwellTime := some 0x7FF0000000000000 }] =
    some [⟨1, 0x7F800000, 0, some 0x7F800000⟩, ⟨2, 0, 0, some 0⟩, ⟨3, 0x7FC00000, 0, none⟩] := by decide +kernel

/-- A missing score reads as 0, above the score -1 of a post that was ranked before it. A missing original reads as 0 too, so
these two candidates give the same post. -/
theorem missing_values : posts [{ tweetId := 1, score := some 0xBFF0000000000000 }, { tweetId := 2 }] = some [⟨1, 0xBF800000, 0, none⟩, ⟨2, 0, 0, none⟩] ∧
    Entry.order 31 0xBF800000 < Entry.order 31 0 ∧
    posts [{ tweetId := 1, retweetedTweetId := none }] = posts [{ tweetId := 1, retweetedTweetId := some 0 }] := by decide +kernel

/-! ## What timelines lose -/

/-- **These items have no entry**: a module without a response, a carousel without videos, a cover, a prompt that cannot be
decoded, and an item that is not set. -/
theorem dropped : ∀ k ∈ [Kind.persons none, .carousel [], .prompt (.ext 1), .prompt (.ext 2), .unset], got [post 1, k, post 2] = got [post 1, post 2] := by decide +kernel

/-- **Two items may share an entry ID.** Nothing removes a post that comes twice, and each module and the survey have one ID per timeline. -/
theorem same_id : ∀ k ∈ [post 5, .survey .unit, .persons (some {}), .carousel [{ tweetId := 1 }]],
    (match got [k, k] with | .entries [_, a, b, _] => decide (a.id = b.id ∧ a.sort = 1000 ∧ b.sort = 999) | _ => false) = true := by decide +kernel

/-- **A repost in a carousel is shown as its original.** The two carousels cannot be told apart by their posts. -/
theorem originals : got [.carousel [{ tweetId := 14, retweetedTweetId := 4 }]] = got [.carousel [{ tweetId := 4 }]] := by decide +kernel

/-- **IDs from 2^63 on are negative**, but no two are equal. -/
theorem large_id : got [post (2 ^ 64 - 1)] = .entries [cursorLine "cursor-top" 1001 "11001/-1", ⟨"tweet-18446744073709551615", 1000, { tweets := [-1] }⟩,
    cursorLine "cursor-bottom" 999 "997/-1"] := by decide +kernel

/-! ## Cursors at the edge

The client sends the first sort index in its cursor. -/

def edge : Asked := { cursor := some ⟨-(2 ^ 63) + 1, none, some .bottom, none⟩ }
def high : Asked := { cursor := some ⟨2 ^ 63 - 1, none, some .bottom, none⟩ }
def pair : List (Kind X) := [post 1, post 2, post 3]

/-- **With overflow checks these requests panic.** Without them the sort indexes wrap. The third post is then above the first two,
and in the second timeline the top cursor is below all posts. -/
theorem overflow : got pair edge = .panicked ∧ got pair high = .panicked ∧
    got pair edge (outside false).timelineFile = .entries
      [cursorLine "cursor-top" (-(2 ^ 63) + 2) "-9223372036854765806/1", ⟨"tweet-1", -(2 ^ 63) + 1, { tweets := [1] }⟩, ⟨"tweet-2", -(2 ^ 63), { tweets := [2] }⟩,
       ⟨"tweet-3", 2 ^ 63 - 1, { tweets := [3] }⟩, cursorLine "cursor-bottom" (2 ^ 63 - 2) "9223372036854775804/3"] ∧
    got pair high (outside false).timelineFile = .entries
      [cursorLine "cursor-top" (-(2 ^ 63)) "-9223372036854765808/1", ⟨"tweet-1", 2 ^ 63 - 1, { tweets := [1] }⟩, ⟨"tweet-2", 2 ^ 63 - 2, { tweets := [2] }⟩,
       ⟨"tweet-3", 2 ^ 63 - 3, { tweets := [3] }⟩, cursorLine "cursor-bottom" (2 ^ 63 - 4) "9223372036854775802/3"] := by decide +kernel

/-! ## Texts with one edit -/

/-- The world of `make_urt_timeline` where one function of the carousel has another text. -/
def withReposts : World X :=
  let O := outside
  let file := O.file [("ENTRY_NAMESPACE_TWEET", Src.tweetNamespace), ("ENTRY_NAMESPACE_VIDEO_CAROUSEL", Src.carouselNamespace)]
    (("as_source_tweet", Edited.reposts, O.file [] []) :: O.helpers)
  O.file [("HEADS_CARD_ROUTE", Src.cardRoute)] (("video_carousel_marshaller::marshal_video_carousel", Src.marshalCarousel, file) :: O.timelineFns)

/-- **Edits of the text change what these proofs are about**: posts in the other order or under another ID, sort indexes that rise,
and a carousel with the repost itself. -/
theorem edits_show :
    posts [{ tweetId := 1 }, { tweetId := 2 }] = some [⟨1, 0, 0, none⟩, ⟨2, 0, 0, none⟩] ∧
    posts [{ tweetId := 1 }, { tweetId := 2 }] Edited.reversed = some [⟨2, 0, 0, none⟩, ⟨1, 0, 0, none⟩] ∧
    posts [{ tweetId := 1, authorId := 8 }] Edited.byAuthor = some [⟨8, 0, 0, none⟩] ∧
    got pair {} outside.timelineFile Edited.ascending = .entries
      [cursorLine "cursor-top" 1001 "11001/1", ⟨"tweet-1", 1000, { tweets := [1] }⟩, ⟨"tweet-2", 1001, { tweets := [2] }⟩, ⟨"tweet-3", 1002, { tweets := [3] }⟩,
       cursorLine "cursor-bottom" 1001 "999/3"] ∧
    got [.carousel [{ tweetId := 14, retweetedTweetId := 4 }]] {} withReposts = .entries
      [cursorLine "cursor-top" 1001 "11001/0", ⟨"video-carousel-1000", 1000, { tweets := [14] }⟩, cursorLine "cursor-bottom" 999 "997/0"] := by decide +kernel

/-- `Works` fails for these two cursors. So `timeline_panics` applies to them. -/
theorem works_fails : ¬ outside.Works edge (pair.map (⟨0, ·⟩)) ∧ ¬ outside.Works high (pair.map (⟨0, ·⟩)) :=
  ⟨fun h => absurd h.room (by decide +kernel), fun h => absurd h.room (by decide +kernel)⟩

end OutputProof.Example
