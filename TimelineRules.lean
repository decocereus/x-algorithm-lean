import TimelineProof.Levels
import TimelineProof.Hydrators

/-!
Two questions about visibility in Home Mixer, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122.

1. Does `TimelineHomeRecommendations` drop every post that `TimelineHome` drops? Yes, on identical
   facts, whatever either evaluation failed to look up: `home_subset`. A repost merged with its
   original also needs identical failures: `merged_subset` and `merged_needs_same_failures`. Two calls
   that look the facts up separately can disagree: `separate_lookups_differ`.
2. Which level does each visibility hydrator ask for, and whose answer counts when a post is asked
   for twice? See `for_you_requests`, `following_requests`, `overlap` and `overlap_relaxes`.

The rules, the lists and the hydrators are parsed from the published Rust, and the kernel checks the
parse. The engine that folds the rules is the model of `Visibility.lean`. See notes/TimelineRules.md.
-/
namespace TimelineRules
open Visibility hiding Answer
open TimelineProof hiding Ctx
open VisibilityFlow (Row callVf Blocked)
set_option autoImplicit false

/-! ## The levels -/

/-- The rules that the published text gives a level. -/
def Published (l : SafetyLevel) (p : PostRules) : Prop :=
  match l with
  | .TimelineHome => level home = some p
  | .TimelineHomeRecommendations => level recommendations = some p
  | _ => False

theorem published_home {p : PostRules} : Published .TimelineHome p ↔ p = TIMELINE_HOME := by
  simp only [Published, home, home_level, Option.some.injEq]; exact eq_comm
theorem published_recommendations {p : PostRules} :
    Published .TimelineHomeRecommendations p ↔ p = TIMELINE_HOME_RECOMMENDATIONS := by
  simp only [Published, recommendations, recommendations_level, Option.some.injEq]; exact eq_comm

/-- The recommendations lists are the home lists with more rules after them, and no rule of either
level does anything but drop or blur. In particular none can turn a drop into an appeal notice. -/
theorem published_prefix {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) :
    (∃ us, r.user = h.user ++ us ∧ us.length = 13) ∧ (∃ ps, r.post = h.post ++ ps ∧ ps.length = 12) ∧
    (r.user ++ r.post).all Rule.plain = true := by
  rw [published_home.1 hh, published_recommendations.1 hr]
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by decide +kernel⟩

/-- `Audience::condition` as published is the condition that the model gives each audience. -/
theorem audience_published :
    audienceCond "Everyone" = some (Audience.cond .Everyone) ∧
    audienceCond "NonAuthors" = some (Audience.cond .NonAuthors) ∧
    audienceCond "NonFollowers" = some (Audience.cond .NonFollowers) ∧
    audienceCond "OnlyAuthor" = some (Audience.cond .OnlyAuthor) := audience_source

/-! ### When a list of drops and blurs withholds a post -/

/-- `fold_plain`, for the state and not only the verdict. -/
theorem fold_state {c : Ctx} (rs : List Rule) {s : Folded} (p : rs.all Rule.plain = true)
    (h : s.terminal = none) (l : s.label = none) (e : s.engagement = none) :
    let s' := foldRules c rs s
    s'.terminal = (firstDrop c rs).map .Withheld ∧ s'.label = none ∧ s'.engagement = none := by
  induction rs generalizing s with
  | nil => exact ⟨h, l, e⟩
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at p
    obtain ⟨hl, he, ht, -⟩ := step_plain (c := c) p.1 h l e
    simp only [fold_cons h, firstDrop, List.findSome?_cons] at ih ⊢
    cases f : r.fires c
    · simp only [f, Bool.false_eq_true, ite_false] at ht ⊢
      exact ih p.2 ht hl he
    · simp only [f, ite_true] at ht ⊢
      cases o : r.outcome with
      | some w =>
        rw [o] at ht; simp only [Option.map_some] at ht ⊢
        rw [fold_done (by rw [ht]; rfl)]; exact ⟨ht, hl, he⟩
      | none =>
        rw [o] at ht; simp only [Option.map_none] at ht ⊢
        exact ih p.2 ht hl he

theorem rank_plain {rs : List Rule} (h : rs.all Rule.plain = true) : (rank rs).all Rule.plain = true := by
  simp only [List.all_eq_true, mem_rank] at *; exact h

/-- A drop applies: an author rule on the author's facts, or a post rule on all of them. -/
def Applies (p : PostRules) (c : Ctx) : Prop :=
  (∃ r ∈ p.user, r.withholds = true ∧ r.fires (c.authorView p.user) = true) ∨
    ∃ r ∈ p.post, r.withholds = true ∧ r.fires c = true

/-- `Visibility.withheld_iff` without its assumption that no post quotes this one. -/
theorem withheld_applies {p : PostRules} (h : (p.user ++ p.post).all Rule.plain = true) (c : Ctx) :
    (p.evaluate c).verdict.withheld = true ↔ Applies p c := by
  rw [List.all_append, Bool.and_eq_true] at h
  have u := fold_state (c := c.authorView p.user) (s := {}) _ (rank_plain h.1) rfl rfl rfl
  have a := firstDrop_isSome (c := c.authorView p.user) (rs := rank p.user)
  have b := firstDrop_isSome (c := c) (rs := rank p.post)
  simp only [mem_rank] at a b
  simp only [PostRules.evaluate, finish_verdict, Applies, ← a, ← b]
  generalize foldRules (c.authorView p.user) (rank p.user) {} = s at u
  obtain ⟨t, l, e⟩ := u
  cases f : firstDrop (c.authorView p.user) (rank p.user) with
  | some w => rw [f] at t; simp [t, Folded.verdict, Verdict.withheld]
  | none =>
    rw [f] at t
    have v := fold_state (c := c) _ (rank_plain h.2) t l e
    simp only [t, Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false, false_or]
    cases g : firstDrop c (rank p.post) <;> rw [g] at v <;>
      simp [Folded.verdict, v.1, v.2.1, v.2.2, Verdict.withheld]

/-! ### The inclusion -/

/-- The facts that decide a rule: the value of each of its leaves. -/
def SameLeaves (r : Rule) (c d : Ctx) : Prop :=
  ∀ l ∈ r.audience.cond.leaves ++ r.cond.leaves, l.holds c = l.holds d

mutual
theorem holds_congr {v w : Leaf → Bool} : (c : Cond) → (∀ l ∈ c.leaves, v l = w l) → c.holds v = c.holds w
  | .leaf l, h => h l (by simp [Cond.leaves])
  | .all cs, h => holdsAll_congr cs h
  | .any cs, h => holdsAny_congr cs h
  | .no c, h => by simp only [Cond.holds]; rw [holds_congr c h]
theorem holdsAll_congr {v w : Leaf → Bool} : (cs : List Cond) → (∀ l ∈ Cond.leavesOf cs, v l = w l) →
    Cond.holdsAll v cs = Cond.holdsAll w cs
  | [], _ => rfl
  | c :: cs, h => by
    simp only [Cond.leavesOf, List.mem_append] at h
    simp only [Cond.holdsAll, holds_congr c fun l m => h l (.inl m), holdsAll_congr cs fun l m => h l (.inr m)]
theorem holdsAny_congr {v w : Leaf → Bool} : (cs : List Cond) → (∀ l ∈ Cond.leavesOf cs, v l = w l) →
    Cond.holdsAny v cs = Cond.holdsAny w cs
  | [], _ => rfl
  | c :: cs, h => by
    simp only [Cond.leavesOf, List.mem_append] at h
    simp only [Cond.holdsAny, holds_congr c fun l m => h l (.inl m), holdsAny_congr cs fun l m => h l (.inr m)]
end

theorem fires_congr {r : Rule} {c d : Ctx} (h : SameLeaves r c d) : r.fires c = r.fires d := by
  simp only [SameLeaves, List.mem_append] at h
  simp only [Rule.fires, holds_congr r.audience.cond fun l m => h l (.inl m),
    holds_congr r.cond fun l m => h l (.inr m)]

/-- The most general form. `c` is what the home evaluation saw and `d` what the recommendations
evaluation saw. Only the leaves of the home rules have to agree. -/
theorem home_subset_leaves {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) {c d : Ctx}
    (us : ∀ x ∈ h.user, SameLeaves x (c.authorView h.user) (d.authorView r.user))
    (ps : ∀ x ∈ h.post, SameLeaves x c d) (w : (h.evaluate c).verdict.withheld = true) :
    (r.evaluate d).verdict.withheld = true := by
  obtain ⟨⟨u, eu, -⟩, ⟨p, ep, -⟩, pl⟩ := published_prefix hh hr
  have pl' : (h.user ++ h.post).all Rule.plain = true := by
    rw [eu, ep] at pl; simp only [List.all_append, Bool.and_eq_true] at pl ⊢; exact ⟨pl.1.1, pl.2.1⟩
  rw [withheld_applies pl'] at w
  rw [withheld_applies pl]
  rcases w with ⟨x, m, a, f⟩ | ⟨x, m, a, f⟩
  · exact .inl ⟨x, by rw [eu]; exact List.mem_append_left _ m, a, by rw [← fires_congr (us x m)]; exact f⟩
  · exact .inr ⟨x, by rw [ep]; exact List.mem_append_left _ m, a, by rw [← fires_congr (ps x m)]; exact f⟩

/-- A leaf reads values. Which lookups failed changes only what is known about them. -/
theorem holds_failed (l : Leaf) (c : Ctx) (f : Hydrators) : l.holds { c with failed := f } = l.holds c := by
  rcases l with l | l <;> cases l <;> rfl

/-- Whatever `TimelineHome` drops, `TimelineHomeRecommendations` drops on the same facts. The post may
be quoted, a repost or the original of a repost, and the two evaluations may have failed on different
lookups (`f`), as they plan different ones. -/
theorem home_subset {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) (c : Ctx) (f : Hydrators)
    (w : (h.evaluate c).verdict.withheld = true) :
    (r.evaluate { c with failed := f }).verdict.withheld = true :=
  home_subset_leaves hh hr (c := c) (d := { c with failed := f })
    (fun _ _ l _ => (holds_failed l { c with quote := none, post := none } (c.failed &&& reads h.user)).trans
      (holds_failed l { c with quote := none, post := none } (f &&& reads r.user)).symm)
    (fun _ _ l _ => (holds_failed l c f).symm) w

/-- The same for the author rules alone, which is how `quote.rs` judges the author of a quoted post, with
the edges between the two authors. -/
theorem home_subset_author {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) (c : Ctx) (f : Hydrators)
    (w : (h.evaluateUser c).verdict.withheld = true) :
    (r.evaluateUser { c with failed := f }).verdict.withheld = true := by
  obtain ⟨⟨u, eu, -⟩, -, pl⟩ := published_prefix hh hr
  rw [List.all_append, Bool.and_eq_true] at pl
  have ph : h.user.all Rule.plain = true := by
    have := pl.1; rw [eu, List.all_append, Bool.and_eq_true] at this; exact this.1
  have key : ∀ (us : List Rule) (d : Ctx) (g : Hydrators), us.all Rule.plain = true →
      ((finish (foldRules d (rank us) {}) g).verdict.withheld = true ↔
        ∃ x ∈ us, x.withholds = true ∧ x.fires d = true) := by
    intro us d g p
    obtain ⟨t, l, e⟩ := fold_state (c := d) (s := {}) _ (rank_plain p) rfl rfl rfl
    have a := firstDrop_isSome (c := d) (rs := rank us)
    simp only [mem_rank] at a
    rw [finish_verdict, ← a]
    generalize foldRules d (rank us) {} = s at t l e
    cases k : firstDrop d (rank us) <;> rw [k] at t <;> simp [Folded.verdict, t, l, e, Verdict.withheld]
  obtain ⟨x, m, a, b⟩ := (key _ _ _ ph).1 w
  refine (key _ _ _ pl.1).2 ⟨x, by rw [eu]; exact List.mem_append_left _ m, a, ?_⟩
  rw [← b]; exact fires_congr fun l _ => holds_failed l { c with post := none } f

/-- The same for the outcome of hydration. A post that did not resolve is dropped at both levels. -/
theorem home_subset_hydrated {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) (x : Option Hydrated)
    (w : (Hydrated.evaluate h x).verdict.withheld = true) :
    (Hydrated.evaluate r x).verdict.withheld = true := by
  rcases x with _ | c | ⟨a, b, d⟩
  · rfl
  · exact home_subset hh hr c c.failed w
  · exact w

/-- What the caller does with the answer. The hydrators' `should_drop_action` is the parsed one. -/
theorem home_subset_caller {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) (W : TimelineProof.World) (x : Option Hydrated)
    (w : fnOf (baseCtx W) Src.shouldDropAction [encAct (seen (Hydrated.evaluate h x)).action] = some (.bool true)) :
    fnOf (baseCtx W) Src.shouldDropAction [encAct (seen (Hydrated.evaluate r x)).action] = some (.bool true) := by
  rw [drops_source, caller_drops] at *
  simp only [Option.some.injEq, Val.bool.injEq] at *
  exact home_subset_hydrated hh hr x w

/-- The inclusion is strict: a post by an author flagged as adult is shown at home and dropped by
recommendations. -/
theorem home_subset_strict {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) : ∃ c : Ctx,
    (h.evaluate c).verdict.withheld = false ∧ (r.evaluate c).verdict.withheld = true := by
  rw [published_home.1 hh, published_recommendations.1 hr]
  exact ⟨{ author := { id := 2, nsfwUser := true } }, by decide +kernel⟩

/-! ### Reposts merged with their original

`EvaluateTweets` and `FilterSearch` merge a repost's verdict with that of its original. `FilterTweets`,
which Home Mixer calls, does not: there the hydrator asks about the original as a post of its own. -/

/-- A post with the original it names, if any. The inner option is the original's evaluation, if it
was found. -/
def merged (p : PostRules) (own : Option Hydrated) (source : Option (Option (Option Hydrated))) : Evaluation :=
  mergeSource (Hydrated.evaluate p own) (source.map (·.map (Hydrated.evaluate p)))

theorem complete_iff (p : PostRules) (c : Ctx) :
    (∃ v d, p.evaluate c = .Complete v d) ↔ hasMustHave c.failed = false := by
  simp only [PostRules.evaluate, finish]; cases hasMustHave c.failed <;> simp

theorem hydrated_complete {p q : PostRules} {x : Option Hydrated} {v d}
    (e : Hydrated.evaluate p x = .Complete v d) : ∃ v' d', Hydrated.evaluate q x = .Complete v' d' := by
  rcases x with _ | c | ⟨a, b, k⟩
  · cases e
  · exact (complete_iff q c).2 ((complete_iff p c).1 ⟨v, d, e⟩)
  · cases b <;> cases k <;> cases e

theorem merged_subset {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) (own : Option Hydrated)
    (source : Option (Option (Option Hydrated))) (w : (merged h own source).verdict.withheld = true) :
    (merged r own source).verdict.withheld = true := by
  by_cases o : (Hydrated.evaluate h own).verdict.withheld = true
  · exact merge_keeps_withheld _ _ (home_subset_hydrated hh hr own o)
  · have o : (Hydrated.evaluate h own).verdict.withheld = false := by simpa using o
    unfold merged at w ⊢
    cases e : Hydrated.evaluate h own with
    | Complete v d =>
      obtain ⟨v', d', e'⟩ := hydrated_complete (q := r) e
      rw [e] at w o
      rw [e']
      rcases source with _ | _ | s
      · exact absurd (w.symm.trans o) (by decide)
      · exact absurd (w.symm.trans o) (by decide)
      · simp only [Option.map_some] at w ⊢
        cases es : Hydrated.evaluate h s with
        | Complete x k =>
          obtain ⟨x', k', es'⟩ := hydrated_complete (q := r) es
          rw [es] at w
          have sw : x.withheld = true := by
            simp only [mergeSource, Evaluation.verdict] at w o
            rw [merge_withheld, o, Bool.false_or] at w; exact w
          have := home_subset_hydrated hh hr s (by rw [es]; exact sw)
          rw [es'] at this ⊢
          exact merge_source_withheld this
        | _ => rw [es] at w; exact absurd (w.symm.trans o) (by decide)
    | _ => rw [e] at w o; exact absurd (w.symm.trans o) (by decide)

/-! ### What breaks the inclusion -/

/-- A signed-in viewer who blocks the author, with that edge looked up. -/
def blocking : Ctx where
  facts := { viewer := .LoggedIn 1 {} false }
  author := { id := 2 }
  edges := Hydrator.Blocks.bit
/-- The same post when the lookup of that edge failed. A failed lookup reads as no block. -/
def blockingLost : Ctx := { blocking with edges := 0, failed := Hydrator.Blocks.bit }

/-- Two calls look the facts up separately. When only the recommendations call loses the block edge,
`TimelineHome` drops the post and `TimelineHomeRecommendations` shows it. -/
theorem separate_lookups_differ {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) :
    (h.evaluate blocking).verdict.withheld = true ∧ (r.evaluate blockingLost).verdict = .plain := by
  rw [published_home.1 hh, published_recommendations.1 hr]; decide +kernel

/-- A repost that is fine by itself, of an original whose author is suspended. -/
def original : Ctx := { author := { id := 3, suspended := true } }
/-- A lookup in the must-have tier fails, and no value changes. -/
def shaky : Ctx := { failed := Hydrator.AuthorSafety.bit }

/-- Merging a repost needs more than equal facts. A repost with a failed must-have lookup is not
merged, so its original's drop is lost. -/
theorem merged_needs_same_failures {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) :
    let source := some (some (some (Hydrated.Resolved original)))
    (merged h (some (.Resolved {})) source).verdict.withheld = true ∧
    (merged r (some (.Resolved shaky)) source).verdict.withheld = false := by
  rw [published_home.1 hh, published_recommendations.1 hr]; decide +kernel

/-! ## The hydrators -/

/-- `VFCandidateHydrator` asks for `TimelineHome` for the in-network posts and for every original of a
repost, in or out of network. -/
theorem for_you_home (cs : List Cand) (i : Nat) : i ∈ homeAsks cs ↔
    ∃ c ∈ cs, (c.inNetwork = some true ∧ i = c.id) ∨ c.retweeted = some i := by
  show i ∈ VisibilityFlow.uniq _ ↔ _
  rw [VisibilityFlow.uniq_mem, List.flatMap_map, List.mem_flatMap]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rcases n : c.inNetwork with _ | _ | _ <;> simp [Row.homeIds, Cand.row, n]

/-- It asks for `TimelineHomeRecommendations` for every other post, every ancestor, tombstoned or not,
and every quoted post, whatever network the quoting post is from. -/
theorem for_you_recommendations (cs : List Cand) (i : Nat) : i ∈ otherAsks cs ↔
    ∃ c ∈ cs, (c.inNetwork ≠ some true ∧ i = c.id) ∨ i ∈ c.ancestors ∨ c.quoted = some i := by
  show i ∈ VisibilityFlow.uniq _ ↔ _
  rw [VisibilityFlow.uniq_mem, List.flatMap_map, List.mem_flatMap]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rcases n : c.inNetwork with _ | _ | _ <;> simp [Row.otherIds, Cand.row, n]

theorem following_home (cs : List Cand) (i : Nat) : i ∈ followingAsks cs ↔
    ∃ c ∈ cs, i = c.id ∨ i ∈ c.ancestors ∨ c.quoted = some i ∨ c.retweeted = some i := by
  show i ∈ VisibilityFlow.uniq _ ↔ _
  rw [VisibilityFlow.uniq_mem, List.flatMap_map, List.mem_flatMap]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  simp [Row.allIds, Cand.row]

/-- The calls that the parsed `VFCandidateHydrator::hydrate` makes: at most one at each level, each
with increasing IDs and so without repeats, and none for an empty list. Both go to the client that
`EnableXaiVfClient` picks. -/
theorem for_you_requests (W : TimelineProof.World) (strato rust : Val) (u : Nat) (xai : Bool)
    (ps os : List (String × Val)) (cs : List Cand) :
    let q := queryV u xai ps os
    let client := if xai then rust else strato
    (∃ v, asyncOf (hydrateCtx W) Src.hydrate [selfV strato rust, q, .list (cs.map Cand.enc)] =
      some (.fut v ((if homeAsks cs = [] then [] else [call client (homeAsks cs) home u (W.viewer q)]) ++
        if otherAsks cs = [] then [] else [call client (otherAsks cs) recommendations u (W.viewer q)]))) ∧
    (homeAsks cs).Pairwise (· < ·) ∧ (otherAsks cs).Pairwise (· < ·) :=
  ⟨⟨_, hydrate_source W strato rust u xai ps os cs⟩, VisibilityFlow.uniq_sorted _, VisibilityFlow.uniq_sorted _⟩

/-- The parsed `VFFollowingCandidateHydrator::fetch` makes one call, at `TimelineHome`, for all posts,
ancestors, quoted posts and originals together. -/
theorem following_requests (W : TimelineProof.World) (strato rust : Val) (u : Nat) (xai : Bool)
    (ps os : List (String × Val)) (cs : List Cand) :
    let q := queryV u xai ps os
    let client := if xai then rust else strato
    (∃ v, asyncOf (hydrateCtx W) Src.followingFetch [selfV strato rust, q, .list (cs.map Cand.enc)] =
      some (.fut v (if followingAsks cs = [] then [] else [call client (followingAsks cs) home u (W.viewer q)]))) ∧
    (followingAsks cs).Pairwise (· < ·) :=
  ⟨⟨_, following_source W strato rust u xai ps os cs⟩, VisibilityFlow.uniq_sorted _⟩

/-! ### What they write -/

/-- The value that the parsed `hydrate` returns: one result for each candidate, in order, read from
`allResults`. `outcome` says which. -/
theorem for_you_results (W : TimelineProof.World) (strato rust : Val) (u : Nat) (xai : Bool)
    (ps os : List (String × Val)) (cs : List Cand) :
    let q := queryV u xai ps os
    let client := if xai then rust else strato
    ∃ calls, asyncOf (hydrateCtx W) Src.hydrate [selfV strato rust, q, .list (cs.map Cand.enc)] =
      some (.fut (.list (cs.map (outcome W (allResults W client u (W.viewer q) cs)))) calls) :=
  ⟨_, hydrate_source W strato rust u xai ps os cs⟩

theorem following_results (W : TimelineProof.World) (strato rust : Val) (u : Nat) (xai : Bool)
    (ps os : List (String × Val)) (cs : List Cand) :
    let q := queryV u xai ps os
    let client := if xai then rust else strato
    ∃ calls, asyncOf (hydrateCtx W) Src.followingFetch [selfV strato rust, q, .list (cs.map Cand.enc)] =
      some (.fut (.ctor "Ok" [.list (cs.map (fetched W (replyTo W client (followingAsks cs) home u (W.viewer q))))]) calls) :=
  ⟨_, following_source W strato rust u xai ps os cs⟩

/-- The parsed `update` copies the action, the reason and the flag, and nothing else. -/
theorem for_you_written (W : TimelineProof.World) (self a r d : Val) (hs fs gs : List (String × Val))
    (h : written a r d fs = some gs) :
    let hydrated := Val.struct "PostCandidate"
      ([("visibility_action", a), ("visibility_reason", r), ("drop_ancillary_posts", d)] ++ hs)
    run (hydrateCtx W) Src.update [self, .struct "PostCandidate" fs, hydrated] =
      some (unit, [], [("hydrated", hydrated), ("candidate", .struct "PostCandidate" gs), ("self", self)]) :=
  update_source W self a r d hs fs gs h

/-- The parsed `apply` does the same for each candidate, and leaves one alone when its entry is
`None`. -/
theorem following_written (W : TimelineProof.World) (self q : Val) (cs vs gs : List Val)
    (h : appliedAll cs vs = some gs) :
    run (hydrateCtx W) Src.followingApply [self, q, .list cs, .list vs] =
      some (unit, [], [("visibility", .list vs), ("candidates", .list gs), ("_query", q), ("self", self)]) :=
  apply_source W self q cs vs gs h

/-! ### Overlap -/

theorem get_append (m n : Reply) (i : Nat) : Reply.get (m ++ n) i = (m.get i).or (n.get i) := by
  simp only [Reply.get, List.find?_append]; cases List.find? _ m <;> rfl

/-- `all_results`, which `hydrate_source` shows the hydrator reads for everything. A `TimelineHome`
entry for a post hides the recommendations entry, whatever either says and even if it is an error. The
recommendations entry counts only when the `TimelineHome` reply has none. -/
theorem overlap (W : TimelineProof.World) (client : Val) (u : Nat) (v : Val) (cs : List Cand) (i : Nat) :
    (allResults W client u v cs).get i =
      match (replyTo W client (homeAsks cs) home u v).get i with
      | some a => some a
      | none => (replyTo W client (otherAsks cs) recommendations u v).get i := by
  rw [allResults, get_append]; cases Reply.get _ i <;> rfl

/-- The effect on one candidate: an error for the post itself leaves it unjudged and also discards
what is known about its ancestors, quote and original. -/
theorem own_error (W : TimelineProof.World) (m : Reply) (c : Cand) (e : Val) (h : m.get c.id = some (.err e)) :
    outcome W m c = .ctor "Err" [W.text e] ∧ fetched W m c = .none := by
  simp [outcome, fetched, h]

/-- Obligation candidate-hydration-2 in one statement about the parsed `VFCandidateHydrator::hydrate`,
for every batch, query and pair of clients. `hs` and `rs` are the IDs it sends, each once and in
increasing order: `TimelineHome` for in-network candidates and originals of reposts,
`TimelineHomeRecommendations` for the other candidates, ancestors and quoted posts. It makes no
other call. `m` is all that the results are read from, and on overlap `m` has the `TimelineHome` entry. -/
theorem for_you_contract (W : TimelineProof.World) (strato rust : Val) (u : Nat) (xai : Bool)
    (ps os : List (String × Val)) (cs : List Cand) :
    let q := queryV u xai ps os
    let client := if xai then rust else strato
    let v := W.viewer q
    ∃ (hs rs : List Nat) (m : Reply),
      asyncOf (hydrateCtx W) Src.hydrate [selfV strato rust, q, .list (cs.map Cand.enc)] =
        some (.fut (.list (cs.map (outcome W m)))
          ((if hs = [] then [] else [call client hs home u v]) ++
            if rs = [] then [] else [call client rs recommendations u v])) ∧
      hs.Pairwise (· < ·) ∧ rs.Pairwise (· < ·) ∧
      (∀ i, i ∈ hs ↔ ∃ c ∈ cs, (c.inNetwork = some true ∧ i = c.id) ∨ c.retweeted = some i) ∧
      (∀ i, i ∈ rs ↔ ∃ c ∈ cs, (c.inNetwork ≠ some true ∧ i = c.id) ∨ i ∈ c.ancestors ∨ c.quoted = some i) ∧
      ∀ i, m.get i = ((if hs = [] then [] else W.ask client hs home u v : Reply).get i).or
        ((if rs = [] then [] else W.ask client rs recommendations u v : Reply).get i) :=
  ⟨homeAsks cs, otherAsks cs, _, hydrate_source W strato rust u xai ps os cs, VisibilityFlow.uniq_sorted _,
    VisibilityFlow.uniq_sorted _, for_you_home cs, for_you_recommendations cs, fun _ => get_append ..⟩

/-- What winning means for what is written. If the `TimelineHome` reply has a verdict for a candidate,
that verdict and its reason are in the result, whatever the other reply says. -/
theorem overlap_written (W : TimelineProof.World) (client : Val) (u : Nat) (v : Val) (cs : List Cand)
    (c : Cand) (a : Act) (x : Val) (h : (replyTo W client (homeAsks cs) home u v).get c.id = some (.ok a x)) :
    ∃ d, outcome W (allResults W client u v cs) c = .ctor "Ok" [.struct "PostCandidate"
      ([("visibility_action", .some (encAct a)), ("visibility_reason", W.reason (visibility a x)),
        ("drop_ancillary_posts", .some (.bool d))] ++ W.blank)] := by
  have k : (allResults W client u v cs).get c.id = some (.ok a x) := by rw [overlap, h]
  exact ⟨ancillary (allResults W client u v cs) c, by simp [outcome, fieldsOf, k, optAct]⟩

/-- A client that allows everything at `TimelineHome` and drops everything at the other level. -/
def lenient (homeAnswer : Answer) : TimelineProof.World where
  ask _ is l _ _ := is.map fun i => (i, if l = home then homeAnswer else .ok .Drop .none)
  viewer := id
  reason := id
  text := id
  blank := []

/-- The two calls can overlap and disagree, so the rule above is not empty: here `TimelineHome` allows
the post, the other level drops it, and the candidate is written as allowed. -/
theorem overlap_occurs :
    let W := lenient (.ok .Allow .none)
    let cs : List Cand := [{ id := 2, inNetwork := some true }, { id := 1, quoted := some 2 }]
    2 ∈ homeAsks cs ∧ 2 ∈ otherAsks cs ∧
    (replyTo W .none (otherAsks cs) recommendations 0 .none).get 2 = some (.ok .Drop .none) ∧
    (allResults W .none 0 .none cs).get 2 = some (.ok .Allow .none) := by
  refine ⟨(for_you_home _ _).2 ⟨_, .head _, by simp⟩, (for_you_recommendations _ _).2 ⟨_, .tail _ (.head _), by simp⟩, rfl, rfl⟩

/-! ### The earlier model is the parsed code

`VisibilityFlow.lean` states what For You and Following show in terms of `results` and `hydrateRow`,
which were written by hand. They agree with the parsed functions. -/

/-- What the hydrators can see of an answer: missing, an error, or an action. -/
def seenAct : Option Answer → Option (Option Act)
  | some (.ok a _) => some (some a)
  | some (.err _) => some none
  | none => none
/-- `m` holds the answers of `A`. -/
def Carries (m : Reply) (A : Answers) : Prop := ∀ i, seenAct (m.get i) = (A i).map (·.map (·.action))

theorem blocks_carried {m : Reply} {A : Answers} (h : Carries m A) (i : Nat) :
    Answer.blocks (m.get i) = VisibilityFlow.blocks (A i) := by
  have := h i
  rcases g : m.get i with _ | ⟨a, x⟩ | e <;> rcases k : A i with _ | _ | v <;> rw [g, k] at this <;>
    simp [seenAct] at this <;> simp [Answer.blocks, VisibilityFlow.blocks, this]

/-- What is written for a candidate, in the terms of `VisibilityFlow.hydrateRow`. -/
def patch (W : TimelineProof.World) (m : Reply) (c : Cand) : Option (Option Act × Bool) :=
  match m.get c.id with
  | some (.err _) => none
  | _ => some ((fieldsOf W m c).action, (fieldsOf W m c).ancillary)

theorem patch_model (W : TimelineProof.World) {m : Reply} {A : Answers} (h : Carries m A) (c : Cand) :
    patch W m c = VisibilityFlow.hydrateRow A c.row := by
  have a : ancillary m c = VisibilityFlow.dropAncillary A c.row := by
    simp only [ancillary, VisibilityFlow.dropAncillary, blocks_carried h, Cand.row]
  have k := h c.id
  have r : c.row.id = c.id := rfl
  unfold patch VisibilityFlow.hydrateRow
  rw [r, anc_field, a]
  rcases g : m.get c.id with _ | ⟨x, y⟩ | e <;> rcases n : A c.id with _ | _ | v <;> rw [g, n] at k <;>
    simp [seenAct] at k <;> simp [fieldsOf, g, k]

/-- `patch` is what the parsed functions return: `Err` or `None` where it is `none`, and otherwise its
action and flag. -/
theorem patch_source (W : TimelineProof.World) (m : Reply) (c : Cand) :
    match patch W m c with
    | none => (∃ e, outcome W m c = .ctor "Err" [e]) ∧ fetched W m c = .none
    | some (a, d) => (∃ r, outcome W m c = .ctor "Ok" [.struct "PostCandidate"
          ([("visibility_action", optAct a), ("visibility_reason", r), ("drop_ancillary_posts", .some (.bool d))] ++ W.blank)]) ∧
        ∃ r, fetched W m c = .some (.struct "Visibility"
          [("action", optAct a), ("reason", r), ("drop_ancillary_posts", .bool d)]) := by
  unfold patch outcome fetched
  rcases m.get c.id with _ | ⟨x, y⟩ | e
  · exact ⟨⟨_, rfl⟩, _, rfl⟩
  · exact ⟨⟨_, rfl⟩, _, rfl⟩
  · exact ⟨⟨_, rfl⟩, rfl⟩

/-- Clients that answer as the visibility service `w` does over the published client. -/
def Serves (W : TimelineProof.World) (client : Val) (u : Nat) (v : Val) (w : VisibilityFlow.World) : Prop :=
  ∀ is, Carries (W.ask client is home u v) (callVf ((w .TimelineHome).send .TimelineHome) is) ∧
    Carries (W.ask client is recommendations u v)
      (callVf ((w .TimelineHomeRecommendations).send .TimelineHomeRecommendations) is)

theorem reply_carries {W : TimelineProof.World} {client : Val} {u : Nat} {v : Val} {lv : String} {is : List Nat}
    {send : Nat → List Nat → VisibilityFlow.Reply} (h : Carries (W.ask client is lv u v) (callVf send is)) :
    Carries (replyTo W client is lv u v) (callVf send is) := by
  unfold replyTo
  split
  · next e => intro i; rw [e, (VisibilityFlow.call_absent send).2 (by simp)]; rfl
  · exact h

theorem results_carried {W : TimelineProof.World} {client : Val} {u : Nat} {v : Val} {w : VisibilityFlow.World}
    (h : Serves W client u v w) (cs : List Cand) :
    Carries (allResults W client u v cs) (VisibilityFlow.results .ForYou w.send (cs.map Cand.row)) ∧
    Carries (replyTo W client (followingAsks cs) home u v)
      (VisibilityFlow.results .Following w.send (cs.map Cand.row)) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have a := reply_carries (h (homeAsks cs)).1 i
    have b := reply_carries (h (otherAsks cs)).2 i
    rw [overlap]
    show _ = ((callVf _ (homeAsks cs) i).or (callVf _ (otherAsks cs) i)).map _
    cases x : Reply.get (replyTo W client (homeAsks cs) home u v) i with
    | none =>
      rw [x] at a
      cases y : callVf ((w .TimelineHome).send .TimelineHome) (homeAsks cs) i with
      | none => simpa [VisibilityFlow.World.send, y] using b
      | some z => rw [y] at a; simp [seenAct] at a
    | some z =>
      rw [x] at a
      cases y : callVf ((w .TimelineHome).send .TimelineHome) (homeAsks cs) i with
      | none => rw [y] at a; cases z <;> simp [seenAct] at a
      | some t => rw [y] at a; simpa [VisibilityFlow.World.send, y] using a
  · have a := reply_carries (h (followingAsks cs)).1 i
    show _ = ((callVf _ (followingAsks cs) i).or (callVf _ [] i)).map _
    rw [(VisibilityFlow.call_absent _).2 (by simp : i ∉ []), Option.or_none]
    exact a

/-- From the published rules and the parsed hydrators to the feed. A candidate survives both
visibility filters exactly when the call for its own post failed, or when neither it nor a post
attached to it is blocked, each at the level that `levelOf` gives. -/
theorem shown_iff {W : TimelineProof.World} {client : Val} {u : Nat} {v : Val} {w : VisibilityFlow.World}
    (h : Serves W client u v w) {cs : List Cand} {c : Cand} (m : c ∈ cs) (f : VisibilityFlow.Feed) :
    VisibilityFlow.survives (patch W (match f with
      | .ForYou => allResults W client u v cs
      | .Following => replyTo W client (followingAsks cs) home u v) c) = true ↔
      w.lost f (cs.map Cand.row) c.id ∨
        ∀ i ∈ c.id :: c.row.attached, ¬ w.stops f (cs.map Cand.row) i := by
  have k := results_carried h cs
  have mr : c.row ∈ cs.map Cand.row := List.mem_map_of_mem m
  cases f
  · rw [patch_model W k.1]; exact VisibilityFlow.row_shown w .ForYou mr
  · rw [patch_model W k.2]; exact VisibilityFlow.row_shown w .Following mr

/-- `levelOf` in the terms of the parsed requests. -/
theorem level_of (cs : List Cand) (i : Nat) :
    (VisibilityFlow.levelOf .ForYou (cs.map Cand.row) i =
      if i ∈ homeAsks cs then .TimelineHome else .TimelineHomeRecommendations) ∧
    (i ∈ followingAsks cs → VisibilityFlow.levelOf .Following (cs.map Cand.row) i = .TimelineHome) :=
  ⟨rfl, fun h => by unfold VisibilityFlow.levelOf; exact ite_eq_left h⟩

/-! ### What the precedence does -/

/-- On identical facts, letting `TimelineHome` win can only show more. If its answer drops the post,
the answer it hides would have dropped it too. -/
theorem overlap_relaxes {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) (x : Option Hydrated)
    (w : callerDrops (seen (Hydrated.evaluate h x)).action = true) :
    callerDrops (seen (Hydrated.evaluate r x)).action = true := by
  rw [caller_drops] at *; exact home_subset_hydrated hh hr x w

/-- So a quoted post is judged by the company it is in. Post 1 quotes post 2, which recommendations
drop. Post 1 is hidden, until post 2 is itself an in-network candidate or somebody's repost in the
same batch. Then `TimelineHome` answers for it, and post 1 is shown. An error from that call has the
same effect as an allow. -/
theorem quote_depends_on_batch (a : Answer) (h : a = .ok .Allow .none ∨ ∃ e, a = .err e) :
    let quoting : Cand := { id := 1, quoted := some 2 }
    let flag := fun cs => ancillary (allResults (lenient a) .none 0 .none cs) quoting
    flag [quoting] = true ∧
    flag [quoting, { id := 2, inNetwork := some true }] = false ∧
    flag [quoting, { id := 3, retweeted := some 2 }] = false := by
  rcases h with rfl | ⟨e, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

end TimelineRules
