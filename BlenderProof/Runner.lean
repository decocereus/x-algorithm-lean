import BlenderProof.KeepsEval
import SharedTimelineProof.Feed

/-!
The selector of For You inside the published runner. `SharedTimeline.Passes` assumes that it gives no post that it did not get. Here that
follows from its text, for every setting of the ads blender and any outside world.
-/
namespace BlenderProof
open ServerProof (FeedItem Item Query History Feed)
open WiringProof PathProof
open SharedTimeline (Passes)
open StageProof (sourceCall)
open ForYou

variable {X : Type}

/-- **The selector is its text**: when it comes back, the text of `BlenderSelector` selects the same items, for some outside world and fuel.
The world may be another one for each call. -/
def FromText (s : Live X) : Prop := ∀ h q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t →
  ∃ R n out, runSelector published R n q cs = .ok out ∧ out.items = r.1

/-- `forYou.selector` is `BlenderSelector`. -/
theorem is_blender : forYou.selector.type = "BlenderSelector" := by decide +kernel

section
variable {s : Live X} (S : FromText s) {h : History X Built} {q : Query X} {cs : List (FeedItem X)} {h' : StageProof.Trace (Query X) (FeedItem X) Built}
  {r : List (FeedItem X) × List (FeedItem X)} {t : StageProof.Trace (Query X) (FeedItem X) Built}
include S

/-- **No post is selected more often than it reached the selector**, and none is new or edited. -/
theorem selected_count (ran : (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t) (p : Entry.Post) :
    (postsOf r.1).count p ≤ (postsOf cs).count p := by
  obtain ⟨R, n, out, e, same⟩ := S h q cs h' r t ran
  exact same ▸ runSelector_count e p

/-- What `Passes.selector` asks for. -/
theorem selected_posts (ran : (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t) :
    ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p := by
  obtain ⟨R, n, out, e, same⟩ := S h q cs h' r t ran
  exact fun x mx p hp => runSelector_mem e (same ▸ mx) hp

/-- **`Passes` without its assumption on the selector.** Left to assume are the sources and the filters. -/
theorem passes
    (others : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran →
      ∀ (i : Nat) k items, ks[i]? = some k → k ≠ scoredPosts → rs[i]? = some (some items) → ∀ x ∈ items, ∀ p, x.item ≠ .post p)
    (answers : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran → rs.length = ks.length)
    (filters : ∀ h, ∀ k ∈ forYou.filters ++ forYou.postFilters, ∀ q cs st h' r t, (s.outerRun h).leaves.filterRun k q cs st h' = .ok r t →
      ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) : Passes s where
  others := others
  answers := answers
  filters := filters
  selector _ _ _ _ _ _ ran := selected_posts S ran
end

/-! ## The text in a server -/

/-- An item of `build_non_selected`. Its post is `ScoredPost::default()`. -/
def Left.item : Left X → FeedItem X
  | .post => ⟨0, .post { tweetId := 0 }⟩
  | .ad x => ⟨0, .other x⟩

/-- The text as a part of the runner. What is outside it may look at every call before this one. A panic is a panic, and a run that the
evaluator cannot follow, or that needs more fuel, is `stuck`. -/
def selectorOf (R : StageProof.Trace (Query X) (FeedItem X) Built → Reads X) (n : Nat) (q : Query X) (cs : List (FeedItem X)) :
    StageProof.M (Query X) (FeedItem X) Built (List (FeedItem X) × List (FeedItem X)) := fun h => match runSelector published (R h) n q cs with
  | .ok out => .ok (out.items, out.left.map Left.item) []
  | .error .panic => .panic []
  | .error _ => .stuck

/-- **Any server, with the text of the selector in it.** -/
def withBlender (R : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → Reads X) (n : Nat) (s : Live X) : Live X := { s with
  outerRun := fun h => { s.outerRun h with leaves := { (s.outerRun h).leaves with
    selectorRun := fun k q cs => if k = forYou.selector then selectorOf (R h) n q cs else (s.outerRun h).leaves.selectorRun k q cs } } }

variable {R : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → Reads X} {n : Nat} {s : Live X}

theorem blender_in : FromText (withBlender R n s) := by
  intro h q cs h' r t ran
  simp only [withBlender, ite_eq_left, selectorOf] at ran
  split at ran
  · next out e => injection ran with ran _; subst ran; exact ⟨_, _, _, e, rfl⟩
  · cases ran
  · cases ran

/-- The change keeps what `Live.Sound` says. -/
theorem blender_sound (d : s.Sound) : (withBlender R n s).Sound where
  outer h := ⟨(d.outer h).filterOn, (d.outer h).scorerOn, (d.outer h).selectorOn, (d.outer h).sourceOn, (d.outer h).queryOn, (d.outer h).partOn⟩
  inner := d.inner
  join := d.join
  enable := d.enable
  outerSorts := d.outerSorts
  innerSorts := d.innerSorts

/-- **`Passes`, whatever the server's own selector did.** -/
theorem blender_passes
    (others : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran →
      ∀ (i : Nat) k items, ks[i]? = some k → k ≠ scoredPosts → rs[i]? = some (some items) → ∀ x ∈ items, ∀ p, x.item ≠ .post p)
    (answers : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran → rs.length = ks.length)
    (filters : ∀ h, ∀ k ∈ forYou.filters ++ forYou.postFilters, ∀ q cs st h' r t, (s.outerRun h).leaves.filterRun k q cs st h' = .ok r t →
      ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) : Passes (withBlender R n s) :=
  passes blender_in others answers filters

end BlenderProof
