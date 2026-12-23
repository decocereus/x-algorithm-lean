import PushProof.Pushes
import PushProof.Changed

/-!
The theorems are false for some changed texts, and they do not notice others. The kernel does these runs too.
-/
namespace PushProof.Changed
open BlenderProof BlenderProof.Changed
open Small Example

/-- **Three changed texts make a push item**: from the survey, from nothing, and from an ad. Each run ends and has a value. No push item came in. -/
theorem made : pushes (with_ "insert_feed_survey" surveyPushed) {} bare = some [("FeedSurvey", 5)] ∧ pushes (with_ "pin_push_to_home" pinAlways) {} bare = some [("made", 0)] ∧
    pushes (with_ "select_ads_only" adPushed) { adsOnly := true } bare = some [("Ad", 100), ("Ad", 101), ("Ad", 102)] := by decide +kernel

/-- `value_origin` for another text `T`. -/
def Origin (T : Texts) : Prop := ∀ (s : Setting) (cs : List I) (v : V), result (runM T (reads s) 1000 query cs) = .ok v →
  ∀ as ∈ pushArgs v, ∃ t, as = [.load t] ∧ ∃ i ∈ cs, i.item = .other t ∧ (reads s).kind t = "Item::PushToHome"

theorem published_origin : Origin published := fun s _ _ h _ m => value_origin (small_honest s) h m

/-- A run with a push item, when none came in. -/
theorem breaks {T : Texts} {s : Setting} {a l} (e : pushes T s bare = some (a :: l)) : ¬ Origin T := by
  intro O
  unfold pushes at e
  split at e
  · rename_i v hv
    injection e with e
    obtain ⟨as, m, -⟩ := List.mem_map.1 (show a ∈ (pushArgs v).map inside by rw [e]; simp)
    obtain ⟨t, -, i, mi, hi, hk⟩ := O s bare v hv as m
    have none_ : bare.all (fun i => match i.item with | .other t => (reads s).kind t != "Item::PushToHome" | _ => true) = true := by
      show bare.all (fun i => match i.item with | .other t => s!"Item::{t.kind}" != "Item::PushToHome" | _ => true) = true
      decide +kernel
    have := List.all_eq_true.1 none_ i mi
    rw [hi] at this
    simp [hk] at this
  · cases e

/-- **So the theorem is false for these three texts**, and true for X's. It is no property of the evaluator. -/
theorem false_when_made : ¬ Origin (with_ "insert_feed_survey" surveyPushed) ∧ ¬ Origin (with_ "pin_push_to_home" pinAlways) ∧ ¬ Origin (with_ "select_ads_only" adPushed) :=
  ⟨breaks made.1, breaks made.2.1, breaks made.2.2⟩

/-- **Reading the value back hides all three.** `runSelector` refuses a push item with another payload, so a theorem about its answers alone would also hold for these texts. -/
theorem hidden : let gone (r : Res (List (Int × String × Int) × Nat)) : Bool := match r with | .error .stuck => true | _ => false
    gone (run (with_ "insert_feed_survey" surveyPushed) {} bare) = true ∧ gone (run (with_ "pin_push_to_home" pinAlways) {} bare) = true ∧
    gone (run (with_ "select_ads_only" adPushed) { adsOnly := true } bare) = true := by decide +kernel

/-- **What the theorems do not notice.** Two changed texts lose the push item or put it in twice. All that is there came in. -/
theorem unnoticed : pushes (with_ "pin_push_to_home" pinNothing) {} (bare ++ [other "PushToHome" 3]) = some [] ∧
    pushes (with_ "pin_push_to_home" pinTwice) {} (bare ++ [other "PushToHome" 3]) = some [("PushToHome", 3), ("PushToHome", 3)] := by decide +kernel

/-- **And `value_ads_only` needs its own text**: this one keeps the pushed post among the ads. It makes none. -/
theorem kept_with_ads : pushes (with_ "select_ads_only" adsAndPush) { adsOnly := true } (bare ++ [other "PushToHome" 3]) = some [("PushToHome", 3)] ∧
    pushes (with_ "select_ads_only" adsAndPush) { adsOnly := true } bare = some [] := by decide +kernel

end PushProof.Changed
