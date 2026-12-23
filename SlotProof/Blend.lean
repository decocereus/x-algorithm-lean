import SlotProof.AssignRun
import SlotProof.Assemble
import SlotProof.Load
import SlotProof.Spacing

/-!
**`blend` of the slot-spread blender, from its first line to its last.** For any page, any ads and any load without page tiers and without `even_spread`.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type} {R : Reads X} {place_ : X → Int}

/-- What a run of the blender may choose: an order of the posts and places for some of the ads. -/
structure Plan (R : Reads X) (ps : List Entry.Post) (ads : List X) (org : List Nat) (B : List (Nat × Nat)) : Prop where
  perm : org.Perm (List.range ps.length)
  places : Places B org.length ads.length
  /-- At least three posts between two ads. -/
  gaps : B.Pairwise fun a b => a.1 + 3 ≤ b.1
  /-- At least one post in front of each ad, and one behind it that is not cut. -/
  room : ∀ b ∈ B, 1 ≤ b.1 ∧ b.1 < 35 - B.length
  few : moved org ≤ 4 * B.length
  /-- Both posts next to an ad may stand there. -/
  fits : ∀ b ∈ B, ∃ x, ads[b.2]? = some x ∧ ∀ k, (k + 1 = b.1 ∨ k = b.1) → ∃ o p, org[k]? = some o ∧ ps[o]? = some p ∧ Beside R x p

/-- The items that come back. Without a placed ad they are the posts as they came. -/
def feedV (ps : List Entry.Post) (ads : List X) (org : List Nat) (B : List (Nat × Nat)) : List (Val X) :=
  if B = [] then numbered ps else (mix ps ads B (org.take (35 - B.length))).zipIdx.map fun p => shownV p.2 true p.1

theorem call_page (ev : Rs → M X (Val X)) (e as : Rs) (v : Val X) (s : St X) : callText ev e as v "user_load" Src.forPage s =
    (do let r ← ev e; let vs ← args ev as; runText ev (typeOf v) "user_load" Src.forPage (r :: vs) : M X (Val X)) s := rfl
theorem call_thin (ev : Rs → M X (Val X)) (e as : Rs) (v : Val X) (s : St X) : callText ev e as v "user_load" Src.thin s =
    (do let vs ← args ev as; runText ev (typeOf v) "user_load" Src.thin (v :: vs) : M X (Val X)) s := rfl

/-- The reports for ads that never got to `assign`. -/
def cutV (R : Reads X) (t : String) (v : Val X) : Val X := (R.function "dropped_ad" [v, .tag t]).borrow

theorem moved_none (n : Nat) : moved (List.range n) = 0 := by
  unfold moved; rw [List.length_range]; exact List.countP_eq_zero.2 fun k m => by simp [List.getElem?_range (List.mem_range.1 m)]
theorem plan_none (ps : List Entry.Post) (ads : List X) : Plan R ps ads (List.range ps.length) [] :=
  ⟨.refl _, ⟨.nil, by simp⟩, .nil, by simp, by rw [moved_none]; exact Nat.zero_le _, by simp⟩

section
variable {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) (ps : List Entry.Post) (ads : List X) (l : Load) (ds : List (Val X)) (n : Nat)
include H

/-- No ads, or fewer than five posts. -/
theorem blend_early (h : ads = [] ∨ ps.length < 5) :
    runText (eval published R (n+220)) "" "slot_spread" Src.blend [.list (ps.map .post), .list (ads.map .load), nat 5, l.val, .ref rd] (D (.list ds)) =
      .ok (.tup [.list (numbered ps), nat 0]) (D (.list (ds ++ (ads.map .load).map (cutV R "AdDropReason::TooFewPosts")))) := by
  simp only [Src.blend]
  have key : ∀ b, ads.isEmpty = b → b = true ∨ b = false ∧ (ps.length : Int) < 5 := by
    intro b e; cases b with
    | true => exact .inl rfl
    | false => rcases h with rfl | h; cases e; exact .inr ⟨rfl, by omega⟩
  rcases key _ rfl with c | ⟨c, c2⟩
  · sums [H.len, List.length_map, List.isEmpty_map, c]
    rw [mapM_all (g := cutV R "AdDropReason::TooFewPosts") (fun v h => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; sums [H.len, cutV])]
    sums [H.len, H.hits, H.far, inStack, items_text]
  · sums [H.len, List.length_map, List.isEmpty_map, c, c2]
    rw [mapM_all (g := cutV R "AdDropReason::TooFewPosts") (fun v h => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; sums [H.len, cutV])]
    sums [H.len, H.hits, H.far, inStack, items_text]
end
end SlotProof
