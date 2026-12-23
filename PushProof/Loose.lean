import PushProof.Server

/-!
A server whose selector is any text, and whose answer shows each push item that the text makes.

`BlenderProof.withBlender` stops when a text makes a push item with a payload of its own. Here such an item reaches the answer. So the premise `Selects T` can be met by a forging text too, and the server
theorems do not hold because of how the answer is read.
-/
namespace PushProof
open BlenderProof (Texts Val Reads runM result fieldOf asItem)
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open StageProof (sourceCall Trace)
open OuterSource (Clients Kind Copy withTexts)
open ForYou

variable {X : Type}

/-- One item of the feed. A push item of the text's own becomes `made`. -/
def looseItem (R : Reads X) (made : X) (v : Val X) : Option (FeedItem X) := match asItem R v with
  | some i => some i
  | none => match v with
    | .struct "FeedItem" [("position", .int p _), ("item", .some (.con "Item::PushToHome" as))] => some ⟨p, .other (match as with | [.load x] => x | _ => made)⟩
    | _ => none
def looseItems (R : Reads X) (made : X) : Val X → Option (List (FeedItem X))
  | .struct _ fs => match fieldOf "selected" fs with | some (.list vs) => vs.mapM (looseItem R made) | _ => none
  | _ => none

/-- The text `T` as a part of the runner. -/
def looseOf (T : Texts) (R : Reads X) (made : X) (n : Nat) (q : Query X) (cs : List (FeedItem X)) : StageProof.M (Query X) (FeedItem X) Built (List (FeedItem X) × List (FeedItem X)) := fun _ =>
  match result (runM T R n q cs) with
  | .ok v => match looseItems R made v with | some is => .ok (is, []) [] | none => .stuck
  | .error .panic => .panic []
  | .error _ => .stuck
def withLoose (T : Texts) (R : Reads X) (made : X) (n : Nat) (s : Live X) : Live X := { s with
  outerRun := fun h => { s.outerRun h with leaves := { (s.outerRun h).leaves with
    selectorRun := fun k q cs => if k = forYou.selector then looseOf T R made n q cs else (s.outerRun h).leaves.selectorRun k q cs } } }

theorem loose_sound {T : Texts} {R : Reads X} {made : X} {n : Nat} {s : Live X} (d : s.Sound) : (withLoose T R made n s).Sound where
  outer h := ⟨(d.outer h).filterOn, (d.outer h).scorerOn, (d.outer h).selectorOn, (d.outer h).sourceOn, (d.outer h).queryOn, (d.outer h).partOn⟩
  inner := d.inner
  join := d.join
  enable := d.enable
  outerSorts := d.outerSorts
  innerSorts := d.innerSorts

theorem loose_item {R : Reads X} {made : X} {v : Val X} {i : FeedItem X} (e : looseItem R made v = some i) {z : X} (hz : i.item = .other z) (hk : R.kind z = "Item::PushToHome") :
    ∃ as ∈ pushArgs v, ∀ x, as = [.load x] → z = x := by
  unfold looseItem at e
  split at e
  · rename_i j hj
    cases e
    obtain ⟨p, b, rfl⟩ := asItem_other hj hz
    exact ⟨[.load z], by simp [pushArgs, pushArgsFields, pushArgsAll, hk], fun x h => by injection h with h; injection h⟩
  · split at e
    · rename_i as _
      cases e
      injection hz with hz
      refine ⟨as, by simp [pushArgs, pushArgsFields], ?_⟩
      rintro x rfl
      exact hz.symm
    · cases e

/-- **Any text, forging or not, meets `Selects` in such a server.** -/
theorem loose_selects {T : Texts} {R : Reads X} (H : Honest R) {made : X} {n : Nat} {s : Live X} : Selects T R.kind (withLoose T R made n s) := by
  intro h q cs h' r t ran
  simp only [withLoose, ite_eq_left, looseOf] at ran
  split at ran
  · next v e =>
    split at ran
    · next is hs =>
      injection ran with ran _; subst ran
      refine ⟨R, n, v, H, rfl, e, fun x mx z hx hk => ?_⟩
      cases v with
      | struct name fs =>
        simp only [looseItems] at hs
        split at hs
        · next vs hf =>
          replace mx : x ∈ is := mx
          obtain ⟨u, mu, hu⟩ : ∃ u ∈ vs, looseItem R made u = some x := by
            clear e hf
            induction vs generalizing is with
            | nil => simp at hs; subst hs; cases mx
            | cons a vs ih =>
              simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
              obtain ⟨i, hi, js, hjs, rfl⟩ := hs
              rcases List.mem_cons.1 mx with rfl | mx
              · exact ⟨a, by simp, hi⟩
              · obtain ⟨u, mu, hu⟩ := ih js hjs mx; exact ⟨u, by simp [mu], hu⟩
          obtain ⟨as, m, same⟩ := loose_item hu hx hk
          exact ⟨as, args_field hf (args_all mu m), same⟩
        · cases hs
      | _ => simp [looseItems] at hs
    · cases ran
  · cases ran
  · cases ran
end PushProof
