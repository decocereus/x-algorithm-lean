import BlenderProof.Partition

/-!
Rules for closures, `map` and `filter`, and the text of `posts_to_feed_items` for any number of posts.
-/
namespace BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type} (R : Reads X)

/-! ## Closures, maps and filters -/

theorem trim_same (f : Frame X) (s : St X) : trim f.env.length (f :: s) = f :: s := by simp [trim]

/-- A closure that is called in the function that made it. -/
theorem run_closure (T : Texts) (ev : Rs → M X (Val X)) (ps b : Rs) (vs : List (Val X)) (f : Frame X) (s : St X) :
    applyTo T R ev (.clo s.length f.env.length ps b) vs (f :: s) = match bindPats ps vs with
    | .error w => .no w
    | .ok .none => .no .stuck
    | .ok (.some e) => match ev b ({ f with env := e ++ f.env } :: s) with
      | .ok v t | .ret v t => .ok v (trim f.env.length t)
      | .brk _ | .cont _ => .no .stuck
      | .no w => .no w := by
  show (do match ← lift (bindPats ps vs) with | .some e => inClosure s.length f.env.length e (ev b) | .none => stuck : M X (Val X)) (f :: s) = _
  rw [run_bind, run_lift]
  cases bindPats ps vs with
  | error w => rfl
  | ok o => cases o with
    | none => rfl
    | some e =>
      dsimp only
      unfold inClosure
      simp only [List.length_cons, Nat.sub_self, List.drop_zero, List.take_zero, List.nil_append]
      cases ev b ({ f with env := e ++ f.env } :: s) with
      | ok v t | ret v t => dsimp only; cases trim f.env.length t <;> rfl
      | _ => rfl

theorem mapM_all {f : Val X → M X (Val X)} {g : Val X → Val X} {l : List (Val X)} {s : St X} (h : ∀ v ∈ l, f v s = .ok (g v) s) : mapM f l s = .ok (l.map g) s := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    show (do let w ← f v; let ws ← mapM f l; pure (w :: ws) : M X (List (Val X))) s = _
    rw [run_bind, h v (by simp)]; dsimp only; rw [run_bind, ih fun v m => h v (by simp [m])]; rfl
theorem split_all {f : Fun X} {b : Val X → Bool} {l : List (Val X)} {s : St X} (h : ∀ v ∈ l, f [v.borrow] s = .ok (.bool (b v)) s) : split f l s = .ok (l.filter b, l.filter fun v => !b v) s := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    show (do let b ← truth (← f [v.borrow]); let r ← split f l; pure (if b then (v :: r.1, r.2) else (r.1, v :: r.2)) : M X (List (Val X) × List (Val X))) s = _
    have hv := h v (by simp)
    generalize f [v.borrow] = m at hv
    have hv : (m : M X (Val X)) s = _ := hv
    rw [run_bind, hv]; dsimp only; rw [run_bind, run_truth]; dsimp only; rw [run_bind, ih fun v m => h v (by simp [m])]
    cases hb : b v <;> simp [run_pure, hb]

/-! ## The posts without an ad -/

/-- The posts as items, each with its place as position. -/
def numbered (ps : List Entry.Post) : List (Val X) := ps.zipIdx.map fun p => placedAt (wrap p.2 32 true) "Item::Post" (.post p.1)

theorem run_clos (T : Texts) (ev : Rs → M X (Val X)) (ps b : Rs) (f : Frame X) (s : St X) : step T R ev (.clos ps b) (f :: s) = .ok (.clo s.length f.env.length ps b) (f :: s) := rfl
theorem run_higher (T : Texts) (ev : Rs → M X (Val X)) (e m as) (s : St X) (h : takesFn m = true) (h' : looks m = false) : callOn T R ev e m as s = (do
    let v ← ev e
    let vs ← args ev as
    match lastFn vs with
    | .some (vs, f) => higher m v (applyTo T R ev f) vs
    | .none => stuck : M X (Val X)) s := by
  unfold callOn receiver; simp only [h, h', Bool.false_eq_true, ite_false, ite_true]; rfl

theorem at_items (file : String) : published.function file "posts_to_feed_items" = some ("util", Src.postsToFeedItems) := rfl

theorem to_items (ps : List Entry.Post) (f : Frame X) (s : St X) (n : Nat) :
    callFn published R (eval published R (n+20)) "posts_to_feed_items" [.list (ps.map .post)] (f :: s) = .ok (.list (numbered ps)) (f :: s) := by
  have each : ∀ (l : List (Val X)) (e : List (String × Val X)), e.length = 1 → (∀ v ∈ l, ∃ i p, v = .tup [nat i, .post p]) → mapM (fun v => applyTo published R (eval published R (n+17)) (Val.clo (s.length + 1) 1
      (.cons (.tup (.cons (.var "i") (.cons (.var "post") .nil))) .nil)
      (.struct "FeedItem" (.cons (.init "position" (.cast (.var "i") (.ty "i32" .nil))) (.cons (.init "item" (.call (.path "Some") (.cons (.call (.path "Item::Post") (.cons (.var "post") .nil)) .nil))) .nil)) .nil)) [v])
      l (⟨e, "", "util"⟩ :: f :: s) = .ok (l.map fun v => match v with | .tup [.int i _, p] => placedAt (wrap i 32 true) "Item::Post" p | v => v) (⟨e, "", "util"⟩ :: f :: s) := by
    intro l e he hl
    refine mapM_all fun v m => ?_
    obtain ⟨i, p, rfl⟩ := hl v m
    have := run_closure R published (eval published R (n+17)) (.cons (.tup (.cons (.var "i") (.cons (.var "post") .nil))) .nil)
      (.struct "FeedItem" (.cons (.init "position" (.cast (.var "i") (.ty "i32" .nil))) (.cons (.init "item" (.call (.path "Some") (.cons (.call (.path "Item::Post") (.cons (.var "post") .nil)) .nil))) .nil)) .nil)
      [.tup [nat i, .post p]] ⟨e, "", "util"⟩ (f :: s)
    simp only [List.length_cons, he] at this
    rw [this]
    obtain ⟨a, rfl⟩ : ∃ a, e = [a] := List.length_eq_one_iff.1 he
    goes [ite_true]
  goes [at_items, Src.postsToFeedItems, ↓run_higher, ↓run_clos, lastFn, higher]
  rw [each _ _ rfl (by
    intro v m
    simp only [List.mem_map] at m
    obtain ⟨⟨q, i⟩, m, rfl⟩ := m
    have := List.mem_zipIdx m
    simp only [List.length_map] at this
    exact ⟨i, ps[i - 0]'(by omega), by simp [this.2.2]⟩)]
  goes [ite_true]
  simp [numbered, List.zipIdx_map, nat]

/-! ## More rules -/

theorem run_callText (ev : Rs → M X (Val X)) (e as : Rs) (v : Val X) (file name : String) (ps r b : Rs) (s : St X) : callText ev e as v file (.fn name ps r b) s = (do
    let s ← match selfOf (.fn name ps r b) with
      | .change => (do let r ← place ev e; pure (.ref r) : M X (Val X))
      | .look => pure v
      | .value => ev e
    let vs ← args ev as
    runText ev (typeOf v) file (.fn name ps r b) (s :: vs) : M X (Val X)) s := rfl


theorem leave_nil : leave (.list [] : Val X) = .list [] := rfl
theorem leave_tag (a) : leave (.tag a : Val X) = .tag a := rfl
theorem run_or (T : Texts) (ev : Rs → M X (Val X)) (a b) (s : St X) : step T R ev (.or a b) s = (do if ← truth (← ev a) then pure (.bool true) else ev b : M X (Val X)) s := rfl
theorem run_str (T : Texts) (ev : Rs → M X (Val X)) (a) (s : St X) : step T R ev (.str a) s = .ok (.str a) s := rfl
theorem run_addr (T : Texts) (ev : Rs → M X (Val X)) (e) (s : St X) : step T R ev (.addr e) s = look R ev e s := rfl

macro "blends" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| goes [$ls,*, ↓run_callText, selfOf, telemetryFunction, libraryFunction, leave_nil, leave_tag, ↓run_or, ↓run_str, ↓run_addr])

end BlenderProof
