import PushProof.Partition

/-!
**`pin_push_to_home` for any fuel**: the item that it builds has the payload that it was given, and it writes only where its first argument points.
-/
namespace PushProof
open BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type} {W : World X} {R : Reads X}

/-- The write of `blended.insert(0, …)`. -/
theorem pin_write {c : Bool} {r : Ref} {x : X} (hr : W.may r) (hx : W.O x) : Stays W c (Fine W) (do
    let v ← takeAt r
    let q ← lift (write "insert" v [.int 0 false, .struct "FeedItem" [("position", .int 0 false), ("item", .some (.con "Item::PushToHome" [.load x]))]])
    putAt r q.2
    pure q.1) := by
  have item : Fines W [.int 0 false, .struct "FeedItem" [("position", .int 0 false), ("item", .some (.con "Item::PushToHome" [.load x]))]] := by simp [hx]
  exact (stays_take hr).bind fun v hv => (stays_lift (write_fine _ hv item)).bind fun q hq => (stays_put hr hq.2).bind fun _ _ => stays_pure hq.1

/-- `let Some(pth) = push_to_home else { return; };` -/
abbrev pinFirst : Rs := match bodyOf Src.pinPushToHome with | .cons e _ => e | _ => .nil
/-- `blended.insert(0, FeedItem { position: 0, item: Some(feed_item::Item::PushToHome(pth)) });` -/
abbrev pinSecond : Rs := match bodyOf Src.pinPushToHome with | .cons _ (.cons e _) => e | _ => .nil

theorem pin_first {O : X → Prop} (n : Nat) (type file : String) (r : Ref) {p : Val X} (hp : Maybe O p) (s : St X) :
    (∃ w, eval published R n pinFirst (⟨[("blended", .ref r), ("push_to_home", p)], type, file⟩ :: s) = .no w) ∨
    eval published R n pinFirst (⟨[("blended", .ref r), ("push_to_home", p)], type, file⟩ :: s) = .ret .unit (⟨[("blended", .ref r), ("push_to_home", p)], type, file⟩ :: s) ∨
    ∃ x, O x ∧ eval published R n pinFirst (⟨[("blended", .ref r), ("push_to_home", p)], type, file⟩ :: s) = .ok .unit (⟨[("pth", .load x), ("blended", .ref r), ("push_to_home", p)], type, file⟩ :: s) := by
  rcases hp with rfl | ⟨x, rfl, hx⟩ | rfl
  · rcases n with _ | _ | _ | _ | _ | n
    iterate 5 exact .inl ⟨_, rfl⟩
    right; left; simp only [pinFirst, bodyOf, Src.pinPushToHome]; goes [nameOf]
  · rcases n with _ | _ | n
    iterate 2 exact .inl ⟨_, rfl⟩
    right; right; exact ⟨x, hx, by simp only [pinFirst, bodyOf, Src.pinPushToHome]; goes [leave_load]⟩
  · rcases n with _ | _ | _ | _ | _ | n
    iterate 5 exact .inl ⟨_, rfl⟩
    right; left; simp only [pinFirst, bodyOf, Src.pinPushToHome]; goes [leave_tag]

theorem pin_second (n : Nat) (type file : String) (r : Ref) (p : Val X) (x : X) (s : St X) :
    let st : St X := ⟨[("pth", .load x), ("blended", .ref r), ("push_to_home", p)], type, file⟩ :: s
    (∃ w, eval published R n pinSecond st = .no w) ∨ eval published R n pinSecond st = (do
      let _ ← (do
        let v ← takeAt r
        let q ← lift (write "insert" v [.int 0 false, .struct "FeedItem" [("position", .int 0 false), ("item", .some (.con "Item::PushToHome" [.load x]))]])
        putAt r q.2
        pure q.1 : M X (Val X))
      pure .unit : M X (Val X)) st := by
  intro st
  rcases n with _ | _ | _ | _ | _ | _ | n
  iterate 6 exact .inl ⟨_, rfl⟩
  right
  show (do let _ ← eval published R (n+5) (.mcall (.var "blended") "insert" .nil (.cons (.int 0 "") (.cons (.struct "FeedItem" (.cons (.init "position" (.int 0 "")) (.cons (.init "item"
    (.call (.path "Some") (.cons (.call (.path "Item::PushToHome") (.cons (.var "pth") .nil)) .nil))) .nil)) .nil) .nil))); pure .unit : M X (Val X)) st = _
  rw [run_bind, run_bind]
  rw [show n + 5 = (n + 4) + 1 from rfl, run_eval, run_write _ _ _ _ _ _ _ _ rfl (by simp) (by simp) (by simp)]
  have h1 : pointer (eval published R (n+4)) (.var "blended") st = .ok r st := by goes [st]
  have h2 : args (eval published R (n+4)) (.cons (.int 0 "") (.cons (.struct "FeedItem" (.cons (.init "position" (.int 0 "")) (.cons (.init "item"
    (.call (.path "Some") (.cons (.call (.path "Item::PushToHome") (.cons (.var "pth") .nil)) .nil))) .nil)) .nil) .nil)) st =
      .ok [.int 0 false, .struct "FeedItem" [("position", .int 0 false), ("item", .some (.con "Item::PushToHome" [.load x]))]] st := by goes [st, show leave (.load x : Val X) = .load x from rfl]
  rw [run_bind, h1]; dsimp only
  rw [run_bind, h2]

/-- **The pin puts in what it was given.** -/
theorem pin_stays {c : Bool} (n : Nat) {type file : String} (ht : type ≠ pin) {r : Ref} {p : Val X} (hr : W.may r) (hp : Maybe W.O p) :
    Stays W c (Fine W) (runText (eval published R n) type file Src.pinPushToHome [.ref r, p]) := by
  intro s hs _
  have hl := hs.length
  show Post W s _ (inFrame ⟨[("blended", .ref r), ("push_to_home", p)], type, file⟩ (eval published R n (.blk (bodyOf Src.pinPushToHome))) s)
  refine post_frame hs ?_
  have h1 : Frames W (⟨[("blended", .ref r), ("push_to_home", p)], type, file⟩ :: s) := ⟨ht, .inr ⟨hs, by simp [hr, hp.fine]⟩⟩
  rcases n with _ | n
  · trivial
  refine post_block h1 ?_
  show Post W _ _ (seq (eval published R n) (.cons pinFirst (.cons pinSecond .nil)) _)
  rw [run_seq, run_bind]
  rcases pin_first (R := R) n type file r hp s with ⟨w, e⟩ | e | ⟨x, hx, e⟩ <;> rw [e]
  · trivial
  · exact ⟨⟨by simp, fun _ => by simp; omega⟩, h1, Grown.rfl⟩
  · have h2 : Frames W (⟨[("pth", .load x), ("blended", .ref r), ("push_to_home", p)], type, file⟩ :: s) := ⟨ht, .inr ⟨hs, by simp [hr, hp.fine]⟩⟩
    refine Post.after (t := ⟨[("pth", .load x), ("blended", .ref r), ("push_to_home", p)], type, file⟩ :: s) ?_ ⟨by simp, by simp [depth], by simp⟩
    dsimp only; rw [run_seq1]
    rcases pin_second (R := R) n type file r p x s with ⟨w, e⟩ | e <;> rw [e]
    · trivial
    · exact ((pin_write hr hx).bind fun _ _ => stays_pure (P := Fine W) (c := false) (by simp)) _ h2 (by simp; omega)

end PushProof
