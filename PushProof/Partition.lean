import PushProof.Hand

/-!
**`partition_feed_items` for any items and any fuel**: `push_to_home` in what it gives is `None`, or the payload of an `Item::PushToHome` that came in.
-/
namespace PushProof
open BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type}

/-- The frame of `partition_feed_items`. `push_to_home` is its sixth variable. -/
def parting (O : X → Prop) (s : St X) : World X where
  below := s
  kept := (· = 5)
  names := ["push_to_home"]
  holds _ := Maybe O
  calls := []
  quiet := true
  O := O
theorem parting_free {O : X → Prop} {s : St X} : (parting O s).Free := ⟨rfl, rfl⟩

/-- What the partition gives. -/
def Parted (W : World X) (v : Val X) : Prop := ∃ a b c d p e f g, v = .struct "PartitionedFeedItems" [("posts", a), ("ads", b), ("wtf_modules", c), ("prompts", d), ("push_to_home", p),
  ("frames", e), ("feed_survey", f), ("video_carousel", g)] ∧ Fine W a ∧ Fine W b ∧ Fine W c ∧ Fine W d ∧ Maybe W.O p ∧ Fine W e ∧ Fine W f ∧ Fine W g

section
variable {R : Reads X} (H : Honest R) {O : X → Prop} {s : St X}
include H

/-- A clean text in the frame of the partition. -/
theorem part_stays (n : Nat) (e : Rs) (h : clean e = true) (hc : (parting O s).calm e = true) : Stays (parting O s) true (Fine (parting O s)) (eval published R n e) :=
  eval_stays published_tidy H parting_free n true e h fun _ => hc

omit H in
/-- `push_to_home = Some(pth)` -/
theorem keep_push {x : X} (hx : O x) (n : Nat) : Stays (parting O s) true (Fine (parting O s)) (inBlock do
    push [("pth", .load x)]
    eval published R n (.assign (.var "push_to_home") (.call (.path "Some") (.cons (.var "pth") .nil)))) := by
  refine stays_block fun t ht hc => ?_
  cases t with
  | nil => exact ht.elim
  | cons f fs =>
    have hl : fs.length = (parting O s).base := by simpa using hc.1 rfl
    rcases n with _ | _ | _ | n
    · trivial
    · trivial
    · trivial
    obtain ⟨e1, e2, e3⟩ := ht.ground hl
    rw [run_bind, run_push]
    dsimp only
    cases e : find "push_to_home" f.env with
    | none => goes [leave_load, e]; trivial
    | some p =>
      obtain ⟨k, v⟩ := p
      have hp : Maybe O v := find_kept (W := parting O s) rfl e2 e
      obtain ⟨l', i1, i2, i3⟩ := put_kept (W := parting O s) (w := .some (.load x)) rfl (.inr (.inl ⟨x, rfl, hx⟩)) e2 e
      have hk : (f.env.length = k) = False := by have := find_slot e; simp; omega
      have i1 : inEnv k (fun _ => .ok ((), .some (.load x))) f.env = .ok ((), l') := i1
      have done : Post (parting O s) (f :: fs) (Fine (parting O s)) (.ok (.unit : Val X) ({ f with env := ("pth", .load x) :: l' } :: fs)) := by
        refine ⟨by simp, ⟨ht.1, .inl ⟨e1, ⟨.inr ⟨?_, rfl, by simp⟩, i2⟩, fun j hj => e3 j (by simp at hj; omega)⟩⟩, by simp, by simp [depth]; omega, by simp⟩
        rw [i3]; exact e3 _ (Nat.le_refl _)
      rcases hp with rfl | ⟨y, rfl, -⟩ | rfl
      · goes [leave_load, e, hk, i1]; exact done
      · goes [leave_load, e, hk, i1]; exact done
      · goes [leave_load, e, hk, i1]; exact done

omit H in
/-- What the pattern `Item::PushToHome(pth)` takes out is allowed. -/
theorem takes_one {W : World X} {v : Val X} (hv : Fine W v) {e} (he : bindPat (.call (.path "Item::PushToHome") (.cons (.var "pth") .nil)) v = .ok (some e)) : ∃ x, e = [("pth", .load x)] ∧ W.O x := by
  cases v with
  | con k vs =>
    simp only [bindPat] at he
    split at he
    · rename_i hk
      obtain ⟨x, rfl, ox⟩ := (show _ ∧ _ from hv).1 hk.symm
      simp [bindPats, bindPat, isRest] at he
      exact ⟨x, he.symm, ox⟩
    · cases he
  | _ => simp [bindPat] at he
omit H in
theorem takes_push {W : World X} {v : Val X} (hv : Fine W v) {e} (he : bindPat (.call (.path "Some") (.cons (.call (.path "Item::PushToHome") (.cons (.var "pth") .nil)) .nil)) v = .ok (some e)) :
    ∃ x, e = [("pth", .load x)] ∧ W.O x := by
  have inner : ∀ {vs}, Fines W vs → bindPats (.cons (.call (.path "Item::PushToHome") (.cons (.var "pth") .nil)) .nil) vs = .ok (some e) → ∃ x, e = [("pth", .load x)] ∧ W.O x := by
    intro vs h he
    cases vs with
    | nil => simp [bindPats, isRest] at he
    | cons w ws =>
      unfold bindPats at he; rw [ite_eq_right (by simp [isRest])] at he
      dsimp only at he
      split at he
      · rename_i a b ha hb
        obtain ⟨x, rfl, ox⟩ := takes_one (fines_cons.1 h).1 ha
        cases ws <;> simp [bindPats] at hb
        subst hb; cases he; exact ⟨x, rfl, ox⟩
      all_goals cases he
  cases v with
  | some v => rw [bindPat, ite_eq_left rfl] at he; exact inner (by simpa using hv) he
  | con k vs => rw [bindPat] at he; split at he; exact inner (show _ ∧ _ from hv).2 he; cases he
  | _ => simp [bindPat] at he

/-- One round of the loop. -/
theorem part_round (n : Nat) : Stays (parting O s) true (Fine (parting O s)) (eval published R n roundText) := by
  rcases n with _ | _ | n
  · exact stays_fails
  · exact stays_block stays_fails
  have hev := fun c e h hc => eval_stays published_tidy H (parting_free (O := O) (s := s)) n c e h hc
  refine stays_block (Stays.bind (hev true (.field (.var "item") "item") rfl fun _ => rfl) fun v hv => ?_)
  have plain : ∀ {b : Rs}, clean b = true → (parting O s).calm b = true → ∀ e, Bound (parting O s) true e → Stays (parting O s) true (Fine (parting O s)) (inBlock do push e; eval published R n b) :=
    fun h k e he => stays_block ((stays_push he).bind fun _ _ => hev true _ h fun _ => k)
  refine stays_arm hev hv (fun _ => rfl) rfl (fun _ => rfl) (fun e _ => plain rfl rfl e) ?_
  refine stays_arm hev hv (fun _ => rfl) rfl (fun _ => rfl) (fun e _ => plain rfl rfl e) ?_
  refine stays_arm hev hv (fun _ => rfl) rfl (fun _ => rfl) (fun e _ => plain rfl rfl e) ?_
  refine stays_arm hev hv (fun _ => rfl) rfl (fun _ => rfl) (fun e _ => plain rfl rfl e) ?_
  refine stays_arm hev hv (fun _ => rfl) rfl (fun _ => rfl) (fun e he _ => ?_) ?_
  · obtain ⟨x, rfl, ox⟩ := takes_push hv he
    exact keep_push ox n
  refine stays_arm hev hv (fun _ => rfl) rfl (fun _ => rfl) (fun e _ => plain rfl rfl e) ?_
  refine stays_arm hev hv (fun _ => rfl) rfl (fun _ => rfl) (fun e _ => plain rfl rfl e) ?_
  refine stays_arm hev hv (fun _ => rfl) rfl (fun _ => rfl) (fun e _ => plain rfl rfl e) ?_
  refine stays_arm hev hv (fun _ => rfl) rfl (fun _ => rfl) (fun e _ => plain rfl rfl e) ?_
  exact stays_fails

/-- The two last statements: the loop, and the struct of what was put aside. -/
theorem part_end (n : Nat) : Stays (parting O s) true (Parted (parting O s)) (seq (eval published R n) (statements 8 2 (bodyOf Src.partitionFeedItems))) := by
  rcases n with _ | n
  · exact stays_fails.bind (P := fun _ => False) fun _ f => f.elim
  have get := fun x (h : clean (.var x) = true) (k : (parting O s).calm (.var x) = true) => part_stays H (O := O) (s := s) n (.var x) h k
  have loop := stays_for (T := published) (R := R) (p := .var "item") (fun _ => rfl) (get "items" rfl rfl) (part_round H (O := O) (s := s) n)
  refine Stays.bind loop fun _ _ => ?_
  have kept := read_kept (W := parting O s) (R := R) rfl (fun _ h => h) n
  have := stays_struct (T := published) (R := R) (n := "PartitionedFeedItems") <| inits_cons (f := "posts") (get "posts" rfl rfl) <| inits_cons (f := "ads") (get "ads" rfl rfl) <| inits_cons (f := "wtf_modules") (get "wtf_modules" rfl rfl) <|
    inits_cons (f := "prompts") (get "prompts" rfl rfl) <| inits_cons (f := "push_to_home") kept <| inits_cons (f := "frames") (get "frames" rfl rfl) <| inits_cons (f := "feed_survey") (get "feed_survey" rfl rfl) <|
    inits_cons (f := "video_carousel") (get "video_carousel" rfl rfl) inits_nil
  refine Stays.mono this ?_
  rintro _ ⟨t, _, rfl, a, _, rfl, ha, b, _, rfl, hb, c, _, rfl, hc, d, _, rfl, hd, p, _, rfl, hp, e, _, rfl, he, f, _, rfl, hf, g, _, rfl, hg, rfl⟩
  exact ⟨_, _, _, _, _, _, _, _, rfl, ha, hb, hc, hd, hp, he, hf, hg⟩

omit H in
/-- `let mut x = Vec::new();` -/
theorem let_vec (x : String) (f : Frame X) (s : St X) (h : find "Vec::new" f.env = none) (n : Nat) :
    (∃ w, eval published R n (.letS (.bindMut x) .nil (.call (.var "Vec::new") .nil) .nil) (f :: s) = .no w) ∨
      eval published R n (.letS (.bindMut x) .nil (.call (.var "Vec::new") .nil) .nil) (f :: s) = .ok .unit ({ f with env := (x, .list []) :: f.env } :: s) := by
  rcases n with _ | _ | n
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · right; goes [h, libraryFunction, show ∀ file, published.function file "Vec::new" = none from fun _ => rfl]
omit H in
/-- `let mut x = None;` -/
theorem let_none (x : String) (f : Frame X) (s : St X) (n : Nat) :
    (∃ w, eval published R n (.letS (.bindMut x) .nil (.path "None") .nil) (f :: s) = .no w) ∨
      eval published R n (.letS (.bindMut x) .nil (.path "None") .nil) (f :: s) = .ok .unit ({ f with env := (x, .none) :: f.env } :: s) := by
  rcases n with _ | _ | n
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · right; goes [nameOf]

/-- **The partition keeps only a push item that came in**, for any items and any fuel. -/
theorem partition_gives (n : Nat) {type file : String} (ht : type ≠ pin) {v : Val X} (hv : Fine (parting O s) v) :
    (∃ w, runText (eval published R n) type file Src.partitionFeedItems [v] s = .no w) ∨ ∃ p, runText (eval published R n) type file Src.partitionFeedItems [v] s = .ok p s ∧ Parted (parting O s) p := by
  refine frame_ends ?_
  rcases n with _ | n
  · trivial
  refine block_ends ?_
  have no : ∀ w, Ends (Parted (parting O s)) s (.no w) := fun _ => trivial
  refine seq_known no (let_vec "posts" _ _ rfl n) (by simp) ?_
  refine seq_known no (let_vec "ads" _ _ rfl n) (by simp) ?_
  refine seq_known no (let_vec "wtf_modules" _ _ rfl n) (by simp) ?_
  refine seq_known no (let_vec "prompts" _ _ rfl n) (by simp) ?_
  refine seq_known no (let_none "push_to_home" _ _ n) (by simp) ?_
  refine seq_known no (let_vec "frames" _ _ rfl n) (by simp) ?_
  refine seq_known no (let_none "feed_survey" _ _ n) (by simp) ?_
  refine seq_known no (let_none "video_carousel" _ _ n) (by simp) ?_
  have start : Frames (parting O s) (⟨[("video_carousel", .none), ("feed_survey", .none), ("frames", .list []), ("push_to_home", .none), ("prompts", .list []), ("wtf_modules", .list []), ("ads", .list []), ("posts", .list []), ("items", v)],
      type, file⟩ :: s) := by
    refine ⟨ht, .inl ⟨rfl, ?_, fun j hj => by simp [parting] at hj ⊢; omega⟩⟩
    simp [GroundEnv, parting, World.taken, Maybe] at hv ⊢; exact hv
  exact (part_end H (O := O) (s := s) n _ start (by simp [parting, World.base])).ends (by simp [parting, World.base]) (fun _ h => h) (by simp [parting])

end
end PushProof
