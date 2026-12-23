import PushProof.Pin

/-!
**`BlenderSelector::select` for any request and any fuel.** Between the partition and the pin, the ads blender and three insertions run. None of them can reach `push_to_home`: that variable is kept.
-/
namespace PushProof
open BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type}

/-- Fine wherever it is read: no pointer and no closure in it. -/
def Plain (O : X → Prop) (v : Val X) : Prop := ∀ W : World X, W.O = O → Fine W v

/-- The frame of `select` until the partition. -/
def before (O : X → Prop) (s : St X) : World X where
  below := s
  kept _ := False
  names := []
  holds _ _ := True
  calls := ["select_ads_only"]
  quiet := false
  O := O
/-- The frame of `select` after it. `push_to_home` is the eighth variable. -/
def after (O : X → Prop) (s : St X) : World X where
  below := s
  kept := (· = 7)
  names := ["push_to_home"]
  holds _ := Maybe O
  calls := ["drop_carousel_if_who_to_follow_present", "UserAdLoad::for_request", "Vec::new", "insert_prompts", "insert_who_to_follow", "insert_video_carousel", "pin_push_to_home", "insert_frames",
    "insert_feed_survey", "build_non_selected"]
  quiet := false
  O := O
theorem before_free {O : X → Prop} {s : St X} : (before O s).Free := ⟨rfl, rfl⟩
theorem after_free {O : X → Prop} {s : St X} : (after O s).Free := ⟨rfl, rfl⟩

section
variable {R : Reads X} (H : Honest R) {O : X → Prop} {s : St X}
include H

/-- `pin_push_to_home(&mut blended, push_to_home);` -/
theorem pin_statement (n : Nat) : Stays (after O s) true (Fine (after O s)) (eval published R n (.semi (.call (.var "pin_push_to_home") (.cons (.addrMut (.var "blended")) (.cons (.var "push_to_home") .nil))))) := by
  rcases n with _ | _ | n
  · exact stays_fails
  · exact stays_fails
  refine Stays.bind (P := Fine (after O s)) ?_ fun _ _ => stays_pure (by simp)
  have hev := fun c e h hc => eval_stays published_tidy H (after_free (O := O) (s := s)) n c e h hc
  refine (stays_callee (W := after O s) (x := "pin_push_to_home") rfl).bind ?_
  rintro _ rfl
  have a1 : Stays (after O s) true (fun v => ∃ r, v = .ref r ∧ (after O s).may r) (eval published R n (.addrMut (.var "blended"))) := by
    rcases n with _ | n
    · exact stays_fails
    · exact (stays_pointer after_free (fun c e h hc => eval_stays published_tidy H (after_free (O := O) (s := s)) n c e h hc) (e := .var "blended") rfl fun _ => rfl).bind fun r hr => stays_pure ⟨r, rfl, hr⟩
  refine (args_cons a1 (args_cons (read_kept (W := after O s) (R := R) rfl (fun _ h => h) n) args_nil)).bind ?_
  rintro _ ⟨_, _, rfl, ⟨r, rfl, hr⟩, p, _, rfl, hp, rfl⟩
  refine stays_here.bind fun a ha => ?_
  have hn : named a.1 "pin_push_to_home" = "pin_push_to_home" := by simp [named]
  dsimp only
  rw [hn]
  exact pin_stays n (by simp [typeIn]) hr hp

/-- What follows the partition. -/
theorem select_end (n : Nat) : Stays (after O s) true (Fine (after O s)) (seq (eval published R n) (statements 2 19 (bodyOf Src.select))) := by
  have plain : ∀ e, clean e = true → (after O s).calm e = true → Stays (after O s) true (Fine (after O s)) (eval published R n e) := fun e h k => eval_stays published_tidy H after_free n true e h fun _ => k
  simp only [bodyOf, Src.select, statements]
  iterate 12 refine seq_cons (plain _ rfl rfl) ?_ (by simp)
  refine seq_cons (pin_statement H n) ?_ (by simp)
  iterate 5 refine seq_cons (plain _ rfl rfl) ?_ (by simp)
  exact plain _ rfl rfl

omit H in
/-- `query.is_ads_only_timeline()` changes nothing. -/
theorem asks_ads_only (n : Nat) (me v : Val X) (q : Query X) (s : St X) :
    let st : St X := ⟨[("self", me), ("query", .query q), ("candidates", v)], "BlenderSelector", "selector"⟩ :: s
    (∃ w, eval published R n (.mcall (.var "query") "is_ads_only_timeline" .nil .nil) st = .no w) ∨ ∃ b, eval published R n (.mcall (.var "query") "is_ads_only_timeline" .nil .nil) st = .ok b st := by
  intro st
  rcases n with _ | _ | n
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · right
    exact ⟨(R.method "is_ads_only_timeline" (.query q) []).borrow, by blends [st, leave_query, show published.method "" "is_ads_only_timeline" = none from rfl, show outsideMethod "is_ads_only_timeline" = true from by decide]⟩

/-- The first statement returns, or it leaves everything as it was. -/
theorem select_first (n : Nat) {me v : Val X} (hm : Plain O me) (hv : Plain O v) (q : Query X) :
    let st : St X := ⟨[("self", me), ("query", .query q), ("candidates", v)], "BlenderSelector", "selector"⟩ :: s
    match eval published R n (.ite (.mcall (.var "query") "is_ads_only_timeline" .nil .nil) (.blk (.cons (.semi (.ret (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)))) .nil)) (.tup .nil)) st with
    | .ok _ t => t = st | .ret v t => Fine (before O s) v ∧ t.tail = s | _ => True := by
  intro st
  have hst : Frames (before O s) st := ⟨by simp, .inl ⟨rfl, ⟨.inr ⟨id, rfl, hm _ rfl⟩, .inr ⟨id, rfl, by simp⟩, .inr ⟨id, rfl, hv _ rfl⟩, trivial⟩, fun _ _ => id⟩⟩
  have tl : ∀ (n : Nat) (u : St X), (trim n u).tail = u.tail := fun n u => by cases u <;> rfl
  rcases n with _ | n
  · trivial
  rw [run_eval, run_if, run_block, run_bind]
  rcases asks_ads_only (R := R) n me v q s with ⟨w, e⟩ | ⟨b, e⟩
  · rw [show eval published R n _ st = _ from e]; trivial
  rw [show eval published R n _ st = _ from e]
  dsimp only
  rw [run_bind]
  cases b with
  | bool b =>
    rw [run_truth]; dsimp only
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rcases n with _ | n
      · trivial
      · exact trim_same ⟨[("self", me), ("query", .query q), ("candidates", v)], "BlenderSelector", "selector"⟩ s
    | true =>
      simp only [ite_true]
      rcases n with _ | _ | _ | n
      · trivial
      · trivial
      · trivial
      have body : eval published R (n+3) (.blk (.cons (.semi (.ret (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)))) .nil)) st =
        inBlock (do let _ ← (do let v ← eval published R n (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)); early v : M X (Val X)); pure .unit : M X (Val X)) st := rfl
      rw [show eval published R (n+1+1+1) _ _ = _ from body, run_block, run_bind, run_bind]
      have h := eval_stays (W := before O s) published_tidy H before_free n true (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)) rfl (fun _ => rfl) st hst (by simp [st, before, World.base])
      have h := h.ends (Q := Fine (before O s)) (by simp [st, before, World.base]) (fun _ h => h) (fun _ _ h => h)
      revert h
      cases eval published R n (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)) st with
      | ok v t => exact fun h => ⟨h.1, by rw [tl, tl]; exact h.2⟩
      | ret v t => exact fun h => ⟨h.1, by rw [tl, tl]; exact h.2⟩
      | _ => exact fun _ => trivial
  | _ => trivial

/-- The pattern that takes the partition apart. -/
abbrev partsText : Rs := match statements 1 1 (bodyOf Src.select) with | .cons (.letS p _ _ _) _ => p | _ => .nil

/-- The second statement. -/
theorem select_second (n : Nat) {me v : Val X} (hm : Plain O me) (hv : Plain O v) (q : Query X) :
    let st : St X := ⟨[("self", me), ("query", .query q), ("candidates", v)], "BlenderSelector", "selector"⟩ :: s
    (∃ w, eval published R n (.letS partsText .nil (.call (.var "partition_feed_items") (.cons (.var "candidates") .nil)) .nil) st = .no w) ∨
    ∃ t, eval published R n (.letS partsText .nil (.call (.var "partition_feed_items") (.cons (.var "candidates") .nil)) .nil) st = .ok .unit t ∧ Frames (after O s) t ∧ t.length = s.length + 1 := by
  intro st
  rcases n with _ | _ | _ | n
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  let st' : St X := ⟨[("self", me), ("query", .query q), ("candidates", leave v)], "BlenderSelector", "selector"⟩ :: s
  have hl : Fine (after O s) (leave v) := by unfold leave; split; simp; exact hv _ rfl
  have call : eval published R (n+2) (.call (.var "partition_feed_items") (.cons (.var "candidates") .nil)) st = runText (eval published R (n+1)) "" "selector" Src.partitionFeedItems [v] st' := by
    have : published.function "selector" "partition_feed_items" = some ("selector", Src.partitionFeedItems) := rfl
    goes [st, this]
    simp only [st', runText, Src.partitionFeedItems, params, Option.map]
  have whole : eval published R (n+3) (.letS partsText .nil (.call (.var "partition_feed_items") (.cons (.var "candidates") .nil)) .nil) st =
      (match runText (eval published R (n+1)) "" "selector" Src.partitionFeedItems [v] st' with
      | .ok p t => (do
        match ← lift (bindPat partsText p) with
        | .some b => do push b; pure .unit
        | .none => do let _ ← eval published R (n+2) .nil; stuck : M X (Val X)) t
      | .ret v t => .ret v t | .brk t => .brk t | .cont t => .cont t | .no w => .no w) := by
    rw [run_eval, run_let, ite_eq_right (by simp), run_bind, call]
    cases runText (eval published R (n+1)) "" "selector" Src.partitionFeedItems [v] st' <;> rfl
  rw [whole]
  rcases partition_gives H (O := O) (s := st') (n+1) (type := "") (file := "selector") (by simp) (hv _ rfl) with ⟨w, he⟩ | ⟨p, he, hp⟩ <;> rw [he]
  · exact .inl ⟨w, rfl⟩
  obtain ⟨a, b, c, d, p, e, f, g, rfl, ha, hb, hc, hd, hp, he, hf, hg⟩ := hp
  right
  have low : (after O s).base < (parting O st').base := by simp [after, parting, World.base, st']
  have lift' : ∀ {v}, Fine (parting O st') v → Fine (after O s) v := fun h => fine_lift low (fun _ h => h) h
  refine ⟨⟨[("video_carousel", g), ("feed_survey", f), ("frames", e), ("push_to_home", p), ("prompts", d), ("wtf_modules", c), ("ads", b), ("posts", a), ("self", me), ("query", .query q), ("candidates", leave v)],
    "BlenderSelector", "selector"⟩ :: s, ?_, ⟨by simp, .inl ⟨rfl, ?_, fun j hj => by simp [after] at hj ⊢; omega⟩⟩, by simp⟩
  · simp only [partsText, statements, bodyOf, Src.select]
    simp [run_bind, run_lift, bindPat, bindFields, run_push, st', run_pure]
  · have hm := hm (after O s) rfl
    have := lift' ha; have := lift' hb; have := lift' hc; have := lift' hd; have := lift' he; have := lift' hf; have := lift' hg
    have hp : Maybe O p := hp
    refine ⟨.inr ⟨?_, rfl, by assumption⟩, .inr ⟨?_, rfl, by assumption⟩, .inr ⟨?_, rfl, by assumption⟩, .inl ⟨rfl, rfl, rfl, hp⟩, .inr ⟨?_, rfl, by assumption⟩, .inr ⟨?_, rfl, by assumption⟩, .inr ⟨?_, rfl, by assumption⟩,
      .inr ⟨?_, rfl, by assumption⟩, .inr ⟨?_, rfl, hm⟩, .inr ⟨?_, rfl, by simp⟩, .inr ⟨?_, rfl, hl⟩, trivial⟩ <;> simp [after]

/-- **Every push item in what `select` gives has a payload that it was given**, for any request, any items and any fuel. -/
theorem select_gives (n : Nat) {me v : Val X} (hm : Plain O me) (hv : Plain O v) (q : Query X) :
    (∃ w, runText (eval published R n) "BlenderSelector" "selector" Src.select [me, .query q, v] s = .no w) ∨
    ∃ r, runText (eval published R n) "BlenderSelector" "selector" Src.select [me, .query q, v] s = .ok r s ∧ ∃ W : World X, W.below = s ∧ W.O = O ∧ Fine W r := by
  show (∃ w, inFrame ⟨[("self", me), ("query", .query q), ("candidates", v)], "BlenderSelector", "selector"⟩ (eval published R n (.blk (bodyOf Src.select))) s = _) ∨ _
  refine frame_ends ?_
  rcases n with _ | n
  · trivial
  refine block_ends ?_
  have h0 := select_first H (s := s) n hm hv q
  have h1 := select_second H (s := s) n hm hv q
  dsimp only at h0 h1
  show Ends _ s (seq (eval published R n) (.cons (.ite (.mcall (.var "query") "is_ads_only_timeline" .nil .nil) (.blk (.cons (.semi (.ret (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)))) .nil)) (.tup .nil))
    (.cons (.letS partsText .nil (.call (.var "partition_feed_items") (.cons (.var "candidates") .nil)) .nil) (statements 2 19 (bodyOf Src.select)))) _)
  rw [run_seq, run_bind]
  revert h0
  cases eval published R n (.ite (.mcall (.var "query") "is_ads_only_timeline" .nil .nil) (.blk (.cons (.semi (.ret (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)))) .nil)) (.tup .nil))
      (⟨[("self", me), ("query", .query q), ("candidates", v)], "BlenderSelector", "selector"⟩ :: s) with
  | ok a t =>
    rintro rfl
    rcases h1 with ⟨w, e⟩ | ⟨t, e, ht, len⟩
    · dsimp only; rw [seq_no e]; trivial
    · refine seq_known (Φ := Ends _ s) (fun _ => trivial) (.inr e) (by simp [statements, bodyOf, Src.select]) ?_
      exact (select_end H (O := O) (s := s) n t ht (by simp [after, World.base, len])).ends (by simp [after, World.base, len]) (fun _ h => ⟨after O s, rfl, rfl, h⟩) (fun _ _ h => ⟨after O s, rfl, rfl, h⟩)
  | ret r t => exact fun h => ⟨⟨before O s, rfl, rfl, h.1⟩, h.2⟩
  | _ => exact fun _ => trivial

end
end PushProof
