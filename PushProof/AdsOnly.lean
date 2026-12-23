import PushProof.Origin

/-!
**A timeline with ads only has no push item**, also when one came in. `select_ads_only` puts aside the ads and counts the posts, and it drops all else.
-/
namespace PushProof
open BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type}

/-- The body of the loop in `select_ads_only`. -/
def adsRound : Rs := match Src.selectAdsOnly with
  | .fn _ _ _ (.blk (.cons _ (.cons _ (.cons (.forE _ _ b) _)))) => b
  | _ => .nil

/-- The variables of `select_ads_only`. -/
abbrev adsEnv (ads : List (Val X)) (d : Int) (v : Val X) : List (String × Val X) := [("ads", .list ads), ("dropped_posts", .int d false), ("candidates", v)]

variable {R : Reads X}

theorem small_or (n : Int) : (∃ w, (small n false : Res (Val X)) = .error w) ∨ (small n false : Res (Val X)) = .ok (.int n false) := by
  unfold small; rw [ite_eq_right (by simp)]; split
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl

/-- `dropped_posts += 1` -/
theorem run_count (n : Nat) (ads : List (Val X)) (d : Int) (v w : Val X) (s : St X) :
    step published R (eval published R (n+1)) (.opAssign "+" (.var "dropped_posts") (.int 1 "")) (⟨("candidate", w) :: adsEnv ads d v, "", "selector"⟩ :: s) =
      match (small (d + 1) false : Res (Val X)) with | .ok u => .ok .unit (⟨("candidate", w) :: ("ads", .list ads) :: ("dropped_posts", u) :: ("candidates", v) :: [], "", "selector"⟩ :: s) | .error w => .no w := by
  show (do let w ← eval published R (n+1) (.int 1 ""); let r ← place (eval published R (n+1)) (.var "dropped_posts"); let v ← lookAt r; let u ← lift (binary R "+" v w); putAt r u; pure .unit : M X (Val X)) _ = _
  runs [binary, isOrder, Bool.false_or]
  cases h : (small (d + 1) false : Res (Val X)) <;> runs [h]

/-- One round gives nothing, or it puts an ad aside, or it counts a post, or it does nothing. -/
theorem ads_round (i : FeedItem X) (s : St X) (n : Nat) (xs : List X) (d : Int) (v : Val X) :
    (∃ w, inBlock (do bindTo (.var "candidate") (itemV R i); let _ ← eval published R n adsRound; pure ()) (⟨adsEnv (xs.map .load) d v, "", "selector"⟩ :: s) = .no w) ∨
    ∃ (ys : List X) (e : Int), inBlock (do bindTo (.var "candidate") (itemV R i); let _ ← eval published R n adsRound; pure ()) (⟨adsEnv (xs.map .load) d v, "", "selector"⟩ :: s) =
      .ok () (⟨adsEnv (ys.map .load) e v, "", "selector"⟩ :: s) := by
  obtain ⟨p, i⟩ := i
  cases i with
  | post q =>
    rcases n with _ | _ | _ | _ | n
    iterate 4 exact .inl ⟨_, rfl⟩
    simp only [adsRound, Src.selectAdsOnly, itemV]
    rcases small_or (X := X) (d+1) with ⟨w, h⟩ | h
    · refine .inl ⟨w, ?_⟩
      runs [↓run_field, ↓run_arm, ↓through_struct, fieldOf, anyField, borrowFields, ↓run_count, h]
    · refine .inr ⟨xs, d+1, ?_⟩
      runs [↓run_field, ↓run_arm, ↓through_struct, fieldOf, anyField, borrowFields, ↓run_count, h]
  | frame q =>
    rcases n with _ | _ | _ | _ | n
    iterate 4 first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨xs, d, rfl⟩
    right; refine ⟨xs, d, ?_⟩
    simp only [adsRound, Src.selectAdsOnly, itemV]
    runs [↓run_field, ↓run_arm, ↓through_struct, fieldOf, anyField, borrowFields]
  | unset =>
    rcases n with _ | _ | _ | _ | n
    iterate 4 first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨xs, d, rfl⟩
    right; refine ⟨xs, d, ?_⟩
    simp only [adsRound, Src.selectAdsOnly, itemV]
    runs [↓run_field, ↓run_arm, ↓through_struct, fieldOf, anyField, borrowFields]
  | other x =>
    simp only [itemV]
    generalize R.kind x = k
    by_cases ad : k = "Item::Ad"
    · subst ad
      rcases n with _ | _ | _ | _ | n
      iterate 4 first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨xs ++ [x], d, by simp; rfl⟩
      right; refine ⟨xs ++ [x], d, ?_⟩
      simp only [adsRound, Src.selectAdsOnly]
      runs [↓run_field, ↓run_arm, ↓through_struct, fieldOf, anyField, borrowFields, List.map_append]
    · have ad' : ("Item::Ad" = k) = False := by simp [Ne.symm ad]
      by_cases post : k = "Item::Post"
      · subst post
        rcases n with _ | _ | _ | _ | n
        iterate 4 exact .inl ⟨_, rfl⟩
        simp only [adsRound, Src.selectAdsOnly]
        rcases small_or (X := X) (d+1) with ⟨w, h⟩ | h
        · refine .inl ⟨w, ?_⟩
          runs [↓run_field, ↓run_arm, ↓through_struct, fieldOf, anyField, borrowFields, ↓run_count, h]
        · refine .inr ⟨xs, d+1, ?_⟩
          runs [↓run_field, ↓run_arm, ↓through_struct, fieldOf, anyField, borrowFields, ↓run_count, h]
      · have post' : ("Item::Post" = k) = False := by simp [Ne.symm post]
        rcases n with _ | _ | _ | _ | n
        iterate 4 exact .inl ⟨_, rfl⟩
        right; refine ⟨xs, d, ?_⟩
        simp only [adsRound, Src.selectAdsOnly]
        runs [↓run_field, ↓run_arm, ↓through_struct, fieldOf, anyField, borrowFields, ad', post', ad, post]

/-- The loop. -/
theorem ads_loop (s : St X) (n : Nat) (v : Val X) (cs : List (FeedItem X)) (xs : List X) (d : Int) :
    (∃ w, loop (fun w => do bindTo (.var "candidate") w; let _ ← eval published R n adsRound; pure ()) (cs.map (itemV R)) (⟨adsEnv (xs.map .load) d v, "", "selector"⟩ :: s) = .no w) ∨
    ∃ (ys : List X) (e : Int), loop (fun w => do bindTo (.var "candidate") w; let _ ← eval published R n adsRound; pure ()) (cs.map (itemV R)) (⟨adsEnv (xs.map .load) d v, "", "selector"⟩ :: s) =
      .ok .unit (⟨adsEnv (ys.map .load) e v, "", "selector"⟩ :: s) := by
  induction cs generalizing xs d with
  | nil => exact .inr ⟨xs, d, rfl⟩
  | cons i cs ih =>
    simp only [List.map_cons, loop]
    rcases ads_round (R := R) i s n xs d v with ⟨w, e⟩ | ⟨ys, e, h⟩
    · rw [e]; exact .inl ⟨w, rfl⟩
    · rw [h]; exact ih ys e

/-- The frame of `select_ads_only` after the loop. Nothing reads `candidates` there, so it may have push items. No new one is allowed. -/
def adsWorld (s : St X) : World X where
  below := s
  kept := (· = 0)
  names := ["candidates"]
  holds _ _ := True
  calls := ["build_non_selected", "Vec::new"]
  quiet := false
  O _ := False
theorem ads_free {s : St X} : (adsWorld s).Free := ⟨rfl, rfl⟩

/-- **`select_ads_only` gives no push item**, whatever came in. -/
theorem ads_only_gives (H : Honest R) (n : Nat) (cs : List (FeedItem X)) (s : St X) :
    (∃ w, runText (eval published R n) "" "selector" Src.selectAdsOnly [.list (cs.map (itemV R))] s = .no w) ∨
    ∃ r, runText (eval published R n) "" "selector" Src.selectAdsOnly [.list (cs.map (itemV R))] s = .ok r s ∧ Fine (adsWorld s) r := by
  refine frame_ends ?_
  rcases n with _ | n
  · trivial
  refine block_ends ?_
  have no : ∀ w, Ends (Fine (adsWorld s)) s (.no w) := fun _ => trivial
  have zero : let f : Frame X := ⟨[("candidates", .list (cs.map (itemV R)))], "", "selector"⟩
      (∃ w, eval published R n (.letS (.bindMut "dropped_posts") .nil (.int 0 "") .nil) (f :: s) = .no w) ∨
      eval published R n (.letS (.bindMut "dropped_posts") .nil (.int 0 "") .nil) (f :: s) = .ok .unit ({ f with env := ("dropped_posts", .int 0 false) :: f.env } :: s) := by
    rcases n with _ | _ | n
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · right; runs [adsRound]
  show Ends _ s (seq (eval published R n) (.cons (.letS (.bindMut "dropped_posts") .nil (.int 0 "") .nil) (.cons (.letS (.bindMut "ads") .nil (.call (.var "Vec::new") .nil) .nil)
    (.cons (.forE (.var "candidate") (.var "candidates") adsRound) (statements 3 2 (bodyOf Src.selectAdsOnly))))) _)
  refine seq_known no zero (by simp) ?_
  refine seq_known no (let_vec "ads" _ _ rfl n) (by simp) ?_
  have looped : (∃ w, eval published R n (.forE (.var "candidate") (.var "candidates") adsRound) (⟨adsEnv [] 0 (.list (cs.map (itemV R))), "", "selector"⟩ :: s) = .no w) ∨
      ∃ (ys : List X) (e : Int), eval published R n (.forE (.var "candidate") (.var "candidates") adsRound) (⟨adsEnv [] 0 (.list (cs.map (itemV R))), "", "selector"⟩ :: s) =
        .ok .unit (⟨adsEnv (ys.map .load) e (leave (.list (cs.map (itemV R)))), "", "selector"⟩ :: s) := by
    rcases n with _ | _ | n
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    have : eval published R (n+1+1) (.forE (.var "candidate") (.var "candidates") adsRound) (⟨adsEnv [] 0 (.list (cs.map (itemV R))), "", "selector"⟩ :: s) =
        loop (fun w => do bindTo (.var "candidate") w; let _ ← eval published R (n+1) adsRound; pure ()) (cs.map (itemV R)) (⟨adsEnv [] 0 (leave (.list (cs.map (itemV R)))), "", "selector"⟩ :: s) := by
      goes [adsEnv]
    rw [this]
    exact ads_loop s (n+1) _ cs [] 0
  rcases looped with ⟨w, e⟩ | ⟨ys, d, e⟩
  · rw [seq_no e]; trivial
  refine seq_known no (.inr e) (by simp [statements, bodyOf, Src.selectAdsOnly]) ?_
  have loads : Fines (adsWorld s) (ys.map .load) := fines_map fun _ _ => by simp
  have start : Frames (adsWorld s) (⟨adsEnv (ys.map .load) d (leave (.list (cs.map (itemV R)))), "", "selector"⟩ :: s) :=
    ⟨by simp, .inl ⟨rfl, ⟨.inr ⟨by simp [adsWorld], rfl, by simpa using loads⟩, .inr ⟨by simp [adsWorld], rfl, by simp⟩, .inl ⟨rfl, rfl, rfl, trivial⟩, trivial⟩, fun j hj => by simp [adsWorld] at hj ⊢; omega⟩⟩
  exact (stays_seq (fun c e h k => eval_stays (W := adsWorld s) published_tidy H ads_free n c e h k) (c := true) (e := statements 3 2 (bodyOf Src.selectAdsOnly)) rfl (fun _ => rfl) _ start
    (by simp [adsWorld, World.base])).ends (by simp [adsWorld, World.base]) (fun _ h => h) (fun _ _ h => h)

/-- **`select` for a timeline with ads only.** -/
theorem select_ads (H : Honest R) (n : Nat) (me : Val X) {q : Query X} (yes : R.method "is_ads_only_timeline" (.query q) [] = .bool true) (cs : List (FeedItem X)) (s : St X) :
    (∃ w, runText (eval published R n) "BlenderSelector" "selector" Src.select [me, .query q, .list (cs.map (itemV R))] s = .no w) ∨
    ∃ r, runText (eval published R n) "BlenderSelector" "selector" Src.select [me, .query q, .list (cs.map (itemV R))] s = .ok r s ∧ ∃ t : St X, t.length = s.length + 1 ∧ Fine (adsWorld t) r := by
  show (∃ w, inFrame ⟨[("self", me), ("query", .query q), ("candidates", .list (cs.map (itemV R)))], "BlenderSelector", "selector"⟩ (eval published R n (.blk (bodyOf Src.select))) s = _) ∨ _
  refine frame_ends ?_
  rcases n with _ | n
  · trivial
  refine block_ends ?_
  let st (v : Val X) : St X := ⟨[("self", me), ("query", .query q), ("candidates", v)], "BlenderSelector", "selector"⟩ :: s
  let v : Val X := .list (cs.map (itemV R))
  show Ends _ s (seq (eval published R n) (.cons (.ite (.mcall (.var "query") "is_ads_only_timeline" .nil .nil) (.blk (.cons (.semi (.ret (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)))) .nil)) (.tup .nil))
    (.cons (.letS partsText .nil (.call (.var "partition_feed_items") (.cons (.var "candidates") .nil)) .nil) (statements 2 19 (bodyOf Src.select)))) (st v))
  have first : (∃ w, eval published R n (.ite (.mcall (.var "query") "is_ads_only_timeline" .nil .nil) (.blk (.cons (.semi (.ret (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)))) .nil)) (.tup .nil)) (st v) = .no w) ∨
      ∃ r t, eval published R n (.ite (.mcall (.var "query") "is_ads_only_timeline" .nil .nil) (.blk (.cons (.semi (.ret (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)))) .nil)) (.tup .nil)) (st v) = .ret r t ∧
        t.tail = s ∧ ∃ t : St X, t.length = s.length + 1 ∧ Fine (adsWorld t) r := by
    rcases n with _ | _ | _ | n
    iterate 3 exact .inl ⟨_, rfl⟩
    have asks : eval published R (n+2) (.mcall (.var "query") "is_ads_only_timeline" .nil .nil) (st v) = .ok (.bool true) (st v) := by
      blends [st, v, leave_query, yes, show published.method "" "is_ads_only_timeline" = none from rfl, show outsideMethod "is_ads_only_timeline" = true from by decide]
    rw [run_eval, run_if, run_block, run_bind, asks]
    dsimp only
    rw [run_bind, run_truth]
    simp only [ite_true]
    rcases n with _ | _ | _ | n
    iterate 3 exact .inl ⟨_, rfl⟩
    have call : eval published R (n+2) (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)) (st v) = runText (eval published R (n+1)) "" "selector" Src.selectAdsOnly [v] (st (leave v)) := by
      have : published.function "selector" "select_ads_only" = some ("selector", Src.selectAdsOnly) := rfl
      goes [st, v, this]
    have body : eval published R (n+3+2) (.blk (.cons (.semi (.ret (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)))) .nil)) (st v) =
      inBlock (do let _ ← (do let v ← eval published R (n+2) (.call (.var "select_ads_only") (.cons (.var "candidates") .nil)); early v : M X (Val X)); pure .unit : M X (Val X)) (st v) := rfl
    rw [show eval published R (n+1+1+1+2) _ _ = _ from body, run_block, run_bind, run_bind, call]
    rcases ads_only_gives H (n+1) cs (st (leave v)) with ⟨w, e⟩ | ⟨r, e, h⟩
    · rw [e]; exact .inl ⟨w, rfl⟩
    · rw [e]; exact .inr ⟨r, _, rfl, rfl, _, rfl, h⟩
  rw [run_seq, run_bind]
  rcases first with ⟨w, e⟩ | ⟨r, t, e, ht, h⟩ <;> rw [e]
  · trivial
  · exact ⟨h, ht⟩

/-- **No push item in the feed of a timeline with ads only**, for any items, also when a push item came in. This is about the evaluator's own value, as `value_origin`. -/
theorem value_ads_only (H : Honest R) {n : Nat} {q : Query X} (yes : R.method "is_ads_only_timeline" (.query q) [] = .bool true) {cs : List (FeedItem X)} {v : Val X}
    (h : result (runM published R n q cs) = .ok v) : pushArgs v = [] := by
  have hf : Fine (running fun _ => False) v := run_from H h fun n k => by
    rcases n with _ | _ | _ | n
    iterate 3 exact .inl ⟨_, rfl⟩
    have called : ∀ ev e as v s, callText (X := X) ev e as v "selector" Src.select s = (do let vs ← args ev as; runText ev (typeOf v) "selector" Src.select (v :: vs) : M X (Val X)) s := fun _ _ _ _ _ => rfl
    have g := select_ads H (n+1) selfV yes cs [⟨[("input_count", nat k), ("stats", .tag "telemetry"), ("self", selfV), ("query", .query q), ("candidates", leave (.list (cs.map (itemV R)))), ("stage", .tag "PipelineStage::Selector")], "BlenderSelector", "selector"⟩]
    simp only [runText', statements, bodyOf, Src.selectorRun]
    blends [callEnv, ↓called, leave_query, borrowFields, anyField, leave_free, show published.method "BlenderSelector" "select" = some ("selector", Src.select) from rfl]
    rcases g with ⟨w, e⟩ | ⟨r, e, t, ht, h⟩ <;> rw [e]
    · exact .inl ⟨w, rfl⟩
    · exact .inr ⟨r, fine_lift (by simp [running, adsWorld, World.base, ht]) (fun _ f => False.elim f) h, rfl⟩
  cases e : pushArgs v with
  | nil => rfl
  | cons as r => obtain ⟨_, -, f⟩ := fine_args hf (as := as) (by rw [e]; simp); exact f.elim

theorem no_push_in_ads_only (H : Honest R) {n : Nat} {q : Query X} (yes : R.method "is_ads_only_timeline" (.query q) [] = .bool true) {cs : List (FeedItem X)} {r : Selected X}
    (h : runSelector published R n q cs = .ok r) : ∀ i ∈ r.items, ∀ x, i.item = .other x → R.kind x ≠ "Item::PushToHome" := by
  intro i m x hx hk
  unfold runSelector at h
  split at h
  · rename_i v hv
    split at h
    · rename_i s hs; cases h
      have := selected_args hs m hx hk
      rw [value_ads_only H yes hv] at this
      cases this
    · cases h
  · cases h

end PushProof
