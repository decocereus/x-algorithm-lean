import AttachProof.Laws

/-! The helpers of the two scorers: running each parsed text gives its definition in `Model.lean`. -/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc setAssoc)
open OutcomeProof (M Fn Past Event Reply Env Flow Out go next within need stuck call metric optV u64 usz okV errV fieldOf setField mapF client result respV)
set_option linter.unusedSimpArgs false
variable {F α β : Type} (A : Services F)

theorem reuses_run (q : Query F) : reusesFn A [q.enc] = pure (.bool q.req.reuses) := by
  unfold reusesFn OutcomeProof.Src.reuses
  runs []
  cases h : q.req.hasCached <;> runs [h, OutcomeProof.Req.reuses]

theorem original_run (p : Post F) : originalFn A [p.enc] = pure (u64 p.original) := by
  unfold originalFn Src.originalId Post.original
  runs []
  cases h : p.post.retweeted_tweet_id <;> runs [h]

theorem video_run (p : Post F) : videoFn A [p.enc] = pure (.bool p.video) := by
  unfold videoFn Src.carouselVideo Post.video
  runs []
  rcases h : p.hasVideo with _ | _ | _ <;> rcases m : p.media with _ | n <;> cases r : p.post.in_reply_to_tweet_id <;>
    runs [h, m, r, binary, Bridge.valEq] <;> try (by_cases c : n ≤ 1 <;> runs [c])

theorem phoenix_on (d : Val F) (q : Query F) : phoenixOnFn A [d, q.enc] = pure (.bool (phoenixOn A q)) := by
  unfold phoenixOnFn Src.phoenixEnable phoenixOn
  runs [reuses_run]
  cases h : q.req.reuses <;> cases e : q.decider <;> runs [h, e]

theorem wanted_run {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) : wantedFn A [q.enc] =
    pure (.bool (q.kind == "RequestType::ForYou" && k.carousel && !q.hidden && !q.bottom)) := by
  unfold wantedFn Src.carouselWanted
  runs [binary, Bridge.valEq, r.carousel]
  by_cases h : q.kind = "RequestType::ForYou" <;> cases a : k.carousel <;> cases b : q.hidden <;> runs [h, a, b, beq_false_of_ne]

theorem needs_run (a b : F) : needsFn A [.struct "CarouselScoring" [("immersive_vqv_weight", .flt a), ("open_times_immersive_dwell_weight", .flt b)]] =
    pure (.bool (!A.core.cold.fm.eq a (A.core.cold.fm.lit 0 1) || !A.core.cold.fm.eq b (A.core.cold.fm.lit 0 1))) := by
  unfold needsFn Src.needsImmersive
  runs [binary, Bridge.valEq]
  cases h : A.core.cold.fm.eq a (A.core.cold.fm.lit 0 1) <;> runs [h]

theorem enabled_run {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) : enabledFn A [q.enc] =
    pure (.bool (q.kind == "RequestType::ForYou" && k.carousel && !q.hidden && !q.bottom && q.eligible)) := by
  have w := wanted_run A r
  unfold enabledFn Src.carouselEnabled
  generalize (q.kind == "RequestType::ForYou" && k.carousel && !q.hidden && !q.bottom) = b at w ⊢
  runs [w]
  cases b <;> runs []

theorem scoring_run {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) : carouselScoring q.enc =
    some (.struct "CarouselScoring" [("immersive_vqv_weight", .flt k.vqv), ("open_times_immersive_dwell_weight", .flt k.dwell)]) := by
  simp [carouselScoring, q_params, OutcomeProof.param, r.vqv, r.dwell]

theorem ranks_run {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) : ranksFn A [q.enc] =
    pure (.bool (q.kind == "RequestType::ForYou" && k.carousel && (!A.core.cold.fm.eq k.vqv (A.core.cold.fm.lit 0 1) ||
      !A.core.cold.fm.eq k.dwell (A.core.cold.fm.lit 0 1)) && !q.bottom)) := by
  unfold ranksFn Src.ranksByImmersive
  have n := needs_run A k.vqv k.dwell
  generalize (!A.core.cold.fm.eq k.vqv (A.core.cold.fm.lit 0 1) || !A.core.cold.fm.eq k.dwell (A.core.cold.fm.lit 0 1)) = b at n ⊢
  runs [n, binary, Bridge.valEq, r.carousel, scoring_run r]
  by_cases h : q.kind = "RequestType::ForYou" <;> cases a : k.carousel <;> cases b <;> runs [h, a, n, scoring_run r, beq_false_of_ne]

theorem immersive_on (d : Val F) {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) :
    immersiveOnFn A [d, q.enc] = pure (.bool (immersiveOn A q k)) := by
  unfold immersiveOnFn Src.immersiveEnable immersiveOn
  simp only []
  have e := enabled_run A r
  have n := ranks_run A r
  generalize (!A.core.cold.fm.eq k.vqv (A.core.cold.fm.lit 0 1) || !A.core.cold.fm.eq k.dwell (A.core.cold.fm.lit 0 1)) = b at n ⊢
  generalize (q.kind == "RequestType::ForYou") = kind at e n ⊢
  runs [e, n]
  cases kind <;> cases k.carousel <;> cases q.hidden <;> cases q.bottom <;> cases q.eligible <;>
    cases b <;> runs []

/-! ## One answer -/

theorem future_run (a : Val F) (i : Nat) : futureFn A [a, u64 i] =
    pure (fltV (((A.read a).value i 4).map fun x => A.core.cold.fm.mul x (A.core.cold.fm.lit 3000 1))) := by
  unfold futureFn Src.homeFuture
  runs [binary]
  cases h : (A.read a).value i 4 <;> runs [h, binary]

theorem excursion_run (a : Val F) (i : Nat) : excursionFn A [a, u64 i] = pure (Scores.enc { (A.read a).scores i with
    videoSecs := (A.read a).value i (A.column "ContinuousActionName::HomeVideoContinuationSecs")
    profileSecs := (A.read a).value i (A.column "ContinuousActionName::HomeProfileVisitSecs") }) := by
  unfold excursionFn Src.homeExcursion
  runs [over, v_video, v_profile]


/-- One index of `continuous_values`. -/
def valueAt (r : Answer F) (id i : Nat) : Option (Val F × Val F) :=
  if i < 2 ^ 31 then (r.value id (i : Int)).map fun x => (.int .i32 (i : Int), .ctor "as" [.str "f32", .flt x]) else none

theorem collected_some (r : Answer F) (id : Nat) (l : List Nat) (m : List (Val F × Val F)) :
    ∃ m', mapFrom (l.filterMap fun i => (valueAt r id i).map fun p => .tup [p.1, p.2]) m = some m' := by
  induction l generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons i l ih =>
    rw [List.filterMap_cons]
    unfold valueAt
    by_cases h : i < 2 ^ 31
    · cases v : r.value id (i : Int) with
      | none => simpa [h, v, valueAt] using ih m
      | some x => simpa [h, v, valueAt, mapFrom] using ih _
    · simpa [h, valueAt] using ih m

theorem values_run (a : Val F) (i_ : Nat) (l : List Nat) : valuesFn A [a, u64 i_, .list (l.map u64)] =
    pure (.map (collected (valuePairs (A.read a) i_ l))) := by
  obtain ⟨m, e⟩ := collected_some (A.read a) i_ l []
  unfold valuesFn Src.continuousValues
  runs []
  rw [pickF_pure (g := fun i => (valueAt (A.read a) i_ i).map fun p => .tup [p.1, p.2])]
  · have c : collected (valuePairs (A.read a) i_ l) = m := by
      have h : (valuePairs (A.read a) i_ l).map (fun p => Val.tup [p.1, p.2]) =
          l.filterMap fun i => (valueAt (A.read a) i_ i).map fun p => .tup [p.1, p.2] := by
        rw [valuePairs, List.map_filterMap]; rfl
      rw [collected, h, e]; rfl
    rw [c]
    runs [shaped, e]
  · intro i _
    refine quiet_pure _ _ ?_
    by_cases h : i < 2147483648
    · have t : toI32 (u64 i : Val F) = some (okV (.int .i32 (i : Int))) := by simp [toI32, u64]; omega
      have w : cast (base A []) "usize" (.int .i32 (i : Int)) = some (usz i) := by
        show some (Val.int .usize (Bridge.wrap .usize (i : Int))) = _
        rw [wrap_usize (by omega) (by omega)]; rfl
      cases v : (A.read a).value i_ (i : Int) <;> runs [t, w, v, valueAt, h]
    · have t : toI32 (u64 i : Val F) = some (errV (.ctor "TryFromIntError" [])) := by simp [toI32, u64]; omega
      runs [t, valueAt, h]

theorem ranked_run (a : Val F) (k : Dials F) (h : k.vmRank = true) : rankedFn A [a] = optV Attach.enc <$> attachM A k (A.read a) := by
  unfold rankedFn Src.rankedByRanker attachM
  rw [h, ite_eq_left rfl]
  cases v : (A.read a).vm with
  | none => runs [v]; exact OutcomeProof.after _ fun _ => by runs []
  | some v' =>
    by_cases e : v'.error = ""
    · cases b : v'.bytes with
      | nil => runs [v, e, b]; exact OutcomeProof.after _ fun _ => by runs []
      | cons x l => cases d : A.core.decode (x :: l) with
        | none => runs [v, e, b, d]; exact OutcomeProof.after _ fun _ => by runs []
        | some rows => runs [v, e, b, d]; exact OutcomeProof.after _ fun _ => by runs [Attach.enc]
    · runs [v, e]; exact OutcomeProof.after _ fun _ => by runs []
end AttachProof
