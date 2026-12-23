import RequestPathProof.Lists

/-! Which calls a part of `score` can add, however it ends. -/
namespace RequestPathProof
open Bridge (Val)
open OutcomeProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α β γ : Type}

/-- The calls until the end, for a run that returned, panicked or never came back. -/
def ended : Out α β → Option (Past α)
  | .ok _ h | .panic h | .never h => some h
  | .stuck _ => none

/-- However `m` ends, it only adds calls, and all of them have `P`. -/
def Adds (P : Event α → Prop) (m : M α β) : Prop := ∀ h h', ended (m h) = some h' → ∃ l, h'.calls = h.calls ++ l ∧ ∀ e ∈ l, P e

variable {P : Event α → Prop}

theorem Adds.pure (a : β) : Adds P (Pure.pure a : M α β) := by
  intro h h' e; cases e; exact ⟨[], (List.append_nil _).symm, fun _ m => nomatch m⟩
theorem Adds.bind {m : M α β} {f : β → M α γ} (x : Adds P m) (y : ∀ a, Adds P (f a)) : Adds P (m >>= f) := by
  intro h h' e
  rw [M.bind_eq] at e
  have x := x h
  cases w : m h with
  | ok a h1 =>
    rw [w] at x e
    obtain ⟨l1, a1, b1⟩ := x h1 rfl
    obtain ⟨l2, a2, b2⟩ := y a h1 h' e
    exact ⟨l1 ++ l2, by rw [a2, a1, List.append_assoc], fun e m => (List.mem_append.mp m).elim (b1 e) (b2 e)⟩
  | _ => rw [w] at x e; first | exact x h' e | cases e
theorem Adds.call {e : Event α} (p : P e) (r : List (Event α) → Reply β) : Adds P (OutcomeProof.call e r) := by
  intro h h' x
  refine ⟨[e], ?_, fun _ m => by rw [List.mem_singleton.mp m]; exact p⟩
  unfold OutcomeProof.call at x
  cases w : r h.calls <;> simp only [w, ended, Option.some.injEq] at x <;> subst x <;> rfl
theorem Adds.map {m : M α β} (f : β → γ) (x : Adds P m) : Adds P (f <$> m) := x.bind fun _ => .pure _
theorem Adds.joined {a : M α (Val α)} {m : M α β} (x : Adds P a) (y : Adds P m) : Adds P (OutcomeProof.joined a m) := by
  intro h h' e
  unfold OutcomeProof.joined at e
  have x := x h
  cases w : a h with
  | stuck _ => rw [w] at e; cases e
  | panic h1 => rw [w] at x e; exact x h' e
  | _ =>
    rename_i h1
    rw [w] at x e
    obtain ⟨l1, a1, b1⟩ := x h1 rfl
    have y := y h1
    simp only at e
    cases w2 : m h1 with
    | stuck _ => rw [w2] at e; cases e
    | _ =>
      rw [w2] at y e; cases e
      obtain ⟨l2, a2, b2⟩ := y _ rfl
      exact ⟨l1 ++ l2, by rw [a2, a1, List.append_assoc], fun e m => (List.mem_append.mp m).elim (b1 e) (b2 e)⟩

/-! ## The request in the calls -/

section
variable (O : Outside α) (q : Req α) (k : Knobs α)

/-- **Every call to the ranker or to Phoenix carries the request `r`**: the ranker as its last argument, Phoenix as bytes in the message of `criticReq`. -/
structure Good (r : Val α) (e : Event α) : Prop where
  rank : e.name = "rank" → ∃ c, e.args = [client c, clusterV O k, r]
  predict : e.name = "predict" → ∃ blob, e.args = [client "phoenix", q.enc, O.helper "PhoenixScorer::resolve_cluster" [q.enc], criticReq O q k r blob]

variable {O q k}
theorem Good.other {r : Val α} {n : String} {vs : List (Val α)} (h : n ≠ "rank" ∧ n ≠ "predict") : Good O q k r ⟨n, vs⟩ := ⟨fun e => absurd e h.1, fun e => absurd e h.2⟩
theorem good_metric (r : Val α) {n : String} {vs : List (Val α)} (h : n ≠ "rank" ∧ n ≠ "predict") : Adds (Good O q k r) (metric n vs) := .call (.other h) _
theorem good_rank (r : Val α) (c : String) (a : List (Event α) → Reply β) : Adds (Good O q k r) (call ⟨"rank", [client c, clusterV O k, r]⟩ a) :=
  .call ⟨fun _ => ⟨c, rfl⟩, fun e => absurd (show "rank" = "predict" from e) (by decide)⟩ _

theorem dns_adds (r : Val α) : Adds (Good O q k r) (dnsM O k r) :=
  (good_rank r "dns" _).bind fun a => by cases a <;> exact .pure _

theorem gate_adds (r : Val α) (use : Bool) : Adds (Good O q k r) (if use then (do
      let vs := [client "xds", clusterV O k, r]
      match ← call ⟨"rank", vs⟩ (O.xds vs) with
      | .ok rows => pure (.ok rows)
      | .error _ =>
        if k.fallback then dnsM O k r
        else pure (.error (.ctor "format!" [.str "VMRanker xDS gRPC call failed (fallback disabled): {e}"])))
    else dnsM O k r) := by
  split
  · refine (good_rank r "xds" _).bind fun a => ?_
    cases a with
    | ok rows => exact .pure _
    | error e =>
      simp only
      split
      · exact dns_adds r
      · exact .pure _
  · exact dns_adds r
theorem rankM_adds (b : Built) (r : Val α) : Adds (Good O q k r) (rankM O b q k r) := by
  unfold rankM
  simp only
  split
  · exact .bind (.call (.other (by decide)) _) fun u => gate_adds r u
  · exact .bind (.pure _) fun u => gate_adds r u

theorem critic_adds (r blob : Val α) : Adds (Good O q k r) (criticM O q k r blob) := by
  unfold criticM
  refine (good_metric r (by decide)).bind fun _ => ?_
  refine .bind (.call ⟨fun e => absurd (show "predict" = "rank" from e) (by decide), fun _ => ⟨blob, rfl⟩⟩ _) fun a => ?_
  have n : ∀ (s : String) (v : Option (List (OutcomeProof.Row α))), Adds (Good O q k r) (do note s; pure v) := fun s v =>
    (good_metric (n := "record_ranker_vm_rank") r (by decide)).bind fun _ => .pure _
  match a with
  | .error _ => exact n _ _
  | .ok none => exact n _ _
  | .ok (some a) =>
    simp only
    split
    · split <;> exact n _ _
    · exact n _ _

theorem reply_adds (b : Built) (r : Val α) : Adds (Good O q k r) (replyM O b q k r) := by
  unfold replyM
  refine .bind ?_ fun a => by cases a; exact rankM_adds b r; exact .pure _
  unfold cachedM
  split
  · split
    · exact critic_adds r _
    · exact (good_metric (n := "record_ranker_vm_rank") r (by decide)).bind fun _ => .pure _
  · exact .pure _

theorem stale_adds (r : Val α) : Adds (Good O q k r) (staleM O q) := by
  unfold staleM
  split
  · exact .bind (.call (.other (by decide)) _) fun a => by cases a; exact good_metric r (by decide); exact .pure _
  · exact .pure _

theorem answer_adds (r : Val α) (cs out : List (Cand α)) (a : Except (Val α) (List (OutcomeProof.Row α))) : Adds (Good O q k r) (answerM cs out a) := by
  cases a with
  | error _ => exact (good_metric (n := "record_fallback") r (by decide)).bind fun _ => .pure _
  | ok rows =>
    show Adds _ (finish cs out rows)
    unfold finish
    simp only
    split
    · exact (good_metric (n := "record_fallback") r (by decide)).bind fun _ => .pure _
    · exact .pure _

/-- From the finished request on, every call carries it. -/
theorem rest_adds (b : Built) (r : Val α) (cs out : List (Cand α)) :
    Adds (Good O q k r) (do metric "record_request" [clusterV O k]; staleM O q; let a ← replyM O b q k r; answerM cs out a) :=
  (good_metric (n := "record_request") r (by decide)).bind fun _ => (stale_adds r).bind fun _ => (reply_adds b r).bind fun a => answer_adds r cs out a
end

/-- Neither the ranker nor Phoenix. -/
def Calm (e : Event α) : Prop := e.name ≠ "rank" ∧ e.name ≠ "predict"
theorem topics_calm (O : Outside α) (b : Built) (q : Req α) (cs : List (Cand α)) (ws : Val α) : Adds Calm (topicsM O b q cs ws) := by
  unfold topicsM
  simp only
  split
  · exact .map _ (.call ⟨show "candidate_topics" ≠ "rank" by decide, show "candidate_topics" ≠ "predict" by decide⟩ _)
  · exact .pure _
theorem labels_calm (O : Outside α) (b : Built) (q : Req α) (cs : List (Cand α)) (ws : Val α) : Adds Calm (labelsM O b q cs ws) := by
  unfold labelsM
  simp only
  split
  · exact .call ⟨show "post_labels" ≠ "rank" by decide, show "post_labels" ≠ "predict" by decide⟩ _
  · exact .pure _
theorem Calm.good {O : Outside α} {q : Req α} {k : Knobs α} {e : Event α} (h : Calm e) (r : Val α) : Good O q k r e := ⟨fun x => absurd x h.1, fun x => absurd x h.2⟩

end RequestPathProof
