import OutcomeProof.Results

/-! A failing ranker, the cached critic and the attached reply, call by call. -/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc)
variable {F : Type} {O : Outside F} {b : Built} {q : Req F} {k : Knobs F} {cs : List (Cand F)}

/-- `rank_with_cached_critic` cannot use this answer of Phoenix: an error, no result, a result with an error text or without bytes, or
bytes that do not decode. -/
def Useless (O : Outside F) : Except (Val F) (Option (VmReply F)) → Prop
  | .error _ | .ok none => True
  | .ok (some r) => r.error ≠ "" ∨ r.bytes = [] ∨ O.decode r.bytes = none

/-- Every call of the ranker ends in an error, and the cached critic is not wanted or of no use. -/
structure Failing (O : Outside F) (q : Req F) (k : Knobs F) : Prop where
  xds : ∀ vs l rows, O.xds vs l ≠ .gave (.ok rows)
  dns : ∀ vs l rows, O.dns vs l ≠ .gave (.ok rows)
  critic : wants O q k = false ∨ ∀ vs l a, O.phoenix vs l = .gave a → Useless O a

theorem critic_none (h : ∀ vs l a, O.phoenix vs l = .gave a → Useless O a) (req blob : Val F) :
    Ensures (criticM O q k req blob) (· = none) := by
  have fin : ∀ s, Ensures (do note (F := F) s; pure (none : Option (List (Row F)))) (· = none) := fun s =>
    .bind (metric_returns _ _).ensures fun _ _ => .pure rfl
  unfold criticM
  refine .bind (metric_returns _ _).ensures fun _ _ => .bind (.gives (P := Useless O) _ _ (h _)) fun a u => ?_
  cases a with
  | error _ => exact fin _
  | ok a => cases a with
    | none => exact fin _
    | some r =>
      simp only []
      split
      · rename_i g
        have d : O.decode r.bytes = none := by
          rcases u with u | u | u
          · exact absurd g.1 u
          · exact absurd u g.2
          · exact u
        simp only [d]; exact fin _
      · exact fin _

theorem cached_none (h : Failing O q k) (req : Val F) : Ensures (cachedM O b q k req) (· = none) := by
  unfold cachedM
  split
  · rename_i w
    split
    · exact critic_none (h.critic.resolve_left (by simp [w])) _ _
    · exact .bind (metric_returns _ _).ensures fun _ _ => .pure rfl
  · exact .pure rfl

theorem rank_error (h : Failing O q k) (req : Val F) : Ensures (rankM O b q k req) fun a => ∃ e, a = .error e := by
  have d : Ensures (dnsM O k req) fun a => ∃ e, a = .error e := by
    unfold dnsM
    refine .bind (.gives (P := fun a => ∃ e, a = .error e) _ _ fun l a x => ?_) fun a u => ?_
    · cases a with
      | ok rows => exact absurd x (h.dns _ _ _)
      | error e => exact ⟨e, rfl⟩
    · obtain ⟨e, rfl⟩ := u; exact .pure ⟨_, rfl⟩
  unfold rankM
  simp only []
  split
  · refine .bind (.any _ _) fun use _ => ?_
    cases use
    · exact d
    · refine .bind (.gives (P := fun a => ∃ e, a = .error e) _ _ fun l a x => ?_) fun a u => ?_
      · cases a with
        | ok rows => exact absurd x (h.xds _ _ _)
        | error e => exact ⟨e, rfl⟩
      · obtain ⟨e, rfl⟩ := u
        simp only []; split
        · exact d
        · exact .pure ⟨_, rfl⟩
  · exact .bind (P := (· = false)) (.pure rfl) fun use e => by subst e; exact d

/-- Then `score` returns what it had, with the labels. -/
theorem scoreM_failing (h : Failing O q k) (att : cs.head?.bind (·.attached) = none) (o : ColdProof.Outcome F) :
    Ensures (scoreM O b q k cs o) fun out => ∃ ls, out = answer O q cs o ls none := by
  unfold scoreM
  rw [att]
  unfold askM
  refine .bind (.joined (P := fun _ => True) ?_ ?_) fun p _ => .bind (.any _ _) fun req _ => .bind (metric_returns _ _).ensures fun _ _ =>
    .bind (staleM_ensures O q) fun _ _ => .bind (P := fun a => ∃ e, a = .error e) ?_ fun a u => (answerM_returns _ _ _).ensures.mono fun out e => ?_
  · unfold topicsM; simp only []; split
    · rw [← call_map]; exact .any _ _
    · exact .pure trivial
  · unfold labelsM; simp only []; split
    · exact .any _ _
    · exact .pure trivial
  · unfold replyM
    refine .bind (cached_none h _) fun a e => ?_
    subst e; exact rank_error h _
  · obtain ⟨e', rfl⟩ := u; exact ⟨p.2, e⟩

/-! ## The cached critic -/

/-- The past after one more call. -/
def Past.and (h : Past F) (g : String) (vs : List (Val F)) : Past F := { h with calls := h.calls ++ [⟨g, vs⟩] }
abbrev Past.note (h : Past F) (s : String) : Past F := h.and "record_ranker_vm_rank" [.str s]

/-- What is sent to Phoenix. -/
def predictArgs (O : Outside F) (q : Req F) (k : Knobs F) (req : Val F) (blob : List (Val F)) : List (Val F) :=
  [client "phoenix", q.enc, O.helper "PhoenixScorer::resolve_cluster" [q.enc], criticReq O q k req (.list blob)]

theorem filter_blob {blob : List (Val F)} (h : q.blob = some blob) (n : blob ≠ []) : q.blob.filter (!·.isEmpty) = some blob := by
  rw [h]; cases blob with
  | nil => exact absurd rfl n
  | cons _ _ => rfl

theorem reply_eq (w : wants O q k = true) (p : b.phoenix = true) {blob} (hb : q.blob = some blob) (n : blob ≠ []) (req : Val F) :
    replyM O b q k req = (do
      match ← criticM O q k req (.list blob) with
      | some rows => pure (.ok rows)
      | none => rankM O b q k req) := by
  unfold replyM cachedM
  rw [w, p, filter_blob hb n]; rfl

theorem critic_used (w : wants O q k = true) (p : b.phoenix = true) {blob} (hb : q.blob = some blob) (n : blob ≠ []) (req : Val F) (h : Past F)
    {r : VmReply F} {rows : List (Row F)} (sent : O.phoenix (predictArgs O q k req blob) (h.note "cached_sent").calls = .gave (.ok (some r)))
    (g : r.error = "" ∧ r.bytes ≠ []) (d : O.decode r.bytes = some rows) :
    replyM O b q k req h = .ok (.ok rows) (((h.note "cached_sent").and "predict" (predictArgs O q k req blob)).note "cached_used") := by
  rw [reply_eq w p hb n]
  unfold criticM
  simp only [M.bind_eq, note, metric, call]
  simp only [Past.note, Past.and, predictArgs] at sent
  simp only [sent, g, d, ne_eq, not_false_eq_true, and_self, ite_true, M.bind_eq, call]
  rfl

theorem critic_unused (w : wants O q k = true) (p : b.phoenix = true) {blob} (hb : q.blob = some blob) (n : blob ≠ []) (req : Val F) (h : Past F)
    {a : Except (Val F) (Option (VmReply F))} (sent : O.phoenix (predictArgs O q k req blob) (h.note "cached_sent").calls = .gave a) (u : Useless O a) :
    ∃ why, why ∈ ["cached_rpc_error", "cached_missing", "cached_error", "cached_decode_error"] ∧
      replyM O b q k req h = rankM O b q k req (((h.note "cached_sent").and "predict" (predictArgs O q k req blob)).note why) := by
  rw [reply_eq w p hb n]
  unfold criticM
  simp only [M.bind_eq, note, metric, call]
  simp only [Past.note, Past.and, predictArgs] at sent
  simp only [sent]
  match a with
  | .error _ => exact ⟨"cached_rpc_error", by simp, rfl⟩
  | .ok none => exact ⟨"cached_missing", by simp, rfl⟩
  | .ok (some r) =>
    by_cases g : r.error = "" ∧ r.bytes ≠ []
    · have d : O.decode r.bytes = none := by
        rcases u with u | u | u
        · exact absurd g.1 u
        · exact absurd u g.2
        · exact u
      refine ⟨"cached_decode_error", by simp, ?_⟩
      simp only [g, d, ne_eq, not_false_eq_true, and_self, ite_true]; rfl
    · refine ⟨"cached_error", by simp, ?_⟩
      simp only [g, ite_false]; rfl

/-- Wanted, but there is no Phoenix client or nothing was cached. -/
theorem critic_nothing (w : wants O q k = true) (e : b.phoenix = false ∨ q.blob.filter (!·.isEmpty) = none) (req : Val F) (h : Past F) :
    replyM O b q k req h = rankM O b q k req (h.note "cached_blob_miss") := by
  unfold replyM cachedM
  rw [w]
  rcases e with e | e <;> rw [e]
  · rfl
  · cases b.phoenix <;> rfl

theorem critic_unwanted (w : wants O q k = false) (req : Val F) : replyM O b q k req = rankM O b q k req := by
  unfold replyM cachedM; rw [w]; rfl

/-- **With an attached reply `score` asks nobody.** -/
theorem attached_run {rows : List (Row F)} (att : cs.head?.bind (·.attached) = some rows) (o : ColdProof.Outcome F) (h : Past F) :
    ∃ h', scoreM O b q k cs o h = .ok (answer O q cs o [] (some rows)) h' ∧ h'.tick = h.tick ∧
      (h'.calls = (h.note "used").calls ∨ ∃ n, h'.calls = ((h.note "used").and "record_fallback" [.str "missing_candidate", n]).calls) := by
  have l : labelled O (locals O q cs o) [] = locals O q cs o := by cases locals O q cs o <;> rfl
  unfold scoreM
  rw [att]
  unfold finish answer
  rw [l]
  simp only []
  split
  · exact ⟨_, rfl, rfl, .inr ⟨_, rfl⟩⟩
  · exact ⟨_, rfl, rfl, .inl rfl⟩

/-! ## Silence -/

theorem never_bind {α β : Type} {m : M F α} {f : α → M F β} (x : ∀ h, ∃ h', m h = .never h') (h : Past F) : ∃ h', (m >>= f) h = .never h' := by
  obtain ⟨h', e⟩ := x h
  exact ⟨h', by rw [M.bind_eq, e]⟩

theorem then_never {α β : Type} {m : M F α} {f : α → M F β} (x : Returns m fun _ => True) (y : ∀ a h, ∃ h', f a h = .never h') (h : Past F) :
    ∃ h', (m >>= f) h = .never h' := by
  obtain ⟨a, h1, e, -⟩ := x h
  obtain ⟨h2, e'⟩ := y a h1
  exact ⟨h2, by rw [M.bind_eq, e]; exact e'⟩

theorem scoreM_silent (nox : b.xds = false) (w : wants O q k = false) (att : cs.head?.bind (·.attached) = none)
    (others : (∀ vs l, ∃ a, O.topics vs l = .gave a) ∧ (∀ vs l, ∃ a, O.labels vs l = .gave a) ∧ (∀ vs l, ∃ a, O.build vs l = .gave a) ∧
      ∀ vs l, ∃ a, O.recent vs l = .gave a)
    (silent : ∀ vs l, O.dns vs l = .silent) (o : ColdProof.Outcome F) (h : Past F) : ∃ h', scoreM O b q k cs o h = .never h' := by
  obtain ⟨h1, h2, h3, h4⟩ := others
  unfold scoreM
  rw [att]
  unfold askM
  refine then_never (.joined (P := fun _ => True) ?_ ?_) (fun p => then_never (answered _ (h3 _)) fun req => then_never (metric_returns _ _) fun _ =>
    then_never ?_ fun _ => never_bind ?_) h
  · unfold topicsM; simp only []; split
    · rw [← call_map]; exact answered _ fun l => (h1 _ l).elim fun a x => ⟨.list a, by rw [x]; rfl⟩
    · exact .pure trivial
  · unfold labelsM; simp only []; split
    · exact answered _ (h2 _)
    · exact .pure trivial
  · unfold staleM
    split
    · refine .bind (answered _ (h4 _)) fun a _ => ?_
      cases a <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · exact metric_returns _ _
      · exact .pure trivial
    · exact .pure trivial
  · intro h
    rw [critic_unwanted w]
    unfold rankM
    simp only [nox, Bool.false_eq_true, ite_false]
    show ∃ h', dnsM O k req h = .never h'
    exact never_bind (fun h => ⟨_, by unfold call; rw [silent]⟩) h
end OutcomeProof
