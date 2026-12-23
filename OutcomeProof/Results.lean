import OutcomeProof.Stage
import StageRunner

/-! The facts behind `RankerOutcome.lean`. -/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc)
variable {F α β : Type} (O : Outside F) (b : Built) (q : Req F) (k : Knobs F) (cs : List (Cand F))

/-! ## One post of an answer -/

/-- The row that post `i` gets from a reply: the last one with its id, unless an earlier post had the same id. -/
def rowAt (r : Option (List (Row F))) (i : Nat) (c : Cand F) : Option (Row F) :=
  match r with
  | none => none
  | some rows => if c.id ∈ (cs.take i).map Cand.id then none else lastRow rows c.id

/-- What `score` returns for post `i`. -/
structure At (o : ColdProof.Outcome F) (r : Option (List (Row F))) (i : Nat) (c x : Cand F) : Prop where
  score : ∃ s, o.scores[i]? = some s ∧ x.score = some (match rowAt cs r i c with | some r => r.score | none => s)
  weighted : x.weighted = some (match rowAt cs r i c with | some r => r.weighted.getD (weigh O q c) | none => weigh O q c)
  lift : x.lift = liftOf o i
  slate : x.slate = (slates q cs).bind (·[i]?)
  /-- A label can add a mark and cannot take one away. -/
  negative : c.negative = true → x.negative = true

theorem labelled_get (out : List (Cand F)) (ls : List (Label F)) (i : Nat) {x : Cand F} (h : out[i]? = some x) :
    ∃ y, (labelled O out ls)[i]? = some y ∧ y.score = x.score ∧ y.weighted = x.weighted ∧ y.lift = x.lift ∧ y.slate = x.slate ∧
      (x.negative = true → y.negative = true) := by
  induction out generalizing ls i with
  | nil => simp at h
  | cons c out ih => cases ls with
    | nil => exact ⟨x, h, rfl, rfl, rfl, rfl, _root_.id⟩
    | cons l ls => cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun e => by simp [e]⟩
      | succ i => exact ih ls i h

variable {O cs}
theorem answer_length (o : ColdProof.Outcome F) (ls : List (Label F)) (r : Option (List (Row F))) : (answer O q cs o ls r).length = cs.length := by
  have : (labelled O (locals O q cs o) ls).length = cs.length := by rw [labelled_length]; simp [locals]
  cases r with
  | none => exact this
  | some rows => simp only [answer, merge_length, List.length_zip, List.length_map, this, Nat.min_self]

/-- **Every post has its answer, at its own place.** -/
theorem answer_at {o : ColdProof.Outcome F} (len : o.scores.length = cs.length) (ls : List (Label F)) (r : Option (List (Row F))) {i : Nat}
    {c : Cand F} (h : cs[i]? = some c) : ∃ x, (answer O q cs o ls r)[i]? = some x ∧ At O q cs o r i c x := by
  have hi : i < cs.length := (List.getElem?_eq_some_iff.mp h).1
  have l0 : (locals O q cs o)[i]? = some (localOne O q cs o i c) := by simp [locals, h]
  obtain ⟨y, hy, a1, a2, a3, a4, a5⟩ := labelled_get O _ ls i l0
  have s0 : o.scores[i]? = some (o.scores[i]'(by omega)) := List.getElem?_eq_getElem _
  cases r with
  | none => exact ⟨y, hy, ⟨_, s0, by rw [a1]; exact s0⟩, a2, a3, a4, a5⟩
  | some rows =>
    have z : ((cs.map Cand.id).zip (labelled O (locals O q cs o) ls))[i]? = some (c.id, y) := by
      simp [List.getElem?_zip_eq_some, h, hy]
    have g := merge_get rows [] _ i z
    have t : ((cs.map Cand.id |>.zip (labelled O (locals O q cs o) ls)).take i).map (·.1) = (cs.take i).map Cand.id := by
      rw [List.map_take, List.map_fst_zip (by simp [labelled_length, locals]), ← List.map_take]
    rw [List.nil_append, t] at g
    refine ⟨_, g, ?_⟩
    have e : rowAt cs (some rows) i c = if c.id ∈ (cs.take i).map Cand.id then none else lastRow rows c.id := rfl
    cases w : (if c.id ∈ (cs.take i).map Cand.id then none else lastRow rows c.id) with
    | none => rw [w] at e; exact ⟨⟨_, s0, by rw [e]; exact a1.trans s0⟩, by rw [e]; exact a2, a3, a4, a5⟩
    | some r =>
      rw [w] at e
      refine ⟨⟨_, s0, by rw [e]; rfl⟩, ?_, a3, a4, a5⟩
      rw [e]
      show r.weighted.or y.weighted = _
      rw [a2]
      cases hw : r.weighted <;> simp [localOne, hw]

/-! ## The whole stage of this scorer -/

theorem stage_run (h : ColdProof.Laws O.cold) {p : ColdProof.Switches F} (tb : ColdProof.Table q.base.params p) {k : Knobs F}
    (r : Reads q.base.params k) (hf : ColdProof.Counts (cs.map Cand.full)) (st : Val F) (t : Past F) :
    ∃ o t', ColdStartSelection.Contract O.cold p q.full (cs.map Cand.full) (cs.map (weigh O q)) o ∧
      stageFn O (scoreFn O) (updateFn O Src.update) b.enc q.enc st (cs.map Cand.enc) t =
        ((fun out => .list ((List.zipWith Cand.keep cs out).map Cand.enc)) <$> scoreM O b q k cs o) { t with tick := t' } := by
  obtain ⟨o, t', c, run⟩ := score_run O h b q tb r cs hf t
  refine ⟨o, t', c, ?_⟩
  have en := scoreM_ensures O b q k cs o { t with tick := t' }
  show M.bind _ _ t = M.bind _ (fun a => M.pure _) _
  have run' : scoreFn O [b.enc, q.enc, .list (cs.map Cand.enc)] t = _ := run
  rw [show (fun out => Val.list (out.map fun c => okV c.enc)) <$> scoreM O b q k cs o =
    (M.bind (scoreM O b q k cs o) fun out => M.pure (.list (out.map fun c => okV c.enc))) from rfl] at run'
  unfold M.bind at run' ⊢
  rw [run_run O _ _ _ _ (fun vs => b_ours b vs), run']
  cases e : scoreM O b q k cs o { t with tick := t' } with
  | ok out h' =>
    rw [e] at en
    obtain ⟨ls, r, rfl⟩ := en
    simp only [M.pure, List.length_map, answer_length, ite_true]
    have u := update_all_run O Cand.enc Cand.enc (updateFn O Src.update) Cand.keep b.enc (update_run O b.enc) cs
      ((answer O q cs o ls r).map .ok)
    rw [List.map_map] at u
    rw [show (fun c : Cand F => okV c.enc) = result Cand.enc ∘ Except.ok from rfl, u]
    rw [List.length_map, answer_length, List.drop_length, List.append_nil, List.zipWith_map_right]
    rfl
  | panic _ => rfl
  | never _ => rfl
  | stuck _ => rw [e] at en

/-- What stays of a post: its id and every field that is not one of the seven. -/
structure Same (c c' : Cand F) : Prop where
  post : c'.post = c.post
  served : c'.served = c.served
  attached : c'.attached = c.attached

theorem keep_same (c x : Cand F) : Same c (c.keep x) := ⟨rfl, rfl, rfl⟩

/-! ## Sat -/

theorem sat_map {m : M F α} {f : α → β} {P : β → Prop} {h : Past F} (x : (m h).Sat fun a => P (f a)) : ((f <$> m) h).Sat P := by
  show (M.bind m (fun a => M.pure (f a)) h).Sat P
  unfold M.bind
  cases e : m h <;> rw [e] at x <;> exact x

/-! ## Calls -/

/-- How often a service or metric was called. -/
def count (g : String) (h : Past F) : Nat := h.calls.countP (·.name == g)

theorem call_ok {e : Event F} {r : List (Event F) → Reply α} {h h' : Past F} {a : α} (x : call e r h = .ok a h') :
    r h.calls = .gave a ∧ h' = { h with calls := h.calls ++ [e] } := by
  unfold call at x
  cases w : r h.calls with
  | gave a' => simp only [w] at x; cases x; exact ⟨rfl, rfl⟩
  | _ => simp only [w] at x; cases x

theorem bind_ok {m : M F α} {f : α → M F β} {h h' : Past F} {y : β} (x : (m >>= f) h = .ok y h') : ∃ a h1, m h = .ok a h1 ∧ f a h1 = .ok y h' := by
  rw [M.bind_eq] at x
  cases w : m h with
  | ok a h1 => rw [w] at x; exact ⟨a, h1, rfl, x⟩
  | _ => rw [w] at x; cases x

theorem count_step (g : String) (e : Event F) (h : Past F) :
    count g { h with calls := h.calls ++ [e] } = count g h + if e.name == g then 1 else 0 := by
  unfold count; simp [List.countP_append]

theorem dns_calls {req : Val F} {h h' : Past F} {a} (x : dnsM O k req h = .ok a h') : count "rank" h' = count "rank" h + 1 := by
  obtain ⟨r, h1, e, x⟩ := bind_ok x
  obtain ⟨-, rfl⟩ := call_ok e
  cases r <;> cases x <;> exact count_step _ _ _

/-- **The ranker is called once, or twice if xDS failed and the fallback is on.** -/
theorem rank_calls {req : Val F} {h h' : Past F} {a} (x : rankM O b q k req h = .ok a h') :
    count "rank" h' = count "rank" h + 1 ∨ k.fallback = true ∧ b.xds = true ∧ count "rank" h' = count "rank" h + 2 := by
  unfold rankM at x
  simp only [] at x
  split at x
  · rename_i hx
    obtain ⟨u, h1, e, x⟩ := bind_ok x
    obtain ⟨-, rfl⟩ := call_ok e
    cases u with
    | false => exact .inl ((dns_calls k x).trans (by rw [count_step]; rfl))
    | true =>
      obtain ⟨r, h2, e, x⟩ := bind_ok x
      obtain ⟨-, rfl⟩ := call_ok e
      cases r with
      | ok rows => cases x; exact .inl (by unfold count; simp [List.countP_append])
      | error m =>
        simp only [] at x
        split at x
        · rename_i hf; exact .inr ⟨hf, hx, (dns_calls k x).trans (by unfold count; simp [List.countP_append])⟩
        · cases x; exact .inl (by unfold count; simp [List.countP_append])
  · obtain ⟨u, h1, e, x⟩ := bind_ok x
    cases e
    exact .inl (dns_calls k x)
end OutcomeProof
