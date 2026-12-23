import LoadProof.Load
import BlenderProof.NoAdsRun

/-!
**The part of `for_request` that looks at the state of the user**, statement by statement: three lists are read at the index `user_state`.
-/
namespace LoadProof
open Bridge (Rs)
open ServerProof (Query)
open BlenderProof SlotProof ForYou
variable {X : Type} {R : Reads X}

abbrev part (k m : Nat) : Rs := statements k m (bodyOf Src.forRequest)
theorem request_is : bodyOf Src.forRequest = chain (part 0 8) (chain (part 8 3) (chain (part 11 1) (chain (part 12 1) (chain (part 13 1) (part 14 4))))) := by decide +kernel

/-- `base` with its fields in the order in which the text puts them together. -/
def rawBase (R : Reads X) (a : Asking) : Val X :=
  if a.later < 100 then .struct "UserAdLoad" [("keep_rate", .flt (percent R (max a.later 50)) true), ("protect_first", .bool !a.bottom), ("state", .some (.str "later_thin")), ("seed", nat a.id), ("even_spread", .bool a.even),
    ("first_slot", nat (a.waits a.topFirst)), ("page", .none), ("spacing", .none)]
  else .struct "UserAdLoad" [("seed", nat a.id), ("even_spread", .bool a.even), ("first_slot", nat (a.waits a.topFirst)), ("page", .none), ("keep_rate", .flt (R.literal 10 1) true), ("spacing", .none), ("protect_first", .bool false), ("state", .none)]

section
variable {q : Query X} {fs : List (String × Val X)} {a : Asking} (S : Says R q fs a)
include S

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- The first eight statements. -/
theorem head_runs (none_ : a.NoTiers) (h : a.plain = false) (p : a.premium = false) (n : Nat) (s : St X) :
    ∃ b0, seq (eval texts R (n+48)) (part 0 8) (⟨[("query", .query q)], "UserAdLoad", "user_load"⟩ :: s) =
      .ok .unit (⟨[("base", rawBase R a), ("base", b0), ("later_keep_pct", nat a.later), ("first_slot", nat (a.waits a.topFirst)), ("page", .none), ("query", .query q)], "UserAdLoad", "user_load"⟩ :: s) := by
  have c1 := fun n g s => no_tiers S none_ n g s
  have c2 := fun n g s => first_runs S n g s
  have c3 := fun n g s => later_runs S n g s
  have c4 := fun n g s => enabled_runs S n g s
  have c5 := fun n g s => default_runs (R := R) n g s
  have h1 := S.params; have h2 := S.id; have h3 := S.bottom; have h4 := S.even; have h5 := S.look
  obtain ⟨v, lv, other⟩ := not_premium S p
  unfold asks at h4
  simp only [Asking.plain] at h
  simp only [part, bodyOf, Src.forRequest, statements]
  have w2 : (0 : Int) < ((a.waits a.topFirst : Nat) : Int) ↔ ¬ a.waits a.topFirst = 0 := by omega
  have w1 : ((a.waits a.topFirst : Nat) : Int) = 0 ↔ a.waits a.topFirst = 0 := by omega
  have l1 : (100 : Int) ≤ a.later ↔ 100 ≤ a.later := by omega
  have l2 : (a.later : Int) < 100 ↔ a.later < 100 := by omega
  have m : max (a.later : Int) 50 = (max a.later 50 : Nat) := by omega
  refine ⟨.struct "UserAdLoad" [("seed", nat a.id), ("even_spread", .bool a.even), ("first_slot", nat (a.waits a.topFirst)), ("page", .none), ("keep_rate", .flt (R.literal 10 1) true), ("spacing", .none), ("protect_first", .bool false), ("state", .none)], ?_⟩
  by_cases l : a.later < 100
  all_goals
    have l' : (100 ≤ a.later) = ¬ a.later < 100 := by simp
    unfold rawBase
    cases e : a.byState <;> rw [e] at c4 h <;> by_cases w : a.waits a.topFirst = 0 <;> first | (exfalso; simp [w] at h; omega) | skip
    all_goals cases v with
    | none => built [↓c1, ↓c2, ↓c3, ↓c4, ↓c5, lv, w1, w2, l1, l2, m, w, l, l', h1, h2, h3, h4, h5, percent, not_true, not_false_iff] <;> rfl
    | some v =>
      obtain ⟨x, rfl, p1, p2⟩ := other v rfl
      built [↓c1, ↓c2, ↓c3, ↓c4, ↓c5, lv, p1, p2, w1, w2, l1, l2, m, w, l, l', h1, h2, h3, h4, h5, percent, not_true, not_false_iff] <;> rfl

/-- The place in the three lists. A negative state is past the end of each. -/
def stateIndex (u : Int) : Nat := if u < 0 then 2 ^ 64 - 1 else u.toNat
/-- The variables after the first eight statements. -/
abbrev Vars (q : Query X) (a : Asking) (b b0 : Val X) : List (String × Val X) :=
  [("base", b), ("base", b0), ("later_keep_pct", nat a.later), ("first_slot", nat (a.waits a.topFirst)), ("page", .none), ("query", .query q)]
abbrev Indexed (q : Query X) (a : Asking) (b b0 : Val X) (u : Int) : List (String × Val X) := ("index", nat (stateIndex u)) :: ("user_state", .int u true) :: Vars q a b b0

set_option maxRecDepth 8000 in
theorem index_set {u : Int} (e : a.byState = true) (hu : a.state = some u) (b b0 : Val X) (n : Nat) (s : St X) :
    seq (eval texts R (n+48)) (part 8 3) (⟨Vars q a b b0, "UserAdLoad", "user_load"⟩ :: s) = .ok .unit (⟨Indexed q a b b0 u, "UserAdLoad", "user_load"⟩ :: s) := by
  have c4 := fun n g s => enabled_runs S n g s
  have lt := S.small.2.2.2 u hu
  have c1 := fun n g s => index_runs (R := R) lt.1 lt.2 n g s
  have h := S.state
  rw [hu] at h; rw [e] at c4
  simp only [part, bodyOf, Src.forRequest, statements, Vars, Indexed, stateIndex]
  by_cases l : u < 0
  · simp only [l, ite_true] at c1 ⊢
    loads [↓c4, ↓c1, h, Src.usizeMax, Nat.reducePow, l]
  · simp only [l, ite_false] at c1 ⊢
    loads [↓c4, ↓c1, h, Src.usizeMax, l]

omit S in
theorem copy_none : (.none : Val X).copy = .ok .none := rfl
omit S in
theorem copy_some (n : Int) (b : Bool) : (.some (.int n b) : Val X).copy = .ok (.some (.int n b)) := rfl

set_option maxRecDepth 8000 in
theorem keep_set (b b0 : Val X) (u : Int) (n : Nat) (s : St X) :
    seq (eval texts R (n+48)) (part 11 1) (⟨Indexed q a b b0 u, "UserAdLoad", "user_load"⟩ :: s) = .ok .unit (⟨("keep_pct", nat (min (max (a.stateKeep[stateIndex u]?.getD 100) 50) 100)) :: Indexed q a b b0 u, "UserAdLoad", "user_load"⟩ :: s) := by
  have h1 := S.params; have h2 := S.stateKeep; have h3 := S.look
  unfold asks nats at h2
  simp only [part, bodyOf, Src.forRequest, statements, Vars, Indexed]
  generalize stateIndex u = i
  cases k : a.stateKeep[i]? with
  | none => loads [h1, h2, h3, k, copy_none, copy_some, BlenderProof.Src.minKeepPct, Option.getD]; rfl
  | some x =>
    have e : min (max (x : Int) 50) 100 = (min (max x 50) 100 : Nat) := by omega
    loads [h1, h2, h3, k, copy_none, copy_some, BlenderProof.Src.minKeepPct, Option.getD, e]

set_option maxRecDepth 8000 in
theorem spacing_set (b b0 k : Val X) (u : Int) (n : Nat) (s : St X) :
    seq (eval texts R (n+48)) (part 12 1) (⟨("keep_pct", k) :: Indexed q a b b0 u, "UserAdLoad", "user_load"⟩ :: s) =
      .ok .unit (⟨("spacing", opt (((a.stateSpacing[stateIndex u]?.filter (0 < ·)).map (max · 3)).map nat)) :: ("keep_pct", k) :: Indexed q a b b0 u, "UserAdLoad", "user_load"⟩ :: s) := by
  have h1 := S.params; have h2 := S.stateSpacing; have h3 := S.look
  unfold asks nats at h2
  simp only [part, bodyOf, Src.forRequest, statements, Vars, Indexed]
  generalize stateIndex u = i
  cases k : a.stateSpacing[i]? with
  | none => loads [h1, h2, h3, k, copy_none, copy_some, Option.filter]
  | some x =>
    have w := wrap_small (S.small.1 x (List.mem_of_getElem? k))
    have e : max (x : Int) 3 = (max x 3 : Nat) := by omega
    have p : (0 : Int) < x ↔ 0 < x := by omega
    by_cases z : 0 < x <;> loads [h1, h2, h3, k, copy_none, copy_some, Option.filter, w, e, p, z]

set_option maxRecDepth 8000 in
theorem first_set (b0 k v : Val X) (u : Int) (n : Nat) (s : St X) :
    seq (eval texts R (n+48)) (part 13 1) (⟨("spacing", v) :: ("keep_pct", k) :: Indexed q a (rawBase R a) b0 u, "UserAdLoad", "user_load"⟩ :: s) =
      .ok .unit (⟨("first_slot", nat (((a.stateFirst[stateIndex u]?.map a.waits).filter (0 < ·)).getD (a.waits a.topFirst))) :: ("spacing", v) :: ("keep_pct", k) :: Indexed q a (rawBase R a) b0 u, "UserAdLoad", "user_load"⟩ :: s) := by
  have h1 := S.params; have h2 := S.stateFirst; have h3 := S.look
  unfold asks nats at h2
  have base : ∀ s : St X, through R "first_slot" (rawBase R a) s = .ok (nat (a.waits a.topFirst)) s := by intro s; unfold rawBase; split <;> rfl
  have stays : leave (rawBase R a) = rawBase R a := by unfold rawBase; split <;> rfl
  simp only [part, bodyOf, Src.forRequest, statements, Vars, Indexed]
  generalize stateIndex u = i
  cases k : a.stateFirst[i]? with
  | none => loads [h1, h2, h3, k, copy_none, copy_some, Option.filter, Option.getD, base, stays]
  | some x =>
    have c := fun n g s => waits_runs S (S.small.2.1 x (List.mem_of_getElem? k)) n g s
    have p : (0 : Int) < (a.waits x : Nat) ↔ 0 < a.waits x := by omega
    by_cases z : 0 < a.waits x <;> loads [h1, h2, h3, k, copy_none, copy_some, Option.filter, Option.getD, ↓c, p, z, base, stays]

omit S in
set_option maxRecDepth 8000 in
theorem last_runs (b0 : Val X) (k first : Nat) (gap : Option Nat) (u : Int) (n : Nat) (s : St X) :
    match seq (eval texts R (n+48)) (part 14 4) (⟨("first_slot", nat first) :: ("spacing", opt (gap.map nat)) :: ("keep_pct", nat k) :: Indexed q a (rawBase R a) b0 u, "UserAdLoad", "user_load"⟩ :: s) with
    | .ok v (_ :: t) => inOrder v = (({ a.base R with keep := percent R k, spacing := gap, first, state := some (stateName u) } : Load).val) ∧ t = s
    | _ => False := by
  have c := fun n g s => name_runs (R := R) u n g s
  have sp : leave (opt (gap.map nat) : Val X) = opt (gap.map nat) := by cases gap <;> rfl
  have w1 : ((a.waits a.topFirst : Nat) : Int) = 0 ↔ a.waits a.topFirst = 0 := by omega
  have w2 : (0 : Int) < (first : Nat) ↔ 0 < first := by omega
  simp only [part, bodyOf, Src.forRequest, statements, Vars, Indexed, Load.val]
  generalize opt (gap.map nat) = g at *
  have h0 : ((first : Int) = 0) = (first = 0) := by simp
  unfold rawBase
  by_cases w : a.waits a.topFirst = 0 <;> by_cases z : 0 < first <;> by_cases l : a.later < 100 <;>
    first | (built [↓c, sp, w1, w2, w, z, l, Asking.base]; done) | (built [↓c, sp, w1, w2, w, z, l, Asking.base] <;> rfl)

/-- The end of a function. -/
def finish : Out X (Val X) → Out X (Val X)
  | .ok v t | .ret v t => .ok v (trim 1 t).tail
  | .brk _ | .cont _ => .no .stuck
  | .no w => .no w
omit S in
theorem body_of (T : Texts) (R : Reads X) (n : Nat) (q : Query X) (s : St X) : runText (eval T R (n+1)) "UserAdLoad" "user_load" Src.forRequest [.query q] s =
    finish (seq (eval T R n) (bodyOf Src.forRequest) (⟨[("query", .query q)], "UserAdLoad", "user_load"⟩ :: s)) := by
  show runText (eval T R (n+1)) "UserAdLoad" "user_load" (.fn "for_request" _ _ (.blk (bodyOf Src.forRequest))) [.query q] s = _
  generalize bodyOf Src.forRequest = b
  simp only [↓run_text, params, Option.map, ↓run_frame, ↓run_eval, ↓run_blk, ↓run_block, depth, List.length_cons, List.length_nil, Nat.zero_add, finish]
  cases seq (eval T R n) b _ <;> rfl

omit S in
theorem finishes {l : Load} {n : Nat} {s : St X} {o : Out X (Val X)} (h : seq (eval texts R (n+49)) (bodyOf Src.forRequest) (⟨[("query", .query q)], "UserAdLoad", "user_load"⟩ :: s) = o) (g : Gives l s (finish o)) :
    Gives l s (runText (eval texts R (n+50)) "UserAdLoad" "user_load" Src.forRequest [.query q] s) := by
  rw [body_of texts R (n+49) q s, h]; exact g

set_option maxRecDepth 8000 in
theorem missing_runs (none_ : a.NoTiers) (p : a.premium = false) (e : a.byState = true) (hu : a.state = none) (n : Nat) (s : St X) :
    Gives (a.base R) s (runText (eval texts R (n+50)) "UserAdLoad" "user_load" Src.forRequest [.query q] s) := by
  obtain ⟨b0, h1⟩ := head_runs S none_ (by simp [Asking.plain, e]) p (n+1) s
  have c4 := fun n g s => enabled_runs S n g s
  have h := S.state
  rw [hu] at h; rw [e] at c4
  refine finishes ((congrArg (fun b => seq _ b _) request_is).trans (run_chain _ h1 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩)) ?_
  have stays : leave (rawBase R a) = rawBase R a := by unfold rawBase; split <;> rfl
  have ordered : inOrder (rawBase R a) = (a.base R).val := by unfold rawBase Asking.base; split <;> rfl
  simp only [part, bodyOf, Src.forRequest, statements, chain]
  loads [↓c4, h, stays, Gives, ordered, finish]

theorem state_runs {u : Int} (none_ : a.NoTiers) (p : a.premium = false) (e : a.byState = true) (hu : a.state = some u) (n : Nat) (s : St X) :
    Gives (a.forState R u) s (runText (eval texts R (n+50)) "UserAdLoad" "user_load" Src.forRequest [.query q] s) := by
  obtain ⟨b0, h1⟩ := head_runs S none_ (by simp [Asking.plain, e]) p (n+1) s
  refine finishes ((congrArg (fun b => seq _ b _) request_is).trans <| (run_chain _ h1 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans <| (run_chain _ (index_set S e hu _ _ (n+1) _) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans <|
    (run_chain _ (keep_set S _ _ _ (n+1) _) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans <| (run_chain _ (spacing_set S _ _ _ _ (n+1) _) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans <| run_chain _ (first_set S _ _ _ _ (n+1) _) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩) ?_
  have last := last_runs (R := R) (q := q) (a := a) b0 (min (max (a.stateKeep[stateIndex u]?.getD 100) 50) 100) (((a.stateFirst[stateIndex u]?.map a.waits).filter (0 < ·)).getD (a.waits a.topFirst))
    ((a.stateSpacing[stateIndex u]?.filter (0 < ·)).map (max · 3)) u (n+1) s
  split at last
  · next v g t h =>
    have h' : seq (eval texts R (n+49)) (part 14 4) _ = _ := h
    rw [h']; refine ⟨last.1.trans ?_, last.2⟩
    have first : (a.base R).first = a.waits a.topFirst := by unfold Asking.base; split <;> rfl
    simp only [Asking.forState, first]; rfl
  · exact last.elim
end

/-- **`UserAdLoad::for_request` answers `a.load`**, whatever the switches say, if there are no page tiers. -/
theorem load_from_text {q : Query X} {fs : List (String × Val X)} {a : Asking} (S : Says R q fs a) (none_ : a.NoTiers) : loadOf R q = .ok (a.load R).val := by
  have done {l : Load} (g : Gives l [] (runText (eval texts R (10+50)) "UserAdLoad" "user_load" Src.forRequest [.query q] [])) : loadOf R q = .ok l.val := by
    show (match runText (eval texts R (10+50)) "UserAdLoad" "user_load" Src.forRequest [.query q] [] with | .ok v _ => Except.ok v | .no w => .error w | _ => .error .stuck : Res (Val X)).map inOrder = _
    generalize runText (eval texts R (10+50)) "UserAdLoad" "user_load" Src.forRequest [.query q] [] = o at g
    cases o <;> first | exact g.elim | exact congrArg Except.ok g.1
  have plain {l : Load} {m : Out X (Val X)} (h : m = .ok (standard R).val []) (e : l = standard R) : Gives l [] m := by rw [h, e]; exact ⟨rfl, rfl⟩
  unfold Asking.load
  by_cases h : a.plain = true
  · exact done (plain (plain_runs S none_ h 10 []) (by simp [h]))
  have h : a.plain = false := by simpa using h
  by_cases p : a.premium = true
  · exact done (plain (premium_runs S none_ h p 10 []) (by simp [p]))
  have p : a.premium = false := by simpa using p
  simp only [h, p, Bool.or_self, Bool.false_eq_true, ite_false]
  by_cases e : a.byState = true
  · rw [ite_eq_left e]
    cases hu : a.state with
    | none => exact done (missing_runs S none_ p e hu 10 [])
    | some u => exact done (state_runs S none_ p e hu 10 [])
  · rw [ite_eq_right e]; exact done (base_runs S none_ h p (by simpa using e) 10 [])
end LoadProof
