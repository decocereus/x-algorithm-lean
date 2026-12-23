import LoadProof.Eval

/-!
**The functions that `UserAdLoad::for_request` calls**, each run from its text.
-/
namespace LoadProof
open Bridge (Rs)
open ServerProof (Query)
open BlenderProof SlotProof ForYou
variable {X : Type} {R : Reads X}

dsimproc_decl at_texts_constant (Texts.constant texts _) := lookUp
dsimproc_decl at_texts_function (Texts.function texts _ _) := lookUp
dsimproc_decl at_texts_method (Texts.method texts _ _) := lookUp

theorem read_var (T : Texts) (ev : Rs → M X (Val X)) (x : String) (f : Frame X) (s : St X) : step T R ev (.var x) (f :: s) = match find x f.env with
    | .some (_, v) => .ok v ({ f with env := vacate x f.env } :: s)
    | .none => .ok (.tag x) (f :: s) := run_read_var (R := R) ev x f s
theorem through_query (g : String) (q : Query X) (s : St X) : through R g (.query q) s = .ok (R.field (.query q) g).borrow s := rfl
theorem tag_eq (a b : String) : binary R "==" (.tag a) (.tag b) = .ok (.bool (a == b)) := rfl
theorem tag_ne (a b : String) : binary R "!=" (.tag a) (.tag b) = .ok (.bool (!(a == b))) := rfl
theorem str_ne (a b : String) : binary R "!=" (.str a) (.str b) = .ok (.bool (!(a == b))) := rfl

macro "loads" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| sums [$ls,*, ↓read_var, ↓through_query, tag_eq, tag_ne, str_ne, beq_self_eq_true, String.reduceBEq, at_texts_constant, at_texts_function, at_texts_method, leave_query, ↓run_look_field, ↓run_look_addr, ↓run_look_call,
  borrow_borrow, leave_borrow, ite_true, ite_false, castTo])
/-- A struct expression with `..b`. -/
theorem run_struct_on (T : Texts) (ev : Rs → M X (Val X)) (n : String) (fs b : Rs) (f : Frame X) (s : St X) (h : (b = .nil) = False) : step T R ev (.struct n fs b) (f :: s) = if named f.type n = "ScoredPost" then .no .forged else
    (do let vs ← inits ev fs; let w ← ev b; pure (.struct (named f.type n) (vs ++ others vs w)) : M X (Val X)) (f :: s) := by
  have h : b ≠ .nil := by simpa using h
  show (if named f.type n = "ScoredPost" then fails .forged else (do
      let vs ← inits ev fs
      if b = .nil then pure (.struct (named f.type n) vs) else (do let w ← ev b; pure (.struct (named f.type n) (vs ++ others vs w))) : M X (Val X))) (f :: s) = _
  rw [run_ite]; simp only [h, ite_false]; rfl
/-- Inside the texts that `for_request` calls. -/
macro "helps" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| loads [$ls,*, Src.fromQuery, Src.isEnabled, Src.laterKeepPct, Src.topFirstSlot, Src.topPageSlot, Src.defaultLoad, Src.stateName, Src.u64From, Src.usizeTryFrom, asType])

/-- The load of the published defaults. `1.0` is `10 / 10`. -/
def standard (R : Reads X) : Load := ⟨R.literal 10 1, none, false, 0, false, 0, none⟩

theorem default_runs (n : Nat) (f : Frame X) (s : St X) : runText (eval texts R (n+10)) "" "user_load" (asType "UserAdLoad" Src.defaultLoad) [] (f :: s) = .ok (standard R).val (f :: s) := by
  helps [standard, Load.val]

theorem wrap_small {n : Nat} (h : n < 2 ^ 64) : wrap (n : Int) 64 false = n := by unfold wrap; simp; omega

/-! ### The functions that it calls -/

/-- `later_keep_pct` -/
def Asking.later (a : Asking) : Nat := if a.type = .forYou then min a.laterKeep 100 else 100
/-- `top_page_slot`: how many places the first ad waits, on the first page of For You. -/
def Asking.waits (a : Asking) (posts : Nat) : Nat := if a.type = .forYou ∧ a.bottom = false then posts - 1 else 0
/-- `is_enabled` -/
def Asking.byState (a : Asking) : Bool := a.type = .forYou ∧ (a.stateKeep ≠ [] ∨ a.stateSpacing ≠ [] ∨ a.stateFirst ≠ [])
/-- `PageScoreTiers::from_query` gives `None`. -/
def Asking.NoTiers (a : Asking) : Prop := a.type ≠ .forYou ∨ (a.pageKeep = [] ∧ a.pageSpacing = []) ∨ a.mode ≠ "weighted"

section
variable {q : Query X} {fs : List (String × Val X)} {a : Asking} (S : Says R q fs a)
include S

theorem Says.look : borrowFields fs = fs := by
  have := congrArg Val.borrow S.params; rw [borrow_borrow, S.params] at this; simpa [Val.borrow] using this.symm

theorem later_runs (n : Nat) (f : Frame X) (s : St X) : runText (eval texts R (n+20)) "" "user_load" Src.laterKeepPct [.query q] (f :: s) = .ok (nat a.later) (f :: s) := by
  have h1 := S.type; have h2 := S.params; have h3 := S.laterKeep; have h4 := S.look
  have e : min (a.laterKeep : Int) 100 = (min a.laterKeep 100 : Nat) := by omega
  unfold asks at h3; unfold Asking.later
  cases ht : a.type <;> rw [ht] at h1 <;> simp only [ServerProof.typeTag] at h1 <;> helps [h1, h2, h3, h4, e]

theorem waits_runs {posts : Nat} (small : posts < 2 ^ 64) (n : Nat) (f : Frame X) (s : St X) :
    runText (eval texts R (n+20)) "" "user_load" Src.topPageSlot [.query q, nat posts] (f :: s) = .ok (nat (a.waits posts)) (f :: s) := by
  have h1 := S.type; have h2 := S.bottom
  have e : max ((posts : Int) - 1) 0 = (posts - 1 : Nat) := by omega
  have w := wrap_small small
  unfold Asking.waits
  cases ht : a.type <;> rw [ht] at h1 <;> simp only [ServerProof.typeTag] at h1 <;> cases hb : a.bottom <;> rw [hb] at h2 <;> helps [h1, h2, e, w]

theorem first_runs (n : Nat) (f : Frame X) (s : St X) : runText (eval texts R (n+30)) "" "user_load" Src.topFirstSlot [.query q] (f :: s) = .ok (nat (a.waits a.topFirst)) (f :: s) := by
  have h2 := S.params; have h3 := S.topFirst; have h4 := S.look; have lt := S.small.2.2.1
  have small : a.topFirst < 2 ^ 64 := by omega
  have w := wrap_small small
  have call := fun n g s => waits_runs S small n g s
  unfold asks at h3
  simp only [Src.topFirstSlot]
  loads [h2, h3, h4, w, ↓call, Src.u64From]

theorem enabled_runs (n : Nat) (f : Frame X) (s : St X) : runText (eval texts R (n+30)) "" "user_load" Src.isEnabled [.query q] (f :: s) = .ok (.bool a.byState) (f :: s) := by
  have h1 := S.type; have h2 := S.params; have h3 := S.stateKeep; have h4 := S.stateSpacing; have h5 := S.stateFirst; have h6 := S.look
  unfold asks nats at h3 h4 h5; unfold Asking.byState
  cases ht : a.type <;> rw [ht] at h1 <;> simp only [ServerProof.typeTag] at h1 <;> cases k1 : a.stateKeep <;> rw [k1] at h3 <;> cases k2 : a.stateSpacing <;> rw [k2] at h4 <;> cases k3 : a.stateFirst <;> rw [k3] at h5 <;>
    helps [h1, h2, h3, h4, h5, h6] <;> simp

theorem no_tiers (none_ : a.NoTiers) (n : Nat) (f : Frame X) (s : St X) : runText (eval texts R (n+30)) "" "user_load" (asType "PageScoreTiers" Src.fromQuery) [.query q] (f :: s) = .ok .none (f :: s) := by
  have h1 := S.type; have h2 := S.params; have h3 := S.pageKeep; have h4 := S.pageSpacing; have h5 := S.mode; have h6 := S.look
  unfold asks nats at *
  by_cases ht : a.type = .forYou
  · rw [ht] at h1; simp only [ServerProof.typeTag] at h1
    by_cases hp : a.pageKeep = [] ∧ a.pageSpacing = []
    · rw [hp.1] at h3; rw [hp.2] at h4
      helps [h1, h2, h3, h4, h5, h6]
    · have m : (a.mode == "weighted") = false := by rcases none_ with h | h | h; exact absurd ht h; exact absurd h hp; simpa using h
      cases k1 : a.pageKeep <;> rw [k1] at h3 hp <;> cases k2 : a.pageSpacing <;> rw [k2] at h4 hp <;> first | exact absurd ⟨rfl, rfl⟩ hp | helps [h1, h2, h3, h4, h5, h6, m, Src.prodValueModel]
  · cases k : a.type <;> rw [k] at h1 <;> simp only [ServerProof.typeTag] at h1 <;> first | exact absurd k ht | helps [h1]

omit S in
/-- `usize::try_from(n)`, for an `i32` -/
theorem index_runs {u : Int} (lo : -2 ^ 31 ≤ u) (hi : u < 2 ^ 31) (n : Nat) (f : Frame X) (s : St X) :
    runText (eval texts R (n+20)) "" "user_load" Src.usizeTryFrom [.int u true] (f :: s) = .ok (if u < 0 then .none else .some (nat u.toNat)) (f :: s) := by
  by_cases h : u < 0
  · helps [h]
  · have w : wrap u 64 false = u.toNat := by unfold wrap; simp; omega
    helps [h, w]

/-- `state_name` -/
def stateName (n : Int) : String :=
  if n = 0 then "new" else if n = 1 then "near_zero" else if n = 2 then "very_light" else if n = 3 then "light" else if n = 4 then "medium_tweeter"
  else if n = 5 then "medium_non_tweeter" else if n = 6 then "heavy_non_tweeter" else if n = 7 then "heavy_tweeter" else "unknown"
omit S in
theorem name_runs (u : Int) (n : Nat) (f : Frame X) (s : St X) : runText (eval texts R (n+20)) "" "user_load" Src.stateName [.int u true] (f :: s) = .ok (.str (stateName u)) (f :: s) := by
  unfold stateName
  have flip (k : Int) : (k = u) = (u = k) := propext eq_comm
  by_cases h0 : u = 0; · subst h0; helps [Int.reduceEq]
  by_cases h1 : u = 1; · subst h1; helps [Int.reduceEq]
  by_cases h2 : u = 2; · subst h2; helps [Int.reduceEq]
  by_cases h3 : u = 3; · subst h3; helps [Int.reduceEq]
  by_cases h4 : u = 4; · subst h4; helps [Int.reduceEq]
  by_cases h5 : u = 5; · subst h5; helps [Int.reduceEq]
  by_cases h6 : u = 6; · subst h6; helps [Int.reduceEq]
  by_cases h7 : u = 7; · subst h7; helps [Int.reduceEq]
  helps [flip, h0, h1, h2, h3, h4, h5, h6, h7]
end
end LoadProof
