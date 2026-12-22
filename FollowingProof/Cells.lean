import PipelineWiring
import Entry

/-!
Writes to a page cell in the trace of the runner.

`following_pagination_meta` is a `OnceLock` that every copy of a query shares. A write is an event that names the cell by its address. This
file counts the writes of a request: those of the components, and none by the runner itself.
-/
namespace FollowingProof
open StageProof StageRunner RunnerProof RunnerComposition WiringProof
open HydrationProof (QueryComp Comp Sched)
variable {Q C K α β : Type}

/-- An address, and what was written there. -/
abbrev Write := Nat × ForYou.Entry.Pagination

/-- `cell.set(p)` for the cell at the address `a`. -/
def cellSet (a : Nat) (p : ForYou.Entry.Pagination) : Event Q C K := ⟨.nat a, "OnceLock::set", [.bool p.truncated, .nats p.bottomTweetId.toList]⟩

def asWrite : Event Q C K → Option Write
  | ⟨.nat a, n, [.bool t, .nats b]⟩ => if n = "OnceLock::set" then some (a, ⟨t, b.head?⟩) else none
  | _ => none

@[simp] theorem asWrite_set (a : Nat) (p : ForYou.Entry.Pagination) : asWrite (Q := Q) (C := C) (K := K) (cellSet a p) = some (a, p) := by
  rcases p with ⟨t, _ | n⟩ <;> rfl

/-- The writes of a trace, in order. -/
def writesOf (t : Trace Q C K) : List Write := t.filterMap asWrite

/-- What `get()` returns at the end: the first write to `a`. A later `set` of a full `OnceLock` changes nothing. -/
def pageAt (a : Nat) (t : Trace Q C K) : Option ForYou.Entry.Pagination := (writesOf t).lookup a

theorem writesOf_append (t u : Trace Q C K) : writesOf (t ++ u) = writesOf t ++ writesOf u := List.filterMap_append

/-- If `m` comes back with `a` and wrote `w`, then `P a w`. -/
def Tells (m : M Q C K α) (P : α → List Write → Prop) : Prop := ∀ h a t, m h = .ok a t → P a (writesOf t)

/-- `m` writes to no page cell. -/
abbrev Mute (m : M Q C K α) : Prop := Tells m fun _ w => w = []

namespace Tells
variable {P P' : α → List Write → Prop} {R : β → List Write → Prop}

theorem pure {a : α} (x : P a []) : Tells (pure a : M Q C K α) P := by
  intro h b t e
  injection e with e1 e2
  subst e1 e2
  exact x

theorem mono {m : M Q C K α} (x : Tells m P) (y : ∀ a w, P a w → P' a w) : Tells m P' := fun h a t e => y a _ (x h a t e)

theorem bind {m : M Q C K α} {f : α → M Q C K β} (x : Tells m P) (y : ∀ a w, P a w → Tells (f a) fun b u => R b (w ++ u)) :
    Tells (m >>= f) R := by
  intro h b t e
  rw [bind_def, M.bind] at e
  cases c : m h with
  | ok a one =>
    rw [c] at e
    simp only at e
    cases d : f a (h ++ one) with
    | ok b' two =>
      rw [d] at e
      injection e with e1 e2
      subst e1 e2
      rw [writesOf_append]
      exact y a _ (x _ _ _ c) _ _ _ d
    | _ => rw [d] at e; cases e
  | _ => rw [c] at e; cases e

theorem call {e : Event Q C K} (no : asWrite e = none) {m : M Q C K α} (x : Tells m P) : Tells (StageProof.call e m) P := by
  intro h a t d
  unfold StageProof.call at d
  cases c : m (h ++ [e]) with
  | ok b u =>
    rw [c] at d
    injection d with d1 d2
    subst d1 d2
    rw [show writesOf ([e] ++ u) = writesOf u from List.filterMap_cons_none no]
    exact x _ _ _ c
  | _ => rw [c] at d; cases d

/-- A part that writes nothing, and then the rest. -/
theorem first {m : M Q C K α} {f : α → M Q C K β} (x : Mute m) (y : ∀ a, Tells (f a) R) : Tells (m >>= f) R :=
  bind (P := fun _ w => w = []) x fun a w e => by subst e; exact y a

theorem both {m : M Q C K α} (x : Tells m P) (y : Tells m P') : Tells m fun a w => P a w ∧ P' a w := fun h a t e => ⟨x h a t e, y h a t e⟩

theorem _root_.StageRunner.Ensures.tells {m : M Q C K α} {P : α → Prop} (x : Ensures m P) : Tells m fun a _ => P a := fun h a t e => x h a t e

/-- `P` was reached, and what follows only computes. -/
theorem last {m : M Q C K α} {f : α → M Q C K β} (x : Tells m P) (y : ∀ a w, P a w → Tells (f a) fun b u => u = [] ∧ R b w) : Tells (m >>= f) R :=
  bind (P := P) x fun a w p => (y a w p).mono fun b u e => by
    obtain ⟨rfl, r⟩ := e
    rw [List.append_nil]; exact r

theorem foldlM {f : β → α → M Q C K β} (x : ∀ b a, Mute (f b a)) (as : List α) (b : β) : Mute (as.foldlM f b) := by
  induction as generalizing b with
  | nil => exact .pure rfl
  | cons a as ih => rw [List.foldlM_cons]; exact .first (x b a) fun _ => ih _

theorem keep {f : α → M Q C K Bool} (x : ∀ a, Mute (f a)) (as : List α) : Mute (StageProof.keep f as) := by
  induction as with
  | nil => exact .pure rfl
  | cons a as ih => exact .first (x a) fun _ => .first ih fun _ => .pure rfl

/-- The four stages of hydrators record nothing. -/
theorem ends {m : M Q C K α} (e : ∀ h, ∃ d c a, m h = RunnerProof.ends d c a h) : Mute m := by
  intro h b t x
  obtain ⟨d, c, a, e⟩ := e h
  rw [e] at x
  cases d <;> cases c <;> cases x
  rfl
end Tells

/-- No component writes to a page cell, except perhaps a source while it runs. -/
structure Silent (L : Leaves Q C Built) (F : Fetches Q C Built) : Prop where
  filterOn : ∀ k q, Mute (L.filterOn k q)
  filterRun : ∀ k q cs t, Mute (L.filterRun k q cs t)
  scorerOn : ∀ k q, Mute (L.scorerOn k q)
  scorerRun : ∀ k q cs, Mute (L.scorerRun k q cs)
  scorerApply : ∀ k cs rs, Mute (L.scorerApply k cs rs)
  selectorOn : ∀ k q, Mute (L.selectorOn k q)
  selectorRun : ∀ k q cs, Mute (L.selectorRun k q cs)
  sourceOn : ∀ k q, Mute (F.sourceOn k q)
  spawn : ∀ v, Mute (L.spawn v)
  telemetry : ∀ e, Mute (L.telemetry e)

section
variable {L : Leaves Q C Built} {F : Fetches Q C Built} (s : Silent L F) {w : Wiring} {flag : String → Q → Bool}
include s

theorem Silent.stage (list stage : String) (ks : List Built) (q : Q) (cs : List C) : Mute (L.filterStage list (pure ks) stage q cs) := by
  have tell := fun e (x : asWrite e = none) => Tells.call x (s.telemetry e)
  refine .first (.call rfl (.pure rfl)) fun _ => .call rfl ?_
  refine .first (tell _ rfl) fun _ => .first (.keep (fun k => .call rfl (s.filterOn k q)) _) fun _ => .first (tell _ rfl) fun _ => ?_
  exact .first (.foldlM (fun b k => .first (.call rfl (s.filterRun _ _ _ _)) fun _ => .pure rfl) _ _) fun _ => .first (tell _ rfl) fun _ => .pure rfl

theorem Silent.score (q : Q) (cs : List C) : Mute ((w.leaves flag L).score q cs) := by
  have tell := fun e (x : asWrite e = none) => Tells.call x (s.telemetry e)
  refine .first (tell _ rfl) fun _ => .first (.call rfl (.pure rfl)) fun _ => .first (.keep (fun k => .call rfl (s.scorerOn k q)) _) fun _ => ?_
  exact .first (tell _ rfl) fun _ => .first (.foldlM (fun b k => .first (.call rfl (s.scorerRun _ _ _)) fun _ => .call rfl (s.scorerApply _ _ _)) _ _)
    fun _ => .first (tell _ rfl) fun _ => .pure rfl

theorem Silent.select (q : Q) (cs : List C) : Mute ((w.leaves flag L).select q cs) := by
  have tell := fun e (x : asWrite e = none) => Tells.call x (s.telemetry e)
  refine .first (tell _ rfl) fun _ => .first (.call rfl (.pure rfl)) fun _ => .first (.call rfl (s.selectorOn _ q)) fun on => .first (tell _ (by cases on <;> rfl)) fun _ => ?_
  cases on
  · exact .first (.pure rfl) fun _ => .first (tell _ rfl) fun _ => .pure rfl
  · exact .first (.call rfl (.pure rfl)) fun _ => .first (.call rfl (s.selectorRun _ _ _)) fun _ => .first (tell _ rfl) fun _ => .pure rfl

theorem Silent.dispatch (q : Q) (sel non : List C) : Mute ((w.leaves flag L).dispatch q sel non) :=
  .first (.call rfl (.pure rfl)) fun _ => .first (.call rfl (s.telemetry _)) fun _ => .call rfl (s.spawn _)

variable {query : Trace Q C Built → Built → QueryComp Q} {part : Trace Q C Built → Built → Hydration.Part Q C}
  {sched : Trace Q C Built → Sched Q C} {dropped : Trace Q C Built → Bool}

/-- **All writes of a finished request are those of its one `join_all` of sources.** `J q w` is what that one may write if it runs the sources that
are on for `q`. -/
theorem runner_writes {on : Built → Q → Bool} (sourceOn : ∀ k q, Gives (F.sourceOn k q) (on k q)) {J : Q → List Write → Prop}
    (join : ∀ q, Tells (F.join ((w.sources.filter (on · q)).map (sourceCall q))) fun _ => J q) (q : Q) :
    Tells ((((w.leaves flag L).sourced (w.fetches F)).hydrated (w.crew query part sched dropped)).stages.execute q) fun r => J r.query := by
  have tell := fun e (x : asWrite e = none) => Tells.call x (s.telemetry e)
  have fetch : ∀ q, Tells ((w.fetches F).fetch L.telemetry q) fun _ => J q := by
    intro q
    refine .first (tell _ rfl) fun _ => .bind (P := fun ks u => ks = w.sources ∧ u = []) (.call rfl (.pure ⟨rfl, rfl⟩)) fun ks _ e => ?_
    obtain ⟨rfl, rfl⟩ := e
    refine .bind ((Ensures.keep _ (on · q) (fun k => .call _ (sourceOn k q)) _).tells.both (.keep (fun k => .call rfl (s.sourceOn k q)) _)) fun ks _ e => ?_
    obtain ⟨rfl, rfl⟩ := e
    refine .first (tell _ rfl) fun _ => .last (.call rfl (join q)) fun _ _ j => ?_
    exact .first (tell _ rfl) fun _ => .first (tell _ rfl) fun _ => .first (tell _ rfl) fun _ => .pure ⟨rfl, j⟩
  refine .last (P := fun r w => J r.query w) ?_ fun r u j => .first (.call rfl (s.dispatch (flag := flag) _ _ _)) fun _ => .pure ⟨rfl, j⟩
  refine .first (tell _ rfl) fun _ => .first (.call rfl (.ends fun _ => ⟨_, _, _, rfl⟩)) fun _ => ?_
  refine .first (.call rfl (.ends fun _ => ⟨_, _, _, rfl⟩)) fun q₂ => ?_
  refine .bind (.call rfl (fetch q₂)) fun _ w j => ?_
  refine .first (.call rfl (.ends fun _ => ⟨_, _, _, rfl⟩)) fun _ => .first (.call rfl (.pure rfl)) fun _ => ?_
  refine .first (.call rfl (s.stage _ _ _ _ _)) fun _ => .first (.call rfl (s.score (flag := flag) _ _)) fun _ => .first (.call rfl (s.select (flag := flag) _ _)) fun _ => ?_
  refine .first (.call rfl (.ends fun _ => ⟨_, _, _, rfl⟩)) fun _ => .first (.call rfl (s.stage _ _ _ _ _)) fun _ => ?_
  refine .first (.call rfl (.pure rfl)) fun _ => .first (.call rfl (.pure rfl)) fun _ => ?_
  refine .first (tell _ rfl) fun _ => .first (tell _ rfl) fun _ => .first (tell _ rfl) fun _ => .pure ?_
  rw [List.append_nil]; exact j
end
end FollowingProof
