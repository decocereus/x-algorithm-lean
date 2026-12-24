import TimelineProof.Hydrators
import Hydration
import Bridge.Filters2

/-!
# From a visibility lookup to the decision of the two visibility filters

`VFCandidateHydrator` (For You, over Phoenix) and `VFFollowingCandidateHydrator` (Following) ask a client for the verdict of each post and write
`visibility_action`, `visibility_reason` and `drop_ancillary_posts`. `VFFilter` and `AncillaryVFFilter` read the first and the third.

`TimelineProof` has the hydrators from their text, `Hydration` the stage that calls them, and `Bridge.Filters2` the filters. This file joins them. It does **not**
assume that the three fields are empty before the lookup: `a₀` and `d₀` are whatever they held. If the lookup of a post fails, the hydrator writes nothing for it, so the
filters decide by `a₀` and `d₀` (`stays a₀ d₀`).

The evaluator of the hydrators and that of the filters have values of their own. `Same` says that a post of one is a post of the other, as far as the two filters can see.
-/
namespace FilterMissing
open TimelineProof (World Reply Answer Val optAct optBool encAct written outcome fetched fieldsOf ancillary allResults replyTo followingAsks hydrateCtx queryV selfV
  asyncOf)
open Visibility (Act callerDrops)
set_option autoImplicit false

/-! ## The three fields -/

/-- The fields `fs` of a post hold the action `a`, some reason, and the flag `d`. -/
structure Holds (fs : List (String × Val)) (a : Option Act) (d : Option Bool) : Prop where
  action : TimelineProof.assoc "visibility_action" fs = some (optAct a)
  reason : ∃ r, TimelineProof.assoc "visibility_reason" fs = some r
  drop : TimelineProof.assoc "drop_ancillary_posts" fs = some (optBool d)

/-- `v` is a post with the action `a` and the flag `d`. -/
def Reads (v : Val) (a : Option Act) (d : Option Bool) : Prop := ∃ fs, v = .struct "PostCandidate" fs ∧ Holds fs a d

def field (f : String) : Val → Option Val
  | .struct _ fs => TimelineProof.assoc f fs
  | _ => none

/-- What the two filters can see of a post. -/
def seen (v : Val) : Option Val × Option Val := (field "visibility_action" v, field "drop_ancillary_posts" v)

theorem Reads.seen {v : Val} {a : Option Act} {d : Option Bool} (h : Reads v a d) : seen v = (some (optAct a), some (optBool d)) := by
  obtain ⟨fs, rfl, h⟩ := h
  simp only [FilterMissing.seen, field, h.action, h.drop]

theorem put_assoc (k : String) (v u : Val) (xs : List (String × Val)) (h : TimelineProof.assoc k xs = some u) :
    ∃ ys, TimelineProof.put k v xs = some ys ∧ TimelineProof.assoc k ys = some v ∧ ∀ j, j ≠ k → TimelineProof.assoc j ys = TimelineProof.assoc j xs := by
  induction xs with
  | nil => simp [TimelineProof.assoc] at h
  | cons p xs ih =>
    obtain ⟨x, w⟩ := p
    by_cases e : x = k
    · refine ⟨(x, v) :: xs, by simp [TimelineProof.put, e], by simp [TimelineProof.assoc, e], fun j n => ?_⟩
      have n' : ¬ x = j := fun q => n (q.symm.trans e)
      simp [TimelineProof.assoc, n']
    · have h' : TimelineProof.assoc k xs = some u := by simpa [TimelineProof.assoc, e] using h
      obtain ⟨ys, a, b, c⟩ := ih h'
      refine ⟨(x, w) :: ys, by simp [TimelineProof.put, e, a], by simp [TimelineProof.assoc, e, b], fun j n => ?_⟩
      simp only [TimelineProof.assoc, c j n]

/-- Writing the three fields of a post that has them works, gives what was written, and changes no other field. -/
theorem Holds.write {fs : List (String × Val)} {a₀ : Option Act} {d₀ : Option Bool} (h : Holds fs a₀ d₀) (a : Option Act) (r : Val) (b : Bool) :
    ∃ gs, written (optAct a) r (.some (.bool b)) fs = some gs ∧ Holds gs a (some b) ∧
      ∀ j, j ≠ "visibility_action" → j ≠ "visibility_reason" → j ≠ "drop_ancillary_posts" → TimelineProof.assoc j gs = TimelineProof.assoc j fs := by
  obtain ⟨xs, x1, x2, x3⟩ := put_assoc "visibility_action" (optAct a) _ fs h.action
  obtain ⟨r₀, hr⟩ := h.reason
  obtain ⟨ys, y1, y2, y3⟩ := put_assoc "visibility_reason" r r₀ xs ((x3 "visibility_reason" (by decide)).trans hr)
  obtain ⟨gs, g1, g2, g3⟩ := put_assoc "drop_ancillary_posts" (.some (.bool b)) (optBool d₀) ys
    ((y3 "drop_ancillary_posts" (by decide)).trans ((x3 "drop_ancillary_posts" (by decide)).trans h.drop))
  refine ⟨gs, by simp only [written, x1, y1, g1, Option.bind_some], ⟨?_, ⟨r, ?_⟩, g2⟩, fun j n1 n2 n3 => ?_⟩
  · exact (g3 "visibility_action" (by decide)).trans ((y3 "visibility_action" (by decide)).trans x2)
  · exact (g3 "visibility_reason" (by decide)).trans y2
  · exact (g3 j n3).trans ((y3 j n2).trans (x3 j n1))

/-! ## What one answer does to a post -/

/-- The action after the lookup: the old one after an error, none if the reply has no entry for the post, and otherwise the one of the reply. -/
def newAct (a₀ : Option Act) : Option Answer → Option Act
  | some (.err _) => a₀
  | some (.ok a _) => some a
  | none => none

/-- The flag after the lookup: the old one after an error, and otherwise `x`, what the hydrator found out about the attached posts. -/
def newDrop (d₀ : Option Bool) (x : Bool) : Option Answer → Option Bool
  | some (.err _) => d₀
  | some (.ok _ _) => some x
  | none => some x

/-! ### `VFCandidateHydrator` as a hydrator of the framework -/

/-- One element of what `hydrate` returns. The framework keeps errors as strings, so `msg` makes one of the value that `to_string` gave. -/
def decode (msg : Val → String) : Val → Option (Except String Val)
  | .ctor n [x] => if n = "Ok" then some (.ok x) else if n = "Err" then some (.error (msg x)) else none
  | _ => none

def decodeAll (msg : Val → String) : List Val → Option (List (Except String Val))
  | [] => some []
  | v :: vs => match decode msg v, decodeAll msg vs with
    | some a, some as => some (a :: as)
    | _, _ => none

/-- The parsed `hydrate`, run on the query `q` and the posts `cs`. -/
def runHydrate (W : World) (msg : Val → String) (self q : Val) (cs : List Val) : Option (List (Except String Val)) :=
  match asyncOf (hydrateCtx W) TimelineProof.Src.hydrate [self, q, .list cs] with
  | some (.fut (.list rs) _) => decodeAll msg rs
  | _ => none

/-- The post after the parsed `update`. If the run had no result this would be `c`. `runUpdate_reads` shows that it has one. -/
def runUpdate (W : World) (self c x : Val) : Val :=
  match TimelineProof.run (hydrateCtx W) TimelineProof.Src.update [self, c, x] with
  | some (_, _, s) => (TimelineProof.assoc "candidate" s).getD c
  | none => c

/-- **The parsed `VFCandidateHydrator`**, as the parsed framework sees a hydrator. `on` stands for `enable`. -/
def forYou (W : World) (msg : Val → String) (self : Val) (on : Val → Bool) : HydrationProof.Hyd Val Val where
  enable := on
  hydrate := runHydrate W msg self
  update := runUpdate W self

/-- The answer for one post. -/
def answer (W : World) (msg : Val → String) (m : Reply) (c : TimelineProof.Cand) : Except String Val :=
  match m.get c.id with
  | some (.err e) => .error (msg (W.text e))
  | _ => .ok (.struct "PostCandidate" ([("visibility_action", optAct (fieldsOf W m c).action), ("visibility_reason", (fieldsOf W m c).reason),
      ("drop_ancillary_posts", .some (.bool (fieldsOf W m c).ancillary))] ++ W.blank))

theorem decode_outcome (W : World) (msg : Val → String) (m : Reply) (c : TimelineProof.Cand) : decode msg (outcome W m c) = some (answer W msg m c) := by
  unfold outcome answer
  rcases m.get c.id with _ | ⟨a, x⟩ | e <;> simp [decode]

theorem decodeAll_map (W : World) (msg : Val → String) (m : Reply) (cs : List TimelineProof.Cand) :
    decodeAll msg (cs.map (outcome W m)) = some (cs.map (answer W msg m)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, decodeAll, decode_outcome, ih]

section
variable (W : World) (msg : Val → String) (strato rust : Val) (u : Nat) (xai : Bool) (ps os : List (String × Val))

/-- What the hydrator reads its answers from: the `TimelineHome` reply, and behind it the other one. -/
abbrev forYouReply (cs : List TimelineProof.Cand) : Reply :=
  allResults W (if xai then rust else strato) u (W.viewer (queryV u xai ps os)) cs
/-- The one reply that Following reads. -/
abbrev followingReply (cs : List TimelineProof.Cand) : Reply :=
  replyTo W (if xai then rust else strato) (followingAsks cs) TimelineProof.home u (W.viewer (queryV u xai ps os))

theorem hydrate_answers (cs : List TimelineProof.Cand) : runHydrate W msg (selfV strato rust) (queryV u xai ps os) (cs.map TimelineProof.Cand.enc) =
    some (cs.map (answer W msg (forYouReply W strato rust u xai ps os cs))) := by
  obtain ⟨calls, h⟩ : ∃ calls, asyncOf (hydrateCtx W) TimelineProof.Src.hydrate
      [selfV strato rust, queryV u xai ps os, .list (cs.map TimelineProof.Cand.enc)] =
        some (.fut (.list (cs.map (outcome W (forYouReply W strato rust u xai ps os cs)))) calls) :=
    ⟨_, TimelineProof.hydrate_source W strato rust u xai ps os cs⟩
  unfold runHydrate
  rw [h]
  exact decodeAll_map ..
end

theorem runUpdate_reads (W : World) (self : Val) (fs hs : List (String × Val)) (a₀ : Option Act) (d₀ : Option Bool) (h : Holds fs a₀ d₀)
    (a : Option Act) (r : Val) (b : Bool) :
    Reads (runUpdate W self (.struct "PostCandidate" fs) (.struct "PostCandidate"
      ([("visibility_action", optAct a), ("visibility_reason", r), ("drop_ancillary_posts", .some (.bool b))] ++ hs))) a (some b) := by
  obtain ⟨gs, g, h', -⟩ := h.write a r b
  have run : TimelineProof.run (hydrateCtx W) TimelineProof.Src.update [self, .struct "PostCandidate" fs, .struct "PostCandidate"
      ([("visibility_action", optAct a), ("visibility_reason", r), ("drop_ancillary_posts", .some (.bool b))] ++ hs)] =
      some (TimelineProof.unit, [], [("hydrated", .struct "PostCandidate"
        ([("visibility_action", optAct a), ("visibility_reason", r), ("drop_ancillary_posts", .some (.bool b))] ++ hs)),
        ("candidate", .struct "PostCandidate" gs), ("self", self)]) :=
    TimelineProof.update_source W self (optAct a) r (.some (.bool b)) hs fs gs g
  refine ⟨gs, ?_, h'⟩
  unfold runUpdate
  rw [run]
  simp [TimelineProof.assoc]

/-- What the framework makes of one answer: `update` after a success, and nothing after an error. -/
def settle (W : World) (self cur : Val) : Except String Val → Val
  | .ok x => runUpdate W self cur x
  | .error _ => cur

theorem answer_reads (W : World) (msg : Val → String) (self : Val) (m : Reply) (c : TimelineProof.Cand) (cur : Val) (a₀ : Option Act) (d₀ : Option Bool)
    (old : Reads cur a₀ d₀) :
    Reads (settle W self cur (answer W msg m c)) (newAct a₀ (m.get c.id)) (newDrop d₀ (ancillary m c) (m.get c.id)) ∧
      ∀ e, m.get c.id = some (.err e) → settle W self cur (answer W msg m c) = cur := by
  have old' := old
  obtain ⟨fs, rfl, h⟩ := old'
  rcases k : m.get c.id with _ | ⟨a, x⟩ | e
  · have A : answer W msg m c = .ok (.struct "PostCandidate" ([("visibility_action", optAct none), ("visibility_reason", .none),
        ("drop_ancillary_posts", .some (.bool (ancillary m c)))] ++ W.blank)) := by simp [answer, fieldsOf, k]
    rw [A]
    exact ⟨runUpdate_reads W self fs W.blank a₀ d₀ h none .none (ancillary m c), fun e n => by cases n⟩
  · have A : answer W msg m c = .ok (.struct "PostCandidate" ([("visibility_action", optAct (some a)),
        ("visibility_reason", W.reason (TimelineProof.visibility a x)), ("drop_ancillary_posts", .some (.bool (ancillary m c)))] ++ W.blank)) := by
      simp [answer, fieldsOf, k]
    rw [A]
    exact ⟨runUpdate_reads W self fs W.blank a₀ d₀ h (some a) _ (ancillary m c), fun e n => by cases n⟩
  · have A : answer W msg m c = .error (msg (W.text e)) := by simp [answer, k]
    rw [A]
    exact ⟨old, fun _ _ => rfl⟩

section
variable (W : World) (msg : Val → String) (strato rust : Val) (on : Val → Bool) (u : Nat) (xai : Bool) (ps os : List (String × Val)) (cs : List TimelineProof.Cand)

/-- The parsed framework, given the parsed hydrator, puts this in slot `i`. -/
abbrev forYouSlot (i : Nat) (cur : Val) : Val :=
  Hydration.slot (forYou W msg (selfV strato rust) on) (queryV u xai ps os) (cs.map TimelineProof.Cand.enc) i cur

theorem slot_settles (i : Nat) (c : TimelineProof.Cand) (hc : cs[i]? = some c) (cur : Val) :
    forYouSlot W msg strato rust on u xai ps os cs i cur =
      settle W (selfV strato rust) cur (answer W msg (forYouReply W strato rust u xai ps os cs) c) := by
  have H : (forYou W msg (selfV strato rust) on).hydrate (queryV u xai ps os) (cs.map TimelineProof.Cand.enc) =
      some (cs.map (answer W msg (forYouReply W strato rust u xai ps os cs))) := hydrate_answers W msg strato rust u xai ps os cs
  have A : (cs.map (answer W msg (forYouReply W strato rust u xai ps os cs)))[i]? = some (answer W msg (forYouReply W strato rust u xai ps os cs) c) := by
    rw [List.getElem?_map, hc]; rfl
  have l : (cs.map (answer W msg (forYouReply W strato rust u xai ps os cs))).length = (cs.map TimelineProof.Cand.enc).length := by
    rw [List.length_map, List.length_map]
  unfold forYouSlot Hydration.slot
  rw [H]
  dsimp only
  rw [ite_eq_left l, A]
  cases answer W msg (forYouReply W strato rust u xai ps os cs) c <;> rfl

/-- **For You, one post.** `cs` are the posts that the hydrator got, `c` is the one at place `i`, and `cur` is that post as it is when the framework applies the answers.
It holds the action `a₀` and the flag `d₀`, whatever they are. Afterwards it holds `newAct a₀` and `newDrop d₀`. After an error for its own ID it is the same value as before,
in every field. -/
theorem for_you_slot (i : Nat) (c : TimelineProof.Cand) (hc : cs[i]? = some c) (cur : Val) (a₀ : Option Act) (d₀ : Option Bool) (old : Reads cur a₀ d₀) :
    Reads (forYouSlot W msg strato rust on u xai ps os cs i cur) (newAct a₀ ((forYouReply W strato rust u xai ps os cs).get c.id))
        (newDrop d₀ (ancillary (forYouReply W strato rust u xai ps os cs) c) ((forYouReply W strato rust u xai ps os cs).get c.id)) ∧
      ∀ e, (forYouReply W strato rust u xai ps os cs).get c.id = some (.err e) → forYouSlot W msg strato rust on u xai ps os cs i cur = cur := by
  rw [slot_settles W msg strato rust on u xai ps os cs i c hc cur]
  exact answer_reads W msg (selfV strato rust) _ c cur a₀ d₀ old
end

/-! ### `VFFollowingCandidateHydrator` as a hydrator of the framework -/

/-- The parsed `fetch`. The fetched list goes through the framework as a list of values. -/
def runFetch (W : World) (msg : Val → String) (self q : Val) (cs : List Val) : Option (Except String (HydrationProof.Val Val Val)) :=
  match asyncOf (hydrateCtx W) TimelineProof.Src.followingFetch [self, q, .list cs] with
  | some (.fut (.ctor n [x]) _) =>
    if n = "Ok" then (match x with | .list vs => some (.ok (HydrationProof.cands vs)) | _ => none)
    else if n = "Err" then some (.error (msg x)) else none
  | _ => none

/-- The posts after the parsed `apply`. If the run had no result this would be `cs`. `following_slot` shows that it has one. -/
def runApply (W : World) (self q : Val) (cs : List Val) (v : HydrationProof.Val Val Val) : List Val :=
  match v with
  | .list ws => match HydrationProof.uncands ws with
    | some vs => match TimelineProof.run (hydrateCtx W) TimelineProof.Src.followingApply [self, q, .list cs, .list vs] with
      | some (_, _, s) => match TimelineProof.assoc "candidates" s with
        | some (.list gs) => if gs.length = cs.length then gs else cs
        | _ => cs
      | none => cs
    | none => cs
  | _ => cs

theorem runApply_length (W : World) (self q : Val) (cs : List Val) (v : HydrationProof.Val Val Val) : (runApply W self q cs v).length = cs.length := by
  unfold runApply
  repeat' split
  all_goals first | rfl | assumption

/-- **The parsed `VFFollowingCandidateHydrator`**, as the parsed framework sees a hydrator. -/
def following (W : World) (msg : Val → String) (self : Val) (on : Val → Bool) : HydrationProof.Two Val Val where
  enable := on
  fetch := runFetch W msg self
  apply := runApply W self
  len := runApply_length W self

/-- The parsed `fetch` never fails as a whole. A lookup that failed is a `None` in its list. -/
theorem following_fetch (W : World) (msg : Val → String) (strato rust : Val) (u : Nat) (xai : Bool) (ps os : List (String × Val)) (cs : List TimelineProof.Cand) :
    runFetch W msg (selfV strato rust) (queryV u xai ps os) (cs.map TimelineProof.Cand.enc) =
      some (.ok (HydrationProof.cands (cs.map (fetched W (followingReply W strato rust u xai ps os cs))))) := by
  obtain ⟨calls, h⟩ : ∃ calls, asyncOf (hydrateCtx W) TimelineProof.Src.followingFetch
      [selfV strato rust, queryV u xai ps os, .list (cs.map TimelineProof.Cand.enc)] =
        some (.fut (.ctor "Ok" [.list (cs.map (fetched W (followingReply W strato rust u xai ps os cs)))]) calls) :=
    ⟨_, TimelineProof.following_source W strato rust u xai ps os cs⟩
  unfold runFetch
  rw [h]
  simp

/-- One round of the loop in `apply`. -/
theorem applied_one (W : World) (m : Reply) (c : TimelineProof.Cand) (v : Val) (typed : ∃ a d, Reads v a d) :
    ∃ g, TimelineProof.applied v (fetched W m c) = some g ∧ ∀ a₀ d₀, Reads v a₀ d₀ →
      Reads g (newAct a₀ (m.get c.id)) (newDrop d₀ (ancillary m c) (m.get c.id)) ∧ ∀ e, m.get c.id = some (.err e) → g = v := by
  obtain ⟨a₁, d₁, fs, rfl, h⟩ := typed
  rcases k : m.get c.id with _ | ⟨a, x⟩ | e
  · obtain ⟨gs, g, h', -⟩ := h.write none .none (ancillary m c)
    have f : fetched W m c = .some (.struct "Visibility" [("action", optAct none), ("reason", .none), ("drop_ancillary_posts", .bool (ancillary m c))]) := by
      simp [fetched, fieldsOf, k]
    refine ⟨.struct "PostCandidate" gs, ?_, fun a₀ d₀ _ => ⟨⟨gs, rfl, h'⟩, fun e n => by cases n⟩⟩
    rw [f]
    simp [TimelineProof.applied, g]
  · obtain ⟨gs, g, h', -⟩ := h.write (some a) (W.reason (TimelineProof.visibility a x)) (ancillary m c)
    have f : fetched W m c = .some (.struct "Visibility" [("action", optAct (some a)), ("reason", W.reason (TimelineProof.visibility a x)),
        ("drop_ancillary_posts", .bool (ancillary m c))]) := by
      simp [fetched, fieldsOf, k]
    refine ⟨.struct "PostCandidate" gs, ?_, fun a₀ d₀ _ => ⟨⟨gs, rfl, h'⟩, fun e n => by cases n⟩⟩
    rw [f]
    simp [TimelineProof.applied, g]
  · have f : fetched W m c = .none := by simp [fetched, k]
    refine ⟨.struct "PostCandidate" fs, ?_, fun a₀ d₀ r => ⟨r, fun _ _ => rfl⟩⟩
    rw [f]
    simp [TimelineProof.applied]

theorem applied_all (W : World) (m : Reply) (cs : List TimelineProof.Cand) : ∀ acc : List Val, acc.length = cs.length → (∀ v ∈ acc, ∃ a d, Reads v a d) →
    ∃ gs, TimelineProof.appliedAll acc (cs.map (fetched W m)) = some gs ∧ gs.length = acc.length ∧
      ∀ (i : Nat) (c : TimelineProof.Cand) (v : Val) a₀ d₀, cs[i]? = some c → acc[i]? = some v → Reads v a₀ d₀ →
        ∃ g, gs[i]? = some g ∧ Reads g (newAct a₀ (m.get c.id)) (newDrop d₀ (ancillary m c) (m.get c.id)) ∧ ∀ e, m.get c.id = some (.err e) → g = v := by
  induction cs with
  | nil =>
    intro acc l _
    have : acc = [] := List.length_eq_zero_iff.mp l
    subst this
    exact ⟨[], rfl, rfl, fun i c v a₀ d₀ h => by simp at h⟩
  | cons c cs ih =>
    intro acc l typed
    cases acc with
    | nil => simp at l
    | cons v acc =>
      obtain ⟨g, hg, hr⟩ := applied_one W m c v (typed v (by simp))
      obtain ⟨gs, hs, hl, hi⟩ := ih acc (by simpa using l) fun w hw => typed w (by simp [hw])
      refine ⟨g :: gs, by simp only [List.map_cons, TimelineProof.appliedAll, hg, hs], by simp [hl], fun i => ?_⟩
      cases i with
      | zero =>
        intro c' v' a₀ d₀ h1 h2 r
        have e1 : c = c' := by simpa using h1
        have e2 : v = v' := by simpa using h2
        subst e1 e2
        exact ⟨g, rfl, hr a₀ d₀ r⟩
      | succ i =>
        intro c' v' a₀ d₀ h1 h2 r
        exact hi i c' v' a₀ d₀ (by simpa using h1) (by simpa using h2) r

/-- **Following, one post.** `acc` are the posts as they are when the framework applies the answers. Each has the three fields, with any values. The post `cur` at place `i`
holds `a₀` and `d₀`. After an error for its own ID it is the same value as before, in every field. -/
theorem following_slot (W : World) (msg : Val → String) (self q : Val) (on : Val → Bool) (m : Reply) (cs : List TimelineProof.Cand) (acc : List Val)
    (l : acc.length = cs.length) (typed : ∀ v ∈ acc, ∃ a d, Reads v a d) (i : Nat) (c : TimelineProof.Cand) (hc : cs[i]? = some c) (cur : Val)
    (at_ : acc[i]? = some cur) (a₀ : Option Act) (d₀ : Option Bool) (old : Reads cur a₀ d₀) :
    ∃ out, ((following W msg self on).apply q acc (HydrationProof.cands (cs.map (fetched W m))))[i]? = some out ∧
      Reads out (newAct a₀ (m.get c.id)) (newDrop d₀ (ancillary m c) (m.get c.id)) ∧ ∀ e, m.get c.id = some (.err e) → out = cur := by
  obtain ⟨gs, hs, hl, hi⟩ := applied_all W m cs acc l typed
  have run := TimelineProof.apply_source W self q acc (cs.map (fetched W m)) gs hs
  have e : (following W msg self on).apply q acc (HydrationProof.cands (cs.map (fetched W m))) = gs := by
    show runApply W self q acc (HydrationProof.cands (cs.map (fetched W m))) = gs
    simp only [runApply, HydrationProof.cands, HydrationProof.uncands_map, run]
    simp [TimelineProof.assoc, hl]
  rw [e]
  exact hi i c cur a₀ d₀ hc at_ old

/-! ## The decision of the two filters -/

section
variable {F : Type}

/-- An action as `Bridge` writes it. -/
def actV : Act → String × List (Bridge.Val F)
  | .NotEvaluated => ("Action::NotEvaluated", [])
  | .Allow => ("Action::Allow", [])
  | .Drop => ("Action::Drop", [.struct "DropReason" []])
  | .Interstitial => ("Action::Interstitial", [])
  | .Downrank => ("Action::Downrank", [])
  | .Tombstone => ("Action::Tombstone", [])
  | .Avoid => ("Action::Avoid", [])

theorem actV_wf (a : Act) : Bridge.actionWf (actV a : String × List (Bridge.Val F)) := by
  cases a <;> simp [actV, Bridge.actionWf, Bridge.actions]
theorem actV_drops (a : Act) : Bridge.dropAction (actV a : String × List (Bridge.Val F)).1 = callerDrops a := by
  cases a <;> simp [actV, Bridge.dropAction, callerDrops]
/-- Both evaluators give an action the same name. -/
theorem actV_name (a : Act) : ∃ vs, encAct a = .ctor (actV a : String × List (Bridge.Val F)).1 vs := by cases a <;> exact ⟨_, rfl⟩

/-- `VFFilter` keeps the post. -/
def vfKeeps (c : Bridge.Cand F) : Bool := c.visibility_action.all fun a => !Bridge.dropAction a.1
/-- `AncillaryVFFilter` keeps the post. -/
def ancillaryKeeps (c : Bridge.Cand F) : Bool := !c.drop_ancillary_posts.getD false

/-- Both keep a post with the action `a` and the flag `d`. Without either it stays. -/
def stays (a : Option Act) (d : Option Bool) : Bool := (a.all fun a => !callerDrops a) && !d.getD false

/-- The post `v` of the hydrators is the post `b` of the filters, as far as the two filters can see. -/
def Same (v : Val) (b : Bridge.Cand F) : Prop :=
  ∃ a d, seen v = (some (optAct a), some (optBool d)) ∧ b.visibility_action = a.map actV ∧ b.drop_ancillary_posts = d

/-- **The two parsed filters**, on any list of posts whose action is a published one or missing. -/
theorem visibility_filters (fm : Bridge.FloatModel F) (q : Bridge.Query F) (bs : List (Bridge.Cand F)) (h : ∀ b ∈ bs, ∃ a : Option Act, b.visibility_action = a.map actV) :
    Bridge.runFilter (Bridge.pctx fm [("should_drop_action", Bridge.shouldDropFn fm)]) Bridge.Src.vfFilter q bs = some (Bridge.keeps vfKeeps bs) ∧
    Bridge.runFilter (Bridge.pctx fm) Bridge.Src.ancillaryVfFilter q bs = some (Bridge.keeps ancillaryKeeps bs) := by
  refine ⟨Bridge.vf_source fm q bs fun c hc a ha => ?_, Bridge.ancillaryVf_source fm q bs⟩
  obtain ⟨o, e⟩ := h c hc
  rw [e] at ha
  cases o with
  | none => simp at ha
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    exact actV_wf x

theorem optAct_inj {a b : Option Act} (h : optAct a = optAct b) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · simp [optAct] at h
  · simp [optAct] at h
  · cases a <;> cases b <;> first | rfl | simp [optAct, encAct] at h
theorem optBool_inj {a b : Option Bool} (h : optBool a = optBool b) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · simp [optBool] at h
  · simp [optBool] at h
  · simpa [optBool] using h

theorem Same.decision {v : Val} {b : Bridge.Cand F} {a : Option Act} {d : Option Bool} (s : Same v b) (h : seen v = (some (optAct a), some (optBool d))) :
    (vfKeeps b && ancillaryKeeps b) = stays a d := by
  obtain ⟨a', d', h', ha, hd⟩ := s
  rw [h] at h'
  simp only [Prod.mk.injEq, Option.some.injEq] at h'
  obtain rfl := optAct_inj h'.1
  obtain rfl := optBool_inj h'.2
  simp only [vfKeeps, ancillaryKeeps, stays, ha, hd]
  cases a <;> simp [actV_drops]

/-- What comes out of `VFFilter` and then `AncillaryVFFilter`. -/
theorem stays_iff {v : Val} {b : Bridge.Cand F} {a : Option Act} {d : Option Bool} (s : Same v b) (h : Reads v a d) (bs : List (Bridge.Cand F)) :
    b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔ b ∈ bs ∧ stays a d = true := by
  rw [← s.decision h.seen, List.mem_filter, List.mem_filter, Bool.and_eq_true, and_assoc]
end

/-- **How the two filters decide after the lookup**, for each answer. After an error it is what the old values say. If the reply has no entry for the post, or one that does not
call for a drop, only the attached posts count. -/
theorem decision_table (a₀ : Option Act) (d₀ : Option Bool) (x : Bool) :
    (∀ e, stays (newAct a₀ (some (.err e))) (newDrop d₀ x (some (.err e))) = stays a₀ d₀) ∧
      stays (newAct a₀ none) (newDrop d₀ x none) = !x ∧
      ∀ a r, stays (newAct a₀ (some (.ok a r))) (newDrop d₀ x (some (.ok a r))) = (!callerDrops a && !x) :=
  ⟨fun _ => rfl, by simp [stays, newAct, newDrop], fun a r => by simp [stays, newAct, newDrop]⟩

/-- **The old values decide.** A post without either stays. A post that still has an action that calls for a drop, or a set flag, goes. So "a failed lookup keeps the post" needs
the condition that nothing was there before. -/
theorem old_values_decide : stays none none = true ∧ stays none (some false) = true ∧ stays (some .Allow) none = true ∧ stays (some .Drop) none = false ∧
    stays (some .Tombstone) none = false ∧ stays (some .NotEvaluated) none = false ∧ stays none (some true) = false := by decide

section
variable {F : Type}

/-- **For You: from the failed lookup to the decision.** The lookup for the post `c` at place `i` failed. `b` is that post as the two filters get it. It comes out of both
exactly if the values from before the lookup let it. -/
theorem for_you_failed_lookup (W : World) (msg : Val → String) (strato rust : Val) (on : Val → Bool) (u : Nat) (xai : Bool) (ps os : List (String × Val))
    (cs : List TimelineProof.Cand) (i : Nat) (c : TimelineProof.Cand) (hc : cs[i]? = some c) (cur : Val) (a₀ : Option Act) (d₀ : Option Bool) (old : Reads cur a₀ d₀)
    (e : Val) (failed : (forYouReply W strato rust u xai ps os cs).get c.id = some (.err e))
    (b : Bridge.Cand F) (same : Same (forYouSlot W msg strato rust on u xai ps os cs i cur) b) (bs : List (Bridge.Cand F)) (hb : b ∈ bs) :
    b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔ stays a₀ d₀ = true := by
  have h := (for_you_slot W msg strato rust on u xai ps os cs i c hc cur a₀ d₀ old).2 e failed
  rw [h] at same
  rw [stays_iff same old bs]
  exact and_iff_right hb

/-- **Kept after a failed lookup, if both fields were empty.** The condition is explicit, because nothing in the hydrator makes it true. -/
theorem for_you_failed_and_empty_kept (W : World) (msg : Val → String) (strato rust : Val) (on : Val → Bool) (u : Nat) (xai : Bool) (ps os : List (String × Val))
    (cs : List TimelineProof.Cand) (i : Nat) (c : TimelineProof.Cand) (hc : cs[i]? = some c) (cur : Val) (empty : Reads cur none none)
    (e : Val) (failed : (forYouReply W strato rust u xai ps os cs).get c.id = some (.err e))
    (b : Bridge.Cand F) (same : Same (forYouSlot W msg strato rust on u xai ps os cs i cur) b) (bs : List (Bridge.Cand F)) (hb : b ∈ bs) :
    b ∈ (bs.filter vfKeeps).filter ancillaryKeeps :=
  (for_you_failed_lookup W msg strato rust on u xai ps os cs i c hc cur none none empty e failed b same bs hb).mpr rfl

/-- **For You: the reply has no entry for the post.** This is not an error to the hydrator. It clears the action, so an old one no longer counts, and only the attached posts
decide. -/
theorem for_you_no_entry (W : World) (msg : Val → String) (strato rust : Val) (on : Val → Bool) (u : Nat) (xai : Bool) (ps os : List (String × Val))
    (cs : List TimelineProof.Cand) (i : Nat) (c : TimelineProof.Cand) (hc : cs[i]? = some c) (cur : Val) (a₀ : Option Act) (d₀ : Option Bool) (old : Reads cur a₀ d₀)
    (absent : (forYouReply W strato rust u xai ps os cs).get c.id = none)
    (b : Bridge.Cand F) (same : Same (forYouSlot W msg strato rust on u xai ps os cs i cur) b) (bs : List (Bridge.Cand F)) (hb : b ∈ bs) :
    b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔ ancillary (forYouReply W strato rust u xai ps os cs) c = false := by
  have h := (for_you_slot W msg strato rust on u xai ps os cs i c hc cur a₀ d₀ old).1
  rw [absent] at h
  rw [stays_iff same h bs, (decision_table a₀ d₀ _).2.1]
  simp [hb]

/-- **Following: from the failed lookup to the decision**, as `for_you_failed_lookup`. `acc` are the posts when the framework applies the answers. -/
theorem following_failed_lookup (W : World) (msg : Val → String) (self q : Val) (on : Val → Bool) (m : Reply) (cs : List TimelineProof.Cand) (acc : List Val)
    (l : acc.length = cs.length) (typed : ∀ v ∈ acc, ∃ a d, Reads v a d) (i : Nat) (c : TimelineProof.Cand) (hc : cs[i]? = some c) (cur : Val)
    (at_ : acc[i]? = some cur) (a₀ : Option Act) (d₀ : Option Bool) (old : Reads cur a₀ d₀) (e : Val) (failed : m.get c.id = some (.err e)) :
    ((following W msg self on).apply q acc (HydrationProof.cands (cs.map (fetched W m))))[i]? = some cur ∧
      ∀ (b : Bridge.Cand F), Same cur b → ∀ bs : List (Bridge.Cand F), b ∈ bs → (b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔ stays a₀ d₀ = true) := by
  obtain ⟨out, h1, -, h3⟩ := following_slot W msg self q on m cs acc l typed i c hc cur at_ a₀ d₀ old
  rw [h3 e failed] at h1
  exact ⟨h1, fun b same bs hb => (stays_iff same old bs).trans (and_iff_right hb)⟩
end

/-! ## The whole stage

A hydrator that ran before or after the visibility hydrator may have changed the post, but not these two fields. -/

section
variable {Q C : Type}

/-- Applying the output of `p` leaves `key` as it is at place `i`. -/
def QuietAt {K : Type} (key : C → K) (q : Q) (cs : List C) (i : Nat) (p : Hydration.Part Q C) : Prop :=
  ∀ (acc : List C) (o : HydrationProof.Val Q C), acc.length = cs.length → p.comp.fetch q cs = some o → ((p.comp.apply q acc o)[i]?).map key = (acc[i]?).map key

theorem QuietAt.of_keeps {K : Type} {key : C → K} {p : Hydration.Part Q C} (h : p.Keeps key) (q : Q) (cs : List C) (i : Nat) : QuietAt key q cs i p := by
  intro acc o _ _
  have e := congrArg (fun l : List K => l[i]?) (h.apply q acc o)
  simpa only [List.getElem?_map] using e

theorem stage_quiet {K : Type} (key : C → K) (S : HydrationProof.Sched Q C) (ps : List (Hydration.Part Q C)) (sp : Bool) (q : Q) (cs : List C) (i : Nat)
    (h : ∀ p ∈ ps, QuietAt key q cs i p) : ((Hydration.after S ps sp q cs)[i]?).map key = (cs[i]?).map key := by
  unfold Hydration.after HydrationProof.merge
  generalize Hydration.applied S ps sp q = ids
  suffices ∀ acc : List C, acc.length = cs.length →
      ((ids.foldl (HydrationProof.applyAt (ps.map Hydration.Part.comp) q cs) acc)[i]?).map key = (acc[i]?).map key from this cs rfl
  induction ids with
  | nil => intro acc _; rfl
  | cons j ids ih =>
    intro acc l
    rw [List.foldl_cons, ih _ ((HydrationProof.applyAt_length ..).trans l), HydrationProof.applyAt]
    split
    · rename_i x o hi ho
      rw [List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨p, hp, rfl⟩ := hi
      rw [HydrationProof.fetched, List.getElem?_map, hp] at ho
      exact h p (List.mem_of_getElem? hp) acc o l ho
    · rfl
end

section
variable {W : World} {msg : Val → String} {strato rust : Val} {on : Val → Bool} {u : Nat} {xai : Bool} {ps os : List (String × Val)} {cs : List TimelineProof.Cand}
  {i : Nat} {c : TimelineProof.Cand} {e : Val}

/-- **A failed lookup through the whole stage after the selection.** The list of hydrators may contain the parsed `VFCandidateHydrator` anywhere, and any others that leave the
two fields alone. The stage is the parsed `hydrate_post_selection`. If the lookup for the post at place `i` failed, then that place has the same action and flag as before,
whatever they were. -/
theorem failed_through_stage (S : HydrationProof.Sched Val Val) (hs : List (Hydration.Part Val Val)) (s : HydrationProof.St Val Val)
    (others : ∀ p ∈ hs, p = .one (forYou W msg (selfV strato rust) on) ∨ p.Keeps seen) (hc : cs[i]? = some c)
    (failed : (forYouReply W strato rust u xai ps os cs).get c.id = some (.err e)) :
    ∃ out : List Val, Hydration.hydratePost S hs (queryV u xai ps os) (cs.map TimelineProof.Cand.enc) s =
        .ok (if Hydration.calm S hs false (queryV u xai ps os) (cs.map TimelineProof.Cand.enc) then .fut (HydrationProof.cands out) else .futPanic) s ∧
      (out[i]?).map seen = some (seen c.enc) := by
  have quiet : ∀ p ∈ hs, QuietAt seen (queryV u xai ps os) (cs.map TimelineProof.Cand.enc) i p := by
    intro p m
    rcases others p m with rfl | k
    · intro acc o l ho
      have A : (cs.map (answer W msg (forYouReply W strato rust u xai ps os cs)))[i]? = some (.error (msg (W.text e))) := by
        rw [List.getElem?_map, hc]
        simp only [Option.map_some, answer, failed]
      exact congrArg (Option.map seen) (Hydration.one_error (forYou W msg (selfV strato rust) on) (queryV u xai ps os) (cs.map TimelineProof.Cand.enc) acc _ o i _
        (hydrate_answers W msg strato rust u xai ps os cs) l A ho)
    · exact QuietAt.of_keeps k _ _ _
  refine ⟨_, Hydration.hydrate_post_stage S hs (queryV u xai ps os) (cs.map TimelineProof.Cand.enc) s, ?_⟩
  rw [stage_quiet seen S hs false (queryV u xai ps os) (cs.map TimelineProof.Cand.enc) i quiet, List.getElem?_map, hc]
  rfl

/-- **And to the decision.** `v` is what the stage leaves at place `i`, and `b` is that post as the filters get it. -/
theorem stage_decision {F : Type} {v : Val} (h : seen v = seen c.enc) (a₀ : Option Act) (d₀ : Option Bool) (old : Reads c.enc a₀ d₀) (b : Bridge.Cand F) (same : Same v b)
    (bs : List (Bridge.Cand F)) (hb : b ∈ bs) : b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔ stays a₀ d₀ = true := by
  rw [← same.decision (h.trans old.seen), List.mem_filter, List.mem_filter, Bool.and_eq_true]
  exact ⟨fun k => ⟨k.1.2, k.2⟩, fun k => ⟨⟨hb, k.1⟩, k.2⟩⟩
end

/-! ## Which published hydrators write the two fields -/

/-- **No other.** Of the 33 published hydrators, only the two visibility hydrators have a text that may write either field. This is about their texts, as `HydrationProof.Fields`
reads them. It is not joined to the values above, so `failed_through_stage` has it as the condition `others`. -/
theorem only_visibility_writes :
    (HydrationProof.Published.applies ++ HydrationProof.Published.otherApplies).filter
        (fun f => !Hydration.spares ["visibility_action", "drop_ancillary_posts"] (HydrationProof.Fields.applyWrites f)) = [HydrationProof.Published.vfFollowingApply] ∧
      (HydrationProof.Published.updates ++ HydrationProof.Published.merges).filter
        (fun f => !Hydration.spares ["visibility_action", "drop_ancillary_posts"] (HydrationProof.Fields.updateWrites f)) =
          [HydrationProof.Published.vfUpdate, HydrationProof.Published.vfFollowingMerge] := by
  decide +kernel

/-! ## Failures happen in the model -/

/-- A client that fails for every post. -/
def broken : World where
  ask _ is _ _ _ := is.map fun i => (i, .err (.str "down"))
  viewer := id
  reason := id
  text := id
  blank := []

/-- The condition of the theorems about failures can be met, in both hydrators. -/
theorem lookups_can_fail :
    let cs : List TimelineProof.Cand := [{ id := 1, inNetwork := some true }]
    (forYouReply broken .none .none 0 false [] [] cs).get 1 = some (.err (.str "down")) ∧
      (followingReply broken .none .none 0 false [] [] cs).get 1 = some (.err (.str "down")) := ⟨rfl, rfl⟩

end FilterMissing
