import FilterComposition
import Visibility

/-!
How a visibility verdict travels from the service through the client into Home Mixer's filters, at
xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122.

`Visibility.lean` has the rules and assumes that an RPC's reply depends only on which IDs it
carries. `FilterComposition.lean` leaves the visibility answer arbitrary. This file joins them. Each
RPC can fail, and look its facts up, independently of every other. `response_shown` is the result
from rules to response, and `mutes_honoured` is what it says about muted accounts.

See notes/VisibilityFlow.md. checks/VisibilityFlow.py runs the upstream Rust beside these
definitions.
-/
namespace VisibilityFlow
open Visibility

/-! ## One `filter_tweets` call, with every RPC on its own

`Visibility.filterTweets` takes a reply that depends only on the chunk's contents. Here it also
depends on the chunk's position, so two chunks with the same contents can end differently. -/

/-- What one RPC gives back. `none` is an error status or a timeout. -/
abbrev Reply := Option (List Wire)

/-- The chunks of a request with their positions, in the order `join_all` returns them. -/
def rpcs (ids : List Nat) : List (List Nat × Nat) := (chunks batchSize ids).zipIdx

/-- The loop of `filter_tweets` that merges the responses. -/
def absorbAll (send : Nat → List Nat → Reply) (rs : List (List Nat × Nat)) (m : Answers) : Answers :=
  rs.foldl (fun m p => m.absorb p.1 (send p.2 p.1)) m

/-- `XaiVfClient::filter_tweets`. -/
def callVf (send : Nat → List Nat → Reply) (ids : List Nat) : Answers :=
  absorbAll send (rpcs ids) fun _ => none

/-- The last value listed for an ID. A later `HashMap` insert replaces an earlier one. -/
def lastOf (xs : List (Nat × Visibility)) (i : Nat) : Option Visibility :=
  (xs.reverse.find? (·.1 == i)).map (·.2)

/-- The last answered RPC that asked for an ID. -/
def answeredBy (send : Nat → List Nat → Reply) (rs : List (List Nat × Nat)) (i : Nat) :
    Option (List Nat × Nat) :=
  rs.reverse.find? fun p => p.1.contains i && (send p.2 p.1).isSome

theorem lastOf_cons (a : Nat × Visibility) (xs : List (Nat × Visibility)) (i : Nat) :
    lastOf (a :: xs) i = (lastOf xs i).or (if a.1 = i then some a.2 else none) := by
  simp only [lastOf, List.reverse_cons, List.find?_append, List.find?_cons, List.find?_nil]
  by_cases e : a.1 = i
  · cases h : xs.reverse.find? (·.1 == i) <;> simp [e]
  · have e' : (a.1 == i) = false := by simpa using e
    cases h : xs.reverse.find? (·.1 == i) <;> simp [e, e']

theorem lastOf_isSome (xs : List (Nat × Visibility)) (i : Nat) :
    (lastOf xs i).isSome ↔ i ∈ xs.map (·.1) := by
  induction xs with
  | nil => simp [lastOf]
  | cons a xs ih =>
    rw [lastOf_cons, List.map_cons, List.mem_cons, ← ih]
    have c : (i = a.1) = (a.1 = i) := propext eq_comm
    cases lastOf xs i <;> by_cases e : a.1 = i <;> simp [e, c]

theorem set_last (xs : List (Nat × Visibility)) (m : Answers) (i : Nat) :
    xs.foldl (fun m a => m.set a.1 (some a.2)) m i =
      if (lastOf xs i).isSome then some (lastOf xs i) else m i := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons, ih, lastOf_cons]
    cases lastOf xs i with
    | some v => rfl
    | none =>
      have c : (i = a.1) = (a.1 = i) := propext eq_comm
      by_cases e : a.1 = i <;> simp [Answers.set, e, c]

theorem absorb_apply (m : Answers) (c : List Nat) (r : Reply) (i : Nat) :
    m.absorb c r i = if c.contains i then
        match r with
        | some ws => some (lastOf (chunkResults c ws) i)
        | none => if (m i).isSome then m i else some none
      else m i := by
  cases r with
  | none =>
    simp only [Answers.absorb, gap_fold, List.contains_iff_mem]
    cases h : m i <;> by_cases k : i ∈ c <;> simp [k]
  | some ws =>
    simp only [Answers.absorb, set_last, lastOf_isSome, chunk_ids, List.contains_iff_mem]

/-- Exactly what one ID reads after any number of RPCs, whatever each of them did. -/
theorem absorb_all (send : Nat → List Nat → Reply) (rs : List (List Nat × Nat)) (m : Answers)
    (i : Nat) :
    absorbAll send rs m i = match answeredBy send rs i with
      | some p => some (lastOf (chunkResults p.1 ((send p.2 p.1).getD [])) i)
      | none => if (m i).isSome then m i else if rs.any (·.1.contains i) then some none else none := by
  induction rs generalizing m with
  | nil => cases h : m i <;> simp [absorbAll, answeredBy, h]
  | cons p rs ih =>
    have step : answeredBy send (p :: rs) i = (answeredBy send rs i).or
        (if p.1.contains i && (send p.2 p.1).isSome then some p else none) := by
      simp only [answeredBy, List.reverse_cons, List.find?_append, List.find?_cons, List.find?_nil]
      cases (p.1.contains i && (send p.2 p.1).isSome) <;> rfl
    show absorbAll send rs (m.absorb p.1 (send p.2 p.1)) i = _
    rw [ih, step]
    cases answeredBy send rs i with
    | some d => rfl
    | none =>
      simp only [Option.none_or, absorb_apply, List.any_cons]
      by_cases q : p.1.contains i = true
      · cases h : send p.2 p.1 <;> cases k : m i <;> simp only [q] <;> simp [h]
      · simp only [Bool.not_eq_true] at q
        cases k : m i <;> simp only [q, Bool.false_or] <;> simp

theorem mem_rpcs {ids : List Nat} {i : Nat} :
    (rpcs ids).any (·.1.contains i) = true ↔ i ∈ ids := by
  rw [← mem_chunks (ids := ids), List.any_eq_true]
  constructor
  · rintro ⟨⟨c, k⟩, m, h⟩
    exact ⟨c, List.fst_mem_of_mem_zipIdx m, by simpa using h⟩
  · rintro ⟨c, m, h⟩
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem m
    exact ⟨(c, k), by simp [rpcs, List.mem_zipIdx_iff_getElem?, ← e, hk], by simpa using h⟩

/-- An answer comes from the last answered RPC with the ID. With none, it is an error. -/
theorem call_exact (send : Nat → List Nat → Reply) (ids : List Nat) (i : Nat) :
    callVf send ids i = match answeredBy send (rpcs ids) i with
      | some p => some (lastOf (chunkResults p.1 ((send p.2 p.1).getD [])) i)
      | none => if i ∈ ids then some none else none := by
  rw [callVf, absorb_all]
  cases answeredBy send (rpcs ids) i with
  | some p => rfl
  | none => simp only [mem_rpcs]; rfl

/-- The earlier model is the case where a reply depends only on the contents. -/
theorem content_model (send : List Nat → Reply) (ids : List Nat) :
    callVf (fun _ => send) ids = Visibility.filterTweets send ids := by
  unfold callVf absorbAll rpcs Visibility.filterTweets
  generalize (fun _ => none : Answers) = m
  suffices ∀ (cs : List (List Nat)) (k : Nat) (m : Answers), (cs.zipIdx k).foldl
      (fun m p => m.absorb p.1 (send p.1)) m = cs.foldl (fun m c => m.absorb c (send c)) m from
    this _ _ _
  intro cs
  induction cs with
  | nil => intros; rfl
  | cons c cs ih => intro k m; exact ih (k + 1) _

/-! ## The service behind each RPC -/

/-- One level's service over one call. Each RPC looks everything up for itself, so `facts k i` is
what RPC `k` knows about post `i`. `FilterTweets` never sends a quoting post, so no context has one. -/
structure Backend where
  up : Nat → Bool := fun _ => true
  facts : Nat → Nat → Option Hydrated
  standalone : ∀ k i c, facts k i = some (.Resolved c) → c.quote = none

def verdictOn (l : SafetyLevel) (h : Option Hydrated) : Evaluation := Hydrated.evaluate l.rules h
def Backend.send (b : Backend) (l : SafetyLevel) (k : Nat) (c : List Nat) : Reply :=
  if b.up k then some (serve (fun i => verdictOn l (b.facts k i)) c) else none

/-- The RPC whose answer the caller reads. -/
def Backend.rpc (b : Backend) (ids : List Nat) (i : Nat) : Option Nat :=
  ((rpcs ids).reverse.find? fun p => p.1.contains i && b.up p.2).map (·.2)

theorem lastOf_map (f : Nat → Visibility) (c : List Nat) {i : Nat} (h : i ∈ c) :
    lastOf (c.map fun j => (j, f j)) i = some (f i) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
    ((lastOf_isSome (c.map fun j => (j, f j)) i).2 (by simpa [Function.comp_def] using h))
  rw [hv]
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hv
  have m := List.mem_of_find?_eq_some ha
  have e := List.find?_some ha
  simp only [List.mem_reverse, List.mem_map] at m
  obtain ⟨j, _, rfl⟩ := m
  simp only [beq_iff_eq] at e
  rw [e]

/-- What the caller reads for every ID: the verdict that one RPC reached on its own lookups, an
error, or nothing if it did not ask. No assumption relates the lookups of different RPCs. -/
theorem backend_exact (b : Backend) (l : SafetyLevel) (ids : List Nat) (i : Nat) :
    callVf (b.send l) ids i = match b.rpc ids i with
      | some k => some (some (seen (verdictOn l (b.facts k i))))
      | none => if i ∈ ids then some none else none := by
  have e : answeredBy (b.send l) (rpcs ids) i =
      (rpcs ids).reverse.find? fun p => p.1.contains i && b.up p.2 := by
    unfold answeredBy; congr; funext p
    unfold Backend.send; cases b.up p.2 <;> simp
  rw [call_exact, e, Backend.rpc]
  cases h : (rpcs ids).reverse.find? fun p => p.1.contains i && b.up p.2 with
  | none => rfl
  | some p =>
    have k := List.find?_some h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at k
    simp only [Option.map_some, Backend.send, k.2, ite_true, Option.getD_some, serve_chunk]
    rw [lastOf_map _ _ k.1]

/-- The RPC that is read did return and did carry the ID. -/
theorem rpc_carried {b : Backend} {ids : List Nat} {i k : Nat} (h : b.rpc ids i = some k) :
    b.up k = true ∧ ∃ c, (chunks batchSize ids)[k]? = some c ∧ i ∈ c := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have m := List.mem_of_find?_eq_some hp
  have e := List.find?_some hp
  simp only [Bool.and_eq_true, List.contains_iff_mem] at e
  simp only [List.mem_reverse, rpcs, List.mem_zipIdx_iff_getElem?] at m
  exact ⟨e.2, p.1, m, e.1⟩

theorem rpc_none {b : Backend} {ids : List Nat} {i : Nat} :
    b.rpc ids i = none ↔ ∀ k c, (chunks batchSize ids)[k]? = some c → i ∈ c → b.up k = false := by
  simp only [Backend.rpc, Option.map_eq_none_iff, List.find?_eq_none, List.mem_reverse, rpcs,
    Prod.forall, List.mem_zipIdx_iff_getElem?, Bool.and_eq_true, List.contains_iff_mem, not_and,
    Bool.not_eq_true]
  exact ⟨fun h k c => h c k, fun h c k => h k c⟩

theorem chunk_unique {cs : List (List Nat)} (h : cs.flatten.Nodup) {i j k : Nat} {c d : List Nat}
    (hj : cs[j]? = some c) (hk : cs[k]? = some d) (ic : i ∈ c) (id_ : i ∈ d) : j = k := by
  induction cs generalizing j k with
  | nil => simp at hj
  | cons a cs ih =>
    rw [List.flatten_cons, List.nodup_append] at h
    have no {e : List Nat} (m : e ∈ cs) (ia : i ∈ a) (ie : i ∈ e) : False :=
      h.2.2 i ia i (List.mem_flatten.2 ⟨e, m, ie⟩) rfl
    cases j <;> cases k
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hj hk
      subst hj; exact (no (List.mem_of_getElem? hk) ic id_).elim
    · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hj hk
      subst hk; exact (no (List.mem_of_getElem? hj) id_ ic).elim
    · simp only [List.getElem?_cons_succ] at hj hk
      rw [ih h.2.1 hj hk]

/-- Without repeated IDs exactly one RPC carries each ID, so its fate is that RPC's fate. -/
theorem rpc_unique {b : Backend} {ids : List Nat} (h : ids.Nodup) {i k : Nat} {c : List Nat}
    (hk : (chunks batchSize ids)[k]? = some c) (ic : i ∈ c) :
    b.rpc ids i = if b.up k then some k else none := by
  have n : (chunks batchSize ids).flatten.Nodup := by rwa [chunks_flatten (by decide)]
  cases e : b.rpc ids i with
  | some j =>
    obtain ⟨u, d, hd, id_⟩ := rpc_carried e
    rw [chunk_unique n hk hd ic id_]; simp [u]
  | none => simp [rpc_none.1 e k c hk ic]

/-- Batches equal single evaluation when the RPCs return and look up the same facts for the post.
Both conditions are needed. See `batches_can_differ`. -/
theorem batch_equals_single (b : Backend) (l : SafetyLevel) {ids : List Nat} {i : Nat} (m : i ∈ ids)
    (up : ∀ k, b.up k = true) (same : ∀ k, b.facts k i = b.facts 0 i) :
    callVf (b.send l) ids i = callVf (b.send l) [i] i := by
  have single (js : List Nat) (hj : i ∈ js) :
      callVf (b.send l) js i = some (some (seen (verdictOn l (b.facts 0 i)))) := by
    rw [backend_exact]
    cases e : b.rpc js i with
    | some k => simp only [same k]
    | none =>
      obtain ⟨c, mc, ic⟩ := mem_chunks.2 hj
      obtain ⟨k, hk⟩ := List.getElem?_of_mem mc
      have := rpc_none.1 e k c hk ic
      rw [up] at this; cases this
  rw [single ids m, single [i] (by simp)]

/-! ### What the answer means at a ranking level -/

/-- The post did not resolve, or a drop rule of the level applies to the values that were present. -/
def Blocked (l : SafetyLevel) (h : Option Hydrated) : Prop :=
  ∀ c, h = some (.Resolved c) →
    ∃ r ∈ l.rules.user ++ l.rules.post, r.withholds = true ∧ r.fires c = true

theorem blocked_iff {l : SafetyLevel} (hl : l ∈ rankingLevels) {h : Option Hydrated}
    (q : ∀ c, h = some (.Resolved c) → c.quote = none) :
    callerDrops (seen (verdictOn l h)).action = true ↔ Blocked l h := by
  rw [caller_drops]
  match h with
  | none => exact ⟨fun _ c e => (by cases e), fun _ => rfl⟩
  | some (.Unresolved a b d) =>
    exact ⟨fun _ c e => (by cases e), fun _ => by cases b <;> cases d <;> rfl⟩
  | some (.Resolved c) =>
    have := withheld_iff (ranking_plain hl) (q c rfl)
    exact ⟨fun k d e => by cases e; exact this.1 k, fun k => this.2 (k c rfl)⟩

/-- On the same facts, whatever `TimelineHome` blocks, recommendations block. -/
theorem home_blocks_less {h : Option Hydrated} (k : Blocked .TimelineHome h) :
    Blocked .TimelineHomeRecommendations h := by
  intro c e
  obtain ⟨r, m, w⟩ := k c e
  obtain ⟨⟨us, u⟩, ps, p⟩ := home_prefix
  refine ⟨r, ?_, w⟩
  simp only [SafetyLevel.rules, u, p, List.mem_append] at m ⊢
  rcases m with m | m
  · exact .inl (.inl m)
  · exact .inr (.inl m)

/-! ## `evaluate_tweets`: chunks that keep a quote next to its outer post -/

/-- One `TweetData`. `outer` is the outer post's ID when the entry has a quote context. -/
structure Entry where
  id : Nat
  outer : Option Nat := none
  deriving DecidableEq, Repr

/-- The first entry that sends this post by itself. -/
def standaloneAt (ts : List Entry) (id : Nat) : Option Nat :=
  ts.findIdx? fun t => t.outer.isNone && t.id == id

/-- The entry whose group entry `i` joins: its outer if that was sent, and otherwise itself. -/
def leadOf (ts : List Entry) (i : Nat) : Nat :=
  ((ts[i]?.bind (·.outer)).bind (standaloneAt ts)).getD i

/-- A lead entry and the quotes that follow it. -/
abbrev Group := Nat × List Nat

/-- Add entry `i` to the group that `o` leads. The lead is there already. -/
def grow (o i : Nat) (g : Group) : Group := if g.1 = o ∧ i ≠ o then (g.1, g.2 ++ [i]) else g

def join (ts : List Entry) (gs : List Group) (i : Nat) : List Group :=
  let o := leadOf ts i
  if gs.any (·.1 == o) then gs.map (grow o i)
  else gs ++ [(o, if i = o then [] else [i])]

def groups (ts : List Entry) : List Group := (List.range ts.length).foldl (join ts) []

/-- A group with 50 or more quotes is split, and each part repeats the lead. -/
def pack (cs : List (List Nat)) (g : Group) : List (List Nat) :=
  if batchSize ≤ g.2.length then cs ++ (chunks (batchSize - 1) g.2).map (g.1 :: ·)
  else match cs.getLast? with
    | some l => if l.length + (1 + g.2.length) ≤ batchSize then cs.dropLast ++ [l ++ g.1 :: g.2]
        else cs ++ [g.1 :: g.2]
    | none => cs ++ [g.1 :: g.2]

/-- `plan_evaluate_chunks`: the entries that each RPC carries, by position. -/
def plan (ts : List Entry) : List (List Nat) :=
  if ts.all (·.outer.isNone) then chunks batchSize (List.range ts.length)
  else (groups ts).foldl pack []

theorem standalone_spec {ts : List Entry} {id j : Nat} (h : standaloneAt ts id = some j) :
    ∃ t, ts[j]? = some t ∧ t.outer = none ∧ t.id = id := by
  obtain ⟨hj, p, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨ts[j], List.getElem?_eq_getElem hj, by simpa using p⟩

theorem lead_range {ts : List Entry} {i : Nat} (h : i < ts.length) : leadOf ts i < ts.length := by
  unfold leadOf
  cases e : (ts[i]?.bind (·.outer)).bind (standaloneAt ts) with
  | none => exact h
  | some j =>
    obtain ⟨id, _, hj⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨t, ht, _⟩ := standalone_spec hj
    exact (List.getElem?_eq_some_iff.1 ht).1

theorem lead_lead (ts : List Entry) (i : Nat) : leadOf ts (leadOf ts i) = leadOf ts i := by
  unfold leadOf
  cases e : (ts[i]?.bind (·.outer)).bind (standaloneAt ts) with
  | none => simp [e]
  | some j =>
    obtain ⟨id, _, hj⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨t, ht, o, _⟩ := standalone_spec hj
    simp [ht, o]

/-- An entry is in a group as its lead or as one of its quotes. -/
def Group.has (g : Group) (i : Nat) : Prop := i = g.1 ∨ i ∈ g.2

theorem grow_has (o n : Nat) (g : Group) (i : Nat) : (grow o n g).1 = g.1 ∧
    ((grow o n g).has i ↔ g.has i ∨ (g.1 = o ∧ n ≠ o) ∧ i = n) := by
  unfold grow
  by_cases c : g.1 = o ∧ n ≠ o
  · rw [ite_eq_left c]; simp [Group.has, c, or_assoc]
  · rw [ite_eq_right c]; simp [c]

theorem groups_spec (ts : List Entry) :
    (∀ i < ts.length, ∃ g ∈ groups ts, g.has i) ∧
    ∀ g ∈ groups ts, ∀ i, g.has i → i < ts.length ∧ leadOf ts i = g.1 := by
  suffices ∀ n ≤ ts.length, (∀ i < n, ∃ g ∈ (List.range n).foldl (join ts) [], g.has i) ∧
      ∀ g ∈ (List.range n).foldl (join ts) [], ∀ i, g.has i → i < ts.length ∧ leadOf ts i = g.1 from
    this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    obtain ⟨cover, own⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (join ts) [] = gs at cover own
    have ln := lead_range (ts := ts) (i := n) (by omega)
    have ll := lead_lead ts n
    unfold join
    generalize ho : leadOf ts n = o at ln ll
    simp only
    split
    · next h =>
      simp only [List.any_eq_true, beq_iff_eq] at h
      obtain ⟨g0, m0, e0⟩ := h
      constructor
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · obtain ⟨g, m, h⟩ := cover i hi
          exact ⟨_, List.mem_map_of_mem m, (grow_has ..).2.2 (.inl h)⟩
        · refine ⟨_, List.mem_map_of_mem m0, (grow_has ..).2.2 ?_⟩
          by_cases c : i = o
          · exact .inl (.inl (c.trans e0.symm))
          · exact .inr ⟨⟨e0, c⟩, rfl⟩
      · intro g' m i h
        obtain ⟨g, mg, rfl⟩ := List.mem_map.1 m
        rw [(grow_has o n g i).1]
        rcases (grow_has ..).2.1 h with h | ⟨⟨c, _⟩, rfl⟩
        · exact own g mg i h
        · exact ⟨by omega, ho.trans c.symm⟩
    · constructor
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · obtain ⟨g, m, h⟩ := cover i hi
          exact ⟨g, List.mem_append_left _ m, h⟩
        · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          by_cases c : i = o <;> simp [c, Group.has]
      · intro g m i h
        rcases List.mem_append.1 m with m | m
        · exact own g m i h
        · rw [List.mem_singleton] at m
          subst m
          simp only [Group.has] at h
          rcases h with rfl | h
          · exact ⟨ln, ll⟩
          · by_cases c : n = o <;> simp only [c, ite_true, ite_false] at h
            · cases h
            · rw [List.mem_singleton] at h; subst h; exact ⟨by omega, ho⟩

theorem mem_chunks' {α} {n : Nat} (h : n ≠ 0) {xs : List α} {i : α} :
    (∃ c ∈ chunks n xs, i ∈ c) ↔ i ∈ xs := by
  rw [← List.mem_flatten, chunks_flatten h]

/-- What packing keeps: every chunk is between 1 and 50 long, every member of a group is in a chunk
that also has its lead, and nothing else is sent. -/
theorem pack_spec (gs : List Group) (cs : List (List Nat))
    (size : ∀ c ∈ cs, 0 < c.length ∧ c.length ≤ batchSize) :
    let out := gs.foldl pack cs
    (∀ c ∈ out, 0 < c.length ∧ c.length ≤ batchSize) ∧
    (∀ i, (∃ c ∈ out, i ∈ c) ↔ (∃ c ∈ cs, i ∈ c) ∨ ∃ g ∈ gs, g.has i) ∧
    ∀ c ∈ out, ∀ i ∈ c, (∃ d ∈ cs, i ∈ d ∧ ∀ j ∈ d, j ∈ c) ∨ ∃ g ∈ gs, g.has i ∧ g.1 ∈ c := by
  induction gs generalizing cs with
  | nil =>
    refine ⟨size, fun i => by simp, fun c m i h => .inl ⟨c, m, h, fun _ => id⟩⟩
  | cons g gs ih =>
    have one : (∀ c ∈ pack cs g, 0 < c.length ∧ c.length ≤ batchSize) ∧
        (∀ i, (∃ c ∈ pack cs g, i ∈ c) ↔ (∃ c ∈ cs, i ∈ c) ∨ g.has i) ∧
        ∀ c ∈ pack cs g, ∀ i ∈ c, (∃ d ∈ cs, i ∈ d ∧ ∀ j ∈ d, j ∈ c) ∨ g.has i ∧ g.1 ∈ c := by
      have add (k : g.2.length < batchSize) :
          (∀ c ∈ cs ++ [g.1 :: g.2], 0 < c.length ∧ c.length ≤ batchSize) ∧
          (∀ i, (∃ c ∈ cs ++ [g.1 :: g.2], i ∈ c) ↔ (∃ c ∈ cs, i ∈ c) ∨ g.has i) ∧
          ∀ c ∈ cs ++ [g.1 :: g.2], ∀ i ∈ c,
            (∃ d ∈ cs, i ∈ d ∧ ∀ j ∈ d, j ∈ c) ∨ g.has i ∧ g.1 ∈ c := by
        refine ⟨?_, ?_, ?_⟩
        · intro c m
          rcases List.mem_append.1 m with m | m
          · exact size c m
          · rw [List.mem_singleton.1 m, List.length_cons]; omega
        · intro i
          simp [or_and_right, exists_or, Group.has]
        · intro c m i h
          rcases List.mem_append.1 m with m | m
          · exact .inl ⟨c, m, h, fun _ => id⟩
          · rw [List.mem_singleton] at m; subst m
            exact .inr ⟨List.mem_cons.1 h, List.mem_cons_self⟩
      unfold pack
      split
      · next big =>
        have pos : g.2 ≠ [] := by intro e; rw [e] at big; simp [batchSize] at big
        have nz : batchSize - 1 ≠ 0 := by decide
        refine ⟨?_, ?_, ?_⟩
        · intro c m
          rcases List.mem_append.1 m with m | m
          · exact size c m
          · obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
            have := (chunks_size _ g.2 d md).1
            simp only [List.length_cons, batchSize] at this ⊢; omega
        · intro i
          have := mem_chunks' nz (xs := g.2) (i := i)
          constructor
          · rintro ⟨c, m, h⟩
            rcases List.mem_append.1 m with m | m
            · exact .inl ⟨c, m, h⟩
            · obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
              rcases List.mem_cons.1 h with h | h
              · exact .inr (.inl h)
              · exact .inr (.inr (this.1 ⟨d, md, h⟩))
          · rintro (⟨c, m, h⟩ | h | h)
            · exact ⟨c, List.mem_append_left _ m, h⟩
            · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ pos
              obtain ⟨d, md, _⟩ := (mem_chunks' nz).2 hj
              exact ⟨g.1 :: d, List.mem_append_right _ (List.mem_map_of_mem md), h ▸ List.mem_cons_self⟩
            · obtain ⟨d, md, hd⟩ := this.2 h
              exact ⟨g.1 :: d, List.mem_append_right _ (List.mem_map_of_mem md),
                List.mem_cons_of_mem _ hd⟩
        · intro c m i h
          rcases List.mem_append.1 m with m | m
          · exact .inl ⟨c, m, h, fun _ => id⟩
          · obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
            refine .inr ⟨?_, List.mem_cons_self⟩
            rcases List.mem_cons.1 h with h | h
            · exact .inl h
            · exact .inr ((mem_chunks' nz).1 ⟨d, md, h⟩)
      · next small =>
        have small := Nat.lt_of_not_le small
        split
        · next l hl =>
          split
          · next room =>
            have e : cs = cs.dropLast ++ [l] := by
              have ne : cs ≠ [] := by intro h; simp [h] at hl
              have := List.dropLast_concat_getLast ne
              rw [List.getLast?_eq_some_getLast ne] at hl
              rw [Option.some.inj hl] at this; exact this.symm
            generalize cs.dropLast = ds at e
            subst e
            refine ⟨?_, ?_, ?_⟩
            · intro c m
              rcases List.mem_append.1 m with m | m
              · exact size c (List.mem_append_left _ m)
              · rw [List.mem_singleton.1 m]
                simp only [List.length_append, List.length_cons]; omega
            · intro i
              simp [or_and_right, exists_or, Group.has, or_assoc]
            · intro c m i h
              rcases List.mem_append.1 m with m | m
              · exact .inl ⟨c, List.mem_append_left _ m, h, fun _ => id⟩
              · rw [List.mem_singleton] at m; subst m
                rcases List.mem_append.1 h with h | h
                · exact .inl ⟨l, List.mem_append_right _ (List.mem_singleton_self _), h,
                    fun _ => List.mem_append_left _⟩
                · exact .inr ⟨List.mem_cons.1 h, List.mem_append_right _ List.mem_cons_self⟩
          · exact add small
        · exact add small
    obtain ⟨s, c, l⟩ := ih (pack cs g) one.1
    refine ⟨s, fun i => ?_, fun a m i h => ?_⟩
    · rw [List.foldl_cons, c, one.2.1]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
    · rcases l a m i h with ⟨d, md, hd, sub⟩ | ⟨g', m', r⟩
      · rcases one.2.2 d md i hd with ⟨b, mb, hb, sb⟩ | ⟨r, k⟩
        · exact .inl ⟨b, mb, hb, fun j hj => sub j (sb j hj)⟩
        · exact .inr ⟨g, List.mem_cons_self, r, sub _ k⟩
      · exact .inr ⟨g', List.mem_cons_of_mem _ m', r⟩

/-- Every RPC carries between 1 and 50 entries. -/
theorem plan_size (ts : List Entry) : ∀ c ∈ plan ts, 0 < c.length ∧ c.length ≤ batchSize := by
  unfold plan
  split
  · intro c m
    have := chunks_size _ _ c m
    exact ⟨List.length_pos_iff.2 this.2, this.1⟩
  · exact (pack_spec (groups ts) [] (by simp)).1

/-- The RPCs carry every entry and nothing else, so "missed a request index" cannot happen. -/
theorem plan_covers (ts : List Entry) (i : Nat) : (∃ c ∈ plan ts, i ∈ c) ↔ i < ts.length := by
  unfold plan
  split
  · rw [mem_chunks' (by decide), List.mem_range]
  · rw [(pack_spec (groups ts) [] (by simp)).2.1]
    simp only [List.not_mem_nil, false_and, exists_false, false_or]
    have := groups_spec ts
    exact ⟨fun ⟨g, m, h⟩ => (this.2 g m i h).1, this.1 i⟩

/-- An RPC that carries a quote also carries its outer post, if the caller sent the outer post by
itself. This holds even when the quotes of one post do not fit in one RPC. -/
theorem quote_with_outer (ts : List Entry) {c : List Nat} (m : c ∈ plan ts) {i o j : Nat} (h : i ∈ c)
    (q : ts[i]?.bind (·.outer) = some o) (s : standaloneAt ts o = some j) : j ∈ c := by
  have e : leadOf ts i = j := by simp [leadOf, q, s]
  unfold plan at m
  split at m
  · next none =>
    obtain ⟨t, ht, k⟩ := Option.bind_eq_some_iff.1 q
    have := List.all_eq_true.1 none t (List.mem_of_getElem? ht)
    simp [k] at this
  · rcases (pack_spec (groups ts) [] (by simp)).2.2 c m i h with ⟨_, m, _⟩ | ⟨g, mg, hg, k⟩
    · cases m
    · rw [← e, ((groups_spec ts).2 g mg i hg).2]; exact k

/-! ### Joining the answers -/

/-- `try_join_all` over the RPCs, each checked by `decode_exact`. One failure fails the call. -/
def gather {α β} (reply : Nat → List Nat → Option (List α)) (decode : α → Option β) :
    List (List Nat × Nat) → Option (List (List Nat × List β))
  | [] => some []
  | p :: ps => do
    let r ← reply p.2 p.1
    let r ← decodeExact p.1.length r decode
    let rs ← gather reply decode ps
    return (p.1, r) :: rs

/-- `get_or_insert` in RPC order: the first answer for a position stands. -/
def firstFor {β} (rs : List (List Nat × List β)) (i : Nat) : Option β :=
  rs.findSome? fun p => ((p.1.zip p.2).find? (·.1 == i)).map (·.2)

/-- `evaluate_tweets` after its empty check. -/
def evaluateTweets {α β} (reply : Nat → List Nat → Option (List α)) (decode : α → Option β)
    (ts : List Entry) : Option (List β) := do
  let rs ← gather reply decode (plan ts).zipIdx
  (List.range ts.length).mapM (firstFor rs)

theorem gather_some {α β} {reply : Nat → List Nat → Option (List α)} {decode : α → Option β}
    {ps rs} (h : gather reply decode ps = some rs) :
    rs.map (·.1) = ps.map (·.1) ∧ ∀ q ∈ rs, ∃ p ∈ ps, q.1 = p.1 ∧
      (reply p.2 p.1).bind (decodeExact p.1.length · decode) = some q.2 := by
  induction ps generalizing rs with
  | nil => cases h; simp
  | cons p ps ih =>
    simp only [gather, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, h1, r', h2, rs', h3, rfl⟩ := h
    have := ih h3
    refine ⟨by simp [this.1], fun q m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨p, List.mem_cons_self, rfl, by simp [h1, h2]⟩
    · obtain ⟨p', m', r⟩ := this.2 q m
      exact ⟨p', List.mem_cons_of_mem _ m', r⟩

theorem gather_none {α β} {reply : Nat → List Nat → Option (List α)} {decode : α → Option β}
    {ps} : gather reply decode ps = none ↔
      ∃ p ∈ ps, (reply p.2 p.1).bind (decodeExact p.1.length · decode) = none := by
  induction ps with
  | nil => simp [gather]
  | cons p ps ih =>
    simp only [List.mem_cons, exists_eq_or_imp, ← ih, gather]
    cases reply p.2 p.1 with
    | none => simp
    | some r =>
      cases h : decodeExact p.1.length r decode with
      | none => simp [h]
      | some r' => cases gather reply decode ps <;> simp [h]

theorem mapM_get {α β} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ i : Nat, xs[i]?.bind f = ys[i]? := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := by simpa using h
    subst this; simp
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, h1, ys', h2, rfl⟩ := h
    have := ih h2
    refine ⟨by simp [this.1], fun i => ?_⟩
    cases i with
    | zero => simpa using h1
    | succ i => simpa using this.2 i

/-- The call fails exactly when some RPC fails, returns the wrong number of results, or returns one
that does not decode. No other part of the planning can make it fail. -/
theorem evaluate_fails {α β} (reply : Nat → List Nat → Option (List α)) (decode : α → Option β)
    (ts : List Entry) : evaluateTweets reply decode ts = none ↔
      ∃ k c, (plan ts)[k]? = some c ∧ (reply k c).bind (decodeExact c.length · decode) = none := by
  have e : (∃ p ∈ (plan ts).zipIdx, (reply p.2 p.1).bind (decodeExact p.1.length · decode) = none) ↔
      ∃ k c, (plan ts)[k]? = some c ∧ (reply k c).bind (decodeExact c.length · decode) = none := by
    constructor
    · rintro ⟨p, m, h⟩; exact ⟨p.2, p.1, List.mem_zipIdx_iff_getElem?.1 m, h⟩
    · rintro ⟨k, c, m, h⟩; exact ⟨(c, k), List.mem_zipIdx_iff_getElem?.2 m, h⟩
  rw [← e, ← gather_none, evaluateTweets]
  cases h : gather reply decode (plan ts).zipIdx with
  | none => simp
  | some rs =>
    simp only [Option.bind_eq_bind, Option.bind_some, reduceCtorEq, iff_false]
    have ⟨s, sp⟩ := gather_some h
    have some_ (i : Nat) (hi : i < ts.length) : (firstFor rs i).isSome := by
      obtain ⟨c, mc, ic⟩ := (plan_covers ts i).2 hi
      have : c ∈ rs.map (·.1) := by
        rw [s, List.zipIdx_map_fst]; exact mc
      obtain ⟨q, mq, rfl⟩ := List.mem_map.1 this
      obtain ⟨p, _, e, d⟩ := sp q mq
      obtain ⟨r, _, d⟩ := Option.bind_eq_some_iff.1 d
      have len := decode_exact_length d
      rw [← e] at len
      rw [firstFor, List.findSome?_isSome_iff]
      refine ⟨q, mq, ?_⟩
      rw [Option.isSome_map, List.find?_isSome]
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem ic
      refine ⟨(q.1[j], q.2[j]'(by omega)), List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩, ?_⟩
      simp [ej]
    intro bad
    have all : ∀ (xs : List Nat), (∀ i ∈ xs, (firstFor rs i).isSome) →
        xs.mapM (firstFor rs) ≠ none := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro h
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
        have := ih fun i m => h i (List.mem_cons_of_mem _ m)
        cases k : xs.mapM (firstFor rs) with
        | none => exact absurd k this
        | some ys => simp [hy, k]
    exact all _ (fun i m => some_ i (List.mem_range.1 m)) bad

/-- When it succeeds there is one result for each entry, in request order. Each was decoded from the
matching position of an RPC that carried the entry. -/
theorem evaluate_aligned {α β} {reply : Nat → List Nat → Option (List α)} {decode : α → Option β}
    {ts : List Entry} {out : List β} (h : evaluateTweets reply decode ts = some out) :
    out.length = ts.length ∧ ∀ i < ts.length, ∃ (k : Nat) (c : List Nat) (r : List β) (j : Nat),
      (plan ts)[k]? = some c ∧ (reply k c).bind (decodeExact c.length · decode) = some r ∧
      c[j]? = some i ∧ r[j]? = out[i]? := by
  simp only [evaluateTweets, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨rs, g, m⟩ := h
  have ⟨l, v⟩ := mapM_get m
  refine ⟨by simpa using l, fun i hi => ?_⟩
  have v := v i
  rw [List.getElem?_range hi, Option.bind_some] at v
  have : i < out.length := by rw [l]; simpa using hi
  rw [List.getElem?_eq_getElem this] at v
  obtain ⟨q, mq, e⟩ := List.exists_of_findSome?_eq_some v
  obtain ⟨⟨a, b⟩, f, eb⟩ := Option.map_eq_some_iff.1 e
  have ea := List.find?_some f
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some f)
  rw [List.getElem?_zip_eq_some] at hj
  simp only [beq_iff_eq] at ea eb
  obtain ⟨p, mp, e1, d⟩ := (gather_some g).2 q mq
  refine ⟨p.2, p.1, q.2, j, List.mem_zipIdx_iff_getElem?.1 mp, d, ?_, ?_⟩
  · rw [← e1, hj.1, ea]
  · rw [hj.2, List.getElem?_eq_getElem this, eb]

/-! ### Search -/

/-- `filter_search` after its empty and `FILTER_NONE` checks. -/
def filterSearch {α β} (reply : Nat → List Nat → Option (List α)) (decode : α → Option β)
    (ids : List Nat) : Option (List β) :=
  (gather reply decode (chunks batchSize ids).zipIdx).map fun rs => (rs.map (·.2)).flatten

theorem gather_lengths {α β} {reply : Nat → List Nat → Option (List α)} {decode : α → Option β}
    {ps rs} (h : gather reply decode ps = some rs) :
    (rs.map (·.2)).flatten.length = (ps.map (·.1)).flatten.length := by
  rw [← (gather_some h).1, List.length_flatten, List.length_flatten, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun q m => ?_
  obtain ⟨p, _, e, d⟩ := (gather_some h).2 q m
  obtain ⟨r, _, d⟩ := Option.bind_eq_some_iff.1 d
  simp [decode_exact_length d, e]

/-- Search has no per-post error. It gives one outcome for each post, or fails as a whole. -/
theorem search_all_or_nothing {α β} (reply : Nat → List Nat → Option (List α))
    (decode : α → Option β) (ids : List Nat) :
    (∀ out, filterSearch reply decode ids = some out → out.length = ids.length) ∧
    (filterSearch reply decode ids = none ↔ ∃ k c, (chunks batchSize ids)[k]? = some c ∧
      (reply k c).bind (decodeExact c.length · decode) = none) := by
  constructor
  · intro out h
    obtain ⟨rs, g, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [gather_lengths g, List.zipIdx_map_fst, chunks_flatten (by decide)]
  · rw [filterSearch, Option.map_eq_none_iff, gather_none]
    constructor
    · rintro ⟨p, m, h⟩; exact ⟨p.2, p.1, List.mem_zipIdx_iff_getElem?.1 m, h⟩
    · rintro ⟨k, c, m, h⟩; exact ⟨(c, k), List.mem_zipIdx_iff_getElem?.2 m, h⟩

/-! ## Missing rows, missing actions and failed calls -/

theorem lastOf_append (xs ys : List (Nat × Visibility)) (i : Nat) :
    lastOf (xs ++ ys) i = (lastOf ys i).or (lastOf xs i) := by
  simp only [lastOf, List.reverse_append, List.find?_append]
  cases ys.reverse.find? (·.1 == i) <;> rfl

theorem lastOf_rows (ws : List Wire) (i : Nat) :
    lastOf (ws.map fun w => (w.id, w.visibility)) i =
      (ws.reverse.find? (·.id == i)).map Wire.visibility := by
  simp [lastOf, ← List.map_reverse, List.find?_map, Function.comp_def]

/-- One answered RPC gives a post its last row. A post with no row is not evaluated. -/
theorem last_row (c : List Nat) (ws : List Wire) {i : Nat} (h : i ∈ c) :
    lastOf (chunkResults c ws) i =
      some (((ws.reverse.find? (·.id == i)).map Wire.visibility).getD unanswered) := by
  have has : (ws.reverse.find? (·.id == i)) = none ↔ i ∉ ws.map (·.id) := by
    simp only [List.find?_eq_none, List.mem_reverse, beq_iff_eq, List.mem_map, not_exists, not_and]
  unfold chunkResults
  split
  · next e =>
    rw [lastOf_rows]
    cases k : ws.reverse.find? (·.id == i) with
    | some w => rfl
    | none => exact absurd (e ▸ h) (has.1 k)
  · rw [lastOf_append, lastOf_rows, ← List.filter_reverse, List.find?_filter]
    have p : (fun w : Wire => decide (c.contains w.id = true ∧ (w.id == i) = true)) =
        fun w => w.id == i := by
      funext w
      by_cases e : w.id = i <;> simp [e, h]
    rw [p]
    cases k : ws.reverse.find? (·.id == i) with
    | some w =>
      have : lastOf ((c.filter fun i => !(ws.map (·.id)).contains i).map (·, unanswered)) i =
          none := by
        rw [← Option.not_isSome_iff_eq_none, lastOf_isSome]
        have m : i ∈ ws.map (·.id) := by
          have := (not_congr has).1 (by simp [k]); exact Classical.not_not.1 this
        simp only [List.map_map, Function.comp_def, List.map_id', List.mem_filter, not_and]
        intro _; rw [List.contains_iff_mem.2 m]; decide
      rw [this]; rfl
    | none =>
      have m := has.1 k
      rw [lastOf_map (fun _ => unanswered)]
      · rfl
      · have m : (ws.map (·.id)).contains i = false := by
          rw [← Bool.not_eq_true, List.contains_iff_mem]; exact m
        exact List.mem_filter.2 ⟨h, by rw [m]; rfl⟩

/-- The whole client for one post, when no ID is repeated. It reads the one RPC that carried the
post: an error if that RPC failed, and otherwise the post's last row, or `NotEvaluated` without one. -/
theorem client_reads (send : Nat → List Nat → Reply) {ids : List Nat} (h : ids.Nodup) {i k : Nat}
    {c : List Nat} (hk : (chunks batchSize ids)[k]? = some c) (ic : i ∈ c) :
    callVf send ids i = some ((send k c).map fun ws =>
      ((ws.reverse.find? (·.id == i)).map Wire.visibility).getD unanswered) := by
  have n : (chunks batchSize ids).flatten.Nodup := by rwa [chunks_flatten (by decide)]
  have mem : i ∈ ids := mem_chunks.1 ⟨c, List.mem_of_getElem? hk, ic⟩
  have only {p : List Nat × Nat} (m : p ∈ rpcs ids) (ip : i ∈ p.1) : p = (c, k) := by
    have m := List.mem_zipIdx_iff_getElem?.1 m
    have e := chunk_unique n m hk ip ic
    rw [e, hk] at m
    exact Prod.ext (Option.some.inj m).symm e
  rw [call_exact]
  cases a : answeredBy send (rpcs ids) i with
  | some p =>
    have m := List.mem_of_find?_eq_some a
    have s := List.find?_some a
    simp only [Bool.and_eq_true, List.contains_iff_mem] at s
    cases only (List.mem_reverse.1 m) s.1
    obtain ⟨ws, e⟩ := Option.isSome_iff_exists.1 s.2
    simp only at e
    simp only [e, Option.getD_some, last_row c ws ic, Option.map_some]
  | none =>
    have := List.find?_eq_none.1 a (c, k)
      (List.mem_reverse.2 (List.mem_zipIdx_iff_getElem?.2 hk))
    simp only [List.contains_iff_mem.2 ic, Bool.true_and, Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    simp [mem, this]

/-- A row with no action, or with one this client does not know, is dropped like an unevaluated post.
A missing row is too. A failed RPC is not: it leaves an error. -/
theorem defaults_drop (i : Nat) (r) :
    callerDrops (Wire.visibility ⟨i, none, r⟩).action = true ∧
    callerDrops (Wire.visibility ⟨i, some none, r⟩).action = true ∧
    callerDrops unanswered.action = true := ⟨rfl, rfl, rfl⟩

/-- Client conversion keeps every action it knows and reads anything else as `NotEvaluated`. The
reason Home Mixer stores is empty only for `Allow`, and an interstitial always has a safety result. -/
theorem conversion_keeps (w : Wire) :
    w.visibility.action = (match w.action with | some (some a) => a | _ => .NotEvaluated) ∧
    (w.visibility.toReason = none → w.visibility.action = .Allow) ∧
    (w.visibility.action = .Interstitial → ∃ r a, w.visibility.toReason = some (.SafetyResult r a)) := by
  refine ⟨by rcases w with ⟨_, _ | _ | _, _⟩ <;> rfl, ?_⟩
  generalize w.visibility = v
  obtain ⟨a, r⟩ := v
  rcases r with _ | r
  · cases a <;> simp [Visibility.toReason]
  · cases r <;> cases a <;> simp [Visibility.toReason]

/-- One reply for the first RPC and another for the rest, whatever they carry. -/
def twoReplies (first rest : Option Act) : Nat → List Nat → Reply := fun k c =>
  (if k = 0 then first else rest).map fun a => c.map fun i => ⟨i, some (some a), none⟩

/-- Two chunks of one call can hold the same IDs and still end differently. One failure does not
matter while the other answers. If both answer, the later chunk stands. -/
theorem equal_chunks_differ :
    let ids := List.replicate 100 7
    let read := fun a b => (callVf (twoReplies a b) ids 7).map (·.map (·.action))
    (chunks batchSize ids)[0]? = (chunks batchSize ids)[1]? ∧
    read none (some .Allow) = some (some .Allow) ∧ read (some .Allow) none = some (some .Allow) ∧
    read (some .Drop) (some .Allow) = some (some .Allow) ∧
    read (some .Allow) (some .Drop) = some (some .Drop) ∧ read none none = some none := by
  decide +kernel

/-! ### Outcomes of the notification and search endpoints -/

/-- The `outcome` oneof. A drop reason is a number on the wire. -/
inductive OutcomeWire | Allowed | Dropped (reason : Option Int) | NotFound | Failed
  deriving DecidableEq, Repr

/-- `SearchOutcome::decode` and `NotificationOutcome::decode`. `named` says which numbers this build
of the client has a reason for. `NotFound` exists for search only. -/
def decodeOutcome (named : Int → Bool) : Option OutcomeWire → Option OutcomeWire
  | some (.Dropped r) => some (.Dropped (r.map fun n => if named n then n else 0))
  | o => o

/-- A reason that the client does not know still drops the post. Only a missing outcome is an error,
and by `search_all_or_nothing` that error fails every post in the call. -/
theorem outcome_kept (named : Int → Bool) (o : Option OutcomeWire) :
    (decodeOutcome named o = none ↔ o = none) ∧
    (decodeOutcome named o = some .Allowed ↔ o = some .Allowed) ∧
    ((∃ r, decodeOutcome named o = some (.Dropped r)) ↔ ∃ r, o = some (.Dropped r)) := by
  rcases o with _ | _ | _ | _ | _ <;> simp [decodeOutcome]

/-! ## Home Mixer's two visibility hydrators -/

/-- The candidate fields they read. `inNetwork` has the default for a missing value applied. -/
structure Row where
  id : Nat
  inNetwork : Bool := false
  ancestors : List Nat := []
  tombstones : List Nat := []
  quoted : Option Nat := none
  retweeted : Option Nat := none
  deriving DecidableEq, Repr

/-- `ForYou` is `VFCandidateHydrator`, which For You, Ranked Following and Scored Posts share.
`Following` is `VFFollowingCandidateHydrator`. -/
inductive Feed | ForYou | Following
  deriving DecidableEq, Repr

def Row.homeIds (c : Row) : List Nat := (if c.inNetwork then [c.id] else []) ++ c.retweeted.toList
def Row.otherIds (c : Row) : List Nat :=
  (if c.inNetwork then [] else [c.id]) ++ c.ancestors ++ c.quoted.toList
def Row.allIds (c : Row) : List Nat :=
  c.id :: c.ancestors ++ c.quoted.toList ++ c.retweeted.toList
/-- The other posts whose verdict can remove this one. -/
def Row.attached (c : Row) : List Nat :=
  c.ancestors.filter (!c.tombstones.contains ·) ++ c.quoted.toList ++ c.retweeted.toList

def insertId (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i < j then i :: j :: js else if i = j then j :: js else j :: insertId i js
/-- `sort_unstable` and `dedup`. -/
def uniq (ids : List Nat) : List Nat := ids.foldr insertId []

/-- The IDs a hydrator asks for at each level. Neither uses a third level. -/
def asks (f : Feed) (l : SafetyLevel) (rows : List Row) : List Nat :=
  match f, l with
  | .ForYou, .TimelineHome => uniq (rows.flatMap Row.homeIds)
  | .ForYou, .TimelineHomeRecommendations => uniq (rows.flatMap Row.otherIds)
  | .Following, .TimelineHome => uniq (rows.flatMap Row.allIds)
  | _, _ => []

/-- `all_results`. The `TimelineHome` answers are inserted last, errors included. -/
def results (f : Feed) (send : SafetyLevel → Nat → List Nat → Reply) (rows : List Row) : Answers :=
  fun i => (callVf (send .TimelineHome) (asks f .TimelineHome rows) i).or
    (callVf (send .TimelineHomeRecommendations) (asks f .TimelineHomeRecommendations rows) i)

/-- `Some(Ok(v))` with an action that `should_drop_action` accepts. -/
def blocks : Option (Option Visibility) → Bool
  | some (some v) => callerDrops v.action
  | _ => false

/-- `should_drop_ancillary`. -/
def dropAncillary (m : Answers) (c : Row) : Bool :=
  (c.ancestors.any fun a => !c.tombstones.contains a && blocks (m a)) ||
    c.quoted.any (fun i => blocks (m i)) || c.retweeted.any fun i => blocks (m i)

/-- What the hydrator writes: the action and `drop_ancillary_posts`. `none` leaves the candidate as
it was. -/
def hydrateRow (m : Answers) (c : Row) : Option (Option Act × Bool) :=
  match m c.id with
  | some none => none
  | r => some ((r.bind id).map (·.action), dropAncillary m c)

/-- `VFFilter` and `AncillaryVFFilter` on a candidate that had no visibility before. -/
def survives : Option (Option Act × Bool) → Bool
  | some (a, d) => !a.any callerDrops && !d
  | none => true

theorem insert_mem (i j : Nat) (js : List Nat) : j ∈ insertId i js ↔ j = i ∨ j ∈ js := by
  induction js with
  | nil => simp [insertId]
  | cons k ks ih =>
    unfold insertId
    split
    · simp
    · split
      · next e => simp [e]
      · simp only [List.mem_cons, ih]; grind
theorem uniq_mem (ids : List Nat) (i : Nat) : i ∈ uniq ids ↔ i ∈ ids := by
  induction ids with
  | nil => simp [uniq]
  | cons j js ih => simp only [uniq, List.foldr_cons, insert_mem] at *; simp [ih]
theorem uniq_sorted (ids : List Nat) : (uniq ids).Pairwise (· < ·) := by
  induction ids with
  | nil => simp [uniq]
  | cons i is ih =>
    show (insertId i (uniq is)).Pairwise _
    generalize uniq is = js at ih
    induction js with
    | nil => simp [insertId]
    | cons k ks ih2 =>
      have ⟨h1, h2⟩ := List.pairwise_cons.1 ih
      unfold insertId
      split
      · next lt =>
        refine List.pairwise_cons.2 ⟨fun a m => ?_, ih⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact lt
        · exact Nat.lt_trans lt (h1 a m)
      · split
        · exact ih
        · refine List.pairwise_cons.2 ⟨fun a m => ?_, ih2 h2⟩
          rcases (insert_mem ..).1 m with rfl | m
          · omega
          · exact h1 a m
theorem uniq_nodup (ids : List Nat) : (uniq ids).Nodup :=
  (uniq_sorted ids).imp fun h => Nat.ne_of_lt h

/-- Both hydrators remove repeats, so every post is in exactly one RPC at each level it is asked. -/
theorem asks_nodup (f : Feed) (l : SafetyLevel) (rows : List Row) : (asks f l rows).Nodup := by
  unfold asks; split <;> first | exact uniq_nodup _ | exact .nil

/-! ### Which level judges a post -/

/-- `TimelineHome` for a post that any row asks for there, and otherwise the stricter level. -/
def levelOf (f : Feed) (rows : List Row) (i : Nat) : SafetyLevel :=
  if i ∈ asks f .TimelineHome rows then .TimelineHome else .TimelineHomeRecommendations

theorem level_ranks (f : Feed) (rows : List Row) (i : Nat) : levelOf f rows i ∈ rankingLevels := by
  unfold levelOf; split <;> decide

theorem call_absent (send : Nat → List Nat → Reply) {ids : List Nat} {i : Nat} :
    callVf send ids i = none ↔ i ∉ ids := by
  rw [call_exact]
  cases h : answeredBy send (rpcs ids) i with
  | some p =>
    have m := List.mem_of_find?_eq_some h
    have s := List.find?_some h
    simp only [Bool.and_eq_true] at s
    have := mem_rpcs.1 (List.any_eq_true.2 ⟨p, List.mem_reverse.1 m, s.1⟩)
    simp [this]
  | none => by_cases k : i ∈ ids <;> simp [k]

/-- The merged map gives each post the answer of one level. An error at `TimelineHome` counts. -/
theorem results_level (f : Feed) (send : SafetyLevel → Nat → List Nat → Reply) (rows : List Row)
    (i : Nat) : results f send rows i =
      callVf (send (levelOf f rows i)) (asks f (levelOf f rows i) rows) i := by
  unfold results levelOf
  by_cases h : i ∈ asks f .TimelineHome rows
  · rw [ite_eq_left h]
    cases e : callVf (send .TimelineHome) (asks f .TimelineHome rows) i with
    | none => exact absurd h ((call_absent _).1 e)
    | some v => rfl
  · rw [ite_eq_right h, (call_absent _).2 h, Option.none_or]

/-- Following asks about every post at `TimelineHome`. -/
theorem following_level {rows : List Row} {c : Row} (h : c ∈ rows) {i : Nat}
    (m : i ∈ c.id :: c.attached) : levelOf .Following rows i = .TimelineHome := by
  have : i ∈ c.allIds := by
    simp only [Row.attached, Row.allIds, List.mem_cons, List.mem_append, List.mem_filter] at m ⊢
    grind
  rw [levelOf, ite_eq_left]
  exact (uniq_mem _ _).2 (List.mem_flatMap.2 ⟨c, h, this⟩)

/-- For You uses `TimelineHome` exactly for in-network candidates and for reposted originals. An
ancestor or a quoted post gets it only when another row asks for that same post there. -/
theorem for_you_level (rows : List Row) (i : Nat) : levelOf .ForYou rows i = .TimelineHome ↔
    ∃ c ∈ rows, (c.inNetwork = true ∧ i = c.id) ∨ c.retweeted = some i := by
  have : i ∈ asks .ForYou .TimelineHome rows ↔
      ∃ c ∈ rows, (c.inNetwork = true ∧ i = c.id) ∨ c.retweeted = some i := by
    show i ∈ uniq _ ↔ _
    rw [uniq_mem, List.mem_flatMap]
    constructor <;> rintro ⟨c, m, h⟩ <;> refine ⟨c, m, ?_⟩ <;>
      cases k : c.inNetwork <;> simp [Row.homeIds, k] at h ⊢ <;> exact h
  rw [← this, levelOf]
  split <;> simp_all

/-- Every post that a row depends on is asked for at its level. -/
theorem asked (f : Feed) {rows : List Row} {c : Row} (h : c ∈ rows) {i : Nat}
    (m : i ∈ c.id :: c.attached) : i ∈ asks f (levelOf f rows i) rows := by
  cases f with
  | Following =>
    have := following_level h m
    unfold levelOf at this ⊢
    split at this
    · next k => simp [k]
    · cases this
  | ForYou =>
    unfold levelOf
    split
    · assumption
    · next no =>
      show i ∈ uniq _
      rw [uniq_mem, List.mem_flatMap]
      refine ⟨c, h, ?_⟩
      have no : i ∉ c.homeIds := fun k => no ((uniq_mem _ _).2 (List.mem_flatMap.2 ⟨c, h, k⟩))
      simp only [Row.attached, Row.homeIds, Row.otherIds, List.mem_cons, List.mem_append,
        List.mem_filter, not_or] at m no ⊢
      rcases m with rfl | (m | m) | m
      · cases k : c.inNetwork with
        | false => simp
        | true => exact absurd (by simp [k]) no.1
      · exact .inl (.inr m.1)
      · exact .inr m
      · exact absurd m no.2

/-- What a row survives, on any answers at all. -/
theorem row_survives (m : Answers) (c : Row) : survives (hydrateRow m c) = true ↔
    m c.id = some none ∨ ∀ i ∈ c.id :: c.attached, blocks (m i) = false := by
  have anc : dropAncillary m c = false ↔ ∀ i ∈ c.attached, blocks (m i) = false := by
    have q (o : Option Nat) : o.any (fun i => blocks (m i)) = false ↔
        ∀ i, o = some i → blocks (m i) = false := by cases o <;> simp
    simp only [dropAncillary, Row.attached, Bool.or_eq_false_iff, q, List.mem_append,
      List.mem_filter, List.any_eq_false, Bool.and_eq_true, not_and, Bool.not_eq_true,
      Option.mem_toList]
    grind
  unfold hydrateRow
  rcases h : m c.id with _ | _ | v
  · simp [survives, anc, h, blocks]
  · simp [survives]
  · simp [survives, anc, h, blocks]

/-! ### Through the service -/

/-- One visibility service for each level. -/
abbrev World := SafetyLevel → Backend
def World.send (w : World) (l : SafetyLevel) : Nat → List Nat → Reply := (w l).send l

/-- The RPC that carried the post returned, and the level blocks the post on that RPC's facts. -/
def Backend.stops (b : Backend) (l : SafetyLevel) (ids : List Nat) (i : Nat) : Prop :=
  ∃ k, b.rpc ids i = some k ∧ Blocked l (b.facts k i)
def World.stops (w : World) (f : Feed) (rows : List Row) (i : Nat) : Prop :=
  (w (levelOf f rows i)).stops (levelOf f rows i) (asks f (levelOf f rows i) rows) i
/-- The RPC that carried the post failed. -/
def World.lost (w : World) (f : Feed) (rows : List Row) (i : Nat) : Prop :=
  (w (levelOf f rows i)).rpc (asks f (levelOf f rows i) rows) i = none

theorem stops_iff (b : Backend) {l : SafetyLevel} (hl : l ∈ rankingLevels) (ids : List Nat)
    (i : Nat) : blocks (callVf (b.send l) ids i) = true ↔ b.stops l ids i := by
  rw [backend_exact, Backend.stops]
  cases h : b.rpc ids i with
  | none => by_cases k : i ∈ ids <;> simp [k, blocks]
  | some k => simp only [Option.some.injEq, exists_eq_left', ← blocked_iff hl (b.standalone k i)]; rfl
theorem blocks_iff (w : World) (f : Feed) (rows : List Row) (i : Nat) :
    blocks (results f w.send rows i) = true ↔ w.stops f rows i := by
  rw [results_level]; exact stops_iff _ (level_ranks f rows i) _ i

theorem lost_iff (w : World) (f : Feed) {rows : List Row} {i : Nat}
    (h : i ∈ asks f (levelOf f rows i) rows) :
    results f w.send rows i = some none ↔ w.lost f rows i := by
  rw [results_level, World.send, backend_exact, World.lost]
  split
  · next e => simp [e]
  · next e => simp [e, h]

/-- From rules to feed. A row outlives both visibility filters exactly when the call for its own
post failed, or when nothing it shows is blocked: not the post, and not an ancestor, a quoted post
or a reposted original. Tombstoned ancestors and attached posts whose call failed are not counted. -/
theorem row_shown (w : World) (f : Feed) {rows : List Row} {c : Row} (h : c ∈ rows) :
    survives (hydrateRow (results f w.send rows) c) = true ↔
      w.lost f rows c.id ∨ ∀ i ∈ c.id :: c.attached, ¬ w.stops f rows i := by
  rw [row_survives, lost_iff w f (asked f h List.mem_cons_self)]
  simp only [← blocks_iff, Bool.not_eq_true]

/-! ### Examples on wire replies -/

/-- Every RPC at a level answers the listed IDs with an action, and fails if `down`. -/
def says (down : SafetyLevel → Bool) (drops : SafetyLevel → List Nat) :
    SafetyLevel → Nat → List Nat → Reply := fun l _ c =>
  if down l then none
  else some (c.map fun i => ⟨i, some (some (if (drops l).contains i then .Drop else .Allow)), none⟩)

def shownRows (f : Feed) (send : SafetyLevel → Nat → List Nat → Reply) (rows : List Row) :
    List Nat :=
  (rows.filter fun c => survives (hydrateRow (results f send rows) c)).map (·.id)

/-- Post 1 quotes post 2, and the recommendations level drops post 2. For You hides post 1 and
Following, which never asks that level, shows it. For You also shows it once post 2 is itself an
in-network candidate, because the `TimelineHome` answer then replaces the stricter one. If the
`TimelineHome` call fails, that error replaces it instead, and both posts are shown. -/
theorem quote_depends_on_feed_and_batch :
    let strict := says (fun _ => false) fun l => if l = .TimelineHome then [] else [2]
    let homeDown := says (· == .TimelineHome) fun _ => [2]
    let quoting : Row := {id := 1, quoted := some 2}
    let other : Row := {id := 2, inNetwork := true}
    shownRows .ForYou strict [quoting] = [] ∧
    shownRows .Following strict [quoting] = [1] ∧
    shownRows .ForYou strict [quoting, other] = [1, 2] ∧
    shownRows .ForYou homeDown [quoting] = [] ∧
    shownRows .ForYou homeDown [quoting, other] = [1, 2] := by decide +kernel

/-- When the call for a post fails, the answers for what it quotes are not used either. -/
theorem own_error_hides_quote :
    let homeDown := says (· == .TimelineHome) fun _ => [2]
    shownRows .ForYou homeDown [{id := 1, inNetwork := true, quoted := some 2}] = [1] ∧
    shownRows .ForYou homeDown [{id := 1, inNetwork := false, quoted := some 2}] = [] := by
  decide +kernel

/-- An empty reply is not a failed call. Every post in it is dropped. -/
theorem empty_reply_drops :
    shownRows .Following (fun _ _ _ => some []) [{id := 1}, {id := 2}] = [] ∧
    shownRows .Following (fun _ _ _ => none) [{id := 1}, {id := 2}] = [1, 2] := by decide +kernel

/-- A tombstoned ancestor does not remove the reply, and any other blocked ancestor does. -/
theorem tombstoned_ancestor :
    let drops := says (fun _ => false) fun _ => [5]
    shownRows .ForYou drops [{id := 1, ancestors := [5]}] = [] ∧
    shownRows .ForYou drops [{id := 1, ancestors := [5], tombstones := [5]}] = [1] := by
  decide +kernel

/-! ## Through Home Mixer's pipelines -/

def actionOf : Act → XFilters.Action
  | .NotEvaluated => .notEvaluated | .Allow => .allow | .Drop => .drop
  | .Interstitial => .interstitial | .Downrank => .downrank | .Tombstone => .tombstone
  | .Avoid => .avoid
theorem drops_agree (a : Act) : (actionOf a).drops = callerDrops a := by cases a <;> rfl

/-- The row of a candidate in `Filters.lean`. That model does not carry `tombstone_ancestor_ids`,
so `t` supplies them. -/
def rowOf (t : UInt64 → List UInt64) (c : XFilters.Cand) : Row where
  id := c.id.toNat
  inNetwork := c.inNetwork.getD false
  ancestors := c.ancestors.map (·.toNat)
  tombstones := (t c.id).map (·.toNat)
  quoted := c.quoted.map (·.toNat)
  retweeted := c.retweetOf.map (·.toNat)

def patchOf (m : Answers) (r : Row) : Option (FilterComposition.Patch .visibility) :=
  (hydrateRow m r).map fun p => (p.1.map actionOf, some p.2)

/-- The same services, with this file's client and hydrator behind the visibility answers. -/
def withVisibility (s : FilterComposition.Services) (f : Feed)
    (send : SafetyLevel → Nat → List Nat → Reply) (t : UInt64 → List UInt64) :
    FilterComposition.Services :=
  { s with reply := fun n k q xs => match k with
    | .visibility => xs.map fun c => patchOf (results f send (xs.map (rowOf t))) (rowOf t c)
    | k => s.reply n k q xs }

/-- What the visibility stage reads and writes. -/
def view (t : UInt64 → List UInt64) (c : XFilters.Cand) :
    Row × Option XFilters.Action × Option Bool := (rowOf t c, c.visibility, c.dropAncillary)

def patched (p : Option (FilterComposition.Patch .visibility))
    (v : Row × Option XFilters.Action × Option Bool) : Row × Option XFilters.Action × Option Bool :=
  match p with | some (a, d) => (v.1, a, d) | none => v

theorem put_view (t) (k : FilterComposition.Slot) (h : k ≠ .visibility) (p) (c : XFilters.Cand) :
    view t (FilterComposition.put k p c) = view t c := by
  cases k <;> first | rfl | exact absurd rfl h

theorem write_patches (t) (g : XFilters.Cand → Option (FilterComposition.Patch .visibility))
    (xs ys : List XFilters.Cand) (h : ys.map (view t) = xs.map (view t)) :
    (FilterComposition.write .visibility (xs.map g) ys).map (view t) =
      xs.map fun x => patched (g x) (view t x) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [FilterComposition.write]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.map_cons]
      cases e : g x with
      | none => simp only [FilterComposition.write, List.map_cons, ih ys h.2, e, patched, h.1]
      | some p =>
        simp only [FilterComposition.write, List.map_cons, ih ys h.2, e, patched]
        rw [← h.1]; rfl

theorem fold_view (t) (s : FilterComposition.Services) (q) (seen : List XFilters.Cand)
    (cs : List FilterComposition.Component) (h : FilterComposition.Keeps (view t) cs) :
    ∀ ys, (cs.foldl (fun ys c => FilterComposition.step s q seen ys c) ys).map (view t) =
      ys.map (view t) := by
  induction cs with
  | nil => intro; rfl
  | cons c cs ih =>
    intro ys
    rw [List.foldl_cons, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    exact FilterComposition.step_view s q seen ys c (h c List.mem_cons_self)

theorem late_view (t f send) (s : FilterComposition.Services) (q) (xs : List XFilters.Cand)
    {before after : List FilterComposition.Component} {name strict} (on : s.on name q = true)
    (hb : ∀ c ∈ before, c.slot ≠ .visibility) (ha : ∀ c ∈ after, c.slot ≠ .visibility) :
    (FilterComposition.hydrateAll (withVisibility s f send t)
      (before ++ ⟨name, .visibility, strict⟩ :: after) q xs).map (view t) =
      xs.map fun x => patched (patchOf (results f send (xs.map (rowOf t))) (rowOf t x)) (view t x) := by
  rw [FilterComposition.hydrateAll, List.foldl_append, List.foldl_cons,
    fold_view _ _ _ _ _ fun c m p x => put_view t _ (ha c m) p x]
  generalize e : before.foldl _ xs = ys
  have h : ys.map (view t) = xs.map (view t) := by
    rw [← e]; exact fold_view _ _ _ _ _ (fun c m p x => put_view t _ (hb c m) p x) _
  simp only [FilterComposition.step, withVisibility, on, List.length_map, bne_self_eq_false,
    Bool.and_false, Bool.not_false, Bool.and_self, ite_true]
  exact write_patches t _ xs ys h

/-- The late hydrators of each feed. -/
def late : Feed → List FilterComposition.Component
  | .ForYou => FilterComposition.phoenixLate
  | .Following => FilterComposition.reverseChronLate
def hydratorName : Feed → String
  | .ForYou => "VFCandidateHydrator" | .Following => "VFFollowingCandidateHydrator"

/-- After every late hydrator has run, each candidate carries this file's visibility answer. -/
theorem late_answers (t f send) (s : FilterComposition.Services) (q) (xs : List XFilters.Cand)
    (on : s.on (hydratorName f) q = true) :
    (FilterComposition.hydrateAll (withVisibility s f send t) (late f) q xs).map (view t) =
      xs.map fun x => patched (patchOf (results f send (xs.map (rowOf t))) (rowOf t x)) (view t x) := by
  cases f with
  | ForYou => exact late_view t _ send s q xs (before := []) on (by simp) (by decide)
  | Following =>
    exact late_view t _ send s q xs
      (before := [{name := "FollowingBlockedByHydrator", slot := .blocksViewer, strict := false}])
      on (by decide) (by decide)

def passes (v : Row × Option XFilters.Action × Option Bool) : Bool :=
  !v.2.1.any XFilters.Action.drops && !v.2.2.getD false

theorem vf_filters (t q) (ys : List XFilters.Cand) :
    XFilters.survivors [XFilters.vfFilter, XFilters.ancillaryVFFilter] q ys =
      ys.filter fun c => passes (view t c) := by
  simp only [XFilters.survivors_cons, XFilters.survivors_nil, XFilters.vfFilter,
    XFilters.ancillaryVFFilter, XFilters.gate, XFilters.partition, ite_true, List.filter_filter]
  exact List.filter_congr fun c _ => by simp [passes, view, XFilters.visible, Bool.and_comm]

theorem passes_survives (m : Answers) (r : Row) (v) (h : v.2 = (none, none)) :
    passes (patched (patchOf m r) v) = survives (hydrateRow m r) := by
  unfold patchOf
  rcases hydrateRow m r with _ | ⟨_ | a, d⟩
  · obtain ⟨v1, v2⟩ := v; cases h; rfl
  · simp [patched, passes, survives]
  · simp [patched, passes, survives, drops_agree]

/-- The two visibility filters keep exactly the selected rows that `survives` keeps, in order. The
selected candidates have no visibility yet, as upstream. -/
theorem vf_stage (t f send) (s : FilterComposition.Services) (q) (xs : List XFilters.Cand)
    (on : s.on (hydratorName f) q = true)
    (fresh : ∀ x ∈ xs, x.visibility = none ∧ x.dropAncillary = none) :
    (XFilters.survivors [XFilters.vfFilter, XFilters.ancillaryVFFilter] q
      (FilterComposition.hydrateAll (withVisibility s f send t) (late f) q xs)).map (rowOf t) =
      (xs.map (rowOf t)).filter fun r =>
        survives (hydrateRow (results f send (xs.map (rowOf t))) r) := by
  have e := late_answers t f send s q xs on
  rw [vf_filters t]
  generalize FilterComposition.hydrateAll (withVisibility s f send t) (late f) q xs = ys at e
  have : (ys.filter fun c => passes (view t c)).map (rowOf t) =
      ((ys.map (view t)).filter passes).map (·.1) := by
    simp [List.filter_map, Function.comp_def, view]
  rw [this, e]
  simp only [List.filter_map, List.map_map, Function.comp_def]
  rw [List.filter_congr fun x m => passes_survives _ _ (view t x)
    (by simp [view, fresh x m])]
  exact List.map_congr_left fun x _ => by
    cases h : patchOf (results f send (xs.map (rowOf t))) (rowOf t x) <;> rfl

/-- A candidate that passed both filters was selected with the same row, and that row survives. This
one needs no assumption about earlier values. -/
theorem passed_survives {t f send} {s : FilterComposition.Services} {q} {xs : List XFilters.Cand}
    (on : s.on (hydratorName f) q = true) {y : XFilters.Cand}
    (hy : y ∈ FilterComposition.hydrateAll (withVisibility s f send t) (late f) q xs)
    (v : XFilters.visible y = true) (d : y.dropAncillary ≠ some true) :
    rowOf t y ∈ xs.map (rowOf t) ∧
      survives (hydrateRow (results f send (xs.map (rowOf t))) (rowOf t y)) = true := by
  have m := List.mem_map_of_mem (f := view t) hy
  rw [late_answers t f send s q xs on] at m
  obtain ⟨x, hx, e⟩ := List.mem_map.1 m
  have r : rowOf t x = rowOf t y := by
    have := congrArg Prod.fst e
    revert this
    cases patchOf (results f send (xs.map (rowOf t))) (rowOf t x) <;> exact id
  refine ⟨List.mem_map.2 ⟨x, hx, r⟩, ?_⟩
  rw [r] at e
  cases h : hydrateRow (results f send (xs.map (rowOf t))) (rowOf t y) with
  | none => rfl
  | some p =>
    obtain ⟨a, b⟩ := p
    simp only [patchOf, h, Option.map_some, patched, view, Prod.mk.injEq] at e
    rw [XFilters.visible, ← e.2.1] at v
    rw [← e.2.2] at d
    clear h e
    cases a <;> simpa [survives, drops_agree] using by simpa [drops_agree] using And.intro v d

/-! ### Selection comes first -/

/-- The candidates each feed selects. Nothing here depends on visibility. -/
def selected (s : FilterComposition.Services) (q : XFilters.Query) (xs : List XFilters.Cand) :
    Feed → List XFilters.Cand
  | .ForYou => FilterComposition.topKSelect s q (FilterComposition.scoreAll s
      FilterComposition.phoenixScorers q (XFilters.survivors XFilters.phoenixPre q xs))
  | .Following => FilterComposition.ranked s
      (XFilters.survivors XFilters.reverseChronPre (FilterComposition.followingQuery q) xs)
theorem selected_first (s q xs f f' send t) :
    selected (withVisibility s f send t) q xs f' = selected s q xs f' := by cases f' <;> rfl

/-- The response of each feed. -/
def response (s : FilterComposition.Services) (q : XFilters.Query) (xs : List XFilters.Cand) :
    Feed → List XFilters.Cand
  | .ForYou => FilterComposition.scoredPosts s q xs
  | .Following => FilterComposition.followingPosts s q xs

/-- The query the late stages of each feed run on. -/
def lateQuery (q : XFilters.Query) : Feed → XFilters.Query
  | .ForYou => q | .Following => FilterComposition.followingQuery q

/-- From rules to response, for both feeds. A returned post was selected, and unless the call for the
post itself failed, no visibility level blocks it, a live ancestor, its quote or its original on the
facts that call returned. Nothing is assumed about how failures or facts agree between RPCs. -/
theorem response_shown (w : World) (f : Feed) (t) (s : FilterComposition.Services) (q xs)
    (on : s.on (hydratorName f) (lateQuery q f) = true) :
    let rows := (selected s q xs f).map (rowOf t)
    ∀ y ∈ response (withVisibility s f w.send t) q xs f, rowOf t y ∈ rows ∧
      (w.lost f rows (rowOf t y).id ∨
        ∀ i ∈ (rowOf t y).id :: (rowOf t y).attached, ¬ w.stops f rows i) := by
  intro rows y hy
  have key : y ∈ FilterComposition.hydrateAll (withVisibility s f w.send t) (late f) (lateQuery q f)
      (selected s q xs f) ∧ XFilters.visible y = true ∧ y.dropAncillary ≠ some true := by
    cases f with
    | ForYou =>
      have h := (FilterComposition.scored_posts _ q xs).2.2.2.2 y hy
      have m := (XFilters.execute_mem XFilters.phoenix_post_conserves hy).2
      exact ⟨m, h.2.1.visible, h.2.1.ancillary⟩
    | Following =>
      have h := (FilterComposition.following_posts _ q xs).2.1 y hy
      have m := (XFilters.execute_mem XFilters.reverse_post_conserves hy).2
      exact ⟨m, h.2.2.2.1, h.2.2.2.2.1⟩
  have ⟨r, k⟩ := passed_survives on key.1 key.2.1 key.2.2
  exact ⟨r, (row_shown w f r).1 k⟩

/-! ## Mutes -/

/-- The signed-in viewer mutes the author, and the lookup said so. -/
def MutesAuthor (c : Ctx) : Prop := c.facts.viewer.id.isSome = true ∧ c.edge .Mutes = true
/-- The post is a repost by an account whose reposts the viewer turned off. -/
def MutesReposts (c : Ctx) : Prop := c.facts.viewer.id.isSome = true ∧
  c.post.any (·.source.isSome) = true ∧ c.edge .MuteRetweets = true

/-- Both timeline levels have both mute rules, for every audience. -/
theorem mute_blocks {l : SafetyLevel} (hl : l = .TimelineHome ∨ l = .TimelineHomeRecommendations)
    {c : Ctx} (h : MutesAuthor c ∨ MutesReposts c) : Blocked l (some (.Resolved c)) := by
  suffices Blocked .TimelineHome (some (.Resolved c)) by
    rcases hl with rfl | rfl
    · exact this
    · exact home_blocks_less this
  intro d e
  cases e
  rcases h with ⟨v, m⟩ | ⟨v, p, m⟩
  · refine ⟨VIEWER_MUTES_AUTHOR_DROP, List.mem_append_left _ ?_, rfl, ?_⟩
    · simp [SafetyLevel.rules, TIMELINE_HOME, VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS_RULES]
    · have : c.facts.viewer.id.isNone = false := by simpa using v
      simp [Rule.fires, VIEWER_MUTES_AUTHOR_DROP, Audience.cond, usr, Cond.holds, Cond.holdsAll,
        Leaf.holds, UserLeaf.holds, this, m]
  · refine ⟨VIEWER_MUTES_RETWEETS_DROP_UNSPECIFIED, List.mem_append_right _ ?_, rfl, ?_⟩
    · simp [SafetyLevel.rules, TIMELINE_HOME, HOME_CORE_DROPS_RULES]
    · have : c.facts.viewer.id.isNone = false := by simpa using v
      simp only [Rule.fires, VIEWER_MUTES_RETWEETS_DROP_UNSPECIFIED, Audience.cond, usr, pst,
        Cond.holds, Cond.holdsAll, Leaf.holds, UserLeaf.holds, PostLeaf.holds, this, p, m,
        Bool.not_false, Bool.and_self]

/-- Neither level reads the viewer's muted keywords. Home Mixer's own filters do that. -/
theorem no_keyword_rule : ∀ l ∈ [SafetyLevel.TimelineHome, .TimelineHomeRecommendations],
    ∀ r ∈ l.rules.user ++ l.rules.post, ∀ x ∈ r.cond.leaves,
      x ≠ .post .ViewerHasMatchingMutedKeyword ∧
      x ≠ .post .ViewerHasMatchingMutedKeywordExcludingFollowed := by decide +kernel

/-- Some post that this row shows is muted, on the facts of the RPC that carried it. -/
def World.muted (w : World) (f : Feed) (rows : List Row) (c : Row) : Prop :=
  ∃ i ∈ c.id :: c.attached, ∃ k x,
    (w (levelOf f rows i)).rpc (asks f (levelOf f rows i) rows) i = some k ∧
    (w (levelOf f rows i)).facts k i = some (.Resolved x) ∧ (MutesAuthor x ∨ MutesReposts x)

/-- Every mute that a returned RPC saw is honoured in both feeds: on the post, a live ancestor, the
quote or the original. The one exception is a post whose own call failed. For You also checks the
post's author against Home Mixer's copy of the mute list. Following has no such copy. -/
theorem mutes_honoured (w : World) (f : Feed) (t) (s : FilterComposition.Services) (q xs)
    (on : s.on (hydratorName f) (lateQuery q f) = true) :
    let rows := (selected s q xs f).map (rowOf t)
    ∀ y ∈ response (withVisibility s f w.send t) q xs f,
      (w.muted f rows (rowOf t y) → w.lost f rows (rowOf t y).id) ∧
      (f = .ForYou → q.muted.contains y.author.toInt64 = false) := by
  intro rows y hy
  refine ⟨fun ⟨i, m, k, x, r, e, h⟩ => ?_, fun e => ?_⟩
  · rcases (response_shown w f t s q xs on y hy).2 with l | n
    · exact l
    · refine absurd ⟨k, r, ?_⟩ (n i m)
      rw [e]
      exact mute_blocks (by unfold levelOf; split <;> simp) h
  · subst e
    have := ((FilterComposition.scored_posts _ q xs).2.2.2.2 y hy).1.social
    simp only [XFilters.socialOk, Bool.not_eq_true', Bool.or_eq_false_iff] at this
    exact this.1.1.1.1.1

/-! ### A failed mute lookup -/

/-- What one answer to the mute lookup leaves in a post's context: the edge if it was found to hold,
and a failure mark. Mutes are `MustHave`. -/
def muteLookup (a : Answer) (holds : Bool) : Hydrators × Hydrators :=
  (if a = .Found ∧ holds = true then Hydrator.bit .Mutes else 0,
   if classify .MustHave a = .Fails then Hydrator.bit .Mutes else 0)

/-- A plain post by an account that viewer 9 mutes, after that lookup. -/
def mutedCtx (a : Answer) : Ctx where
  facts := {viewer := .LoggedIn 9 {} false}
  author := {id := 2}
  edges := (muteLookup a true).1
  failed := (muteLookup a true).2
  post := some {id := 300}

/-- Every RPC returns. `a` is how RPC `k` heard about the mute. -/
def mutedWorld (a : Nat → Answer) : World := fun _ =>
  { facts := fun k _ => some (.Resolved (mutedCtx (a k)))
    standalone := by intro k i c h; cases h; rfl }

/-- `FilterTweets` answers `Allow` with no reason after a failed mute lookup, as for a post nobody
mutes. The service itself knows the evaluation is partial, but this endpoint does not say so. -/
theorem failed_lookup_reads_allowed :
    seen (verdictOn .TimelineHome (some (.Resolved (mutedCtx .Found)))) =
      ⟨.Drop, some .ViewerMutesAuthor⟩ ∧
    seen (verdictOn .TimelineHome (some (.Resolved (mutedCtx .Failed)))) = ⟨.Allow, none⟩ ∧
    (match verdictOn .TimelineHome (some (.Resolved (mutedCtx .Failed))) with
      | .Partial _ _ => true | _ => false) = true := by decide +kernel

/-- Then Following shows the muted account, though no call failed. For You does not, because it has
the mute list. If that list did not load either, For You shows it too. -/
theorem failed_lookup_by_feed :
    let run := fun a f q => (response (withVisibility FilterComposition.silent f
      (mutedWorld fun _ => a).send fun _ => []) q [FilterComposition.mutedPost] f).map (·.id)
    run .Found .Following XFilters.demo = [] ∧ run .Failed .Following XFilters.demo = [300] ∧
    run .Found .ForYou XFilters.demo = [] ∧ run .Failed .ForYou XFilters.demo = [] ∧
    run .Found .ForYou {XFilters.demo with muted := []} = [] ∧
    run .Failed .ForYou {XFilters.demo with muted := []} = [300] := by decide +kernel

/-- Asked by itself the muted post is dropped. Behind 50 others it goes to a second RPC, whose lookup
failed, and is allowed. So batches do not in general equal single requests. -/
theorem batches_can_differ :
    let b := mutedWorld (fun k => if k = 0 then .Found else .Failed) .TimelineHome
    (callVf (b.send .TimelineHome) [300] 300).map (·.map (·.action)) = some (some .Drop) ∧
    (callVf (b.send .TimelineHome) (List.range' 250 51) 300).map (·.map (·.action)) =
      some (some .Allow) := by decide +kernel

end VisibilityFlow
