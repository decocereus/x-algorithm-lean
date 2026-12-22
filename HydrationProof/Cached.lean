import HydrationProof.Methods
import HydrationProof.Stage

/-! `fetch_cached`, and the outer calls of a `CachedHydrator`, run from source. -/
namespace HydrationProof
open Bridge (Rs)
variable {Q C : Type}

namespace Cached
variable (h : Cached Q C)

section
@[hyd] theorem ctx_existing : h.ctx.meth "self" "existing_value" = some fun _ vs s => match vs with
    | [.cand c] => .ok (encO (h.existing c)) s
    | _ => .stuck "existing_value" := rfl
@[hyd] theorem ctx_key : h.ctx.meth "self" "cache_key" = some fun _ vs s => match vs with
    | [.qry q, .cand c] => .ok (encK (h.key q c)) s
    | _ => .stuck "cache_key" := rfl
@[hyd] theorem ctx_store : h.ctx.meth "self" "cache_store" = some fun _ _ s => .ok (.obj "store" 0) s := rfl
@[hyd] theorem ctx_values : h.ctx.meth "self" "fetch_values" =
    some fun _ => readM fun q cs => (h.values q cs).map fun vs => .list (vs.map encO) := rfl
@[hyd] theorem ctx_name : h.ctx.meth "self" "name" = some fun _ => nameM := rfl
@[hyd] theorem ctx_get : h.ctx.meth "store" "get" = some fun _ vs s => match vs with
    | [k] => .ok (.fut (encO (h.lookup s.log k))) { s with log := s.log ++ [("get", [k])] }
    | _ => .stuck "get" := rfl
@[hyd] theorem ctx_insert : h.ctx.meth "store" "insert" = some fun _ vs s =>
    .ok (.fut .unit) { s with log := s.log ++ [("insert", vs)] } := rfl
end

/-! ## What it computes -/

structure Scan (Q C : Type) where
  vals : List (Option (Val Q C)) := []
  idx : List Nat := []
  keys : List (Val Q C) := []
  hits : Nat := 0
  log : Log Q C

/-- One candidate: its own value, else the answer of the cache, else a miss. -/
def scanStep (q : Q) (a : Scan Q C) (c : C) : Scan Q C :=
  match h.existing c with
  | some v => { a with vals := a.vals ++ [some v] }
  | none =>
    let k := encK (h.key q c)
    match h.lookup a.log k with
    | some v => { a with vals := a.vals ++ [some v], hits := a.hits + 1, log := a.log ++ [("get", [k])] }
    | none => { a with vals := a.vals ++ [none], idx := a.idx ++ [a.vals.length], keys := a.keys ++ [k],
                       log := a.log ++ [("get", [k])] }

/-- All candidates in turn. -/
def scan (q : Q) (cs : List C) (log : Log Q C) : Scan Q C := cs.foldl (h.scanStep q) { log := log }

/-- Write the fetched values at the positions of the misses. -/
def fill (vals : List (Option (Val Q C))) (ps : List (Nat × Option (Val Q C))) : List (Option (Val Q C)) :=
  ps.foldl (fun vs p => vs.set p.1 p.2) vals

/-- The result of `fetch_cached`. `none`: `fetch_values` panics. -/
def result (q : Q) (cs : List C) (log : Log Q C) : Option (Except String (List (Option (Val Q C)))) :=
  let a := h.scan q cs log
  if a.idx = [] then some (.ok a.vals)
  else (h.values q (a.idx.filterMap (cs[·]?))).map fun fetched =>
    if fetched.length = a.idx.length then .ok (fill a.vals (a.idx.zip fetched)) else .error "message"

theorem fill_length (vals : List (Option (Val Q C))) (ps : List (Nat × Option (Val Q C))) :
    (fill vals ps).length = vals.length := by
  induction ps generalizing vals with
  | nil => rfl
  | cons p ps ih => rw [fill, List.foldl_cons]; exact (ih _).trans (by simp)

structure Good (a : Scan Q C) (n : Nat) : Prop where
  len : a.vals.length = n
  keys : a.keys.length = a.idx.length
  hits : a.hits ≤ n
  idx : a.idx = (List.range n).filter fun i => a.vals[i]?.any (·.isNone)

theorem idx_snoc (vals : List (Option (Val Q C))) (v : Option (Val Q C)) :
    (List.range (vals.length + 1)).filter (fun i => (vals ++ [v])[i]?.any (·.isNone)) =
      (List.range vals.length).filter (fun i => vals[i]?.any (·.isNone)) ++ if v.isNone then [vals.length] else [] := by
  rw [List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    rw [List.getElem?_append_left (by simpa using hi)]
  · cases v <;> simp

theorem step_good {a : Scan Q C} {n : Nat} (g : Good a n) (q : Q) (c : C) : Good (h.scanStep q a c) (n + 1) := by
  obtain ⟨g1, g2, g3, g4⟩ := g
  subst g1
  unfold scanStep
  cases h.existing c with
  | some v => exact ⟨by simp, g2, by simp; omega, by rw [idx_snoc, ← g4]; simp⟩
  | none =>
    dsimp only
    cases h.lookup a.log (encK (h.key q c)) with
    | some v => exact ⟨by simp, g2, by simp; omega, by rw [idx_snoc, ← g4]; simp⟩
    | none => exact ⟨by simp, by simp [g2], by simp; omega, by rw [idx_snoc, ← g4]; simp⟩

theorem scan_good (q : Q) (cs : List C) (log : Log Q C) : Good (h.scan q cs log) cs.length := by
  suffices ∀ (a : Scan Q C) n, Good a n → Good (cs.foldl (h.scanStep q) a) (n + cs.length) by
    simpa [scan] using this { log := log } 0 ⟨rfl, rfl, Nat.le_refl _, rfl⟩
  induction cs with
  | nil => intro a n g; exact g
  | cons c cs ih =>
    intro a n g
    have := ih _ _ (h.step_good g q c)
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]

/-! ## The function -/

theorem scan_succ (q : Q) (cs : List C) (log : Log Q C) (k : Nat) (hk : k < cs.length) :
    h.scan q (cs.take (k+1)) log = h.scanStep q (h.scan q (cs.take k) log) cs[k] := by
  rw [List.take_succ_eq_append_getElem hk, scan, List.foldl_append]; rfl

/-- `&candidates[i]` -/
def picked (cs : List C) (i : Nat) : Val Q C := match cs[i]? with | some c => .cand c | none => .unit

theorem picked_map (cs : List C) (is : List Nat) (h : ∀ i ∈ is, i < cs.length) :
    is.map (picked (Q := Q) cs) = (is.filterMap (cs[·]?)).map .cand := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi := h i List.mem_cons_self
    simp [picked, hi]; simpa [picked] using this

/-- What the function puts into the cache: the values the client gave. -/
def inserts (keys : List (Val Q C)) (fetched : List (Option (Val Q C))) : Log Q C :=
  (keys.zip fetched).filterMap fun p => p.2.map fun v => ("insert", [p.1, encV v])

set_option maxHeartbeats 4000000 in
/-- **The parsed `fetch_cached`**, for any cache and any client. -/
theorem fetch_cached_run (q : Q) (cs : List C) (t : String) (s : St Q C) (hn : cs.length < 2 ^ 64) :
    ∃ log, callFn h.ctx Src.fetchCached [.obj "self" 0, .qry q, cands cs, stage t] s =
      .ok (futOf ((h.result q cs s.log).map fun r => match r with
        | .ok vs => .good (.list (vs.map encO))
        | .error e => .bad (.str e))) { s with log := log } := by
  have z : (List.map (Val.cand (Q := Q)) cs).zipIdx = cs.zipIdx.map fun p => (.cand p.1, p.2) := by
    rw [List.zipIdx_map]; rfl
  simp (maxSteps := 2000000) [hyd, Src.fetchCached, z, Function.comp_def]
  rw [forLoop_steps (fun k => let a := h.scan q (cs.take k) s.log
    { cells := [.list (a.vals.map encO), .list (a.idx.map .nat), .list a.keys, .nat a.hits], log := a.log })
    cs.length (by simp) (by simp [scan])]
  · have g := h.scan_good q cs s.log
    simp only [List.take_length]
    unfold result
    dsimp only
    generalize h.scan q cs s.log = a at g ⊢
    by_cases e : a.idx = []
    · simp [hyd, e]
    · have lt : ∀ i ∈ a.idx, i < cs.length := by
        intro i hi; rw [g.idx] at hi; simpa using (List.mem_filter.mp hi).1
      have pos : ∀ i ∈ a.idx, i < a.vals.length := by rw [g.len]; exact lt
      have M := picked_map (Q := Q) cs a.idx lt
      simp [hyd, e]
      rw [mapF_map .nat (picked cs), M]
      · cases v : h.values q (a.idx.filterMap (cs[·]?)) with
        | none => simp [hyd, readM, uncands_map, v]; exact ⟨s.log, rfl⟩
        | some f =>
          by_cases l : f.length = a.idx.length
          · simp [hyd, readM, uncands_map, v, l]
            rw [forLoop_steps (fun k => { cells := [.list ((fill a.vals ((a.idx.zip f).take k)).map encO),
              .list (a.idx.map .nat), .list a.keys, .nat a.hits], log := a.log ++ inserts (a.keys.take k) (f.take k) })
              a.idx.length (by simp [g.keys, l]) (by simp [fill, inserts])]
            · simp [hyd, List.take_of_length_le, l]
            · intro k hk
              have k1 : k < a.idx.length := by simp at hk; omega
              have k2 : k < a.keys.length := by rw [g.keys]; exact k1
              have k3 : k < f.length := by omega
              have k4 : k < (a.idx.zip f).length := by simp; omega
              have p := pos _ (List.getElem_mem k1)
              have F : fill a.vals ((a.idx.zip f).take (k+1)) =
                  (fill a.vals ((a.idx.zip f).take k)).set a.idx[k] f[k] := by
                rw [List.take_succ_eq_append_getElem k4, fill, List.foldl_append]; simp [fill]
              have I : inserts (a.keys.take (k+1)) (f.take (k+1)) = inserts (a.keys.take k) (f.take k) ++
                  inserts [a.keys[k]] [f[k]] := by
                rw [List.take_succ_eq_append_getElem k2, List.take_succ_eq_append_getElem k3, inserts,
                  List.zip_append (by simp; omega), List.filterMap_append]; rfl
              left
              rw [F, I]
              cases fk : f[k] with
              | none => simp [hyd, fk, encO, fill_length, p, inserts, List.map_set]
              | some u => simp [hyd, fk, encO, encV, fill_length, p, inserts, List.map_set]
          · simp [hyd, readM, uncands_map, v, l]
      · intro i hi; simp [hyd, picked, lt i hi]
  · intro k hk
    have hk : k < cs.length := by simpa using hk
    have g := h.scan_good q (cs.take k) s.log
    dsimp only
    rw [h.scan_succ q cs s.log k hk]
    generalize h.scan q (cs.take k) s.log = a at g ⊢
    obtain ⟨g1, g2, g3, g4⟩ := g
    simp [Nat.min_eq_left (Nat.le_of_lt hk)] at g1 g3
    unfold scanStep
    cases e : h.existing cs[k] with
    | some v => simp [hyd, e, encO]
    | none =>
      cases l : h.lookup a.log (encK (h.key q cs[k])) with
      | some v =>
        have lt : a.hits + 1 < 2 ^ 64 := by omega
        have lt' : a.hits + 1 < 18446744073709551616 := lt
        simp [hyd, e, encO, l, usize, lt']
      | none => simp [hyd, e, encO, l, g1]

end Cached
end HydrationProof
