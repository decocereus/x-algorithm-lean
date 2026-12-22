import ScalaSource.Loops

/-! Building and truncating an embedding, from the source. -/
namespace ScalaSource
variable {F : Type}

def defV (r s : List (Int × F)) : Val F := .obj n%"DefaultSimClustersEmbedding"
  [(n%"clusterIds", idsV r), (n%"scores", scoresV r), (n%"sortedClusterIds", idsV s),
   (n%"sortedScores", scoresV s)]

def byId (l : List (Int × F)) : List (Int × F) := l.mergeSort fun a b => decide (a.1 ≤ b.1)

def pairE (l : List (Int × F)) : List (Val F × Val F) := l.map fun e => (.int false e.1, .flt e.2)

theorem pairsOf_pair (l : List (Int × F)) {L} (hL : L = l.map pairV) :
    pairsOf L = some (pairE l) := by
  rw [pairsOf_eq, hL]
  clear hL
  induction l with
  | nil => rfl
  | cons e m ih =>
    simp only [List.map, Raw.pairsOf, pairV, isKey, Bool.cond_true] at ih ⊢; rw [ih]; rfl

theorem defV_eq (r s : List (Int × F)) : defV r s = .obj n%"DefaultSimClustersEmbedding"
    [(n%"clusterIds", .seq ((pairE r).map (·.1))), (n%"scores", .seq ((pairE r).map (·.2))),
     (n%"sortedClusterIds", .seq ((pairE s).map (·.1))),
     (n%"sortedScores", .seq ((pairE s).map (·.2)))] := by
  simp [defV, idsV, scoresV, pairE]

/-- The published order: score down, then id up. The result is the sign of `Double.compare`. -/
def cmpRank (fm : FloatModel F) (a b : Int × F) : Int :=
  bif eqI 0 (ordInt (fm.cmp b.2 a.2)) then ordInt (compare a.1 b.1) else ordInt (fm.cmp b.2 a.2)

theorem sortedBy_spec {f : Ap F} {h : Heap F} (g : (Int × F) → (Int × F) → Int)
    (hf : ∀ a b, f [pairV a, pairV b] h = .ok (.int false (g a b)) h) (l : List (Int × F)) :
    sortedBy f h (l.map pairV) = some ((l.mergeSort fun a b => decide (g a b ≤ 0)).map pairV) := by
  have hle (a b) : leBy f h (pairV a) (pairV b) = some (decide (g a b ≤ 0)) := by simp [leBy, hf]
  have hall : ((l.map pairV).all fun a => (l.map pairV).all fun b => (leBy f h a b).isSome) = true := by
    simp [hle]
  rw [sortedBy_eq, Raw.sortedBy, hall, Bool.cond_true, List.map_mergeSort]
  intro a _ b _; simp [hle]

/-- Positive scores in rank order, cut to `t`. -/
def rank (fm : FloatModel F) (t : Option Int) (l : List (Int × F)) : List (Int × F) :=
  let s := (l.filter fun p => fm.lt (fm.lit 0 1) p.2).mergeSort fun a b => decide (cmpRank fm a b ≤ 0)
  match t with
  | some t => s.take t.toNat
  | none => s

theorem sortIds (fm : FloatModel F) (l : List (Int × F)) {L} (hL : L = l.map pairV) :
    sortKeyed fm (l.map fun p => .int false p.1) L = some ((byId l).map pairV) := by
  rw [hL]; exact sortKeyed_int fm false (fun p : Int × F => p.1) pairV l

/-- The last step of both methods: unzip, sort by id, unzip again. -/
local macro "zip_tail " W:ident R:term:max : tactic => `(tactic| (
  rw [defV_eq]
  run_rw pairsOf_pair $R ?list
  case list => simp
  run_rw mapL_spec pairV (fun p : Int × _ => .int false p.1) $R ?list _ ?step
  case list => simp
  case step => intro b _; krfl
  run_rw sortIds (World.fm $W) $R ?list
  case list => simp
  run_rw pairsOf_pair (byId $R) rfl
  krfl))

/-- `buildDefaultSimClustersEmbedding` keeps the positive scores, ranks them, cuts the list and
stores a second copy sorted by cluster id. -/
theorem build_run (W : World F) (l : List (Int × F)) (t : Option Int) :
    outOf (run (buildCtx W) 60 0 buildEmbedding [] [.seq (l.map pairV), optV (.int false) t]) =
      .ok (defV (rank W.fm t l) (byId (rank W.fm t l))) := by
  run_rw filterL_spec pairV (fun p => W.fm.lt (W.fm.lit 0 1) p.2) l rfl _ ?step
  case step => intro b h; krfl
  unfold rank
  have key {f h} := sortedBy_spec (f := f) (h := h) (cmpRank W.fm)
    (l := l.filter fun p => W.fm.lt (W.fm.lit 0 1) p.2)
  generalize (l.filter fun p => W.fm.lt (W.fm.lit 0 1) p.2).mergeSort
    (fun a b => decide (cmpRank W.fm a b ≤ 0)) = R at key ⊢
  run_rw key ?step
  case step =>
    intro a b
    simp only [cmpRank]
    run_split h <;> krfl
  have hnil : byId ([] : List (Int × F)) = [] := by simp [byId]
  cases R with
  | nil =>
    match t with
    | none => rw [hnil]; run_end
    | some (.ofNat 0) => simp only [List.take_nil, hnil]; run_end
    | some (.ofNat (n+1)) => simp only [List.take_nil, hnil]; run_end
    | some (.negSucc n) => simp only [List.take_nil, hnil]; run_end
  | cons x xs =>
    match t with
    | none => zip_tail W (x :: xs)
    | some (.ofNat 0) => simp only [Int.toNat, List.take_zero, hnil]; run_end
    | some (.negSucc n) => simp only [Int.toNat, List.take_zero, hnil]; run_end
    | some (.ofNat (n+1)) =>
      simp only [Int.toNat, List.take_succ_cons]
      zip_tail W (x :: xs.take n)

theorem zip_pair (l : List (Int × F)) (n : Nat) :
    List.zipWith (fun a b => .tup [a, b]) ((l.map fun e => (.int false e.1 : Val F)).take n)
      ((l.map fun e => (.flt e.2 : Val F)).take n) = (l.take n).map pairV := by
  rw [← List.map_take, ← List.map_take]
  induction l.take n with
  | nil => rfl
  | cons a l ih => simp only [List.map, List.zipWith, ih]; rfl

/-- `truncate(size)` keeps the first `size` ranked pairs and rebuilds the sorted copy. -/
theorem truncate_run (W : World F) (e : Emb F) (size : Int) :
    outOf (run (buildCtx W) 60 0 truncate ((n%"this", embV W.fm e) :: embFields W.fm e)
        [.int false size]) =
      .ok (bif leI e.ranked.length size then embV W.fm e
        else defV (e.ranked.take size.toNat) (byId (e.ranked.take size.toNat))) := by
  rw [← List.length_map (as := e.ranked) (fun e : Int × F => (.int false e.1 : Val F))]
  run_split h
  · krfl
  · have hd (s) : defV (e.ranked.take size.toNat) s = .obj n%"DefaultSimClustersEmbedding"
        [(n%"clusterIds", .seq ((e.ranked.map fun e => .int false e.1).take size.toNat)),
         (n%"scores", .seq ((e.ranked.map fun e => .flt e.2).take size.toNat)),
         (n%"sortedClusterIds", .seq ((pairE s).map (·.1))),
         (n%"sortedScores", .seq ((pairE s).map (·.2)))] := by
      simp [defV, idsV, scoresV, pairE, List.map_take]
    rw [hd]
    run_rw mapL_spec pairV (fun p : Int × _ => .int false p.1) (e.ranked.take size.toNat) ?list _ ?step
    case list => exact zip_pair _ _
    case step => intro b _; krfl
    run_rw sortIds W.fm (e.ranked.take size.toNat) (zip_pair _ _)
    run_rw pairsOf_pair (byId (e.ranked.take size.toNat)) rfl
    krfl

end ScalaSource
