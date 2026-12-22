import ScalaSource.Loops

/-!
Decayed values and the merges that keep the top scores, from the source.

A decayed value is `(value, scaledTime)`. `dvPlus` in `Link.lean` is Algebird's sum.
-/
namespace ScalaSource
variable {F : Type}

def tV (p : F × F) : Val F := tdv p.1 p.2

theorem plus_run (W : World F) (w : Nat) (H : Int) (a b : F × F) :
    outOf (run (base W) 60 w decayPlus (monoidThis H) [tV a, tV b]) = .ok (tV (dvPlus W.fm a b)) := by
  krfl

theorem decayBuild_run (W : World F) (w : Nat) (H : Int) (x t : F) :
    outOf (run (base W) 60 w decayBuild (monoidThis H) [.flt x, .flt t]) =
      .ok (tV (x, scaled W.fm t (W.fm.ofInt H))) := by
  krfl

/-- Decay to time `t`: add an empty value that is dated `t`. -/
def decayAt (fm : FloatModel F) (H : Int) (a : F × F) (t : F) : F × F :=
  dvPlus fm a (fm.lit 0 1, scaled fm t (fm.ofInt H))

theorem decayTo_run (W : World F) (w : Nat) (H : Int) (a : F × F) (t : F) :
    outOf (run (ctxOf W (decay1 W H)) 60 w decayTo (monoidThis H) [tV a, .flt t]) =
      .ok (tV (decayAt W.fm H a t)) := by
  krfl

def scoresRec (fav follow : Option (F × F)) : Val F := .obj n%"Scores"
  [(n%"favClusterNormalized8HrHalfLifeScore", optV tV fav),
   (n%"followClusterNormalized8HrHalfLifeScore", optV tV follow)]

theorem updateScore_run (W : World F) (w : Nat) (H : Int) (fav follow : Option (F × F)) (t : Int) :
    outOf (run (decayCtx W H) 60 w updateScore [] [scoresRec fav follow, .int true t]) =
      .ok (scoresRec (fav.map (decayAt W.fm H · (W.fm.ofInt t)))
        (follow.map (decayAt W.fm H · (W.fm.ofInt t)))) := by
  cases fav <;> cases follow <;> krfl

/-! ## Merging two maps -/

/-- First map: keep a decayed value above the threshold. -/
def stepA {α β} (keep : α → Bool) (dec : β → α) (m : List (Int × α)) (p : Int × β) : List (Int × α) :=
  bif keep (dec p.2) then putA p.1 (dec p.2) m else m

/-- Second map: also replace a smaller value of the same key. -/
def stepB {α β} (keep : α → Bool) (gt : α → α → Bool) (dec : β → α) (m : List (Int × α))
    (p : Int × β) : List (Int × α) :=
  bif keep (dec p.2) then
    match getA p.1 m with
    | none => putA p.1 (dec p.2) m
    | some u => bif gt (dec p.2) u then putA p.1 (dec p.2) m else m
  else m

def merge {α β} (keep : α → Bool) (gt : α → α → Bool) (decX decY : β → α) (x y : List (Int × β)) :
    List (Int × α) :=
  y.foldl (stepB keep gt decY) (x.foldl (stepA keep decX) [])

theorem stepA_nodup {α β} {keep : α → Bool} {dec : β → α} {m : List (Int × α)} {p}
    (h : (m.map (·.1)).Nodup) : ((stepA keep dec m p).map (·.1)).Nodup := by
  unfold stepA; cases keep (dec p.2)
  · exact h
  · exact putA_nodup h

theorem stepB_nodup {α β} {keep : α → Bool} {gt} {dec : β → α} {m : List (Int × α)} {p}
    (h : (m.map (·.1)).Nodup) : ((stepB keep gt dec m p).map (·.1)).Nodup := by
  unfold stepB; cases keep (dec p.2)
  · exact h
  · simp only [Bool.cond_true]
    split
    · exact putA_nodup h
    · cases gt (dec p.2) _
      · exact h
      · exact putA_nodup h

theorem merge_nodup {α β} (keep : α → Bool) (gt) (dx dy : β → α) (x y : List (Int × β)) :
    ((merge keep gt dx dy x y).map (·.1)).Nodup := by
  have fold {γ} (f : List (Int × α) → γ → List (Int × α))
      (hf : ∀ m p, (m.map (·.1)).Nodup → ((f m p).map (·.1)).Nodup) (l : List γ) :
      ∀ m : List (Int × α), (m.map (·.1)).Nodup → ((l.foldl f m).map (·.1)).Nodup := by
    induction l with
    | nil => exact fun _ h => h
    | cons p l ih => exact fun m h => ih _ (hf m p h)
  exact fold _ (fun _ _ => stepB_nodup) y _ (fold _ (fun _ _ => stepA_nodup) x [] (by simp))

/-! ## `mergeClusterScoresWithUpdateTimes` -/

/-- The value of `x`, stored at `u`, decayed to `v`. -/
def decayed (fm : FloatModel F) (H u v : Int) (x : F) : F :=
  (dvPlus fm (x, scaled fm (fm.ofInt u) (fm.ofInt H))
    (fm.lit 0 1, scaled fm (fm.ofInt v) (fm.ofInt H))).1

def HM {α} (f : α → Val F) (m : List (Int × α)) : Heap F := [.map false (encM f m)]

theorem HM_put {α} (f : α → Val F) (k : Int) (v : α) (m : List (Int × α)) :
    HM f (putA k v m) = [.map false (putK (.int true k) (f v) (encM f m))] := by
  simp only [HM, ← putK_enc]

def scoreSeq (l : List (Int × F)) : Val F := .seq (l.map fun p => .tup [.int true p.1, .flt p.2])

theorem mergeScores_run (W : World F) (w : Nat) (x y : List (Int × F)) (ux uy H topK : Int) (thr : F)
    (ho : ∀ es, (W.order es).Perm es) :
    ∃ l : List (Int × F),
      l.Perm (merge (W.fm.lt thr) (fun a b => W.fm.lt b a) (decayed W.fm H ux (max ux uy))
        (decayed W.fm H uy (max ux uy)) x y) ∧
      outOf (run (base W) 60 w mergeClusterScores [] [scoreSeq x, .int true ux, scoreSeq y,
          .int true uy, .int true H, .int false topK, .flt thr]) =
        .ok (scoreSeq ((l.mergeSort fun a b => W.fm.cmp (W.fm.neg a.2) (W.fm.neg b.2) != .gt).take
          topK.toNat)) := by
  obtain ⟨l, hp, hl⟩ := perm_of_map (ho (encM Val.flt (merge (W.fm.lt thr) (fun a b => W.fm.lt b a)
    (decayed W.fm H ux (max ux uy)) (decayed W.fm H uy (max ux uy)) x y)))
  refine ⟨l, hp, ?_⟩
  run_rw forEach_spec (fun p : Int × F => .tup [.int true p.1, .flt p.2]) (HM Val.flt)
    (stepA (W.fm.lt thr) (decayed W.fm H ux (max ux uy))) x rfl ?step []
  case step =>
    intro p _ m
    simp only [stepA]
    cases hb : W.fm.lt thr (decayed W.fm H ux (max ux uy) p.2)
    · simp only [Bool.cond_false]; run_end
    · simp only [Bool.cond_true, HM_put]; run_end
  run_rw forEach_spec (fun p : Int × F => .tup [.int true p.1, .flt p.2]) (HM Val.flt)
    (stepB (W.fm.lt thr) (fun a b => W.fm.lt b a) (decayed W.fm H uy (max ux uy))) y rfl ?step
    (x.foldl (stepA (W.fm.lt thr) (decayed W.fm H ux (max ux uy))) [])
  case step =>
    intro p _ m
    simp only [stepB]
    cases hb : W.fm.lt thr (decayed W.fm H uy (max ux uy) p.2)
    · simp only [Bool.cond_false]; run_end
    · cases hg : getA p.1 m with
      | none =>
        simp only [Bool.cond_true, HM_put]
        run_rw lookupK_none Val.flt true hg
        run_end
      | some u =>
        cases hc : W.fm.lt u (decayed W.fm H uy (max ux uy) p.2)
        · simp only [Bool.cond_true, Bool.cond_false, hc]
          run_rw lookupK_some Val.flt true hg
          run_end
        · simp only [Bool.cond_true, HM_put, hc]
          run_rw lookupK_some Val.flt true hg
          run_end
  have hl' : (W.order (encM Val.flt (merge (W.fm.lt thr) (fun a b => W.fm.lt b a)
      (decayed W.fm H ux (max ux uy)) (decayed W.fm H uy (max ux uy)) x y))).map tupOf =
      l.map fun p => .tup [.int true p.1, .flt p.2] := by rw [hl]; simp [tupOf]
  run_rw mapL_spec (fun p : Int × F => .tup [.int true p.1, .flt p.2])
    (fun p => .flt (W.fm.neg p.2)) l ?list _ ?step
  case list => kexact hl'
  case step => intro b _; krfl
  have hk := sortKeyed_spec W.fm (fun p : Int × F => W.fm.neg p.2)
    (fun p => .tup [.int true p.1, .flt p.2]) l
  rw [← hl'] at hk
  run_rw hk
  have ht (L : List (Int × F)) (n : Nat) : scoreSeq (L.take n) =
      .seq ((L.map fun p => .tup [.int true p.1, .flt p.2]).take n) := by
    rw [scoreSeq, List.map_take]
  rw [ht]
  krfl

/-! ## `mergeTwoTopKMapWithDecayedValues` -/

/-- The map that a result `Some(map)` or `None` holds. -/
def readMap : Res F (Val F) → Option (Option (List (Val F × Val F)))
  | .ok .none _ => some none
  | .ok (.some (.map es)) _ => some (some es)
  | .ok (.some (.ref r)) h => match getH r h with
    | some (.map _ es) => some (some es)
    | _ => none
  | _ => none

def mapV (m : Option (List (Int × F × F))) : Val F := optV (fun m => .map (encM tV m)) m

/-- The latest scaled time of two maps, the first of which starts with `p`. -/
def latest (fm : FloatModel F) (p : Int × F × F) (a b : List (Int × F × F)) : F :=
  ((a ++ b).map (·.2.2)).foldl (fun x y => bif fm.le y x then x else y) p.2.2

def merged (fm : FloatModel F) (thr t : F) (a b : List (Int × F × F)) : List (Int × F × F) :=
  merge (fun v => fm.lt thr v.1) (fun u v => fm.lt v.1 u.1) (dvPlus fm · (fm.lit 0 1, t))
    (dvPlus fm · (fm.lit 0 1, t)) a b

/-- If one side is missing or empty, the other comes back as it is: not decayed, not
filtered and not cut. -/
theorem mergeTop_empty (W : World F) (w : Nat) (H topK : Int) (thr : F) 
    (p : Int × F × F) (a : List (Int × F × F)) (mb : Option (List (Int × F × F))) :
    readMap (run (decayCtx W H) 60 w mergeTopK [] [mapV none, mapV mb, .int false topK, .flt thr,
      .obj n%"ThriftDecayedValueMonoid" []]) = some (mb.map (encM tV)) ∧
    readMap (run (decayCtx W H) 60 w mergeTopK [] [mapV (some []), mapV mb, .int false topK,
      .flt thr, .obj n%"ThriftDecayedValueMonoid" []]) = some (mb.map (encM tV)) ∧
    readMap (run (decayCtx W H) 60 w mergeTopK [] [mapV (some (p :: a)), mapV none, .int false topK,
      .flt thr, .obj n%"ThriftDecayedValueMonoid" []]) = some (some (encM tV (p :: a))) ∧
    readMap (run (decayCtx W H) 60 w mergeTopK [] [mapV (some (p :: a)), mapV (some []),
      .int false topK, .flt thr, .obj n%"ThriftDecayedValueMonoid" []]) =
        some (some (encM tV (p :: a))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases mb <;> krfl
  · cases mb <;> krfl
  · krfl
  · krfl

theorem maxSeq_spec {α} (fm : FloatModel F) (g : α → F) (x : α) (l : List α) :
    maxSeq fm ((x :: l).map fun e => .flt (g e)) =
      some (some ((l.map g).foldl (fun x y => bif fm.le y x then x else y) (g x))) := by
  have : ∀ l : List α, fltsOf (l.map fun e => (.flt (g e) : Val F)) = some (l.map g) := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map, fltsOf, ih, Option.map]
  rw [maxSeq_eq]
  show (fltsOf ((x :: l).map _)).map (maxF fm) = _
  rw [this]; rfl

/-- Otherwise both sides are decayed to the later time, filtered and joined with the larger
value for each key. The result is cut to `topK` only when it exceeds `1.2 * topK`. -/
theorem mergeTop_run (W : World F) (w : Nat) (H topK : Int) (thr : F)
    (p q : Int × F × F) (a b : List (Int × F × F)) (ho : ∀ es, (W.order es).Perm es) :
    ∃ l : List (Int × F × F),
      l.Perm (merged W.fm thr (latest W.fm p a (q :: b)) (p :: a) (q :: b)) ∧
      readMap (run (decayCtx W H) 60 w mergeTopK [] [mapV (some (p :: a)), mapV (some (q :: b)),
          .int false topK, .flt thr, .obj n%"ThriftDecayedValueMonoid" []]) =
        some (some (encM tV
          (bif W.fm.lt (W.fm.mul (W.fm.ofInt topK) (W.fm.lit 12 1)) (W.fm.ofInt l.length)
          then (l.mergeSort fun a b => W.fm.cmp (W.fm.mul a.2.1 (W.fm.ofInt (-1)))
              (W.fm.mul b.2.1 (W.fm.ofInt (-1))) != .gt).take topK.toNat
          else merged W.fm thr (latest W.fm p a (q :: b)) (p :: a) (q :: b)))) := by
  generalize hM : merged W.fm thr (latest W.fm p a (q :: b)) (p :: a) (q :: b) = M
  obtain ⟨l, hp, hl⟩ := perm_of_map (ho (encM tV M))
  refine ⟨l, hp, ?_⟩
  have hn : (M.map (·.1)).Nodup := hM ▸ merge_nodup _ _ _ _ _ _
  have hlen : l.length = (encM tV M).length := by rw [hp.length_eq]; simp [encM]
  have hl' : (W.order (encM tV M)).map tupOf = l.map fun p => .tup [.int true p.1, tV p.2] := by
    rw [hl]; simp [tupOf]
  run_rw mapL_spec (fun e : Int × F × F => .tup [.int true e.1, tV e.2]) (fun e => .flt e.2.2)
    (p :: (a ++ (q :: b))) ?list _ ?step
  case list => simp [encM, tupOf, Function.comp_def]
  case step => intro e _; krfl
  run_rw maxSeq_spec W.fm (fun e : Int × F × F => e.2.2) p (a ++ (q :: b))
  run_rw forEach_spec (fun e : Int × F × F => .tup [.int true e.1, tV e.2]) (HM tV)
    (stepA (fun v => W.fm.lt thr v.1) (dvPlus W.fm · (W.fm.lit 0 1, latest W.fm p a (q :: b))))
    (p :: a) ?list ?step []
  case list => simp [encM, tupOf]
  case step =>
    intro e _ m
    simp only [stepA]
    cases hb : W.fm.lt thr (dvPlus W.fm e.2 (W.fm.lit 0 1, latest W.fm p a (q :: b))).1
    · simp only [Bool.cond_false]; run_end
    · simp only [Bool.cond_true, HM_put]; run_end
  run_rw forEach_spec (fun e : Int × F × F => .tup [.int true e.1, tV e.2]) (HM tV)
    (stepB (fun v => W.fm.lt thr v.1) (fun u v => W.fm.lt v.1 u.1)
      (dvPlus W.fm · (W.fm.lit 0 1, latest W.fm p a (q :: b)))) (q :: b) ?list ?step
    ((p :: a).foldl (stepA (fun v => W.fm.lt thr v.1)
      (dvPlus W.fm · (W.fm.lit 0 1, latest W.fm p a (q :: b)))) [])
  case list => simp [encM, tupOf]
  case step =>
    intro e _ m
    simp only [stepB]
    cases hb : W.fm.lt thr (dvPlus W.fm e.2 (W.fm.lit 0 1, latest W.fm p a (q :: b))).1
    · simp only [Bool.cond_false]; run_end
    · cases hg : getA e.1 m with
      | none =>
        simp only [Bool.cond_true, HM_put]
        run_rw lookupK_none tV true hg
        run_end
      | some u =>
        cases hc : W.fm.lt u.1 (dvPlus W.fm e.2 (W.fm.lit 0 1, latest W.fm p a (q :: b))).1
        · simp only [Bool.cond_true, Bool.cond_false, hc]
          run_rw lookupK_some tV true hg
          run_rw lookupK_some tV true hg
          run_end
        · simp only [Bool.cond_true, HM_put, hc]
          run_rw lookupK_some tV true hg
          run_rw lookupK_some tV true hg
          run_end
  rw [hlen]
  subst hM
  run_split hs
  · run_rw mapL_spec (fun p : Int × F × F => .tup [.int true p.1, tV p.2])
      (fun p => .flt (W.fm.mul p.2.1 (W.fm.ofInt (-1)))) l ?list _ ?step
    case list => kexact hl'
    case step => intro b _; krfl
    have hk := sortKeyed_spec W.fm (fun p : Int × F × F => W.fm.mul p.2.1 (W.fm.ofInt (-1)))
      (fun p => .tup [.int true p.1, tV p.2]) l
    rw [← hl'] at hk
    run_rw hk
    run_rw pairsOf_enc tV ((l.mergeSort fun a b => W.fm.cmp (W.fm.mul a.2.1 (W.fm.ofInt (-1)))
      (W.fm.mul b.2.1 (W.fm.ofInt (-1))) != .gt).take topK.toNat) List.map_take.symm
    have hb := buildMap_enc tV ((l.mergeSort fun a b => W.fm.cmp (W.fm.mul a.2.1 (W.fm.ofInt (-1)))
      (W.fm.mul b.2.1 (W.fm.ofInt (-1))) != .gt).take topK.toNat)
      ((((List.take_sublist _ _).map _).nodup)
        (((List.mergeSort_perm _ _).map _).nodup_iff.2 ((hp.map _).nodup_iff.2 hn)))
    kexact congrArg (fun es => some (some es)) hb
  · krfl

/-! ## `buildClusterWithScores` -/

/-- What the method reads from `InterestedInScores`: the favourite score that is tested, and
the normalised log score that is kept. -/
def interestV (p : Int × F × F × F × F) : Val F := .tup [.int false p.1, .obj n%"InterestedInScores"
  [(n%"favScore", .flt p.2.1), (n%"b", .flt p.2.2.1), (n%"c", .flt p.2.2.2.1),
   (n%"clusterNormalizedLogFavScore", .flt p.2.2.2.2)]]

theorem collectL_spec {α} {f : Val F → Heap F → Res F (Option (Val F))} (e g : α → Val F)
    (p : α → Bool) (h : Heap F) (hf : ∀ a, f (e a) h = .ok (bif p a then some (g a) else none) h)
    (l : List α) : collectL f (l.map e) h = .ok ((l.filter p).map g) h := by
  rw [collectL_eq]
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map, Raw.collectL, hf, Res.bind, ih, List.filter]
    cases p a <;> rfl

theorem pairsOf_int {α} (b : Bool) (f : α → Val F) (m : List (Int × α)) {L}
    (hL : L = m.map fun e => .tup [.int b e.1, f e.2]) :
    pairsOf L = some (m.map fun e => (.int b e.1, f e.2)) := by
  rw [pairsOf_eq, hL]; clear hL
  induction m with
  | nil => rfl
  | cons e m ih => simp only [List.map, Raw.pairsOf, isKey, Bool.cond_true, ih]; rfl

/-- The clusters whose favourite score reaches the threshold, each with a decayed value dated
`t`. A cluster that occurs twice keeps its last value, as in `toMap`. -/
theorem buildCluster_run (W : World F) (w : Nat) (H : Int) (l : List (Int × F × F × F × F))
    (t thr : F) :
    outOf (run (decayCtx W H) 60 w buildCluster [] [.seq (l.map interestV), .flt t, .flt thr,
        .obj n%"ThriftDecayedValueMonoid" []]) =
      .ok (.obj n%"ClustersWithScores" [(n%"clustersToScore",
        let es := buildMap ((l.filter fun p => W.fm.le thr p.2.1).map fun p => (.int false p.1,
          scoresRec (some (p.2.2.2.2, scaled W.fm t (W.fm.ofInt H))) none))
        bif es.isEmpty then .none else .some (.map es))]) := by
  run_rw collectL_spec interestV (fun p : Int × F × F × F × F => .tup [.int false p.1,
    scoresRec (some (p.2.2.2.2, scaled W.fm t (W.fm.ofInt H))) none])
    (fun p => W.fm.le thr p.2.1) _ ?step l
  case step => intro p; run_split h <;> krfl
  run_rw pairsOf_int false (fun p : F × F × F × F =>
    scoresRec (some (p.2.2.2, scaled W.fm t (W.fm.ofInt H))) none)
    (l.filter fun p => W.fm.le thr p.2.1) rfl
  simp only
  generalize hes : buildMap ((l.filter fun p => W.fm.le thr p.2.1).map fun p => ((.int false p.1 : Val F),
    scoresRec (some (p.2.2.2.2, scaled W.fm t (W.fm.ofInt H))) none)) = es
  cases es <;> run_end

end ScalaSource
