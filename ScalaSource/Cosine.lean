import ScalaSource.Loops

/-! The arithmetic of `CosineSimilarityUtil` and `SimClustersEmbedding`, from their source. -/
namespace ScalaSource
variable {F : Type}

def fltsV (l : List F) : Val F := .seq (l.map .flt)

theorem sumSq_run (W : World F) (w : Nat) (l : List F) :
    outOf (run (base W) 60 w sumOfSquaresArray [] [fltsV l]) = .ok (.flt (sumSq W.fm l)) := by
  run_rw foldLL_spec .flt .flt (fun s x => W.fm.add s (W.fm.mul x x)) _ l (W.fm.lit 0 1) _
  · krfl
  · intro a b h; krfl

theorem norm_run (W : World F) (w : Nat) (l : List F) :
    outOf (run (cos1 W w) 60 w normArray [] [fltsV l]) =
      .ok (.flt (W.fm.sqrt (sumSq W.fm l))) := by
  run_rw foldLL_spec .flt .flt (fun s x => W.fm.add s (W.fm.mul x x)) _ l (W.fm.lit 0 1) _
  · krfl
  · intro a b h; krfl

theorem logNorm_run (W : World F) (w : Nat) (l : List F) :
    outOf (run (cos1 W w) 60 w logNormArray [] [fltsV l]) =
      .ok (.flt (W.fm.log (W.fm.add (sumSq W.fm l) (W.fm.ofInt 1)))) := by
  run_rw foldLL_spec .flt .flt (fun s x => W.fm.add s (W.fm.mul x x)) _ l (W.fm.lit 0 1) _
  · krfl
  · intro a b h; krfl

theorem applyNorm_run (W : World F) (w : Nat) (l : List F) (r : F) :
    outOf (run (base W) 60 w applyNormArray [] [fltsV l, .flt r]) =
      .ok (bif W.fm.eq r (W.fm.ofInt 0) then fltsV l else fltsV (l.map (W.fm.div · r))) := by
  have e : fltsV (l.map (W.fm.div · r)) = .seq (l.map fun x => .flt (W.fm.div x r)) := by
    simp [fltsV]
  rw [e]
  run_split h
  · krfl
  · run_rw mapL_spec .flt (fun x => .flt (W.fm.div x r)) l rfl _ _
    · krfl
    · intro a _; krfl

/-! ## The merge of two sorted lists -/

def dotLoop (fm : FloatModel F) : List (Int × F) → List (Int × F) → F → F
  | [], _, p => p
  | _, [], p => p
  | a :: l, b :: r, p =>
    bif eqI a.1 b.1 then dotLoop fm l r (fm.add p (fm.mul a.2 b.2))
    else bif ltI b.1 a.1 then dotLoop fm (a :: l) r p else dotLoop fm l (b :: r) p
  termination_by l r => l.length + r.length

def dotH (i j : Int) (p : F) : Heap F := [.var (.int false i), .var (.int false j), .var (.flt p)]

theorem dot_loop {c b : Heap F → Res F (Val F)} (fm : FloatModel F) (l r : List (Int × F))
    (hl : l.length < 2^31) (hr : r.length < 2^31)
    (hc : ∀ (i j : Nat) p, c (dotH i j p) =
      .ok (.bool (bif ltI i l.length then ltI j r.length else false)) (dotH i j p))
    (hb : ∀ (i j : Nat) p (hi : i < l.length) (hj : j < r.length), b (dotH i j p) =
      .ok .unit (bif eqI l[i].1 r[j].1 then
          dotH (wrap false (i+1)) (wrap false (j+1)) (fm.add p (fm.mul l[i].2 r[j].2))
        else bif ltI r[j].1 l[i].1 then dotH i (wrap false (j+1)) p
        else dotH (wrap false (i+1)) j p))
    (w : Nat) (i j : Nat) (p : F) (hw : l.length - i + (r.length - j) < w) :
    ∃ i' j', loop c b w (dotH i j p) =
      .ok .unit (dotH i' j' (dotLoop fm (l.drop i) (r.drop j) p)) := by
  induction w generalizing i j p with
  | zero => omega
  | succ w ih =>
    by_cases hi : i < l.length
    · by_cases hj : j < r.length
      · have hc' := hc i j p
        rw [ltI_t (by omega), ltI_t (by omega)] at hc'
        rw [loop_go hc' (hb i j p hi hj), List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj]
        rw [wrap_id (by omega) (by omega), wrap_id (by omega) (by omega)]
        unfold dotLoop
        cases eqI l[i].1 r[j].1
        · cases ltI r[j].1 l[i].1
          · have := ih (i+1) j p (by omega)
            rw [List.drop_eq_getElem_cons hj] at this; exact this
          · have := ih i (j+1) p (by omega)
            rw [List.drop_eq_getElem_cons hi] at this; exact this
        · exact ih (i+1) (j+1) _ (by omega)
      · have hc' := hc i j p
        rw [ltI_t (by omega), ltI_f (by omega)] at hc'
        refine ⟨i, j, ?_⟩
        rw [loop_stop hc', List.drop_eq_nil_of_le (as := r) (by omega)]
        unfold dotLoop; cases l.drop i <;> rfl
    · have hc' := hc i j p
      rw [ltI_f (by omega)] at hc'
      refine ⟨i, j, ?_⟩
      rw [loop_stop hc', List.drop_eq_nil_of_le (as := l) (by omega)]
      unfold dotLoop; rfl

theorem dot_run (W : World F) (w : Nat) (l r : List (Int × F)) (hl : l.length < 2^31)
    (hr : r.length < 2^31) (hw : l.length + r.length < w) :
    outOf (run (base W) 60 w dotProductForSorted [] [idsV l, scoresV l, idsV r, scoresV r]) =
      .ok (.flt (dotLoop W.fm l r (W.fm.lit 0 1))) := by
  have e1 := @eqI_t (l.map fun e : Int × F => (.int false e.1 : Val F)).length (l.map fun e => (.flt e.2 : Val F)).length (by simp)
  have e2 := @eqI_t (r.map fun e : Int × F => (.int false e.1 : Val F)).length (r.map fun e => (.flt e.2 : Val F)).length (by simp)
  run_rw dot_loop W.fm l r hl hr _ _ w 0 0 (W.fm.lit 0 1) (by simpa using hw)
  · krfl
  · intro i j p
    have e3 : (l.map fun e : Int × F => (.int false e.1 : Val F)).length = l.length := by simp
    have e4 : (r.map fun e : Int × F => (.int false e.1 : Val F)).length = r.length := by simp
    rw [← e3, ← e4]
    run_split h
    · krfl
    · krfl
  · intro i j p hi hj
    run_rw nth_map (fun e : Int × F => .int false e.1) l i hi
    run_rw nth_map (fun e : Int × F => .int false e.1) r j hj
    run_split h1
    · run_rw nth_map (fun e : Int × F => .flt e.2) l i hi
      run_rw nth_map (fun e : Int × F => .flt e.2) r j hj
      krfl
    · run_rw nth_map (fun e : Int × F => .int false e.1) l i hi
      run_rw nth_map (fun e : Int × F => .int false e.1) r j hj
      run_split h2
      · krfl
      · krfl

/-! ## Lookup -/

/-- The scan of `getOrElse`. `none` means that it reached the end. -/
def scan (d : F) (k : Int) : List (Int × F) → Option F
  | [] => none
  | a :: l => bif eqI k a.1 then some a.2 else bif ltI k a.1 then some d else scan d k l

def scanRes (o : Option F) (h : Heap F) : Res F (Val F) :=
  match o with
  | some x => .ret (.flt x) h
  | none => .ok .unit h

theorem scan_loop {c b : Heap F → Res F (Val F)} (l : List (Int × F)) (k : Int) (d : F)
    (hl : l.length < 2^31)
    (hc : ∀ i : Nat, c [.var (.int false i)] =
      .ok (.bool (ltI i l.length)) [.var (.int false i)])
    (hb : ∀ (i : Nat) (hi : i < l.length), b [.var (.int false i)] =
      bif eqI k l[i].1 then .ret (.flt l[i].2) [.var (.int false i)]
      else bif ltI k l[i].1 then .ret (.flt d) [.var (.int false i)]
      else .ok .unit [.var (.int false (wrap false (i+1)))])
    (w i : Nat) (hw : l.length - i < w) :
    ∃ h, loop c b w [.var (.int false i)] = scanRes (scan d k (l.drop i)) h := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    have hc' := hc i
    by_cases hi : i < l.length
    · rw [ltI_t (by omega)] at hc'
      have hb' := hb i hi
      rw [List.drop_eq_getElem_cons hi, scan]
      cases h1 : eqI k l[i].1
      · cases h2 : ltI k l[i].1
        · rw [h1, h2, wrap_id (by omega) (by omega)] at hb'
          rw [loop_go hc' hb']; exact ih (i+1) (by omega)
        · rw [h1, h2] at hb'; exact ⟨_, loop_ret hc' hb'⟩
      · rw [h1] at hb'; exact ⟨_, loop_ret hc' hb'⟩
    · rw [ltI_f (by omega)] at hc'
      rw [List.drop_eq_nil_of_le (by omega)]; exact ⟨_, loop_stop hc'⟩

/-- `getOrElse` rejects a negative default. Otherwise it scans the sorted arrays. -/
theorem getOrElse_run (W : World F) (w : Nat) (e : Emb F) (k : Int) (d : F)
    (hd : W.fm.le (W.fm.lit 0 1) d = true) (hl : e.sorted.length < 2^31)
    (hw : e.sorted.length < w) :
    outOf (run (base W) 60 w getOrElse (embFields W.fm e) [.int false k, .flt d]) =
      .ok (.flt ((scan d k e.sorted).getD d)) := by
  run_rw scan_loop e.sorted k d hl _ _ w 0 (by omega)
  · cases h : scan d k e.sorted <;> run_rw h <;> krfl
  · intro i
    rw [← List.length_map (as := e.sorted) (fun e : Int × F => (.int false e.1 : Val F))]; krfl
  · intro i hi
    run_rw nth_map (fun e : Int × F => .int false e.1) e.sorted i hi
    run_split h1
    · run_rw nth_map (fun e : Int × F => .flt e.2) e.sorted i hi
      krfl
    · run_split h2
      · krfl
      · krfl

theorem getOrElse_throws (W : World F) (w : Nat) (e : Emb F) (k : Int) (d : F)
    (hd : W.fm.le (W.fm.lit 0 1) d = false) :
    outOf (run (base W) 60 w getOrElse (embFields W.fm e) [.int false k, .flt d]) = .throw := by
  run_end

/-- `getOrElse(clusterId)`, with the published default. -/
def Emb.get (fm : FloatModel F) (e : Emb F) (k : Int) : F :=
  (scan (fm.lit 0 1) k e.sorted).getD (fm.lit 0 1)

theorem contains_run (W : World F) (w : Nat) (e : Emb F) (k : Int) :
    outOf (run (base W) 60 w contains (embFields W.fm e) [.int false k]) =
      .ok (.bool ((e.sorted.map fun e => (.int false e.1 : Val F)).any (keyEq (.int false k)))) := by
  krfl

def Emb.has (e : Emb F) (k : Int) : Bool :=
  (e.sorted.map fun e => (.int false e.1 : Val F)).any (keyEq (.int false k))

/-! ## Derived fields -/

/-- `embFields` gives the lazy members the values that their source computes. -/
theorem lazy_run (W : World F) (w : Nat) (e : Emb F) :
    outOf (run (cosCtx W w) 60 w l2norm (embFields W.fm e) []) = .ok (.flt (e.l2 W.fm)) ∧
    outOf (run (cosCtx W w) 60 w logNorm (embFields W.fm e) []) = .ok (.flt (e.log W.fm)) ∧
    outOf (run (cosCtx W w) 60 w normalizedSortedScores (embFields W.fm e) []) =
      .ok (scoresV (e.normed W.fm)) := by
  have hs : scoresV e.sorted = fltsV (e.sorted.map (·.2)) := by simp [scoresV, fltsV]
  refine ⟨?_, ?_, ?_⟩
  · have h := norm_run W w (e.sorted.map (·.2))
    rw [← hs] at h
    run_call h
    krfl
  · have h := logNorm_run W w (e.sorted.map (·.2))
    rw [← hs] at h
    run_call h
    krfl
  · have h := applyNorm_run W w (e.sorted.map (·.2)) (e.l2 W.fm)
    rw [← hs] at h
    have hn : (bif W.fm.eq (e.l2 W.fm) (W.fm.ofInt 0) then scoresV e.sorted
        else fltsV ((e.sorted.map (·.2)).map (W.fm.div · (e.l2 W.fm)))) = scoresV (e.normed W.fm) := by
      unfold Emb.normed
      cases W.fm.eq (e.l2 W.fm) (W.fm.ofInt 0) <;> simp [scoresV, fltsV]
    rw [hn] at h
    run_call h
    krfl

/-- Exact cosine similarity, as published. -/
theorem cosine_run (W : World F) (w : Nat) (a b : Emb F) (ha : a.sorted.length < 2^31)
    (hb : b.sorted.length < 2^31) (hw : a.sorted.length + b.sorted.length < w) :
    outOf (run (cosCtx W w) 60 w cosineSimilarity (embFields W.fm a) [embV W.fm b]) =
      .ok (.flt (dotLoop W.fm (a.normed W.fm) (b.normed W.fm) (W.fm.lit 0 1))) := by
  have ln (e : Emb F) : (e.normed W.fm).length = e.sorted.length := by
    unfold Emb.normed; cases W.fm.eq (e.l2 W.fm) (W.fm.ofInt 0) <;> simp
  have li (e : Emb F) : idsV e.sorted = idsV (e.normed W.fm) := by
    unfold Emb.normed; cases W.fm.eq (e.l2 W.fm) (W.fm.ofInt 0) <;> simp [idsV]
  have h := dot_run W w (a.normed W.fm) (b.normed W.fm) (by rw [ln]; exact ha)
    (by rw [ln]; exact hb) (by rw [ln, ln]; exact hw)
  rw [← li, ← li] at h
  run_call h
  krfl

end ScalaSource
