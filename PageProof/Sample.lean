import PageProof.Draw
import PageProof.Normal
import PageProof.Sorts

/-! The parsed `sample_plackett_luce` computes `drawAll`. -/
namespace PageProof
open Bridge SelectorProof
variable {F : Type}

/-- `SlotPick` -/
def slotPick (p : Nat × F) : Val F := .struct "SlotPick" [("pool_index", usz p.1), ("prob", .flt p.2)]

/-- The loop over the weights. -/
theorem spend_run (fm : FloatModel F) (f : Val F → Env F → Res F (Val F)) (st : F → Nat → Env F) (last : Nat)
    (stop : ∀ x w j, fm.le (fm.sub x w) (fm.lit 0 1) = true → f (.tup [usz j, .flt w]) (st x last) = .brk (st (fm.sub x w) j))
    (go : ∀ x w j, fm.le (fm.sub x w) (fm.lit 0 1) = false → f (.tup [usz j, .flt w]) (st x last) = .ok .unit (st (fm.sub x w) last))
    (ws : List F) (j : Nat) (x : F) : forLoop f ((ws.zipIdx j).map fun p => .tup [usz p.2, .flt p.1]) (st x last) =
      .ok .unit (st (spend fm last ws j x).1 (spend fm last ws j x).2) := by
  induction ws generalizing j x with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.zipIdx_cons, List.map_cons, forLoop, spend]
    cases h : fm.le (fm.sub x w) (fm.lit 0 1) with
    | true => rw [stop x w j h]; simp
    | false => rw [go x w j h]; simp [ih]

/-- The `while` loop. -/
theorem rounds_run (W : World F) (logits : List F) (f : Val F → Env F → Res F (Val F)) (st : List Nat → Nat → List (Nat × F) → Env F)
    (stop : ∀ n ps, f (.bool true) (st [] n ps) = .brk (st [] n ps))
    (go : ∀ rem n ps, rem ≠ [] → (∀ i ∈ rem, i < logits.length) → rem.length ≤ logits.length → f (.bool true) (st rem n ps) =
      .ok .unit (st (rem.eraseIdx (chosen W logits n rem)) (n + 1) (ps ++ [(rem[chosen W logits n rem]?.getD 0, probOf W logits n rem)])))
    (fuel k n : Nat) (rem : List Nat) (ps : List (Nat × F)) (hf : k < fuel) (hk : rem.length = k) (hb : ∀ i ∈ rem, i < logits.length)
    (hl : rem.length ≤ logits.length) :
    forLoop f (List.replicate fuel (.bool true) ++ [.bool false]) (st rem n ps) =
      .ok .unit (st [] (n + k) (ps ++ sampled W logits k n rem)) := by
  induction k generalizing fuel n rem ps with
  | zero =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have : rem = [] := List.length_eq_zero_iff.mp hk
    subst this
    simp [List.replicate_succ, forLoop, stop, sampled]
  | succ k ih =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have hn : rem ≠ [] := by rintro rfl; simp at hk
    have hc := chosen_lt W logits n hn
    have he : (rem.eraseIdx (chosen W logits n rem)).length = k := by rw [List.length_eraseIdx_of_lt hc]; omega
    simp only [List.replicate_succ, List.cons_append, forLoop, go rem n ps hn hb hl]
    rw [ih _ _ _ _ (by omega) he (fun i m => hb i (List.mem_of_mem_eraseIdx m)) (by omega)]
    cases rem with
    | nil => exact absurd rfl hn
    | cons r rem => simp only [sampled, List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_comm 1]

@[rust] theorem rd_rng (fm : FloatModel F) (s : Env F) (n : Nat) : rd fm s (rngV n) = .some (rngV n) := rfl
@[rust] theorem place_rng (l n : Nat) : varPlace l (rngV n : Val F) = (l, []) := rfl

theorem random_run (W : World F) {l n : Nat} {s : Env F} (h : atLevel l s = .some (rngV n)) :
    randomMeth W [.val (.ref l [])] s = .ok (.flt (W.draw n)) (setLevel l (rngV (n + 1)) s) := by
  simp [randomMeth, readPl, readP, writePl, writeP, h, rngV, usz]

theorem eraseIdx_enc {α β : Type} (e : α → β) (xs : List α) (i : Nat) : (xs.map e).eraseIdx i = (xs.eraseIdx i).map e := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [ih]

theorem remove_run (fm : FloatModel F) {α : Type} (e : α → Val F) {xs : List α} {l i : Nat} {s : Env F} (h : atLevel l s = .some (.list (xs.map e)))
    (hi : i < xs.length) : removeMeth fm [.val (.ref l []), .val (usz i)] s = .ok (e xs[i]) (setLevel l (.list ((xs.eraseIdx i).map e)) s) := by
  simp [removeMeth, onList, readPl, readP, writePl, writeP, h, usz, hi, eraseIdx_enc]

/-- The variables between two rounds. -/
def around (logits : List F) (rem : List Nat) (n : Nat) (ps : List (Nat × F)) : Env F :=
  [("picks", .list (ps.map slotPick)), ("remaining", .list (rem.map usz)), ("rng", rngV n), ("logits", .list (logits.map .flt))]

theorem weights_length (W : World F) (logits : List F) (rem : List Nat) : (weights W logits rem).length = rem.length := by simp [weights]

theorem fold_flt (fm : FloatModel F) (f : Fun F) (s : Env F) (h : ∀ x y, f [.flt x, .flt y] s = .ok (.flt (fm.max x y)) s) (xs : List F)
    (a : F) : foldF f (.flt a) (xs.map .flt) s = .ok (.flt (xs.foldl fm.max a)) s := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [foldF, h, ih]

theorem asFlts_eq (xs : List F) : asFlts (xs.map .flt) = .some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [asFlts, ih]

theorem sum_flt (fm : FloatModel F) {xs : List F} (h : xs ≠ []) (s : Env F) : sumV fm (xs.map .flt) s = .ok (.flt (total fm xs)) s := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs =>
    have := asFlts_eq (x :: xs)
    simp only [List.map_cons] at this ⊢
    simp only [sumV, this, Option.map_some, need, total]

theorem sample_run (W : World F) (logits : List F) (l : Nat) (s : Env F) (hf : logits.length < W.fuel) (hs : logits.length < 2 ^ 64)
    (hr : atLevel l s = .some (rngV 0)) :
    W.sample [.val (.list (logits.map .flt)), .val (.ref l [])] s =
      .ok (.list ((drawAll W logits).map slotPick)) (setLevel l (rngV logits.length) s) := by
  simp [World.sample, World.sampleWith, Src.samplePlackettLuce.norm_eq, Src.samplePlackettLuce.tree, rust, hr, -List.map_map]
  dsimp only [usz]
  simp [rust, whileFn, -List.map_map]
  rw [show [("picks", Val.list []), ("remaining", .list ((List.range' 0 logits.length).map fun i => usz i)), ("rng", rngV 0),
    ("logits", .list (logits.map .flt))] = around logits (List.range logits.length) 0 [] by simp [around, List.range_eq_range'],
    rounds_run W logits _ (around logits) _ _ W.fuel logits.length 0 (List.range logits.length) [] hf (by simp)
      (fun _ m => List.mem_range.mp m) (by simp)]
  · simp [around, rust, drawAll]
  · intro n ps
    simp [around, rust]
  · intro rem n ps hn hb hl
    have hc := chosen_lt W logits n hn
    simp [around, rust, hn, -List.map_map]
    have hw : weights W logits rem ≠ [] := by
      intro h; have := congrArg List.length h; rw [weights_length] at this; exact hn (List.length_eq_zero_iff.mp this)
    obtain ⟨m, hm⟩ : ∃ m, rem.length = m + 1 := ⟨rem.length - 1, by have := List.length_pos_iff.mpr hn; omega⟩
    rw [mapF_eq _ usz (fun i => logits[i]?.getD W.fm.negInf) .flt _ _ (by intro i m; simp [rust, hb i m])]
    simp [rust, infinities, -List.map_map]
    rw [fold_flt W.fm _ _ (by intro x y; simp [maxFn])]
    simp only [bind_ok]
    simp [rust, -List.map_map]
    rw [show List.foldl W.fm.max W.fm.negInf (rem.map fun i => logits[i]?.getD W.fm.negInf) = topLogit W.fm logits rem from rfl,
      mapF_eq _ usz (fun i => W.exp (W.fm.sub (logits[i]?.getD W.fm.negInf) (topLogit W.fm logits rem))) .flt _ _
        (by intro i m; simp [rust, hb i m, expMeth]), show (rem.map fun i => W.exp (W.fm.sub (logits[i]?.getD W.fm.negInf) (topLogit W.fm logits rem))) = weights W logits rem from rfl]
    simp [rust, -List.map_map]
    rw [sum_flt W.fm hw]
    simp [rust, -List.map_map]
    rw [random_run W (n := n) (by simp [rust])]
    have hk : (mkInt .usize (m : Int) : Option (Val F)) = .some (usz m) := mkInt_nat .usize m (2 ^ 64) rfl hi_usize (by omega)
    simp [rust, hm, hk, -List.map_map]
    rw [List.zipIdx_map, List.map_map, show ((fun x : Val F × Nat => Val.tup [usz x.2, x.1]) ∘ Prod.map Val.flt id) =
      (fun p => .tup [usz p.2, .flt p.1]) from rfl, spend_run W.fm _ (fun x j => [("chosen", usz j), ("draw", .flt x), ("total", .flt (total W.fm (weights W logits rem))),
      ("weights", .list ((weights W logits rem).map .flt)), ("max_logit", .flt (topLogit W.fm logits rem)), ("picks", .list (ps.map slotPick)),
      ("remaining", .list (rem.map usz)), ("rng", rngV (n + 1)), ("logits", .list (logits.map .flt))])]
    · have hc' : (spend W.fm m (weights W logits rem) 0 (W.fm.mul (W.draw n) (total W.fm (weights W logits rem)))).2 = chosen W logits n rem := by
        simp [chosen, hm]
      rw [hc']
      generalize (spend W.fm m _ _ _).1 = left
      have hc2 : chosen W logits n rem < (weights W logits rem).length := by rw [weights_length]; exact hc
      simp [rust, hc, hc2, -List.map_map]
      rw [remove_run W.fm usz (by simp [rust]) hc]
      simp [rust, slotPick, probOf, hc2]
    · intro x w j h
      simp [rust, h]
    · intro x w j h
      simp [rust, h]
end PageProof
