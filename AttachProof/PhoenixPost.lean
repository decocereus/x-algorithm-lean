import AttachProof.Parts

/-! One post in the parsed `PhoenixScorer::score`: the closure at its end gives `marksOf`. -/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc setAssoc)
open OutcomeProof (M Fn Past Event Reply Env Flow Out go next within need stuck call metric optV u64 usz okV errV fieldOf setField mapF client result respV after)
set_option linter.unusedSimpArgs false
variable {F α β : Type} (A : Services F)

/-- A choice between two values is one value. -/
theorem go_ite (c : Prop) [Decidable c] (x y : α) (s : Env F) : (if c then go x s else go y s) = go (if c then x else y) s := by split <;> rfl
theorem ctor_ite (c : Prop) [Decidable c] (x y : String) : (if c then Val.ctor x [] else .ctor y [] : Val F) = .ctor (if c then x else y) [] := by
  split <;> rfl

theorem serve_some (q : Query F) (n : Nat) : serveTime q (some n) = .int .i64 (Bridge.wrap .i64 n) := by
  unfold serveTime; rw [Option.elim_some]

theorem time_run (q : Query F) (now : Option Nat) (W : World F) (s : Env F) : Lib.mapOr (optV u64 now : Val F) [.val (.int .i64 q.time),
    .fn (enclose ((Rs.var "ms").cons .nil) (eval ((Rs.var "ms").cast (Rs.ty "i64" .nil)) W) s)] = pure (serveTime q now) := by
  cases now with
  | none => rfl
  | some n =>
    rw [serve_some, OutcomeProof.optV_some, Lib.mapOr]
    runs []

attribute [local irreducible] serveTime Bridge.wrap

/-- The map that the text collects from the picks. -/
def slotsOf (picks : List (Pick F)) : List (Val F × Val F) :=
  (mapFrom ((picks.mapIdx Prod.mk).map fun x => .tup [u64 x.2.id, .tup [slotV (x.1 % 4294967296), .flt x.2.prob]]) []).getD []

theorem mapFind_drop {k id : Int} (h : k ≠ id) (m : List (Val F × Val F)) : OutcomeProof.mapFind id (OutcomeProof.mapDrop k m) = OutcomeProof.mapFind id m := by
  induction m with
  | nil => rfl
  | cons x m ih =>
    unfold OutcomeProof.mapDrop
    split
    · next heq => cases heq
    · next t a v r heq =>
      cases heq
      by_cases c : a = k
      · simp [c, OutcomeProof.mapFind, h, ih]
      · simp [c, OutcomeProof.mapFind, ih]
    · next p r n heq =>
      cases heq
      unfold OutcomeProof.mapFind
      split
      · next heq => cases heq
      · next heq => cases heq; exact (n _ _ _ rfl).elim
      · next heq => cases heq; exact ih

theorem slots_from (l : List (Nat × Pick F)) (m : List (Val F × Val F)) :
    ∃ m', mapFrom (l.map fun x => .tup [u64 x.2.id, .tup [slotV (x.1 % 4294967296), .flt x.2.prob]]) m = some m' ∧ ∀ id : Nat,
      OutcomeProof.mapFind id m' = ((l.reverse.find? (·.2.id = id)).map fun x => .tup [slotV (x.1 % 4294967296), .flt x.2.prob]).or
        (OutcomeProof.mapFind id m) := by
  induction l generalizing m with
  | nil => exact ⟨m, rfl, fun id => by simp⟩
  | cons x l ih =>
    obtain ⟨m', e, h⟩ := ih ((u64 x.2.id, .tup [slotV (x.1 % 4294967296), .flt x.2.prob]) :: OutcomeProof.mapDrop x.2.id m)
    refine ⟨m', e, fun id => ?_⟩
    rw [h id, List.reverse_cons, List.find?_append]
    cases l.reverse.find? (·.2.id = id) with
    | some y => simp
    | none =>
      by_cases c : x.2.id = id
      · simp [c, OutcomeProof.mapFind, u64]
      · have c' : (x.2.id : Int) ≠ id := by omega
        simp [c, OutcomeProof.mapFind, u64, mapFind_drop c', c']

theorem slots_map (picks : List (Pick F)) :
    mapFrom ((picks.mapIdx Prod.mk).map fun x => .tup [u64 x.2.id, .tup [slotV (x.1 % 4294967296), .flt x.2.prob]]) [] = some (slotsOf picks) := by
  obtain ⟨m, e, -⟩ := slots_from (picks.mapIdx Prod.mk) []
  rw [slotsOf, e]; rfl

/-- The map gives the last pick with an id. -/
theorem slots_find (picks : List (Pick F)) (id : Nat) : OutcomeProof.mapFind id (slotsOf picks) =
    (slotOf picks id).map fun x => .tup [slotV (x.1 % 4294967296), .flt x.2] := by
  obtain ⟨m, e, h⟩ := slots_from (picks.mapIdx Prod.mk) []
  rw [slotsOf, e, Option.getD_some, h id, slotOf, Option.map_map]
  simp [OutcomeProof.mapFind, Function.comp_def]

/-- What the rest of the text needs to know about the variables. -/
structure Known (q : Query F) (ps : List (Post F)) (now : Option Nat) (a : Val F) (s : Env F) : Prop where
  query : assoc "query" s = some q.enc
  posts : assoc "candidates" s = some (.list (ps.map Post.enc))
  now : assoc "last_scored_at_ms" s = some (optV u64 now)
  answer : assoc "predictions" s = some a

variable {A} {q : Query F} {k : Dials F} {ps : List (Post F)} {now : Option Nat} {a : Val F} {s : Env F}

theorem two32 : (2 : Nat) ^ 32 = 4294967296 := rfl
theorem two32' : (2 : Int) ^ 32 = 4294967296 := rfl
theorem map_opt (e g : α → Val F) (x : Option α) (f : Fn F) (h : ∀ a, f [e a] = pure (g a)) : Lib.map (optV e x) [.fn f] = pure (optV g x) := by
  cases x with
  | none => rfl
  | some a => rw [OutcomeProof.optV_some, Lib.map, h a]; rfl
theorem optV_map (e : β → Val F) (f : α → β) (x : Option α) : optV e (x.map f) = optV (fun a => e (f a)) x := by cases x <;> rfl

/-- The closure that makes one result. -/
theorem post_run (n : Known q ps now a s) (vm : Option (Attach F)) (p : Post F)
    (h1 : assoc "decode_slots" s = some (.map (slotsOf (A.read a).picks))) (h2 : assoc "ranker_vm_rank" s = some (optV Attach.enc vm))
    (h3 : assoc "home_excursion_scores" s = some (.bool k.excursion)) (h4 : assoc "continuous_indices" s = some (.list (k.indices.map u64)))
    (r : Reads q.req.base.params k) :
    enclose ((Rs.var "c").cons Rs.nil) (eval (.blk (rest% Src.phoenixScore "decode_slot")) (base A (phoenixParts A))) s [p.enc] =
      pure (fromMarks A (marksOf A q k now (A.read a) vm p)).enc := by
  unfold phoenixParts
  have key := over_marks A.blank (marksOf A q k now (A.read a) vm p)
  rw [show (marksOf A q k now (A.read a) vm p).scores = scoresOf A k (A.read a) p.original from rfl] at key
  cases x : k.excursion <;>
  · runs [n.query, n.posts, n.now, n.answer, h1, h2, h3, h4, original_run, slots_find, values_run, future_run, excursion_run, OutcomeProof.param,
      r.tag, optV_map, x]
    refine Eq.trans (OutcomeProof.lazy_bind _ (map_opt _ _root_.id _ _ (by intro v; rfl))) ?_
    runs [n.query, n.answer, h2, original_run, OutcomeProof.param, r.tag]
    refine Eq.trans (OutcomeProof.lazy_bind _ (map_opt _ (fun v => A.slateOf v) _ _ (by intro v; runs []))) ?_
    runs [n.query, n.now, n.answer, h2, original_run, OutcomeProof.param, r.tag]
    refine Eq.trans (OutcomeProof.lazy_bind _ (map_opt _ (fun v : Nat × F => slotV (v.1 % 4294967296)) _ _ (by intro v; runs []))) ?_
    runs [h2]
    refine Eq.trans (OutcomeProof.lazy_bind _ (map_opt _ (fun v : Nat × F => .flt v.2) _ _ (by intro v; runs []))) ?_
    have w : Bridge.wrap .u32 k.tag = k.tag % 2 ^ 32 := wrap_u32 _
    runs [h2, w]
    refine Eq.trans (OutcomeProof.lazy_bind _ (m' := pure (fromMarks A (marksOf A q k now (A.read a) vm p)).enc)
      (congrArg (need "PostCandidate") (Eq.trans ?_ key))) ?_
    · simp only [marksOf, scoresOf, optV_map, fltV, x, Bool.false_eq_true, ite_true, ite_false, OutcomeProof.optV_some, two32, two32']; rfl
    · runs []
end AttachProof
