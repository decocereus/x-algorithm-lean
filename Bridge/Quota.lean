import Bridge.FairShare
import Bridge.Filters2
import Bridge.Groups

/-! The whole fair-share filter, run from its source: grouping, budget, mask, split. -/
namespace Bridge
open Src
variable {F : Type}

/-- The served type, else the one of the first retrieval source. -/
def servedKey (c : Cand F) : Option String :=
  c.served_type.or (c.retrieval_sources.head?.map (·.served))

@[rust] theorem coerce_ctorV (n : String) (as : Rs) (x : String) :
    coerce (.ty n as) (ctorV x : Val F) = ctorV x := rfl

def servedFn (fm : FloatModel F) := callFn { fm } "Self" servedTypeFn
@[rust] theorem served_eq (fm : FloatModel F) (c : Cand F) (s : Env F) :
    servedFn fm [.val c.enc] s = .ok (optV ctorV (servedKey c)) s := by
  cases h : c.served_type <;> cases h2 : c.retrieval_sources <;>
    simp [servedFn, rust, servedTypeFn, servedKey, h, h2, Source.enc]

theorem positionF_eq {α} (f : Fun F) (e : α → Val F) (p : α → Bool) (s : Env F) (xs : List α)
    (h : ∀ x ∈ xs, f [e x] s = .ok (.bool (p x)) s) (n : Nat) :
    positionF f n (xs.map e) s =
      .ok (optV usz ((xs.findIdx? p).map (n + ·))) s := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, positionF, h x (by simp), bind_ok, asBool,
      ih fun y hy => h y (by simp [hy]), List.findIdx?_cons]
    cases p x with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false, Option.map_map]
      congr 2
      cases xs.findIdx? p with
      | none => rfl
      | some i => simp only [Option.map_some, Function.comp]; congr 1; omega

@[rust] theorem valEq_optCtors (fm : FloatModel F) (a b : Option String) :
    valEq fm (optV ctorV a) (optV ctorV b) = .some (a == b) := by
  cases a <;> cases b <;> simp [optV, valEq, ctorV]; rfl

def idxsV (is : List Nat) : Val F := .list (is.map usz)

def groupEnv (cs : List (Cand F)) (t : List (Option String) × List (List Nat)) : Env F :=
  [("groups", .list (t.2.map idxsV)), ("keys", .list (t.1.map (optV ctorV))),
   ("candidates", .list (cs.map Cand.enc))]

def groupFn (fm : FloatModel F) :=
  callFn { fm, fns := [("served_type", servedFn fm)] } "Self" groupByServedType

/-- The served types in first-encounter order, each with its positions. -/
def groupsOf (cs : List (Cand F)) : List (List Nat) :=
  (cs.map servedKey).eraseDups.map (Fair.spots (cs.map servedKey).zipIdx)

theorem group_eq (fm : FloatModel F) (cs : List (Cand F)) (s : Env F) :
    groupFn fm [.val (.list (cs.map Cand.enc))] s = .ok (.list ((groupsOf cs).map idxsV)) s := by
  have hl : ((cs.map Cand.enc).zipIdx.map fun x => Val.tup [usz x.2, x.1] : List (Val F)) =
      cs.zipIdx.map fun x => .tup [usz x.2, x.1.enc] := by
    rw [List.zipIdx_map, List.map_map]; rfl
  simp [groupFn, rust, groupByServedType]
  rw [show [("groups", .list []), ("keys", .list []), ("candidates", .list (cs.map Cand.enc))] =
      groupEnv cs ([], []) from rfl, hl,
    forLoop_inv (st := groupEnv cs) (step := fun t x => Fair.grow t (servedKey x.1, x.2))
      (Inv := fun t _ => t.1.length = t.2.length)]
  · have h := Fair.grow_inv (cs.map servedKey).zipIdx [] [] (by simp) (by simp)
    rw [List.zipIdx_map, List.foldl_map, List.map_nil, List.nil_append, ← List.zipIdx_map,
      List.zipIdx_map_fst, Fair.firsts_eraseDups, List.nil_append,
      List.filter_eq_self.mpr (by simp)] at h
    simp only [Prod.map, id] at h
    rw [h]
    simp [rust, groupEnv, groupsOf]
  · rintro ⟨K, G⟩ ⟨c, i⟩ l hi
    simp only [Fair.grow]
    cases h : K.findIdx? (· == servedKey c) with
    | none =>
      refine ⟨?_, by simp_all⟩
      simp [rust, groupEnv]
      rw [positionF_eq _ (optV ctorV) (· == servedKey c)]
      · simp [rust, h, idxsV]
      · intro x _; simp [rust]
    | some g =>
      refine ⟨?_, by simp_all⟩
      have hg : g < G.length := hi ▸ (List.findIdx?_eq_some_iff_getElem.mp h).1
      simp [rust, groupEnv]
      rw [positionF_eq _ (optV ctorV) (· == servedKey c)]
      · simp [rust, h, idxsV, hg]
      · intro x _; simp [rust]
  · rfl

/-! ### The mask -/

/-- One flag per candidate: whether it is within its group's allocation. -/
def maskOf (cs : List (Cand F)) (b : Nat) : List Bool := Fair.quota servedKey b cs

def maskFn (fm : FloatModel F) := callFn { fm, fns := [("group_by_served_type", groupFn fm),
  ("fair_share_counts", fairFn fm)] } "Self" selectionMask

@[rust] theorem take_usz (fm : FloatModel F) (vs : List (Val F)) (n : Nat) (s : Env F) :
    M.take fm (.list vs) [.val (usz n)] s = .ok (.list (vs.take n)) s := by
  simp [M.take, usz]

theorem zip_enc {α β} (e : α → Val F) (d : β → Val F) (xs : List α) (ys : List β) :
    List.zipWith (fun a b => Val.tup [e a, d b]) xs ys =
      (xs.zip ys).map fun p => .tup [e p.1, d p.2] := by
  rw [List.zip_eq_zipWith, List.map_zipWith]

theorem set_length (is : List Nat) (sel : List Bool) :
    (is.foldl (fun s i => s.set i true) sel).length = sel.length := by
  induction is generalizing sel with
  | nil => rfl
  | cons i is ih => rw [List.foldl_cons, ih, List.length_set]

def maskEnv (cs : List (Cand F)) (b : Nat) (sel : List Bool) : Env F :=
  [("selected", .list (sel.map .bool)),
   ("keep", .list ((ForYou.allocate (Fair.demand (cs.map servedKey)) b).map usz)),
   ("demands", .list ((Fair.demand (cs.map servedKey)).map usz)),
   ("groups", .list ((groupsOf cs).map idxsV)), ("budget", usz b),
   ("candidates", .list (cs.map Cand.enc))]

theorem mask_eq (fm : FloatModel F) (cs : List (Cand F)) (b : Nat) (s : Env F)
    (hc : cs.length < 2 ^ 64) (hb : b < 2 ^ 64) :
    maskFn fm [.val (.list (cs.map Cand.enc)), .val (usz b)] s =
      .ok (.list ((maskOf cs b).map .bool)) s := by
  have hd : (Fair.demand (cs.map servedKey)).sum < 2 ^ 64 := by
    rw [Fair.demand_total, List.length_map]; exact hc
  have hf := fun s => fairShare_eq fm (Fair.demand (cs.map servedKey)) b s hd hb
  simp [maskFn, rust, selectionMask, group_eq]
  rw [mapF_eq _ idxsV List.length usz]
  · have hg : (groupsOf cs).map List.length = Fair.demand (cs.map servedKey) := by
      rw [groupsOf, List.map_map, Fair.demand]
      exact List.map_congr_left fun k _ => Fair.spots_length _ _
    rw [hg]
    simp [rust, hf]
    simp only [show (usz cs.length : Val F) = .int .usize (cs.length : Int) from rfl]
    simp [rust]
    rw [zip_enc, show [("selected", .list (List.replicate cs.length (.bool false))),
        ("keep", .list ((ForYou.allocate (Fair.demand (cs.map servedKey)) b).map usz)),
        ("demands", .list ((Fair.demand (cs.map servedKey)).map usz)),
        ("groups", .list ((groupsOf cs).map idxsV)), ("budget", usz b),
        ("candidates", .list (cs.map Cand.enc))] =
        maskEnv cs b (List.replicate cs.length false) by simp [maskEnv],
      forLoop_inv (st := maskEnv cs b)
        (step := fun sel p => (p.1.take p.2).foldl (fun s i => s.set i true) sel)
        (Inv := fun sel l => sel.length = cs.length ∧ ∀ p ∈ l, ∀ i ∈ p.1, i < cs.length)]
    · have h := Fair.marks_mask (cs.map servedKey)
        (ForYou.allocate (Fair.demand (cs.map servedKey)) b)
        (by rw [Fair.allocate_length, Fair.demand, List.length_map])
      rw [Fair.marks, List.length_map] at h
      rw [groupsOf, h]
      simp [rust, maskEnv, maskOf, Fair.quota]
    · rintro sel ⟨g, n⟩ l ⟨h1, h2⟩
      refine ⟨?_, by rw [set_length]; exact h1, fun p hp => h2 p (List.mem_cons_of_mem _ hp)⟩
      simp [rust, maskEnv, idxsV]
      rw [← List.map_take, show [("count", usz n), ("group", .list (g.map usz)), ("selected", .list (sel.map .bool)),
          ("keep", .list ((ForYou.allocate (Fair.demand (cs.map servedKey)) b).map usz)),
          ("demands", .list ((Fair.demand (cs.map servedKey)).map usz)),
          ("groups", .list ((groupsOf cs).map idxsV)), ("budget", usz b),
          ("candidates", .list (cs.map Cand.enc))] =
          (fun sel => ("count", usz n) :: ("group", idxsV g) :: maskEnv cs b sel) sel from rfl,
        forLoop_inv (st := fun sel => ("count", usz n) :: ("group", idxsV g) :: maskEnv cs b sel)
          (step := fun s i => s.set i true)
          (Inv := fun sel l => sel.length = cs.length ∧ ∀ i ∈ l, i < cs.length)]
      · simp [rust, maskEnv]
      · rintro sel i l ⟨h3, h4⟩
        have hi := h4 i (by simp)
        refine ⟨?_, by simpa using h3, fun j hj => h4 j (List.mem_cons_of_mem _ hj)⟩
        simp [rust, maskEnv, h3, hi]
      · exact ⟨h1, fun i hi => h2 (g, n) (by simp) i (List.mem_of_mem_take hi)⟩
    · refine ⟨by simp, fun p hp i hi => ?_⟩
      have hp := List.of_mem_zip (a := p.1) (b := p.2) hp
      obtain ⟨k, _, hk⟩ := List.mem_map.mp hp.1
      rw [← hk, Fair.spots] at hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      have := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hx).1
      simpa using (List.getElem?_eq_some_iff.mp this).1
  · intro x _; simp [rust, idxsV]

/-! ### The filter -/

/-- A closure that reads one flag per element. -/
theorem splitF_flags (f : Fun F) (st : List Bool → Env F) (bs : List Bool) (cs : List (Cand F))
    (h : ∀ (c : Cand F) b bs, f [c.enc] (st (b :: bs)) = .ok (.bool b) (st bs))
    (hl : bs.length = cs.length) :
    splitF f (cs.map Cand.enc) (st bs) =
      .ok (((cs.zip bs).filter (·.2)).map fun x => x.1.enc,
        ((cs.zip bs).filter (!·.2)).map fun x => x.1.enc) (st []) := by
  induction cs generalizing bs with
  | nil => cases bs <;> simp_all [splitF]
  | cons c cs ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.map_cons, splitF, h, bind_ok, asBool, ih bs (by simpa using hl)]
      cases b <;> simp

def flagEnv (q : Query F) (cs : List (Cand F)) (b : Nat) (bs : List Bool) : Env F :=
  [("selected", .list (bs.map .bool)), ("budget", usz b), ("candidates", .list (cs.map Cand.enc)),
   ("query", q.enc), ("self", .ctor "Self" [])]

/-- Keeps the candidates whose flag in `maskOf` is set, in input order. -/
theorem fairShareFilter_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) (b : Nat)
    (hq : assoc "PhoenixScoresResultSize" q.params = .some (.int .u32 b))
    (hb : b < 2 ^ 32) (hc : cs.length < 2 ^ 64) :
    runFilter (pctx fm [("selection_mask", maskFn fm)]) fairShareFilter q cs =
      .some (.struct "FilterResult"
        [("kept", .list (((cs.zip (maskOf cs b)).filter (·.2)).map fun x => x.1.enc)),
         ("removed", .list (((cs.zip (maskOf cs b)).filter (!·.2)).map fun x => x.1.enc))]) := by
  have hb' : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hw : wrap .usize (b : Int) = b := wrap_nat .usize b (2 ^ 64) rfl hi_usize hb'
  have hm := fun s => mask_eq fm cs b s hc hb'
  simp [runFilter, rust, fairShareFilter, hq, hw, hm]
  rw [show [("selected", .list ((maskOf cs b).map .bool)), ("budget", usz b),
        ("candidates", .list (cs.map Cand.enc)), ("query", q.enc), ("self", .ctor "Self" [])] =
      flagEnv q cs b (maskOf cs b) from rfl,
    partition_state fm _ _ false _ (flagEnv q cs b []) _ _ (by simp [Cand.enc, isRef])
      (splitF_flags _ (flagEnv q cs b) (maskOf cs b) cs ?_ ?_)]
  · simp [rust]
  · intro c b bs
    simp [rust, flagEnv]
  · rw [maskOf, Fair.quota_length]

/-- The kept candidates are `ForYou.quotas` of the same posts. `code` is any
faithful encoding of served types as numbers, and post identifiers are distinct,
as after `DropDuplicatesFilter`. -/
theorem mask_quotas (cs : List (Cand F)) (b : Nat) (f : Cand F → ForYou.Item)
    (code : Option String → Nat) (hcode : ∀ a b, code a = code b → a = b)
    (hf : ∀ c, (f c).source = code (servedKey c))
    (hid : (cs.map fun c => (f c).post.id).Nodup) :
    ((cs.zip (maskOf cs b)).filter (·.2)).map (fun x => f x.1) = ForYou.quotas (cs.map f) b := by
  have hq : Fair.quota ForYou.Item.source b (cs.map f) = maskOf cs b := by
    rw [Fair.quota_map, maskOf, ← Fair.quota_rename code hcode servedKey]
    exact congrArg (fun k => Fair.quota k b cs) (funext hf)
  rw [Fair.quotas_eq _ _ (by rw [List.map_map]; exact hid), hq]
  clear hq hid
  generalize maskOf cs b = m
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    cases m with
    | nil => rfl
    | cons a m =>
      have := ih m
      cases a <;> simpa using this

/-- The published budgets, on groups of the published sizes. -/
theorem budget_loss_source (fm : FloatModel F) :
    run { fm } fairShareCounts [.list ([1200, 1200, 430].map usz), usz 2800] =
      .some (.list ([1187, 1187, 426].map usz)) ∧
    run { fm } fairShareCounts [.list ([1200, 1200, 430].map usz), usz 2801] =
      .some (.list ([1188, 1188, 425].map usz)) := by
  rw [fairShare_source _ _ _ (by decide) (by decide), fairShare_source _ _ _ (by decide) (by decide),
    ForYou.published_budget_loss.1, ForYou.published_budget_loss.2]
  exact ⟨rfl, rfl⟩

end Bridge
