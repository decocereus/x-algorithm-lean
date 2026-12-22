import Std

/-!
Phoenix training at xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122.
Checkpoint save and restore, optimizer steps, value losses and label preparation.

Checkpoint leaves are arbitrary bit patterns, so the round trip is about exact bits.
Optimizer and loss sections use exact rationals. Square roots and exponentials are
inputs with stated laws. Source map, assumptions and gaps: notes/Training.md.
-/
namespace Training
set_option maxHeartbeats 1000000

section checkpoint

/-! ## Leaf names. xai_checkpointing/tree_util.py:7-24 -/

def keystr : List (List Char) → List Char
  | [] => []
  | [a] => a
  | a :: b :: r => a ++ '.' :: keystr (b :: r)

def Dotless (p : List (List Char)) : Prop := ∀ a ∈ p, '.' ∉ a

theorem split_dot {a b x y : List Char} (ha : '.' ∉ a) (hb : '.' ∉ b)
    (h : a ++ '.' :: x = b ++ '.' :: y) : a = b ∧ x = y := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simpa using h
    | cons c b => simp at h hb; exact absurd h.1 hb.1
  | cons c a ih => cases b with
    | nil => simp at h ha; exact absurd h.1.symm ha.1
    | cons d b =>
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.mem_cons, not_or] at ha hb
      obtain ⟨h1, h2⟩ := ih ha.2 hb.2 h.2
      exact ⟨by rw [h.1, h1], h2⟩

-- Two leaves share a checkpoint name only if they are the same leaf.
theorem keystr_injective : ∀ {p q : List (List Char)}, p ≠ [] → q ≠ [] → Dotless p → Dotless q →
    keystr p = keystr q → p = q
  | [], _, hp, _, _, _, _ => absurd rfl hp
  | _, [], _, hq, _, _, _ => absurd rfl hq
  | [a], [b], _, _, _, _, h => by simpa [keystr] using h
  | [a], b :: c :: r, _, _, hp, _, h => by
    simp only [keystr] at h
    exact absurd (h ▸ (by simp : '.' ∈ b ++ '.' :: keystr (c :: r))) (hp a (by simp))
  | a :: c :: r, [b], _, _, _, hq, h => by
    simp only [keystr] at h
    exact absurd (h ▸ (by simp : '.' ∈ a ++ '.' :: keystr (c :: r))) (hq b (by simp))
  | a :: c :: r, b :: d :: s, _, _, hp, hq, h => by
    simp only [keystr] at h
    obtain ⟨h1, h2⟩ := split_dot (hp a (by simp)) (hq b (by simp)) h
    rw [h1, keystr_injective (by simp) (by simp) (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hq x (List.mem_cons_of_mem _ hx)) h2]

-- A dot inside one key breaks this.
theorem keystr_collision : keystr [['a', '.', 'b']] = keystr [['a'], ['b']] := by decide

/-! ## Broadcast from the one replica that read the file. common.py:87-140, load.py:607-640
The all-reduce may add replicas in any order, so the order is an arbitrary tree. -/

-- What addition does when one side is +0. `canon` maps -0 to +0 and quiets NaNs.
structure ZeroAdd (B : Type) where
  add : B → B → B
  zero : B
  canon : B → B
  add_zero : ∀ x, add x zero = canon x
  zero_add : ∀ x, add zero x = canon x
  canon_canon : ∀ x, canon (canon x) = canon x
  canon_zero : canon zero = zero

inductive Tree (R : Type) where
  | leaf (r : R)
  | node (a b : Tree R)

def Tree.leaves : Tree R → List R
  | .leaf r => [r]
  | .node a b => a.leaves ++ b.leaves

def Tree.eval (A : ZeroAdd B) (f : R → B) : Tree R → B
  | .leaf r => f r
  | .node a b => A.add (a.eval A f) (b.eval A f)

def Tree.single : Tree R → Bool
  | .leaf _ => true
  | .node _ _ => false

variable {R Q I B : Type} [DecidableEq R]

theorem eval_absent (A : ZeroAdd B) (src : R) (x : R → B) : ∀ t : Tree R, src ∉ t.leaves →
    t.eval A (fun r => if r = src then x r else A.zero) = A.zero
  | .leaf r, h => by
    simp only [Tree.leaves, List.mem_singleton] at h
    simp only [Tree.eval]; rw [ite_eq_right (fun e => h e.symm)]
  | .node a b, h => by
    simp only [Tree.leaves, List.mem_append, not_or] at h
    simp only [Tree.eval, eval_absent A src x a h.1, eval_absent A src x b h.2, A.add_zero, A.canon_zero]

theorem eval_present (A : ZeroAdd B) (src : R) (x : R → B) : ∀ t : Tree R, t.leaves.Nodup →
    src ∈ t.leaves → t.eval A (fun r => if r = src then x r else A.zero) =
      if t.single then x src else A.canon (x src)
  | .leaf r, _, h => by
    simp only [Tree.leaves, List.mem_singleton] at h
    simp [Tree.eval, Tree.single, h]
  | .node a b, hn, h => by
    simp only [Tree.leaves, List.nodup_append] at hn
    simp only [Tree.leaves, List.mem_append] at h
    simp only [Tree.eval, Tree.single, Bool.false_eq_true, ite_false]
    by_cases ha : src ∈ a.leaves
    · have hb : src ∉ b.leaves := fun hb => hn.2.2 src ha src hb rfl
      rw [eval_present A src x a hn.1 ha, eval_absent A src x b hb, A.add_zero]
      split <;> simp [A.canon_canon]
    · have hb := h.resolve_left ha
      rw [eval_absent A src x a ha, eval_present A src x b hn.2.1 hb, A.zero_add]
      split <;> simp [A.canon_canon]

/-! IEEE-style bit patterns: `e` exponent bits, `m` mantissa bits.
float32 is 8/23, bfloat16 is 8/7, float16 is 5/10. -/
structure Flt (e m : Nat) where
  neg : Bool
  exp : BitVec e
  man : BitVec m
deriving DecidableEq

def Flt.pzero : Flt e m := ⟨false, 0#e, 0#m⟩
def Flt.nzero : Flt e m := ⟨true, 0#e, 0#m⟩
def Flt.isNaN (x : Flt e m) : Bool := x.exp == BitVec.allOnes e && x.man != 0#m

def Flt.canon (quiet : BitVec m) (x : Flt e m) : Flt e m :=
  if x = .nzero then .pzero else if x.isNaN then { x with man := x.man ||| quiet } else x

theorem or_ne_zero {m : Nat} (a b : BitVec m) (h : a ≠ 0#m) : a ||| b ≠ 0#m := by
  intro h0; apply h; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (·.getLsbD i) h0
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
  simpa using this.1

theorem canon_idem {e m : Nat} (q : BitVec m) (x : Flt e m) :
    (x.canon q).canon q = x.canon q := by
  unfold Flt.canon
  by_cases h : x = .nzero
  · simp only [h, ite_true]
    simp [Flt.isNaN, Flt.pzero, Flt.nzero]
  · simp only [h, ite_false]
    by_cases hn : x.isNaN = true
    · have hm : x.man ≠ 0#m := by simp [Flt.isNaN] at hn; exact hn.2
      have he : x.exp = BitVec.allOnes e := by simp [Flt.isNaN] at hn; exact hn.1
      have h1 : ({ x with man := x.man ||| q } : Flt e m) ≠ .nzero := by
        intro hc; exact or_ne_zero _ q hm (congrArg Flt.man hc)
      have h2 : ({ x with man := x.man ||| q } : Flt e m).isNaN = true := by
        simp only [Flt.isNaN, he, BEq.rfl, Bool.true_and, bne_iff_ne]; exact or_ne_zero _ q hm
      simp only [hn, ite_true, h1, ite_false, h2, BitVec.or_assoc, BitVec.or_self]
    · simp [hn, h]

-- Any float addition that treats +0 this way. `other` is every remaining case.
def fltAdd (q : BitVec m) (other : Flt e m → Flt e m → Flt e m) : ZeroAdd (Flt e m) where
  zero := .pzero
  canon := Flt.canon q
  add x y := if y = .pzero then x.canon q else if x = .pzero then y.canon q else other x y
  add_zero x := by simp
  zero_add x := by
    by_cases h : x = .pzero
    · simp [h]
    · simp [h]
  canon_canon := canon_idem q
  canon_zero := by simp [Flt.canon, Flt.pzero, Flt.nzero, Flt.isNaN]

-- With two or more replicas a value survives unless it is -0 or a signalling NaN.
theorem canon_fixed_iff {e m : Nat} (q : BitVec m) (x : Flt e m) :
    x.canon q = x ↔ x ≠ .nzero ∧ (x.isNaN = true → x.man ||| q = x.man) := by
  unfold Flt.canon
  by_cases h : x = .nzero
  · simp [h, Flt.pzero, Flt.nzero]
  · by_cases hn : x.isNaN = true
    · simp only [h, hn, ite_false, ite_true, ne_eq, not_false_eq_true, true_and, forall_const]
      constructor
      · intro hc; exact congrArg Flt.man hc
      · intro hc; rw [hc]
    · simp [h, hn]

theorem neg_zero_lost {e m : Nat} (q : BitVec m) :
    (Flt.nzero : Flt e m).canon q = .pzero ∧ (Flt.pzero : Flt e m) ≠ .nzero := by
  simp [Flt.canon, Flt.pzero, Flt.nzero]

/-! ## One leaf: save, read, broadcast
Devices are (replica, rest of mesh). `box d i` says device d holds element i.
orbax writes the shards of one replica set; load.py:275-311 copies store elements
into each masked shard. -/

structure Leaf (D I B : Type) where
  box : D → I → Bool
  loc : D → I → B

def Holds (l : Leaf D I B) (g : I → B) : Prop := ∀ d i, l.box d i = true → l.loc d i = g i

def store (writers : List D) (l : Leaf D I B) (blank : I → B) : I → B :=
  writers.foldl (fun st d i => if l.box d i then l.loc d i else st i) blank

theorem store_exact {l : Leaf D I B} {g : I → B} (hg : Holds l g) (i : I) :
    ∀ (ws : List D) (blank : I → B), (blank i = g i ∨ ∃ d ∈ ws, l.box d i = true) →
    store ws l blank i = g i
  | [], blank, h => by simpa [store] using h
  | d :: ws, blank, h => by
    simp only [store, List.foldl_cons]
    apply store_exact hg i ws
    by_cases hb : l.box d i = true
    · left; simp [hb, hg d i hb]
    · rcases h with h | ⟨d', hd', hb'⟩
      · left; simp [hb, h]
      · rcases List.mem_cons.1 hd' with rfl | hd'
        · exact absurd hb' hb
        · exact .inr ⟨d', hd', hb'⟩

def readLeaf (mask : D → Bool) (st : I → B) (l : Leaf D I B) : Leaf D I B :=
  { l with loc := fun d i => if mask d && l.box d i then st i else l.loc d i }

inductive Mode (R : Type) where
  | none                          -- replication_mode="none", or one replica
  | replica (src : R) (sum : Tree R)  -- "dp_only", the default

def Mode.mask : Mode R → (R × Q) → Bool
  | .none, _ => true
  | .replica src _, d => d.1 == src

def Mode.finish (A : ZeroAdd B) : Mode R → Leaf (R × Q) I B → Leaf (R × Q) I B
  | .none, l => l
  | .replica src t, l =>
    { l with loc := fun d i => t.eval A fun r => if r = src then l.loc (r, d.2) i else A.zero }

-- get_sources: a running counter modulo the replica count
theorem source_in_range (counter n : Nat) (hn : 0 < n) : counter % n < n := Nat.mod_lt _ hn

structure Mode.Ok (m : Mode R) (l : Leaf (R × Q) I B) : Prop where
  -- the source replica takes part exactly once, with at least one other
  tree : ∀ src t, m = .replica src t → t.leaves.Nodup ∧ src ∈ t.leaves ∧ t.single = false
  -- the leaf is not split across replicas
  whole : ∀ src t, m = .replica src t → ∀ r r' q i, l.box (r, q) i = l.box (r', q) i

def Mode.out (A : ZeroAdd B) : Mode R → B → B
  | .none, x => x
  | .replica _ _, x => A.canon x

theorem read_broadcast (A : ZeroAdd B) (m : Mode R) (l : Leaf (R × Q) I B) (hm : m.Ok l)
    (g : I → B) (d : R × Q) (i : I) (hb : l.box d i = true) :
    (m.finish A (readLeaf m.mask g l)).loc d i = m.out A (g i) := by
  cases m with
  | none => simp [Mode.finish, readLeaf, Mode.mask, Mode.out, hb]
  | replica src t =>
    obtain ⟨hn, hs, h1⟩ := hm.tree src t rfl
    simp only [Mode.finish, Mode.out]
    rw [eval_present A src (fun r => (readLeaf _ g l).loc (r, d.2) i) t hn hs, h1]
    have : l.box (src, d.2) i = true := by rw [hm.whole src t rfl src d.1 d.2 i]; exact hb
    simp [readLeaf, Mode.mask, this]

/-! ## The whole state tree. load.py:171-206, 345-470; trainer.py:1330-1484
A state is any list of (path, leaf): parameters, optimizer state, step, RNG key
and the embedding table all go through the same code. `ops` is the order in which
reads finish, which batching, sorting and threads may change. -/

abbrev Path := List (List Char)

def lookup (s : List (List Char × α)) (n : List Char) : Option α := (s.find? (·.1 == n)).map (·.2)

def saveState (ws : List D) (blank : I → B) (s : List (Path × Leaf D I B)) :
    List (List Char × (I → B)) := s.map fun e => (keystr e.1, store ws e.2 blank)

def readAll (mask : D → Bool) (ops : List (List Char × (I → B)))
    (h : List Char → Option (Leaf D I B)) : List Char → Option (Leaf D I B) :=
  ops.foldl (fun h op n => if n = op.1 then (h n).map (readLeaf mask op.2) else h n) h

theorem readAll_absent (mask : D → Bool) (n : List Char) : ∀ (ops : List (List Char × (I → B)))
    (h : List Char → Option (Leaf D I B)), n ∉ ops.map (·.1) → readAll mask ops h n = h n
  | [], _, _ => rfl
  | op :: ops, h, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    simp only [readAll, List.foldl_cons]
    exact (readAll_absent mask n ops _ hn.2).trans (by simp [hn.1])

theorem readAll_present (mask : D → Bool) (n : List Char) (g : I → B) :
    ∀ (ops : List (List Char × (I → B))) (h : List Char → Option (Leaf D I B)),
    (ops.map (·.1)).Nodup → (n, g) ∈ ops → readAll mask ops h n = (h n).map (readLeaf mask g)
  | op :: ops, h, hd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hd
    simp only [readAll, List.foldl_cons]
    rcases List.mem_cons.1 hm with rfl | hm
    · exact (readAll_absent mask n ops _ hd.1).trans (by simp)
    · have : n ≠ op.1 := fun e => hd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hm)
      exact (readAll_present mask n g ops _ hd.2 hm).trans (by simp [this])

-- Restored tree: read what the file has, then broadcast every leaf.
def restore (A : List Char → ZeroAdd B) (m : List Char → Mode R)
    (ops : List (List Char × (I → B))) (h : List Char → Option (Leaf (R × Q) I B))
    (n : List Char) : Option (Leaf (R × Q) I B) :=
  (readAll (m n).mask ops h n).map ((m n).finish (A n))

theorem lookup_mem {s : List (List Char × α)} {n : List Char} {a : α} (hd : (s.map (·.1)).Nodup)
    (h : (n, a) ∈ s) : lookup s n = some a := by
  induction s with
  | nil => simp at h
  | cons e s ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.1 h with rfl | h
    · simp [lookup]
    · have : e.1 ≠ n := fun he => hd.1 (he ▸ List.mem_map_of_mem (f := (·.1)) h)
      have := ih hd.2 h
      simp_all [lookup]

theorem names_nodup {s : List (Path × α)} (hd : (s.map (·.1)).Nodup)
    (hp : ∀ e ∈ s, e.1 ≠ [] ∧ Dotless e.1) : (s.map fun e => keystr e.1).Nodup := by
  induction s with
  | nil => simp
  | cons e s ih =>
    simp only [List.map_cons, List.nodup_cons] at hd ⊢
    refine ⟨fun h => ?_, ih hd.2 fun e he => hp e (List.mem_cons_of_mem _ he)⟩
    obtain ⟨e', he', h⟩ := List.mem_map.1 h
    have h1 := hp e' (List.mem_cons_of_mem _ he')
    have h0 := hp e (by simp)
    exact hd.1 (keystr_injective h1.1 h0.1 h1.2 h0.2 h ▸ List.mem_map_of_mem (f := (·.1)) he')

-- Save on one mesh, restore into a state on another. Every element of every leaf
-- on every device that holds it is the saved value, up to `Mode.out`.
theorem checkpoint_roundtrip
    {D : Type} (writers : List D) (blank : I → B) (saved : List (Path × Leaf D I B))
    (host : List (Path × Leaf (R × Q) I B)) (A : List Char → ZeroAdd B) (m : List Char → Mode R)
    (ops : List (List Char × (I → B)))
    (hops : ops.Perm (saveState writers blank saved))
    (hsd : (saved.map (·.1)).Nodup) (hsp : ∀ e ∈ saved, e.1 ≠ [] ∧ Dotless e.1)
    (hhd : (host.map (·.1)).Nodup) (hhp : ∀ e ∈ host, e.1 ≠ [] ∧ Dotless e.1)
    (p : Path) (l : Leaf D I B) (l' : Leaf (R × Q) I B) (hl : (p, l) ∈ saved) (hl' : (p, l') ∈ host)
    (hm : (m (keystr p)).Ok l') (g : I → B) (hg : Holds l g)
    (hw : ∀ i, ∃ d ∈ writers, l.box d i = true) :
    ∃ r, restore A m ops (lookup (host.map fun e => (keystr e.1, e.2))) (keystr p) = some r ∧
      r.box = l'.box ∧
      ∀ d i, l'.box d i = true → r.loc d i = (m (keystr p)).out (A (keystr p)) (g i) := by
  have h1 : (keystr p, store writers l blank) ∈ ops :=
    hops.mem_iff.2 (List.mem_map_of_mem (f := fun e : Path × Leaf D I B =>
      (keystr e.1, store writers e.2 blank)) hl)
  have h2 : (ops.map (·.1)).Nodup := by
    refine (hops.map (·.1)).nodup_iff.2 ?_
    simpa [saveState, List.map_map, Function.comp_def] using names_nodup hsd hsp
  have h3 : lookup (host.map fun e => (keystr e.1, e.2)) (keystr p) = some l' := by
    apply lookup_mem
    · simpa [List.map_map, Function.comp_def] using names_nodup hhd hhp
    · exact List.mem_map_of_mem (f := fun e : Path × Leaf (R × Q) I B => (keystr e.1, e.2)) hl'
  have hst : store writers l blank = g := funext fun i => store_exact hg i writers blank (.inr (hw i))
  refine ⟨_, by rw [restore, readAll_present _ _ _ _ _ h2 h1, h3]; rfl, ?_, ?_⟩
  · cases m (keystr p) <;> rfl
  · intro d i hb
    rw [hst]; exact read_broadcast _ _ l' hm g d i hb

-- A leaf the file does not contain keeps its initial value. No step raises.
theorem missing_leaf_keeps_init (A : List Char → ZeroAdd B) (m : List Char → Mode R)
    (ops : List (List Char × (I → B))) (h : List Char → Option (Leaf (R × Q) I B)) (n : List Char)
    (hn : n ∉ ops.map (·.1)) (hm : m n = .none) : restore A m ops h n = h n := by
  simp only [restore, readAll_absent _ n ops h hn, hm]
  cases h n <;> rfl

-- compare_checksum_dicts, checksum.py:394-484: a missing name only turns the result false
def verify (file : List Char → Option Nat) : List (List Char × Nat) → Except Unit Bool
  | [] => .ok true
  | (n, c) :: r => match file n with
    | none => (verify file r).map fun _ => false
    | some c' => if c = c' then verify file r else .error ()

theorem verify_passes_iff (file : List Char → Option Nat) (cs : List (List Char × Nat)) :
    (∃ b, verify file cs = .ok b) ↔ ∀ e ∈ cs, ∀ c, file e.1 = some c → e.2 = c := by
  induction cs with
  | nil => simp [verify]
  | cons e r ih =>
    obtain ⟨n, c⟩ := e
    simp only [verify, List.forall_mem_cons]
    cases hf : file n with
    | none =>
      rw [← ih]; cases verify file r <;> simp [Except.map]
    | some c' =>
      by_cases h : c = c'
      · simp only [h, ite_true, Option.some.injEq, forall_eq', true_and]; exact ih
      · simp [h]

/-! orbax save is skipped when the destination exists. checkpointing.py:333-345 -/
def saveAt [DecidableEq P] (fs : P → Option S) (path : P) (s : S) : P → Option S :=
  match fs path with
  | some _ => fs
  | none => fun q => if q = path then some s else fs q

theorem first_save_wins [DecidableEq P] (fs : P → Option S) (path : P) (s t : S)
    (h : fs path = none) : saveAt (saveAt fs path s) path t path = some s := by
  simp [saveAt, h]

/-! Restored optimizer hyperparameters. trainer.py:947-957, optim.py:58-90.
b1, b2 and weight decay are overwritten from the config. A constant learning rate
lives in the same dictionary and is not. -/
structure Hyper where
  lr : Rat
  b1 : Rat
  b2 : Rat
  wd : Rat

def resumeHyper (config file : Hyper) : Hyper :=
  { file with b1 := config.b1, b2 := config.b2, wd := config.wd }

theorem resumed_step_uses_old_lr (config file : Hyper) (inner : Hyper → S → S × U) (s : S) :
    inner (resumeHyper config file) s = inner { config with lr := file.lr } s := rfl

/-! Small meshes that meet or break the hypotheses -/
def tinyTree : Tree (Fin 2) := .node (.leaf 0) (.leaf 1)
def f32 : ZeroAdd (Flt 8 23) := fltAdd (1#23 <<< 22) fun x _ => x
def flat (x : Flt 8 23) : Leaf (Fin 2 × Unit) Unit (Flt 8 23) := ⟨fun _ _ => true, fun _ _ => x⟩

theorem tiny_ok (x : Flt 8 23) : (Mode.replica 0 tinyTree).Ok (flat x) where
  tree := by intro s t h; injection h with h1 h2; subst h1 h2; decide
  whole := by intros; rfl

-- The default mode with two replicas does not return a saved -0.
theorem default_mode_not_exact :
    ((Mode.replica 0 tinyTree).finish f32
      (readLeaf (Mode.replica 0 tinyTree).mask (fun _ => .nzero) (flat .pzero))).loc (0, ()) () = .pzero := by
  rw [read_broadcast f32 _ _ (tiny_ok _) _ _ _ rfl]; exact (neg_zero_lost (1#23 <<< 22)).1

/-! ## A leaf that is split over the replica axis
`whole` fails for such a leaf. The two-tower `post_embeddings.embeddings` is one:
recsys_two_tower_model.py:428-431, misc.py:144-155. `g r j` is row `j` of replica `r`'s shard.
pbroadcast adds shards position by position, as if every replica held the same rows. -/
def splitRestore (A : ZeroAdd B) (src : R) (t : Tree R) (g : R → J → B) : R → J → B :=
  fun _ j => t.eval A fun r => if r = src then g r j else A.zero

-- Every replica ends with the source replica's rows, not its own.
theorem split_leaf_copies_source (A : ZeroAdd B) (src : R) (t : Tree R) (hn : t.leaves.Nodup)
    (hs : src ∈ t.leaves) (h2 : t.single = false) (g : R → J → B) (r : R) (j : J) :
    splitRestore A src t g r j = A.canon (g src j) := by
  have := eval_present A src (fun r => g r j) t hn hs
  simpa [splitRestore, h2] using this

-- So the restore is exact only if all replicas held the same rows to begin with.
theorem split_leaf_exact_iff (A : ZeroAdd B) (src : R) (t : Tree R) (hn : t.leaves.Nodup)
    (hs : src ∈ t.leaves) (h2 : t.single = false) (g : R → J → B) :
    (∀ r j, splitRestore A src t g r j = g r j) ↔ ∀ r j, g r j = A.canon (g src j) := by
  simp only [split_leaf_copies_source A src t hn hs h2 g]
  exact ⟨fun h r j => (h r j).symm, fun h r j => (h r j).symm⟩

end checkpoint

/-! ## Adler-32 bookkeeping. checksum.py:189-204, row_embedding_restore.py:42-55, 410-440
Bytes are integers. A checksum is the pair (A, B); the source packs it as B·65536 + A. -/

def M : Int := 65521

def adlerStep (s : Int × Int) (x : Int) : Int × Int :=
  let a := (s.1 + x) % M
  (a, (s.2 + a) % M)

def adler (xs : List Int) : Int × Int := xs.foldl adlerStep (1, 0)

def Cong (x y : Int) : Prop := ∃ k, x = y + M * k

theorem cong_iff {x y : Int} : x % M = y % M ↔ Cong x y := by
  constructor
  · intro h
    refine ⟨x / M - y / M, ?_⟩
    have h1 := Int.mul_ediv_add_emod x M
    have h2 := Int.mul_ediv_add_emod y M
    grind
  · rintro ⟨k, rfl⟩; exact Int.add_mul_emod_self_left y M k

theorem cong_mod (x : Int) : Cong (x % M) x := ⟨-(x / M), by have := Int.mul_ediv_add_emod x M; grind⟩

theorem mod_eq {x y : Int} (h : Cong x y) : x % M = y % M := cong_iff.2 h

def wsum : List Int → Int
  | [] => 0
  | x :: xs => (xs.length + 1) * x + wsum xs

theorem fold_closed : ∀ (xs : List Int) (a b : Int), a % M = a → b % M = b →
    xs.foldl adlerStep (a, b) = ((a + xs.sum) % M, (b + xs.length * a + wsum xs) % M)
  | [], a, b, ha, hb => by simp [wsum, ha, hb]
  | x :: xs, a, b, _, _ => by
    simp only [List.foldl_cons, adlerStep]
    rw [fold_closed xs _ _ (by simp [Int.emod_emod_of_dvd]) (by simp [Int.emod_emod_of_dvd])]
    obtain ⟨k, hk⟩ := cong_mod (a + x)
    obtain ⟨j, hj⟩ := cong_mod (b + (a + x) % M)
    simp only [List.sum_cons, List.length_cons, wsum, Prod.mk.injEq]
    constructor
    · apply mod_eq; exact ⟨k, by rw [hk]; grind⟩
    · apply mod_eq; refine ⟨j + k + xs.length * k, ?_⟩; rw [hj, hk]; push_cast; grind

theorem adler_closed (xs : List Int) :
    adler xs = ((1 + xs.sum) % M, (xs.length + wsum xs) % M) := by
  rw [adler, fold_closed xs 1 0 (by decide) (by decide)]; simp

theorem wsum_append : ∀ xs ys : List Int, wsum (xs ++ ys) = wsum xs + ys.length * xs.sum + wsum ys
  | [], ys => by simp [wsum]
  | x :: xs, ys => by simp only [List.cons_append, wsum, wsum_append xs ys, List.length_append,
      List.sum_cons]; push_cast; grind

-- _contribution: one chunk's share, given its offset and the total length
def contribution (total offset : Int) (chunk : List Int) : Int × Int :=
  let a := ((adler chunk).1 - 1) % M
  (a, ((adler chunk).2 - chunk.length + (total - offset - chunk.length) * a) % M)

def contributions (total : Int) : Int → List (List Int) → List (Int × Int)
  | _, [] => []
  | off, c :: cs => contribution total off c :: contributions total (off + c.length) cs

-- `finish`: add every rank's share
def finish (total : Int) (ps : List (Int × Int)) : Int × Int :=
  ((1 + (ps.map (·.1)).sum) % M, (total + (ps.map (·.2)).sum) % M)

theorem contributions_cong (total : Int) : ∀ (cs : List (List Int)) (off : Int),
    total = off + cs.flatten.length →
    Cong ((contributions total off cs).map (·.1)).sum cs.flatten.sum ∧
    Cong ((contributions total off cs).map (·.2)).sum (wsum cs.flatten)
  | [], _, _ => ⟨⟨0, by simp [contributions]⟩, ⟨0, by simp [contributions, wsum]⟩⟩
  | c :: cs, off, h => by
    simp only [List.flatten_cons, List.length_append] at h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := contributions_cong total cs (off + c.length) (by push_cast at h; grind)
    simp only [contributions, contribution, adler_closed, List.map_cons, List.sum_cons,
      List.flatten_cons, List.sum_append, wsum_append]
    obtain ⟨k1, h1⟩ := cong_mod (1 + c.sum)
    obtain ⟨k2, h2⟩ := cong_mod ((1 + c.sum) % M - 1)
    obtain ⟨k3, h3⟩ := cong_mod (c.length + wsum c)
    obtain ⟨k4, h4⟩ := cong_mod ((c.length + wsum c) % M - c.length +
      (total - off - c.length) * (((1 + c.sum) % M - 1) % M))
    have hrest : total - off - c.length = (cs.flatten.length : Int) := by push_cast at h; grind
    constructor
    · exact ⟨i + k1 + k2, by rw [hi, h2, h1]; grind⟩
    · refine ⟨j + k4 + k3 + cs.flatten.length * (k1 + k2), ?_⟩
      rw [hj, h4, h3, hrest, h2, h1]; grind

theorem perm_sum {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

-- Shares computed on any ranks, added in any order, give the checksum of the whole table.
theorem contributions_exact (cs : List (List Int)) (ps : List (Int × Int))
    (h : ps.Perm (contributions cs.flatten.length 0 cs)) :
    finish cs.flatten.length ps = adler cs.flatten := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := contributions_cong cs.flatten.length cs 0 (by simp)
  have h1 := perm_sum (h.map (·.1))
  have h2 := perm_sum (h.map (·.2))
  rw [finish, adler_closed, h1, h2, hi, hj]
  simp only [Prod.mk.injEq]
  exact ⟨mod_eq ⟨i, by grind⟩, mod_eq ⟨j, by grind⟩⟩

-- adler32_combine: checksums and lengths of consecutive pieces
def combineTerms : List ((Int × Int) × Int) → List (Int × Int)
  | [] => []
  | (s, _) :: r => let a := (s.1 + M - 1) % M
    (a, (s.2 + a * ((r.map (·.2)).sum % M)) % M) :: combineTerms r

def adlerCombine (ps : List ((Int × Int) × Int)) : Int × Int :=
  let t := combineTerms ps
  ((1 + (t.map (·.1)).sum) % M, (t.map (·.2)).sum % M)

theorem combine_cong : ∀ cs : List (List Int),
    let t := combineTerms (cs.map fun c => (adler c, (c.length : Int) % M))
    Cong (t.map (·.1)).sum cs.flatten.sum ∧
    Cong (t.map (·.2)).sum (cs.flatten.length + wsum cs.flatten)
  | [] => ⟨⟨0, by simp [combineTerms]⟩, ⟨0, by simp [combineTerms, wsum]⟩⟩
  | c :: cs => by
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := combine_cong cs
    simp only [combineTerms, adler_closed, List.map_cons, List.sum_cons, List.flatten_cons,
      List.sum_append, wsum_append, List.length_append] at hi hj ⊢
    have hl : Cong (((cs.map fun c => (adler c, (c.length : Int) % M)).map (·.2)).sum)
        cs.flatten.length := by
      clear hi hj
      induction cs with
      | nil => exact ⟨0, by simp⟩
      | cons d cs ih =>
        obtain ⟨u, hu⟩ := ih
        obtain ⟨v, hv⟩ := cong_mod (d.length : Int)
        exact ⟨u + v, by simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
                         rw [hu, hv]; push_cast; grind⟩
    simp only [adler_closed] at hl
    obtain ⟨u, hu⟩ := hl
    obtain ⟨v, hv⟩ := cong_mod (((cs.map fun c : List Int => (((1 + c.sum) % M,
      ((c.length : Int) + wsum c) % M), (c.length : Int) % M)).map (·.2)).sum)
    obtain ⟨k1, h1⟩ := cong_mod (1 + c.sum)
    obtain ⟨k2, h2⟩ := cong_mod ((1 + c.sum) % M + M - 1)
    obtain ⟨k3, h3⟩ := cong_mod (c.length + wsum c)
    generalize hL : ((cs.map fun c : List Int => (((1 + c.sum) % M,
      ((c.length : Int) + wsum c) % M), (c.length : Int) % M)).map (·.2)).sum % M = L at *
    obtain ⟨k4, h4⟩ := cong_mod ((c.length + wsum c) % M + ((1 + c.sum) % M + M - 1) % M * L)
    constructor
    · exact ⟨i + k1 + k2 + 1, by rw [hi, h2, h1]; grind⟩
    · refine ⟨j + k4 + k3 + (cs.flatten.length : Int) * (k1 + k2 + 1) + (u + v) * (c.sum + M * (k1 + k2 + 1)), ?_⟩
      rw [hj, h4, h3, h2, h1, hv, hu]; push_cast; grind

theorem combine_exact (cs : List (List Int)) :
    adlerCombine (cs.map fun c => (adler c, (c.length : Int) % M)) = adler cs.flatten := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := combine_cong cs
  simp only [adlerCombine, adler_closed cs.flatten, Prod.mk.injEq]
  exact ⟨mod_eq ⟨i, by rw [hi]; grind⟩, mod_eq ⟨j, hj⟩⟩

-- The source does this in uint32. One term and up to 65,535 terms fit.
theorem combine_fits_uint32 (b s l : Nat) (hb : b < 65536) (hs : s < 65521) (hl : l < 65521) :
    b + s * l < 2 ^ 32 ∧ 65535 * 65520 < 2 ^ 32 := by
  have : s * l ≤ 65520 * 65520 := Nat.mul_le_mul (by omega) (by omega)
  omega

-- _resize_adler: change the number of trailing zero bytes
def resize (s : Int × Int) (delta : Int) : Int × Int := (s.1, (s.2 + delta * s.1) % M)

theorem zeros (k : Nat) : (List.replicate k (0 : Int)).sum = 0 ∧ wsum (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [wsum]
  | succ k ih => simp [List.replicate_succ, wsum, ih.1, ih.2]

-- Works for padding and for trimming.
theorem resize_exact (xs : List Int) (a b : Nat) :
    resize (adler (xs ++ List.replicate a 0)) (b - a) = adler (xs ++ List.replicate b 0) := by
  simp only [adler_closed, resize, List.sum_append, wsum_append, List.length_append,
    List.length_replicate, (zeros a).1, (zeros a).2, (zeros b).1, (zeros b).2, Int.add_zero]
  obtain ⟨i, hi⟩ := cong_mod (1 + xs.sum)
  obtain ⟨j, hj⟩ := cong_mod (((xs.length + a : Nat) : Int) + (wsum xs + a * xs.sum))
  simp only [Prod.mk.injEq, true_and]
  apply mod_eq
  exact ⟨j + (b - a) * i, by rw [hj, hi]; push_cast; grind⟩

-- Matching checksums do not prove matching data.
theorem adler_collision : adler [0, 2, 0] = adler [1, 0, 1] := by decide

-- The broadcast turns little-endian float32 -0 into +0. Verification must then fail,
-- unless the number of -0 entries is a multiple of 65,521.
def fixZero (w : List Int) : List Int := if w = [0, 0, 0, 128] then [0, 0, 0, 0] else w

theorem fixZero_sum : ∀ ws : List (List Int),
    ws.flatten.sum = (ws.map fixZero).flatten.sum + 128 * (ws.count [0, 0, 0, 128] : Int)
  | [] => by simp
  | w :: ws => by
    have := fixZero_sum ws
    by_cases h : w = [0, 0, 0, 128]
    · simp [h, fixZero, this]; grind
    · simp [h, fixZero, this]; grind

theorem neg_zero_breaks_checksum (ws : List (List Int))
    (h : ws.count [0, 0, 0, 128] % 65521 ≠ 0) :
    adler (ws.map fixZero).flatten ≠ adler ws.flatten := by
  intro he
  simp only [adler_closed, Prod.mk.injEq] at he
  obtain ⟨k, hk⟩ := cong_iff.1 he.1
  have := fixZero_sum ws
  simp only [M] at hk
  omega

/-! ## Row-table conversion. row_embedding_restore.py:348-385, 429-470
A table is stored in chunks of `cr` rows by `cc` columns. An absent chunk is all zero.
Each job is one (chunk row, chunk column) copy into the window. -/

structure Grid where
  rows : Nat
  width : Nat
  cr : Nat
  cc : Nat

def chunkOk (G : Grid) (src : Nat → Nat → Int) (chunks : Nat → Nat → Option (Nat → Nat → Int)) : Prop :=
  ∀ i j a b, a < G.cr → b < G.cc → i * G.cr + a < G.rows → j * G.cc + b < G.width →
    src (i * G.cr + a) (j * G.cc + b) = match chunks i j with | some f => f a b | none => 0

def copyChunk (G : Grid) (chunks : Nat → Nat → Option (Nat → Nat → Int)) (start stop : Nat)
    (blk : Nat → Nat → Int) (job : Nat × Nat) : Nat → Nat → Int :=
  let lo := max start (job.1 * G.cr)
  let hi := min (min stop G.rows) ((job.1 + 1) * G.cr)
  match chunks job.1 job.2 with
  | none => blk
  | some f => fun r c =>
    if lo ≤ r ∧ r < hi ∧ job.2 * G.cc ≤ c ∧ c < min G.width (job.2 * G.cc + G.cc)
    then f (r - job.1 * G.cr) (c - job.2 * G.cc) else blk r c

def jobs (G : Grid) (start stop : Nat) : List (Nat × Nat) :=
  (List.range ((G.width + G.cc - 1) / G.cc)).flatMap fun j =>
    ((List.range ((min stop G.rows + G.cr - 1) / G.cr)).filter (start / G.cr ≤ ·)).map (·, j)

def window (G : Grid) (chunks : Nat → Nat → Option (Nat → Nat → Int)) (start stop : Nat) :
    Nat → Nat → Int :=
  (jobs G start stop).foldl (copyChunk G chunks start stop) fun _ _ => 0

theorem copy_value {G : Grid} {src : Nat → Nat → Int} {chunks : Nat → Nat → Option (Nat → Nat → Int)}
    (h : chunkOk G src chunks) {start stop r c : Nat} (hr : r < G.rows) (blk : Nat → Nat → Int)
    (job : Nat × Nat) : copyChunk G chunks start stop blk job r c = blk r c ∨
      copyChunk G chunks start stop blk job r c = src r c := by
  unfold copyChunk
  cases hc : chunks job.1 job.2 with
  | none => exact .inl rfl
  | some f =>
    by_cases hb : max start (job.1 * G.cr) ≤ r ∧ r < min (min stop G.rows) ((job.1 + 1) * G.cr) ∧
        job.2 * G.cc ≤ c ∧ c < min G.width (job.2 * G.cc + G.cc)
    · right
      simp only [hb, and_self, ite_true]
      have h1 : (job.1 + 1) * G.cr = job.1 * G.cr + G.cr := Nat.succ_mul ..
      have := h job.1 job.2 (r - job.1 * G.cr) (c - job.2 * G.cc) (by omega) (by omega)
        (by omega) (by omega)
      rw [hc] at this
      rw [show job.1 * G.cr + (r - job.1 * G.cr) = r by omega,
        show job.2 * G.cc + (c - job.2 * G.cc) = c by omega] at this
      exact this.symm
    · left; simp only [hb, ite_false]

theorem fold_value {G : Grid} {src : Nat → Nat → Int} {chunks : Nat → Nat → Option (Nat → Nat → Int)}
    (h : chunkOk G src chunks) {start stop r c : Nat} (hr : r < G.rows) :
    ∀ (js : List (Nat × Nat)) (blk : Nat → Nat → Int),
    (blk r c = src r c ∨ ∃ job ∈ js, ∀ blk, copyChunk G chunks start stop blk job r c = src r c) →
    js.foldl (copyChunk G chunks start stop) blk r c = src r c
  | [], blk, hs => by simpa using hs
  | job :: js, blk, hs => by
    simp only [List.foldl_cons]
    apply fold_value h hr js
    rcases hs with hs | ⟨j, hj, hv⟩
    · left; rcases copy_value h hr blk job with e | e <;> rw [e]
      exact hs
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact .inl (hv blk)
      · exact .inr ⟨j, hj, hv⟩

-- Any window of any chunking gives the stored rows, and zero past the end.
theorem window_exact {G : Grid} {src : Nat → Nat → Int}
    {chunks : Nat → Nat → Option (Nat → Nat → Int)} (h : chunkOk G src chunks)
    (hcr : 0 < G.cr) (hcc : 0 < G.cc) {start stop r c : Nat} (h1 : start ≤ r) (h2 : r < stop)
    (hc : c < G.width) : window G chunks start stop r c = if r < G.rows then src r c else 0 := by
  by_cases hr : r < G.rows
  · simp only [hr, ite_true, window]
    have e1 := Nat.div_add_mod r G.cr
    have e2 := Nat.div_add_mod c G.cc
    have m1 := Nat.mod_lt r hcr
    have m2 := Nat.mod_lt c hcc
    rw [Nat.mul_comm] at e1 e2
    have hv := h (r / G.cr) (c / G.cc) (r % G.cr) (c % G.cc) m1 m2 (by omega) (by omega)
    rw [e1, e2] at hv
    cases hk : chunks (r / G.cr) (c / G.cc) with
    | none =>
      -- the covering chunk is absent, so the value is the initial zero
      rw [hk] at hv
      exact fold_value h hr _ _ (.inl hv.symm)
    | some f =>
      rw [hk] at hv
      refine fold_value h hr _ _ (.inr ⟨(r / G.cr, c / G.cc), ?_, ?_⟩)
      · simp only [jobs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        refine ⟨c / G.cc, ?_, r / G.cr, ⟨?_, Nat.div_le_div_right h1⟩, rfl⟩
        · rw [Nat.lt_div_iff_mul_lt hcc]; omega
        · rw [Nat.lt_div_iff_mul_lt hcr]; omega
      · intro blk
        unfold copyChunk
        have h3 : (r / G.cr + 1) * G.cr = r / G.cr * G.cr + G.cr := Nat.succ_mul ..
        have hb : max start (r / G.cr * G.cr) ≤ r ∧
            r < min (min stop G.rows) ((r / G.cr + 1) * G.cr) ∧
            c / G.cc * G.cc ≤ c ∧ c < min G.width (c / G.cc * G.cc + G.cc) := by omega
        simp only [hk, hb, and_self, ite_true]
        rw [hv]; congr 1 <;> omega
  · simp only [hr, ite_false, window]
    have : ∀ (js : List (Nat × Nat)) (blk : Nat → Nat → Int), blk r c = 0 →
        js.foldl (copyChunk G chunks start stop) blk r c = 0 := by
      intro js
      induction js with
      | nil => intro blk hb; exact hb
      | cons job js ih =>
        intro blk hb
        refine ih _ ?_
        unfold copyChunk
        cases chunks job.1 job.2 with
        | none => exact hb
        | some f =>
          have : ¬ (max start (job.1 * G.cr) ≤ r ∧ r < min (min stop G.rows) ((job.1 + 1) * G.cr) ∧
            job.2 * G.cc ≤ c ∧ c < min G.width (job.2 * G.cc + G.cc)) := by omega
          simp only [this, ite_false]; exact hb
    exact this _ _ rfl

-- Row counts are rounded up to a multiple of the expert-axis size.
def padRows (logical ep : Nat) : Nat := (logical + ep - 1) / ep * ep

theorem padRows_spec (logical ep : Nat) (h : 0 < ep) :
    ep ∣ padRows logical ep ∧ logical ≤ padRows logical ep ∧ padRows logical ep < logical + ep := by
  refine ⟨Nat.dvd_mul_left _ _, ?_⟩
  have := Nat.div_add_mod (logical + ep - 1) ep
  have := Nat.mod_lt (logical + ep - 1) h
  rw [Nat.mul_comm] at *
  unfold padRows; omega

-- The right side does not mention `ep` or the chunk grid. So the logical rows and the zero
-- padding are the same for every source shard count, chunking and read window.
theorem convert_exact {G : Grid} {src : Nat → Nat → Int}
    {chunks : Nat → Nat → Option (Nat → Nat → Int)} (h : chunkOk G src chunks) (hcr : 0 < G.cr)
    (hcc : 0 < G.cc) (logical ep : Nat) (hr : G.rows = padRows logical ep) (he : 0 < ep)
    (hz : ∀ r c, logical ≤ r → r < G.rows → src r c = 0) {start stop r c : Nat}
    (h1 : start ≤ r) (h2 : r < stop) (hc : c < G.width) :
    window G chunks start stop r c = if r < logical then src r c else 0 := by
  rw [window_exact h hcr hcc h1 h2 hc]
  have := (padRows_spec logical ep he).2.1
  by_cases h1 : r < logical
  · simp [h1, show r < G.rows by omega]
  · by_cases h2 : r < G.rows
    · simp [h1, h2, hz r c (by omega) h2]
    · simp [h1, h2]

/-! ## Read and write batches. load.py:209-228, checkpointing.py:195-219 -/

def pack (cap : Nat) : List (α × Nat) → List (α × Nat) → Nat → List (List (α × Nat))
  | [], cur, _ => if cur.isEmpty then [] else [cur]
  | x :: xs, cur, n =>
    if !cur.isEmpty && decide (n + x.2 > cap) then cur :: pack cap xs [x] x.2
    else pack cap xs (cur ++ [x]) (n + x.2)

theorem pack_flatten (cap : Nat) : ∀ (xs cur : List (α × Nat)) (n : Nat),
    (pack cap xs cur n).flatten = cur ++ xs
  | [], cur, n => by cases cur <;> simp [pack]
  | x :: xs, cur, n => by
    unfold pack; split <;> simp [pack_flatten cap xs]

def bytes (b : List (α × Nat)) : Nat := (b.map (·.2)).sum

theorem pack_bounded (cap : Nat) : ∀ (xs cur : List (α × Nat)) (n : Nat), n = bytes cur →
    (bytes cur ≤ cap ∨ cur.length ≤ 1) → ∀ b ∈ pack cap xs cur n, b ≠ [] ∧ (bytes b ≤ cap ∨ b.length = 1)
  | [], cur, n, _, h, b, hb => by
    unfold pack at hb
    cases cur with
    | nil => simp at hb
    | cons c cs => simp at hb; subst hb; simp at h ⊢; exact h
  | x :: xs, cur, n, hn, h, b, hb => by
    unfold pack at hb
    split at hb
    next hc =>
      simp at hc
      rcases List.mem_cons.1 hb with rfl | hb
      · refine ⟨hc.1, h.imp id fun hl => ?_⟩
        have := List.length_pos_iff.2 hc.1
        omega
      · exact pack_bounded cap xs [x] x.2 (by simp [bytes]) (.inr (by simp)) b hb
    next hc =>
      refine pack_bounded cap xs (cur ++ [x]) _ (by simp [bytes, hn]) ?_ b hb
      simp at hc
      by_cases he : cur = []
      · right; simp [he]
      · left; have := hc he; simp [bytes, hn] at this ⊢; omega

-- No tensor is dropped, repeated or reordered, and only a lone oversized tensor exceeds the cap.
theorem batches_exact (cap : Nat) (xs : List (α × Nat)) :
    (pack cap xs [] 0).flatten = xs ∧
    ∀ b ∈ pack cap xs [] 0, b ≠ [] ∧ (bytes b ≤ cap ∨ b.length = 1) :=
  ⟨by simp [pack_flatten], pack_bounded cap xs [] 0 rfl (.inr (by simp))⟩

/-! ## Finite sums over a flattened block -/

def S : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => S n f + f n

theorem S_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) : S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem S_lin (n : Nat) (a b : Rat) (f g : Nat → Rat) :
    S n (fun i => a * f i + b * g i) = a * S n f + b * S n g := by
  induction n with
  | zero => simp [S]; grind
  | succ n ih => simp only [S, ih]; grind

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind

theorem S_nonneg {n : Nat} {f : Nat → Rat} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ S n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega)
    simp only [S]; grind

theorem S_zero {n : Nat} {f : Nat → Rat} (h : ∀ i, i < n → 0 ≤ f i) (hs : S n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h1 := S_nonneg fun i (hi : i < n) => h i (by omega)
    have h2 := h n (by omega)
    simp only [S] at hs
    intro i hi
    by_cases he : i = n
    · subst he; grind
    · exact ih (fun i hi => h i (by omega)) (by grind) i (by omega)

theorem S_le {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i ≤ g i) : S n f ≤ S n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have := h n (by omega)
    simp only [S]; grind

def dot (n : Nat) (f g : Nat → Rat) : Rat := S n fun i => f i * g i

theorem dot_lin (n : Nat) (a b : Rat) (f g h : Nat → Rat) :
    dot n (fun i => a * f i + b * g i) h = a * dot n f h + b * dot n g h := by
  simp only [dot]; rw [← S_lin]; exact S_congr fun i _ => by grind

theorem dot_comm (n : Nat) (f g : Nat → Rat) : dot n f g = dot n g f :=
  S_congr fun _ _ => Rat.mul_comm ..

theorem dot_self_nonneg (n : Nat) (f : Nat → Rat) : 0 ≤ dot n f f := S_nonneg fun _ _ => sq_nonneg _

theorem pos_of_sq {r : Rat} (h : 0 ≤ r) (h' : 0 < r * r) : 0 < r := by
  by_cases h0 : r = 0
  · rw [h0] at h'; grind
  · grind

theorem dot_self_zero {n : Nat} {f : Nat → Rat} (h : dot n f f = 0) : ∀ i, i < n → f i = 0 := by
  intro i hi
  have := S_zero (f := fun i => f i * f i) (fun _ _ => sq_nonneg _) h i hi
  grind

/-! ## Muon-H. optimizers/recsys/muon_h.py:213-262
One block of `n` flattened weights. `o` is the Newton-Schulz output and is arbitrary.
`root x` stands for sqrt and only needs to be right at the three places it is used. -/

structure IsRoot (r x : Rat) : Prop where
  nonneg : 0 ≤ r
  sq : r * r = x

def orOne (x : Rat) : Rat := if 0 < x then x else 1

structure MuonStep where
  n : Nat
  w : Nat → Rat
  o : Nat → Rat
  stored : Rat      -- sphere_radii entry, 0 before the first step
  scale : Rat       -- radius_scale
  eta : Rat         -- base_lr * lr * lr_scale
  wn : Rat          -- sqrt(sum w²)
  tn : Rat          -- norm of the tangent
  un : Rat          -- norm of the unprojected weight

namespace MuonStep
variable (p : MuonStep)

def ww := dot p.n p.w p.w
def radius : Rat := if 0 < p.stored then p.stored else p.wn * p.scale
def tangent (i : Nat) : Rat := p.o i - dot p.n p.o p.w / orOne p.ww * p.w i
def unit (i : Nat) : Rat := p.tangent i / orOne p.tn
def moved (i : Nat) : Rat := p.w i - p.eta * p.radius * p.unit i
def next (i : Nat) : Rat := p.moved i * (p.radius / orOne p.un)

structure Ok : Prop where
  wn : IsRoot p.wn p.ww
  tn : IsRoot p.tn (dot p.n p.tangent p.tangent)
  un : IsRoot p.un (dot p.n p.moved p.moved)

theorem tangent_orthogonal : dot p.n p.tangent p.w = 0 := by
  have h : dot p.n p.tangent p.w = dot p.n p.o p.w - dot p.n p.o p.w / orOne p.ww * p.ww := by
    have := dot_lin p.n 1 (-(dot p.n p.o p.w / orOne p.ww)) p.o p.w p.w
    rw [show dot p.n p.tangent p.w = dot p.n (fun i => 1 * p.o i +
      -(dot p.n p.o p.w / orOne p.ww) * p.w i) p.w from S_congr fun i _ => by simp only [tangent]; grind,
      this, ww]; grind
  rw [h]
  by_cases h0 : 0 < p.ww
  · simp only [orOne, h0, ite_true]; grind
  · have hz : p.ww = 0 := by have := dot_self_nonneg p.n p.w; simp only [ww] at *; grind
    have : dot p.n p.o p.w = 0 := by
      have hw := dot_self_zero hz
      rw [show dot p.n p.o p.w = S p.n (fun i => 0 * p.w i + 0 * p.w i) from
        S_congr fun i hi => by rw [hw i hi]; grind, S_lin]; grind
    rw [this, hz]; grind

theorem unit_orthogonal : dot p.n p.unit p.w = 0 := by
  rw [show dot p.n p.unit p.w = dot p.n (fun i => (orOne p.tn)⁻¹ * p.tangent i + 0 * p.w i) p.w from
    S_congr fun i _ => by simp only [unit]; grind, dot_lin, p.tangent_orthogonal]; grind

-- Pythagoras: the step cannot shrink the weight
theorem moved_norm : dot p.n p.moved p.moved =
    p.ww + (p.eta * p.radius) * (p.eta * p.radius) * dot p.n p.unit p.unit := by
  have e : ∀ g, dot p.n p.moved g = 1 * dot p.n p.w g + -(p.eta * p.radius) * dot p.n p.unit g :=
    fun g => by rw [← dot_lin]; exact S_congr fun i _ => by simp only [moved]; grind
  have h := p.unit_orthogonal
  rw [e, dot_comm p.n p.w, e, dot_comm p.n p.unit p.moved, e, dot_comm p.n p.w p.unit, h, ww]
  grind

-- A nonzero block lands exactly on its sphere. The division never hits its fallback.
theorem next_on_sphere (h : p.Ok) (hw : 0 < p.ww) : dot p.n p.next p.next = p.radius * p.radius := by
  have hm : 0 < dot p.n p.moved p.moved := by
    have h1 := sq_nonneg (p.eta * p.radius)
    have h2 := dot_self_nonneg p.n p.unit
    have := Rat.mul_nonneg h1 h2
    rw [p.moved_norm]; grind
  have hu : 0 < p.un := pos_of_sq h.un.nonneg (by rw [h.un.sq]; exact hm)
  have e : ∀ g, dot p.n p.next g = (p.radius / p.un) * dot p.n p.moved g + 0 * dot p.n p.moved g :=
    fun g => by rw [← dot_lin]; exact S_congr fun i _ => by simp only [next, orOne, hu, ite_true]; grind
  rw [e, dot_comm p.n p.moved, e, ← h.un.sq]
  have hne : p.un ≠ 0 := by grind
  grind

theorem radius_pos (h : p.Ok) (hw : 0 < p.ww) (hs : 0 < p.scale) : 0 < p.radius := by
  unfold radius
  split
  · assumption
  · exact Rat.mul_pos (pos_of_sq h.wn.nonneg (by rw [h.wn.sq]; exact hw)) hs

-- A block that starts at zero never moves, whatever its gradient.
theorem zero_block_frozen (h : p.Ok) (hz : p.ww = 0) (hs : ¬ 0 < p.stored) :
    (∀ i, i < p.n → p.next i = p.w i) ∧ p.radius = 0 := by
  have hwn : p.wn = 0 := by have := h.wn.sq; rw [hz] at this; grind
  have hr : p.radius = 0 := by simp only [radius, hs, ite_false, hwn]; grind
  refine ⟨fun i hi => ?_, hr⟩
  rw [dot_self_zero hz i hi]; simp only [next, hr]; grind

-- What the trainer writes: params + lr * (lr_multiplier * update). optim.py:95-103, 147-157
theorem applied_update (lr mult : Rat) (hl : lr ≠ 0) (hm : mult ≠ 0) (i : Nat) :
    p.w i + lr * (mult * ((p.next i - p.w i) / (lr * mult))) = p.next i := by grind
end MuonStep

-- Over a whole run the radius is fixed by the first step and the norm never drifts.
theorem muonH_norm_constant (run : Nat → MuonStep) (hok : ∀ t, (run t).Ok)
    (hn : ∀ t, (run (t + 1)).n = (run t).n) (hw : ∀ t, (run (t + 1)).w = (run t).next)
    (hr : ∀ t, (run (t + 1)).stored = (run t).radius) (h0 : 0 < (run 0).ww) (hs : 0 < (run 0).scale) :
    ∀ t, (run (t + 1)).ww = (run 0).radius * (run 0).radius ∧ (run (t + 1)).radius = (run 0).radius := by
  have hp := (run 0).radius_pos (hok 0) h0 hs
  intro t
  induction t with
  | zero =>
    refine ⟨by rw [MuonStep.ww, hn, hw]; exact (run 0).next_on_sphere (hok 0) h0, ?_⟩
    rw [MuonStep.radius, hr 0]; simp only [hp, ite_true]
  | succ t ih =>
    have h1 : 0 < (run (t + 1)).ww := by rw [ih.1]; exact Rat.mul_pos hp hp
    refine ⟨by rw [MuonStep.ww, hn, hw, (run (t+1)).next_on_sphere (hok _) h1, ih.2], ?_⟩
    have : (run (t + 1 + 1)).stored = (run 0).radius := by rw [hr, ih.2]
    rw [MuonStep.radius, this]; simp only [hp, ite_true]

/-! Momentum. muon_h.py:219-224: m' = β m + (1 - β) g -/
def momentum (β : Rat) (g : Nat → Rat) : Nat → Rat
  | 0 => 0
  | t + 1 => β * momentum β g t + (1 - β) * g t

theorem momentum_closed (β : Rat) (g : Nat → Rat) (t : Nat) :
    momentum β g t = S t fun i => (1 - β) * β ^ (t - 1 - i) * g i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [momentum, S, ih]
    have : β * S t (fun i => (1 - β) * β ^ (t - 1 - i) * g i) =
        S t (fun i => (1 - β) * β ^ (t + 1 - 1 - i) * g i) := by
      rw [show β * S t (fun i => (1 - β) * β ^ (t - 1 - i) * g i) =
        S t (fun i => β * ((1 - β) * β ^ (t - 1 - i) * g i) + 0 * g i) by rw [S_lin]; grind]
      refine S_congr fun i hi => ?_
      rw [show t + 1 - 1 - i = (t - 1 - i) + 1 by omega, Rat.pow_succ]; grind
    rw [this, show t + 1 - 1 - t = 0 by omega, Rat.pow_zero]; grind

-- Dividing by 1 - β^t is exact for a constant gradient.
theorem bias_correction (β g : Rat) (t : Nat) : momentum β (fun _ => g) t = (1 - β ^ t) * g := by
  induction t with
  | zero => simp [momentum]; grind
  | succ t ih => simp only [momentum, ih, Rat.pow_succ]; grind

/-! ## Row-wise Adagrad with lazy decay. rowwise_adagrad.py:245-349
`d` and `v` are the one-step decay factors exp(-ln 2 / half_life) and exp(-weight_decay),
so exp(-delta * rate) is `d ^ delta`. `m` is the mean squared gradient of the row. -/

structure RowState where
  acc : Rat
  last : Nat
  w : Rat

-- One coordinate `g` of a looked-up row at step `now`.
def lazyTouch (d v lr eps root : Rat) (window : Nat) (now : Nat) (m g : Rat) (s : RowState) : RowState :=
  let delta := now - s.last
  { acc := s.acc * d ^ delta + m
    last := now
    w := s.w * (if 0 < m then (if 0 < window then (if window < delta then v ^ delta else 1) else v ^ delta)
                else 1) - lr * (1 / (root + eps)) * g }

-- The accumulator that decays every step, touched or not. `ms t` is the row's mean square at
-- step t if it was looked up then.
def denseAcc (d a0 : Rat) (ms : Nat → Option Rat) : Nat → Rat
  | 0 => a0
  | t + 1 => (match ms t with | some m => denseAcc d a0 ms t + m | none => denseAcc d a0 ms t) * d

def lazyAcc (d a0 : Rat) (ms : Nat → Option Rat) : Nat → Rat × Nat
  | 0 => (a0, 0)
  | t + 1 => match ms t with
    | some m => ((lazyAcc d a0 ms t).1 * d ^ (t - (lazyAcc d a0 ms t).2) + m, t)
    | none => lazyAcc d a0 ms t

theorem lazyAcc_last (d a0 : Rat) (ms : Nat → Option Rat) (t : Nat) : (lazyAcc d a0 ms t).2 ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => simp only [lazyAcc]; split
                 · exact Nat.le_succ t
                 · omega

-- Decaying on demand equals decaying every row on every step, for any touch pattern.
theorem lazy_accumulator_exact (d a0 : Rat) (ms : Nat → Option Rat) (t : Nat) :
    (lazyAcc d a0 ms t).1 * d ^ (t - (lazyAcc d a0 ms t).2) = denseAcc d a0 ms t := by
  induction t with
  | zero => simp [lazyAcc, denseAcc]
  | succ t ih =>
    simp only [lazyAcc, denseAcc, ← ih]
    cases h : ms t with
    | some m => simp only [show t + 1 - t = 1 by omega, Rat.pow_succ, Rat.pow_zero]; grind
    | none =>
      have := lazyAcc_last d a0 ms t
      dsimp only
      rw [show t + 1 - (lazyAcc d a0 ms t).2 = (t - (lazyAcc d a0 ms t).2) + 1 by omega, Rat.pow_succ]
      grind

theorem lazyTouch_acc (d v lr eps root : Rat) (window now : Nat) (m g : Rat) (s : RowState) :
    (lazyTouch d v lr eps root window now m g s).acc = s.acc * d ^ (now - s.last) + m := rfl

-- Weight decay is different. A lookup with zero gradient resets the clock without decaying,
-- so the decay owed for that gap is lost.
theorem zero_gradient_forgets_decay (d v lr eps root : Rat) (now : Nat) (s : RowState) :
    let s' := lazyTouch d v lr eps root 0 now 0 0 s
    s'.w = s.w ∧ s'.last = now := by
  simp only [lazyTouch, show ¬ (0 : Rat) < 0 by decide +kernel, ite_false]
  exact ⟨by grind, trivial⟩

-- Within the exempt window a lookup resets the clock too, so a row seen at least once
-- every `window` steps never decays.
theorem exempt_window_skips_decay (d v lr eps root : Rat) (window now : Nat) (m g : Rat) (s : RowState)
    (hw : 0 < window) (h : now - s.last ≤ window) :
    let s' := lazyTouch d v lr eps root window now m g s
    s'.w = s.w - lr * (1 / (root + eps)) * g ∧ s'.last = now := by
  have h' : ¬ window < now - s.last := by omega
  simp only [lazyTouch, hw, h', ite_true, ite_false]
  refine ⟨?_, trivial⟩
  split <;> grind

theorem forgotten_decay_example : -- the same row at step 10, with and without a zero-gradient lookup at 9
    let touch := lazyTouch 1 (1/2) 0 1 1 0
    (touch 10 1 0 ⟨0, 0, 1⟩).w = 1 / 1024 ∧
    (touch 10 1 0 (touch 9 0 0 ⟨0, 0, 1⟩)).w = 1 / 2 := by decide +kernel

/-! ## Joint step gate. trainer_recsys.py:2577-2647
The full trainer uses one flag for dense, embedding and update checks, unlike the
reference step. The step counter, RNG key and metric averages advance either way. -/
structure Full (P O E A R X : Type) where
  params : P
  opt : O
  emb : E
  embOpt : A
  rng : R
  step : Nat
  ema : X

def fullStep (dense emb upd : Bool) (new old : Full P O E A R X) : Full P O E A R X :=
  let keep := dense && emb && upd
  { params := if keep then new.params else old.params
    opt := if keep then new.opt else old.opt
    emb := if keep then new.emb else old.emb
    embOpt := if keep then new.embOpt else old.embOpt
    rng := new.rng, step := old.step + 1, ema := new.ema }

theorem rejected_full_step (dense emb upd : Bool) (h : (dense && emb && upd) = false)
    (new old : Full P O E A R X) :
    fullStep dense emb upd new old = { old with rng := new.rng, step := old.step + 1, ema := new.ema } := by
  simp [fullStep, h]

/-! ## Clipping by group. optim.py:164-215. Each leaf is (group, squared norm). -/
def groupSq (k : Nat) (ls : List (Nat × Rat)) : Rat :=
  ((ls.filter (·.1 == k)).map (·.2)).sum

def clipScale (cap norm : Rat) : Rat := if norm < cap then 1 else cap / (if norm ≤ 1/1000000 then 1/1000000 else norm)

def clipGroups (cap : Rat) (norm : Nat → Rat) (ls : List (Nat × Rat)) : List (Nat × Rat) :=
  ls.map fun l => (l.1, clipScale cap (norm l.1) * clipScale cap (norm l.1) * l.2)

theorem groupSq_clip (cap : Rat) (norm : Nat → Rat) (k : Nat) (ls : List (Nat × Rat)) :
    groupSq k (clipGroups cap norm ls) =
      clipScale cap (norm k) * clipScale cap (norm k) * groupSq k ls := by
  induction ls with
  | nil => simp [groupSq, clipGroups]
  | cons l ls ih =>
    simp only [groupSq, clipGroups, List.map_cons, List.filter_cons] at *
    by_cases h : l.1 = k
    · simp [h, ih]; grind
    · simp [h, ih]

theorem mul_self_le {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h ha
  have h2 := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ b by grind)
  grind

theorem clipScale_bound (cap n : Rat) (hc : 0 < cap) (hn : 0 ≤ n) :
    0 ≤ clipScale cap n * n ∧ clipScale cap n * n ≤ cap := by
  unfold clipScale
  split
  · grind
  · next h =>
    split
    · next h' =>
      have hc' : cap ≤ 1/1000000 := by grind
      have e : cap / (1/1000000) = cap * 1000000 := by grind
      rw [e]
      have h0 := Rat.mul_nonneg (show 0 ≤ cap * 1000000 by grind) hn
      have := Rat.mul_le_mul_of_nonneg_left h' (show 0 ≤ cap * 1000000 by grind)
      grind
    · have : n ≠ 0 := by grind
      have : cap / n * n = cap := by grind
      grind

-- Every group ends within the limit, and one group's size never affects another's scale.
theorem groups_within_cap (cap : Rat) (hc : 0 < cap) (norm : Nat → Rat) (ls : List (Nat × Rat)) (k : Nat)
    (h : IsRoot (norm k) (groupSq k ls)) : groupSq k (clipGroups cap norm ls) ≤ cap * cap := by
  rw [groupSq_clip, ← h.sq]
  have hb := clipScale_bound cap (norm k) hc h.nonneg
  have := mul_self_le hb.1 hb.2
  grind

/-! ## RMS cap on norm gains. optim.py:113-143 -/
def capScale (cap rms : Rat) : Rat :=
  let r := if rms ≤ 1/1000000000000 then 1/1000000000000 else rms
  if cap / r ≤ 1 then cap / r else 1

theorem div_le_one_iff {a b : Rat} (hb : 0 < b) : a / b ≤ 1 ↔ a ≤ b := by
  have e : a / b * b = a := by have : b ≠ 0 := by grind
                               grind
  constructor
  · intro h; have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ b by grind); grind
  · intro h
    have hi : 0 ≤ b⁻¹ := by have := Rat.inv_pos.2 hb; grind
    have := Rat.mul_le_mul_of_nonneg_right h hi
    have : b * b⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    rw [Rat.div_def]; grind

theorem capScale_bound (cap rms : Rat) (hc : 0 < cap) :
    capScale cap rms * rms ≤ cap ∧ (1/1000000000000 ≤ cap → rms ≤ cap → capScale cap rms = 1) := by
  unfold capScale
  by_cases h : rms ≤ 1/1000000000000
  · simp only [h, ite_true]
    have hp : (0 : Rat) < 1/1000000000000 := by decide +kernel
    constructor
    · split
      · have e : cap / (1/1000000000000) * (1/1000000000000) = cap := by grind
        have hq : 0 ≤ cap / (1/1000000000000) := by
          rw [show cap / (1/1000000000000) = cap * 1000000000000 by grind]; grind
        have := Rat.mul_le_mul_of_nonneg_left h hq
        grind
      · next h2 =>
        rw [div_le_one_iff hp] at h2; grind
    · intro h1 _
      split
      · next h2 => rw [div_le_one_iff hp] at h2; have : cap = 1/1000000000000 := by grind
                   rw [this]; grind
      · rfl
  · simp only [h, ite_false]
    have hp : 0 < rms := by grind
    have e : cap / rms * rms = cap := by grind
    constructor
    · split
      · grind
      · next h2 => rw [div_le_one_iff hp] at h2; grind
    · intro _ h1
      split
      · next h2 => rw [div_le_one_iff hp] at h2; have : cap = rms := by grind
                   rw [this]; grind
      · rfl

/-! ## Embedding gradients. trainer_recsys.py:2447-2507, compress_token_ids.py:26-47
Per-replica sums are rounded to bfloat16 before the cross-replica sum. -/
def rowGrad (id : Nat) (toks : List (Nat × Rat)) : Rat :=
  ((toks.filter fun t => t.1 == id && id != 0).map (·.2)).sum

theorem rowGrad_append (id : Nat) (a b : List (Nat × Rat)) :
    rowGrad id (a ++ b) = rowGrad id a + rowGrad id b := by
  have : ∀ xs ys : List Rat, (xs ++ ys).sum = xs.sum + ys.sum := by
    intro xs ys; induction xs with
    | nil => simp only [List.nil_append, List.sum_nil]; grind
    | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; grind
  simp [rowGrad, this]

-- Exact sums do not depend on how tokens are split over replicas, and token 0 gets nothing.
theorem exact_sum_sharding_free (id : Nat) (shards : List (List (Nat × Rat))) :
    (shards.map (rowGrad id)).sum = rowGrad id shards.flatten := by
  induction shards with
  | nil => simp [rowGrad]
  | cons s ss ih => simp [rowGrad_append, ih]

theorem token_zero_dropped (toks : List (Nat × Rat)) : rowGrad 0 toks = 0 := by
  have : (toks.filter fun t => t.1 == 0 && (0 : Nat) != 0) = [] := by simp
  rw [rowGrad, this]; rfl

-- bfloat16 keeps 8 significant bits, so integers in [256, 512) round to even multiples of 2.
def bf16 (n : Nat) : Nat :=
  if n < 256 then n else if n % 4 = 3 then n + 1 else n - n % 2

def replicaSum (shards : List (List Nat)) : Nat := (shards.map fun s => bf16 s.sum).foldl (fun a b => bf16 (a + b)) 0

-- The same four gradients on one or two replicas give different updates.
theorem rounded_sum_depends_on_sharding :
    replicaSum [[256, 1, 1, 0]] = 258 ∧ replicaSum [[256, 1], [1, 0]] = 256 := by decide

/-! ## Value losses. loss_recsys.py:72-138, 324-410
All of them are Σ err(pred, label) · weight / max(N, 1) with
weight = mask · raw weight. `err` is the per-row formula. -/

structure Row where
  valid : Bool
  negative : Bool
  weight : Rat
  pred : Rat
  label : Rat

def Row.kept (maskNeg : Bool) (r : Row) : Bool := r.valid && !(maskNeg && r.negative)
def Row.w (maskNeg : Bool) (r : Row) : Rat := if r.kept maskNeg then r.weight else 0

def norm1 (n : Rat) : Rat := if n ≤ 1 then 1 else n

def valueLoss (err : Rat → Rat → Rat) (maskNeg : Bool) (rs : List Row) : Rat :=
  (rs.map fun r => err r.pred r.label * r.w maskNeg).sum / norm1 (rs.map (Row.w maskNeg)).sum

theorem sum_append (xs ys : List Rat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp only [List.nil_append, List.sum_nil]; grind
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; grind

-- Every excluded row has a gradient of exactly zero: its prediction can be anything.
theorem excluded_prediction_ignored (err : Rat → Rat → Rat) (mn : Bool) (xs ys : List Row) (r : Row)
    (h : r.kept mn = false) (p : Rat) :
    valueLoss err mn (xs ++ { r with pred := p } :: ys) = valueLoss err mn (xs ++ r :: ys) := by
  have h' : ({ r with pred := p } : Row).kept mn = false := h
  simp [valueLoss, Row.w, h, h']

-- For a kept row, the loss moves by exactly the row's own error change.
theorem kept_prediction_change (err : Rat → Rat → Rat) (mn : Bool) (xs ys : List Row) (r : Row) (p : Rat) :
    valueLoss err mn (xs ++ { r with pred := p } :: ys) - valueLoss err mn (xs ++ r :: ys) =
      (err p r.label - err r.pred r.label) * r.w mn /
        norm1 ((xs ++ r :: ys).map (Row.w mn)).sum := by
  have e : ({ r with pred := p } : Row).w mn = r.w mn := rfl
  simp only [valueLoss, sum_append, List.map_append, List.map_cons, List.sum_cons, e]; grind

/-! Gradients, as a first-order change plus an explicit quadratic remainder -/
def rabs (x : Rat) : Rat := if 0 ≤ x then x else -x
def mse (p y : Rat) : Rat := (p - y) * (p - y)
def huber (p y : Rat) : Rat :=
  if rabs (p - y) ≤ 1 then 1/2 * (rabs (p - y) * rabs (p - y)) else rabs (p - y) - 1/2
def huberGrad (p y : Rat) : Rat := if p - y ≤ -1 then -1 else if 1 ≤ p - y then 1 else p - y

theorem mse_gradient (p y h : Rat) : mse (p + h) y - mse p y = 2 * (p - y) * h + h * h := by
  simp only [mse]; grind

theorem huber_gradient (p y h : Rat) :
    0 ≤ huber (p + h) y - huber p y - huberGrad p y * h ∧
    huber (p + h) y - huber p y - huberGrad p y * h ≤ 1/2 * (h * h) := by
  have key : ∀ x : Rat, huber (x + y) y = if x ≤ -1 then -x - 1/2 else if 1 ≤ x then x - 1/2 else 1/2 * (x * x) := by
    intro x
    simp only [huber, rabs, show x + y - y = x by grind]
    repeat' split
    all_goals first | grind | (have : x = -1 := by grind
                               subst this; grind)
  have hg : ∀ x : Rat, huberGrad (x + y) y = if x ≤ -1 then -1 else if 1 ≤ x then 1 else x := by
    intro x; simp only [huberGrad, show x + y - y = x by grind]
  obtain ⟨x, rfl⟩ : ∃ x, p = x + y := ⟨p - y, by grind⟩
  rw [show x + y + h = (x + h) + y by grind, key, key, hg]
  obtain ⟨z, rfl⟩ : ∃ z, h = z - x := ⟨x + h, by grind⟩
  rw [show x + (z - x) = z by grind]
  have pos := fun (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) => Rat.mul_nonneg ha hb
  rcases (by grind : x ≤ -1 ∨ (¬ x ≤ -1 ∧ ¬ 1 ≤ x) ∨ (¬ x ≤ -1 ∧ 1 ≤ x)) with hx | ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
  rcases (by grind : z ≤ -1 ∨ (¬ z ≤ -1 ∧ ¬ 1 ≤ z) ∨ (¬ z ≤ -1 ∧ 1 ≤ z)) with hz | ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;>
  simp only [*, ite_true, ite_false]
  · have := sq_nonneg (z - x); constructor <;> grind
  · have := sq_nonneg (z + 1)
    have := pos (-1 - x) ((z + 1) + (z - x)) (by grind) (by grind); constructor <;> grind
  · have := sq_nonneg (z - 1)
    have := pos (-1 - x) ((z + 1) + (z - x)) (by grind) (by grind); constructor <;> grind
  · have := sq_nonneg (x + 1); have := sq_nonneg (z + 1)
    have := pos (x + 1) (-1 - z) (by grind) (by grind); constructor <;> grind
  · have := sq_nonneg (z - x); constructor <;> grind
  · have := sq_nonneg (x - 1); have := sq_nonneg (z - 1)
    have := pos (1 - x) (z - 1) (by grind) (by grind); constructor <;> grind
  · have := sq_nonneg (z + 1)
    have := pos (x - 1) ((1 - z) + (x - z)) (by grind) (by grind); constructor <;> grind
  · have := sq_nonneg (z - 1)
    have := pos (x - 1) ((1 - z) + (x - z)) (by grind) (by grind); constructor <;> grind
  · have := sq_nonneg (z - x); constructor <;> grind

/-! Tweedie at its default p = 1.5. With s = √pred the deviance is 2y/s + 2s. -/
def tweedie (y s : Rat) : Rat := 2 * y / s + 2 * s

-- Minimised exactly when the prediction equals the label (r² = y).
theorem tweedie_minimum (r s : Rat) (hs : 0 < s) :
    tweedie (r * r) s - (if r = 0 then 0 else tweedie (r * r) r) = 2 * ((s - r) * (s - r)) / s := by
  unfold tweedie; split <;> grind

/-! Weighted cross-entropy. loss_recsys.py:339-368: t·softplus(-z) + softplus(z).
Its derivative is σ(z) - t(1 - σ(z)). `sig` is σ(z). -/
def wceSlope (sig t : Rat) : Rat := sig - t * (1 - sig)

-- Averaged over rows with the same features, the slope is zero exactly when the odds
-- σ/(1-σ) = exp(z) equal the weighted mean label. The model returns exp(z).
theorem wce_optimum (rows : List (Rat × Rat)) (sig : Rat) (h1 : sig < 1)
    (hw : 0 < (rows.map (·.2)).sum) :
    (rows.map fun r => r.2 * wceSlope sig r.1).sum = 0 ↔
      sig / (1 - sig) = (rows.map fun r => r.2 * r.1).sum / (rows.map (·.2)).sum := by
  have e : (rows.map fun r => r.2 * wceSlope sig r.1).sum =
      sig * (rows.map (·.2)).sum - (1 - sig) * (rows.map fun r => r.2 * r.1).sum := by
    clear hw
    induction rows with
    | nil => simp; grind
    | cons r rs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; simp only [wceSlope]; grind
  rw [e]
  generalize (rows.map (·.2)).sum = W at *
  generalize (rows.map fun r => r.2 * r.1).sum = T at *
  have hd : (1 - sig) ≠ 0 := by grind
  have hW : W ≠ 0 := by grind
  constructor <;> intro h <;> grind

/-! ## Distillation with missing teachers. recsys_distillation_loss.py:19-46
`none` is NaN. Arithmetic on NaN gives NaN. -/
abbrev NRat := Option Rat
def nmul (a b : NRat) : NRat := a.bind fun x => b.map (x * ·)
def nadd (a b : NRat) : NRat := a.bind fun x => b.map (x + ·)

def clip01 (x : Rat) : Rat := if x < 0 then 0 else if 1 < x then 1 else x

-- `err` is the per-target loss at the row's logit
def distillTerm (err : Rat → Rat) (real head : Bool) (teacher : NRat) : NRat :=
  let target := clip01 (teacher.getD 0)
  nmul (some (err target)) (some (if real && head && teacher.isSome then 1 else 0))

theorem missing_teacher_is_zero (err : Rat → Rat) (real head : Bool) (t : NRat) :
    ∃ x, distillTerm err real head t = some x ∧ (t = none ∨ real = false ∨ head = false → x = 0) := by
  refine ⟨_, rfl, ?_⟩
  rintro (h | h | h) <;> simp [h]

/-! ## Labels from conversion delays. conversion_labels.py:92-141 -/
def delayLabel (window delay : Int) : Bool := decide (0 ≤ delay) && decide (delay ≤ window)

theorem delay_label_iff (w d : Int) : delayLabel w d = true ↔ 0 ≤ d ∧ d ≤ w := by simp [delayLabel]
theorem longer_window_keeps_labels (w w' d : Int) (h : w ≤ w') (hd : delayLabel w d = true) :
    delayLabel w' d = true := by simp [delayLabel] at *; omega

-- `folds` lists (action bit, delay at this position)
def foldLabels (w : Int) (cand : Bool) (folds : List (Nat × Int)) (bits : Nat → Bool) : Nat → Bool :=
  folds.foldl (fun b f a => if a = f.1 then (if cand then delayLabel w f.2 else b a) else b a) bits

theorem history_bits_unchanged (w : Int) : ∀ (folds : List (Nat × Int)) (bits : Nat → Bool),
    foldLabels w false folds bits = bits
  | [], _ => rfl
  | f :: fs, bits => by
    simp only [foldLabels, List.foldl_cons]
    rw [show (fun a => if a = f.1 then (if false = true then delayLabel w f.2 else bits a) else bits a) = bits
      from funext fun a => by split <;> simp]
    exact history_bits_unchanged w fs bits

theorem other_actions_unchanged (w : Int) (c : Bool) (a : Nat) : ∀ (folds : List (Nat × Int))
    (bits : Nat → Bool), a ∉ folds.map (·.1) → foldLabels w c folds bits a = bits a
  | [], _, _ => rfl
  | f :: fs, bits, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [foldLabels, List.foldl_cons]
    exact (other_actions_unchanged w c a fs _ h.2).trans (by simp [h.1])

theorem candidate_bit_exact (w : Int) (a : Nat) (d : Int) : ∀ (folds : List (Nat × Int))
    (bits : Nat → Bool), (folds.map (·.1)).Nodup → (a, d) ∈ folds →
    foldLabels w true folds bits a = delayLabel w d
  | f :: fs, bits, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [foldLabels, List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (other_actions_unchanged w true a fs _ hn.1).trans (by simp)
    · exact candidate_bit_exact w a d fs _ hn.2 h

/-! ## Training post filters. cold_pool_filter.py:27-77 -/
-- Post IDs hold a millisecond timestamp above 22 low bits.
def freshKeep (nowMs maxAgeMs epoch : Int) (id : Int) : Bool :=
  let cut := nowMs - maxAgeMs - epoch
  if cut ≤ 0 then true else decide (cut * 2 ^ 22 ≤ id)

theorem fresh_iff (nowMs maxAgeMs epoch id : Int) (hi : 0 ≤ id) :
    freshKeep nowMs maxAgeMs epoch id = true ↔ nowMs - maxAgeMs ≤ id / 2 ^ 22 + epoch := by
  simp only [freshKeep]
  split
  · simp; omega
  · simp; omega

-- `meta` is (favourites, views) if the post has metadata
def coldKeep (maxFavs : Option Int) (maxViews : Int) (info : Option (Int × Int)) : Bool :=
  match info with
  | none => true
  | some (f, v) => decide (v < maxViews) && (match maxFavs with | some m => decide (f < m) | none => true)

theorem cold_drop_iff (m maxViews : Int) (info : Option (Int × Int)) :
    coldKeep (some m) maxViews info = false ↔ ∃ f v, info = some (f, v) ∧ (maxViews ≤ v ∨ m ≤ f) := by
  cases info with
  | none => simp [coldKeep]
  | some p =>
    obtain ⟨f, v⟩ := p
    by_cases h1 : v < maxViews <;> by_cases h2 : f < m <;>
      simp only [coldKeep, h1, h2, decide_true, decide_false, Bool.and_true, Bool.and_false,
        Bool.true_eq_false, Option.some.injEq, Prod.mk.injEq, true_iff, false_iff]
    · rintro ⟨a, b, ⟨rfl, rfl⟩, h⟩; omega
    all_goals exact ⟨f, v, ⟨rfl, rfl⟩, by omega⟩

/-! ## Packing lengths into a token budget. sequence_packing.py:208-262
One row after sorting. Growing fills shortest first, shrinking takes longest first. -/
def grow (hi : Int) : List Int → Int → List Int
  | [], _ => []
  | x :: xs, need => let d := if hi - x ≤ 0 then 0 else min (hi - x) need
    (x + d) :: grow hi xs (need - d)

def shrink (lo : Int) : List Int → Int → List Int
  | [], _ => []
  | x :: xs, need => let d := if x - lo ≤ 0 then 0 else min (x - lo) need
    (x - d) :: shrink lo xs (need - d)

theorem grow_exact (lo hi : Int) : ∀ (xs : List Int) (need : Int), 0 ≤ need →
    (∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) → xs.sum + need ≤ xs.length * hi →
    (grow hi xs need).sum = xs.sum + need ∧ (∀ y ∈ grow hi xs need, lo ≤ y ∧ y ≤ hi) ∧
    (grow hi xs need).length = xs.length
  | [], need, h, _, hc => by simp at hc; simp [grow]; omega
  | x :: xs, need, h, hb, hc => by
    have hx := hb x (by simp)
    simp only [List.sum_cons, List.length_cons] at hc
    have e : ((xs.length + 1 : Nat) : Int) * hi = xs.length * hi + hi := by push_cast; grind
    rw [e] at hc
    simp only [grow]
    generalize hd : (if hi - x ≤ 0 then 0 else min (hi - x) need) = d
    have h1 : 0 ≤ d ∧ d ≤ need ∧ x + d ≤ hi ∧ (d = need ∨ x + d = hi) := by split at hd <;> omega
    have hs : ∀ ys : List Int, (∀ y ∈ ys, y ≤ hi) → ys.sum ≤ ys.length * hi := by
      intro ys; induction ys with
      | nil => simp
      | cons y ys ih =>
        intro hy
        have h1 := ih fun z hz => hy z (List.mem_cons_of_mem _ hz)
        have h2 := hy y (by simp)
        simp only [List.sum_cons, List.length_cons]; push_cast; grind
    have hs' := hs xs fun y hy => (hb y (List.mem_cons_of_mem _ hy)).2
    obtain ⟨g1, g2, g3⟩ := grow_exact lo hi xs (need - d) (by omega)
      (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (by omega)
    refine ⟨by simp only [List.sum_cons, g1]; omega, ?_, by simp [g3]⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · exact g2 y hy

theorem shrink_eq_grow (lo : Int) : ∀ (xs : List Int) (need : Int),
    shrink lo xs need = (grow (-lo) (xs.map (- ·)) need).map (- ·)
  | [], _ => rfl
  | x :: xs, need => by
    simp only [shrink, List.map_cons, grow, shrink_eq_grow lo xs]
    rw [show -lo - -x = x - lo by omega]; simp; omega

theorem neg_sum (xs : List Int) : (xs.map (- ·)).sum = -xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

theorem shrink_exact (lo hi : Int) (xs : List Int) (need : Int) (h : 0 ≤ need)
    (hb : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) (hc : xs.length * lo ≤ xs.sum - need) :
    (shrink lo xs need).sum = xs.sum - need ∧ (∀ y ∈ shrink lo xs need, lo ≤ y ∧ y ≤ hi) ∧
    (shrink lo xs need).length = xs.length := by
  obtain ⟨g1, g2, g3⟩ := grow_exact (-hi) (-lo) (xs.map (- ·)) need h
    (by intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; have := hb x hx; omega)
    (by rw [neg_sum, List.length_map]; have : (xs.length : Int) * -lo = -(xs.length * lo) := by grind
        omega)
  rw [shrink_eq_grow]
  refine ⟨by rw [neg_sum, g1, neg_sum]; omega, ?_, by simp [g3]⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  have := g2 z hz; omega

end Training
