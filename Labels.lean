import Std

/-!
Mathematical models of the public label, reputation and enforcement rules at
xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122.

Every definition is a hand transcription of the cited source lines. Doubles
become exact rationals, 64-bit integers become `Nat`/`Int`, and model outputs,
stores, clocks and user facts are inputs. The theorems are about these models.
They do not prove that Scala, Strato, Java, Rust or Python executes them.
notes/Labels.md lists the scope, the findings and what is not covered.
-/
namespace Labels
set_option maxHeartbeats 1000000

/-! ## Finite sums -/

theorem sum_add (f g : α → Rat) (l : List α) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem sum_mul (c : Rat) (f : α → Rat) (l : List α) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem sum_zero (l : List α) : (l.map fun _ => (0 : Rat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem sum_nonneg (f : α → Rat) (l : List α) (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons]; grind

theorem sum_congr (f g : α → Rat) (l : List α) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by rw [List.map_congr_left h]

theorem sum_swap (f : α → β → Rat) (as : List α) (bs : List β) :
    (as.map fun a => (bs.map (f a)).sum).sum = (bs.map fun b => (as.map (f · b)).sum).sum := by
  induction as with
  | nil => simp only [List.map_nil, List.sum_nil]; rw [sum_zero]
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, sum_add]

theorem inv_nonneg {a : Rat} (h : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; simp
  · have := Rat.inv_pos.mpr (show 0 < a by grind); grind

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (inv_nonneg hb)

/-! ## user-cred-v2: PageRank reputation

`UserCredV2App.scala:320-390`. A user node has the neighbour list built at
287-318. A node with no input mass row is dropped by the inner join at 328-330,
which has the same effect as mass zero. -/

structure Node where
  id : Nat
  out : List Nat
  mass : Rat

-- 332-346: each node splits its mass evenly over its neighbour list.
def received (us : List Node) (v : Nat) : Rat :=
  (us.map fun u => u.mass / (u.out.length : Rat) * (u.out.count v : Rat)).sum

-- The mass that leaves nodes with at least one neighbour.
def emitted (us : List Node) : Rat :=
  (us.map fun u => if u.out.isEmpty then 0 else u.mass).sum

-- 353-374, with `D` the total distributed mass (348-351).
def jump (α D p : Rat) : Rat := p * α + p * (1 - D) * (1 - α)
def step (α : Rat) (tele : Nat → Rat) (us : List Node) (v : Nat) : Rat :=
  let D := ((us.map Node.id).map (received us)).sum
  received us v * (1 - α) + jump α D (tele v)

theorem count_total (ids out : List Nat) (hn : ids.Nodup) (hs : ∀ v ∈ out, v ∈ ids) :
    (ids.map fun v => ((out.count v : Nat) : Rat)).sum = (out.length : Rat) := by
  induction out with
  | nil => simpa using sum_zero ids
  | cons a out ih =>
    have hone : ∀ l : List Nat, l.Nodup → a ∈ l →
        (l.map fun v => if a == v then (1 : Rat) else 0).sum = 1 := by
      intro l hl ha
      have hz : ∀ l : List Nat, a ∉ l → (l.map fun v => if a == v then (1 : Rat) else 0).sum = 0 := by
        intro l hl
        rw [sum_congr _ (fun _ => 0) l (by intro x hx; have : a ≠ x := fun e => hl (e ▸ hx); simp [this])]
        exact sum_zero l
      induction l with
      | nil => simp at ha
      | cons b l ihl =>
        simp only [List.map_cons, List.sum_cons]
        by_cases hab : a = b
        · subst hab
          rw [hz l (by simp at hl; exact hl.1)]; simp; grind
        · rw [ihl (by simp at hl; exact hl.2) (by simpa [hab] using ha)]; simp [hab]; grind
    have hc : ∀ v, ((List.count v (a :: out) : Nat) : Rat) =
        ((out.count v : Nat) : Rat) + (if a == v then 1 else 0) := by
      intro v; rw [List.count_cons]; split <;> simp_all <;> grind
    rw [sum_congr _ _ _ (fun v _ => hc v), sum_add,
      ih (fun v hv => hs v (by simp [hv])), hone ids hn (hs a (by simp))]
    simp

-- All emitted mass lands on graph nodes: neither lost nor duplicated.
theorem mass_flow (us : List Node) (hn : (us.map Node.id).Nodup)
    (hs : ∀ u ∈ us, ∀ v ∈ u.out, v ∈ us.map Node.id) :
    ((us.map Node.id).map (received us)).sum = emitted us := by
  unfold received emitted
  rw [sum_swap (fun (v : Nat) (u : Node) => u.mass / (u.out.length : Rat) * (u.out.count v : Rat))]
  apply sum_congr
  intro u hu
  rw [sum_mul, count_total _ _ hn (hs u hu)]
  cases ho : u.out with
  | nil => simp
  | cons a l =>
    have : ((a :: l).length : Rat) ≠ 0 := by
      have : (0:Rat) < ((l.length + 1 : Nat) : Rat) := by
        have := Rat.natCast_nonneg (a := l.length); simp; grind
      simp only [List.length_cons]; grind
    simp only [List.isEmpty_cons]; grind

-- The total after one step depends on the teleport weight `T` held by graph nodes.
theorem step_total (α : Rat) (tele : Nat → Rat) (us : List Node) (hn : (us.map Node.id).Nodup)
    (hs : ∀ u ∈ us, ∀ v ∈ u.out, v ∈ us.map Node.id) :
    let T := ((us.map Node.id).map tele).sum
    ((us.map Node.id).map (step α tele us)).sum
      = 1 - (1 - T) * (α + (1 - emitted us) * (1 - α)) := by
  intro T
  have h : ∀ v, step α tele us v =
      (1 - α) * received us v + (α + (1 - emitted us) * (1 - α)) * tele v := by
    intro v; simp only [step, jump, mass_flow us hn hs]; grind
  rw [sum_congr _ _ _ (fun v _ => h v), sum_add, sum_mul, sum_mul, mass_flow us hn hs]
  grind

-- If all teleport weight sits on graph nodes the output sums to one, whatever the input sums to.
theorem step_conserves (α : Rat) (tele : Nat → Rat) (us : List Node) (hn : (us.map Node.id).Nodup)
    (hs : ∀ u ∈ us, ∀ v ∈ u.out, v ∈ us.map Node.id)
    (ht : ((us.map Node.id).map tele).sum = 1) :
    ((us.map Node.id).map (step α tele us)).sum = 1 := by
  have := step_total α tele us hn hs
  simp only [ht] at this; grind

-- Teleport weight on ids outside the graph is lost, because 353-363 visits graph nodes only.
theorem step_leaks (α : Rat) (tele : Nat → Rat) (us : List Node) (hn : (us.map Node.id).Nodup)
    (hs : ∀ u ∈ us, ∀ v ∈ u.out, v ∈ us.map Node.id)
    (h0 : 0 < α) (h1 : α ≤ 1) (hD : emitted us ≤ 1)
    (ht : ((us.map Node.id).map tele).sum < 1) :
    ((us.map Node.id).map (step α tele us)).sum < 1 := by
  have := step_total α tele us hn hs
  simp only at this
  rw [this]
  have ha : 0 ≤ (1 - emitted us) * (1 - α) := Rat.mul_nonneg (by grind) (by grind)
  have hb := Rat.mul_pos (show 0 < 1 - ((us.map Node.id).map tele).sum by grind)
    (show 0 < α + (1 - emitted us) * (1 - α) by grind)
  grind

theorem step_nonneg (α : Rat) (tele : Nat → Rat) (us : List Node) (v : Nat)
    (hn : (us.map Node.id).Nodup) (hs : ∀ u ∈ us, ∀ v ∈ u.out, v ∈ us.map Node.id)
    (hm : ∀ u ∈ us, 0 ≤ u.mass) (h0 : 0 ≤ α) (h1 : α ≤ 1) (hD : emitted us ≤ 1)
    (hp : 0 ≤ tele v) : 0 ≤ step α tele us v := by
  have hr : 0 ≤ received us v := by
    apply sum_nonneg; intro u hu
    apply Rat.mul_nonneg _ Rat.natCast_nonneg
    exact div_nonneg (hm u hu) Rat.natCast_nonneg
  simp only [step, jump, mass_flow us hn hs]
  have a := Rat.mul_nonneg hr (show 0 ≤ 1 - α by grind)
  have b := Rat.mul_nonneg hp h0
  have c := Rat.mul_nonneg (Rat.mul_nonneg hp (show 0 ≤ 1 - emitted us by grind)) (show 0 ≤ 1 - α by grind)
  grind

-- 272-285. A nonpositive total maps every mass to zero.
def normalize (l : List (Nat × Rat)) : List (Nat × Rat) :=
  let total := (l.map Prod.snd).sum
  l.map fun (id, m) => (id, if 0 < total then m / total else 0)

theorem normalize_total (l : List (Nat × Rat)) :
    ((normalize l).map Prod.snd).sum = if 0 < (l.map Prod.snd).sum then 1 else 0 := by
  simp only [normalize, List.map_map]
  split
  · rename_i h
    rw [sum_congr _ (fun x => ((l.map Prod.snd).sum)⁻¹ * Prod.snd x) l
      (by intro x _; simp [Rat.div_def, Rat.mul_comm]), sum_mul]
    exact Rat.inv_mul_cancel _ (by grind)
  · rename_i h
    exact (sum_congr _ (fun _ => 0) l (by intro x _; rfl)).trans (sum_zero l)

theorem normalize_ids (l : List (Nat × Rat)) : (normalize l).map Prod.fst = l.map Prod.fst := by
  simp [normalize, Function.comp_def]

-- 177-192, over a common id list. Missing sides of the outer join count as zero.
def blend (β : Rat) (uniform engagement : Nat → Rat) (id : Nat) : Rat :=
  (1 - β) * uniform id + β * engagement id

theorem blend_total (β : Rat) (u e : Nat → Rat) (ids : List Nat) :
    (ids.map (blend β u e)).sum = (1 - β) * (ids.map u).sum + β * (ids.map e).sum := by
  show (ids.map fun id => (1 - β) * u id + β * e id).sum = _
  rw [sum_add, sum_mul, sum_mul]

-- A two-user graph where half the teleport weight sits on id 99, which is not a graph node.
-- The published bounds for G2 are [0.99, 1.005] (UserCredV2Config.scala).
def pair : List Node := [⟨1, [2], 1/2⟩, ⟨2, [1], 1/2⟩]
def leakyTeleport (id : Nat) : Rat := blend (1/2) (fun v => if v == 1 then 1 else 0)
  (fun v => if v == 99 then 1 else 0) id

theorem leak_example :
    ([1, 2, 99].map leakyTeleport).sum = 1 ∧
    ((pair.map Node.id).map (step (1/5) leakyTeleport pair)).sum = 9/10 := by
  decide +kernel

-- 246-270: `diff k` is the L1 change reported by iteration k. Returns the last iteration run.
def lastIteration (diff : Nat → Rat) (threshold : Rat) (max cur : Nat) : Nat :=
  if diff cur > threshold ∧ cur + 1 < max then lastIteration diff threshold max (cur + 1) else cur
termination_by max - cur

theorem iteration_bound (diff : Nat → Rat) (t : Rat) (max cur : Nat) (h : cur < max) :
    cur ≤ lastIteration diff t max cur ∧ lastIteration diff t max cur < max := by
  fun_induction lastIteration diff t max cur with
  | case1 cur h' ih => have := ih h'.2; omega
  | case2 cur h' => omega

-- The run ends converged or at the cap. It returns the same kind of result either way.
theorem iteration_stop (diff : Nat → Rat) (t : Rat) (max cur : Nat) (h : cur < max) :
    diff (lastIteration diff t max cur) ≤ t ∨ lastIteration diff t max cur + 1 = max := by
  fun_induction lastIteration diff t max cur with
  | case1 cur h' ih => exact ih h'.2
  | case2 cur h' => by_cases hd : diff cur > t
                    · right; simp [hd] at h'; omega
                    · left; grind

-- UserCredV2.scala:9-20. `log` is an input: Std has no real logarithm.
def credScore (log : Rat → Rat) (mass : Rat) : Rat :=
  let raw := if mass ≤ 0 then 0 else 1652/10 + 707/100 * log mass
  min (max raw 0) 100

theorem cred_range (log : Rat → Rat) (m : Rat) : 0 ≤ credScore log m ∧ credScore log m ≤ 100 := by
  simp only [credScore]; grind

theorem cred_monotone (log : Rat → Rat) (hlog : ∀ a b, 0 < a → a ≤ b → log a ≤ log b)
    (a b : Rat) (h : a ≤ b) : credScore log a ≤ credScore log b := by
  simp only [credScore]
  by_cases ha : a ≤ 0
  · simp only [ha, ite_true]; grind
  · have hb : ¬ b ≤ 0 := by grind
    have := hlog a b (by grind) h
    simp only [ha, hb, ite_false]; grind

-- SnapshotSafeguard.scala:44-89 and UserCredV2App.scala:392-430.
structure GateMetrics where
  rows : Nat
  massSum : Rat
  vit : Nat

def relativeOk (current previous : Nat) (maxDelta : Rat) : Bool :=
  if previous = 0 then current == 0
  else decide ((current : Rat) / previous - 1 ≤ maxDelta ∧ 1 - (current : Rat) / previous ≤ maxDelta)

def gatesPass (cur : GateMetrics) (prev : Option GateMetrics) (lo hi rowDelta vitDelta : Rat) : Bool :=
  decide (lo ≤ cur.massSum ∧ cur.massSum ≤ hi) &&
  (match prev with
   | none => true
   | some p => relativeOk cur.rows p.rows rowDelta && relativeOk cur.vit p.vit vitDelta)

inductive Publish | published | quarantined deriving DecidableEq
def publish (pass skipGate : Bool) : Publish :=
  if pass || skipGate then .published else .quarantined

theorem publish_requires (cur : GateMetrics) (prev : Option GateMetrics) (lo hi r v : Rat)
    (h : publish (gatesPass cur prev lo hi r v) false = .published) :
    lo ≤ cur.massSum ∧ cur.massSum ≤ hi := by
  by_cases hp : gatesPass cur prev lo hi r v = true
  · unfold gatesPass at hp; rw [Bool.and_eq_true] at hp; exact of_decide_eq_true hp.1
  · simp [publish, hp] at h

theorem skip_gate_publishes (pass : Bool) : publish pass true = .published := by
  cases pass <;> rfl

-- The leaking example would be quarantined by the published mass bounds.
theorem leak_is_gated (rows vit : Nat) (prev : Option GateMetrics) (r v : Rat) :
    publish (gatesPass ⟨rows, 9/10, vit⟩ prev (99/100) (1005/1000) r v) false = .quarantined := by
  have : ¬ ((99/100 : Rat) ≤ 9/10) := by decide +kernel
  simp [publish, gatesPass, this]

-- ValidUserInfo.scala and 287-318: only non-near-zero users keep out-edges, while any
-- valid user can be a destination.
structure UserInfo where
  id : Nat
  nearZero : Bool
  premium : Bool

def graphNodes (valid : List UserInfo) (edges : List (Nat × Nat)) (mass : Nat → Rat) : List Node :=
  valid.map fun u =>
    { id := u.id, mass := mass u.id,
      out := (edges.filter fun e => e.1 == u.id && valid.any (·.id == e.2) &&
        valid.any fun s => s.id == e.1 && !s.nearZero).map Prod.snd }

theorem graph_closed (valid : List UserInfo) (edges : List (Nat × Nat)) (mass : Nat → Rat) :
    ∀ u ∈ graphNodes valid edges mass, ∀ v ∈ u.out, v ∈ (graphNodes valid edges mass).map Node.id := by
  intro u hu v hv
  simp only [graphNodes, List.mem_map] at hu ⊢
  obtain ⟨w, _, rfl⟩ := hu
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hv
  obtain ⟨e, ⟨_, ⟨_, x, hx, hxe⟩, _⟩, rfl⟩ := hv
  exact ⟨_, ⟨x, hx, rfl⟩, hxe⟩

theorem nodup_map_inj {f : α → β} {l : List α} (hn : (l.map f).Nodup) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (h : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd h.symm (hn.1 b hb)
    · exact absurd h (hn.1 a ha)
    · exact ih hn.2 ha hb

theorem near_zero_emits_nothing (valid : List UserInfo) (edges : List (Nat × Nat)) (mass : Nat → Rat)
    (hn : (valid.map UserInfo.id).Nodup) (u : UserInfo) (hu : u ∈ valid) (hz : u.nearZero = true) :
    ∀ n ∈ graphNodes valid edges mass, n.id = u.id → n.out = [] := by
  intro n hn' hid
  simp only [graphNodes, List.mem_map] at hn'
  obtain ⟨w, hw, rfl⟩ := hn'
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e _ hc
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨h1, _⟩, s, hs, hse, hsz⟩ := hc
  have : s = u := by
    have hsu : s.id = u.id := by simp_all
    exact nodup_map_inj hn hs hu hsu
  simp_all

-- The built graph satisfies the hypotheses of `step_conserves`.
theorem reputation_conserves (valid : List UserInfo) (edges : List (Nat × Nat)) (mass tele : Nat → Rat)
    (α : Rat) (hn : (valid.map UserInfo.id).Nodup) (ht : ((valid.map UserInfo.id).map tele).sum = 1) :
    let g := graphNodes valid edges mass
    ((valid.map UserInfo.id).map (step α tele g)).sum = 1 := by
  have hid : (graphNodes valid edges mass).map Node.id = valid.map UserInfo.id := by
    simp [graphNodes, Function.comp_def]
  have := step_conserves α tele (graphNodes valid edges mass) (hid ▸ hn)
    (graph_closed valid edges mass) (hid ▸ ht)
  rw [hid] at this; exact this

/-! ## safety-label-user-agg: post labels to account labels

`postToUserLabelRules.strato`. Label names are assumed already normalised, so
the parse checks reduce to membership in the caller's lists. `recent` stands for
`isRecentPost` (77-80). -/

structure CountCondition where
  window : Nat
  minimum : Nat
  mediaOnly : Bool := false
  anyOf : List Nat
  allOf : List Nat := []

structure PostRow where
  labels : List Nat
  media : Bool := true
  recent : Bool := true

-- 251-264
def selects (c : CountCondition) (p : PostRow) : Bool :=
  (!c.anyOf.isEmpty || !c.allOf.isEmpty) &&
  (c.anyOf.isEmpty || p.labels.any c.anyOf.contains) && c.allOf.all p.labels.contains

-- 266-284
def matching (c : CountCondition) (posts : List PostRow) : List PostRow :=
  ((if c.mediaOnly then posts.filter (·.media) else posts).take c.window).filter
    fun p => p.recent && selects c p
def countMatches (c : CountCondition) (posts : List PostRow) : Bool :=
  0 < c.window && 0 < c.minimum && c.minimum ≤ (matching c posts).length

theorem matching_le_window (c : CountCondition) (posts : List PostRow) :
    (matching c posts).length ≤ c.window := by
  unfold matching
  exact Nat.le_trans (List.length_filter_le ..) (by simp; omega)

-- A minimum above the window can never be met, whatever the account posts.
theorem minimum_above_window (c : CountCondition) (posts : List PostRow)
    (h : c.window < c.minimum) : countMatches c posts = false := by
  have := matching_le_window c posts
  simp [countMatches]; omega

-- 198-206 and 100-107. The numeric part of the validator.
def validCount (c : CountCondition) : Bool :=
  0 < c.window && c.window ≤ 10 && 0 < c.minimum && c.minimum ≤ 11 &&
  (!c.anyOf.isEmpty || !c.allOf.isEmpty)

-- Label codes used below: 0 NSFW_HIGH_PRECISION, 1 SOFT_NSFW, 2 POSSIBLY_NSFW_ACCOUNT.
-- 363-385 and 395-417, the two rules in `defaultRulesJson`.
def possiblyNsfw : CountCondition := { window := 10, minimum := 11, anyOf := [0, 1] }
def highPrecision : CountCondition := { window := 5, minimum := 3, anyOf := [0] }

-- The published default passes validation and never matches.
theorem published_default_inert (posts : List PostRow) :
    validCount possiblyNsfw = true ∧ countMatches possiblyNsfw posts = false :=
  ⟨by decide, minimum_above_window _ _ (by decide)⟩

theorem three_of_five :
    countMatches highPrecision [⟨[0],true,true⟩, ⟨[],true,true⟩, ⟨[0],true,true⟩, ⟨[],true,true⟩, ⟨[0],true,true⟩] = true ∧
    countMatches highPrecision [⟨[0],true,true⟩, ⟨[],true,true⟩, ⟨[0],true,true⟩, ⟨[],true,true⟩, ⟨[],true,true⟩, ⟨[0],true,true⟩] = false := by
  decide

-- The window is a prefix, so posts beyond it cannot change the answer.
theorem window_prefix (c : CountCondition) (hm : c.mediaOnly = false) (a b : List PostRow)
    (h : a.length = c.window) : countMatches c (a ++ b) = countMatches c a := by
  simp [countMatches, matching, hm, ← h]

-- An expired or unlabelled post cannot count toward the minimum.
theorem counted_posts_match (c : CountCondition) (posts : List PostRow) :
    ∀ p ∈ matching c posts, p ∈ posts ∧ p.recent = true ∧ selects c p = true := by
  intro p hp
  simp only [matching, List.mem_filter, Bool.and_eq_true] at hp
  refine ⟨?_, hp.2⟩
  have := List.mem_of_mem_take hp.1
  split at this
  · exact (List.mem_filter.mp this).1
  · exact this

structure Exclusions where
  nsfwUser : Bool
  nsfwAdmin : Bool
  credible : Option Bool
  labels : List Nat

structure Rule where
  id : Nat
  enabled : Bool := true
  triggers : List Nat
  groups : List (List CountCondition)
  label : Nat
  ttl : Nat
  excl : Exclusions

structure Account where
  nsfwUser : Bool
  nsfwAdmin : Bool
  credible : Bool
  labels : List Nat

-- 131-138
def excluded (r : Rule) (a : Account) : Bool :=
  (r.excl.nsfwUser && a.nsfwUser) || (r.excl.nsfwAdmin && a.nsfwAdmin) ||
  (r.excl.credible.getD false && a.credible) || r.excl.labels.any a.labels.contains

-- 286-292
def ruleMatches (r : Rule) (posts : List PostRow) : Bool :=
  r.groups.any fun g => !g.isEmpty && g.all fun c => countMatches c posts

-- 208-249. `allowed` is `allowedApplyUserLabels` (96-99).
def validRule (allowed : List Nat) (r : Rule) : Bool :=
  !r.triggers.isEmpty && !r.groups.isEmpty && r.groups.length ≤ 10 &&
  r.groups.all (fun g => !g.isEmpty && g.length ≤ 10 && g.all validCount) &&
  allowed.contains r.label && 0 < r.ttl && r.ttl ≤ 7 && r.excl.credible.isSome
def validRules (allowed : List Nat) (rs : List Rule) : List Rule :=
  if !rs.isEmpty && rs.length ≤ 10 && decide ((rs.map Rule.id).Nodup) && rs.all (validRule allowed)
  then rs else []

-- 294-319
def outputs (rs : List Rule) (posts : List PostRow) : List (Nat × Nat) :=
  let hits := (rs.filter (ruleMatches · posts)).map fun r => (r.label, r.ttl)
  (hits.map Prod.fst).eraseDups.map fun l =>
    (l, ((hits.filter (·.1 == l)).map Prod.snd).foldl max 0)

-- 119-129 and the processor: trigger, exclusions, then matching.
def accountLabels (allowed : List Nat) (rs : List Rule) (event : Nat) (eventRecent : Bool)
    (a : Account) (posts : List PostRow) : List (Nat × Nat) :=
  outputs ((validRules allowed rs).filter fun r =>
    r.enabled && r.triggers.contains event && eventRecent && !excluded r a) posts

-- One bad rule disables the whole configuration.
theorem one_invalid_rule_disables_all (allowed : List Nat) (rs : List Rule) (r : Rule)
    (h : r ∈ rs) (hb : validRule allowed r = false) (e : Nat) (er : Bool) (a : Account)
    (posts : List PostRow) : accountLabels allowed rs e er a posts = [] := by
  have : rs.all (validRule allowed) = false := by
    rw [List.all_eq_false]; exact ⟨r, h, by simp [hb]⟩
  simp [accountLabels, validRules, this, outputs]

theorem foldl_max_le (l : List Nat) (b k : Nat) (hb : b ≤ k) (h : ∀ x ∈ l, x ≤ k) :
    l.foldl max b ≤ k := by
  induction l generalizing b with
  | nil => simpa
  | cons a l ih => exact ih _ (by have := h a (by simp); omega) (fun x hx => h x (by simp [hx]))

-- Every emitted label comes from an enabled, triggered, non-excluded, matching rule, is on
-- the allow list and lasts at most seven days.
theorem account_label_sound (allowed : List Nat) (rs : List Rule) (e : Nat) (er : Bool)
    (a : Account) (posts : List PostRow) (o : Nat × Nat)
    (h : o ∈ accountLabels allowed rs e er a posts) :
    o.1 ∈ allowed ∧ o.2 ≤ 7 ∧ er = true ∧ ∃ r ∈ rs, r.label = o.1 ∧ r.enabled = true ∧
      e ∈ r.triggers ∧ excluded r a = false ∧ ruleMatches r posts = true := by
  have hv : ∀ r ∈ validRules allowed rs, r ∈ rs ∧ validRule allowed r = true := by
    intro r hr; unfold validRules at hr; split at hr
    · rename_i hc; simp only [Bool.and_eq_true, List.all_eq_true] at hc; exact ⟨hr, hc.2 r hr⟩
    · simp at hr
  simp only [accountLabels, outputs, List.mem_map, List.mem_eraseDups] at h
  obtain ⟨l, ⟨hit, ⟨r, hr, rfl⟩, hl⟩, rfl⟩ := h
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hr
  obtain ⟨⟨hrv, ⟨⟨hen, htr⟩, her⟩, hex⟩, hm⟩ := hr
  have hrr := hv r hrv
  have hallow : r.label ∈ allowed := by
    have := hrr.2; simp only [validRule, Bool.and_eq_true, List.contains_iff_mem] at this
    exact this.1.1.1.2
  refine ⟨hl ▸ hallow, ?_, her, r, hrr.1, hl, hen, htr, hex, hm⟩
  apply foldl_max_le _ _ _ (by omega)
  intro t ht
  simp only [List.mem_map, List.mem_filter] at ht
  obtain ⟨_, ⟨⟨q, ⟨⟨hq, _⟩, _⟩, rfl⟩, _⟩, rfl⟩ := ht
  have := (hv q hq).2
  simp only [validRule, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.2

theorem nodup_eraseDups (l : List Nat) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_ _ rfl⟩
      subst h; exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem account_labels_distinct (allowed : List Nat) (rs : List Rule) (e : Nat) (er : Bool)
    (a : Account) (posts : List PostRow) :
    ((accountLabels allowed rs e er a posts).map Prod.fst).Nodup := by
  simp only [accountLabels, outputs, List.map_map, Function.comp_def, List.map_id']
  exact nodup_eraseDups _

-- 161-174: how many posts are read. Media-only conditions read four times the window.
def scanSize (cs : List CountCondition) : Nat :=
  (cs.map fun c => if c.mediaOnly then c.window * 4 else c.window).foldl max 0

theorem scan_bounded (cs : List CountCondition) (h : ∀ c ∈ cs, validCount c = true) :
    scanSize cs ≤ 40 := by
  apply foldl_max_le _ _ _ (by omega)
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  have := h c hc
  simp only [validCount, Bool.and_eq_true, decide_eq_true_eq] at this
  have hw := this.1.1.1.2
  cases c.mediaOnly <;> simp <;> omega

/-! ## abuse-ledger-service: read side of enforcement holds -/

inductive HoldKind | suspend | label (name : Nat) | other deriving DecidableEq

structure LedgerRow where
  user : Nat
  kind : HoldKind
  expires : Nat
  cleared : Bool

-- src/sql.rs:3-7, the WHERE clause of `PROBE_SQL`.
def probe (rows : List LedgerRow) (users labels : List Nat) (now : Nat) : List LedgerRow :=
  rows.filter fun r => users.contains r.user && !r.cleared && now < r.expires &&
    match r.kind with
    | .suspend => true
    | .label n => labels.contains n
    | .other => false

theorem probe_active (rows : List LedgerRow) (us ls : List Nat) (now : Nat) :
    ∀ r ∈ probe rows us ls now, r ∈ rows ∧ r.user ∈ us ∧ r.cleared = false ∧ now < r.expires ∧
      (r.kind = .suspend ∨ ∃ n ∈ ls, r.kind = .label n) := by
  intro r hr
  simp only [probe, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true',
    decide_eq_true_eq] at hr
  obtain ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := hr
  refine ⟨h1, h2, h3, h4, ?_⟩
  split at h5 <;> simp_all

-- A suspend hold is returned whichever labels were asked for.
theorem suspend_hold_always_returned (rows : List LedgerRow) (us ls : List Nat) (now : Nat)
    (r : LedgerRow) (h : r ∈ rows) (hu : r.user ∈ us) (hk : r.kind = .suspend)
    (hc : r.cleared = false) (he : now < r.expires) : r ∈ probe rows us ls now := by
  simp [probe, h, hu, hk, hc, he]

-- src/api.rs:81-86, in milliseconds.
def budget (deadline : Option Nat) (statement slack : Nat) : Nat :=
  match deadline with
  | some d => if d < statement then d else statement + slack
  | none => statement + slack

theorem budget_bounded (d : Option Nat) (s k : Nat) : budget d s k ≤ s + k := by
  unfold budget; split <;> (try split) <;> omega

-- src/codes.rs:37-61
inductive ErrorCode
  | badRequest | connectRefused | authFailed | tls | statementTimeout | serverUnhealthy
  | poolWait | timeout | decode | other
def ErrorCode.status : ErrorCode → Nat
  | .badRequest => 400
  | .connectRefused | .authFailed | .tls | .serverUnhealthy | .poolWait => 503
  | .statementTimeout | .timeout => 504
  | .decode | .other => 500
def ErrorCode.retryable : ErrorCode → Bool
  | .badRequest | .decode | .other => false
  | _ => true

theorem retryable_iff_unavailable (c : ErrorCode) :
    c.retryable = true ↔ c.status = 503 ∨ c.status = 504 := by cases c <;> decide

/-! ## abuse-enforcement-service: choosing a decision -/

inductive Eval | yes | no | bad deriving DecidableEq
inductive Decision | skip (id : Nat) | act (id : Nat) | error deriving DecidableEq

structure ERule (F : Type) where
  id : Nat
  acts : Bool
  when : F → Eval

def ERule.outcome {F : Type} (r : ERule F) : Decision := if r.acts then .act r.id else .skip r.id

-- rules.rs:340-361. A failing or non-boolean condition stops evaluation.
def byRules {F : Type} (f : F) : List (ERule F) → Decision
  | [] => .error
  | r :: rs => match r.when f with
    | .yes => r.outcome
    | .no => byRules f rs
    | .bad => .error

-- rules.rs:308-338. `stop` is the first of the test-account, grey-badge and follower-ceiling
-- stops. `pre` is PRE_CEILING.
def decideWith {F : Type} (rules : List (ERule F)) (f : F) (stop invited : Option Nat)
    (pre : List Nat) : Decision :=
  match stop, byRules f rules with
  | none, .act i => match invited with
    | some j => .skip j
    | none => .act i
  | none, d => d
  | some s, .skip i => if pre.contains i then .skip i else .skip s
  | some s, _ => .skip s

-- An action needs a matching action rule and no protective stop.
theorem act_requires_no_stop {F : Type} (rules : List (ERule F)) (f : F) (stop invited : Option Nat)
    (pre : List Nat) (i : Nat) (h : decideWith rules f stop invited pre = .act i) :
    stop = none ∧ invited = none ∧ byRules f rules = .act i := by
  unfold decideWith at h
  split at h
  · split at h
    · cases h
    · exact ⟨rfl, rfl, by simp_all⟩
  · rename_i hne; exact absurd h (hne i)
  · split at h <;> cases h
  · cases h

-- A protective stop still yields a skip when the rules themselves error.
theorem stop_always_skips {F : Type} (rules : List (ERule F)) (f : F) (s : Nat) (invited : Option Nat)
    (pre : List Nat) : ∃ i, decideWith rules f (some s) invited pre = .skip i := by
  unfold decideWith; split <;> simp_all
  split <;> simp

-- Without a stop, an error or an unmatched rule list is reported, never turned into an action.
theorem error_never_acts {F : Type} (rules : List (ERule F)) (f : F) (stop invited : Option Nat)
    (pre : List Nat) (h : byRules f rules = .error) (i : Nat) :
    decideWith rules f stop invited pre ≠ .act i := by
  intro hc; have := (act_requires_no_stop _ _ _ _ _ _ hc).2.2; simp [h] at this

theorem first_match_wins {F : Type} (f : F) (before after : List (ERule F)) (r : ERule F)
    (hb : ∀ q ∈ before, q.when f = .no) (hr : r.when f = .yes) :
    byRules f (before ++ r :: after) = r.outcome := by
  induction before with
  | nil => simp [byRules, hr]
  | cons q before ih =>
    simp only [List.cons_append, byRules, hb q (by simp)]
    exact ih fun x hx => hb x (by simp [hx])

-- rules.rs:363-390 evaluates the rules with only the score bound. `pre` gives that partial result.
def reachable {F : Type} (partialEval : ERule F → Eval) : List (ERule F) → List Nat
  | [] => []
  | r :: rs => match partialEval r with
    | .no => reachable partialEval rs
    | .yes => if r.acts then [r.id] else []
    | .bad => (if r.acts then [r.id] else []) ++ reachable partialEval rs

-- If a definite score-only answer agrees with the full evaluation, the preview lists every
-- action the full evaluation can take.
theorem reachable_complete {F : Type} (partialEval : ERule F → Eval) (rules : List (ERule F)) (f : F)
    (hs : ∀ r ∈ rules, partialEval r ≠ .bad → r.when f = partialEval r) (i : Nat)
    (h : byRules f rules = .act i) : i ∈ reachable partialEval rules := by
  induction rules with
  | nil => simp [byRules] at h
  | cons r rs ih =>
    have hr := hs r (by simp)
    have ih := ih fun q hq => hs q (by simp [hq])
    simp only [byRules] at h
    simp only [reachable]
    cases hp : partialEval r with
    | no => simp [hr (by simp [hp]), hp] at h; exact ih h
    | yes => simp [hr (by simp [hp]), hp, ERule.outcome] at h; split at h <;> simp_all
    | bad =>
      simp only [List.mem_append]
      cases hw : r.when f with
      | yes => left; simp [hw, ERule.outcome] at h; split at h <;> simp_all
      | no => right; simp [hw] at h; exact ih h
      | bad => simp [hw] at h

/-! ### Duplicate suppression and fencing (dedup_cache.rs, decision.rs) -/

inductive Spec | label | postLabel | challenge | suspend (perm cse : Bool)
-- decision.rs:31-47
def Spec.rank : Spec → Nat
  | .label | .postLabel => 1
  | .challenge => 2
  | .suspend _ true => 5
  | .suspend true false => 4
  | .suspend false false => 3

-- dedup_cache.rs:18-20
def isDuplicate (incoming held : Nat) : Bool := incoming ≤ held

-- A held entry never suppresses a strictly stronger action. A CSE entry suppresses everything.
theorem stronger_action_proceeds (a b : Spec) (h : b.rank < a.rank) :
    isDuplicate a.rank b.rank = false := by simp [isDuplicate]; omega

theorem cse_absorbs (a : Spec) (p : Bool) : isDuplicate a.rank (Spec.suspend p true).rank = true := by
  cases p <;> cases a with
  | suspend q c => cases q <;> cases c <;> decide
  | _ => decide

inductive HeldKind | placeholder | outcome deriving DecidableEq
structure Held where
  rank : Nat
  kind : HeldKind
  nonce : Option Nat := none
  displaced : Option (Nat × Nat) := none

-- 76-109. The displaced entry is (class, expiry).
def carriedRank (m : Held) (now : Nat) : Nat :=
  match m.kind, m.displaced with
  | .placeholder, some (c, e) => if now < e then c else 0
  | _, _ => 0
def fences (m : Held) (writer : Nat) (nonce : Option Nat) (now : Nat) : Bool :=
  match m.kind with
  | .outcome => writer < m.rank
  | .placeholder => (nonce.isNone || m.nonce != nonce) && writer < carriedRank m now

-- A recorded stronger outcome is not overwritten by a weaker one.
theorem weaker_write_fenced (m : Held) (w : Nat) (n : Option Nat) (now : Nat)
    (hk : m.kind = .outcome) : fences m w n now = true ↔ w < m.rank := by simp [fences, hk]

theorem owner_not_fenced (m : Held) (w n now : Nat) (hk : m.kind = .placeholder)
    (hn : m.nonce = some n) : fences m w (some n) now = false := by simp [fences, hk, hn]

/-! ### Global rate window (sliding_window.rs:52-60, 186-190) -/

def maxFrom (b : Int) (l : List Int) : Int := l.foldl max b
def windowUsage : List Int → Option (Int × Int)
  | [] => none
  | c :: cs => some (maxFrom c cs - c, maxFrom c cs)
def rolling (tail baseline now : Int) : Int := tail + max (now - baseline) 0

theorem maxFrom_ge (l : List Int) (b : Int) : b ≤ maxFrom b l ∧ ∀ x ∈ l, x ≤ maxFrom b l := by
  induction l generalizing b with
  | nil => simp [maxFrom]
  | cons a l ih =>
    have h := ih (max b a)
    simp only [maxFrom, List.foldl_cons] at h ⊢
    refine ⟨by omega, ?_⟩
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact h.2 x hx

-- Usage is the rise above the first count, never negative, even when the counter dips.
theorem rolling_is_rise (c : Int) (cs : List Int) (now t b : Int)
    (h : windowUsage (c :: cs) = some (t, b)) :
    0 ≤ t ∧ rolling t b now = max now b - c ∧ now - c ≤ rolling t b now := by
  simp only [windowUsage, Option.some.injEq, Prod.mk.injEq] at h
  have := (maxFrom_ge cs c).1
  simp only [rolling]; omega

theorem rolling_monotone (t b x y : Int) (h : x ≤ y) : rolling t b x ≤ rolling t b y := by
  simp only [rolling]; omega

-- The upstream test vectors at 661-704.
theorem window_vectors :
    windowUsage [10,13,20,100] = some (90,100) ∧ windowUsage [10,100,5,30] = some (90,100) ∧
    windowUsage [4650000,4800000,5000000,12,5000000,40] = some (350000,5000000) := by decide

/-! ### Overturn holds (overturn_hold.rs) -/

structure Hold where
  id : Nat
  kind : HoldKind
  expires : Nat
  group : Option Nat := none
  manual : Bool := false

-- 408-415
def applies (groups : List Nat) (perm : Bool) (h : Hold) : Bool :=
  !perm || groups.isEmpty || h.manual || (match h.group with | some g => groups.contains g | none => false)

-- 929-931. `max_by_key` keeps the last of equal keys.
def longest (hs : List Hold) : Option Hold :=
  hs.foldl (fun best h => match best with
    | none => some h
    | some b => if b.expires ≤ h.expires then some h else some b) none

theorem longest_spec (hs : List Hold) (b : Option Hold) :
    let r := hs.foldl (fun best h => match best with
      | none => some h
      | some b => if b.expires ≤ h.expires then some h else some b) b
    (r = none → b = none ∧ hs = []) ∧ (∀ h, r = some h → (h ∈ hs ∨ b = some h)) := by
  induction hs generalizing b with
  | nil => simp
  | cons a hs ih =>
    simp only [List.foldl_cons]
    have := ih (match b with
      | none => some a
      | some b => if b.expires ≤ a.expires then some a else some b)
    refine ⟨fun h => ?_, fun h hh => ?_⟩
    · have := (this.1 h).1; split at this
      · cases this
      · split at this <;> cases this
    · rcases this.2 h hh with h1 | h1
      · simp [h1]
      · split at h1
        · simp_all
        · split at h1 <;> simp_all

theorem longest_mem {hs : List Hold} {h : Hold} (e : longest hs = some h) : h ∈ hs := by
  have := (longest_spec hs none).2 h e; simpa using this

theorem longest_none {hs : List Hold} (e : longest hs = none) : hs = [] :=
  ((longest_spec hs none).1 e).2

inductive GateMode | off | shadow | enforce deriving DecidableEq
inductive SkipStatus | overturned | lookupFailed deriving DecidableEq
structure GateResult where
  skip : Option SkipStatus := none
  strip : List Nat := []

-- 1595-1840. `lookup` is `none` for a probe error. `perm` is the suspend action, if any.
def holdGate (mode : GateMode) (skipOnError : Bool) (groups : List Nat) (perm : Option Bool)
    (labels : List Nat) (lookup : Option (List Hold)) : GateResult :=
  if mode = .off ∨ (perm = none ∧ labels = []) then {} else
  match lookup with
  | none => { skip := if mode = .enforce ∧ skipOnError then some .lookupFailed else none }
  | some hs =>
    let held : Bool := match perm with
      | some p => (longest (hs.filter fun h => h.kind == .suspend && applies groups p h)).isSome
      | none => false
    if mode = .enforce ∧ held = true then { skip := some .overturned }
    else { strip := if mode = .enforce then
      labels.filter fun n => (longest (hs.filter fun h => h.kind == .label n)).isSome else [] }

-- Shadow mode never changes what happens.
theorem shadow_changes_nothing (e : Bool) (g : List Nat) (p : Option Bool) (ls : List Nat)
    (l : Option (List Hold)) : holdGate .shadow e g p ls l = {} := by
  unfold holdGate; cases l <;> simp

theorem isSome_longest_filter {hs : List Hold} {p : Hold → Bool} (h : (longest (hs.filter p)).isSome = true) :
    ∃ x ∈ hs, p x = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  exact ⟨x, by simpa using List.mem_filter.mp (longest_mem hx)⟩

-- The whole decision is skipped only for an applicable suspend hold, or for a failed lookup when
-- the operator chose to skip on errors.
theorem hold_skip_reason (m : GateMode) (e : Bool) (g : List Nat) (p : Option Bool) (ls : List Nat)
    (l : Option (List Hold)) (s : SkipStatus) (h : (holdGate m e g p ls l).skip = some s) :
    m = .enforce ∧ ((s = .lookupFailed ∧ l = none ∧ e = true) ∨
      (s = .overturned ∧ ∃ hs perm, l = some hs ∧ p = some perm ∧
        ∃ x ∈ hs, x.kind = .suspend ∧ applies g perm x = true)) := by
  unfold holdGate at h
  by_cases h0 : m = .off ∨ (p = none ∧ ls = [])
  · simp [h0] at h
  · rw [ite_eq_right h0] at h
    cases l with
    | none => simp only at h; split at h <;> simp_all
    | some hs => cases p with
      | none => simp at h
      | some perm =>
        simp only at h
        split at h
        · rename_i hc
          obtain ⟨x, hx, hp⟩ := isSome_longest_filter hc.2
          exact ⟨hc.1, .inr ⟨by simpa using h.symm, hs, perm, rfl, rfl, x, hx, by simpa using hp⟩⟩
        · simp at h

-- Only requested labels that an active label hold names are removed.
theorem stripped_labels_held (m : GateMode) (e : Bool) (g : List Nat) (p : Option Bool) (ls : List Nat)
    (l : Option (List Hold)) (n : Nat) (h : n ∈ (holdGate m e g p ls l).strip) :
    m = .enforce ∧ n ∈ ls ∧ ∃ hs, l = some hs ∧ ∃ x ∈ hs, x.kind = .label n := by
  unfold holdGate at h
  by_cases h0 : m = .off ∨ (p = none ∧ ls = [])
  · simp [h0] at h
  · rw [ite_eq_right h0] at h
    have key : ∀ hs : List Hold, n ∈ (if m = .enforce then
        ls.filter fun n => (longest (hs.filter fun h => h.kind == .label n)).isSome else []) →
        m = .enforce ∧ n ∈ ls ∧ ∃ x ∈ hs, x.kind = .label n := by
      intro hs h; split at h
      · rename_i hm
        obtain ⟨h1, h2⟩ := List.mem_filter.mp h
        obtain ⟨x, hx, hp⟩ := isSome_longest_filter h2
        exact ⟨hm, h1, x, hx, by simpa using hp⟩
      · simp at h
    cases l with
    | none => simp at h
    | some hs => cases p with
      | none =>
        simp only [Bool.false_eq_true, and_false, ite_false] at h
        obtain ⟨a, b, c⟩ := key hs h; exact ⟨a, b, hs, rfl, c⟩
      | some perm =>
        simp only at h
        split at h
        · simp at h
        · obtain ⟨a, b, c⟩ := key hs h; exact ⟨a, b, hs, rfl, c⟩

-- A failed lookup never strips labels. It fails open unless configured to skip.
theorem lookup_error (m : GateMode) (g : List Nat) (p : Option Bool) (ls : List Nat) :
    holdGate m false g p ls none = {} := by unfold holdGate; simp

-- 1316-1430. `openUntil` is `some` while open. Backoff and the half-open slot are left out.
inductive Signal | reachable | neutral | failure
structure Breaker where
  failures : Nat := 0
  openUntil : Option Nat := none
  generation : Nat := 0

def afterProbe (threshold openFor now gen : Nat) (b : Breaker) : Signal → Breaker
  | s => if gen ≠ b.generation then b else match s with
    | .reachable => { b with failures := 0, openUntil := none }
    | .neutral => b
    | .failure =>
      if b.openUntil.isSome ∨ threshold ≤ b.failures + 1 then
        ⟨b.failures + 1, some (now + openFor), b.generation + 1⟩
      else { b with failures := b.failures + 1 }

theorem stale_result_ignored (t o now gen : Nat) (b : Breaker) (s : Signal) (h : gen ≠ b.generation) :
    afterProbe t o now gen b s = b := by simp [afterProbe, h]

theorem breaker_opens_at_threshold (t o now : Nat) (b : Breaker) (hc : b.openUntil = none) :
    (afterProbe t o now b.generation b .failure).openUntil.isSome = decide (t ≤ b.failures + 1) := by
  simp only [afterProbe, ne_eq, not_true_eq_false, ite_false, hc]
  by_cases h : t ≤ b.failures + 1 <;> simp [h]

theorem trial_failure_reopens (t o now u : Nat) (b : Breaker) (h : b.openUntil = some u) :
    (afterProbe t o now b.generation b .failure).openUntil = some (now + o) := by
  simp [afterProbe, h]

/-! ### Which rows may act (action_control/levels.rs:202-320) -/

inductive Mode | rules | recording | live | rows deriving DecidableEq
structure LevelRow where
  unreadable : Bool
  record : Option Mode
  hasActions : Bool
  entityOk : Bool
  factory : Bool
  enabled : Bool
  stale : Bool
  safetyOk : Bool
  inRollout : Bool

inductive Resolved | logged | byRules | live deriving DecidableEq
def resolveRow (r : LevelRow) : Resolved :=
  if r.unreadable then .logged else
  match r.record with
  | none | some .rows => .logged
  | some .rules => if r.factory then .logged else .byRules
  | some .recording => .logged
  | some .live =>
    if !r.hasActions || !r.entityOk || !r.enabled || r.stale || !r.safetyOk || !r.inRollout
    then .logged else .live

theorem live_requires (r : LevelRow) : resolveRow r = .live ↔
    r.unreadable = false ∧ r.record = some .live ∧ r.hasActions = true ∧ r.entityOk = true ∧
    r.enabled = true ∧ r.stale = false ∧ r.safetyOk = true ∧ r.inRollout = true := by
  unfold resolveRow
  split
  · simp_all
  · split <;> (try split) <;> simp_all <;> grind

/-! ### Skipping post labels that already last long enough (post_labels.rs:106-140) -/

inductive PostSpec
  | addLabels (labels : List Nat) (ttl : Option Nat) (hasPolicy : Bool)
  | otherSpec (id : Nat)

-- 121-125. `carried n` is `none` if absent and `some none` if held without expiry.
def lasts (carried : Nat → Option (Option Nat)) (now : Nat) (ttl : Option Nat) (n : Nat) : Bool :=
  match carried n, ttl with
  | none, _ => false
  | some none, _ => true
  | some (some _), none => false
  | some (some e), some t => now + t ≤ e

def dropCarried (carried : Nat → Option (Option Nat)) (now : Nat) (specs : List PostSpec) : List PostSpec :=
  (specs.map fun
    | .addLabels ls ttl false => .addLabels (ls.filter fun n => !lasts carried now ttl n) ttl false
    | s => s).filter fun
    | .addLabels ls _ _ => !ls.isEmpty
    | _ => true

theorem kept_unless_lasting (carried : Nat → Option (Option Nat)) (now : Nat) (specs : List PostSpec)
    (ls : List Nat) (ttl : Option Nat) (p : Bool) (n : Nat) (hs : .addLabels ls ttl p ∈ specs)
    (hn : n ∈ ls) (h : lasts carried now ttl n = false) :
    ∃ ls', n ∈ ls' ∧ .addLabels ls' ttl p ∈ dropCarried carried now specs := by
  cases p with
  | true =>
    refine ⟨ls, hn, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hs, rfl⟩, ?_⟩⟩
    simpa using List.ne_nil_of_mem hn
  | false =>
    have hm : n ∈ ls.filter fun n => !lasts carried now ttl n := by simp [hn, h]
    refine ⟨_, hm, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hs, rfl⟩, ?_⟩⟩
    simpa using List.ne_nil_of_mem hm

theorem other_specs_untouched (carried : Nat → Option (Option Nat)) (now : Nat) (specs : List PostSpec)
    (i : Nat) (h : .otherSpec i ∈ specs) : .otherSpec i ∈ dropCarried carried now specs :=
  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, h, rfl⟩, rfl⟩

-- A dropped label is already in place at least as long as the new one would have lasted.
theorem dropped_label_outlasts (carried : Nat → Option (Option Nat)) (now t n : Nat)
    (h : lasts carried now (some t) n = true) :
    carried n = some none ∨ ∃ e, carried n = some (some e) ∧ now + t ≤ e := by
  unfold lasts at h; split at h <;> simp_all

/-! ## bdsm: behavioural-model labels and the decision sink

`runtime/score_results_sink_focal.py:821-978`. Head 0 is FollowBot and head 3 is
ReplySpamBot (`runtime/heads.py`). -/

inductive SkipReason
  | ageUnknown | newUserFollow | loginPack | starterPack | dwellDropout deriving DecidableEq

structure SinkInput where
  total : Nat
  minActions : Nat
  tweetDominant : Bool            -- 839-841
  unfollowDominant : Bool         -- 843-849
  thresholds : List (Nat × Rat × Rat)
  score : Nat → Rat
  legit : Rat
  newUserHours : Nat
  age : Option Nat
  loginPack : Bool                -- 871-885, already windowed
  starterPack : Bool              -- 890-905, enforcing mode with a followed pack
  dwellDropout : Bool             -- 911-918, not a dry run
  replyTau : Rat
  officialReplyApp : Bool         -- 926-931

structure SinkDecision where
  head : Option Nat := none       -- `some h` means enforcement_met
  skip : Option SkipReason := none

def crosses (i : SinkInput) (t : Nat × Rat × Rat) : Bool := t.2.1 ≤ i.score t.1 && i.legit ≤ t.2.2

-- 851-858
def firstHead (i : SinkInput) : Option Nat :=
  if i.minActions ≤ i.total ∧ i.tweetDominant = false then
    (i.thresholds.find? fun t => crosses i t && !(t.1 == 0 && i.unfollowDominant)).map (·.1)
  else none

-- 860-918
def skipFor (i : SinkInput) (h : Nat) : Option SkipReason :=
  if 0 < i.newUserHours ∧ i.age = none then some .ageUnknown
  else if 0 < i.newUserHours ∧ h = 0 ∧ i.age.any (· < i.newUserHours) then some .newUserFollow
  else if h = 0 ∧ i.loginPack then some .loginPack
  else if h = 0 ∧ i.starterPack then some .starterPack
  else if i.dwellDropout then some .dwellDropout
  else none

def sink (i : SinkInput) : SinkDecision :=
  match firstHead i with
  | some h => match skipFor i h with
    | some s => { skip := some s }
    | none => { head := some h }
  | none =>
    -- 920-934
    if i.minActions ≤ i.total ∧ i.replyTau < i.score 3 ∧ i.officialReplyApp then { head := some 3 } else {}

-- Enforcement always needs the minimum number of actions.
theorem enforcement_needs_actions (i : SinkInput) (h : (sink i).head.isSome = true) :
    i.minActions ≤ i.total := by
  unfold sink at h
  split at h
  · rename_i hf; unfold firstHead at hf; split at hf
    · rename_i hc; exact hc.1
    · cases hf
  · split at h
    · rename_i hc; exact hc.1
    · simp at h

-- Enforced and skipped are mutually exclusive outcomes.
theorem enforced_or_skipped (i : SinkInput) : (sink i).head = none ∨ (sink i).skip = none := by
  unfold sink; split <;> split <;> simp

-- The reply branch runs after the age gate and does not consult it.
theorem reply_branch_ignores_age (i : SinkInput) (h : firstHead i = none) (a : Option Nat) (n : Nat) :
    sink { i with age := a, newUserHours := n } = sink i := by
  have : firstHead { i with age := a, newUserHours := n } = none := h
  simp only [sink, this, h]

-- 981-995, 1051-1066 and 1113-1127: each later lane requires every earlier one to have declined.
structure Lanes where
  cusp : Bool
  paused : Bool
  bounce : Bool
def lanes (d : SinkDecision) (enough dominant cusp paused emitted bounce : Bool) : Lanes :=
  let c := d.head.isNone && d.skip.isNone && enough && !dominant && cusp
  let p := d.head.isNone && !c && d.skip.isNone && enough && !dominant && paused
  { cusp := c, paused := p,
    bounce := d.head.isNone && !c && !(p && emitted) && d.skip.isNone && enough && bounce }

theorem lanes_exclusive (d : SinkDecision) (e t c p m b : Bool) :
    let l := lanes d e t c p m b
    (d.head.isSome = true → l.cusp = false ∧ l.paused = false ∧ l.bounce = false) ∧
    (l.cusp = true → l.paused = false ∧ l.bounce = false) := by
  simp only [lanes]
  constructor
  · intro h; cases hd : d.head <;> simp_all
  · intro h; simp only [h]; simp

-- sink_policy.yaml: the released operating points are redacted sentinels (9.99 and 999999).
-- With scores at most one, the released file enforces nothing. Production values are not public.
theorem released_policy_is_inert (i : SinkInput) (hs : ∀ h, i.score h ≤ 1)
    (ht : i.thresholds = [(0, 999/100, 999/100), (2, 999/100, 999/100), (5, 999/100, 999/100)])
    (hr : i.replyTau = 999/100) : (sink i).head = none ∧ (sink i).skip = none := by
  have key : ∀ h, ¬ ((999/100 : Rat) ≤ i.score h) := by
    intro h hc
    have := Rat.le_trans hc (hs h)
    exact absurd this (by decide +kernel)
  have hf : firstHead i = none := by
    simp only [firstHead, ht, crosses, List.find?, key, decide_false, Bool.false_and]
    split <;> rfl
  have hr' : ¬ (i.replyTau < i.score 3) := by
    rw [hr]; intro hc; exact key 3 (Rat.le_of_lt hc)
  simp [sink, hf, hr']

-- labels.py:8-24. `none` is a label string that names no head. Head 7 is LegitimateUser.
def labelVector (labels : List (Option Nat)) (h : Nat) : Bool :=
  if labels.isEmpty then h == 7 else labels.contains (some h)

theorem unlabelled_is_legitimate (h : Nat) : labelVector [] h = (h == 7) := by simp [labelVector]

-- A nonempty list of unknown names yields no positive head at all, not even LegitimateUser.
theorem unknown_labels_all_negative (n h : Nat) :
    labelVector (List.replicate (n + 1) none) h = false := by
  simp [labelVector, List.replicate_succ]

/-! ## agatha: training labels and score cutoffs -/

-- RateBasedLabels.scala:44-56, `s` the smoothing parameter.
def rate (s prior i f : Rat) : Rat := (i + s) / (i + f + s / prior)

theorem div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.lt_div_iff hb]

theorem le_div_iff {a b c : Rat} (hb : 0 < b) : c ≤ a / b ↔ c * b ≤ a := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.div_lt_iff hb]

theorem div_le_one {a b : Rat} (hb : 0 < b) (h : a ≤ b) : a / b ≤ 1 := by
  rw [div_le_iff hb]; grind

theorem prior_scale {s p : Rat} (hs : 0 ≤ s) (hp : 0 < p) (h1 : p ≤ 1) : s ≤ s / p := by
  rw [le_div_iff hp]
  have := Rat.mul_le_mul_of_nonneg_left h1 hs; grind

theorem rate_range (s p i f : Rat) (hs : 0 < s) (hp : 0 < p) (h1 : p ≤ 1) (hi : 0 ≤ i) (hf : 0 ≤ f) :
    0 < rate s p i f ∧ rate s p i f ≤ 1 := by
  have := prior_scale (Rat.le_of_lt hs) hp h1
  constructor
  · rw [rate, Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr (by grind))
  · exact div_le_one (by grind) (by grind)

-- With no interactions and no favourites the score is the population prior.
theorem rate_no_data (s p : Rat) (hs : 0 < s) (hp : 0 < p) : rate s p 0 0 = p := by
  simp only [rate]; grind

theorem div_le_div {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [div_le_iff hb]
  have : c / d * b = (c * b) / d := by grind
  rw [this, le_div_iff hd]; exact h

-- More interactions never lower the rate. More favourites never raise it.
theorem rate_monotone (s p i j f : Rat) (hs : 0 < s) (hp : 0 < p) (h1 : p ≤ 1) (hi : 0 ≤ i)
    (hij : i ≤ j) (hf : 0 ≤ f) : rate s p i f ≤ rate s p j f := by
  have hk := prior_scale (Rat.le_of_lt hs) hp h1
  apply div_le_div (by grind) (by grind)
  have := Rat.mul_nonneg (show 0 ≤ j - i by grind) (show 0 ≤ f + (s / p - s) by grind)
  grind

theorem rate_antitone (s p i f g : Rat) (hs : 0 < s) (hp : 0 < p) (h1 : p ≤ 1) (hi : 0 ≤ i)
    (hf : 0 ≤ f) (hfg : f ≤ g) : rate s p i g ≤ rate s p i f := by
  have hk := prior_scale (Rat.le_of_lt hs) hp h1
  apply div_le_div (by grind) (by grind)
  exact Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)

-- LabelUtil.scala:25-39
def capPair (cap p n : Rat) : Rat × Rat :=
  if cap < p + n then (p * cap / (p + n), n * cap / (p + n)) else (p, n)

theorem cap_bounds_total (cap p n : Rat) (hc : 0 ≤ cap) :
    (capPair cap p n).1 + (capPair cap p n).2 ≤ cap := by
  unfold capPair; split
  · rename_i h
    have hne : p + n ≠ 0 := by grind
    have : p * cap / (p + n) + n * cap / (p + n) = cap := by
      have h2 : p * cap / (p + n) + n * cap / (p + n) = cap * ((p + n) * (p + n)⁻¹) := by
        simp only [Rat.div_def]; grind
      rw [h2, Rat.mul_inv_cancel _ hne]; grind
    simp only [this]; exact Rat.le_refl
  · simp only; grind

-- LabelUtil.scala:46-61. Negatives are active users with no positive row.
def trainingRows (active positives : List Nat) : List (Nat × Nat) :=
  (active.filter fun u => !positives.contains u).map (·, 0) ++ positives.map (·, 1)

theorem training_classes_disjoint (active positives : List Nat) (u : Nat)
    (h : (u, 0) ∈ trainingRows active positives) : (u, 1) ∉ trainingRows active positives := by
  simp [trainingRows] at *; exact h.2

-- Positive rows keep the multiplicity of the input, which is not deduplicated here.
theorem positive_multiplicity (active positives : List Nat) (u : Nat) :
    (trainingRows active positives).countP (· == (u, 1)) = positives.countP (· == u) := by
  simp only [trainingRows, List.countP_append, List.countP_map]
  have : List.countP ((fun x => x == (u, 1)) ∘ fun x => (x, 0))
      (active.filter fun u => !positives.contains u) = 0 := by
    rw [List.countP_eq_zero]; intro a _; simp
  rw [this, Nat.zero_add]
  apply List.countP_congr; intro x _; simp

-- Math.scala:37-48. The correction never crosses the expectation or overshoots `p`.
def correction (p upper lower expect : Rat) : Rat :=
  if p > expect then max lower expect else min upper expect

theorem correction_between (p u l e : Rat) (hl : l ≤ p) (hu : p ≤ u) :
    (e < p → e ≤ correction p u l e ∧ correction p u l e ≤ p) ∧
    (p ≤ e → p ≤ correction p u l e ∧ correction p u l e ≤ e) := by
  unfold correction; constructor <;> intro h <;> split <;> grind

-- QuantileFeatureExport.scala:53-115 and 148-157, scores in millionths, rounded half up to
-- five decimals. A cutoff is a rounded score with at least `t` users at or above it.
def round5 (x : Nat) : Nat := (x + 5) / 10 * 10
def cutoff (t : Nat) (scores : List Nat) : Nat :=
  ((scores.map round5).filter fun r => decide (t ≤ (scores.filter fun s => r ≤ round5 s).length)).foldl max 0
def kept (t : Nat) (scores : List Nat) : List Nat := scores.filter fun s => cutoff t scores ≤ s

-- Ten equal users and a top-10% cutoff: one user is wanted and none is kept, because the
-- unrounded score is compared with a cutoff that was rounded up.
theorem rounding_can_empty_the_cutoff :
    cutoff 1 (List.replicate 10 123456) = 123460 ∧ kept 1 (List.replicate 10 123456) = [] := by
  decide +kernel

theorem foldl_max_mem (l : List Nat) (b : Nat) : l.foldl max b = b ∨ l.foldl max b ∈ l := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max b a) with h | h
    · rw [h]; omega
    · exact .inr (.inr h)

-- If rounding changes no score, at least `t` users are kept.
theorem exact_scores_reach_cutoff (t : Nat) (scores : List Nat) (hr : ∀ s ∈ scores, round5 s = s)
    (ht : t ≤ scores.length) : t ≤ (kept t scores).length := by
  unfold kept
  rcases foldl_max_mem ((scores.map round5).filter fun r =>
      decide (t ≤ (scores.filter fun s => r ≤ round5 s).length)) 0 with h | h
  · have hc : cutoff t scores = 0 := h
    rw [hc, List.filter_eq_self.mpr (by simp)]; exact ht
  · have hm : t ≤ (scores.filter fun s => cutoff t scores ≤ round5 s).length := by
      have := (List.mem_filter.mp h).2; exact of_decide_eq_true this
    rw [List.filter_congr (q := fun s => decide (cutoff t scores ≤ round5 s))
      (by intro s hs; rw [hr s hs])]
    exact hm

-- FeaturesToLabels.scala:32-41 and 109-114 (non-nested mode).
def intervals (prev : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | e :: es => (prev, e) :: intervals e es

-- For increasing cutoffs a rank falls in exactly one interval, or in none past the last cutoff.
theorem rank_hits_one_interval (rank : Nat) (es : List Nat) (prev : Nat)
    (hs : (prev :: es).Pairwise (· ≤ ·)) (hp : prev < rank) :
    (intervals prev es).countP (fun i => i.1 < rank && rank ≤ i.2) = if es.any (rank ≤ ·) then 1 else 0 := by
  induction es generalizing prev with
  | nil => simp [intervals]
  | cons e es ih =>
    have hs' := (List.pairwise_cons.mp hs).2
    simp only [intervals, List.countP_cons, List.any_cons]
    by_cases hr : rank ≤ e
    · have hz : (intervals e es).countP (fun i => i.1 < rank && rank ≤ i.2) = 0 := by
        have : ∀ (l : List Nat) (p : Nat), rank ≤ p → (p :: l).Pairwise (· ≤ ·) →
            (intervals p l).countP (fun i => i.1 < rank && rank ≤ i.2) = 0 := by
          intro l; induction l with
          | nil => simp [intervals]
          | cons a l ihl =>
            intro p hp' hpl
            have h1 := (List.pairwise_cons.mp hpl).1 a (by simp)
            simp only [intervals, List.countP_cons, ihl a (by omega) (List.pairwise_cons.mp hpl).2]
            simp; omega
        exact this es e hr hs'
      simp [hz, hp, hr]
    · simp [ih e hs' (by omega), hr]

/-! ## adult-content: calibration intervals (calibration.py:38-58) -/

def interval (score : Rat) (ts : List Rat) : Option (List Rat × List Rat) :=
  let below := ts.filter (· < score)
  let above := ts.filter (score < ·)
  if below.isEmpty || above.isEmpty then none else some (below, above)

-- `max` or `min` of an empty sequence raises in Python, so a score needs a threshold on each side.
theorem interval_needs_both_sides (score : Rat) (ts : List Rat) :
    (interval score ts).isSome = true ↔ (∃ t ∈ ts, t < score) ∧ ∃ t ∈ ts, score < t := by
  simp only [interval]
  split
  · rename_i h; simp at h ⊢; intro a ha hl b hb
    rcases h with h | h
    · exact absurd hl (by have := h a ha; grind)
    · have := h b hb; grind
  · rename_i h; simp at h ⊢; exact h

-- The thresholds span [0, 1], so exact scores of zero and one have no interval.
theorem endpoint_scores_have_no_interval (ts : List Rat) (h : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1) :
    interval 0 ts = none ∧ interval 1 ts = none := by
  constructor
  · rw [← Option.not_isSome_iff_eq_none, interval_needs_both_sides]
    rintro ⟨⟨t, ht, hl⟩, _⟩; have := (h t ht).1; grind
  · rw [← Option.not_isSome_iff_eq_none, interval_needs_both_sides]
    rintro ⟨_, ⟨t, ht, hl⟩⟩; have := (h t ht).2; grind

-- 29-31: precision, recall and false-positive rate share this form.
def ratioOrOne (a b : Nat) : Rat := if a + b = 0 then 1 else (a : Rat) / ((a + b : Nat) : Rat)
theorem metric_range (a b : Nat) : 0 ≤ ratioOrOne a b ∧ ratioOrOne a b ≤ 1 := by
  unfold ratioOrOne; split
  · decide +kernel
  · constructor
    · exact div_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    · exact div_le_one (by exact_mod_cast (by omega : 0 < a + b)) (by exact_mod_cast (by omega : a ≤ a + b))

/-! ## takedowns (RedactUnenforcedTakedownsFilter.scala:26-81) -/

inductive Code | xx | xy | country (c : Nat) deriving DecidableEq
inductive Takedown | unspecified (c : Code) | legal (c : Code) | bystander (c : Code) | dmca | other
def unenforced : Takedown → Bool
  | .unspecified c | .legal c => c == .xy
  | .bystander c => c == .xx || c == .xy
  | .dmca => true
  | .other => false
def redact (ts : List Takedown) : List Takedown := ts.filter fun t => !unenforced t

theorem redact_idempotent (ts : List Takedown) : redact (redact ts) = redact ts := by simp [redact]

-- A country-specific legal takedown always stays visible to readers of the record.
theorem country_takedown_kept (ts : List Takedown) (c : Nat) (h : .legal (.country c) ∈ ts) :
    .legal (.country c) ∈ redact ts := List.mem_filter.mpr ⟨h, rfl⟩

/-! ## under-the-hood: account reports -/

-- TakedownReplay.scala:26-36 for one reason and one timestamp. `sortBy(_.withheld)` applies
-- releases before withholds. `snapshot` is whether a full state in the batch lists the reason.
def replay (prev : Bool) (snapshot : Option Bool) (deltas : List Bool) : Bool :=
  (deltas.filter (!·) ++ deltas.filter (·)).foldl (fun _ d => d) (snapshot.getD prev)

theorem foldl_last_const (l : List Bool) (b c : Bool) (h : ∀ x ∈ l, x = c) :
    l.foldl (fun _ d => d) b = if l.isEmpty then b else c := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih a fun x hx => h x (by simp [hx]), h a (by simp)]; simp

-- Withholding wins a tie, whatever order the simultaneous events arrive in.
theorem withhold_wins_ties (prev : Bool) (s : Option Bool) (ds : List Bool) :
    replay prev s ds = (ds.contains true || (!ds.contains false && s.getD prev)) := by
  unfold replay
  rw [List.foldl_append,
    foldl_last_const (ds.filter (!·)) _ false (by intro x hx; simpa using (List.mem_filter.mp hx).2),
    foldl_last_const (ds.filter (·)) _ true (by intro x hx; simpa using (List.mem_filter.mp hx).2)]
  have e1 : (ds.filter (!·)).isEmpty = !ds.contains false := by
    induction ds with
    | nil => rfl
    | cons a l ih => cases a <;> simp_all
  have e2 : (ds.filter (·)).isEmpty = !ds.contains true := by
    clear e1
    induction ds with
    | nil => rfl
    | cons a l ih => cases a <;> simp_all
  rw [e1, e2]
  cases ds.contains true <;> cases ds.contains false <;> simp

-- underTheHoodReport.User.strato:340-367
structure PostIds where
  ids : Option (List Nat)
  hidden : Bool := false
def shownPostIds (enabled : Bool) (maxPer atMost sharePct : Nat) (ids : List Nat) (carried posts : Nat)
    (takedown : Bool) : PostIds :=
  if !enabled then ⟨none, false⟩
  else if takedown || carried ≤ atMost then ⟨some (ids.take maxPer), false⟩
  else if sharePct * posts < carried * 100 then ⟨some [], true⟩
  else ⟨some (ids.take maxPer), false⟩

theorem post_ids_bounded (e : Bool) (m a s : Nat) (ids : List Nat) (c p : Nat) (t : Bool)
    (l : List Nat) (h : (shownPostIds e m a s ids c p t).ids = some l) :
    l.length ≤ m ∧ ∀ x ∈ l, x ∈ ids := by
  have ht : (ids.take m).length ≤ m ∧ ∀ x ∈ ids.take m, x ∈ ids :=
    ⟨by simp; omega, fun x hx => List.mem_of_mem_take hx⟩
  unfold shownPostIds at h
  split at h
  · cases h
  · split at h
    · cases h; exact ht
    · split at h
      · cases h; simp
      · cases h; exact ht

-- Takedown posts are never withheld from the account's own report by the share rule.
theorem takedown_ids_never_hidden (e : Bool) (m a s : Nat) (ids : List Nat) (c p : Nat) :
    (shownPostIds e m a s ids c p true).hidden = false := by
  unfold shownPostIds; cases e <;> simp

-- 252-264, exact division in place of doubles. The display is truncated, not rounded.
def hundredths (n d : Nat) : Nat := if d = 0 then 0 else n * 10000 / d
theorem percentage_understates (n d : Nat) : hundredths n d * d ≤ n * 10000 := by
  unfold hundredths; split
  · omega
  · exact Nat.div_mul_le_self ..
theorem small_share_shows_zero : hundredths 1 20000 = 0 ∧ hundredths 1 10000 = 1 := by decide

-- 147-155
def monthBefore (b : Nat) : Nat := if b % 100 = 1 then (b / 100 - 1) * 100 + 12 else b / 100 * 100 + (b % 100 - 1)
theorem month_before_valid (y m : Nat) (hy : 0 < y) (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    let b := monthBefore (y * 100 + m)
    b < y * 100 + m ∧ 1 ≤ b % 100 ∧ b % 100 ≤ 12 := by
  simp only [monthBefore]; split <;> omega

-- UnderTheHoodCommon.scala:16
def createdMs (id : Nat) : Nat := id / 2 ^ 22 + 1288834974657
theorem newer_id_not_earlier (a b : Nat) (h : a ≤ b) : createdMs a ≤ createdMs b := by
  unfold createdMs; have := Nat.div_le_div_right (c := 2 ^ 22) h; omega

/-! ## botmaker: rule evaluation -/

-- Disjunction.java: left to right, stopping at the first true or failing operand.
def disjunction : List Eval → Eval
  | [] => .no
  | .no :: xs => disjunction xs
  | x :: _ => x

theorem disjunction_append (a b : List Eval) :
    disjunction (a ++ b) = if disjunction a = .no then disjunction b else disjunction a := by
  induction a with
  | nil => simp [disjunction]
  | cons x a ih => cases x with
    | no => simp only [List.cons_append, disjunction]; exact ih
    | _ => simp [disjunction]

-- BatchedOr.java: start up to 20 operands at once, then read the results in order.
def batchedOr (xs : List Eval) : Eval :=
  if _h : xs.length ≤ 20 then disjunction xs else
  match disjunction (xs.take 20) with
  | .no => batchedOr (xs.drop 20)
  | r => r
termination_by xs.length
decreasing_by simp; omega

-- Batching changes how many operands start, not the answer, for uncancelled evaluations.
theorem batchedOr_eq (xs : List Eval) : batchedOr xs = disjunction xs := by
  fun_induction batchedOr xs with
  | case1 xs h => rfl
  | case2 xs h hn ih =>
    rw [ih]; conv => rhs; rw [← List.take_append_drop 20 xs, disjunction_append]
    simp [hn]
  | case3 xs h hr =>
    conv => rhs; rw [← List.take_append_drop 20 xs, disjunction_append]
    rw [ite_eq_right hr]

-- RuleEvaluator.scala:94-214. `ignorable` is the exception classifier's answer.
inductive RuleResult | violated | unviolated | aborted | abortedIgnored | failed | failedIgnored
  deriving DecidableEq
structure RuleRun where
  result : RuleResult
  actionStarted : Bool

def runRule (condition : Eval) (actionOk conditionIgnorable actionIgnorable : Bool) : RuleRun :=
  match condition with
  | .no => ⟨.unviolated, false⟩
  | .bad => ⟨if conditionIgnorable then .abortedIgnored else .aborted, false⟩
  | .yes => ⟨if actionOk then .violated else if actionIgnorable then .failedIgnored else .failed, true⟩

-- A failing condition never starts the action.
theorem action_needs_true_condition (c : Eval) (o i j : Bool) :
    (runRule c o i j).actionStarted = true ↔ c = .yes := by cases c <;> simp [runRule]

/-! ## botmaker-rules/scarecrow -/

-- derived-feature/IsHighPageRankUser.df. `score` is the user-cred-v2 score.
def highPageRank (score : Option Rat) (predicted : Bool) (followers : Nat) : Bool :=
  if score.isSome || predicted then decide (54 ≤ score.getD (-1)) || predicted
  else decide (25000 < followers)

-- The follower count matters only when no reputation signal exists.
theorem followers_only_as_fallback (s : Rat) (p : Bool) (a b : Nat) :
    highPageRank (some s) p a = highPageRank (some s) p b := by simp [highPageRank]

theorem reputation_threshold (s : Rat) (f : Nat) :
    highPageRank (some s) false f = true ↔ 54 ≤ s := by simp [highPageRank]

-- bot/ProductionAgatha__FilterOutOrganicNotifications.bot. Missing scores default to -1.
def agathaFires (suspended allReports reports : Option Rat) (exempt : Bool) : Bool :=
  (decide (99/100 < suspended.getD (-1)) || decide (999/1000 < allReports.getD (-1)) ||
    decide (999/1000 < reports.getD (-1))) && !exempt
theorem missing_scores_do_not_fire (e : Bool) : agathaFires none none none e = false := by
  cases e <;> decide +kernel
theorem exempt_never_fires (a b c : Option Rat) : agathaFires a b c true = false := by
  simp [agathaFires]

-- bot/tweet_rtf_or_unrtf_on_bad_verdict.bot, per short link.
structure Verdict where
  bad : Bool
  good : Bool
  allowlisted : Bool
def putsSpam (v : Verdict) : Bool := v.bad && !v.allowlisted && !v.good
def clearsSpam (v : Verdict) : Bool := !v.bad
theorem put_and_clear_exclusive (v : Verdict) : ¬ (putsSpam v = true ∧ clearsSpam v = true) := by
  simp [putsSpam, clearsSpam]; intro h; simp [h]
-- A mixed verdict changes nothing in either direction.
theorem mixed_verdict_inert (v : Verdict) (hb : v.bad = true) (hg : v.good = true ∨ v.allowlisted = true) :
    putsSpam v = false ∧ clearsSpam v = false := by
  rcases hg with h | h <;> simp [putsSpam, clearsSpam, hb, h]

-- derived-feature/ApplyNsfwUserLabelOrCreateReport.df
structure NsfwUser where
  recentRemoval : Bool
  highPageRank : Bool
  lowConsumerScore : Bool
  grey : Bool
  gold : Bool
  skipList : Bool
  nsfwAdmin : Bool
inductive NsfwOutcome | withheld | label7d | label3d | nothing deriving DecidableEq
def nsfwUserOutcome (u : NsfwUser) : NsfwOutcome :=
  if u.recentRemoval || (u.highPageRank && u.lowConsumerScore) || u.grey || u.skipList || u.gold then .withheld
  else if !u.highPageRank && !u.skipList && !u.grey then .label7d
  else if !u.nsfwAdmin then .label3d
  else .nothing

-- Recently cleared, grey-badge, gold-badge and skip-listed accounts are never labelled directly.
-- Some of them are sent to human review instead, at most once a week.
theorem protected_accounts_not_labelled (u : NsfwUser)
    (h : u.recentRemoval = true ∨ u.grey = true ∨ u.gold = true ∨ u.skipList = true) :
    nsfwUserOutcome u = .withheld := by
  rcases h with h | h | h | h <;> simp [nsfwUserOutcome, h]

-- The three-day label is reached by high-reputation accounts only.
theorem short_label_iff (u : NsfwUser) : nsfwUserOutcome u = .label3d ↔
    u.recentRemoval = false ∧ u.lowConsumerScore = false ∧ u.grey = false ∧ u.gold = false ∧
    u.skipList = false ∧ u.highPageRank = true ∧ u.nsfwAdmin = false := by
  obtain ⟨a, b, c, d, e, f, g⟩ := u
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

-- derived-feature/SubLongList.df with Range.java's exclusive end.
def subList (items : List Nat) (start stop : Int) : List Nat :=
  let s := if start < 0 ∨ stop < start ∨ (items.length : Int) < start then 0 else start.toNat
  let e := if stop < 0 ∨ (items.length : Int) < stop then items.length else stop.toNat
  (items.take e).drop s

-- bot/NSFW_Card_Image_URL_to_Tweet_Verdict.bot caps one event at 5,000 posts.
theorem card_rule_capped (items : List Nat) :
    subList items 0 5000 = items.take 5000 ∧ (subList items 0 5000).length ≤ 5000 := by
  have : subList items 0 5000 = items.take 5000 := by
    unfold subList
    simp only [show ¬((0:Int) < 0 ∨ (5000:Int) < 0 ∨ (items.length : Int) < 0) by omega, ite_false]
    split
    · rename_i h
      simp only [Int.toNat_zero, List.drop_zero, List.take_length]
      rw [List.take_of_length_le (by omega)]
    · simp
  rw [this]; exact ⟨rfl, by simp; omega⟩

/-! ## grox: reply classification and post-processing -/

-- reply_spam/task_filter.py. `split` is GROK_GEMMA_FOLLOWER_SPLIT.
structure ReplyFacts where
  parentFollowers : Nat
  rootFollowers : Nat
  basics : Bool          -- a reply with known author, parent and root, not to oneself
  assistant : Bool       -- written by one of the two assistant accounts
def smallThread (split : Nat) (r : ReplyFacts) : Bool :=
  r.basics && !r.assistant && !(split < r.parentFollowers || split < r.rootFollowers)
def rankedThread (split : Nat) (r : ReplyFacts) : Bool :=
  r.basics && !(r.parentFollowers ≤ split && r.rootFollowers ≤ split)

-- The two scoring paths never overlap and together cover every ordinary reply.
theorem reply_paths_partition (split : Nat) (r : ReplyFacts) (hb : r.basics = true)
    (ha : r.assistant = false) : smallThread split r = !rankedThread split r := by
  simp only [smallThread, rankedThread, hb, ha]
  rw [Bool.eq_iff_iff]; simp

-- reply_spam/classifier_coordinated_spam.py. The last post is the reply being evaluated.
structure Post where
  id : Nat
  author : Option Nat

-- 154-171. A raw value is an optional integer index and its text as an id.
def resolveIds (posts : List Post) (raw : List (Option Nat × Nat)) : List Nat :=
  raw.foldl (fun out r =>
    let add (i : Nat) := if out.contains i then out else out ++ [i]
    match r.1.bind fun n => if 0 < n then posts[n]? else none with
    | some p => add p.id
    | none => if (posts.drop 1).any (·.id == r.2) then add r.2 else out) []

theorem resolved_ids_are_replies (posts : List Post) (raw : List (Option Nat × Nat)) :
    (resolveIds posts raw).Nodup ∧ ∀ i ∈ resolveIds posts raw, i ∈ (posts.drop 1).map Post.id := by
  unfold resolveIds
  suffices h : ∀ (raw : List (Option Nat × Nat)) (out : List Nat),
      (out.Nodup ∧ ∀ i ∈ out, i ∈ (posts.drop 1).map Post.id) →
      let r := raw.foldl (fun out r =>
        let add (i : Nat) := if out.contains i then out else out ++ [i]
        match r.1.bind fun n => if 0 < n then posts[n]? else none with
        | some p => add p.id
        | none => if (posts.drop 1).any (·.id == r.2) then add r.2 else out) out
      r.Nodup ∧ ∀ i ∈ r, i ∈ (posts.drop 1).map Post.id from h raw [] (by simp)
  have hadd : ∀ (out : List Nat) (i : Nat), i ∈ (posts.drop 1).map Post.id →
      (out.Nodup ∧ ∀ i ∈ out, i ∈ (posts.drop 1).map Post.id) →
      ((if out.contains i then out else out ++ [i]).Nodup ∧
        ∀ j ∈ (if out.contains i then out else out ++ [i]), j ∈ (posts.drop 1).map Post.id) := by
    intro out i hi ho
    split
    · exact ho
    · rename_i hc
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append]; refine ⟨ho.1, by simp, ?_⟩
        intro a ha b hb; simp at hb hc; subst hb; intro h; subst h; exact hc ha
      · intro j hj; simp only [List.mem_append, List.mem_singleton] at hj
        rcases hj with hj | rfl
        · exact ho.2 j hj
        · exact hi
  intro raw
  induction raw with
  | nil => intro out ho; exact ho
  | cons r raw ih =>
    intro out ho
    simp only [List.foldl_cons]
    apply ih
    split
    · rename_i p hp
      apply hadd _ _ _ ho
      cases hr : r.1 with
      | none => simp [hr] at hp
      | some n =>
        simp only [hr, Option.bind_some] at hp
        split at hp
        · rename_i hn
          refine List.mem_map.mpr ⟨p, List.mem_iff_getElem?.mpr ⟨n - 1, ?_⟩, rfl⟩
          rw [List.getElem?_drop, show 1 + (n - 1) = n by omega]; exact hp
        · cases hp
    · split
      · rename_i ha
        apply hadd _ _ _ ho
        obtain ⟨q, hq, he⟩ := List.any_eq_true.mp ha
        exact List.mem_map.mpr ⟨q, hq, by simpa using he⟩
      · exact ho

-- 86-93: authors the root author has already answered.
def engaged (root : Nat) : List Post → List Nat
  | a :: b :: rest => (if b.author = some root then
      (match a.author with | some u => if u = root then [] else [u] | none => []) else []) ++
      engaged root (b :: rest)
  | _ => []

-- The checks at 43-101, in the order the classifier applies them (35-37).
def coordinated (root : Option Nat) (posts : List Post) (reply : Post) (flagged : List Nat) : List Nat :=
  let a := if flagged.contains reply.id then flagged else []
  let b := match root, reply.author with
    | some r, some u => if (engaged r posts).contains u then [] else a
    | _, _ => a
  if b.length = 1 then [] else b

-- A surviving detection includes the evaluated reply and at least one more post, and its author
-- had not been answered by the root author.
theorem coordinated_sound (root : Option Nat) (posts : List Post) (reply : Post) (flagged : List Nat)
    (h : coordinated root posts reply flagged ≠ []) :
    coordinated root posts reply flagged = flagged ∧ reply.id ∈ flagged ∧ 2 ≤ flagged.length ∧
    ∀ r u, root = some r → reply.author = some u → u ∉ engaged r posts := by
  have key : ∀ b : List Nat, (if b.length = 1 then [] else b) ≠ ([] : List Nat) →
      (if b.length = 1 then [] else b) = b ∧ 2 ≤ b.length := by
    intro b hb; split at hb
    · exact absurd rfl hb
    · rename_i h1; rw [ite_eq_right h1]
      exact ⟨rfl, by have := List.length_pos_iff.mpr hb; omega⟩
  unfold coordinated at h ⊢
  by_cases hm : reply.id ∈ flagged
  · have hc : flagged.contains reply.id = true := by simpa using hm
    simp only [hc, ite_true] at h ⊢
    cases root with
    | none => simp only at h ⊢; have := key _ h; simp_all
    | some r => cases hu : reply.author with
      | none => simp only [hu] at h ⊢; have := key _ h; simp_all
      | some u =>
        simp only [hu] at h ⊢
        by_cases he : (engaged r posts).contains u = true
        · rw [ite_eq_left he] at h; simp at h
        · rw [ite_eq_right he] at h ⊢
          have := key _ h
          refine ⟨this.1, hm, this.2, ?_⟩
          intro r' u' hr hu'; cases hr; cases hu'; simpa using he
  · have hc : flagged.contains reply.id = false := by simpa using hm
    simp only [hc, Bool.false_eq_true, ite_false] at h
    cases root <;> cases hu : reply.author <;> simp [hu] at h

-- reply_spam/task_write.py:114-164. Returns the stored score and whether the label call is made.
def writeScore (stored : Option Rat) (new : Rat) : Option Rat × Bool :=
  match stored with
  | some old => if old ≤ new then (some old, false) else (some new, new = 0)
  | none => (some new, new = 0)

-- A stored reply score can only go down on this path.
theorem score_never_rises (old new : Rat) : ∃ s, (writeScore (some old) new).1 = some s ∧ s ≤ old := by
  simp only [writeScore]; split
  · exact ⟨old, rfl, Rat.le_refl⟩
  · exact ⟨new, rfl, by grind⟩

-- Scores are 0 to 3, so once zero is stored this path neither rewrites nor relabels.
theorem zero_is_final (new : Rat) (h : 0 ≤ new) : writeScore (some 0) new = (some 0, false) := by
  simp [writeScore, h]

-- ptos/task_safety_ptos_adult_content_cross_validation.py
inductive Judge | hard | soft | failed deriving DecidableEq
structure Signals where
  safemodel : Bool
  ptosHard : Bool
def crossValidate (special annotated : Bool) (j : Judge) (s : Signals) : Signals :=
  if s.safemodel = s.ptosHard then s
  else match j with
    | .hard => s
    | .soft => if annotated then ⟨false, false⟩ else s
    | .failed => if special && annotated then ⟨false, false⟩ else s

-- Cross validation can clear a positive signal but never create one.
theorem cross_validation_only_clears (sp an : Bool) (j : Judge) (s : Signals) :
    ((crossValidate sp an j s).safemodel = true → s.safemodel = true) ∧
    ((crossValidate sp an j s).ptosHard = true → s.ptosHard = true) := by
  unfold crossValidate; split
  · simp
  · cases j <;> cases sp <;> cases an <;> simp

-- core/plans/plan.py:86-108, tasks in dependency order.
structure PlanTask where
  id : Nat
  deps : List Nat
  skips : Bool
def ranTasks (blocked : List Nat) : List PlanTask → List Nat
  | [] => []
  | t :: ts => if t.deps.any blocked.contains then ranTasks (t.id :: blocked) ts
    else t.id :: ranTasks (if t.skips then t.id :: blocked else blocked) ts

-- Anything downstream of a skipped task stays unexecuted.
theorem blocked_never_runs (ts : List PlanTask) (blocked : List Nat) (hn : (ts.map PlanTask.id).Nodup)
    (t : PlanTask) (ht : t ∈ ts) (d : Nat) (hd : d ∈ t.deps) (hb : d ∈ blocked) :
    t.id ∉ ranTasks blocked ts := by
  have sub : ∀ (ts : List PlanTask) (b : List Nat), ∀ i ∈ ranTasks b ts, i ∈ ts.map PlanTask.id := by
    intro ts; induction ts with
    | nil => simp [ranTasks]
    | cons a ts ih =>
      intro b i hi; simp only [ranTasks] at hi
      split at hi
      · exact List.mem_cons_of_mem _ (ih _ i hi)
      · rcases List.mem_cons.mp hi with rfl | hi
        · simp
        · exact List.mem_cons_of_mem _ (ih _ i hi)
  induction ts generalizing blocked with
  | nil => simp at ht
  | cons a ts ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ht with rfl | ht'
    · have : t.deps.any blocked.contains = true := List.any_eq_true.mpr ⟨d, hd, by simpa using hb⟩
      simp only [ranTasks, this, ite_true]
      exact fun hc => hn.1 (sub _ _ _ hc)
    · have hne : a.id ≠ t.id := fun e => hn.1 (e ▸ List.mem_map.mpr ⟨t, ht', rfl⟩)
      simp only [ranTasks]; split
      · exact ih _ hn.2 ht' (by simp [hb])
      · intro hc; rcases List.mem_cons.mp hc with h | h
        · exact hne h.symm
        · refine ih _ hn.2 ht' ?_ h; split <;> simp [hb]

-- mm_emb/adaptive_min_fav.py:54-63. `scaled` is the truncated proportional update.
def adaptStep (floor cap old scaled : Int) (up : Bool) : Int :=
  max floor (min cap (if up then max scaled (old + 1) else min scaled (old - 1)))
theorem adaptive_bounds (floor cap old scaled : Int) (up : Bool) (h : floor ≤ cap) :
    floor ≤ adaptStep floor cap old scaled up ∧ adaptStep floor cap old scaled up ≤ cap := by
  unfold adaptStep; cases up <;> simp <;> omega
-- Every correction moves at least one step in the right direction unless a limit stops it.
theorem adaptive_moves (floor cap old scaled : Int) (h : floor ≤ old) (h2 : old ≤ cap) :
    (adaptStep floor cap old scaled true = cap ∨ old < adaptStep floor cap old scaled true) ∧
    (adaptStep floor cap old scaled false = floor ∨ adaptStep floor cap old scaled false < old) := by
  unfold adaptStep; simp; omega

-- libs/circuit_breaker/circuit_breaker.py:110-171. `limit` is half_open_max_calls and the
-- failure threshold is `num/den`.
inductive Circuit | closed | opened | halfOpen deriving DecidableEq
structure Trial where
  state : Circuit
  admitted : Nat
  completed : Nat
  successes : Nat
  deriving DecidableEq

def admit (limit : Nat) (t : Trial) : Option Trial :=
  match t.state with
  | .closed => some t
  | .opened => none
  | .halfOpen => if limit ≤ t.admitted then none else some { t with admitted := t.admitted + 1 }

def record (limit num den : Nat) (ok : Bool) (t : Trial) : Trial :=
  if t.state ≠ .halfOpen then t else
  let c := t.completed + 1
  let s := t.successes + (if ok then 1 else 0)
  if c < limit then { t with completed := c, successes := s }
  else if (c - s) * den < num * c then ⟨.closed, t.admitted, c, s⟩ else ⟨.opened, 0, 0, 0⟩

theorem trial_calls_bounded (limit : Nat) (t u : Trial) (hs : t.state = .halfOpen)
    (h : admit limit t = some u) : u.admitted ≤ limit := by
  simp only [admit, hs] at h; split at h
  · cases h
  · cases h; simp; omega

-- Completions are not tied to admitted trial calls. Calls that started before the breaker opened
-- can finish during the trial and decide it (defaults: limit 10, threshold 1/2).
theorem late_completions_decide_trial :
    ((List.replicate 10 true).foldl (fun t ok => record 10 1 2 ok t) ⟨.halfOpen, 1, 0, 0⟩).state = .closed ∧
    ((List.replicate 10 false).foldl (fun t ok => record 10 1 2 ok t) ⟨.halfOpen, 1, 0, 0⟩).state = .opened := by
  decide

/-! ## media-model-proxy: category translation (ModelDescriptor.scala:29-46) -/

inductive Media
  | tweetImage | tweetVideo | tweetGif | avatarImage | bannerImage | periscopeVideo
  | otherImage | otherVideo | otherGif | unknown deriving DecidableEq
def translate (supported : List Media) (m : Media) : Option Media :=
  if supported.contains m then some m else match m with
  | .tweetGif | .otherGif => some .tweetGif
  | .tweetVideo | .periscopeVideo | .otherVideo => some .tweetVideo
  | .tweetImage | .avatarImage | .bannerImage | .otherImage => some .tweetImage
  | .unknown => none
def nsfwCategories : List Media := [.tweetImage, .tweetVideo, .periscopeVideo, .tweetGif]
def violenceCategories : List Media := [.avatarImage, .bannerImage, .tweetImage, .tweetVideo, .tweetGif]

-- Both media classifiers only ever see a category they declare.
theorem translated_is_supported (m n : Media) :
    (translate nsfwCategories m = some n → n ∈ nsfwCategories) ∧
    (translate violenceCategories m = some n → n ∈ violenceCategories) := by
  cases m <;> cases n <;> decide

-- Profile images reach the NSFW model as post images and the violence model as themselves.
theorem profile_image_translation :
    translate nsfwCategories .avatarImage = some .tweetImage ∧
    translate violenceCategories .avatarImage = some .avatarImage := by decide

/-! ## simclusters: sparse embeddings and sketches -/

abbrev Sparse := List (Nat × Rat)
def Sorted (l : Sparse) : Prop := l.Pairwise (·.1 < ·.1)
def coord (l : Sparse) (c : Nat) : Rat := (l.map fun e => if e.1 = c then e.2 else 0).sum

-- CosineSimilarityUtil.scala:137-161
def dotMerge : Sparse → Sparse → Rat
  | [], _ | _, [] => 0
  | (a, x) :: as, (b, y) :: bs =>
    if a = b then x * y + dotMerge as bs
    else if a > b then dotMerge ((a, x) :: as) bs
    else dotMerge as ((b, y) :: bs)
termination_by a b => a.length + b.length

theorem dotMerge_comm (a b : Sparse) : dotMerge a b = dotMerge b a := by
  fun_induction dotMerge a b with
  | case1 b => cases b <;> simp [dotMerge]
  | case2 a h => cases a <;> simp [dotMerge]
  | case3 x as b y bs ih => rw [dotMerge, ih]; simp; grind
  | case4 a x as b y bs h1 h2 ih =>
    rw [ih]; conv => rhs; rw [dotMerge]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | case5 a x as b y bs h1 h2 ih =>
    rw [ih]; conv => rhs; rw [dotMerge]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem coord_absent (l : Sparse) (c : Nat) (h : ∀ e ∈ l, e.1 ≠ c) : coord l c = 0 := by
  unfold coord
  rw [sum_congr _ (fun _ => 0) l (by intro e he; simp [h e he])]; exact sum_zero l

theorem coord_cons (e : Nat × Rat) (l : Sparse) (c : Nat) :
    coord (e :: l) c = (if e.1 = c then e.2 else 0) + coord l c := by simp [coord]

-- On embeddings sorted by cluster the merge computes the sparse dot product.
theorem dotMerge_correct (a b : Sparse) (ha : Sorted a) (hb : Sorted b) :
    dotMerge a b = (a.map fun e => e.2 * coord b e.1).sum := by
  fun_induction dotMerge a b with
  | case1 b => simp
  | case2 a h =>
    rw [sum_congr _ (fun _ => 0) a (by intro e _; simp [coord])]; exact (sum_zero a).symm
  | case3 x as b y bs ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    rw [ih ha'.2 hb'.2, List.map_cons, List.sum_cons, coord_cons,
      coord_absent bs b (fun e he => by have := hb'.1 e he; simp at this; omega),
      sum_congr (fun e => e.2 * coord ((b, y) :: bs) e.1) (fun e => e.2 * coord bs e.1) as
        (by intro e he; have := ha'.1 e he; simp at this
            rw [coord_cons, ite_eq_right (by simp; omega)]; grind)]
    simp; grind
  | case4 a x as b y bs h1 h2 ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    rw [ih ha hb'.2]
    apply sum_congr; intro e he
    have : a ≤ e.1 := by
      rcases List.mem_cons.mp he with rfl | he
      · exact Nat.le_refl _
      · have := ha'.1 e he; simp at this; omega
    rw [coord_cons, ite_eq_right (by simp; omega)]; grind
  | case5 a x as b y bs h1 h2 ih =>
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    rw [ih ha'.2 hb, List.map_cons, List.sum_cons,
      coord_absent ((b, y) :: bs) a (by
        intro e he; rcases List.mem_cons.mp he with rfl | he
        · simp; omega
        · have := hb'.1 e he; simp at this; omega)]
    grind

-- SimClustersEmbedding.scala:88-114
def sumMerge : Sparse → Sparse → Sparse
  | [], b => b
  | a, [] => a
  | (a, x) :: as, (b, y) :: bs =>
    if a = b then (a, x + y) :: sumMerge as bs
    else if a > b then (b, y) :: sumMerge ((a, x) :: as) bs
    else (a, x) :: sumMerge as ((b, y) :: bs)
termination_by a b => a.length + b.length

theorem sumMerge_correct (a b : Sparse) (c : Nat) :
    coord (sumMerge a b) c = coord a c + coord b c := by
  fun_induction sumMerge a b with
  | case1 b => simp [coord]; grind
  | case2 a h => simp [coord]; grind
  | case3 x as b y bs ih => simp only [coord_cons, ih]; split <;> grind
  | case4 a x as b y bs h1 h2 ih => simp only [coord_cons] at ih ⊢; rw [ih]; grind
  | case5 a x as b y bs h1 h2 ih => simp only [coord_cons] at ih ⊢; rw [ih]; grind

-- 180-223, numerator and denominator of the weighted Jaccard score.
def fuzzy : Sparse → Sparse → Rat × Rat
  | [], b => (0, (b.map (·.2)).sum)
  | a, [] => (0, (a.map (·.2)).sum)
  | (a, x) :: as, (b, y) :: bs =>
    if a = b then let r := fuzzy as bs; (min x y + r.1, max x y + r.2)
    else if a > b then let r := fuzzy ((a, x) :: as) bs; (r.1, y + r.2)
    else let r := fuzzy as ((b, y) :: bs); (r.1, x + r.2)
termination_by a b => a.length + b.length

-- `buildDefaultSimClustersEmbedding` keeps positive scores only, so the score is in [0, 1].
theorem fuzzy_range (a b : Sparse) (ha : ∀ e ∈ a, 0 < e.2) (hb : ∀ e ∈ b, 0 < e.2) :
    0 ≤ (fuzzy a b).1 ∧ (fuzzy a b).1 ≤ (fuzzy a b).2 := by
  fun_induction fuzzy a b with
  | case1 b => exact ⟨Rat.le_refl, sum_nonneg _ _ fun e he => Rat.le_of_lt (hb e he)⟩
  | case2 a h => exact ⟨Rat.le_refl, sum_nonneg _ _ fun e he => Rat.le_of_lt (ha e he)⟩
  | case3 x as b y bs r ih =>
    have := ih (fun e he => ha e (by simp [he])) (fun e he => hb e (by simp [he]))
    have h1 := ha (b, x) (by simp); have h2 := hb (b, y) (by simp)
    simp only at h1 h2 ⊢; grind
  | case4 a x as b y bs h1 h2 r ih =>
    have := ih ha (fun e he => hb e (by simp [he]))
    have h2 := hb (b, y) (by simp); simp only at h2 ⊢; grind
  | case5 a x as b y bs h1 h2 r ih =>
    have := ih (fun e he => ha e (by simp [he])) hb
    have h2 := ha (a, x) (by simp); simp only at h2 ⊢; grind

-- Monoids.scala:349-405, on values already decayed to a common time. `none` is dropped or absent.
def mergeValue (threshold : Rat) (x y : Option Rat) : Option Rat :=
  let keep := fun v : Rat => decide (threshold < v)
  match x.filter keep, y.filter keep with
  | some a, some b => some (if b > a then b else a)
  | some a, none => some a
  | none, b => b
theorem mergeValue_comm (t : Rat) (x y : Option Rat) : mergeValue t x y = mergeValue t y x := by
  simp only [mergeValue]
  cases x.filter _ <;> cases y.filter _ <;> simp only [Option.some.injEq]
  grind
theorem mergeValue_above_threshold (t : Rat) (x y : Option Rat) (v : Rat)
    (h : mergeValue t x y = some v) : t < v := by
  have hx : ∀ (o : Option Rat) (w : Rat), o.filter (fun v => decide (t < v)) = some w → t < w := by
    intro o w hw; have := (Option.filter_eq_some_iff.mp hw).2; exact of_decide_eq_true this
  simp only [mergeValue] at h
  split at h
  · rename_i a b h1 h2; have := hx _ _ h1; have := hx _ _ h2; grind
  · rename_i a h1 h2; have := hx _ _ h1; grind
  · rename_i h1; exact hx _ _ h

-- 349-355 and 396-405. The size limit applies only when both sides are nonempty.
def mergedSize (topK a b merged : Nat) : Nat :=
  if a = 0 then b else if b = 0 then a else if 6 * topK < 5 * merged then topK else merged
theorem merged_size_bound (k a b m : Nat) (ha : a ≠ 0) (hb : b ≠ 0) :
    5 * mergedSize k a b m ≤ 6 * k := by unfold mergedSize; simp [ha, hb]; split <;> omega
theorem empty_side_skips_limit (k b m : Nat) : mergedSize k 0 b m = b := by simp [mergedSize]

-- Monoids.scala:172-191. A record is (embedding, updated time, updated count).
structure Stored where
  embedding : Nat
  updatedAt : Option Nat
  count : Nat
  deriving DecidableEq
def Stored.zero : Stored := ⟨0, none, 0⟩
def Stored.plus (x y : Stored) : Stored :=
  { (if x.updatedAt.getD 0 > y.updatedAt.getD 0 then x else y) with count := x.count + y.count }

theorem stored_left_identity (x : Stored) : Stored.zero.plus x = x := by simp [Stored.plus, Stored.zero]
-- The declared zero is a right identity only for records with a positive timestamp.
theorem stored_right_identity (x : Stored) (h : 0 < x.updatedAt.getD 0) : x.plus .zero = x := by
  simp only [Stored.plus, Stored.zero, Option.getD_none, gt_iff_lt, h, ite_true, Nat.add_zero]
theorem stored_right_identity_fails : Stored.plus ⟨7, none, 1⟩ .zero = ⟨0, none, 1⟩ := by decide
theorem stored_assoc (x y z : Stored) : (x.plus y).plus z = x.plus (y.plus z) := by
  simp only [Stored.plus]; grind

end Labels
