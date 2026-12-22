import DecisionProof.Construct
import DecisionProof.MustHave
import TimelineRules

/-!
The rule engine of `visibility-filtering/rules/engine.rs`, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122, run from its published text.

`TimelineRules.lean` proves that `TimelineHomeRecommendations` drops every post that `TimelineHome` drops,
about the engine that `Visibility.lean` transcribes by hand. Here the kernel parses the Rust of the engine,
an evaluator runs it, and the runs are proved to give what `Visibility.lean` says. So:

* `named_policy_built`: what the start-up code compiles from the two lists of a level.
* `fold_post_source`: `PostPolicy::fold_post` returns `PostRules.evaluate`, for every request and every
  set of failed lookups.
* `withheld_applies_source` and `home_subset_source`: the two theorems of `TimelineRules.lean`, about the
  parsed engine on the parsed lists.

* `must_have_source`: the set of nodes whose failure makes a result unreliable is the one that the text of
  `MUST_HAVE` computes.
* `assumptions_met` and `guarded_assumptions_met`: the assumptions can hold.

Everything the text calls that is not parsed is a field of `World`, and `Agrees` says what is assumed of
it. The guard compiler is the largest. See notes/DecisionEngine.md.
-/
namespace DecisionEngine
open DecisionProof
open TimelineProof (Val decodeRule decodeRules)
open Visibility (Hydrators Rule PostRules Evaluation SafetyLevel)
open TimelineRules (Published Applies)
set_option autoImplicit false

/-! ## Assumptions -/

/-- The compiled guard of a rule is right about it on every set of facts that covers what it tests.
`used` is `Policy::used_facts`. -/
def GuardRight (W : World) (q : Req) (post : Bool) (request : BitVec 64) (c : Visibility.Ctx) (r : Rule) : Prop :=
  ∀ v used, decodeRule v = some r → (W.compile v).mask &&& used = (W.compile v).mask →
    GuardOK W q post c (W.passFacts q post request used) v r

/-- What is assumed of the code that is not parsed, for one request. `c` is the request as
`Visibility.lean` describes it. -/
structure Agrees (W : World) (q : Req) (request : BitVec 64) (p : PostRules) (c : Visibility.Ctx) : Prop where
  /-- Each condition names the nodes it reads. -/
  reads : Reads W
  /-- Each condition holds on the engine's context for the author rules when it holds on the model's. -/
  author : Sees W (q.ctx false (c.failed &&& Visibility.reads p.user)) (c.authorView p.user)
  /-- The same for the post rules. -/
  post : Sees W (q.ctx true c.failed) c
  authorGuards : ∀ r ∈ p.user, GuardRight W q false request (c.authorView p.user) r
  postGuards : ∀ r ∈ p.post, GuardRight W q true request c r

/-- It is enough that the compiled guard tests what `Visibility.lean` says it tests. -/
theorem GuardRight.of_guard {W : World} {q : Req} {post : Bool} {request : BitVec 64} {c : Visibility.Ctx} {r : Rule}
    (h : ∀ v used, decodeRule v = some r → (W.compile v).mask &&& used = (W.compile v).mask →
      (W.compile v).requirements = r.requirements ∧ (W.compile v).kind = kindVal r.action.kind ∧
      (W.compile v).exact = r.guard.exact ∧
      (W.compile v).blocks W q post (W.passFacts q post request used) = !r.guard.passes c) :
    GuardRight W q post request c r := fun v used d m =>
  let ⟨a, b, e, f⟩ := h v used d m
  GuardOK.of_guard a b e f

/-! ## Compiling -/

/-- `SafetyLevel::<l>.spec().rules().lists()`, as the published text evaluates. -/
def levelLists (l : String) : Option Val := do
  let G ← TimelineProof.linked
  let s ← TimelineProof.fnOf (TimelineProof.levelCtx G) TimelineProof.Src.spec [.ctor l []]
  let r ← TimelineProof.specRules s
  TimelineProof.fnOf (TimelineProof.levelCtx G) TimelineProof.Src.lists [r]
theorem level_lists (l : String) : TimelineProof.level l = (levelLists l).bind decodeRules := by
  simp only [TimelineProof.level, levelLists, bind, Option.bind_assoc]

/-- `pol` is what `named_policy` returns on `lists`, whatever names were handed out before. Its calls are
six deep. -/
def Compiles (W : World) (lists pol : Val) : Prop :=
  ∃ n ≥ 6, ∃ T ws, call W n "named_policy" [.list T, lists] = .ok pol ws

/-- `named_policy` panics or returns the two lists in `rank` order, each rule with its name and guard. A
panic at start-up means that nothing is served. -/
theorem named_policy_built {W : World} {lists : Val} {p : PostRules} (h : decodeRules lists = some p) :
    (∀ n ≥ 6, ∀ T, call W n "named_policy" [.list T, lists] = .panic ∨
      ∃ pol T', call W n "named_policy" [.list T, lists] = .ok pol [.list T']) ∧
    ∀ pol, Compiles W lists pol → Built W p pol := by
  refine ⟨fun n hn T => ?_, fun pol ⟨n, hn, T, ws, e⟩ => ?_⟩ <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  · rcases run_namedPolicy (W := W) (n := k) h T with a | ⟨pol, T', a, -⟩
    · exact .inl a
    · exact .inr ⟨pol, T', a⟩
  · rcases run_namedPolicy (W := W) (n := k) h T with a | ⟨pol', T', a, b⟩
    · rw [a] at e; cases e
    · rw [a] at e; cases e; exact b

theorem reads_mem {rs rs' : List Rule} (h : ∀ r, r ∈ rs ↔ r ∈ rs') : Visibility.reads rs = Visibility.reads rs' := by
  have bit : ∀ (rs : List Rule) (i : Nat), (Visibility.reads rs).getLsbD i = rs.any fun r => r.requirements.getLsbD i := by
    intro rs i
    induction rs with
    | nil => simp [Visibility.reads]
    | cons r t ih =>
      show (r.requirements ||| Visibility.reads t).getLsbD i = _
      rw [BitVec.getLsbD_or, ih, List.any_cons]
  refine BitVec.eq_of_getLsbD_eq fun i _ => ?_
  rw [bit, bit, Bool.eq_iff_iff]; simp only [List.any_eq_true, h]
theorem allReads_eq {W : World} {rows : List Row} (h : ∀ r ∈ rows, (W.compile r.2.1).requirements = r.2.2.requirements) :
    allReads W rows 0 = Visibility.reads (rows.map (·.2.2)) := by
  have : ∀ (rows : List Row) (a : Hydrators), (∀ r ∈ rows, (W.compile r.2.1).requirements = r.2.2.requirements) →
      allReads W rows a = a ||| Visibility.reads (rows.map (·.2.2)) := by
    intro rows
    induction rows with
    | nil => intro a _; simp [allReads, Visibility.reads]
    | cons r t ih =>
      intro a h
      have := ih (a ||| (W.compile r.2.1).requirements) fun r m => h r (List.mem_cons_of_mem _ m)
      show allReads W t _ = _
      rw [this, h r (List.mem_cons_self ..), BitVec.or_assoc]; rfl
  rw [this rows 0 h]; simp
/-- A policy looks up every fact that one of its guards tests. -/
theorem mask_used {W : World} {rows : List Row} {r : Row} (m : r ∈ rows) :
    (W.compile r.2.1).mask &&& usedFacts W rows 0 = (W.compile r.2.1).mask := by
  have grow : ∀ (rows : List Row) (u x : BitVec 64), x &&& u = x → x &&& usedFacts W rows u = x := by
    intro rows
    induction rows with
    | nil => intro u x h; exact h
    | cons r t ih =>
      intro u x h
      refine ih _ _ ?_
      ext i hi
      have := congrArg (·[i]) h
      simp only [BitVec.getElem_and, BitVec.getElem_or] at this ⊢
      revert this; cases x[i] <;> cases u[i] <;> simp
  have : ∀ (rows : List Row) (u : BitVec 64), r ∈ rows →
      (W.compile r.2.1).mask &&& usedFacts W rows u = (W.compile r.2.1).mask := by
    intro rows
    induction rows with
    | nil => intro u h; cases h
    | cons s t ih =>
      intro u h
      rcases List.mem_cons.1 h with rfl | h
      · refine grow t _ _ ?_
        ext i hi
        simp only [BitVec.getElem_and, BitVec.getElem_or]
        cases (W.compile r.2.1).mask[i] <;> simp
      · exact ih _ h
  exact this rows 0 m

/-! ## Evaluating -/

/-- With enough depth, the rules of a list are evaluated as the model does. -/
theorem truths {W : World} : (rows : List Row) → Decodes rows → ∃ N, ∀ n ≥ N, ∀ (q : Req) (b : Bool) (c : Visibility.Ctx),
    Reads W → Sees W (q.ctx b c.failed) c → ∀ r ∈ rows,
    call W n "observed::evaluate_rule" [r.2.1, q.ctx b c.failed] = .ok (truthVal (r.2.2.truth c)) []
  | [], _ => ⟨0, fun _ _ _ _ _ _ _ r m => by cases m⟩
  | r :: t, D => by
    obtain ⟨N, H⟩ := truths (W := W) t fun r m => D r (List.mem_cons_of_mem _ m)
    obtain ⟨i, a, w, x, e, -, ha, hw, -⟩ := ruleV (D r (List.mem_cons_self ..))
    refine ⟨max N (depth w), fun n hn q b c R S s m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · rw [e, show n = (n - depth w) + depth w by omega]
      exact run_evaluateRule R S (n - depth w) ha hw
    · exact H n (by omega) q b c R S s m

/-- `PostPolicy::fold_post`, called with the policy, the request and `Policy::used_facts` of the viewer. -/
def foldPost (W : World) (n : Nat) (pol : Val) (q : Req) (failed : Hydrators) (request : BitVec 64) : Out :=
  call W n "PostPolicy::fold_post" [pol, q.features, q.candidate failed, q.placeVal, q.countriesVal, word request]
/-- The call returns a value that reads as `e`. -/
def Returns (o : Out) (e : Evaluation) : Prop := ∃ v, o = .ok v [] ∧ readEvaluation v = some e

/-- The parsed `fold_post` on the parsed construction is `PostRules.evaluate`. Any lookup may have failed. -/
theorem fold_post_source {W : World} {lists pol : Val} {p : PostRules} (h : decodeRules lists = some p)
    (hc : Compiles W lists pol) : ∃ N, ∀ n ≥ N, ∀ (q : Req) (request : BitVec 64) (c : Visibility.Ctx),
    Agrees W q request p c → Returns (foldPost W n pol q c.failed request) (p.evaluate c) := by
  obtain ⟨us, ps, Du, Dp, mu, mp, rfl⟩ := ((named_policy_built h).2 pol hc).rows
  obtain ⟨N, Tu⟩ := truths (W := W) us Du
  obtain ⟨M, Tp⟩ := truths (W := W) ps Dp
  refine ⟨max N M + 5, fun n hn q request c A => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ n by omega)
  have inU : ∀ r ∈ us, r.2.2 ∈ p.user := fun r m => by
    rw [← Visibility.mem_rank, ← mu]; exact List.mem_map_of_mem (f := fun r : Row => r.2.2) m
  have inP : ∀ r ∈ ps, r.2.2 ∈ p.post := fun r m => by
    rw [← Visibility.mem_rank, ← mp]; exact List.mem_map_of_mem (f := fun r : Row => r.2.2) m
  have gu := fun r (m : r ∈ us) => A.authorGuards _ (inU r m) _ _ (Du r m) (mask_used m)
  have gp := fun r (m : r ∈ ps) => A.postGuards _ (inP r m) _ _ (Dp r m) (mask_used m)
  have e : allReads W us 0 = Visibility.reads p.user := by
    rw [allReads_eq fun r m => (gu r m).requirements, mu]
    exact reads_mem fun _ => Visibility.mem_rank
  rw [e]
  exact run_foldPost mu mp
    (fun r m => ⟨Du r m, gu r m, Tu (k+3) (by omega) q false (c.authorView p.user) A.reads A.author r m⟩)
    (fun r m => ⟨Dp r m, gp r m, Tp (k+3) (by omega) q true c A.reads A.post r m⟩)

/-- `Policy::evaluate_with_request_facts` on the author list, as for a user on its own. The context has no
quoting author. -/
theorem evaluate_user_source {W : World} {lists pol : Val} {p : PostRules} (h : decodeRules lists = some p)
    (hc : Compiles W lists pol) : ∃ user, project "user" pol = some user ∧ ∃ N, ∀ n ≥ N,
    ∀ (q : Req) (request : BitVec 64) (c : Visibility.Ctx), Reads W → Sees W (q.ctx false c.failed) { c with post := none } →
    (∀ r ∈ p.user, GuardRight W q false request { c with post := none } r) →
    Returns (call W n "Policy::evaluate_with_request_facts" [user, q.ctx false c.failed, word request]) (p.evaluateUser c) := by
  obtain ⟨us, ps, Du, Dp, mu, mp, rfl⟩ := ((named_policy_built h).2 pol hc).rows
  obtain ⟨N, Tu⟩ := truths (W := W) us Du
  refine ⟨_, rfl, N + 5, fun n hn q request c R S G => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ n by omega)
  have inU : ∀ r ∈ us, r.2.2 ∈ p.user := fun r m => by
    rw [← Visibility.mem_rank, ← mu]; exact List.mem_map_of_mem (f := fun r : Row => r.2.2) m
  have := run_evaluateList (W := W) (n := k) (q := q) (b := false) (c := { c with post := none }) (rs := us)
    (used := usedFacts W us 0) (request := request) (h := allReads W us 0)
    (fun r m => ⟨Du r m, G _ (inU r m) _ _ (Du r m) (mask_used m), Tu (k+3) (by omega) q false _ R S r m⟩)
  rw [mu] at this; exact this

/-! ## The two theorems of `TimelineRules.lean` -/

/-- A list that only drops or blurs withholds a post when one of its drops applies, and only then. -/
theorem withheld_applies_source {W : World} {lists pol : Val} {p : PostRules} (h : decodeRules lists = some p)
    (plain : (p.user ++ p.post).all Rule.plain = true) (hc : Compiles W lists pol) :
    ∃ N, ∀ n ≥ N, ∀ (q : Req) (request : BitVec 64) (c : Visibility.Ctx), Agrees W q request p c →
      ∃ e, Returns (foldPost W n pol q c.failed request) e ∧ (e.verdict.withheld = true ↔ Applies p c) := by
  obtain ⟨N, H⟩ := fold_post_source h hc
  exact ⟨N, fun n hn q request c A => ⟨_, H n hn q request c A, TimelineRules.withheld_applies plain c⟩⟩

theorem decodes_level {l : String} {lists : Val} {p : PostRules} (e : levelLists l = some lists)
    (h : TimelineProof.level l = some p) : decodeRules lists = some p := by
  rw [level_lists, e] at h; exact h

/-- What the engine does with the published lists of `TimelineHome` it does with those of
`TimelineHomeRecommendations`, if it is a drop. The two evaluations may have failed on different lookups, but
see the same values. -/
theorem home_subset_source {W : World} {lh lr ph pr : Val} {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) (eh : levelLists "SafetyLevel::TimelineHome" = some lh)
    (er : levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr)
    (ch : Compiles W lh ph) (cr : Compiles W lr pr) :
    ∃ N, ∀ n ≥ N, ∀ (q q' : Req) (request request' : BitVec 64) (c : Visibility.Ctx) (f : Hydrators),
      Agrees W q request h c → Agrees W q' request' r { c with failed := f } →
      ∃ a b, Returns (foldPost W n ph q c.failed request) a ∧ Returns (foldPost W n pr q' f request') b ∧
        (a.verdict.withheld = true → b.verdict.withheld = true) := by
  obtain ⟨N, H⟩ := fold_post_source (decodes_level eh hh) ch
  obtain ⟨M, R⟩ := fold_post_source (decodes_level er hr) cr
  exact ⟨max N M, fun n hn q q' request request' c f A B => ⟨_, _, H n (by omega) q request c A,
    R n (by omega) q' request' _ B, TimelineRules.home_subset hh hr c f⟩⟩

/-! ## The assumptions can hold -/

/-- A world that agrees with `c`: each condition is the model's, and no guard rejects anything. -/
def plainWorld (c : Visibility.Ctx) : World where
  invalid _ := none
  userOnly _ := true
  intern T _ _ := some (String.ofList (T.map fun _ => 'n'), .tup [] :: T)
  compile v := {
    mask := 0, expected := 0, tweet := .tup [], author := .tup [], exact := false
    requirements := ((decodeRule v).map Rule.requirements).getD 0
    kind := ((decodeRule v).map fun r => kindVal r.action.kind).getD (.tup []) }
  rejects _ _ _ := false
  facts _ _ _ _ _ _ := 0
  userReads v := ((TimelineProof.decodeUser v).map fun l => Visibility.nodes l.requirements).getD 0
  postReads v := ((TimelineProof.decodePost v).map fun l => Visibility.nodes l.requirements).getD 0
  userHolds v cv := ((TimelineProof.decodeUser v).map fun l => l.holds (seen cv)).getD false
  postHolds v cv := ((TimelineProof.decodePost v).map fun l => l.holds (seen cv)).getD false
  viewerId _ := none
where
  /-- The author rules see no post. -/
  seen (cv : Val) : Visibility.Ctx :=
    if ((project "post" cv).map fun v => beq v (.ctor "None" [])) = some true then { c with quote := none, post := none } else c

theorem plain_agrees (c : Visibility.Ctx) (q : Req) (request : BitVec 64) (p : PostRules) (f : Hydrators) :
    Agrees (plainWorld c) q request p { c with failed := f } := by
  have G : ∀ b d r, GuardRight (plainWorld c) q b request d r := by
    intro b d r v used h _
    refine ⟨by simp [plainWorld, h], by simp [plainWorld, h], fun _ _ => ?_, fun _ e => by cases e⟩
    simp [Compiled.blocks, plainWorld]
  have su : ∀ g, plainWorld.seen c (q.ctx false g) = { c with quote := none, post := none } := fun g => rfl
  have sp : ∀ g, plainWorld.seen c (q.ctx true g) = c := fun g => rfl
  refine ⟨⟨fun h => by simp [plainWorld, h], fun h => by simp [plainWorld, h]⟩, ⟨fun {v l} h => ?_, fun {v l} h => ?_⟩,
    ⟨fun {v l} h => ?_, fun {v l} h => ?_⟩, fun r _ => G _ _ r, fun r _ => G _ _ r⟩
  · simp only [plainWorld, h, Option.map_some, Option.getD_some, su]
    exact (TimelineRules.holds_failed (.user l) { c with quote := none, post := none } _).symm
  · simp only [plainWorld, h, Option.map_some, Option.getD_some, su]
    exact (TimelineRules.holds_failed (.post l) { c with quote := none, post := none } _).symm
  · simp only [plainWorld, h, Option.map_some, Option.getD_some, sp]
    exact (TimelineRules.holds_failed (.user l) c f).symm
  · simp only [plainWorld, h, Option.map_some, Option.getD_some, sp]
    exact (TimelineRules.holds_failed (.post l) c f).symm

/-- `named_policy` compiles the list of a level in `W`. -/
def buildsIn (W : World) (l : String) : Bool :=
  match levelLists l with
  | some v => match call W 6 "named_policy" [.list [], v] with | .ok _ _ => true | _ => false
  | none => false
theorem buildsIn_compiles {l : String} {W : World} (h : buildsIn W l = true) :
    ∃ lists pol, levelLists l = some lists ∧ Compiles W lists pol := by
  unfold buildsIn at h
  split at h
  · next v e =>
    split at h
    · next pol ws k => exact ⟨v, pol, e, 6, Nat.le_refl _, [], ws, k⟩
    · cases h
  · cases h

/-- `W` with start-up checks that pass and names that are handed out. Only these three can stop
`named_policy`. -/
def starts (W : World) : World := { W with
  invalid := fun _ => none
  userOnly := fun _ => true
  intern := fun T _ _ => some (String.ofList (T.map fun _ => 'n'), .tup [] :: T) }
-- The kernel compiles both levels once for all guards, facts and conditions.
set_option maxRecDepth 100000 in
kernel_eq home_starts : (fun W => buildsIn (starts W) "SafetyLevel::TimelineHome") = fun _ => true
set_option maxRecDepth 100000 in
kernel_eq recommendations_starts :
  (fun W => buildsIn (starts W) "SafetyLevel::TimelineHomeRecommendations") = fun _ => true

/-- Both published levels compile whatever the guards, the facts and the conditions are, if the start-up checks
pass and names are handed out. -/
theorem starts_compiles (W : World) : ∃ lh lr ph pr,
    levelLists "SafetyLevel::TimelineHome" = some lh ∧ levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr ∧
    Compiles (starts W) lh ph ∧ Compiles (starts W) lr pr := by
  obtain ⟨lh, ph, a, b⟩ := buildsIn_compiles (congrFun home_starts W)
  obtain ⟨lr, pr, d, e⟩ := buildsIn_compiles (congrFun recommendations_starts W)
  exact ⟨lh, lr, ph, pr, a, d, b, e⟩

/-- `named_policy` compiles the list of a level in `plainWorld c`. -/
def builds (l : String) (c : Visibility.Ctx) : Bool := buildsIn (plainWorld c) l
theorem home_builds : builds "SafetyLevel::TimelineHome" = fun _ => true :=
  funext fun c => congrFun home_starts (plainWorld c)
theorem recommendations_builds : builds "SafetyLevel::TimelineHomeRecommendations" = fun _ => true :=
  funext fun c => congrFun recommendations_starts (plainWorld c)

theorem builds_compiles {l : String} {c : Visibility.Ctx} (h : builds l c = true) :
    ∃ lists pol, levelLists l = some lists ∧ Compiles (plainWorld c) lists pol := buildsIn_compiles h

/-- For every context there is a world in which both published levels compile and every assumption of
`home_subset_source` holds, for all requests and all sets of failed lookups. -/
theorem assumptions_met (c : Visibility.Ctx) : ∃ W lh lr ph pr,
    levelLists "SafetyLevel::TimelineHome" = some lh ∧ levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr ∧
    Compiles W lh ph ∧ Compiles W lr pr ∧ ∀ q request p f, Agrees W q request p { c with failed := f } := by
  obtain ⟨lh, ph, a, b⟩ := builds_compiles (congrFun home_builds c)
  obtain ⟨lr, pr, d, e⟩ := builds_compiles (congrFun recommendations_builds c)
  exact ⟨plainWorld c, lh, lr, ph, pr, a, d, b, e, fun q request p f => plain_agrees c q request p f⟩

/-! ### Guards that decide -/

/-- `plainWorld`, with the guards of `Visibility.lean`: `compile` marks a rule exact when `Rule.guard` is, and
`rejects` rejects when `Guard.passes` fails. A real guard keeps its labels where this one keeps the rule. -/
def guardedWorld (c : Visibility.Ctx) : World := { plainWorld c with
  compile v := { (plainWorld c).compile v with
    mask := 1, expected := 1, tweet := v, exact := ((decodeRule v).map (·.guard.exact)).getD false }
  rejects g _ p := (((project "required_tweet_label" g).bind decodeRule).map fun r =>
    !r.guard.passes (if beq p (.ctor "None" []) then { c with quote := none, post := none } else c)).getD false
  facts _ _ _ _ _ used := used }

theorem passes_failed (g : Visibility.Guard) (c : Visibility.Ctx) (f : Hydrators) :
    g.passes { c with failed := f } = g.passes c := by
  have : ({ c with failed := f } : Visibility.Ctx).fact = c.fact := funext fun x => by cases x <;> rfl
  simp only [Visibility.Guard.passes, this]

theorem bit_known {request used : BitVec 64} (h : (1 : BitVec 64) &&& used = 1) : ((request ||| used) ^^^ 1) &&& 1 = 0 := by
  ext i hi
  have := congrArg (·[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor] at this ⊢
  revert this; cases (1 : BitVec 64)[i] <;> cases used[i] <;> cases request[i] <;> simp
theorem guarded_blocks {c : Visibility.Ctx} {q : Req} {b : Bool} {request used : BitVec 64} {v : Val} {r : Rule}
    (h : decodeRule v = some r) (m : ((guardedWorld c).compile v).mask &&& used = ((guardedWorld c).compile v).mask) :
    ((guardedWorld c).compile v).blocks (guardedWorld c) q b ((guardedWorld c).passFacts q b request used) =
      !r.guard.passes (if b then c else { c with quote := none, post := none }) := by
  have e : (guardedWorld c).rejects ((guardedWorld c).compile v).guard q.authorVal (q.postOpt b) =
      !r.guard.passes (if b then c else { c with quote := none, post := none }) := by
    show ((decodeRule v).map _).getD false = _
    rw [h]; cases b <;> rfl
  have k : (((guardedWorld c).passFacts q b request used ^^^ ((guardedWorld c).compile v).expected) &&&
      ((guardedWorld c).compile v).mask) = 0 := bit_known (request := request) m
  rw [Compiled.blocks, e, k]; rfl

theorem guarded_agrees (c : Visibility.Ctx) (q : Req) (request : BitVec 64) (p : PostRules) (f : Hydrators) :
    Agrees (guardedWorld c) q request p { c with failed := f } := by
  have G : ∀ b (d : Visibility.Ctx) (r : Rule), (∀ g : Visibility.Guard,
      g.passes d = g.passes (if b then c else { c with quote := none, post := none })) →
      GuardRight (guardedWorld c) q b request d r := fun b d r e =>
    .of_guard fun v used h m => ⟨by simp [guardedWorld, plainWorld, h], by simp [guardedWorld, plainWorld, h],
      by simp [guardedWorld, h], by rw [guarded_blocks h m, e]⟩
  obtain ⟨R, A, P, -, -⟩ := plain_agrees c q request p f
  exact ⟨⟨fun h => R.user h, fun h => R.post h⟩, ⟨fun h => A.user h, fun h => A.post h⟩,
    ⟨fun h => P.user h, fun h => P.post h⟩, fun r _ => G false _ r fun g => passes_failed g { c with quote := none, post := none } _,
    fun r _ => G true _ r fun g => passes_failed g c f⟩

/-- `assumptions_met` in a world where the guards do their work: every rule has the guard of
`Visibility.lean`, which blocks it exactly when that guard does and is exact exactly when that guard is. -/
theorem guarded_assumptions_met (c : Visibility.Ctx) : ∃ W lh lr ph pr,
    levelLists "SafetyLevel::TimelineHome" = some lh ∧ levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr ∧
    Compiles W lh ph ∧ Compiles W lr pr ∧ (∀ q request p f, Agrees W q request p { c with failed := f }) ∧
    ∀ v r, decodeRule v = some r → (W.compile v).exact = r.guard.exact ∧ ∀ (q : Req) (request used : BitVec 64),
      (W.compile v).mask &&& used = (W.compile v).mask →
      (W.compile v).blocks W q true (W.passFacts q true request used) = !r.guard.passes c := by
  obtain ⟨lh, ph, a, b⟩ := buildsIn_compiles (congrFun home_starts (guardedWorld c))
  obtain ⟨lr, pr, d, e⟩ := buildsIn_compiles (congrFun recommendations_starts (guardedWorld c))
  exact ⟨guardedWorld c, lh, lr, ph, pr, a, d, b, e, fun q request p f => guarded_agrees c q request p f,
    fun v r h => ⟨by simp [guardedWorld, h], fun q request used m => guarded_blocks h m⟩⟩

/-! ### One world, many requests -/

/-- The `EdgeSet` of a context. -/
def edgesOf (cv : Val) : Hydrators :=
  match project "edges" cv with | some (.ctor _ [.ctor _ [.nat n]]) => .ofNat 64 n | _ => 0
/-- `plainWorld`, except that the conditions read the edges of the request that they are given. -/
def edgeWorld (c : Visibility.Ctx) : World := { plainWorld c with
  userHolds v cv := ((TimelineProof.decodeUser v).map fun l => l.holds { plainWorld.seen c cv with edges := edgesOf cv }).getD false
  postHolds v cv := ((TimelineProof.decodePost v).map fun l => l.holds { plainWorld.seen c cv with edges := edgesOf cv }).getD false }

theorem edge_agrees (c : Visibility.Ctx) (q : Req) (request : BitVec 64) (p : PostRules) (f : Hydrators) :
    Agrees (edgeWorld c) q request p { c with edges := q.edges, failed := f } := by
  have G : ∀ b d r, GuardRight (edgeWorld c) q b request d r := by
    intro b d r v used h _
    refine ⟨by simp [edgeWorld, plainWorld, h], by simp [edgeWorld, plainWorld, h], fun _ _ => ?_, fun _ e => by cases e⟩
    simp [Compiled.blocks, edgeWorld, plainWorld]
  have ed : ∀ b g, edgesOf (q.ctx b g) = q.edges := fun b g => BitVec.ofNat_toNat ..
  have su : ∀ g, plainWorld.seen c (q.ctx false g) = { c with quote := none, post := none } := fun g => rfl
  have sp : ∀ g, plainWorld.seen c (q.ctx true g) = c := fun g => rfl
  obtain ⟨R, -, -, -, -⟩ := plain_agrees c q request p f
  refine ⟨⟨fun h => R.user h, fun h => R.post h⟩, ⟨fun {v l} h => ?_, fun {v l} h => ?_⟩, ⟨fun {v l} h => ?_, fun {v l} h => ?_⟩,
    fun r _ => G _ _ r, fun r _ => G _ _ r⟩
  · simp only [edgeWorld, h, Option.map_some, Option.getD_some, su, ed]
    exact (TimelineRules.holds_failed (.user l) { c with edges := q.edges, quote := none, post := none } _).symm
  · simp only [edgeWorld, h, Option.map_some, Option.getD_some, su, ed]
    exact (TimelineRules.holds_failed (.post l) { c with edges := q.edges, quote := none, post := none } _).symm
  · simp only [edgeWorld, h, Option.map_some, Option.getD_some, sp, ed]
    exact (TimelineRules.holds_failed (.user l) { c with edges := q.edges } f).symm
  · simp only [edgeWorld, h, Option.map_some, Option.getD_some, sp, ed]
    exact (TimelineRules.holds_failed (.post l) { c with edges := q.edges } f).symm

/-- `home_subset_source` needs the two calls to see the same values. In one world, on the published lists: a
viewer blocks the author, and only the call for `TimelineHomeRecommendations` fails to look that up. Then the
parsed engine withholds the post for `TimelineHome` and shows it for `TimelineHomeRecommendations`. -/
theorem separate_lookups_differ_source {h r : PostRules} (hh : Published .TimelineHome h)
    (hr : Published .TimelineHomeRecommendations r) : ∃ W lh lr ph pr,
    levelLists "SafetyLevel::TimelineHome" = some lh ∧ levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr ∧
    Compiles W lh ph ∧ Compiles W lr pr ∧ ∃ N, ∀ n ≥ N, ∀ (q q' : Req) (request request' : BitVec 64),
      q.edges = Visibility.Hydrator.Blocks.bit → q'.edges = 0 →
      Agrees W q request h TimelineRules.blocking ∧ Agrees W q' request' r TimelineRules.blockingLost ∧
      ∃ a b, Returns (foldPost W n ph q 0 request) a ∧
        Returns (foldPost W n pr q' Visibility.Hydrator.Blocks.bit request') b ∧
        a.verdict.withheld = true ∧ b.verdict = .plain := by
  obtain ⟨lh, ph, a, b⟩ := buildsIn_compiles (congrFun home_starts (edgeWorld TimelineRules.blocking))
  obtain ⟨lr, pr, d, e⟩ := buildsIn_compiles (congrFun recommendations_starts (edgeWorld TimelineRules.blocking))
  obtain ⟨N, H⟩ := fold_post_source (decodes_level a hh) b
  obtain ⟨M, R⟩ := fold_post_source (decodes_level d hr) e
  refine ⟨edgeWorld TimelineRules.blocking, lh, lr, ph, pr, a, d, b, e, max N M, fun n hn q q' request request' i j => ?_⟩
  have A : Agrees (edgeWorld TimelineRules.blocking) q request h TimelineRules.blocking := by
    have := edge_agrees TimelineRules.blocking q request h 0; rw [i] at this; exact this
  have B : Agrees (edgeWorld TimelineRules.blocking) q' request' r TimelineRules.blockingLost := by
    have := edge_agrees TimelineRules.blocking q' request' r Visibility.Hydrator.Blocks.bit; rw [j] at this; exact this
  have D := TimelineRules.separate_lookups_differ hh hr
  exact ⟨A, B, _, _, H n (by omega) q request _ A, R n (by omega) q' request' _ B, D.1, D.2⟩

/-! ### The nodes that must be read -/

/-- The set whose failure makes a result unreliable is computed by the text of `MUST_HAVE`. The parsed engine
is given this set. -/
theorem must_have_source : mustHaveOf [] = some (hyd Visibility.MUST_HAVE) ∧
    (mustHaveOf []).map (fun v => [("MUST_HAVE", v)]) = some baseConsts :=
  ⟨DecisionProof.must_have_source, base_consts_source⟩
end DecisionEngine
