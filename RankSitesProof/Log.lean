import RankSitesProof.Sites

/-!
The calls that a run of `ReplyPathProof.eval` makes, in order, each with its arguments.

`eval` returns a value and keeps no list of calls. `log` follows it: it has the same cases, and it takes the variables and the value of each step from
`eval` itself. An entry is made at the place where `eval` applies a linked function, `callItem`.

This is one more definition, so `Fits` states how it hangs together with `sites` and `eval`, for every text:

* `order`: the calls of a run are calls of the text, each place at most once, in the order of `sites`.
* `decides`: if the linked functions are replaced by others that give the same answers to the logged calls, the result is the same. **So a call that
  matters cannot be missing.**
* `counts`: if the answer to a logged call outside a blocking task is a panic, the run ends in a panic. **So such a call is not made up.**

Not logged: calls inside a closure that is an argument of a method, inside the body of a `for`, and of a function that is passed on by name. They may run
any number of times. `loose` lists their names, and `decides` asks that these functions stay the same. The arguments of a log macro are not logged either,
because `eval` skips them. A task that the runtime gives up has no entries, because the model does not say how far it came.
-/
namespace RankSitesProof
open Bridge (Rs Val)
open ScoringInputs (Ans Ent Res Arg Fn)
open ReplyPathProof
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {F : Type}

/-! ## 1. The log -/

/-- One call: where it stands in the text, and what the function got. -/
structure Entry (F : Type) where
  site : Site
  args : List (Val F)

def Entry.under (f : Frame) (c : Entry F) : Entry F := ⟨c.site.under f, c.args⟩

/-- What is logged after a step. Nothing, if it returned from the function, panicked or had no meaning. -/
def next {β γ : Type} : Res F β → (β → ScoringInputs.Env F → List γ) → List γ
  | .ok a s, f => f a s
  | .ret _ _, _ => []
  | .panic, _ => []
  | .stuck _, _ => []

theorem next_ok {β γ : Type} (a : β) (s : ScoringInputs.Env F) (f : β → ScoringInputs.Env F → List γ) : next (.ok a s) f = f a s := rfl
theorem next_panic {β γ : Type} (f : β → ScoringInputs.Env F → List γ) : next (.panic : Res F β) f = [] := rfl

mutual
/-- The calls that `eval G e s` makes. -/
def log (G : Ctx F) : Rs → ScoringInputs.Env F → List (Entry F)
  | .bin _ a b, s => log G a s ++ next (eval G a s) fun _ s => log G b s
  | .and a b, s => log G a s ++ next (eval G a s) fun x s => next (ScoringInputs.asBool x s) fun x s =>
      if x then (log G b s).map (Entry.under .right) else []
  | .or a b, s => log G a s ++ next (eval G a s) fun x s => next (ScoringInputs.asBool x s) fun x s =>
      if x then [] else (log G b s).map (Entry.under .right)
  | .not a, s => log G a s
  | .addr a, s => log G a s
  | .deref a, s => log G a s
  | .field a _, s => log G a s
  | .index a i, s => log G a s ++ next (eval G a s) fun _ s => log G i s
  | .cast a _, s => log G a s
  | .tryE a, s => log G a s
  | .call f as, s => match f with
      | .path _ => logArgs G as s
      | .var g =>
        if g = "task::spawn_blocking" then match as with
          | .cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil => if G.dropped then [] else (log G b s).map (Entry.under .task)
          | _ => []
        else if g = "impl Drop" then []
        else if logs.contains g then []
        else if g = "format!" then []
        else logArgs G as s ++ next (args G as s) fun as' s => match ScoringInputs.look g s, ScoringInputs.vals as' with
          | none, some vs => [⟨⟨[], g⟩, vs⟩]
          | _, _ => []
      | _ => []
  | .mcall r m _ as, s => if m = "sort_by" then [] else log G r s ++ next (eval G r s) fun _ s => logArgs G as s
  | .ite c t e, s => log G c s ++ next (eval G c s) fun x s' => next (ScoringInputs.asBool x s') fun x s' =>
      if x then (log G t s').map (Entry.under .yes) else (log G e (s'.drop (s'.length - s.length))).map (Entry.under .no)
  | .letc _ e, s => log G e s
  | .mtch e as, s => log G e s ++ next (eval G e s) fun v s => logArms G as v s
  | .blk ss, s => logStmts G ss s
  | .semi e, s => log G e s
  | .ret e, s => log G e s
  | .forE _ it _, s => log G it s
  | .assign _ b, s => log G b s
  | .struct _ fs base, s => match base with
      | .nil => logInits G fs s
      | _ => []
  | .tup es, s => logArgs G es s
  | .arr es, s => logArgs G es s
  | _, _ => []

/-- The calls that `args G e s` makes. -/
def logArgs (G : Ctx F) : Rs → ScoringInputs.Env F → List (Entry F)
  | .cons h t, s => match h with
    | .clos _ _ => logArgs G t s
    | .addrMut e => log G e s ++ next (eval G e s) fun _ s => logArgs G t s
    | .var x => match ScoringInputs.look x s with
      | some (.val _) => logArgs G t s
      | some (.fn _) => []
      | none => logArgs G t s
    | h => log G h s ++ next (eval G h s) fun _ s => logArgs G t s
  | _, _ => []

/-- The calls that `inits G e s` makes. -/
def logInits (G : Ctx F) : Rs → ScoringInputs.Env F → List (Entry F)
  | .cons (.init _ e) t, s => log G e s ++ next (eval G e s) fun _ s => logInits G t s
  | _, _ => []

/-- The calls that `arms G e v s` makes. -/
def logArms (G : Ctx F) : Rs → Val F → ScoringInputs.Env F → List (Entry F)
  | .cons (.arm p g b) t, v, s => match pat p v with
    | some (some bs) => match g with
      | .nil => (log G b (bs ++ s)).map (Entry.under .arm)
      | g => (log G g (bs ++ s)).map (Entry.under .guard) ++ next (eval G g (bs ++ s)) fun c _ => next (ScoringInputs.asBool c s) fun c _ =>
          if c then (log G b (bs ++ s)).map (Entry.under .arm) else logArms G t v s
    | some none => logArms G t v s
    | none => []
  | _, _, _ => []

/-- The calls that `stmts G e s` makes. -/
def logStmts (G : Ctx F) : Rs → ScoringInputs.Env F → List (Entry F)
  | .cons h t, s => match h with
    | .letS p ty i els => log G i s ++ next (eval G i s) fun v s => if annotated ty v then match pat p v with
        | some (some bs) => logStmts G t (bs ++ s)
        | some none => (log G els s).map (Entry.under .no)
        | none => []
      else []
    | h => log G h s ++ next (eval G h s) fun _ s => logStmts G t s
  | _, _ => []
end

/-! ## 2. Other linked functions -/

/-- The same evaluator with other functions behind the names. -/
abbrev relink (G : Ctx F) (fns' : List (String × Fn F)) : Ctx F := { G with fns := fns' }

/-- What the linked function answers to a call. `none`: nothing is linked under that name. -/
def answer (G : Ctx F) (c : Entry F) : Option (Ans (Val F × List (Option (Val F)))) := (Bridge.assoc c.site.name G.fns).map fun f => f c.args

/-- These names have the same functions behind them. -/
def Keeps (G : Ctx F) (fns' : List (String × Fn F)) (l : List String) : Prop := ∀ g ∈ l, Bridge.assoc g fns' = Bridge.assoc g G.fns

/-- The names in a text whose calls are not logged: those called in a closure or a `for`, and every name that stands as a value. -/
def loose : Rs → List String
  | .var x => [x]
  | .clos _ b => siteNames b ++ loose b
  | .forE _ i b => loose i ++ (siteNames b ++ loose b)
  | .call f as => match f with
    | .var g => if g = "task::spawn_blocking" then match as with
        | .cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil => loose b
        | as => loose as
      else loose as
    | f => loose f ++ loose as
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .cast a b | .letc a b | .mtch a b | .assign a b
  | .opAssign _ a b | .range a b | .rep a b | .alt a b | .param a b | .struct _ a b | .const _ a b | .feature _ a b => loose a ++ loose b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .tryE a | .blk a | .semi a | .ret a | .tup a | .arr a
  | .field a _ | .init _ a | .ty _ a | .structDecl _ a => loose a
  | .mcall r _ ts as => loose r ++ (loose ts ++ loose as)
  | .ite a b c | .arm a b c | .fn _ a b c => loose a ++ (loose b ++ loose c)
  | .letS a b c d => loose a ++ (loose b ++ (loose c ++ loose d))
  | .nil | .int _ _ | .flt _ _ | .str _ | .bool _ | .brk | .cont | .wild | .path _ | .bindMut _ => []

theorem Keeps.left {G : Ctx F} {fns' : List (String × Fn F)} {l m : List String} (k : Keeps G fns' (l ++ m)) : Keeps G fns' l :=
  fun g i => k g (List.mem_append_left _ i)
theorem Keeps.right {G : Ctx F} {fns' : List (String × Fn F)} {l m : List String} (k : Keeps G fns' (l ++ m)) : Keeps G fns' m :=
  fun g i => k g (List.mem_append_right _ i)

/-! ## 3. How a run, its log and the text hang together -/

/-- `r` is a result, `r'` the same with other functions, `l` the calls and `S` the calls of the text. -/
structure Fits (G : Ctx F) (fns' : List (String × Fn F)) {β : Type} (r r' : Res F β) (l : List (Entry F)) (S : List Site) : Prop where
  /-- The calls of the run are calls of the text, in its order, each place at most once. -/
  order : (l.map Entry.site).Sublist S
  /-- The result depends on the other functions only through the answers to the logged calls. -/
  decides : (∀ c ∈ l, answer (relink G fns') c = answer G c) → r' = r
  /-- A panic in a logged call ends the run, unless it is in a blocking task. -/
  counts : ∀ c ∈ l, Frame.task ∉ c.site.within → answer G c = some .panic → r = .panic

section
variable {G : Ctx F} {fns' : List (String × Fn F)} {β γ : Type} {S T : List Site}

theorem Fits.of_eq {r r' : Res F β} (e : r' = r) : Fits G fns' r r' [] S :=
  ⟨List.nil_sublist _, fun _ => e, fun _ i _ _ => absurd i List.not_mem_nil⟩
theorem Fits.same {r : Res F β} : Fits G fns' r r [] S := .of_eq rfl

theorem Fits.cast {r r' : Res F β} {l : List (Entry F)} (h : Fits G fns' r r' l S) (e : S = T) : Fits G fns' r r' l T := e ▸ h
theorem Fits.left {r r' : Res F β} {l : List (Entry F)} (h : Fits G fns' r r' l S) : Fits G fns' r r' l (S ++ T) :=
  ⟨h.order.trans (List.sublist_append_left _ _), h.decides, h.counts⟩
theorem Fits.right {r r' : Res F β} {l : List (Entry F)} (h : Fits G fns' r r' l T) : Fits G fns' r r' l (S ++ T) :=
  ⟨h.order.trans (List.sublist_append_right _ _), h.decides, h.counts⟩
theorem Fits.skip {r r' : Res F β} {l : List (Entry F)} {x : Site} (h : Fits G fns' r r' l S) : Fits G fns' r r' l (x :: S) :=
  ⟨h.order.trans (List.sublist_cons_self _ _), h.decides, h.counts⟩

/-- One step after another. -/
theorem Fits.bind {r r' : Res F β} {f f' : β → ScoringInputs.Env F → Res F γ} {l : List (Entry F)} {m : β → ScoringInputs.Env F → List (Entry F)}
    (h : Fits G fns' r r' l S) (k : ∀ a s, Fits G fns' (f a s) (f' a s) (m a s) T) : Fits G fns' (r.bind f) (r'.bind f') (l ++ next r m) (S ++ T) where
  order := by
    rw [List.map_append]
    refine h.order.append ?_
    cases r with
    | ok a s => exact (k a s).order
    | ret _ _ => exact List.nil_sublist _
    | panic => exact List.nil_sublist _
    | stuck _ => exact List.nil_sublist _
  decides ag := by
    rw [h.decides fun c i => ag c (List.mem_append_left _ i)]
    cases r with
    | ok a s => exact (k a s).decides fun c i => ag c (List.mem_append_right _ i)
    | ret _ _ => rfl
    | panic => rfl
    | stuck _ => rfl
  counts c i o p := by
    rcases List.mem_append.1 i with i | i
    · exact congrArg (fun x => Res.bind x f) (h.counts c i o p)
    · cases r with
      | ok a s => exact (k a s).counts c i o p
      | ret _ _ => exact absurd i List.not_mem_nil
      | panic => rfl
      | stuck _ => exact absurd i List.not_mem_nil

/-- A step that calls nothing, and is the same with other functions. -/
theorem Fits.pass {r : Res F β} {f f' : β → ScoringInputs.Env F → Res F γ} {m : β → ScoringInputs.Env F → List (Entry F)}
    (k : ∀ a s, Fits G fns' (f a s) (f' a s) (m a s) T) : Fits G fns' (r.bind f) (r.bind f') (next r m) T := by
  cases r with
  | ok a s => exact k a s
  | ret _ _ => exact .same
  | panic => exact .same
  | stuck _ => exact .same

/-- What follows calls nothing. -/
theorem Fits.then_ {r r' : Res F β} {f f' : β → ScoringInputs.Env F → Res F γ} {l : List (Entry F)}
    (h : Fits G fns' r r' l S) (e : ∀ a s, f' a s = f a s) : Fits G fns' (r.bind f) (r'.bind f') l S where
  order := h.order
  decides ag := by
    rw [h.decides ag]
    cases r with
    | ok a s => exact e a s
    | ret _ _ => rfl
    | panic => rfl
    | stuck _ => rfl
  counts c i o p := congrArg (fun x => Res.bind x f) (h.counts c i o p)

/-- A function of the result that keeps a panic. -/
theorem Fits.through {r r' : Res F β} {l : List (Entry F)} (h : Fits G fns' r r' l S) (g : Res F β → Res F γ) (p : g .panic = .panic) :
    Fits G fns' (g r) (g r') l S :=
  ⟨h.order, fun ag => congrArg g (h.decides ag), fun c i o e => (congrArg g (h.counts c i o e)).trans p⟩

theorem under_sites (f : Frame) (l : List (Entry F)) : (l.map (Entry.under f)).map Entry.site = (l.map Entry.site).map (Site.under f) := by
  rw [List.map_map, List.map_map]
  rfl

theorem Fits.under {r r' : Res F β} {l : List (Entry F)} (h : Fits G fns' r r' l S) (f : Frame) :
    Fits G fns' r r' (l.map (Entry.under f)) (S.map (Site.under f)) where
  order := by
    rw [under_sites]
    exact h.order.map _
  decides ag := h.decides fun c i => ag (c.under f) (List.mem_map_of_mem i)
  counts c i o p := by
    obtain ⟨d, j, rfl⟩ := List.mem_map.1 i
    exact h.counts d j (fun t => o (List.mem_cons_of_mem f t)) p

/-- The body of a blocking task. A panic in it does not end the run. -/
theorem Fits.task {r r' : Res F (Val F)} {l : List (Entry F)} (h : Fits G fns' r r' l S) (z : Bool) (s : ScoringInputs.Env F) :
    Fits G fns' (joined z r s) (joined z r' s) (if z then [] else l.map (Entry.under .task)) (S.map (Site.under .task)) := by
  cases z with
  | true => exact .of_eq rfl
  | false =>
    refine ⟨(h.under .task).order, fun ag => congrArg (fun x => joined false x s) ((h.under .task).decides ag), fun c i o _ => ?_⟩
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 (show c ∈ l.map (Entry.under .task) from i)
    exact absurd (show Frame.task ∈ Frame.task :: d.site.within from List.mem_cons_self) o

theorem Fits.ite {c : Prop} [d : Decidable c] {r₁ r₂ r₁' r₂' : Res F β} {l₁ l₂ : List (Entry F)} (a : c → Fits G fns' r₁ r₁' l₁ S)
    (b : ¬ c → Fits G fns' r₂ r₂' l₂ S) : Fits G fns' (if c then r₁ else r₂) (if c then r₁' else r₂') (if c then l₁ else l₂) S := by
  cases d with
  | isTrue h => exact a h
  | isFalse h => exact b h

/-- The same if the text is read by cases too. -/
theorem Fits.choose {c : Prop} [d : Decidable c] {r₁ r₂ r₁' r₂' : Res F β} {l₁ l₂ : List (Entry F)} (a : c → Fits G fns' r₁ r₁' l₁ S)
    (b : ¬ c → Fits G fns' r₂ r₂' l₂ T) :
    Fits G fns' (if c then r₁ else r₂) (if c then r₁' else r₂') (if c then l₁ else l₂) (if c then S else T) := by
  cases d with
  | isTrue h => exact a h
  | isFalse h => exact b h
end

/-! ## 4. Calls, methods and closures -/

section
variable {G : Ctx F} {fns' : List (String × Fn F)}

theorem call_is (G : Ctx F) (g : String) (vs : List (Val F)) (ds : List Dest) (s : ScoringInputs.Env F) :
    callItem G g vs ds s = match answer G ⟨⟨[], g⟩, vs⟩ with
      | some r => (Ans.res s r).bind fun r s => (ScoringInputs.need (writeBack ds r.2 s) s "&mut").bind fun s' _ => .ok r.1 s'
      | none => Ans.res s (ScoringInputs.lib G.fm g vs) := by
  show (match Bridge.assoc g G.fns with
    | some f => (Ans.res s (f vs)).bind fun r s => (ScoringInputs.need (writeBack ds r.2 s) s "&mut").bind fun s' _ => .ok r.1 s'
    | none => Ans.res s (ScoringInputs.lib G.fm g vs)) = match (Bridge.assoc g G.fns).map fun f => f vs with
    | some r => (Ans.res s r).bind fun r s => (ScoringInputs.need (writeBack ds r.2 s) s "&mut").bind fun s' _ => .ok r.1 s'
    | none => Ans.res s (ScoringInputs.lib G.fm g vs)
  cases Bridge.assoc g G.fns <;> rfl

theorem call_same {g : String} {vs : List (Val F)} (e : answer (relink G fns') ⟨⟨[], g⟩, vs⟩ = answer G ⟨⟨[], g⟩, vs⟩) (ds : List Dest)
    (s : ScoringInputs.Env F) : callItem (relink G fns') g vs ds s = callItem G g vs ds s := by
  have a := call_is (relink G fns') g vs ds s
  rw [e] at a
  exact a.trans (call_is G g vs ds s).symm

theorem call_fits (g : String) (vs : List (Val F)) (ds : List Dest) (s : ScoringInputs.Env F) :
    Fits G fns' (callItem G g vs ds s) (callItem (relink G fns') g vs ds s) [⟨⟨[], g⟩, vs⟩] [⟨[], g⟩] where
  order := List.Sublist.refl _
  decides ag := call_same (ag _ (List.mem_singleton.2 rfl)) ds s
  counts c i _ p := by
    have e := List.mem_singleton.1 i
    subst e
    have a := call_is G g vs ds s
    rw [p] at a
    exact a

theorem answer_same {c : Entry F} (e : Bridge.assoc c.site.name fns' = Bridge.assoc c.site.name G.fns) : answer (relink G fns') c = answer G c :=
  congrArg (Option.map fun f : Fn F => f c.args) e

theorem assoc_mem {β : Type} {k : String} {v : β} : ∀ {l : List (String × β)}, Bridge.assoc k l = some v → (k, v) ∈ l
  | [], h => by simp [Bridge.assoc] at h
  | (x, u) :: t, h => by
    unfold Bridge.assoc at h
    split at h
    · rename_i e
      subst e
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (assoc_mem h)

set_option smartUnfolding false in
/-- No method of the evaluator calls a linked function by itself. The option lets `rfl` look inside a `match` that no value decides. -/
theorem table_same (G : Ctx F) (fns' : List (String × Fn F)) : ∀ p ∈ (methods : List (String × Meth F)), p.2 (relink G fns') = p.2 G := by
  unfold methods
  repeat refine List.forall_mem_cons.2 ⟨rfl, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

theorem method_same (m : String) (v : Val F) (as : List (Arg F)) (s : ScoringInputs.Env F) : method (relink G fns') m v as s = method G m v as s := by
  unfold method
  cases e : Bridge.assoc m (methods : List (String × Meth F)) with
  | none => rfl
  | some f => exact congrFun (congrFun (congrFun (table_same G fns' (m, f) (assoc_mem e)) v) as) s

/-- A closure does the same if every function that it calls stays the same. -/
theorem closure_same {b : Rs} (h : ∀ s, Fits G fns' (eval G b s) (eval (relink G fns') b s) (log G b s) (sites b)) (k : Keeps G fns' (siteNames b)) :
    eval (relink G fns') b = eval G b :=
  funext fun s => (h s).decides fun c i =>
    answer_same (k c.site.name (List.mem_map_of_mem ((h s).order.subset (List.mem_map_of_mem i))))
end

/-! ## 5. The task in the argument of `spawn_blocking` -/

/-- The body of the task, if the argument has the form that `eval` runs. -/
def taskOf : Rs → Option Rs
  | .cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil => some b
  | _ => none

theorem taskOf_some {as b : Rs} (h : taskOf as = some b) : as = .cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil := by
  unfold taskOf at h
  split at h
  · cases h; rfl
  · cases h

theorem eval_task (G : Ctx F) (b : Rs) (s : ScoringInputs.Env F) :
    eval G (.call (.var "task::spawn_blocking") (.cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil)) s = joined G.dropped (eval G b s) s := by
  first | (simp [eval]; done) | rfl
theorem log_task (G : Ctx F) (b : Rs) (s : ScoringInputs.Env F) :
    log G (.call (.var "task::spawn_blocking") (.cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil)) s =
      if G.dropped then [] else (log G b s).map (Entry.under .task) := by
  first | (simp [log]; done) | rfl
theorem sites_task (b : Rs) :
    sites (.call (.var "task::spawn_blocking") (.cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil)) =
      ⟨[], "task::spawn_blocking"⟩ :: (sites b).map (Site.under .task) := by
  first | (simp [sites]; done) | rfl
theorem loose_task (b : Rs) :
    loose (.call (.var "task::spawn_blocking") (.cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil)) = loose b := by
  first | (simp [loose]; done) | rfl

theorem eval_no_task {G : Ctx F} {as : Rs} (h : taskOf as = none) (s : ScoringInputs.Env F) :
    eval G (.call (.var "task::spawn_blocking") as) s = .stuck "task::spawn_blocking" := by
  rw [eval.eq_def]
  simp only [reduceIte]
  split
  · simp [taskOf] at h
  · rfl
theorem log_no_task {G : Ctx F} {as : Rs} (h : taskOf as = none) (s : ScoringInputs.Env F) : log G (.call (.var "task::spawn_blocking") as) s = [] := by
  rw [log.eq_def]
  simp only [reduceIte]
  split
  · simp [taskOf] at h
  · rfl
theorem loose_no_task {as : Rs} (h : taskOf as = none) (g : String) : loose (.call (.var g) as) = loose as := by
  rw [loose.eq_def]
  dsimp only
  split
  · split
    · simp [taskOf] at h
    · rfl
  · rfl
theorem loose_named {g : String} (n : g ≠ "task::spawn_blocking") (as : Rs) : loose (.call (.var g) as) = loose as := by
  rw [loose.eq_def]
  simp only [n, reduceIte]

/-! ## 6. Every text -/

/-- `Fits` for each of the five functions of the evaluator. -/
structure Good (G : Ctx F) (fns' : List (String × Fn F)) (e : Rs) : Prop where
  ev : ∀ s, Fits G fns' (eval G e s) (eval (relink G fns') e s) (log G e s) (sites e)
  ar : ∀ s, Fits G fns' (args G e s) (args (relink G fns') e s) (logArgs G e s) (sites e)
  fs : ∀ s, Fits G fns' (inits G e s) (inits (relink G fns') e s) (logInits G e s) (sites e)
  am : ∀ v s, Fits G fns' (arms G e v s) (arms (relink G fns') e v s) (logArms G e v s) (sites e)
  st : ∀ s, Fits G fns' (stmts G e s) (stmts (relink G fns') e s) (logStmts G e s) (sites e)

section
variable {G : Ctx F} {fns' : List (String × Fn F)}

/-- Only a list has arguments, fields, arms or statements. -/
theorem flat {e : Rs} (n : (match e with | .cons _ _ => false | _ => true) = true)
    (h : ∀ s, Fits G fns' (eval G e s) (eval (relink G fns') e s) (log G e s) (sites e)) : Good G fns' e := by
  cases e with
  | cons a b => exact absurd n Bool.false_ne_true
  | _ => exact ⟨h, fun _ => .of_eq rfl, fun _ => .of_eq rfl, fun _ _ => .of_eq rfl, fun _ => .of_eq rfl⟩

/-! ### Calls -/

theorem call_good {f as : Rs} (B : Good G fns' as) (task : ∀ b, taskOf as = some b → Good G fns' b) (s : ScoringInputs.Env F) :
    Fits G fns' (eval G (.call f as) s) (eval (relink G fns') (.call f as) s) (log G (.call f as) s) (sites (.call f as)) := by
  cases f with
  | path p => exact (B.ar s).then_ fun _ _ => rfl
  | var g =>
    by_cases hs : g = "task::spawn_blocking"
    · subst hs
      cases ht : taskOf as with
      | some b =>
        have e := taskOf_some ht
        subst e
        rw [eval_task, eval_task, log_task, sites_task]
        exact (((task b ht).ev s).task G.dropped s).skip
      | none =>
        rw [eval_no_task ht, eval_no_task ht, log_no_task ht]
        exact .same
    · refine Fits.choose (fun e => absurd e hs) fun _ => .choose (fun _ => .of_eq rfl) fun _ => .choose (fun _ => .of_eq rfl) fun _ =>
        .choose (fun _ => .of_eq rfl) fun _ => (B.ar s).bind fun as' s => ?_
      cases ScoringInputs.look g s <;> cases ScoringInputs.vals as' <;> first | exact call_fits _ _ _ _ | exact .of_eq rfl
  | _ => exact .of_eq rfl

theorem method_good {r ts as : Rs} (m : String) (A : Good G fns' r) (B : Good G fns' as) (s : ScoringInputs.Env F) :
    Fits G fns' (eval G (.mcall r m ts as) s) (eval (relink G fns') (.mcall r m ts as) s) (log G (.mcall r m ts as) s) (sites (.mcall r m ts as)) := by
  refine Fits.ite (fun _ => .of_eq ?_) fun _ => (A.ev s).bind fun v s => .right ((B.ar s).then_ fun as s => ?_)
  · cases r <;> first | rfl | (cases as <;> rfl)
  · cases ts <;> first | exact method_same _ _ _ _ | rfl

/-! ### Lists -/

/-- The rest of an argument list after its first element. -/
theorem args_good {a b : Rs} (A : Good G fns' a) (B : Good G fns' b) (clos : ∀ ps c, a = .clos ps c → eval (relink G fns') c = eval G c)
    (borrow : ∀ c, a = .addrMut c → Good G fns' c) (item : ∀ x, a = .var x → Bridge.assoc x fns' = Bridge.assoc x G.fns) (s : ScoringInputs.Env F) :
    Fits G fns' (args G (.cons a b) s) (args (relink G fns') (.cons a b) s) (logArgs G (.cons a b) s) (sites (.cons a b)) := by
  cases a with
  | clos ps c =>
    exact .right ((B.ar s).then_ fun as s => congrArg (fun e => Res.ok (Arg.fn (ScoringInputs.enclose ps e) :: as) s) (clos ps c rfl))
  | addrMut c => exact ((borrow c rfl).ev s).bind fun _ s => (B.ar s).then_ fun _ _ => rfl
  | var x =>
    simp only [args, logArgs]
    cases ScoringInputs.look x s with
    | none =>
      refine .right ((B.ar s).then_ fun as s => ?_)
      have e : (fun (vs : List (Val F)) s₀ => callItem (relink G fns') x vs (vs.map fun _ => Dest.none) s₀) =
          fun vs s₀ => callItem G x vs (vs.map fun _ => Dest.none) s₀ :=
        funext fun vs => funext fun s₀ => call_same (answer_same (c := ⟨⟨[], x⟩, vs⟩) (item x rfl)) _ _
      exact congrArg (fun f => Res.ok (Arg.fn f :: as) s) e
    | some v => cases v with
      | val v => exact .right ((B.ar s).then_ fun _ _ => rfl)
      | fn f => exact .of_eq rfl
  | _ => exact (A.ev s).bind fun _ s => (B.ar s).then_ fun _ _ => rfl

theorem inits_good {a b : Rs} (B : Good G fns' b) (field : ∀ f c, a = .init f c → Good G fns' c) (s : ScoringInputs.Env F) :
    Fits G fns' (inits G (.cons a b) s) (inits (relink G fns') (.cons a b) s) (logInits G (.cons a b) s) (sites (.cons a b)) := by
  cases a with
  | init f c => exact ((field f c rfl).ev s).bind fun _ s => (B.fs s).then_ fun _ _ => rfl
  | _ => exact .of_eq rfl

theorem arms_good {a b : Rs} (B : Good G fns' b) (arm : ∀ p g c, a = .arm p g c → Good G fns' g ∧ Good G fns' c) (v : Val F) (s : ScoringInputs.Env F) :
    Fits G fns' (arms G (.cons a b) v s) (arms (relink G fns') (.cons a b) v s) (logArms G (.cons a b) v s) (sites (.cons a b)) := by
  cases a with
  | arm p g c =>
    obtain ⟨A, C⟩ := arm p g c rfl
    unfold arms logArms
    cases pat p v with
    | none => exact .of_eq rfl
    | some o => cases o with
      | none => exact (B.am v s).right
      | some bs =>
        have body : Fits G fns' (Res.pop s.length (eval G c (bs ++ s))) (Res.pop s.length (eval (relink G fns') c (bs ++ s)))
            ((log G c (bs ++ s)).map (Entry.under .arm)) ((sites c).map (Site.under .arm)) :=
          ((C.ev (bs ++ s)).through (Res.pop s.length) rfl).under .arm
        cases g with
        | nil => exact body.right.left
        | _ =>
          refine Fits.cast (Fits.bind (T := (sites c).map (Site.under .arm) ++ sites b) ((A.ev (bs ++ s)).under .guard)
            fun x _ => .pass fun y _ => .ite (fun _ => body.left) fun _ => (B.am v s).right) ?_
          exact (List.append_assoc _ _ _).symm
  | _ => exact .of_eq rfl

/-- What a statement list does after its first statement. -/
def follow (t : Rs) (r : Res F (Val F)) (k : Rs → ScoringInputs.Env F → Res F (Val F)) : Res F (Val F) :=
  match t with
  | .nil => r
  | t => r.bind fun _ s => k t s

def isLet : Rs → Bool
  | .letS _ _ _ _ => true
  | _ => false

theorem stmts_other (G : Ctx F) {a : Rs} (n : isLet a = false) (b : Rs) (s : ScoringInputs.Env F) :
    stmts G (.cons a b) s = follow b (eval G a s) (stmts G) := by
  cases a with
  | letS _ _ _ _ => exact absurd n.symm Bool.false_ne_true
  | _ => first | rfl | (cases b <;> rfl)
theorem log_other (G : Ctx F) {a : Rs} (n : isLet a = false) (b : Rs) (s : ScoringInputs.Env F) :
    logStmts G (.cons a b) s = log G a s ++ next (eval G a s) fun _ s => logStmts G b s := by
  cases a with
  | letS _ _ _ _ => exact absurd n.symm Bool.false_ne_true
  | _ => rfl

theorem next_nil {β γ : Type} {r : Res F β} {m : β → ScoringInputs.Env F → List γ} (h : ∀ a s, m a s = []) : next r m = [] := by
  cases r with
  | ok a s => exact h a s
  | ret _ _ => rfl
  | panic => rfl
  | stuck _ => rfl

theorem follow_good {a b : Rs} (A : Good G fns' a) (B : Good G fns' b) (s : ScoringInputs.Env F) :
    Fits G fns' (follow b (eval G a s) (stmts G)) (follow b (eval (relink G fns') a s) (stmts (relink G fns')))
      (log G a s ++ next (eval G a s) fun _ s => logStmts G b s) (sites a ++ sites b) := by
  cases b with
  | nil =>
    have e : (next (eval G a s) fun _ s => logStmts G .nil s) = [] := next_nil fun _ _ => rfl
    rw [e, List.append_nil]
    exact (A.ev s).left
  | _ => exact (A.ev s).bind fun _ s => B.st s

theorem stmts_good {a b : Rs} (A : Good G fns' a) (B : Good G fns' b)
    (bound : ∀ p ty i els, a = .letS p ty i els → Good G fns' i ∧ Good G fns' els) (s : ScoringInputs.Env F) :
    Fits G fns' (stmts G (.cons a b) s) (stmts (relink G fns') (.cons a b) s) (logStmts G (.cons a b) s) (sites (.cons a b)) := by
  cases l : isLet a with
  | false =>
    rw [stmts_other G l, stmts_other (relink G fns') l, log_other G l]
    exact follow_good A B s
  | true => cases a with
    | letS p ty i els =>
      obtain ⟨I, E⟩ := bound p ty i els rfl
      simp only [stmts, logStmts, sites]
      refine Fits.cast (Fits.bind (T := (sites els).map (Site.under .no) ++ sites b) (I.ev s) fun v s => .ite (fun _ => ?_) fun _ => .of_eq rfl) ?_
      · cases pat p v with
        | none => exact .of_eq rfl
        | some o => cases o with
          | none => exact .left (.under ((E.ev s).then_ fun _ _ => rfl) .no)
          | some bs => exact (B.st (bs ++ s)).right
      · exact (List.append_assoc _ _ _).symm
    | _ => exact absurd l Bool.false_ne_true

/-! ### All of it -/

theorem good_below (G : Ctx F) (fns' : List (String × Fn F)) : ∀ (n : Nat) (e : Rs), sizeOf e < n → Keeps G fns' (loose e) → Good G fns' e := by
  intro n
  induction n with
  | zero => intro e h _; omega
  | succ n ih =>
    intro e h k
    cases e with
    | cons a b =>
      have k : Keeps G fns' (loose a ++ loose b) := k
      have A := ih a (by simp at h; omega) k.left
      have B := ih b (by simp at h; omega) k.right
      refine ⟨fun _ => .of_eq rfl, args_good A B ?_ ?_ ?_, inits_good B ?_, arms_good B ?_, stmts_good A B ?_⟩
      · rintro ps c rfl
        have k : Keeps G fns' ((siteNames c ++ loose c) ++ loose b) := k
        exact closure_same (ih c (by simp at h; omega) k.left.right).ev k.left.left
      · rintro c rfl
        have k : Keeps G fns' (loose c ++ loose b) := k
        exact ih c (by simp at h; omega) k.left
      · rintro x rfl
        have k : Keeps G fns' ([x] ++ loose b) := k
        exact k.left x (List.mem_singleton.2 rfl)
      · rintro f c rfl
        have k : Keeps G fns' (loose c ++ loose b) := k
        exact ih c (by simp at h; omega) k.left
      · rintro p g c rfl
        have k : Keeps G fns' ((loose p ++ (loose g ++ loose c)) ++ loose b) := k
        exact ⟨ih g (by simp at h; omega) k.left.right.left, ih c (by simp at h; omega) k.left.right.right⟩
      · rintro p ty i els rfl
        have k : Keeps G fns' ((loose p ++ (loose ty ++ (loose i ++ loose els))) ++ loose b) := k
        exact ⟨ih i (by simp at h; omega) k.left.right.right.left, ih els (by simp at h; omega) k.left.right.right.right⟩
    | bin op a b =>
      have k : Keeps G fns' (loose a ++ loose b) := k
      have A := ih a (by simp at h; omega) k.left
      have B := ih b (by simp at h; omega) k.right
      exact flat rfl fun s => (A.ev s).bind fun _ s => (B.ev s).then_ fun _ _ => rfl
    | and a b =>
      have k : Keeps G fns' (loose a ++ loose b) := k
      have A := ih a (by simp at h; omega) k.left
      have B := ih b (by simp at h; omega) k.right
      exact flat rfl fun s => (A.ev s).bind fun _ _ => .pass fun _ s => .ite (fun _ => (B.ev s).under .right) fun _ => .of_eq rfl
    | or a b =>
      have k : Keeps G fns' (loose a ++ loose b) := k
      have A := ih a (by simp at h; omega) k.left
      have B := ih b (by simp at h; omega) k.right
      exact flat rfl fun s => (A.ev s).bind fun _ _ => .pass fun _ s => .ite (fun _ => .of_eq rfl) fun _ => (B.ev s).under .right
    | index a b =>
      have k : Keeps G fns' (loose a ++ loose b) := k
      have A := ih a (by simp at h; omega) k.left
      have B := ih b (by simp at h; omega) k.right
      exact flat rfl fun s => (A.ev s).bind fun _ s => (B.ev s).then_ fun _ _ => rfl
    | not a => exact flat rfl fun s => ((ih a (by simp at h; omega) k).ev s).then_ fun _ _ => rfl
    | addr a => exact flat rfl fun s => (ih a (by simp at h; omega) k).ev s
    | deref a => exact flat rfl fun s => (ih a (by simp at h; omega) k).ev s
    | field a f => exact flat rfl fun s => ((ih a (by simp at h; omega) k).ev s).then_ fun _ _ => rfl
    | cast a t =>
      have k : Keeps G fns' (loose a ++ loose t) := k
      exact flat rfl fun s => ((ih a (by simp at h; omega) k.left).ev s).then_ fun _ _ => rfl
    | tryE a => exact flat rfl fun s => ((ih a (by simp at h; omega) k).ev s).then_ fun _ _ => rfl
    | semi a => exact flat rfl fun s => ((ih a (by simp at h; omega) k).ev s).then_ fun _ _ => rfl
    | ret a => exact flat rfl fun s => ((ih a (by simp at h; omega) k).ev s).then_ fun _ _ => rfl
    | blk a => exact flat rfl fun s => ((ih a (by simp at h; omega) k).st s).through (Res.pop s.length) rfl
    | tup a => exact flat rfl fun s => ((ih a (by simp at h; omega) k).ar s).then_ fun _ _ => rfl
    | arr a => exact flat rfl fun s => ((ih a (by simp at h; omega) k).ar s).then_ fun _ _ => rfl
    | letc p a =>
      have k : Keeps G fns' (loose p ++ loose a) := k
      exact flat rfl fun s => ((ih a (by simp at h; omega) k.right).ev s).then_ fun _ _ => rfl
    | mtch a b =>
      have k : Keeps G fns' (loose a ++ loose b) := k
      have A := ih a (by simp at h; omega) k.left
      have B := ih b (by simp at h; omega) k.right
      exact flat rfl fun s => (A.ev s).bind fun v s => B.am v s
    | assign a b =>
      have k : Keeps G fns' (loose a ++ loose b) := k
      exact flat rfl fun s => .left (((ih b (by simp at h; omega) k.right).ev s).then_ fun _ _ => rfl)
    | ite c t e =>
      have k : Keeps G fns' (loose c ++ (loose t ++ loose e)) := k
      have C := ih c (by simp at h; omega) k.left
      have T := ih t (by simp at h; omega) k.right.left
      have E := ih e (by simp at h; omega) k.right.right
      refine flat rfl fun s => ?_
      have both : Fits G fns'
          ((eval G c s).bind fun x s' => (ScoringInputs.asBool x s').bind fun x s' => if x then eval G t s' else eval G e (s'.drop (s'.length - s.length)))
          ((eval (relink G fns') c s).bind fun x s' => (ScoringInputs.asBool x s').bind fun x s' =>
            if x then eval (relink G fns') t s' else eval (relink G fns') e (s'.drop (s'.length - s.length)))
          (log G (.ite c t e) s) (sites (.ite c t e)) :=
        (C.ev s).bind fun _ _ => .pass fun _ s' => .ite (fun _ => ((T.ev s').under .yes).left) fun _ => ((E.ev (s'.drop (s'.length - s.length))).under .no).right
      exact both.through (Res.pop s.length) rfl
    | forE p i b =>
      have k : Keeps G fns' (loose i ++ (siteNames b ++ loose b)) := k
      have I := ih i (by simp at h; omega) k.left
      have c := closure_same (ih b (by simp at h; omega) k.right.right).ev k.right.left
      refine flat rfl fun s => .left ((I.ev s).then_ fun v s => ?_)
      simp only [c]
    | struct n fs base =>
      have k : Keeps G fns' (loose fs ++ loose base) := k
      have A := ih fs (by simp at h; omega) k.left
      refine flat rfl fun s => ?_
      cases base with
      | nil => exact .left ((A.fs s).then_ fun _ _ => rfl)
      | _ => exact .of_eq rfl
    | mcall r m ts as =>
      have k : Keeps G fns' (loose r ++ (loose ts ++ loose as)) := k
      exact flat rfl (method_good m (ih r (by simp at h; omega) k.left) (ih as (by simp at h; omega) k.right.right))
    | call f as =>
      -- Either the arguments keep their functions, or they are a task and its body does.
      cases ht : taskOf as with
      | some b =>
        have e := taskOf_some ht
        subst e
        by_cases hs : f = .var "task::spawn_blocking"
        · subst hs
          rw [loose_task] at k
          have B := ih b (by simp at h; omega) k
          refine flat rfl fun s => ?_
          rw [eval_task, eval_task, log_task, sites_task]
          exact ((B.ev s).task G.dropped s).skip
        · have k' : Keeps G fns' (loose (.cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil)) := by
            cases f with
            | var g =>
              rw [loose_named fun e => hs (congrArg Rs.var e)] at k
              exact k
            | _ => exact Keeps.right k
          have B := ih _ (by simp at h ⊢; omega) k'
          refine flat rfl (call_good B fun c hc => ?_)
          rw [ht] at hc
          cases hc
          have l : loose (.cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil) = siteNames b ++ loose b := by simp [loose]
          rw [l] at k'
          exact ih b (by simp at h; omega) k'.right
      | none =>
        have k' : Keeps G fns' (loose as) := by
          cases f with
          | var g =>
            rw [loose_no_task ht] at k
            exact k
          | _ => exact Keeps.right k
        exact flat rfl (call_good (ih as (by simp at h; omega) k') fun c hc => by rw [ht] at hc; cases hc)
    | _ => exact flat rfl fun _ => .of_eq rfl

theorem good (G : Ctx F) (fns' : List (String × Fn F)) (e : Rs) (k : Keeps G fns' (loose e)) : Good G fns' e :=
  good_below G fns' _ e (Nat.lt_succ_self _) k

/-- The calls of one expression. -/
theorem log_order (G : Ctx F) (e : Rs) (s : ScoringInputs.Env F) : ((log G e s).map Entry.site).Sublist (sites e) :=
  ((good G G.fns e fun _ _ => rfl).ev s).order

/-- A part of a text without calls logs nothing. -/
theorem silent {e : Rs} (h : sites e = []) (G : Ctx F) (s : ScoringInputs.Env F) : log G e s = [] := by
  have o := log_order G e s
  rw [h] at o
  exact List.map_eq_nil_iff.1 (List.sublist_nil.1 o)
theorem silent_args {e : Rs} (h : sites e = []) (G : Ctx F) (s : ScoringInputs.Env F) : logArgs G e s = [] := by
  have o := ((good G G.fns e fun _ _ => rfl).ar s).order
  rw [h] at o
  exact List.map_eq_nil_iff.1 (List.sublist_nil.1 o)
end

/-! ## 7. A whole function -/

/-- The calls that `callFn G self f vs` makes. -/
def runLog (G : Ctx F) (f : Rs) (vs : List (Val F)) : List (Entry F) :=
  match f with
  | .fn _ ps _ body => if safe body then match ScoringInputs.frame ps vs with
      | some e => log G body e.reverse
      | none => []
    else []
  | _ => []

/-- **The calls of a run are calls of the text, in its order, each place at most once.** -/
theorem run_order (G : Ctx F) (f : Rs) (vs : List (Val F)) : ((runLog G f vs).map Entry.site).Sublist (sites (bodyOf f)) := by
  cases f with
  | fn n ps rt b =>
    show (List.map Entry.site (if safe b = true then _ else _)).Sublist (sites b)
    cases safe b with
    | false => exact List.nil_sublist _
    | true =>
      show (List.map Entry.site (match ScoringInputs.frame ps vs with | some e => log G b e.reverse | none => [])).Sublist (sites b)
      cases ScoringInputs.frame ps vs with
      | none => exact List.nil_sublist _
      | some e => exact ((good G G.fns b fun _ _ => rfl).ev e.reverse).order
  | _ => exact List.nil_sublist _

/-- **What is not logged does not matter.** Other functions give the same result if they answer the logged calls in the same way, and the functions in
`loose` stay. -/
theorem run_decides (G : Ctx F) (fns' : List (String × Fn F)) (self : String) (f : Rs) (vs : List (Val F)) (k : Keeps G fns' (loose (bodyOf f)))
    (ag : ∀ c ∈ runLog G f vs, answer (relink G fns') c = answer G c) : callFn (relink G fns') self f vs = callFn G self f vs := by
  cases f with
  | fn n ps rt b =>
    cases hs : safe b with
    | false => simp only [callFn, hs, Bool.false_eq_true, reduceIte]
    | true => cases hf : ScoringInputs.frame ps vs with
      | none => simp only [callFn, hs, hf, reduceIte]
      | some e =>
        have r : runLog G (.fn n ps rt b) vs = log G b e.reverse := by simp only [runLog, hs, hf, reduceIte]
        rw [r] at ag
        have x := ((good G fns' b k).ev e.reverse).decides ag
        simp only [callFn, hs, hf, reduceIte, x]
  | _ => rfl

/-- **What is logged was called.** If the answer to a logged call outside a blocking task is a panic, the function panics. -/
theorem run_counts (G : Ctx F) (self : String) (f : Rs) (vs : List (Val F)) {c : Entry F} (i : c ∈ runLog G f vs) (o : Frame.task ∉ c.site.within)
    (p : answer G c = some .panic) : callFn G self f vs = .panic := by
  cases f with
  | fn n ps rt b =>
    cases hs : safe b with
    | false =>
      have r : runLog G (.fn n ps rt b) vs = [] := by simp only [runLog, hs, Bool.false_eq_true, reduceIte]
      rw [r] at i
      exact absurd i List.not_mem_nil
    | true => cases hf : ScoringInputs.frame ps vs with
      | none =>
        have r : runLog G (.fn n ps rt b) vs = [] := by simp only [runLog, hs, hf, reduceIte]
        rw [r] at i
        exact absurd i List.not_mem_nil
      | some e =>
        have r : runLog G (.fn n ps rt b) vs = log G b e.reverse := by simp only [runLog, hs, hf, reduceIte]
        rw [r] at i
        have x := ((good G G.fns b fun _ _ => rfl).ev e.reverse).counts c i o p
        simp only [callFn, hs, hf, reduceIte, x]
  | _ => exact absurd i List.not_mem_nil

end RankSitesProof
