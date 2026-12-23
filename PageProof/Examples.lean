import PageProof.Kernel
import OutcomeProof.Examples

/-!
Requests on which the kernel runs the parsed texts on binary64: both stages behind their switches, and then the parsed `select` on the list
that comes back. The posts and the draws are made up. They show what can happen, not how often it does.
-/
namespace PageProof.Examples
open Bridge SelectorProof
open OutcomeProof (fieldOf)

/-- Has the sign and the NaN of `f64::exp`, and is rounded: 0 below zero and 1 from there on. -/
def step (x : Float) : Float := if x.isNaN then x else if x < 0 then 0 else 1

structure Case where
  posts : List (Cand Float)
  decode : Bool := false
  explore : Bool := false
  topK : Nat := 64
  temperature : Float := 0.2
  draw : Nat → Float := fun _ => 0.5
  /-- Whether a metric call panics. -/
  broken : Bool := false
  /-- More than there are posts: how far the model follows a loop. -/
  room : Nat := 9

def model : FloatModel Float := Machine.f64 fun a _ => a

def Case.world (c : Case) : World Float where
  fm := model
  exp := step
  draw := c.draw
  unstable := isortV
  nth := nthV
  fuel := c.room
  blank := [("score", .none), ("page_rl_exploration_prob", .none)]
  receiver := if c.broken then none else some none
  incr _ _ _ := some ()

def Case.params (c : Case) : List (String × Val Float) := [("EnablePageDecodeRerank", .bool c.decode), ("EnablePageRlExploration", .bool c.explore),
  ("PageRlExplorationTemperature", .flt c.temperature), ("PageRlExplorationTopK", usz c.topK)]
def Case.fields (c : Case) : List (String × Val Float) := [("params", .struct "Params" c.params), ("has_cached_posts", .bool false)]
def Case.knobs (c : Case) : Knobs Float := { cached := false, decode := c.decode, explore := c.explore, temperature := c.temperature, topK := c.topK }

/-- Nothing outside the texts is asked, so this could be anything. -/
def outside : OutcomeProof.Outside Float := ({ posts := [] } : OutcomeProof.Examples.Case).outside

/-- Selection with the same floats and sorts, and with the carousel off. -/
def selector (room : Nat) : TopKProof.World Float := TopKSelection.world64 (fun a _ => a) 8 room isortV isortV (fun _ => .unit) fun _ s => .ok (.flt 0) s

/-- The id of a post, its score and its probability, as bits. `none` is a missing one. -/
abbrev Seen := Nat × Option UInt64 × Option UInt64
def seen (i : Nat) (x : Option Float) (p : Option Float := none) : Seen := (i, x.map Float.toBits, p.map Float.toBits)
def float : Option (Val Float) → Option UInt64
  | some (.some (.flt x)) => some x.toBits
  | _ => none
def idOf (v : Val Float) : Nat := match fieldOf "tweet_id" v with
  | some (.int _ n) => n.toNat
  | _ => 0
def look (v : Val Float) : Seen := (idOf v, float (fieldOf "score" v), float (fieldOf "page_rl_exploration_prob" v))

inductive Shown where
  /-- The list after both stages, and the ids of `selected`. -/
  | posts (memory : List Seen) (shown : List Nat)
  | panicked
  | stuck
  deriving DecidableEq

/-- Two stages and `select`. -/
def Case.pass (c : Case) (first second : List (Val Float) → OutcomeProof.M Float (Val Float)) : Shown :=
  match first (c.posts.map Cand.enc) {} with
  | .ok (.list vs) _ => match second vs {} with
    | .ok (.list us) _ => match (selector c.room).select [.val me, .val ({} : TopKProof.Request Float).enc, .val (.list us)] [] with
      | .ok r _ => match fieldOf "selected" r with
        | some (.list ss) => .posts (us.map look) (ss.map idOf)
        | _ => .stuck
      | .panic => .panicked
      | _ => .stuck
    | .panic _ => .panicked
    | _ => .stuck
  | .panic _ => .panicked
  | _ => .stuck

/-- `decodeTurn` and `exploreTurn`, on values. -/
def Case.gate (c : Case) (enable : Rs) (self : Val Float) (score : List (Arg Float) → Env Float → Res Float (Val Float)) (update : Rs)
    (vs : List (Val Float)) : OutcomeProof.M Float (Val Float) :=
  match callFn { fm := model } "Self" enable [.val self, .val (queryV c.fields)] [] with
  | .ok (.bool true) _ => OutcomeProof.stageFn outside (asScore score) (OutcomeProof.updateFn outside update) self (queryV c.fields) (.str "Scorer") vs
  | .ok (.bool false) _ => pure (.list vs)
  | _ => OutcomeProof.stuck "enable"

/-- The published texts. -/
def Case.run (c : Case) : Shown := c.pass (c.gate Src.decodeEnable decoder c.world.decodeScore OutcomeProof.Src.decodeUpdate)
  (c.gate Src.exploreEnable explorer c.world.exploreScore OutcomeProof.Src.exploreUpdate)

def post (id : Nat) (x : Option Float) (slot : Option Nat := none) (carousel := false) : Cand Float :=
  { post := { tweet_id := id, score := x, carousel_only := carousel }, slot }

def inf : Float := 1 / 0
def nan : Float := 0 / 0

/-! ## The theorems apply -/

theorem asks (c : Case) : Asks c.fields c.params c.knobs := by constructor <;> rfl
theorem blank (c : Case) : Blank c.world := ⟨rfl, rfl⟩
theorem laws : FloatLaws model := SelectorOrder.f64_laws _
theorem quiet {c : Case} (h : c.broken = false) : c.world.Quiet := by
  intro m l v n; simp [World.note, Case.world, h]
theorem selects (room : Nat) (q : TopKProof.Request Float) : TopKSelection.Laws (selector room) q fun _ => 0 :=
  ⟨laws, TopKSelection.total64 _, kernel_contracts.1, kernel_contracts.2.1, rfl, ⟨rfl, fun _ _ => rfl⟩⟩

/-- The stages of `Case.run` are those of the theorems. -/
theorem gates (c : Case) (cs : List (Cand Float)) :
    c.gate Src.decodeEnable decoder c.world.decodeScore OutcomeProof.Src.decodeUpdate (cs.map Cand.enc) = c.world.decodeTurn outside c.fields (.str "Scorer") cs ∧
    c.gate Src.exploreEnable explorer c.world.exploreScore OutcomeProof.Src.exploreUpdate (cs.map Cand.enc) = c.world.exploreTurn outside c.fields (.str "Scorer") cs := by
  constructor
  · rw [decodeTurn_eq _ _ (asks c)]; unfold Case.gate; rw [show model = c.world.fm from rfl, decodeEnable_run _ (asks c)]
    show (match (Res.ok (Val.bool c.decode) [] : Res Float (Val Float)) with | .ok (.bool true) _ => _ | .ok (.bool false) _ => _ | _ => _) = if c.decode then _ else _
    cases c.decode <;> rfl
  · rw [exploreTurn_eq _ _ (asks c)]; unfold Case.gate; rw [show model = c.world.fm from rfl, exploreEnable_run _ (asks c)]
    show (match (Res.ok (Val.bool c.explore) [] : Res Float (Val Float)) with | .ok (.bool true) _ => _ | .ok (.bool false) _ => _ | _ => _) = if c.explore then _ else _
    cases c.explore <;> rfl

/-- The ids in the order that the scorers choose. -/
def Case.chosen (c : Case) : List Nat := (c.world.pageOrder c.knobs c.posts).filterMap fun i => c.posts[i]?.map (·.post.tweet_id)

/-- `chosen`, with the sort that runs in the kernel. -/
def Case.computed (c : Case) : List Nat :=
  let by_ := isort (ixLE model (scores c.posts)) (List.range (scores c.posts).length)
  let picks := (isort slotLE (slotted (slots c.posts))).map (·.2)
  (if alreadyDecoded c.knobs c.posts then picks ++ by_.filter fun i => !picks.contains i
    else if c.explore then c.world.exploredOrder c.knobs c.posts by_ else by_).filterMap fun i => c.posts[i]?.map (·.post.tweet_id)

theorem chosen_eq {c : Case} (h : Clean model (scores c.posts)) : c.chosen = c.computed := by
  unfold Case.chosen Case.computed World.pageOrder decodeOrder
  rw [show c.world.fm = model from rfl, ranks_isort laws h, picked_isort]; rfl

instance (xs : List (Option Float)) : Decidable (Clean model xs) := by unfold Clean; infer_instance

/-! ## Page decode -/

def decode (posts : List (Cand Float)) : Case := { posts, decode := true }

/-- Post 3 has slot 0 and post 2 has slot 1. **The list keeps its order. Only the scores move**, and `select` shows 3, 2, 1. -/
theorem decode_run : (decode [post 1 (some 3), post 2 (some 2) (some 1), post 3 (some 1) (some 0)]).run =
    .posts [seen 1 (some 1), seen 2 (some 2), seen 3 (some 3)] [3, 2, 1] := by decide +kernel

/-- **Equal scores hide the decoded order.** Post 2 has slot 0 and is chosen first. Post 1 is selected first. -/
def tied : Case := decode [post 1 (some 2) (some 1), post 2 (some 2) (some 0)]
theorem tied_run : tied.run = .posts [seen 1 (some 2), seen 2 (some 2)] [1, 2] ∧ tied.chosen = [2, 1] ∧ Clean model (scores tied.posts) :=
  ⟨by decide +kernel, by rw [chosen_eq (by decide +kernel)]; decide +kernel, by decide +kernel⟩

/-- So does a missing score next to negative infinity: the comparison is the same. The two change places in memory. -/
theorem missing_run : (decode [post 1 none, post 2 (some (-inf)) (some 0)]).run = .posts [seen 1 (some (-inf)), seen 2 none] [1, 2] := by decide +kernel

/-- **A pick for the carousel only is not selected**, and it takes the best score with it. -/
theorem carousel_run : (decode [post 1 (some 3), post 2 (some 2), post 3 (some 1) (some 0) true]).run =
    .posts [seen 1 (some 2), seen 2 (some 1), seen 3 (some 3)] [1, 2] := by decide +kernel

/-- **A NaN makes the comparator no order.** Here the sort panics, which its contract allows. -/
theorem nan_run : (decode [post 1 (some 1) (some 0), post 2 (some nan), post 3 (some 2)]).run = .panicked := by decide +kernel

/-- Slots are only compared. They need not be small, dense or different, and ids are not looked at: here three posts have one id. -/
theorem slots_run : (decode [post 1 (some 3), post 2 (some 2) (some 4294967295), post 3 (some 1) (some 7)]).run =
      .posts [seen 1 (some 1), seen 2 (some 2), seen 3 (some 3)] [3, 2, 1] ∧
    (decode [post 5 (some 3), post 5 (some 1) (some 0), post 5 (some 2) (some 0)]).run =
      .posts [seen 5 (some 1), seen 5 (some 3), seen 5 (some 2)] [5, 5, 5] := ⟨by decide +kernel, by decide +kernel⟩

/-- Nothing to do: no slot, no post, or the switch is off. -/
theorem idle_run : (decode [post 1 (some 1), post 2 (some 2)]).run = .posts [seen 1 (some 1), seen 2 (some 2)] [2, 1] ∧ (decode []).run = .posts [] [] ∧
    ({ posts := [post 1 (some 3), post 2 (some 2) (some 0)] } : Case).run = .posts [seen 1 (some 3), seen 2 (some 2)] [1, 2] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A metric that panics takes the scorer with it. -/
theorem broken_run : ({ decode [post 1 (some 3), post 2 (some 2) (some 0)] with broken := true } : Case).run = .panicked := by decide +kernel

/-! ## Exploration -/

def explore (posts : List (Cand Float)) (draw : Float := 0.5) (topK : Nat := 64) : Case := { posts, explore := true, draw := fun _ => draw, topK }

/-- Two of four posts are drawn. The others keep their scores and get no probability. **Equal scores hide the drawn order too**: 3 is drawn
first and 2 is selected first. -/
def drawn3 : Case := explore [post 1 (some 1), post 2 (some 3), post 3 (some 3), post 4 (some 2)] 0.75 2
theorem explore_ties : drawn3.run = .posts [seen 1 (some 1), seen 2 (some 3) (some 1), seen 3 (some 3) (some 0.5), seen 4 (some 2)] [2, 3, 4, 1] ∧
    drawn3.chosen = [3, 2, 4, 1] ∧ Clean model (scores drawn3.posts) :=
  ⟨by decide +kernel, by rw [chosen_eq (by decide +kernel)]; decide +kernel, by decide +kernel⟩

/-- **A missing score ranks last but is drawn as 0**, so it can beat a negative one. Post 2 has no score, takes that of post 1 and is selected first. -/
theorem missing_wins : (explore [post 1 (some (-1)), post 2 none]).run = .posts [seen 1 none (some 1), seen 2 (some (-1)) (some 1)] [2, 1] := by decide +kernel

/-- **An infinite score breaks the draw.** All weights are NaN, so each round takes the last post that is left, whatever is drawn. The best
post ends up last of those in the pool, and every recorded probability is NaN. -/
theorem infinite_run : (explore [post 1 (some inf), post 2 (some 2), post 3 (some 1)]).run =
    .posts [seen 1 (some 1) (some nan), seen 2 (some 2) (some nan), seen 3 (some inf) (some nan)] [3, 2, 1] := by decide +kernel

/-- **Negative infinity can do that too**, once nothing else is left to draw. Posts 2 and 3 have it and are recorded with NaN. -/
theorem all_low_run : (explore [post 1 (some 1), post 2 (some (-inf)), post 3 (some (-inf))]).run =
    .posts [seen 1 (some 1) (some 1), seen 2 (some (-inf)) (some nan), seen 3 (some (-inf)) (some nan)] [1, 2, 3] := by decide +kernel

/-- A draw of exactly 0 takes the first post with whatever weight it has. Here that is 0, and so is the probability recorded for it. -/
theorem zero_draw : (explore [post 1 (some (-1)), post 2 none] 0).run = .posts [seen 1 (some (-1)) (some 0), seen 2 none (some 1)] [1, 2] := by decide +kernel

/-- Fewer than two posts to draw from: nothing changes. -/
theorem small_pool : (explore [post 1 (some 1), post 2 (some 3)] 0.75 1).run = .posts [seen 1 (some 1), seen 2 (some 3)] [2, 1] ∧
    (explore [post 1 (some 1), post 2 (some 3)] 0.75 0).run = .posts [seen 1 (some 1), seen 2 (some 3)] [2, 1] ∧
    (explore [post 1 (some 1)]).run = .posts [seen 1 (some 1)] [1] := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **With both switches on, a page with a slot is decoded and not explored.** Without a slot it is explored and not decoded. -/
theorem both_run : ({ explore [post 1 (some 3), post 2 (some 3), post 3 (some 1) (some 0)] 0.75 with decode := true } : Case).run =
      .posts [seen 1 (some 3), seen 2 (some 1), seen 3 (some 3)] [1, 3, 2] ∧
    ({ explore [post 1 (some 3), post 2 (some 3)] 0.75 with decode := true } : Case).run =
      .posts [seen 1 (some 3) (some 1), seen 2 (some 3) (some 0.5)] [1, 2] := ⟨by decide +kernel, by decide +kernel⟩

/-- A temperature that is NaN, zero or negative becomes the floor. -/
theorem temperatures : [nan, 0, -3, 0.2].map (fun t => (tau model t).toBits) = [1e-6, 1e-6, 1e-6, 0.2].map Float.toBits := by decide +kernel
end PageProof.Examples
