import ContentProof.Repeat

/-! What a pass does with a post that is no repeat: its keys are added to the sets. -/
namespace ContentProof
open Bridge
open ForYou.Scoring (Arith RankCand Payload)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α]


/-- `if k != 0 { set.insert(k); }` -/
def addId (s : List Nat) (k : Nat) : List Nat := if k = 0 then s else addNew s k
def addMd5 (s : List String) (k : String) : List String := if k = "" then s else if s.contains k then s else s ++ [k]

/-- The state after a post that is no repeat. -/
def State.keep (t : State α) (md5 : Bool) (c : RankCand α) : State α := { t with
  posts := (list (·.source_post_ids) c).foldl addId (addId (addId t.posts (own c)) (quotedOf c))
  media := (list (·.media_ids) c).foldl addId t.media
  md5s := if md5 then (list (·.md5s) c).foldl addMd5 t.md5s else t.md5s }

variable (fm : FloatModel α) (q P : Val α) (md5 : Bool) (o : List (Val α)) (t : State α) (v pv : Val α) (c : RankCand α) (r i : Nat) (b b' b'' : Bool)

def add1 : Rs := reduced% headS adds
def add2 : Rs := reduced% headS (dropS 1 adds)
def add3 : Rs := reduced% headS (dropS 2 adds)
def add4 : Rs := reduced% headS (dropS 3 adds)
def add5 : Rs := reduced% headS (dropS 4 adds)
theorem adds_parts : adds = .cons add1 (.cons add2 (.cons add3 (.cons add4 (.cons add5 .nil)))) := rfl

theorem own_added : eval (library fm) add1 (testEnv q P md5 o t v pv c r i b b' b'') =
    .ok .unit (testEnv q P md5 o { t with posts := addId t.posts (own c) } v pv c r i b b' b'') := by
  simp only [testEnv, rowEnv]
  generalize own c = w
  by_cases h : w = 0 <;> simp [rust, add1, library, State.env, is_zero, h, addId]

theorem quoted_added : eval (library fm) add2 (testEnv q P md5 o t v pv c r i b b' b'') =
    .ok .unit (testEnv q P md5 o { t with posts := addId t.posts (quotedOf c) } v pv c r i b b' b'') := by
  have z := quoted_cases c
  simp only [testEnv, rowEnv]
  generalize quotedOf c = w at z ⊢
  generalize (quotedV c : Val α) = zv at z ⊢
  rcases z with rfl | ⟨rfl, rfl⟩
  · by_cases h : w = 0 <;> simp [rust, add2, library, State.env, is_zero, h, addId]
  · simp [rust, add2, library, State.env, addId]

/-- A loop that adds each element to one of the sets. -/
theorem add_loop {β γ : Type} (f : Val α → Env α → Res α (Val α)) (e : β → Val α) (put : γ → β → γ) (at' : γ → Env α)
    (h : ∀ g x, ∃ v, f (e x) (at' g) = .ok v (at' (put g x))) (l : List β) (g : γ) : forLoop f (l.map e) (at' g) = .ok .unit (at' (l.foldl put g)) := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih => obtain ⟨v, h1⟩ := h g x; simp only [List.map_cons, forLoop, h1, List.foldl_cons]; exact ih _

theorem sources_added : eval (library fm) add3 (testEnv q P md5 o t v pv c r i b b' b'') =
    .ok .unit (testEnv q P md5 o { t with posts := (list (·.source_post_ids) c).foldl addId t.posts } v pv c r i b b' b'') := by
  have := add_loop (e := u64) (put := addId) (at' := fun g => testEnv q P md5 o { t with posts := g } v pv c r i b b' b'') (l := list (·.source_post_ids) c) (g := t.posts)
  simp [add3, eval, find, iterOf, bindPat, testEnv, rowEnv] at this ⊢
  apply this
  intro g k
  by_cases h : k = 0 <;> simp [rust, library, State.env, is_zero, h, addId]

theorem media_added : eval (library fm) add4 (testEnv q P md5 o t v pv c r i b b' b'') =
    .ok .unit (testEnv q P md5 o { t with media := (list (·.media_ids) c).foldl addId t.media } v pv c r i b b' b'') := by
  have := add_loop (e := u64) (put := addId) (at' := fun g => testEnv q P md5 o { t with media := g } v pv c r i b b' b'') (l := list (·.media_ids) c) (g := t.media)
  simp [add4, eval, find, iterOf, bindPat, testEnv, rowEnv] at this ⊢
  apply this
  intro g k
  by_cases h : k = 0 <;> simp [rust, library, State.env, is_zero, h, addId]

theorem insert_str (pl : Option (Place α)) (xs : List String) (x : String) (s : Env α) (h : x ≠ "") : MM.insert fm pl (.set (xs.map .str)) [.val (.str x)] s =
    .ok (.set ((addMd5 xs x).map .str), .bool !xs.contains x) s := by
  simp only [MM.insert, str_contains, addMd5, h, ite_false]
  cases xs.contains x <;> simp

theorem md5s_added : eval (library fm) add5 (testEnv q P md5 o t v pv c r i b b' b'') =
    .ok .unit (testEnv q P md5 o { t with md5s := if md5 then (list (·.md5s) c).foldl addMd5 t.md5s else t.md5s } v pv c r i b b' b'') := by
  cases md5 with
  | false => simp [rust, add5, library, rowEnv, State.env]
  | true =>
    have := add_loop (e := .str) (put := addMd5) (at' := fun g => testEnv q P true o { t with md5s := g } v pv c r i b b' b'') (l := list (·.md5s) c) (g := t.md5s)
    simp [add5, eval, find, iterOf, bindPat, testEnv, rowEnv, State.env, Res.pop, popTo, asBool, stmts] at this ⊢
    rw [this]
    · simp [Res.pop, popTo]
    · intro g k
      by_cases h : k = "" <;> simp [rust, library, isEmpty, State.env, h, addMd5, insert_str, str_keys]

/-- The keys of the post go into the sets, and nothing else changes. -/
theorem adds_run : stmts (library fm) adds (testEnv q P md5 o t v pv c r i b b' b'') = .ok .unit (testEnv q P md5 o (t.keep md5 c) v pv c r i b b' b'') := by
  rw [adds_parts, seq rfl, own_added, bind_ok, seq rfl, quoted_added, bind_ok, seq rfl, sources_added, bind_ok, seq rfl, media_added, bind_ok, last rfl, md5s_added]
  rfl

end ContentProof
