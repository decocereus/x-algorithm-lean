import HistoryProof.Link
import TopicHierarchyProof.Context

/-!
# The trees, built again from the tables

Each `_shape` theorem says that a parsed text is the tree built from the tables that `Context.lean` read from it. The kernel checks the equations. So nothing in the text of
`category_ids` or `supertopic` is left out of its table, and a changed text breaks the theorem or changes the table with it. `found_names` says that every name in the
three lists is a constant of the block.
-/
namespace TopicHierarchy
open Bridge
open TopicFilter (idV)
variable {F : Type}

/-! ## Building trees -/

def constantsOf : List (String × Int) → Rs
  | [] => .nil
  | e :: r => .cons (.const e.1 (.ty "i64" .nil) (.int e.2.toNat "")) (constantsOf r)

def pathsOf : List String → Rs
  | [] => .nil
  | n :: r => .cons (.path n) (pathsOf r)

/-- `it' == Self::A` -/
def same (n : String) : Rs := .bin "==" (.var "it'") (.path n)
/-- `it' == Self::A || it' == Self::B || ..` -/
def test : List String → Rs
  | [] => .bool false
  | n :: r => r.foldl (fun g m => .or g (same m)) (same n)

/-- One arm for each row, and `_ => d` at the end. -/
def armsOf {β : Type} (tree : β → Rs) (d : Rs) : List (List String × β) → Rs
  | [] => .cons (.arm .wild .nil d) .nil
  | r :: rs => .cons (.arm (.var "it'") (test r.1) (tree r.2)) (armsOf tree d rs)

/-- `Some(&[..])` -/
def someOf (ns : List String) : Rs := .call (.path "Some") (.cons (.addr (.arr (pathsOf ns))) .nil)
/-- `A` or `{ A }` -/
def nameOf : Bool × String → Rs
  | (false, n) => .path n
  | (true, n) => .blk (.cons (.path n) .nil)

/-! ## The parts of the texts -/

def idTy : Rs := .ty "i64" .nil
def setTy : Rs := .ty "HashSet" (.cons idTy .nil)
/-- `Option<&'static [i64]>` -/
def listTy : Rs := .ty "Option" (.cons (.addr (.arr (.cons idTy .nil))) .nil)
def idParam : Rs := .cons (.param (.var "topic_id") idTy) .nil
def setParam : Rs := .cons (.param (.var "topic_ids") (.addr setTy)) .nil

def categoryNames : List (List String × List String) := categoryRows (matchArms Src.category)
def supertopicNames : List (List String × Bool × String) := supertopicRows (matchArms Src.supertopic)

def categoryBody : Rs := .blk (.cons (.mtch (.var "topic_id") (armsOf someOf (.path "None") categoryNames)) .nil)
def supertopicBody : Rs := .blk (.cons (.mtch (.var "topic_id") (armsOf nameOf (.var "topic_id") supertopicNames)) .nil)
def resolveFirstBody : Rs := .blk (.cons (.var "topic_id") .nil)

/-- `expanded.insert(x)` -/
def insertTree (x : String) : Rs := .mcall (.var "expanded") "insert" .nil (.cons (.var x) .nil)
/-- `{ expanded.insert(x); }` -/
def insertBlock (x : String) : Rs := .blk (.cons (.semi (insertTree x)) .nil)
/-- `Self::category_ids(x)` -/
def categoryCall (x : String) : Rs := .call (.var "Self::category_ids") (.cons (.var x) .nil)
def somePat : Rs := .call (.path "Some") (.cons (.var "ids") .nil)
def expandArms : Rs :=
  .cons (.arm somePat .nil (.blk (.cons (.forE (.var "id") (.var "ids") (insertBlock "id")) .nil))) (.cons (.arm (.path "None") .nil (insertBlock "topic_id")) .nil)
/-- One turn of the loop. -/
def expandTurn : Rs := .blk (.cons (.mtch (categoryCall "topic_id") expandArms) .nil)
def expandBody : Rs :=
  .blk (.cons (.letS (.bindMut "expanded") .nil (.call (.var "HashSet::new") .nil) .nil)
    (.cons (.forE (.var "topic_id") (.mcall (.var "topic_ids") "visited'" .nil .nil) expandTurn) (.cons (.var "expanded") .nil)))

def productionBody : Rs :=
  .blk (.cons (.letS (.var "all_client_topics") setTy (.mcall (.arr (pathsOf (askedNames Src.production))) "into" .nil .nil) .nil)
    (.cons (.call (.var "Self::expand") (.cons (.addr (.var "all_client_topics")) .nil)) .nil))

def supertopicArms : Rs :=
  .cons (.arm somePat .nil (.mcall (.mcall (.mcall (.var "ids") "iter" .nil .nil) "copied" .nil .nil) "collect" .nil .nil))
    (.cons (.arm (.path "None") .nil (.mcall (.arr (.cons (.var "st") .nil)) "into" .nil .nil)) .nil)
def expandSupertopicBody : Rs :=
  .blk (.cons (.letS (.var "st") .nil (.call (.var "Self::supertopic") (.cons (.var "topic_id") .nil)) .nil)
    (.cons (.mtch (categoryCall "st") supertopicArms) .nil))

/-! ## The equations -/

/-- Every item of the first text is a line `const A: i64 = n;`. -/
theorem constants_shape : Src.constants = constantsOf named := by kernel_rfl
theorem category_shape : Src.category = .fn "category_ids" idParam listTy categoryBody := by kernel_rfl
theorem expand_shape : Src.expand = .fn "expand" setParam setTy expandBody := by kernel_rfl
theorem production_shape : Src.production = .fn "all_production_topic_ids" .nil setTy productionBody := by kernel_rfl
theorem resolveFirst_shape : Src.resolveFirst = .fn "resolve_first" idParam idTy resolveFirstBody := by kernel_rfl
theorem supertopic_shape : Src.supertopic = .fn "supertopic" idParam idTy supertopicBody := by kernel_rfl
theorem expandSupertopic_shape : Src.expandSupertopic = .fn "expand_supertopic" idParam setTy expandSupertopicBody := by kernel_rfl

/-! ## The names -/

/-- Every name in `category_ids`, `supertopic` and `all_production_topic_ids`. -/
def usedNames : List String :=
  (categoryNames.flatMap fun r => r.1 ++ r.2) ++ (supertopicNames.flatMap fun r => r.1 ++ [r.2.2]) ++ askedNames Src.production

/-- Each of them is found among the constants, under that name. -/
theorem found_names : (usedNames.map fun n => (found n).map fun e => e.1) = usedNames.map some := by kernel_rfl
theorem found_none : found "None" = none := by kernel_rfl

theorem found_name {n : String} (h : n ∈ usedNames) : found n = some (n, value n) := by
  have e : ((found n).map fun e => e.1) = some n := List.map_inj_left.mp found_names n h
  unfold value
  cases g : found n with
  | none =>
    rw [g] at e
    exact nomatch (show (none : Option String) = some n from e)
  | some p =>
    obtain ⟨m, k⟩ := p
    rw [g] at e
    rw [show m = n from Option.some.inj e] <;> rfl

theorem seek_assoc (n : String) (k : Int) (l : List (String × Int)) (h : seek (code n) l = some (n, k)) : assoc n (l.map constantV) = some (idV (F := F) k) := by
  induction l with
  | nil => exact nomatch (show (none : Option (String × Int)) = some (n, k) from h)
  | cons e r ih =>
    obtain ⟨m, j⟩ := e
    show (if m = n then some (idV j) else assoc n (r.map constantV)) = some (idV (F := F) k)
    have step : (if code m == code n then some (m, j) else seek (code n) r) = some (n, k) := h
    cases c : code m == code n with
    | true =>
      rw [c] at step
      have both := Prod.mk.inj (Option.some.inj (show some (m, j) = some (n, k) from step))
      rw [ite_eq_left both.1, both.2]
    | false =>
      rw [c] at step
      have ne : m ≠ n := fun g => by
        rw [g, beq_self_eq_true] at c
        exact Bool.noConfusion c
      exact (ite_eq_right ne).trans (ih (show seek (code n) r = some (n, k) from step))

/-- What `Bridge.eval` finds for a name in the texts. -/
theorem known {n : String} (h : n ∈ usedNames) : assoc n (constantsV (F := F)) = some (idV (value n)) ∧ n ≠ "None" := by
  refine ⟨seek_assoc n (value n) named (found_name h), fun e => ?_⟩
  have g := found_name h
  rw [e, found_none] at g
  exact nomatch g

theorem category_used {r : List String × List String} (h : r ∈ categoryNames) {n : String} (m : n ∈ r.1 ++ r.2) : n ∈ usedNames :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, h, m⟩))
theorem supertopic_used {r : List String × Bool × String} (h : r ∈ supertopicNames) {n : String} (m : n ∈ r.1 ++ [r.2.2]) : n ∈ usedNames :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, h, m⟩))
theorem asked_used {n : String} (h : n ∈ askedNames Src.production) : n ∈ usedNames := List.mem_append_right _ h

end TopicHierarchy
