import PartitionFilterProof.Thin

/-!
Made-up bodies that the reader refuses, and some that it reads and the analysis does not accept. None of them is upstream's.

`checks/PartitionFilters.py` makes such edits in each of the 19 published texts.
-/
set_option maxRecDepth 100000
namespace PartitionFilterProof.Examples

def body (s : String) : Option Code := readBody "candidates" s
def lexed (s : String) : Bool := (Bridge.lex (4 * Bridge.fuel) false s.toList).isSome

/-- The common form. -/
def plain : String := "FilterResult::partition(candidates, |c| c.author_id != 0)"
theorem plain_read : (body plain).map Code.returns = some false ∧ (body plain).isSome = true := by decide +kernel

/-- Each does something with the posts that has no form in `Code`. -/
def strange : List String := [
  -- another order
  "candidates.reverse(); FilterResult::partition(candidates, |c| c.author_id != 0)",
  "candidates.sort_by_key(|c| c.author_id); FilterResult::partition(candidates, |c| c.author_id != 0)",
  -- a post twice
  "FilterResult::partition(candidates.repeat(2), |c| c.author_id != 0)",
  "candidates.push(candidates[0].clone()); FilterResult::partition(candidates, |c| c.author_id != 0)",
  -- a field is written
  "for c in candidates.iter_mut() { c.author_id = 0; } FilterResult::partition(candidates, |c| c.author_id != 0)",
  "candidates[0].author_id = 0; FilterResult::partition(candidates, |c| c.author_id != 0)",
  "touch(&mut candidates); FilterResult::partition(candidates, |c| c.author_id != 0)",
  -- another function decides
  "helper(candidates)",
  "if self.off { return helper(candidates); } FilterResult::partition(candidates, |c| c.author_id != 0)",
  -- a branch with no form
  "match self.mode { 0 => FilterResult { kept: candidates, removed: vec![] }, _ => FilterResult::partition(candidates, |c| c.author_id != 0) }",
  "if self.off { FilterResult { kept: candidates, removed: vec![] } } else if self.on { FilterResult { kept: vec![], removed: candidates } } else { FilterResult { kept: candidates, removed: vec![] } }",
  -- a macro, an item and an unsafe block that could hide any of these
  "change!(candidates); FilterResult::partition(candidates, |c| c.author_id != 0)",
  "shuffle!(); FilterResult::partition(candidates, |c| c.author_id != 0)",
  "use other::FilterResult; FilterResult::partition(candidates, |c| c.author_id != 0)",
  "unsafe { change(); } FilterResult::partition(candidates, |c| c.author_id != 0)"]
/-- **They are refused**, and not because of a letter that the lexer does not know. -/
theorem strange_refused : strange.all lexed = true ∧ strange.all (fun s => (body s).isNone) = true := by decide +kernel

/-- The analysis on a body, and what the body gives for the posts 1 and 2 if the question keeps the second place only. -/
def judged (s : String) : Option (Bool × Option (List Nat × List Nat)) := (body s).map fun c =>
  let r : Read := ⟨"Made", "candidates", c⟩
  (r.thin, (r.exec (fun _ => ⟨false, fun i _ => i == 1, none⟩) [1, 2]).lists)

/-- The removed posts are put back behind the kept ones. -/
def putBack : String := "let (mut kept, removed): (Vec<_>, Vec<_>) = candidates.into_iter().partition(|c| c.author_id != 0); kept.extend(removed); FilterResult { kept, removed: Vec::new() }"
/-- **A filter made of partitions need not keep a sublist.** This one is read. It turns 1, 2 into 2, 1, and the analysis does not accept it. -/
theorem put_back : judged putBack = some (false, some ([2, 1], [])) ∧ ¬([2, 1] : List Nat).Sublist [1, 2] := by decide +kernel
/-- A result that has a name first. -/
theorem named : judged "let (kept, removed): (Vec<_>, Vec<_>) = candidates.into_iter().partition(|c| c.author_id != 0); let all = FilterResult { kept, removed }; all" =
    some (true, some ([2], [1])) := by decide +kernel
/-- **The analysis does not say which posts are kept.** With the two lists swapped the kept posts are those that the question rejected. They are a sublist too. -/
theorem swapped : judged "let (kept, removed): (Vec<_>, Vec<_>) = candidates.into_iter().partition(|c| c.author_id != 0); FilterResult { kept: removed, removed: kept }" =
    some (true, some ([1], [2])) := by decide +kernel

/-! ## A whole `impl` -/

def one : String := "impl Filter<ScoredPostsQuery, PostCandidate> for Made { fn filter(&self, query: &ScoredPostsQuery, candidates: Vec<PostCandidate>,) -> FilterResult<PostCandidate> { FilterResult::partition(candidates, |c| c.author_id != 0) } }"
def two : String := "impl Filter<ScoredPostsQuery, PostCandidate> for Made { fn enable(&self, query: &ScoredPostsQuery) -> bool { false } fn filter(&self, query: &ScoredPostsQuery, candidates: Vec<PostCandidate>,) -> FilterResult<PostCandidate> { FilterResult::partition(candidates, |c| c.author_id != 0) } }"
/-- These filters replace `Filter::run`, so their `filter` is never called. -/
def own : List String := [
  "impl Filter<ScoredPostsQuery, PostCandidate> for Made { fn run(&self, query: &ScoredPostsQuery, candidates: Vec<PostCandidate>) -> FilterResult<PostCandidate> { helper(candidates) } fn filter(&self, query: &ScoredPostsQuery, candidates: Vec<PostCandidate>,) -> FilterResult<PostCandidate> { FilterResult::partition(candidates, |c| c.author_id != 0) } }",
  "impl Filter<ScoredPostsQuery, PostCandidate> for Made { fn enable(&self, query: &ScoredPostsQuery) -> bool { false } fn run(&self, query: &ScoredPostsQuery, candidates: Vec<PostCandidate>) -> FilterResult<PostCandidate> { helper(candidates) } fn filter(&self, query: &ScoredPostsQuery, candidates: Vec<PostCandidate>,) -> FilterResult<PostCandidate> { FilterResult::partition(candidates, |c| c.author_id != 0) } }"]
/-- The last parameter has a comma after it in all published texts, as `rustfmt` writes it. Without one the text is refused. -/
def bare : String := "impl Filter<ScoredPostsQuery, PostCandidate> for Made { fn filter(&self, query: &ScoredPostsQuery, candidates: Vec<PostCandidate>) -> FilterResult<PostCandidate> { FilterResult::partition(candidates, |c| c.author_id != 0) } }"
theorem whole : (readImpl one).map (·.name) = some "Made" ∧ (readImpl two).map (·.name) = some "Made" ∧ own.all lexed = true ∧ own.all (fun s => (readImpl s).isNone) = true ∧
    readImpl bare = none := by decide +kernel
end PartitionFilterProof.Examples
