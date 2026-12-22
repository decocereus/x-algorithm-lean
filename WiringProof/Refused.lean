import WiringProof.Eval

/-!
What the reader takes from a small pipeline, and what it refuses.

`plain` is a constructor and an `impl` as the published ones are. Each line of `changed` edits one of them so that
Rust would build or run something else, and the reader sees the change. Each line of `refused` and of
`refused_impl` edits them in a way that the reader does not follow, and it gives nothing. So no such text can pass
for another one. `checks/PipelineWiring.py` makes edits of the same kinds in the published files.
-/
namespace WiringProof.Refused
open Bridge (Rs)

def signature : String := "pub fn new(a: Arc<dyn A>) -> Self "

def head : String := "impl CandidatePipeline<ScoredPostsQuery, PostCandidate> for P "

def before : String := "
  fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] { &self.query_hydrators }
  fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, PostCandidate>>] { &self.sources }
  fn hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] { &[] }
  fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>] { &[] }
  fn selector(&self) -> &dyn Selector<ScoredPostsQuery, PostCandidate> { &self.selector }
  fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] { &[] }
  fn post_selection_filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &[] }
  fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, PostCandidate>>>> { Arc::clone(&self.side_effects) }"

def filters : String := "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }"
def size : String := "fn result_size(&self) -> usize { params::RESULT_SIZE }"

/-- The reader on a constructor body and the end of an `impl`. Characters, since the kernel is slow at gluing strings. -/
def reads (body last : List Char) : Option Wiring :=
  let parse := fun s : List Char => match Bridge.lex (4 * Bridge.fuel) false s with
    | some ts => (match anItem ts with | .ok r [] => some r | _ => none)
    | none => none
  (parse (signature.toList ++ body)).bind fun b =>
    (parse (head.toList ++ '{' :: before.toList ++ last ++ ['}'])).bind fun i => wire ⟨"P", b, i, config.map fun (n, e) => ("params::" ++ n, e)⟩

/-- The constructor body `s` with the plain getters. -/
def build (s : String) : Option Wiring := reads s.toList (filters.toList ++ size.toList)

/-- The end `s` of the `impl` with the plain constructor. -/
def rest (s : String) : Option Wiring :=
  reads "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q]; Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }".toList s.toList

def made (t how : String) (vs : List Built) : Built := .made t how (vs.foldr .cons .nil)
def shared : Built := .arg "a" (.ty "Arc" (.cons (.ty "dyn" (.cons (.ty "A" .nil) .nil)) .nil))

def plain : Wiring where
  name := "P"
  query := [made "Hy" "new" [shared]]
  dependent := []
  sources := [made "So" "" []]
  hydrators := []
  spawned := none
  filters := [made "Fa" "" [], made "Gb" "" []]
  scorers := []
  selector := made "Tk" "" []
  post := []
  postFilters := []
  effects := [made "Ef" "" []]
  size := 35
  retain := .always

/-- `Box`, `Arc`, clones and names of variables do not matter. -/
theorem plain_read : [build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    build "{ let q = Hy::new(Arc::clone(&a)); let query_hydrators: Vec<Box<dyn QueryHydrator<ScoredPostsQuery>>> = vec![Box::new(q)];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE }"].all (· == some plain) = true := by decide +kernel

theorem changed : [
    (build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Gb), Box::new(Fa)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }", { plain with filters := [made "Gb" "" [], made "Fa" "" []] }),
    (build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }", { plain with filters := [made "Fa" "" []] }),
    (build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb), Box::new(Fa)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }", { plain with filters := [made "Fa" "" [], made "Gb" "" [], made "Fa" "" []] }),
    (build "{ let q = Box::new(Hy::old(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }", { plain with query := [made "Hy" "old" [shared]] }),
    (build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q]; let query_hydrators = vec![];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }", { plain with query := [] })].all (fun (r, w) => r == some w) = true := by decide +kernel

theorem changed_impl : [
    (rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &[] }fn result_size(&self) -> usize { params::RESULT_SIZE }", { plain with filters := [] }),
    (rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::FOR_YOU_MAX_RESULT_SIZE }", { plain with size := 48 }),
    (rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE }fn retain_retrieved_candidates(&self, query: &ScoredPostsQuery) -> bool { query.is_debug_request }", { plain with retain := .field "is_debug_request" }),
    (rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE }fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] { &self.query_hydrators }", { plain with dependent := plain.query }),
    (rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE }fn spawned_hydrators(&self, _query: &ScoredPostsQuery) -> Option<Arc<Vec<Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>>>> { Some(Arc::clone(&self.side_effects)) }", { plain with spawned := some plain.effects })].all (fun (r, w) => r == some w) = true := by decide +kernel

theorem refused : [
    -- An attribute on an element
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![#[cfg(test)] Box::new(Fa), Box::new(Gb)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- A variable that changes
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q]; let mut filters = vec![Box::new(Fa)]; Self { query_hydrators, sources: vec![Box::new(So)], filters, selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- `push`
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q]; query_hydrators.push(Box::new(Fa)); Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- `if`
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: if flag { vec![Box::new(Fa)] } else { vec![] }, selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- A condition on an element
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(if flag { Fa } else { Gb })], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- A closure
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q]; let f = |x| x; Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- `collect`
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa)].into_iter().collect(), selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- `reversed`
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb)].reversed(), selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- A repeated element
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa); 2], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- A chain
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: [a, b].concat(), selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- A name without a value
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: other, selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- The rest from another struct
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, ..Self::base() } }",
    -- Another struct
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Other { query_hydrators, sources: vec![Box::new(So)], filters: vec![], selector: Tk, side_effects: Arc::new(vec![]) } }",
    -- A missing field
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- An early return
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q]; return Self::base(); Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } }",
    -- Text after the end
    build "{ let q = Box::new(Hy::new(a)); let query_hydrators = vec![q];  Self { query_hydrators, sources: vec![Box::new(So)], filters: vec![Box::new(Fa), Box::new(Gb)], selector: Tk, side_effects: Arc::new(vec![Box::new(Ef)]) } } }"].all (·.isNone) = true := by decide +kernel

theorem refused_impl : [
    -- No `filters`
    rest "fn result_size(&self) -> usize { params::RESULT_SIZE }",
    -- Two of a getter
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE }",
    -- A getter with a condition
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { if self.on { &self.filters } else { &[] } }fn result_size(&self) -> usize { params::RESULT_SIZE }",
    -- Part of a list
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters[1..] }fn result_size(&self) -> usize { params::RESULT_SIZE }",
    -- A number that is no constant of `params`
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { 35 }",
    -- An unknown constant
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::OTHER }",
    -- A limit from the query
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE } fn result_size_for(&self, query: &ScoredPostsQuery) -> usize { query.limit }",
    -- A `finalize` that does something
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE }fn finalize(&self, _query: &ScoredPostsQuery, selected: &mut Vec<PostCandidate>) { selected.clear(); }",
    -- Another method of the trait
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE }fn name(&self) -> &'static str { self.label }",
    -- Another `execute_stages`
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE }async fn execute_stages(&self, query: ScoredPostsQuery) -> X { x }",
    -- Hydrators spawned on some queries
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE }fn spawned_hydrators(&self, query: &ScoredPostsQuery) -> Option<X> { query.on.then(|| self.x) }",
    -- An attribute on a getter
    rest "fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }#[cfg(test)] fn result_size(&self) -> usize { params::RESULT_SIZE }",
    -- An attribute in front of the last getter
    rest "#[cfg(test)] fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }fn result_size(&self) -> usize { params::RESULT_SIZE }"].all (·.isNone) = true := by decide +kernel

end WiringProof.Refused
