import RouteProof.Reader
import StageProof.Syntax

/-!
Which sources `PhoenixCandidatePipeline` holds, and what moves the cached posts, from the exact text.

`Activation.wiring` was written by a generator that resolves names outside Lean. `sourcesText` is one uninterrupted
piece of `build_with_clients`, from the first source to the end of the list. The kernel splits it into tokens with
the lexer of `Bridge/Syntax.lean` and reads which type each variable was built from and which variables the list
names. The reader takes no other text (`reader_strict`). `wired` looks these types up in `Activation.wiring`.
-/
namespace RouteProof
open Bridge (Rs Tok lex)
open Activation

-- Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0).
-- home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs, inside `build_with_clients`
def sourcesText : String := r##"        let phoenix_source = Box::new(PhoenixSource {
            phoenix_retrieval_client: phoenix_retrieval_client.clone(),
        });
        let phoenix_topics_source = Box::new(PhoenixTopicsSource {
            phoenix_retrieval_client: phoenix_retrieval_client.clone(),
        });
        let phoenix_moe_source = Box::new(PhoenixMOESource {
            phoenix_retrieval_client: phoenix_retrieval_client.clone(),
        });
        let popular_video_source = Box::new(PopularVideoSource {
            phoenix_retrieval_client,
        });
        let popular_posts_source = Box::new(PopularPostsSource { popular_posts });
        let thunder_source = Box::new(ThunderSource {
            thunder_client,
            thunder_capi_client,
        });
        let tweet_mixer_source = Box::new(TweetMixerSource { tweet_mixer_client });
        let core_data_hydrator = CoreDataCandidateHydrator::new(tes_client.clone()).await;
        let simclusters_source = Box::new(SimclustersSource::new(
            simclusters_ann_client,
            simclusters_ann_cache_client,
            core_data_hydrator.clone(),
        ));
        let sid_source = Box::new(SidSource::new(
            sid_retrieval_client,
            core_data_hydrator.clone(),
        ));
        let cached_posts_source = Box::new(CachedPostsSource);
        let sources: Vec<Box<dyn Source<ScoredPostsQuery, PostCandidate>>> = vec![
            thunder_source,
            popular_posts_source,
            tweet_mixer_source,
            simclusters_source,
            phoenix_source,
            phoenix_topics_source,
            phoenix_moe_source,
            popular_video_source,
            sid_source,
            cached_posts_source,
        ];"##

/-! ### The reader

It reads the whole text and refuses all it does not know, so nothing in the text can be passed over. -/

/-- The bracket that closes `t`. -/
def closer : Tok → Option Tok
  | .p '(' ' ' => some (.p ')' ' ')
  | .p '[' ' ' => some (.p ']' ' ')
  | .p '{' ' ' => some (.p '}' ' ')
  | _ => none

def closes (t : Tok) : Bool := t = .p ')' ' ' || t = .p ']' ' ' || t = .p '}' ' '

/-- The statements, without their `;`. `open_` holds the brackets that are to be closed, `now` the statement so far,
backwards. A bracket that does not fit, and tokens after the last `;`, give `none`. -/
def statements : List Tok → List Tok → List Tok → Option (List (List Tok))
  | [], [], [] => some []
  | _, _, [] => none
  | open_, now, t :: r =>
    if t = .p ';' ' ' ∧ open_ = [] then (statements [] [] r).map (now.reverse :: ·)
    else match closer t with
      | some c => statements (c :: open_) (t :: now) r
      | none => if closes t then (match open_ with
          | c :: open_ => if t = c then statements open_ (t :: now) r else none
          | [] => none)
        else statements open_ (t :: now) r

/-- What is left after the brackets `open_` are closed. -/
def after : List Tok → List Tok → Option (List Tok)
  | [], r => some r
  | _, [] => none
  | c :: open_, t :: r => match closer t with
    | some d => after (d :: c :: open_) r
    | none => if t = c then after open_ r else if closes t then none else after (c :: open_) r

/-- `T` if the tokens are `Box::new(T)`, `Box::new(T { .. })` or `Box::new(T::new(..))` and no more. -/
def boxed : List Tok → Option String
  | .id "Box" :: .p ':' ':' :: .id "new" :: .p '(' ' ' :: .id t :: r => do
    let end_ ← match r with
      | .p '{' ' ' :: r => after [.p '}' ' '] r
      | .p ':' ':' :: .id "new" :: .p '(' ' ' :: r => after [.p ')' ' '] r
      | r => some r
    if end_ = [.p ')' ' '] then some t else none
  | _ => none

/-- `let x = e` with one name and no type: `x`, and the type if `e` is a box. -/
def binding : List Tok → Option (String × Option String)
  | .kw 1 :: .id x :: .p '=' ' ' :: r => some (x, boxed r)
  | _ => none

/-- `let sources: Vec<Box<dyn Source<ScoredPostsQuery, PostCandidate>>> = vec![` -/
def listHead : List Tok :=
  [.kw 1, .id "sources", .p ':' ' ', .id "Vec", .p '<' ' ', .id "Box", .p '<' ' ', .kw 23, .id "Source", .p '<' ' ',
   .id "ScoredPostsQuery", .p ',' ' ', .id "PostCandidate", .p '>' ' ', .p '>' ' ', .p '>' ' ', .p '=' ' ', .id "vec",
   .p '!' ' ', .p '[' ' ']

/-- Names with a comma after each, then `]` as the last token. -/
def names : List Tok → Option (List String)
  | [.p ']' ' '] => some []
  | .id x :: .p ',' ' ' :: r => (names r).map (x :: ·)
  | _ => none

def listed (ts : List Tok) : Option (List String) :=
  if ts.take listHead.length = listHead then names (ts.drop listHead.length) else none

/-- **The types of the listed sources**, in list order. The text must be bindings of different names and then the list,
and each listed name must be bound to a box. -/
def sourceTypes (text : String) : Option (List String) := do
  let all ← statements [] [] (← lex 20000 false text.toList)
  let bound ← all.dropLast.mapM binding
  guard (bound.map (·.1)).Nodup
  (← listed (← all.getLast?)).mapM fun x => (look x bound).join

def wiredNames : Option (List String) := sourceTypes sourcesText

/-- The text names these ten types. -/
theorem wired_names : wiredNames = some ["ThunderSource", "PopularPostsSource", "TweetMixerSource", "SimclustersSource",
    "PhoenixSource", "PhoenixTopicsSource", "PhoenixMOESource", "PopularVideoSource", "SidSource", "CachedPostsSource"] := by
  decide +kernel

/-- Two sources, then `rest`. -/
def two (a b rest : String) : String :=
  "let a = Box::new(" ++ a ++ "); let b = Box::new(" ++ b ++
    "); let sources: Vec<Box<dyn Source<ScoredPostsQuery, PostCandidate>>> = " ++ rest

/-- **What the reader refuses.** The first two texts are right. Each of the others means something else in Rust, or
nothing, and gives no list at all. -/
theorem reader_strict :
    sourceTypes (two "A" "B::new(x, [y])" "vec![b, a,];") = some ["B", "A"] ∧
    sourceTypes (two "A { x: (y) }" "B // no\n" "vec![a,];") = some ["A"] ∧
    ∀ text ∈ [
      -- The list is changed after it was made, not made by `vec!`, or made inside something else.
      two "A" "B" "vec![a, b,].into_iter().rev().collect();", two "A" "B" "pick(vec![a, b,]);", two "A" "B" "other; vec![a, b,];",
      -- More text, less text, brackets that do not fit.
      two "A" "B" "vec![a, b,]; let sources = f(sources);", two "A" "B" "vec![a, b,]", two "A" "B" "vec![a, b,", two "A" "B" "vec![a, b,);",
      two "A" "B)" "vec![a, b,];", two "A" "(B" "vec![a, b,];", "", ";",
      -- An entry that is not a name, a name that is not bound, a missing comma.
      two "A" "B" "vec![a, b.clone(),];", two "A" "B" "vec![a, c,];", two "A" "B" "vec![a b,];", two "A" "B" "vec![a; 2];",
      -- A box around something else than one of the three forms.
      two "A" "Off(B)" "vec![a, b,];", two "A" "B::off(x)" "vec![a, b,];", two "A" "B {}.off()" "vec![a, b,];",
      two "A" "B).off(" "vec![a, b,];", two "A" "&B" "vec![a, b,];",
      -- A name bound twice, `mut`, a statement that binds nothing, a comment in the middle, a character.
      two "A" "B); let a = Box::new(C" "vec![a, b,];", two "A" "B); let mut c = Box::new(C" "vec![a, b,];",
      two "A" "B); swap(a, b" "vec![a, b,];", two "A" "B" "vec![a, /* b, */];", two "A" "B" "vec![a, 'b',];"],
      sourceTypes text = none := by decide +kernel

deriving instance DecidableEq for Component

/-- Every component of every pipeline, with the text of its `enable`. -/
def components : List Component := wiring.flatMap fun p => p.2.flatMap (·.2)

/-- **The wired sources**, in the order of the list in the text. -/
def wired : List Component := ((wiredNames.getD []).mapM fun n => components.find? (·.name == n)).getD []

/-- The generated table lists the same ten sources, in the same order. -/
theorem wired_eq : wired = phoenix "sources" ∧ wired.length = 10 := by decide +kernel

/-- **No other pipeline has `CachedPostsSource`**, so there is no second place where the routes could meet. -/
theorem cached_wired_once : (wiring.filter fun p => p.2.any fun s => s.2.any (·.name == "CachedPostsSource")).map (·.1) =
    ["PhoenixCandidatePipeline"] := by decide +kernel

/-- The cached posts are in one stage of it, once. -/
theorem cached_in_one_stage : (((look "PhoenixCandidatePipeline" wiring).getD []).map fun s =>
    (s.1, (s.2.filter (·.name == "CachedPostsSource")).length)).filter (·.2 != 0) = [("sources", 1)] := by decide +kernel

/-! ## What the ten sources read -/

/-- `free` is a value that may be anything at its place, such as a length or a decider. -/
def label : Ask → String
  | .field f => "query." ++ f
  | .switch p => p
  | .other _ => "free"

/-- **Every value that each `enable` reads**, with its helpers, in the order of the text. `reads_all` says that no
other value matters. All ten read the one field `has_cached_posts`. -/
theorem wired_reads : wired.map (fun c => (c.name, (reads c).map label)) = [
    ("ThunderSource", ["query.has_cached_posts"]),
    ("PopularPostsSource", ["query.has_cached_posts", "query.in_network_only", "EnablePopularPostsSource"]),
    ("TweetMixerSource", ["EnableTweetMixerSource", "query.in_network_only", "query.has_cached_posts"]),
    ("SimclustersSource", ["EnableSimclustersSource", "query.in_network_only", "query.has_cached_posts", "free", "free",
      "free", "free"]),
    ("PhoenixSource", ["EnablePhoenixSource", "query.topic_ids", "free", "free", "query.in_network_only",
      "query.has_cached_posts"]),
    ("PhoenixTopicsSource", ["query.topic_ids", "free", "free", "query.in_network_only", "query.has_cached_posts"]),
    ("PhoenixMOESource", ["EnablePhoenixMOESource", "EnableVideoCarouselMoeSource", "free", "EnableVideoCarousel",
      "query.video_carousel_hidden", "query.is_bottom_request", "query.video_carousel_eligible", "EnableSidSource",
      "query.topic_ids", "free", "free", "query.in_network_only", "query.has_cached_posts", "free"]),
    ("PopularVideoSource", ["EnableVideoCarouselPopularVideoSource", "free", "EnableVideoCarousel",
      "query.video_carousel_hidden", "query.is_bottom_request", "query.video_carousel_eligible", "query.in_network_only",
      "query.has_cached_posts"]),
    ("SidSource", ["EnableSidSource", "query.topic_ids", "free", "query.in_network_only", "query.has_cached_posts", "free",
      "free", "free", "free"]),
    ("CachedPostsSource", ["query.has_cached_posts"])] := by decide +kernel

/-! ## The cached posts -/

namespace Src
-- home-mixer/sources/cached_posts_source.rs
stage_item cachedSource r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<PostCandidate>, String> {
        Ok(query.cached_posts.clone())
    }"##

-- home-mixer/query_hydrators/cached_posts_query_hydrator.rs
rust_item cachedUpdate r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.cached_posts = hydrated.cached_posts;
        query.has_cached_posts = hydrated.has_cached_posts;
        query.rescore_cached_posts = hydrated.rescore_cached_posts;
        query.cached_critic_blob = hydrated.cached_critic_blob;
    }"##
end Src

/-- The field `f` of a body `Ok(query.f.clone())`. -/
def answersField : Rs → Option String
  | .fn _ _ _ b => go b
  | _ => none
where
  go : Rs → Option String
    | .cons a .nil | .blk a => go a
    | .call _ (.cons (.mcall (.field (.var "query") f) "clone" .nil .nil) .nil) => some f
    | _ => none

/-- `query.f = hydrated.g;`, for a body of such statements only. -/
def copies : Rs → Option (List (String × String))
  | .fn _ _ _ b => go b
  | _ => none
where
  go : Rs → Option (List (String × String))
    | .blk a => go a
    | .cons (.semi (.assign (.field (.var "query") f) (.field (.var "hydrated") g))) r => (go r).map ((f, g) :: ·)
    | .nil => some []
    | _ => none

/-- `CachedPostsSource` answers with the field `cached_posts`, and always with `Ok`. -/
theorem cached_source_text : answersField Src.cachedSource = some "cached_posts" := by decide +kernel

/-- `update` copies four fields, among them the flag that the ten sources read. -/
theorem cached_update_text : copies Src.cachedUpdate = some [("cached_posts", "cached_posts"),
    ("has_cached_posts", "has_cached_posts"), ("rescore_cached_posts", "rescore_cached_posts"),
    ("cached_critic_blob", "cached_critic_blob")] := by decide +kernel

end RouteProof
