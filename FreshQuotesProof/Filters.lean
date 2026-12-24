import EarlySelectionProof.Examples
import FreshQuotesProof.Run

/-!
The two posts of `Run.lean` at the filters that remove copies.

The filters run before any score exists, on the encoding of `EarlySelectionProof/Posts.lean`. It lists the fields of a `PostCandidate` in another order than `Run.lean`, so the values of the two files are not equal.
`same_fields` says that they agree in the ids, the network, the quoted id and the missing scores. No theorem joins the filters and the scorer in one run.
-/
namespace FreshQuotesProof
open Bridge SelectorProof
open PageProof (queryV)
open FiveProof (Whole)
open EarlySelectionProof (Early Came firsts filterV dropFn retweetFn drop_run retweet_run firsts_all firsts_came dropName retweetName)
open EarlySelectionProof.Examples (Case idOf three)
open ForYou.Scoring (Post')
open RequestPathProof (Extras)
open LocalValueProof.Witness (pow)
open Bridge.Machine (f64)
set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## 1. The posts before the filters -/

/-- A post with a quote as the hydrators leave it, with this served type. It has no predictions and no scores yet. -/
def arrived (p : Post' Float × Extras Float) (served : String) : Whole Float where
  post := { post := { tweet_id := p.1.tweet_id, author_id := p.1.author_id, in_reply_to_tweet_id := p.1.in_reply_to, retweeted_tweet_id := p.1.retweeted
                      rest := [("conversation_id", optV u64 none), ("in_network", optV boolV p.1.in_network), ("served_type", optV ctorV (some served)), ("ancestors", .list []),
                        ("quoted_tweet_id", optV u64 p.2.quoted)] }
            marks := { scores := {} } }
  more := { sources := [{ served := served }] }
  rest_ok := by simp
def early (p : Post' Float × Extras Float) (served : String) : Early Float :=
  ⟨arrived p served, { in_network := p.1.in_network, served_type := some served }, by constructor <;> rfl⟩

/-- Post 1 from `ThunderSource` and post 2 from `PhoenixSource`. -/
def arrivals : List (Early Float) := [early (near (f64 pow), quoting) "ServedType::ForYouInNetwork", early (far (f64 pow), quoting) "ServedType::ForYouPhoenixRetrieval"]
/-- The same two posts as **reposts** of 99. -/
def reposts : List (Early Float) := [early ({ near (f64 pow) with retweeted := some 99 }, {}) "ServedType::ForYouInNetwork",
  early ({ far (f64 pow) with retweeted := some 99 }, {}) "ServedType::ForYouPhoenixRetrieval"]
/-- Post 1 from two sources. -/
def twice : List (Early Float) := [early (near (f64 pow), quoting) "ServedType::ForYouInNetwork", early (near (f64 pow), quoting) "ServedType::ForYouPhoenixRetrieval"]

/-- **The fields in which these posts are those of the run.** -/
theorem same_fields : ∀ name ∈ ["tweet_id", "author_id", "in_reply_to_tweet_id", "retweeted_tweet_id", "in_network", "quoted_tweet_id", "weighted_score", "score"],
    arrivals.map (fun e => fieldV name e.enc) = cands.map (fun c => fieldV name c.enc) := by
  intro name m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## 2. The filters -/

/-- **Different ids and different originals pass both filters**, for any posts, any query and any float model. The second filter gets what the first one kept. A post comes out equal in every field except
`retrieval_sources`. What two posts quote has no part in it. -/
theorem all_pass {F : Type} (fm : FloatModel F) (fs : List (String × Val F)) (s : Env F) (cs : List (Early F)) (ids : (cs.map Early.id).Nodup) (originals : (cs.map Early.original).Nodup) :
    ∃ a b : List (Early F), dropFn fm [.val me, .val (queryV fs), .val (.list (cs.map Early.enc))] s = .ok (filterV (a, [])) s ∧
      retweetFn fm [.val me, .val (queryV fs), .val (.list (a.map Early.enc))] s = .ok (filterV (b, [])) s ∧ b.map Early.bare = cs.map Early.bare := by
  obtain ⟨a1, a2⟩ := firsts_all Early.id Whole.id (fun _ => rfl) cs ids
  have came : Came cs (firsts Early.id cs).1 := firsts_came Early.id Whole.id (fun _ => rfl) cs
  obtain ⟨b1, b2⟩ := firsts_all Early.original Whole.original (fun _ => rfl) (firsts Early.id cs).1 (came.originals originals)
  have h1 : firsts Early.id cs = ((firsts Early.id cs).1, []) := Prod.ext rfl a2
  have h2 : firsts Early.original (firsts Early.id cs).1 = ((firsts Early.original (firsts Early.id cs).1).1, []) := Prod.ext rfl b2
  refine ⟨(firsts Early.id cs).1, (firsts Early.original (firsts Early.id cs).1).1,
    (drop_run fm fs cs s).trans (congrArg (fun r => Res.ok (filterV r) s) h1), (retweet_run fm fs _ s).trans (congrArg (fun r => Res.ok (filterV r) s) h2), b1.trans a1⟩

/-- The two quotes are such posts. -/
theorem arrivals_differ : (arrivals.map Early.id).Nodup ∧ (arrivals.map Early.original).Nodup := by decide +kernel

/-! ## 3. Runs by the kernel -/

def quotedIn (v : Val Float) : Nat := match fieldV "quoted_tweet_id" v with | some (.some (.int _ n)) => n.toNat | _ => 0
/-- These filters, one after the other, on these posts, with the query of `EarlySelectionProof.Examples`: id and quoted id of what is kept, and of what is removed. -/
def through (names : List String) (es : List (Early Float)) : Option (List (Nat × Nat) × List (Nat × Nat)) :=
  (names.foldl ({ rows := [] } : Case).step (some (es.map Early.enc, []))).map fun r => (r.1.map fun v => (idOf v, quotedIn v), r.2.map fun v => (idOf v, quotedIn v))

/-- **Both quotes pass the three filters** that `EarlySelection.lean` runs, `OONRetweetReplyFilter` among them, and still have the quoted id. Two reposts of the same post do not both pass, and neither do two
copies of one post. -/
theorem three_pass : through three arrivals = some ([(1, 99), (2, 99)], []) ∧ through [dropName, retweetName] reposts = some ([(1, 0)], [(2, 0)]) ∧
    through [dropName] twice = some ([(1, 99)], [(1, 99)]) := by decide +kernel

end FreshQuotesProof
