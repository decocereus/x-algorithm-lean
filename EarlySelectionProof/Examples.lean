import EarlySelectionProof.Request
import FiveProof.Examples

/-!
Made-up posts on which the kernel runs the parsed filters. They show what can happen, and not how often it does.
-/
namespace EarlySelectionProof.Examples
open Bridge SelectorProof
open FiveProof (Whole Outer queryFields)

abbrev V := Val Float

/-! ## The posts -/

structure Row where
  id : Nat
  repost : Option Nat := none
  reply : Option Nat := none
  author : Nat := 1
  kind : Kind := {}
  /-- The served type of each retrieval source. -/
  sources : List String := []

/-- The post after the hydrators. The last four fields are those that `AuthorSocialgraphFilter` reads as well. -/
def Row.whole (r : Row) : Whole Float where
  post := { post := { tweet_id := r.id, author_id := r.author, retweeted_tweet_id := r.repost, in_reply_to_tweet_id := r.reply
                      rest := [("conversation_id", optV u64 r.kind.conversation_id), ("in_network", optV boolV r.kind.in_network),
                        ("served_type", optV ctorV r.kind.served_type), ("ancestors", .list (r.kind.ancestors.map u64)), ("author_blocks_viewer", .none),
                        ("quoted_author_blocks_viewer", .none), ("quoted_user_id", .none), ("retweeted_user_id", .none)] }
            marks := { scores := {} } }
  more := { sources := r.sources.map fun s => { served := s } }
  rest_ok := by simp
theorem Row.typed (r : Row) : r.kind.In r.whole.post.post.rest := by constructor <;> rfl
def Row.early (r : Row) : Early Float := ⟨r.whole, r.kind, r.typed⟩
def Row.original (r : Row) : Nat := r.repost.getD r.id

/-! ## The request -/

structure Case where
  rows : List Row
  /-- The viewer muted these authors. -/
  muted : List Int := []
  /-- `EnablePhoenixOonReplies` -/
  allow : Bool := false
  /-- `PhoenixOonRepliesRootOnly` -/
  rootOnly : Bool := false

/-- The requests of `FiveProof.Examples` with none of the five scorers on. -/
def Case.base (_ : Case) : FiveProof.Examples.Case := { first := { posts := [], killed := true }, ranking := false, room := 99 }
def Case.outer (c : Case) : Outer Float := c.base.outer
def Case.query (c : Case) : AttachProof.Query Float :=
  let q := c.base.query
  { q with req := { q.req with base := { q.req.base with
    params := [("EnablePhoenixOonReplies", .bool c.allow), ("PhoenixOonRepliesRootOnly", .bool c.rootOnly)] ++ q.req.base.params
    rest := [("seen_carousel_video_ids", .set []),
      ("user_features", .struct "UserFeatures" [("blocked_user_ids", .list []), ("muted_user_ids", .list (c.muted.map i64V))])] } } }

/-! ## A run -/

def idOf (v : V) : Nat := match fieldV "tweet_id" v with | some (.int _ n) => n.toNat | _ => 0
/-- The served types in the `retrieval_sources` of a post. -/
def sourcesOf (v : V) : List String := match fieldV "retrieval_sources" v with
  | some (.list l) => l.filterMap fun s => match fieldV "served_type" s with | some (.ctor t []) => some t | _ => none
  | _ => []

/-- The parsed `filter` of the three, and of `AuthorSocialgraphFilter`, by type name. -/
def filterOf (fm : FloatModel Float) (t : String) : Option (List (Arg Float) → Env Float → Res Float V) :=
  if t = "AuthorSocialgraphFilter" then some (callFn (pctx fm) "Self" Bridge.Src.socialgraphFilter) else (earlyFilter fm t).map (·.filter)
/-- One filter on what the one before it kept. -/
def Case.step (c : Case) (t : Option (List V × List V)) (name : String) : Option (List V × List V) := do
  let t ← t
  let f ← filterOf c.outer.fm name
  match f [.val me, .val c.query.enc, .val (.list t.1)] [] with
  | .ok v _ => (pairOf v).map fun r => (r.1, t.2 ++ r.2)
  | _ => none
/-- These filters, one after the other, on the posts of the case: what is kept, and what is removed. -/
def Case.values (c : Case) (names : List String) : Option (List V × List V) := names.foldl c.step (some (c.rows.map fun r => r.whole.enc, []))
def Case.run (c : Case) (names : List String) : Option (List Nat × List Nat) := (c.values names).map fun r => (r.1.map idOf, r.2.map idOf)

/-- The three, in the order of the constructor (`early_listed`). -/
abbrev three : List String := [dropName, oonName, retweetName]
abbrev graph : String := "AuthorSocialgraphFilter"

/-! ## Copies -/

/-- 2 and 30 repost 900. 1 comes from two sources. -/
def copies : Case := { rows := [{ id := 2, repost := some 900, sources := ["A"] }, { id := 1, sources := ["B"] }, { id := 30, repost := some 900, sources := ["C"] }, { id := 1, sources := ["D", "E"] }] }

/-- **Each of the two filters does something that the other does not see.** By id only the second 1 is a copy. By original so is 30. The kept post gets the sources of the removed one, so
it is not the value that came in, and the removed one has none left. -/
theorem copies_run : copies.run [dropName] = some ([2, 1, 30], [1]) ∧ copies.run [retweetName] = some ([2, 1], [30, 1]) ∧ copies.run three = some ([2, 1], [1, 30]) ∧
    (copies.values three).map (fun r => (r.1.map sourcesOf, r.2.map sourcesOf)) = some ([["A", "C"], ["B", "D", "E"]], [[], []]) := by decide +kernel

/-- **The original of one post can be the id of another.** 9 reposts 1, and 5 reposts the repost 9. Both stay: their ids differ, and their originals 1 and 9 differ. So the
theorems say two things, all ids are different and all originals are different, and not that an id is nobody else's original. -/
def chain : Case := { rows := [{ id := 9, repost := some 1 }, { id := 5, repost := some 9 }] }
theorem chain_run : chain.run three = some ([9, 5], []) ∧ chain.rows.map Row.original = [1, 9] := by decide +kernel

/-! ## Posts from outside the network -/

/-- 1 is a repost, 2 and 3 are replies and 4 is neither, all from outside. 5 is a repost from an author that the viewer follows. 6 is a repost of which nobody knows. 7 is a reply inside the
network without ancestors. -/
def outside : Case := { rows := [{ id := 1, repost := some 11, kind := { in_network := some false } },
  { id := 2, reply := some 21, kind := { in_network := some false, served_type := some "ServedType::ForYouPhoenixRetrieval", conversation_id := some 21, ancestors := [21] } },
  { id := 3, reply := some 32, kind := { in_network := some false, served_type := some "ServedType::ForYouPhoenixRetrieval", conversation_id := some 31, ancestors := [32, 31] } },
  { id := 4, kind := { in_network := some false } }, { id := 5, repost := some 51, kind := { in_network := some true } }, { id := 6, repost := some 61 },
  { id := 7, reply := some 71, kind := { in_network := some true } }] }
/-- With the published `false` no repost and no reply from outside stays. With the first switch both replies do, and with the second only the one to the root. **A post whose network is
unknown passes as if it were followed.** -/
theorem outside_run : outside.run [oonName] = some ([4, 5, 6], [1, 2, 3, 7]) ∧ ({ outside with allow := true } : Case).run [oonName] = some ([2, 3, 4, 5, 6], [1, 7]) ∧
    ({ outside with allow := true, rootOnly := true } : Case).run [oonName] = some ([2, 4, 5, 6], [1, 3, 7]) := by decide +kernel

/-- 40 and 2 repost 900. 40 comes from outside and is first. -/
def crossed : Case := { rows := [{ id := 40, repost := some 900, kind := { in_network := some false } }, { id := 2, repost := some 900, kind := { in_network := some true } }] }
/-- **The place of `OONRetweetReplyFilter` matters.** It runs before the originals are compared, so it is 2 that stays. The other way round 40 would win and then be removed. -/
theorem crossed_run : crossed.run three = some ([2], [40]) ∧ crossed.run [dropName, retweetName, oonName] = some ([], [2, 40]) := by decide +kernel

/-! ## A muted repost -/

/-- The viewer muted author 7, who reposts 900 in 40. Author 5 reposts it too, in 2. -/
def muted : Case := { muted := [7], rows := [{ id := 40, repost := some 900, author := 7 }, { id := 2, repost := some 900, author := 5 }] }
/-- **A muted repost can take another one with it.** `RetweetDeduplicationFilter` keeps the first repost of 900, and later `AuthorSocialgraphFilter` removes that one because its author is
muted. So nothing of 900 reaches the scorers. If 2 came first, or if the mute were looked at first, 2 would stay. -/
theorem muted_run : muted.run (three ++ [graph]) = some ([], [2, 40]) ∧ ({ muted with rows := muted.rows.reverse } : Case).run (three ++ [graph]) = some ([2], [40]) ∧
    muted.run (graph :: three) = some ([2], [40]) := by decide +kernel
/-- `AuthorSocialgraphFilter` is after `RetweetDeduplicationFilter` in the constructor. -/
theorem graph_after : (WiringProof.phoenix.filters.map (·.type)).filter (· ∈ [retweetName, graph]) = [retweetName, graph] := by decide +kernel

/-! ## 51 posts -/

/-- 1 to 51, none of them a repost. -/
def rows51 : List Row := (List.range 51).map fun n => { id := n + 1 }
/-- The same, but 2 and 30 both repost 900. -/
def paired51 : List Row := (List.range 51).map fun n => { id := n + 1, repost := if n = 1 ∨ n = 29 then some 900 else none }
/-- The 51, and a repost of 900 by the muted author 7 before them. -/
def guest52 : List Row := { id := 99, repost := some 900, author := 7 } :: rows51
def upTo51 (out : List Nat := []) : List Nat := ((List.range 51).map (· + 1)).filter fun i => !out.contains i

/-- **51 posts with 51 ids and 51 originals all stay.** -/
theorem distinct_run : ({ rows := rows51 } : Case).run three = some (upTo51, []) := by decide +kernel
/-- **Of 51 posts in which 2 and 30 repost one post, 50 stay**, although all 51 ids are different. -/
theorem paired_run : ({ rows := paired51 } : Case).run three = some (upTo51 [30], [30]) ∧ (upTo51 [30]).length = 50 ∧ (paired51.map Row.id).Nodup ∧
    ¬(paired51.map Row.original).Nodup := by decide +kernel
/-- **A muted repost does not use up a place for good.** 52 posts pass the three filters. The mute removes one, and the 51 are left. -/
theorem guest_run : ({ rows := guest52, muted := [7] } : Case).run three = some (99 :: upTo51, []) ∧
    ({ rows := guest52, muted := [7] } : Case).run (three ++ [graph]) = some (upTo51, [99]) := by decide +kernel
end EarlySelectionProof.Examples
