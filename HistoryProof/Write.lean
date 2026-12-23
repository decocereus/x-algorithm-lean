import HistoryProof.Others

/-!
What the server stores about a post that it served, by the text of `build_post_entries`, `build_tweet_entry` and `nonzero`, and what `recently_served_ids` reads
from that later.

`SideEffects.lean` has models by hand of the storage. Here the text that makes the entry is run. The storage itself, Thrift and the key are not covered: the
theorems take that what is read is what was written.
-/
namespace HistoryProof
open Bridge hiding asU64
variable {F : Type}

/-- `pb::ScoredPost`, the fields that the texts read. A missing number is 0 in the message. -/
structure Post (F : Type) where
  id : Nat
  ancestors : List Nat := []
  /-- `retweeted_tweet_id`: the original, if this is a repost. -/
  original : Nat := 0
  originalAuthor : Nat := 0
  author : Nat := 0
  /-- `in_reply_to_tweet_id`. -/
  parent : Nat := 0
  prediction : Nat := 0
  servedType : Int := 0
  score : F

def Post.enc (p : Post F) : Val F := .struct "ScoredPost" [("tweet_id", u64 p.id), ("ancestors", listV u64 p.ancestors), ("retweeted_tweet_id", u64 p.original),
  ("retweeted_user_id", u64 p.originalAuthor), ("author_id", u64 p.author), ("in_reply_to_tweet_id", u64 p.parent), ("prediction_request_id", u64 p.prediction),
  ("served_type", .int .i32 p.servedType), ("score", .flt p.score)]

/-- `unwrap_or` of `Option` and of `Result`. -/
def unwrapOr : List (Arg F) → Env F → Res F (Val F)
  | [.val (.some v), .val _], s | [.val (.ctor "Ok" [v]), .val _], s => .ok v s
  | [.val .none, .val d], s | [.val (.ctor "Err" [_]), .val d], s => .ok d s
  | _, _ => .stuck "unwrap_or"

/-- The context for `build_tweet_entry`. `name` is the name of the served type, which only a field beside the IDs holds. `f64::from(f32)` is the identity,
because nothing here reads the score. -/
def GT (fm : FloatModel F) (name : String) : Ctx F where
  fm := fm
  consts := [("ServedType::Undefined", .ctor "ServedType::Undefined" []), ("EntityIdType::TWEET", .ctor "EntityIdType::TWEET" [])]
  fns := [("nonzero", callFn { fm } "Self" (link Src.nonzero)), ("ServedType::try_from", tuple "Ok"), ("upper_snake_to_pascal", same), ("as f64", same),
    ("OrderedFloat::from", tuple "OrderedFloat"), ("TweetScore::TweetScoreV1", tuple "TweetScoreV1")]
  meths := [("unwrap_or", false, unwrapOr), ("as_str_name", false, fun _ s => .ok (.str name) s)]

/-- The context for `build_post_entries`. -/
def GW (fm : FloatModel F) (name : String) : Ctx F where
  fm := fm
  fns := [("build_tweet_entry", callFn (GT fm name) "Self" (link Src.buildTweetEntry))]
  meths := [("sort_unstable", true, sortUnstable fm)]

def runWrite (fm : FloatModel F) (name : String) (text : Rs) (p : Post F) (position : Int) : Option (Val F) :=
  run (GW fm name) (link text) [p.enc, i64V position]

/-- `Some(v as i64)`, or `None` for 0. -/
def storedId (n : Nat) : Option Int := if n = 0 then .none else .some (wrap .i64 n)

/-! ## Reading an entry back

By field name, as Thrift does. -/

def fieldOf (n : String) : Val F → Option (Val F)
  | .struct _ fs => assoc n fs
  | _ => .none
def optI64 : Val F → Option (Option Int)
  | .none => .some .none
  | .some (.int .i64 n) => .some (.some n)
  | _ => .none
def readIds (v : Val F) : Option Ids := (fieldOf "tweet_id" v).bind fun a => (fieldOf "source_tweet_id" v).bind fun b =>
  (optI64 a).bind fun a => (optI64 b).map fun b => ⟨a, b⟩
def readEntry (v : Val F) : Option Entry := (fieldOf "entity_type" v).bind fun k => (fieldOf "item_ids" v).bind fun is => match k, is with
  | .ctor k [], .none => .some ⟨k, .none⟩
  | .ctor k [], .some (.list vs) => (vs.mapM readIds).map fun is => ⟨k, .some is⟩
  | _, _ => .none
def readEntries : Val F → Option (List Entry)
  | .list vs => vs.mapM readEntry
  | _ => .none

/-! ## The runs -/

theorem nonzero_run (fm : FloatModel F) (n : Nat) (s : Env F) :
    callFn { fm } "Self" (link Src.nonzero) [.val (u64 n)] s = .ok (optV i64V (storedId n)) s := by
  by_cases h : n = 0
  · subst h; simp [link, Src.nonzero, rust, u64, storedId]
  · simp [link, Src.nonzero, rust, u64, storedId, h, i64V]

/-- The entry that is made for the post `id`, whole. -/
def tweetV (name : String) (p : Post F) (id : Nat) (position : Int) : Val F :=
  .struct "EntryWithItemIds" [("entity_type", .ctor "EntityIdType::TWEET" []), ("sort_index", .some (i64V position)), ("size", .none), ("item_ids", .some (.list [
    .struct "ItemIds" [("tweet_id", .some (i64V (wrap .i64 id))), ("source_tweet_id", optV i64V (storedId p.original)), ("quote_tweet_id", .none),
      ("source_author_id", .some (i64V ((storedId p.originalAuthor).getD (wrap .i64 p.author)))), ("quote_author_id", .none),
      ("in_reply_to_tweet_id", optV i64V (storedId p.parent)), ("in_reply_to_author_id", .none), ("article_id", .none),
      ("tweet_score", .some (.ctor "TweetScoreV1" [.struct "TweetScoreV1" [("score", .ctor "OrderedFloat" [.flt p.score]), ("served_type", .some (.str name)), ("debug_info", .none),
        ("prediction_request_id", optV i64V (storedId p.prediction)), ("topics", .none), ("tags", .none), ("predicted_scores", .none)]])),
      ("entry_id_to_replace", .none), ("user_id", .none), ("impression_id", .none)]]))]

/-- What the reader takes from it: the post and, for a repost, the original. The quoted post and the parent are not among these. -/
def tweetEntry (p : Post F) (id : Nat) : Entry := ⟨"EntityIdType::TWEET", .some [⟨.some (wrap .i64 id), storedId p.original⟩]⟩

theorem stmts_let {C : Ctx F} {x : String} {i t : Rs} {v : Val F} {s : Env F} (h : eval C i s = .ok v s) :
    stmts C (.cons (.letS (.var x) .nil i .nil) t) s = stmts C t ((x, v) :: s) := by
  rw [stmts, h, bind_ok]; rfl

theorem nonzero_call (fm : FloatModel F) (name : String) {n : Nat} {as : Rs} {s : Env F} (h : args (GT fm name) as s = .ok [.val (u64 n)] s) :
    eval (GT fm name) (.call (.var "nonzero") as) s = .ok (optV i64V (storedId n)) s := by
  have free : assoc "nonzero" (GT fm name).clos = .none := by kernel_rfl
  have linked : assoc "nonzero" (GT fm name).fns = .some (callFn { fm } "Self" (link Src.nonzero)) := by kernel_rfl
  rw [eval, h]
  simp only [bind_ok, free, linked]
  exact nonzero_run fm n s

def nz (f : String) : Rs := .call (.var "nonzero") (.cons (.field (.var "post") f) .nil)
def authorStmt : Rs := .call (.path "Some") (.cons (.mcall (nz "retweeted_user_id") "unwrap_or" .nil (.cons (.cast (.field (.var "post") "author_id") (.ty "i64" .nil)) .nil)) .nil)

/-- Statement `n` of a function, and what a `let` binds. -/
def stmtAt : Nat → Rs → Rs
  | n, .fn _ _ _ b => stmtAt n b
  | n, .blk b => stmtAt n b
  | 0, .cons (.letS _ _ e _) _ => e
  | 0, .cons e _ => e
  | n + 1, .cons _ t => stmtAt n t
  | _, _ => .nil
def nameStmt : Rs := stmtAt 4 (link Src.buildTweetEntry)
def scoreStmt : Rs := stmtAt 5 (link Src.buildTweetEntry)
def entryStmt : Rs := stmtAt 6 (link Src.buildTweetEntry)
def tweetParams : Rs := .cons (.param (.var "post") (.addr (.ty "ScoredPost" .nil))) (.cons (.param (.var "tweet_id") (.ty "u64" .nil)) (.cons (.param (.var "position") (.ty "i64" .nil)) .nil))

theorem tweet_shape : link Src.buildTweetEntry = .fn "build_tweet_entry" tweetParams (.ty "EntryWithItemIds" .nil) (.blk
    (.cons (.letS (.var "source_tweet_id") .nil (nz "retweeted_tweet_id") .nil) (.cons (.letS (.var "source_author_id") .nil authorStmt .nil)
    (.cons (.letS (.var "in_reply_to_tweet_id") .nil (nz "in_reply_to_tweet_id") .nil) (.cons (.letS (.var "prediction_request_id") .nil (nz "prediction_request_id") .nil)
    (.cons (.letS (.var "served_type_name") .nil nameStmt .nil) (.cons (.letS (.var "tweet_score") .nil scoreStmt .nil) (.cons entryStmt .nil)))))))) := by
  with_unfolding_all kernel_rfl

theorem author_run (fm : FloatModel F) (name : String) {a : Nat} {b : Int} {s : Env F} (ha : args (GT fm name) (.cons (.field (.var "post") "retweeted_user_id") .nil) s = .ok [.val (u64 a)] s)
    (hb : args (GT fm name) (.cons (.cast (.field (.var "post") "author_id") (.ty "i64" .nil)) .nil) s = .ok [.val (i64V b)] s) :
    eval (GT fm name) authorStmt s = .ok (.some (i64V ((storedId a).getD b))) s := by
  have r := nonzero_call fm name ha
  have linked : assoc "unwrap_or" (GT fm name).meths = .some (false, unwrapOr) := by kernel_rfl
  have done : eval (GT fm name) (.mcall (nz "retweeted_user_id") "unwrap_or" .nil (.cons (.cast (.field (.var "post") "author_id") (.ty "i64" .nil)) .nil)) s =
      .ok (i64V ((storedId a).getD b)) s := by
    rw [eval, linked]
    simp only [nz] at r ⊢
    rw [r, bind_ok, hb, bind_ok]
    cases storedId a <;> rfl
  have all : args (GT fm name) (.cons (.mcall (nz "retweeted_user_id") "unwrap_or" .nil (.cons (.cast (.field (.var "post") "author_id") (.ty "i64" .nil)) .nil)) .nil) s =
      .ok [.val (i64V ((storedId a).getD b))] s := by
    rw [args, done, bind_ok, args_nil]
    · rfl
    all_goals exact fun _ => by intros; first | exact Rs.noConfusion ‹_› | contradiction
  rw [authorStmt, eval, all]; rfl

theorem tweet_run (fm : FloatModel F) (name : String) (p : Post F) (id : Nat) (position : Int) (s : Env F) :
    callFn (GT fm name) "Self" (link Src.buildTweetEntry) [.val p.enc, .val (u64 id), .val (i64V position)] s = .ok (tweetV name p id position) s := by
  have same_context : ({ GT fm name with clos := [], self := "Self" } : Ctx F) = GT fm name := rfl
  have fr : frame (GT fm name).fm s tweetParams [.val p.enc, .val (u64 id), .val (i64V position)] =
      .some ([("position", i64V position), ("tweet_id", u64 id), ("post", p.enc)].reverse, []) := by kernel_rfl
  have ok : argsOk [.val p.enc, .val (u64 id), .val (i64V position)] = true := by kernel_rfl
  refine (congrArg (callFn (GT fm name) "Self" · _ s) tweet_shape).trans ((call_ok ok fr (e' := [("position", i64V position), ("tweet_id", u64 id), ("post", p.enc)])
    (v := tweetV name p id position) ?_ (by kernel_rfl)).trans (by kernel_rfl))
  rw [List.reverse_reverse, same_context, eval,
    stmts_let (i := nz "retweeted_tweet_id") (nonzero_call fm name (n := p.original) (by kernel_rfl)),
    stmts_let (author_run fm name (a := p.originalAuthor) (b := wrap .i64 p.author) (by kernel_rfl) (by kernel_rfl)),
    stmts_let (i := nz "in_reply_to_tweet_id") (nonzero_call fm name (n := p.parent) (by kernel_rfl)),
    stmts_let (i := nz "prediction_request_id") (nonzero_call fm name (n := p.prediction) (by kernel_rfl)),
    stmts_let (i := nameStmt) (v := .str name) (by kernel_rfl),
    stmts_let (i := scoreStmt) (v := .ctor "TweetScoreV1" [.struct "TweetScoreV1" [("score", .ctor "OrderedFloat" [.flt p.score]), ("served_type", .some (.str name)), ("debug_info", .none),
        ("prediction_request_id", optV i64V (storedId p.prediction)), ("topics", .none), ("tags", .none), ("predicted_scores", .none)]]) (by kernel_rfl)]
  kernel_rfl

theorem tweet_read (name : String) (p : Post F) (id : Nat) (position : Int) : readEntry (tweetV name p id position) = .some (tweetEntry p id) := by
  cases h : storedId p.original <;> simp [tweetV, tweetEntry, readEntry, readIds, fieldOf, assoc, optI64, i64V, h]

/-! ## The posts of one item -/

/-- The IDs that get an entry when `p` is served: its own, or with it all IDs in its `ancestors`, sorted. These need not be the whole thread, nor what the client shows. -/
def shown (p : Post F) : List Nat := if p.ancestors = [] then [p.id] else (p.ancestors ++ [p.id]).mergeSort fun a b => decide (a ≤ b)

theorem mapM_nat (l : List Nat) : (l.map (u64 (F := F))).mapM asU64V = .some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [asU64V, u64, ih]

theorem build_call (fm : FloatModel F) (name : String) (p : Post F) (id : Nat) (position : Int) (s : Env F) (x : Rs)
    (h : args (GW fm name) (.cons (.var "post") (.cons x (.cons (.var "position") .nil))) s = .ok [.val p.enc, .val (u64 id), .val (i64V position)] s) :
    eval (GW fm name) (.call (.var "build_tweet_entry") (.cons (.var "post") (.cons x (.cons (.var "position") .nil)))) s = .ok (tweetV name p id position) s := by
  have free : assoc "build_tweet_entry" (GW fm name).clos = .none := by kernel_rfl
  have linked : assoc "build_tweet_entry" (GW fm name).fns = .some (callFn (GT fm name) "Self" (link Src.buildTweetEntry)) := by kernel_rfl
  rw [eval, h]
  simp only [bind_ok, free, linked]
  exact tweet_run fm name p id position s

def buildCall (x : Rs) : Rs := .call (.var "build_tweet_entry") (.cons (.var "post") (.cons x (.cons (.var "position") .nil)))
def alone : Rs := .blk (.cons (.arr (.cons (buildCall (.field (.var "post") "tweet_id")) .nil)) .nil)
def idsStmt : Rs := .mcall (.field (.var "post") "ancestors") "clone" .nil .nil
def pushStmt : Rs := .mcall (.var "tweet_ids") "push" .nil (.cons (.field (.var "post") "tweet_id") .nil)
def orderStmt : Rs := .mcall (.var "tweet_ids") "sort_unstable" .nil .nil
def entriesStmt : Rs := .mcall (.mcall (.mcall (.var "tweet_ids") "into_iter" .nil .nil) "map" .nil (.cons (.clos (.cons (.var "tweet_id") .nil) (buildCall (.var "tweet_id"))) .nil))
  "collect" .nil .nil
def thread : Rs := .blk (.cons (.letS (.bindMut "tweet_ids") (.ty "Vec" (.cons (.ty "u64" .nil) .nil)) idsStmt .nil) (.cons (.semi pushStmt) (.cons (.semi orderStmt) (.cons entriesStmt .nil))))
def postParams : Rs := .cons (.param (.var "post") (.addr (.ty "ScoredPost" .nil))) (.cons (.param (.var "position") (.ty "i64" .nil)) .nil)

theorem post_shape : link Src.buildPostEntries = .fn "build_post_entries" postParams (.ty "Vec" (.cons (.ty "EntryWithItemIds" .nil) .nil))
    (.blk (.cons (.ite (.mcall (.field (.var "post") "ancestors") "is_empty" .nil .nil) alone thread) .nil)) := by with_unfolding_all kernel_rfl

theorem alone_run (fm : FloatModel F) (name : String) (p : Post F) (position : Int) :
    let s := [("position", i64V position), ("post", p.enc)]
    eval (GW fm name) alone s = .ok (.list [tweetV name p p.id position]) s := by
  intro s
  have b := build_call fm name p p.id position s (.field (.var "post") "tweet_id") (by kernel_rfl)
  have one : args (GW fm name) (.cons (buildCall (.field (.var "post") "tweet_id")) .nil) s = .ok [.val (tweetV name p p.id position)] s := by
    simp only [buildCall] at b ⊢
    rw [args, b, bind_ok, args_nil]
    · rfl
    all_goals intros; contradiction
  rw [alone, eval, stmts, eval, one]
  · rfl
  · intros; contradiction

theorem thread_run (fm : FloatModel F) (name : String) (p : Post F) (position : Int) :
    let s := [("position", i64V position), ("post", p.enc)]
    eval (GW fm name) thread s = .ok (listV (fun id => tweetV name p id position) ((p.ancestors ++ [p.id]).mergeSort fun a b => decide (a ≤ b))) s := by
  intro s
  have pushed : ∀ l : List Nat, eval (GW fm name) pushStmt (("tweet_ids", listV u64 l) :: s) = .ok .unit (("tweet_ids", listV u64 (l ++ [p.id])) :: s) := by
    intro l
    simp [pushStmt, GW, rust, listV, s, Post.enc, u64]
  have ordered : ∀ l : List Nat, eval (GW fm name) orderStmt (("tweet_ids", listV u64 l) :: s) = .ok .unit (("tweet_ids", listV u64 (l.mergeSort fun a b => decide (a ≤ b))) :: s) := by
    intro l
    have m := mapM_nat (F := F) l
    simp [orderStmt, GW, rust, listV, sortUnstable, m, readPl, atLevel, readP, writePl, writeP, setLevel, need]
  have made : ∀ l : List Nat, eval (GW fm name) entriesStmt (("tweet_ids", listV u64 l) :: s) =
      .ok (listV (fun id => tweetV name p id position) l) (("tweet_ids", listV u64 l) :: s) := by
    intro l
    refine eval_collect (by kernel_rfl) (eval_map (d := u64) (l := l) (e := fun id => tweetV name p id position) (g := id) (by kernel_rfl) (by kernel_rfl)
      (eval_intoIter (r := .var "tweet_ids") (t := .nil) (by kernel_rfl) (by kernel_rfl)) fun a _ => build_call fm name p a position _ _ (by kernel_rfl)) |>.trans (by rw [List.map_id]; rfl)
  have ne : ∀ (a : Rs) (p ty i els : Rs), Rs.semi a = Rs.letS p ty i els → False := fun _ _ _ _ _ e => Rs.noConfusion e
  have ne' : ∀ (p ty i els : Rs), entriesStmt = Rs.letS p ty i els → False := fun _ _ _ _ e => Rs.noConfusion e
  have copied : eval (GW fm name) idsStmt s = .ok (listV u64 p.ancestors) s := by kernel_rfl
  have co : coerceF (GW fm name).fm (.ty "Vec" (.cons (.ty "u64" .nil) .nil)) (listV u64 p.ancestors) = listV u64 p.ancestors := by
    simp [rust, listV, coerce]
  rw [thread, eval, stmts, copied, bind_ok, co]
  simp only [bindPat, List.cons_append, List.nil_append]
  rw [stmts, eval, pushed, bind_ok, bind_ok, stmts, eval, ordered, bind_ok, bind_ok, stmts, made]
  · rfl
  all_goals first | exact ne' | exact ne _ | exact fun e => Rs.noConfusion e

/-- **What `build_post_entries` stores**, for every post: an entry per ID in `shown`. -/
theorem post_run (fm : FloatModel F) (name : String) (p : Post F) (position : Int) :
    runWrite fm name Src.buildPostEntries p position = .some (listV (fun id => tweetV name p id position) (shown p)) := by
  have ok : argsOk [.val p.enc, .val (i64V position)] = true := by kernel_rfl
  have fr : frame (GW fm name).fm [] postParams [.val p.enc, .val (i64V position)] = .some ([("position", i64V position), ("post", p.enc)].reverse, []) := by kernel_rfl
  have same_context : ({ GW fm name with clos := [], self := "Self" } : Ctx F) = GW fm name := rfl
  have body : eval (GW fm name) (.blk (.cons (.ite (.mcall (.field (.var "post") "ancestors") "is_empty" .nil .nil) alone thread) .nil)) [("position", i64V position), ("post", p.enc)] =
      .ok (listV (fun id => tweetV name p id position) (shown p)) [("position", i64V position), ("post", p.enc)] := by
    have a := alone_run fm name p position
    have t := thread_run fm name p position
    dsimp only at a t
    have c : eval (GW fm name) (.mcall (.field (.var "post") "ancestors") "is_empty" .nil .nil) [("position", i64V position), ("post", p.enc)] =
        .ok (.bool p.ancestors.isEmpty) [("position", i64V position), ("post", p.enc)] := by
      simp [GW, rust, Post.enc, listV]
    rw [eval, stmts, eval, c, bind_ok]
    · cases h : p.ancestors with
      | nil => simp only [List.isEmpty_nil, asBool, bind_ok, ite_true, a, shown, h]; rfl
      | cons x xs =>
        rw [h] at t
        simp only [List.isEmpty_cons, asBool, bind_ok, Bool.false_eq_true, ite_false, popTo_self, t, shown, h, reduceCtorEq]; rfl
    · intros; contradiction
  have r := call_ok (n := "build_post_entries") (rt := .ty "Vec" (.cons (.ty "EntryWithItemIds" .nil) .nil)) ok fr (by rw [List.reverse_reverse, same_context]; exact body) (by kernel_rfl)
  have e := (congrArg (callFn (GW fm name) "Self" · [.val p.enc, .val (i64V position)] []) post_shape).trans r
  rw [runWrite, run, List.map_cons, List.map_cons, List.map_nil, e]
  simp [rust, listV, coerce, tweetV]

/-! ## Stored, then read -/

theorem u64_back {n : Nat} (h : n < 2 ^ 64) : asU64 (wrap .i64 n) = n := by
  have h : n < 18446744073709551616 := h
  have w : wrap .i64 (n : Int) = ((n : Int) + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 := by
    show ((n : Int) - -9223372036854775808) % 18446744073709551616 + -9223372036854775808 = _
    omega
  show (wrap .i64 (n : Int) % 18446744073709551616).toNat = n
  rw [w, Int.emod_sub_emod, Int.add_sub_cancel]
  omega

theorem entries_read (name : String) (p : Post F) (position : Int) (l : List Nat) :
    readEntries (listV (fun id => tweetV name p id position) l) = .some (l.map (tweetEntry p)) := by
  show (l.map fun id => tweetV name p id position).mapM readEntry = _
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.mapM_cons, ih, tweet_read]; rfl

theorem entry_list (p : Post F) {id : Nat} (h : id < 2 ^ 64) (o : p.original < 2 ^ 64) :
    (tweetEntry p id).list = id :: if p.original = 0 then [] else [p.original] := by
  by_cases z : p.original = 0 <;> simp [Entry.list, tweetEntry, Ids.list, storedId, z, u64_back h, u64_back o]

/-- **The IDs that count as served later because `p` was served**: itself, the IDs in its `ancestors`, and the original if it is a repost. Nothing else about `p` does,
neither the post that it quotes nor the parent of a reply without `ancestors`. -/
theorem stored_ids (fm : FloatModel F) (name : String) (p : Post F) (position : Int) (small : ∀ id ∈ p.original :: p.id :: p.ancestors, id < 2 ^ 64) :
    ∃ es, (runWrite fm name Src.buildPostEntries p position).bind readEntries = .some es ∧
      ∀ t x, x ∈ (⟨t, es⟩ : Response).list ↔ x = p.id ∨ x ∈ p.ancestors ∨ (p.original ≠ 0 ∧ x = p.original) := by
  refine ⟨(shown p).map (tweetEntry p), by rw [post_run, Option.bind_some, entries_read], fun t x => ?_⟩
  have mem : ∀ y, y ∈ shown p ↔ y = p.id ∨ y ∈ p.ancestors := by
    intro y
    by_cases h : p.ancestors = []
    · simp [shown, h]
    · simp [shown, h, List.mem_mergeSort, or_comm]
  have kept : ((shown p).map (tweetEntry p)).filter (·.kind != "EntityIdType::VIDEO_CAROUSEL_MODULE") = (shown p).map (tweetEntry p) := by
    rw [List.filter_eq_self]; intro e m
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 m
    show ("EntityIdType::TWEET" != "EntityIdType::VIDEO_CAROUSEL_MODULE") = true
    decide
  have o : p.original < 2 ^ 64 := small _ (by simp)
  have lt : ∀ y ∈ shown p, y < 2 ^ 64 := fun y m => small y (by rcases (mem y).1 m with h | h <;> simp [h])
  rw [Response.list, kept, List.mem_flatMap]
  constructor
  · rintro ⟨e, m, h⟩
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    rw [entry_list p (lt y my) o] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ((mem x).1 my).elim .inl fun h => .inr (.inl h)
    · by_cases z : p.original = 0
      · simp [z] at h
      · simp only [z, ite_false, List.mem_singleton] at h; exact .inr (.inr ⟨z, h⟩)
  · intro h
    have own : p.id ∈ shown p := (mem _).2 (.inl rfl)
    rcases h with h | h | ⟨z, h⟩
    · exact ⟨_, List.mem_map.2 ⟨x, (mem x).2 (.inl h), rfl⟩, by rw [entry_list p (lt x ((mem x).2 (.inl h))) o]; simp⟩
    · exact ⟨_, List.mem_map.2 ⟨x, (mem x).2 (.inr h), rfl⟩, by rw [entry_list p (lt x ((mem x).2 (.inr h))) o]; simp⟩
    · exact ⟨_, List.mem_map.2 ⟨p.id, own, rfl⟩, by rw [entry_list p (lt _ own) o]; simp [z, h]⟩

end HistoryProof
