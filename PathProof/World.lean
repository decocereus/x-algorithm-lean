import HandlerProof.Posts
import Activation
import PathProof.Source

/-!
`ScoredPostsSource`, run from its text.

The evaluator is `ServerProof.eval`, unchanged. `run_pipeline` is answered by its own text, for which `HandlerProof`
proves `posts_source`. So everything that is open here is already open in `HandlerProof.Servers`, except for the two
switches of `Ads`.
-/
namespace PathProof
open Bridge (Rs)
open ServerProof HandlerProof
open ForYou
variable {X K : Type}

/-- What the source puts into the feed. The payload of a post is a `pb::ScoredPost`, and that of the carousel are its
videos. -/
inductive Fed (X : Type)
  | post (x : X)
  | carousel (videos : List X)
  deriving DecidableEq

/-- `FeedItem { position: 0, item: Some(..) }`. -/
def fedV (f : Fed X) : V X := .struct "FeedItem" [("position", .int 0), ("item", .some (match f with
  | .post x => .con "Item::Post" (.ext x)
  | .carousel vs => .con "Item::VideoCarousel" (.struct "VideoCarouselModule" [("videos", extsV vs)])))]

/-- `Result<Vec<FeedItem>, String>`. The message of an `Err` is only logged. -/
def replyV : Option (List (Fed X)) → V X
  | some fs => .ok (.list (fs.map fedV))
  | none => .err (.handle "format!")

theorem fedV_inj {f g : Fed X} (e : fedV f = fedV g) : f = g := by
  cases f <;> cases g <;> simp only [fedV, V.struct.injEq, List.cons.injEq, Prod.mk.injEq, V.some.injEq, V.con.injEq, V.ext.injEq, true_and, and_true] at e
  · exact congrArg _ e
  · exact absurd e.1 (by decide)
  · exact absurd e.1 (by decide)
  · have := congrArg asExts e
    rw [asExts_enc, asExts_enc] at this
    injection this with this
    exact congrArg _ this

/-- A reply can be read back. -/
theorem replyV_inj : ∀ {a b : Option (List (Fed X))}, replyV a = replyV b → a = b
  | none, none, _ => rfl
  | none, some _, e | some _, none, e => by cases e
  | some a, some b, e => by
    injection e with e
    injection e with e
    exact congrArg some ((List.map_inj_right fun _ _ => fedV_inj).mp e)

/-- The switches that decide `is_ads_only_timeline`. -/
structure Ads (X : Type) where
  on : X → Bool
  viewers : X → List Nat

def Ads.only (a : Ads X) (q : Query X) : Bool := a.on q.params.x && (a.viewers q.params.x).any (· == q.userId)

section
variable (T : Servers X K) (a : Ads X)

def self : V X := .struct "ScoredPostsSource" [("scored_posts_server", T.scoredServer)]

/-- Functions without effects on the request. `chain` takes an `Option` as an iterator of at most one item. -/
def pureCall (who : V X) (m : String) (as : List (V X)) : Option (V X) :=
  match who, as with
  | .list vs, [.some v] => if m = "chain" then some (.list (vs ++ [v])) else none
  | .list vs, [.none] => if m = "chain" then some (.list vs) else none
  | .list vs, [] => if m = "collect" then some (.list vs) else T.pureCall who m as
  | .struct n _, [] => if n = "ScoredPostsSource" ∧ m = "name" then some (.handle m) else T.pureCall who m as
  | .struct n _, [_] => if n = "ScoredPostsSource" ∧ m = "source" then some (.fut who m as []) else T.pureCall who m as
  | .ext x, [.tag t] => if m = "get" ∧ t = "EnableAdsOnlyTimeline" then some (.bool (a.on x))
    else if m = "get" ∧ t = "AdsOnlyTimelineViewerIds" then some (.list ((a.viewers x).map .nat)) else T.pureCall who m as
  | .unit, [_, _, _] => if m = "ComponentStats::begin" ∨ m = "tracing::error!" then some (.handle m) else T.pureCall who m as
  | _, _ => T.pureCall who m as

/-- The world whose calls `f` answers. -/
def worldOf (f : Call X → M (Event X K) Empty (V X × List (V X))) : World X (Event X K) :=
  { T.world (protoV {}) 0 with call := f, pure := pureCall T a }

/-- The world of `source`. A call of `run_pipeline` runs the text of `ScoredPostsServer`. -/
def innerWorld (n : Nat) : World X (Event X K) := worldOf T a (T.reach n)

/-- What a call from `enable` or `Source::run` reaches. `text` is what `source` runs. It is `Src.source`, except in the
negative controls. -/
def deeper (text : Rs) (n : Nat) (c : Call X) : M (Event X K) Empty (V X × List (V X)) :=
  match c.who, c.name with
  | .struct s _, m =>
    if s = "ScoredPostsSource" ∧ m = "source" then run (innerWorld T a n) text (c.who :: c.args)
    else if s = "ScoredPostsQuery" ∧ m = "is_ads_only_timeline" then run (innerWorld T a n) Activation.Src.query_is_ads_only_timeline (c.who :: c.args)
    else stuck
  | _, _ => stuck

/-- The world of `enable` and `Source::run`. -/
def outerWorld (text : Rs) (n : Nat) : World X (Event X K) := worldOf T a (deeper T a text n)

/-! ## `enable` -/

theorem any_nat (ns : List Nat) (n : Nat) : (ns.map (V.nat (X := X))).any (isNat n) = ns.any (· == n) := by
  rw [List.any_map]; rfl

theorem ads_source (n : Nat) (q : Query X) :
    run (innerWorld T a n) Activation.Src.query_is_ads_only_timeline [queryV q] = pure (.bool (a.only q), []) := by
  obtain ⟨fs, h⟩ := read q
  rw [h.eq]
  runs [Activation.Src.query_is_ads_only_timeline, innerWorld, worldOf, pureCall, h.params, h.user, HandlerProof.Servers.worldOf, HandlerProof.Servers.pureCall,
    HandlerProof.Servers.future, Services.pureCall, any_nat, and_pure, Ads.only]

/-- **The source is on unless the feed is an ads-only one**, from the texts of `enable` and `is_ads_only_timeline`. -/
theorem enable_source (text : Rs) (n : Nat) (q : Query X) :
    run (outerWorld T a text n) Activation.Src.ScoredPostsSource [self T, queryV q] = pure (.bool (!a.only q), []) := by
  have call : deeper T a text n ⟨queryV q, "is_ads_only_timeline", []⟩ = pure (.bool (a.only q), []) := ads_source T a n q
  obtain ⟨fs, h⟩ := read q
  unfold outerWorld
  generalize deeper T a text n = f at call ⊢
  rw [h.eq] at call ⊢
  runs [Activation.Src.ScoredPostsSource, worldOf, pureCall, HandlerProof.Servers.worldOf, HandlerProof.Servers.pureCall, HandlerProof.Servers.future,
    Services.pureCall, Services.remote, self, call]

/-! ## `source` -/

/-- The feed items of a finished run of the server: a row for each post, in order, and then the carousel if there is one. -/
def fedOf (r : Scored X) : List (Fed X) := r.posts.map .post ++ (r.carousel.map .carousel).toList

/-- A `Result` of `run_pipeline`. -/
def scoredReply : Except (V X) (Scored X) → V X
  | .ok r => .ok (scoredV r)
  | .error e => .err e

def fedReply : Except (V X) (Scored X) → Option (List (Fed X))
  | .ok r => some (fedOf r)
  | .error _ => none

theorem each_map {E α : Type} (f : V X → Ev X E (V X)) (g h : α → V X) (e : ∀ x, f (g x) = pure (h x)) (xs : List α) :
    each f (xs.map g) = pure (xs.map h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, each, e, ih, pure_bind]

/-- **The text of `source`, for every answer of the server.** An `Err` of the server is an `Err` of the source. -/
theorem source_of_reply (n : Nat) (q : Query X) (m : M (Event X K) Empty (Except (V X) (Scored X)))
    (call : T.reach n ⟨T.scoredServer, "run_pipeline", [queryV q]⟩ = gives scoredReply m) :
    run (innerWorld T a n) Src.source [self T, queryV q] = gives replyV (m >>= fun r => pure (fedReply r)) := by
  obtain ⟨fs, h⟩ := opened q
  rw [h.eq] at call ⊢
  simp only [Servers.scoredServer] at call
  runs [Src.source, innerWorld, worldOf, pureCall, HandlerProof.Servers.worldOf, HandlerProof.Servers.pureCall, HandlerProof.Servers.future,
    Services.pureCall, Services.remote, self, Servers.scoredServer, show T.reach n _ = _ from call, gives]
  refine step_congr rfl fun r => ?_
  rcases r with e | ⟨ps, c, r, t, b⟩
  · runs [scoredReply, fedReply, replyV]
  · rcases c with _ | vs <;>
      runs [scoredReply, fedReply, replyV, scoredV, carouselV, extsV, fedOf, innerWorld, worldOf, pureCall,
        HandlerProof.Servers.worldOf, HandlerProof.Servers.pureCall, HandlerProof.Servers.future, Services.pureCall, List.map_append, List.map_map]
    all_goals
      rw [each_map (fun x => pure (.struct "FeedItem" [("position", .int (0 : Nat)), ("item", .some (.con "Item::Post" x))])) V.ext
        (fedV ∘ .post) fun _ => rfl]
      runs [Option.toList, List.map_nil, List.map_cons]
      try rfl

/-! ## `Source::run` -/

/-- **What the pipeline runner calls**: the text of `Source::run` around the text of `source`. -/
theorem run_of_source (text : Rs) (n : Nat) (q : Query X) (m : M (Event X K) Empty (Option (List (Fed X))))
    (call : run (innerWorld T a n) text [self T, queryV q] = gives replyV m) :
    run (outerWorld T a text n) Src.sourceRun [self T, queryV q, .tag "PipelineStage::Source"] = gives replyV m := by
  have call : deeper T a text n ⟨self T, "source", [queryV q]⟩ = gives replyV m := call
  obtain ⟨fs, h⟩ := opened q
  unfold outerWorld
  generalize deeper T a text n = f at call ⊢
  rw [h.eq] at call ⊢
  simp only [self] at call
  runs [Src.sourceRun, worldOf, pureCall, HandlerProof.Servers.worldOf, HandlerProof.Servers.pureCall, HandlerProof.Servers.future,
    Services.pureCall, Services.remote, self, call, gives]
  refine step_congr rfl fun r => ?_
  cases r <;> runs [replyV, worldOf, pureCall, HandlerProof.Servers.worldOf, HandlerProof.Servers.pureCall, HandlerProof.Servers.future, Services.pureCall]

end
end PathProof
