import TopKProof.Source
import TopKProof.Model
import SelectorProof.Run
import Bridge.Value

/-!
What the parsed functions run against. Every function here that upstream defines is the parsed one, except
`CarouselScoring::from_query`, `CarouselScoring::score` and the instrumentation, which are parameters.
-/
namespace TopKProof
open Bridge SelectorProof
variable {F : Type}

/-! ## Three meanings that `Bridge.Semantics` leaves out -/

/-- A variable, or a field of one. Evaluating it twice is the same as once. -/
def isRead : Rs → Bool
  | .var _ => true
  | .field a _ => isRead a
  | _ => false

/-- `match e { P => a, …, _ => z }`, where every `P` is a name in capitals, as `if e == P { a } else …`.
`none` for any other list of arms. -/
def unitArms (e : Rs) : Rs → Option Rs
  | .cons (.arm .wild .nil z) .nil => .some z
  | .cons (.arm (.path p) .nil a) r => (unitArms e r).map fun r => .ite (.bin "==" e (.path p)) a r
  | _ => .none

/-- `Bridge.bindPat` knows a fixed list of variants and is stuck on any other name, because it could be a
constant. This reads a `match` on such names as comparisons, where a context has to say what each name is.
For an enum whose variants hold nothing, that is what `match` does. `ServedType` is one: its text is not
published, but the casts and derives in the published code need it to be. -/
def unitMatch : Rs → Rs := rewrite fun
  | .mtch e as => if isRead e then (unitArms e as).getD (.mtch e as) else .mtch e as
  | r => r

/-- A block that ends with a closure: the statements before it, its parameters and its body. -/
def endsInClosure : Rs → Option (Rs × Rs × Rs)
  | .cons (.clos ps b) .nil => .some (.nil, ps, b)
  | .cons h t => (endsInClosure t).map fun (ss, c) => (.cons h ss, c)
  | _ => .none

/-- A call of a function that returns the closure at the end of its body. `move` gives the closure every
variable it names. The value here holds all variables of the function, and `code`, which says where the
closure was written. -/
def makeClosure (G : Ctx F) (code : String) (f : Rs) : List (Arg F) → Env F → Res F (Val F) := fun as s =>
  match f with
  | .fn _ ps _ (.blk b) => match vArgs as, frame G.fm s ps as, endsInClosure b with
    | .some vs, .some (e, []), .some (ss, _) => if vs.any isRef then .stuck "arguments" else
      match stmts G ss e.reverse with
      | .ok _ st => .ok (.closure [("code", .str code), ("captured", .closure st)]) s
      | .panic => .panic
      | _ => .stuck "closure"
    | _, _, _ => .stuck "closure"
  | _ => .stuck "closure"

/-- A call `g(..)` of a local variable that holds the closure written in `f`. It runs with what the
closure captured. The body must have no side effect, so nothing is written back. -/
def callClosure (G : Ctx F) (code : String) (f : Rs) (g : String) : List (Arg F) → Env F → Res F (Val F) :=
  fun as s => match f with
  | .fn _ _ _ (.blk b) => match endsInClosure b, find g s, vArgs as with
    | .some (_, ps, body), .some (_, .closure [(_, .str c), (_, .closure st)]), .some vs =>
      if c = code ∧ isPure body = true ∧ vs.any isRef = false then
        match bindPats G.fm st ps vs with
        | .some (.some bs) => match eval G body (bs ++ st) with
          | .ok v _ | .ret v _ => .ok v s
          | .panic => .panic
          | _ => .stuck "closure"
        | _ => .stuck "closure"
      else .stuck "closure"
    | _, _, _ => .stuck "closure"
  | _ => .stuck "closure"

/-! ## Linking -/

/-- What selection runs against. `sel` is what the parsed `Selector::sort` needs. -/
structure World (F : Type) where
  sel : SelectorProof.Link F
  /-- `CarouselScoring::from_query` -/
  scoring : Val F → Val F
  /-- `CarouselScoring::score` -/
  carouselScore : List (Arg F) → Env F → Res F (Val F)

/-- Each enum variant is a value of its own. -/
def enums : List (String × Val F) :=
  ["RequestType::ForYou", popular, moe].map fun n => (n, ctorV n)

def plain (fm : FloatModel F) : Ctx F := { fm, consts := enums }

def sidFn (fm : FloatModel F) := callFn (plain fm) "Self" Src.sidSourceEnabled
def withSid (fm : FloatModel F) : Ctx F := { plain fm with fns := [("sid_source_enabled", sidFn fm)] }

def moeFn (fm : FloatModel F) := callFn (withSid fm) "Self" Src.moeSourceIsCarouselOnly
def isCarouselOnlyFn (fm : FloatModel F) := callFn (plain fm) "Self" (unitMatch Src.isCarouselOnly)
def isWantedFn (fm : FloatModel F) := callFn (plain fm) "Self" Src.isWanted
def isEnabledFn (fm : FloatModel F) :=
  callFn { plain fm with fns := [("is_wanted", isWantedFn fm)] } "Self" Src.isEnabled

def allowedName : String := "video_carousel::allowed_source"
def allowedFn (fm : FloatModel F) := makeClosure (withSid fm) allowedName (unitMatch Src.allowedSource)
def allowedCall (fm : FloatModel F) :=
  callClosure (withSid fm) allowedName (unitMatch Src.allowedSource) "allowed_source"

/-- The parsed `get_original_tweet_id` of `PostCandidate`. -/
def originalIdFn (fm : FloatModel F) := callFn { fm } "PostCandidate" Bridge.Src.getOriginalTweetId

def isVideoFn (fm : FloatModel F) := callFn (plain fm) "Self" Src.isCarouselVideo
def wasSeenFn (fm : FloatModel F) :=
  callFn { plain fm with meths := [("get_original_tweet_id", false, originalIdFn fm)] } "Self" Src.wasSeen
def openFn (fm : FloatModel F) := callFn (plain fm) "Self" Src.videoOpenScore

/-- The parsed `CarouselScoring::rank`. -/
def World.rank (W : World F) := callFn
  { plain W.sel.fm with fns := [("video_open_score", openFn W.sel.fm)],
                        meths := [("score", false, W.carouselScore), ("then_with", false, thenWithMeth)] }
  "Self" Src.rank

/-- The parsed `top_videos_by_carousel_score`. Its `sort_by` is the one `Selector::sort` uses. -/
def World.top (W : World F) := callFn
  { plain W.sel.fm with fns := [("is_carousel_video", isVideoFn W.sel.fm), ("was_seen", wasSeenFn W.sel.fm)],
                        meths := [("rank", false, W.rank), ("sort_by", true, sortMeth W.sel.fm W.sel.stable)] }
  "Self" Src.topVideos

def fromQueryFn (W : World F) : List (Arg F) → Env F → Res F (Val F)
  | [.val q], s => .ok (W.scoring q) s
  | _, _ => .stuck "from_query"

/-- `params::TOP_K_CANDIDATES_TO_SELECT`, from its text. -/
def limitConst (fm : FloatModel F) : List (String × Val F) :=
  match constV fm Bridge.Src.topKCandidates with
  | .some v => [("params::TOP_K_CANDIDATES_TO_SELECT", v)]
  | .none => []

theorem limitConst_eq (fm : FloatModel F) :
    limitConst fm = [("params::TOP_K_CANDIDATES_TO_SELECT", usz limit)] := rfl

/-- **The parsed `TopKScoreSelector::select`**, calling the parsed `Selector::sort` and the parsed
functions of `video_carousel.rs`. -/
def World.select (W : World F) := callFn
  { fm := W.sel.fm, consts := limitConst W.sel.fm
    fns := [("video_carousel::moe_source_is_carousel_only", moeFn W.sel.fm),
            ("video_carousel::is_carousel_only", isCarouselOnlyFn W.sel.fm),
            ("video_carousel::is_enabled", isEnabledFn W.sel.fm),
            (allowedName, allowedFn W.sel.fm), ("allowed_source", allowedCall W.sel.fm),
            ("video_carousel::top_videos_by_carousel_score", W.top),
            ("CarouselScoring::from_query", fromQueryFn W)]
    meths := [("sort", false, W.sel.sort)] }
  "Self" Src.select

/-- `from_query` returns a value, and `score` returns one number for each post, with no side effect. -/
structure Scores (W : World F) (q : Request F) (score : Post F → F) : Prop where
  value : isRef (W.scoring q.enc) = false
  score : ∀ c s, W.carouselScore [.val (W.scoring q.enc), .val (Post.enc c)] s = .ok (.flt (score c)) s

/-- `total_cmp` is a total preorder on every value, NaN included. -/
structure TotalLaws (fm : FloatModel F) : Prop where
  swap : ∀ a b, fm.total b a = (fm.total a b).swap
  trans : ∀ a b d, (fm.total a b != .gt) = true → (fm.total b d != .gt) = true →
    (fm.total a d != .gt) = true

end TopKProof
