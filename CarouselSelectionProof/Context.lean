import CarouselSelectionProof.Source
import CarouselSelectionProof.Model
import TopKProof.Leaves

/-!
What `select_videos` and the functions that it calls run against. Every function here that upstream defines is the parsed one, except `CarouselScoring::score`, which is a
parameter.

`Bridge.Semantics` leaves some things out that these texts use, or is stuck on their arguments. Each gets its meaning here and nowhere else.

* **Sets of slices.** `Bridge.valEq` does not compare lists, so the library's `HashSet` is stuck on `&[i32]`. Here two slices are equal if they have the same length and
  equal elements, as Rust's `==` on slices and their `Hash` have it. `contains`, `insert` and `extend` use this. If a comparison is not defined, they are stuck.
* **A set is a list that may hold an element twice.** `insert` and `extend` append. The texts only ask `contains` of a set, and drop what `insert` returns. Its length and its
  order cannot be read: `Bridge.eval` is stuck on `len` and on iteration of a set.
* `Iterator::flat_map` of an iterator that is already evaluated, with a closure that has no side effect.
* `Vec::as_slice` and `Option::as_deref` give the same value.
* `f64::from` of an `f32` gives the same number. `f64` holds every `f32` exactly. `f64::sqrt` is a parameter `root`. Nothing is assumed of it.
-/
namespace CarouselSelectionProof
open Bridge SelectorProof
open LateSelectionProof (Late joinLists md5Fn prefixName prefixFn)
variable {F : Type}

/-! ## Keys -/

def sameAll (fm : FloatModel F) : List (Val F) → List (Val F) → Option Bool
  | [], [] => some true
  | x :: xs, y :: ys => match valEq fm x y, sameAll fm xs ys with
    | some a, some b => some (a && b)
    | _, _ => none
  | _, _ => some false
/-- Equality of the keys of a set. `none` if it is not defined. -/
def sameKey (fm : FloatModel F) : Val F → Val F → Option Bool
  | .list xs, .list ys => sameAll fm xs ys
  | a, b => valEq fm a b
/-- Whether a key is in a set. `none` if one comparison is not defined. -/
def hasKey (fm : FloatModel F) (k : Val F) : List (Val F) → Option Bool
  | [] => some false
  | x :: xs => match sameKey fm x k, hasKey fm k xs with
    | some a, some b => some (a || b)
    | _, _ => none

/-! ## Methods -/

def containsMeth (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.set vs), .val k], s => need ((hasKey fm k vs).map .bool) s "contains"
  | _, _ => .stuck "contains"
def insertMeth (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ref l p), .val k], s => match readPl fm (l, p) s with
    | some (.set vs) => match hasKey fm k vs with
      | some b => need (writePl fm (l, p) (.set (vs ++ [k])) s) s "insert" |>.bind fun s' _ => .ok (.bool !b) s'
      | none => .stuck "insert"
    | _ => .stuck "insert"
  | _, _ => .stuck "insert"
/-- A set or a vector with more elements. -/
def addAll : Val F → List (Val F) → Option (Val F)
  | .set vs, us => some (.set (vs ++ us))
  | .list vs, us => some (.list (vs ++ us))
  | _, _ => none
def extendMeth (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ref l p), .val w], s => match (readPl fm (l, p) s).bind fun v => (iterOf fm s w).bind (addAll v) with
    | some v => need (writePl fm (l, p) v s) s "extend" |>.bind fun s' _ => .ok .unit s'
    | none => .stuck "extend"
  | _, _ => .stuck "extend"
def flatMapMeth : List (Arg F) → Env F → Res F (Val F)
  | [.val (.list vs), .fn true f], s => (mapF f vs s).lazy.bind fun us s => need ((joinLists us).map .list) s "flat_map"
  | _, _ => .stuck "flat_map"
def sameMeth : List (Arg F) → Env F → Res F (Val F)
  | [.val v], s => .ok v s
  | _, _ => .stuck "same"
def widenFn : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ctor n [.flt x])], s => if n = "f32" then .ok (.flt x) s else .stuck "f64::from"
  | _, _ => .stuck "f64::from"
def rootMeth (root : F → F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.flt x)], s => .ok (.flt (root x)) s
  | _, _ => .stuck "sqrt"

/-! ## Constants, from their texts -/

def constOf (fm : FloatModel F) (n : String) (f : Rs) : List (String × Val F) := match constV fm f with
  | some v => [(n, v)]
  | none => []
theorem most_source (fm : FloatModel F) : constOf fm "VIDEO_CAROUSEL_MAX_VIDEOS" Src.maxVideos = [("VIDEO_CAROUSEL_MAX_VIDEOS", usz most)] := rfl
theorem least_source (fm : FloatModel F) : constOf fm "VIDEO_CAROUSEL_MIN_VIDEOS" Src.minVideos = [("VIDEO_CAROUSEL_MIN_VIDEOS", usz least)] := rfl
theorem ratio_source (fm : FloatModel F) :
    constOf fm "MAX_VERTICAL_ASPECT_RATIO" Src.maxAspectRatio = [("MAX_VERTICAL_ASPECT_RATIO", .flt (fm.lit 10 1))] := rfl

/-! ## Linking -/

/-- What `select_videos` runs against. -/
structure Parts (F : Type) where
  fm : FloatModel F
  /-- `f64::sqrt` -/
  root : F → F
  /-- `slice::sort_by` -/
  stable : SortFn F
  /-- `CarouselScoring::score` -/
  score : List (Arg F) → Env F → Res F (Val F)

section
variable (fm : FloatModel F) (root : F → F)
/-- The parsed `get_original_author_id`. -/
def authorFn := callFn { fm := fm } "PostCandidate" Src.originalAuthor
def codeCtx : Ctx F where
  fm := fm
  fns := [(prefixName, prefixFn)]
  meths := [("as_deref", false, sameMeth)]
/-- The parsed `semantic_id_prefix`. -/
def codeFn := callFn (codeCtx fm) "PostCandidate" codeBody
def verticalCtx : Ctx F where
  fm := fm
  consts := constOf fm "MAX_VERTICAL_ASPECT_RATIO" Src.maxAspectRatio
/-- The parsed `is_vertical`. -/
def verticalFn := callFn (verticalCtx fm) "Self" Src.isVertical
def cosineCtx : Ctx F where
  fm := fm
  fns := [("f64::from", widenFn)]
  meths := [("sqrt", false, rootMeth root)]
/-- The parsed `cosine_similarity`. -/
def cosineFn := callFn (cosineCtx fm root) "Self" Src.cosineSimilarity
def takeCtx : Ctx F where
  fm := fm
  consts := constOf fm "VIDEO_CAROUSEL_MAX_VIDEOS" Src.maxVideos
  fns := [("md5_hashes", md5Fn fm), ("cosine_similarity", cosineFn fm root)]
  meths := [("flat_map", false, flatMapMeth), ("contains", false, containsMeth fm), ("insert", true, insertMeth fm), ("extend", true, extendMeth fm),
    ("get_original_author_id", false, authorFn fm), ("semantic_id_prefix", false, codeFn fm), ("as_slice", false, sameMeth)]
/-- **The parsed `take_distinct`.** -/
def takeFn := callFn (takeCtx fm root) "Self" Src.takeDistinct
end

/-- The parsed `CarouselScoring::rank`. -/
def Parts.rank (P : Parts F) := callFn
  { TopKProof.plain P.fm with fns := [("video_open_score", TopKProof.openFn P.fm)], meths := [("score", false, P.score), ("then_with", false, thenWithMeth)] }
  "Self" TopKProof.Src.rank
def Parts.ctx (P : Parts F) : Ctx F where
  fm := P.fm
  consts := constOf P.fm "VIDEO_CAROUSEL_MIN_VIDEOS" Src.minVideos
  fns := [("is_carousel_video", TopKProof.isVideoFn P.fm), ("is_vertical", verticalFn P.fm), ("take_distinct", takeFn P.fm P.root)]
  meths := [("rank", false, P.rank), ("sort_by", true, sortMeth P.fm P.stable)]
/-- **The parsed `select_videos`.** -/
def Parts.select (P : Parts F) := callFn P.ctx "Self" Src.selectVideos

/-- `sv` is a value, and `CarouselScoring::score` on it returns one number for each post that `select_videos` can read, with no side effect. -/
structure Scores (P : Parts F) (sv : Val F) (score : Late F → F) : Prop where
  value : isRef sv = false
  score : ∀ (c : Clip F) s, P.score [.val sv, .val c.enc] s = .ok (.flt (score c.post)) s

end CarouselSelectionProof
