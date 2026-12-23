import LateSelectionProof.Posts
import LateSelectionProof.Source
import TopKProof.Context
import TopKProof.Run

/-!
What the late filters run against.

`Bridge.Semantics` leaves six things out that these texts use. Each gets its meaning here and nowhere else.

* `&v[..n]` is the first `n` elements. It panics if there are fewer.
* `match e { Some(P) => a, …, Some(_) => y, None => z }`, where every `P` is a variant that holds nothing, is read as comparisons with `Some(P)`, then
  `is_some`. A context has to say what each `P` is. `BrandSafetyVerdict` is such an enum and derives `PartialEq`.
* `Iterator::skip` and `Iterator::flatten` of an iterator that is already evaluated.
* `usize::saturating_sub`.
* `bool::then`. `Bridge` knows only `Ordering::then`.
* `OnceLock::set` writes if the cell is empty, and else gives the value back.

Four functions stay parameters: `excluded_safety_labels`, `CarouselScoring::from_query`, `select_videos`, and what `Filter::run` calls for its statistics.
-/
namespace LateSelectionProof
open Bridge SelectorProof
open TopKProof (rewrite isRead call handle unitV)
variable {F : Type}

/-! ## Six meanings -/

def prefixName : String := "&[..]"
/-- `a[..n]` as a call of `prefixFn`. The name is not an identifier, so no program can define it. -/
def prefixes : Rs → Rs := rewrite fun
  | .index a (.range .nil n) => .call (.var prefixName) (.cons a (.cons n .nil))
  | r => r
def prefixFn : List (Arg F) → Env F → Res F (Val F)
  | [.val (.list vs), .val (.int .usize n)], s => if n.toNat ≤ vs.length then .ok (.list (vs.take n.toNat)) s else .panic
  | _, _ => .stuck prefixName

/-- The arms `Some(P) => a, …, Some(_) => y, None => z` as comparisons. `none` for any other arms. -/
def someArms (e : Rs) : Rs → Option Rs
  | .cons (.arm (.call (.path "Some") (.cons .wild .nil)) .nil y) (.cons (.arm (.path "None") .nil z) .nil) =>
    some (.ite (.mcall e "is_some" .nil .nil) y z)
  | .cons (.arm (.call (.path "Some") (.cons (.path p) .nil)) .nil a) r =>
    (someArms e r).map fun r => .ite (.bin "==" e (.call (.path "Some") (.cons (.path p) .nil))) a r
  | _ => none
def someMatch : Rs → Rs := rewrite fun
  | .mtch e as => if isRead e then (someArms e as).getD (.mtch e as) else .mtch e as
  | r => r

def skipMeth : List (Arg F) → Env F → Res F (Val F)
  | [.val (.list vs), .val (.int .usize n)], s => .ok (.list (vs.drop n.toNat)) s
  | _, _ => .stuck "skip"
def joinLists : List (Val F) → Option (List (Val F))
  | [] => some []
  | .list vs :: r => (joinLists r).map (vs ++ ·)
  | _ => none
def flattenMeth : List (Arg F) → Env F → Res F (Val F)
  | [.val (.list vs)], s => need ((joinLists vs).map .list) s "flatten"
  | _, _ => .stuck "flatten"
def saturatingMeth : List (Arg F) → Env F → Res F (Val F)
  | [.val (.int .usize a), .val (.int _ b)], s => .ok (usz (a.toNat - b.toNat)) s
  | _, _ => .stuck "saturating_sub"
def thenMeth : List (Arg F) → Env F → Res F (Val F)
  | [.val (.bool b), .fn _ f], s => if b then (f [] s).bind fun v s => .ok (.some v) s else .ok .none s
  | _, _ => .stuck "then"
/-- `set` on the place of a cell. The text drops the `Result`. Here it says whether the cell was written. -/
def setMeth (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ref l p), .val v], s => match readPl fm (l, p) s with
    | some .none => need (writePl fm (l, p) (.some v) s) s "set" |>.bind fun s' _ => .ok (.bool true) s'
    | some (.some _) => .ok (.bool false) s
    | _ => .stuck "set"
  | _, _ => .stuck "set"
def asStrFn : List (Arg F) → Env F → Res F (Val F)
  | [.val (.str x)], s => .ok (.str x) s
  | _, _ => .stuck "as_str"

/-! ## The filters -/

/-- The parsed `vf_filter.rs`, `ancillary_vf_filter.rs`, `ancestor_video_filter.rs` and `dedup_conversation_filter.rs`, each `filter` with the parsed functions
that it calls. The texts are those of `Bridge.Src`, which `Bridge.Filters`, `Bridge.Filters2` and `Bridge.Stateful` run on another encoding of a post. -/
def vfFn (fm : FloatModel F) := callFn (pctx fm [("should_drop_action", shouldDropFn fm)]) "Self" Bridge.Src.vfFilter
def ancillaryFn (fm : FloatModel F) := callFn (pctx fm) "Self" Bridge.Src.ancillaryVfFilter
def ancestorFn (fm : FloatModel F) := callFn (pctx fm) "Self" Bridge.Src.ancestorVideoFilter
def dedupFn (fm : FloatModel F) := callFn (pctx fm [("get_conversation_id", convoFn fm)]) "Self" Bridge.Src.dedupConversationFilter

/-- `BrandSafetyVerdict::HighRisk` and `MediumRisk` are values of their own, and `RESULT_SIZE` is from its text. -/
def highRisk : String := "BrandSafetyVerdict::HighRisk"
def mediumRisk : String := "BrandSafetyVerdict::MediumRisk"
def lateConsts (fm : FloatModel F) : List (String × Val F) :=
  (highRisk, ctorV highRisk) :: (mediumRisk, ctorV mediumRisk) :: (match constV fm Src.resultSize with | some v => [("RESULT_SIZE", v)] | none => [])
theorem lateConsts_eq (fm : FloatModel F) :
    lateConsts fm = [(highRisk, ctorV highRisk), (mediumRisk, ctorV mediumRisk), ("RESULT_SIZE", usz 35)] := rfl

/-- `md5_hashes` -/
def md5Fn (fm : FloatModel F) := callFn { fm, fns := [("String::as_str", asStrFn)], meths := [("flatten", false, flattenMeth)] } "Self" Src.md5Hashes
/-- `shows_carousel_video` -/
def showsFn (fm : FloatModel F) := callFn { fm, fns := [("md5_hashes", md5Fn fm)] } "Self" Src.showsCarouselVideo

/-- What `VideoCarouselFilter` gets from functions that are not modelled. -/
structure Picker (F : Type) where
  /-- `excluded_safety_labels` -/
  excluded : Val F → List Int
  /-- `CarouselScoring::from_query` -/
  scoring : Val F → Val F
  /-- `select_videos` -/
  select : List (Arg F) → Env F → Res F (Val F)

def valueFn (f : Val F → Val F) : List (Arg F) → Env F → Res F (Val F)
  | [.val q], s => .ok (f q) s
  | _, _ => .stuck "query"

def carouselCtx (fm : FloatModel F) (P : Picker F) : Ctx F where
  fm := fm
  consts := lateConsts fm
  fns := [(prefixName, prefixFn), ("excluded_safety_labels", valueFn fun q => .list ((P.excluded q).map i32V)),
    (TopKProof.allowedName, TopKProof.allowedFn fm), ("allowed_source", TopKProof.allowedCall fm), ("video_carousel::was_seen", TopKProof.wasSeenFn fm),
    ("CarouselScoring::from_query", valueFn P.scoring), ("video_carousel::select_videos", P.select), ("video_carousel::shows_carousel_video", showsFn fm)]
  meths := [("skip", false, skipMeth), ("saturating_sub", false, saturatingMeth), ("then", false, thenMeth), ("set", true, setMeth fm)]

open Lean Elab Command Term Meta in
/-- `read_forms b f` adds `b`, the tree of the embedded text `f` with the two forms above read, and `b_eq : prefixes (someMatch f) = b`. The proof is `rfl`,
so the kernel computes the tree from that of `f`. -/
elab "read_forms " id:ident f:ident : command => do
  let f ← liftCoreM <| realizeGlobalConstNoOverload f
  let some (.defnInfo d) := (← getEnv).find? (f ++ `src) | throwError "no text of {f}"
  let .lit (.strVal src) := d.value | throwError "no text of {f}"
  let some r := parseItem src | throwError "{f}: outside the Rust fragment"
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    addAndCompile <| .defnDecl { name := n, levelParams := [], type := mkConst ``Rs, value := toExpr (prefixes (someMatch r)), hints := .abbrev, safety := .safe }
    enableRealizationsForConst n
    let lhs := mkApp (mkConst ``prefixes) (mkApp (mkConst ``someMatch) (mkConst f))
    addDecl <| .thmDecl {
      name := n.appendAfter "_eq", levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Rs) lhs (mkConst n)
      value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Rs) (mkConst n) }

-- The text of `VideoCarouselFilter::filter` with the two forms above read.
read_forms carouselBody Src.carouselFilter
/-- **The parsed `VideoCarouselFilter::filter`.** -/
def carouselFn (fm : FloatModel F) (P : Picker F) := callFn (carouselCtx fm P) "Self" carouselBody

/-- What the argument `query` holds when the body ends. `callFn` throws it away, because `query` is a `&`. A cell can be written through one. -/
def queryAfter (G : Ctx F) (f : Rs) (as : List (Arg F)) (s : Env F) : Option (Val F) := match f with
  | .fn _ ps _ body => match frame G.fm s ps as with
    | some (e, _) => match eval G body e.reverse with
      | .ok _ s' | .ret _ s' => atLevel 1 s'
      | _ => none
    | _ => none
  | _ => none

/-- `Filter::enable`, which the first, second and fourth filter do not replace. -/
def alwaysFn (fm : FloatModel F) := callFn { fm } "Self" Src.alwaysOn
def ancestorOnFn (fm : FloatModel F) := callFn { fm } "Self" Src.ancestorOn
/-- The parsed `video_carousel::is_enabled`, which `select` asks too. -/
def carouselOnFn (fm : FloatModel F) := callFn { fm, fns := [("video_carousel::is_enabled", TopKProof.isEnabledFn fm)] } "Self" Src.carouselOn

/-! ## `Filter::run` -/

/-- What `Filter::run` and `Filter::stat` call for statistics and tracing. Each may panic. -/
structure Meters (F : Type) where
  name : List (Val F) → Option String
  typeName : List (Val F) → Option String
  begin : List (Val F) → Option (List (Val F))
  finish : List (Val F) → Option Unit
  current : List (Val F) → Option (List (Val F))
  record : List (Val F) → Option Unit
  /-- `format!("{:.3}", rate)` -/
  digits : F → String
  receiver : List (Val F) → Option (Option (List (Val F)))
  labels : List (Val F) → Option (List (Val F))
  incr : List (Val F) → Option Unit

def Meters.format (P : Meters F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.str t), .val (.flt x)], s => if t = "{:.3}" then .ok (.str (P.digits x)) s else .stuck "format!"
  | [.val (.str t), .val (.str x)], s => if t = "{}.run" then .ok (.str (x ++ ".run")) s else .stuck "format!"
  | _, _ => .stuck "format!"

/-- The parsed `Filter::stat`. -/
def Meters.stat (P : Meters F) (fm : FloatModel F) := callFn
  { fm := fm
    fns := [("global_stats_receiver", call P.receiver (optV (handle "StatsReceiver"))), ("format!", P.format)]
    meths := [("name", false, call P.name .str), ("as_str", false, asStrFn), ("stat_labels", false, call P.labels .list), ("incr", false, call P.incr unitV)] }
  "Self" Src.filterStat

/-- **The parsed `Filter::run`** around a `filter`. -/
def Meters.run (P : Meters F) (fm : FloatModel F) (filter : List (Arg F) → Env F → Res F (Val F)) := callFn
  { fm := fm
    fns := [("ComponentStats::begin", call P.begin (handle "ComponentStats")), ("type_name_of_val", call P.typeName .str),
      ("Span::current", call P.current (handle "Span")), ("format!", P.format)]
    meths := [("name", false, call P.name .str), ("filter", false, filter), ("finish_filter", false, call P.finish unitV),
          ("record", false, call P.record unitV), ("as_str", false, asStrFn), ("stat", false, P.stat fm)] }
  "Self" Src.filterRun
end LateSelectionProof
