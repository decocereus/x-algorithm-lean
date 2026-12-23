import RequestPathProof.Row
import RequestPathProof.Shape

/-! `RequestShape::build`, run from its text with all parsed functions above. -/
namespace RequestPathProof
open Bridge
open ForYou.Scoring (Arith Post')
open LocalValueProof (sourceV)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] (fm : FloatModel α)

/-! ## 1. Small pieces -/

/-- The value of `DPP_VALUE_MODEL_ID` in the text. -/
theorem model_source : constV fm Src.modelId = some (.str "dpp") := by simp [constV, rust, Src.modelId]

def viewerFn := callFn { fm } "Self" Src.viewerContext
/-- **The parsed `viewer_context_proto`** copies twelve fields. -/
theorem viewer_run (v : Viewer α) (s : Env α) : viewerFn fm [.val v.enc] s = .ok v.sent s := by
  have r1 := rd_opt fm Val.str v.version
  have r2 := rd_opt fm i64V v.resurrection
  simp [viewerFn, rust, Src.viewerContext, Viewer.enc, Viewer.sent, Viewer.fields, r1, r2]

/-- `slice::get` -/
def sliceGet : List (Arg α) → Env α → Res α (Val α)
  | [.val (.list vs), .val (.int _ i)], s => .ok (optV id vs[i.toNat]?) s
  | _, _ => .stuck "get"

theorem get_run (vs : List (Val α)) (i : Nat) (s : Env α) : sliceGet [.val (.list vs), .val (usz i)] s = .ok (optV id vs[i]?) s := rfl

/-- `pb::RankRequest::default()` -/
def blankRequest : Val α := .struct "pb::RankRequest" [("viewer_id", u64 0), ("request_timestamp_ms", u64 0), ("candidates", .list []), ("value_model_id", .str ""),
  ("compute_value_model", .bool false), ("viewer", .none), ("topic_request", .bool false), ("include_top_heads", .bool false), ("include_all_heads", .bool false),
  ("dpp_history", .list []), ("request_type", i32V 0), ("viewer_following_count", u32V 0), ("experiment_payload", noBytes)]

def buildCtx (E : Elsewhere α) : Ctx α where
  fm := fm
  self := "RequestShape"
  consts := [("DPP_VALUE_MODEL_ID", .str "dpp")]
  fns := [("u64::try_from", tryU64), ("viewer_context_proto", viewerFn fm), ("under_the_hood::includes_top_heads", topHeadsFn fm),
    ("heads_card::shows_exact", exactFn fm), ("dpp_history", outer fun q => .list (E.history q)), ("served_request_type", outer E.servedType),
    ("proto_request_type", outer E.wireType), ("Option::as_ref", sameFn), ("Default::default", fun _ s => .ok blankRequest s),
    ("request_payload", fun as s => match as with
      | [.val q, .val (.list cs), .val (.bool d), .val (.bool h), .val (.bool p)] => .ok (bytesOf (E.payload q cs d h p)) s
      | _ => .stuck "request_payload")]
  meths := [("get", false, sliceGet), ("candidate", false, rowFn fm E), ("to_string", false, sameFn), ("is_topic_request", false, topicFn fm), ("into", false, sameFn),
    ("unwrap_or_default", false, fun as s => match as with
      | [.val (.some v)] => .ok v s | [.val .none] => .ok (Labels.enc {}) s | _ => .stuck "unwrap_or_default")]
/-- **The parsed `RequestShape::build`.** -/
def buildFn (E : Elsewhere α) := callFn (buildCtx fm E) "RequestShape" Src.build

/-! ## 2. One row -/

/-- What `enumerate` gives for place `i`. -/
def placed (p : (Given α × Near α) × Nat) : Val α := .tup [usz p.2, .tup [p.1.1.enc, p.1.2.enc]]

theorem placed_list (gs : List (Given α)) (ns : List (Near α)) :
    ((List.zipWith (fun a b : Val α => Val.tup [a, b]) (gs.map Given.enc) (ns.map Near.enc)).zipIdx.map fun p => .tup [usz p.2, p.1]) =
      (gs.zip ns).zipIdx.map placed := by
  have : List.zipWith (fun a b : Val α => Val.tup [a, b]) (gs.map Given.enc) (ns.map Near.enc) = (gs.zip ns).map fun p => .tup [p.1.enc, p.2.enc] := by
    rw [List.zipWith_map, List.zip, List.map_zipWith]
  rw [this, List.zipIdx_map, List.map_map]; rfl

/-- The closure of the text: its body. -/
def bodyOf : Rs → Rs
  | .fn _ _ _ (.blk (.cons (.letS _ _ (.mcall (.mcall _ _ _ (.cons (.clos _ b) _)) _ _ _) _) _)) => b
  | _ => .nil

theorem body_run (E : Elsewhere α) (h : Shape) (ts : List (Option (Val α))) (ls : List Labels) (g : Given α) (n : Near α) (i : Nat) (C N Q : Val α) :
    let env : Env α := [("labels", .list (ls.map Labels.enc)), ("topics", .list (ts.map (optV id))), ("local", N), ("candidates", C), ("query", Q), ("self", h.enc)]
    eval (buildCtx fm E) (bodyOf Src.build) (("local", n.enc) :: ("c", g.enc) :: ("i", usz i) :: env) =
      .ok (rowOf E h g n (ts[i]?.join) (labelsAt ls n i)).enc (("local", n.enc) :: ("c", g.enc) :: ("i", usz i) :: env) := by
  intro env
  simp only [env, Src.build, bodyOf]
  have r := row_run fm E h g n (ts[i]?.join) (labelsAt ls n i)
  have a := n.computed.negative
  have b := n.computed.quality
  simp only [Shape.enc, Given.enc, Near.enc, Labels.enc, labelsAt] at r ⊢
  cases h1 : ls[i]? <;> cases h2 : ts[i]? <;>
    simp [buildCtx, rust, get_run, sameFn, overlay, Labels.enc, a, b, h1, h2] at r ⊢ <;> (rw [r]; rfl)

/-! ## 3. All rows -/

/-- The expression behind `let proto_candidates`. -/
def rowsText : Rs → Rs
  | .fn _ _ _ (.blk (.cons (.letS _ _ e _) _)) => e
  | _ => .nil

theorem rows_run (E : Elsewhere α) (h : Shape) (gs : List (Given α)) (ns : List (Near α)) (ts : List (Option (Val α))) (ls : List Labels) (Q : Val α) :
    let env : Env α := [("labels", .list (ls.map Labels.enc)), ("topics", .list (ts.map (optV id))), ("local", .list (ns.map Near.enc)),
      ("candidates", .list (gs.map Given.enc)), ("query", Q), ("self", h.enc)]
    eval (buildCtx fm E) (rowsText Src.build) env = .ok (.list ((rowsOf E h gs ns ts ls).map Row.enc)) env := by
  intro env
  have b := fun g n i => body_run fm E h ts ls g n i (.list (gs.map Given.enc)) (.list (ns.map Near.enc)) Q
  have pure : isPure (bodyOf Src.build) = true := by decide +kernel
  have pl : (List.zipWith (fun (g : Given α) (n : Near α) => Val.tup [g.enc, n.enc]) gs ns).zipIdx.map (fun p => .tup [usz p.2, p.1]) = (gs.zip ns).zipIdx.map placed := by
    have := placed_list gs ns
    rw [List.zipWith_map] at this; exact this
  have shape : rowsText Src.build = .mcall (.mcall (.mcall (.mcall (.mcall (.var "candidates") "iter" .nil .nil) "zip" .nil (.cons (.var "local") .nil)) "enumerate" .nil .nil)
      "map" .nil (.cons (.clos (.cons (.tup (.cons (.var "i") (.cons (.tup (.cons (.var "c") (.cons (.var "local") .nil))) .nil))) .nil) (bodyOf Src.build)) .nil)) "collect" .nil .nil := rfl
  rw [shape]
  generalize bodyOf Src.build = body at b pure
  clear shape
  simp only [env] at b ⊢
  have f1 : (buildCtx fm E).fm = fm := rfl
  have f2 : (buildCtx fm E).meths = [("get", false, sliceGet), ("candidate", false, rowFn fm E), ("to_string", false, sameFn), ("is_topic_request", false, topicFn fm), ("into", false, sameFn),
    ("unwrap_or_default", false, fun as s => match as with
      | [.val (.some v)] => .ok v s | [.val .none] => .ok (Labels.enc {}) s | _ => .stuck "unwrap_or_default")] := rfl
  have run : ∀ (k : Fun α), (∀ g n i, k [placed ((g, n), i)] env = .ok (rowOf E h g n (ts[i]?.join) (labelsAt ls n i)).enc env) →
      mapF k ((gs.zip ns).zipIdx.map placed) env = .ok ((rowsOf E h gs ns ts ls).map Row.enc) env := by
    intro k hk
    exact mapF_eq k placed (fun p => rowOf E h p.1.1 p.1.2 (ts[p.2]?.join) (labelsAt ls p.1.2 p.2)) Row.enc env _ fun p _ => hk p.1.1 p.1.2 p.2
  simp only [env] at run
  simp [rust, f1, f2, pure, pl]
  rw [run]
  · rfl
  · intro g n i
    simp [placed, rust, f1, b, popTo]

/-! ## 4. The request -/

variable {t fq : List (String × Val α)} {f : Flags} {a : Ask α}

/-- **The parsed `RequestShape::build`** returns `requestOf`: for any switches, shape, query, posts, local results, topics and labels, and for lists
of any lengths. -/
theorem build_run (E : Elsewhere α) (h : Shape) (F : f.In t) (A : a.In t fq) (nq : String) (gs : List (Given α)) (ns : List (Near α)) (ts : List (Option (Val α)))
    (ls : List Labels) (s : Env α) :
    buildFn fm E [.val h.enc, .val (.struct nq fq), .val (.list (gs.map Given.enc)), .val (.list (ns.map Near.enc)), .val (.list (ts.map (optV id))),
      .val (.list (ls.map Labels.enc))] s = .ok (requestOf E h f a (.struct nq fq) gs ns ts ls).enc s := by
  have rows := rows_run fm E h gs ns ts ls (.struct nq fq)
  have top := fun s => top_run fm F A nq s
  have ex := fun s => exact_run fm F A nq s
  have tp := fun s => topic_run fm A nq s
  have vw := fun v s => viewer_run fm v s
  have q1 := A.user; have q2 := A.time; have q3 := A.viewer
  rw [buildFn]
  rw [Src.build] at rows ⊢
  simp only [rowsText] at rows
  generalize Rs.mcall _ "collect" _ _ = init at rows ⊢
  generalize hr : Rs.struct "pb::RankRequest" _ _ = req
  generalize hp : Rs.ite (.or _ _) _ _ = payload
  let R := requestOf E h f a (.struct nq fq) gs ns ts ls
  let env : List (String × Val α) := [("proto_candidates", .list (R.rows.map Row.enc)), ("labels", .list (ls.map Labels.enc)), ("topics", .list (ts.map (optV id))),
    ("local", .list (ns.map Near.enc)), ("candidates", .list (gs.map Given.enc)), ("query", .struct nq fq), ("self", h.enc)]
  have first : eval (buildCtx fm E) req env = .ok ({ R with payload := none } : Request α).enc env := by
    subst hr
    obtain ⟨-, -, -, -, d, -, -, -, -⟩ := h
    simp only [env, R, requestOf]
    generalize rowsOf E _ gs ns ts ls = rs
    cases d <;> cases q4 : a.viewer <;>
      simp [buildCtx, rust, Shape.enc, blankRequest, overlay, Request.enc, stampV, orZero, natOf, tryU64, sameFn, outer, i64V, rd_opt, top, ex, tp, vw, q1, q2, q3, q4]
  have second : eval (buildCtx fm E) payload (("request", ({ R with payload := none } : Request α).enc) :: env) = .ok .unit (("request", R.enc) :: env) := by
    subst hp
    obtain ⟨d, -, i, p, -, -, -, -, -⟩ := h
    simp only [env, R, requestOf]
    generalize rowsOf E _ gs ns ts ls = rs
    cases d <;> cases i <;> cases p <;> simp [buildCtx, rust, Shape.enc, Request.enc, sameFn, bytesOf, noBytes]
  have s2 : ∀ x y s, stmts (buildCtx fm E) (.cons payload (.cons x y)) s = (eval (buildCtx fm E) payload s).bind fun _ s => stmts (buildCtx fm E) (.cons x y) s := by
    intro x y s; subst hp; simp only [stmts]
  clear hr hp
  have f1 : (buildCtx fm E).fm = fm := rfl
  have whole : Ctx.mk fm (buildCtx fm E).consts (buildCtx fm E).fns (buildCtx fm E).meths (buildCtx fm E).decls [] "RequestShape" = buildCtx fm E := rfl
  have hh : ∃ hs, (h.enc : Val α) = .struct "RequestShape" hs := ⟨_, rfl⟩
  have e0 : ∃ rs, ({ R with payload := none } : Request α).enc = .struct "pb::RankRequest" rs := ⟨_, rfl⟩
  have e1 : ∃ rs, R.enc = .struct "pb::RankRequest" rs := ⟨_, rfl⟩
  have e2 : rowsOf E h gs ns ts ls = R.rows := rfl
  rw [e2] at rows
  show _ = Res.ok R.enc s
  simp only [env] at first second
  clear env e2
  generalize ({ R with payload := none } : Request α).enc = V0 at *
  generalize R.enc = V1 at *
  obtain ⟨hs, hh⟩ := hh
  obtain ⟨rs0, e0⟩ := e0
  obtain ⟨rs1, e1⟩ := e1
  rw [hh] at rows first second
  rw [hh]
  subst e0 e1
  simp [rust, f1, whole, rows, first, second, s2]

end RequestPathProof
