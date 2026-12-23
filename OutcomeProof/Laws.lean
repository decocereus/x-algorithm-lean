import OutcomeProof.Model

/-! How the evaluator steps, and how the encoded values are read and written. -/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc setAssoc)
set_option linter.unusedSimpArgs false
variable {F α β γ : Type}

/-! ## Steps -/

@[outcome] theorem next_go (a : α) (s : Env F) (f : α → Env F → M F (Flow F β)) : next (go a s) f = f a s := rfl
@[outcome] theorem next_ret (v : Val F) (f : α → Env F → M F (Flow F β)) : next (pure (.ret v)) f = pure (.ret v) := rfl
@[outcome] theorem next_bind (m : M F γ) (g : γ → M F (Flow F α)) (f : α → Env F → M F (Flow F β)) :
    next (m >>= g) f = m >>= fun a => next (g a) f := by unfold next; rw [bind_assoc]
@[outcome] theorem next_stuck (w : String) (f : α → Env F → M F (Flow F β)) : next (stuck w) f = stuck w := rfl
@[outcome] theorem next_panic (f : α → Env F → M F (Flow F β)) : next (panic) f = panic := rfl
@[outcome] theorem within_go (s t : Env F) (a : α) : within s (go a t) = go a (leave s.length t) := rfl
@[outcome] theorem within_ret (s : Env F) (v : Val F) : within s (pure (.ret v) : M F (Flow F α)) = pure (.ret v) := rfl
@[outcome] theorem within_bind (s : Env F) (m : M F γ) (g : γ → M F (Flow F α)) :
    within s (m >>= g) = m >>= fun a => within s (g a) := by unfold within; rw [bind_assoc]
@[outcome] theorem within_stuck (s : Env F) (w : String) : within s (stuck w : M F (Flow F α)) = stuck w := rfl
@[outcome] theorem within_panic (s : Env F) : within s (panic : M F (Flow F α)) = panic := rfl
@[outcome] theorem alone_go (v : Val F) (s : Env F) : alone (go v s) = pure v := rfl
@[outcome] theorem alone_bind (m : M F γ) (g : γ → M F (Flow F (Val F))) :
    alone (m >>= g) = m >>= fun a => alone (g a) := by unfold alone; rw [bind_assoc]
@[outcome] theorem alone_panic : alone (panic : M F (Flow F (Val F))) = panic := rfl
@[outcome] theorem done_go (v : Val F) (s : Env F) : done (go v s) = pure v := rfl
@[outcome] theorem done_ret (v : Val F) : done (pure (.ret v)) = pure v := rfl
@[outcome] theorem done_bind (m : M F γ) (g : γ → M F (Flow F (Val F))) : done (m >>= g) = m >>= fun a => done (g a) := by
  unfold done; rw [bind_assoc]
@[outcome] theorem last_go (x : String) (v : Val F) (s : Env F) : last x (go v s) = need x (assoc x s) := rfl
@[outcome] theorem last_bind (x : String) (m : M F γ) (g : γ → M F (Flow F (Val F))) :
    last x (m >>= g) = m >>= fun a => last x (g a) := by unfold last; rw [bind_assoc]
@[outcome] theorem silent_pure (a : α) : silent (pure a : M F α) = pure a := by funext h; simp [silent, M.pure_eq]
@[outcome] theorem silent_panic : silent (panic : M F α) = panic := rfl
@[outcome] theorem need_some (w : String) (a : α) : (need w (some a) : M F α) = pure a := rfl
@[outcome] theorem truth_bool (b : Bool) : truth (.bool b : Val F) = pure b := rfl

@[outcome] theorem leave_cons (n : Nat) (p : String × Val F) (s : Env F) (h : n ≤ s.length) : leave n (p :: s) = leave n s := by
  unfold leave
  rw [List.length_cons, Nat.succ_sub h, List.drop_succ_cons]
@[outcome] theorem leave_all (n : Nat) (s : Env F) (h : n = s.length) : leave n s = s := by subst h; simp [leave]

attribute [outcome] stuck_bind panic_bind List.cons_append List.nil_append List.length_cons List.length_nil

-- `loop`, `mapF`, `both`, `call` and `silent` stay folded.
outcome_eqns store coerce binary update index Match.seq bindPat bindPats methods builtin asyncs dispatch ours await enclose
  fieldOf setField rest param vals eval args inits arms seq frame callFn leaves okV errV future
  Lib.same Lib.iter Lib.first Lib.len Lib.isEmpty Lib.isSome Lib.expect Lib.or Lib.orElse Lib.andThen Lib.then_ Lib.flatten
  Lib.map Lib.mapErr Lib.filter assoc setAssoc Bridge.unify

/-! ## Lists -/

theorem mapF_pure {β : Type} (f : Fn F) (e g : β → Val F) (l : List β) (h : ∀ x ∈ l, f [e x] = pure (g x)) :
    mapF f (l.map e) = pure (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, mapF, h x (by simp), pure_bind, ih fun y m => h y (by simp [m]), pure_bind]; rfl

theorem allSome_map {β γ : Type} (e : γ → Val F) (g : β → Option γ) (l : List β) :
    allSome (l.map fun x => optV e (g x)) = some ((l.mapM g).map (·.map e)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.mapM_cons]
    cases h : g x with
    | none => rfl
    | some y =>
      show (allSome (l.map fun x => optV e (g x))).map _ = _
      rw [ih]; cases l.mapM g <;> rfl

/-- A loop whose body only changes its element. -/
theorem loop_pure {A B : Type} (x : String) (p : Rs) (run : Env F → M F (Flow F (Val F))) (e : A → Val F) (g : B → Val F) (f : A → B → A)
    (s : Env F) (h : ∀ a b, lap x p run (e a) (g b) s = go (e (f a b)) s) (as : List A) (bs : List B) :
    loop x p run ((as.map e).zip (bs.map g)) s = go ((List.zipWith f as bs).map e) s := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih => cases bs with
    | nil => rfl
    | cons b bs => simp only [List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons, loop, h, ih, next_go]

/-! ## Fields -/

section
variable (c : Cand F)
theorem enc_eq : c.enc = .struct "PostCandidate" ([
  ("tweet_id", u64 c.post.tweet_id), ("author_id", ColdProof.u64 c.post.author_id),
  ("in_reply_to_tweet_id", ColdProof.optV ColdProof.u64 c.post.in_reply_to_tweet_id),
  ("retweeted_tweet_id", ColdProof.optV ColdProof.u64 c.post.retweeted_tweet_id),
  ("author_followers_count", ColdProof.optV (.int .i32) c.post.author_followers_count),
  ("view_count_on_home", ColdProof.optV ColdProof.u64 c.post.view_count_on_home),
  ("fav_count", ColdProof.optV (.int .i64) c.post.fav_count),
  ("language_code", ColdProof.optV .str c.post.language_code)] ++ (c.fields ++ c.post.rest)) := rfl

local macro "field" : tactic => `(tactic| (rw [enc_eq]; simp [Cand.fields, fieldOf, setField, assoc, setAssoc]))
@[outcome] theorem f_id : fieldOf "tweet_id" c.enc = some (u64 c.id) := by field
@[outcome] theorem f_weighted : fieldOf "weighted_score" c.enc = some (optV .flt c.weighted) := by field
@[outcome] theorem f_score : fieldOf "score" c.enc = some (optV .flt c.score) := by field
@[outcome] theorem f_lift : fieldOf "cold_start_lift_to_rank" c.enc = some (optV (fun n : Nat => .int .u32 (n : Int)) c.lift) := by field
@[outcome] theorem f_negative : fieldOf "negative_sentiment" c.enc = some (.bool c.negative) := by field
@[outcome] theorem f_quality : fieldOf "video_quality" c.enc = some c.quality := by field
@[outcome] theorem f_slate : fieldOf "slate_context" c.enc = some (optV _root_.id c.slate) := by field
@[outcome] theorem f_served : fieldOf "served_slate_context" c.enc = some (optV _root_.id c.served) := by field
@[outcome] theorem f_heads : fieldOf "top_heads" c.enc = some (.list c.heads) := by field
@[outcome] theorem f_attached : fieldOf "ranker_vm_rank" c.enc =
    some (optV (fun rows => .struct "RankerVmRank" [("response", respV rows)]) c.attached) := by field

@[outcome] theorem s_weighted (x : Option F) : setField "weighted_score" (optV .flt x) c.enc = some { c with weighted := x }.enc := by field; rfl
theorem s_score (x : Option F) : setField "score" (optV .flt x) c.enc = some { c with score := x }.enc := by field; rfl
@[outcome] theorem s_score' (x : F) : setField "score" (.some (.flt x)) c.enc = some { c with score := some x }.enc := s_score c (some x)
theorem s_lift (x : Option Nat) : setField "cold_start_lift_to_rank" (optV (fun n : Nat => .int .u32 (n : Int)) x) c.enc =
    some { c with lift := x }.enc := by field; rfl
@[outcome] theorem s_negative (x : Bool) : setField "negative_sentiment" (.bool x) c.enc = some { c with negative := x }.enc := by field; rfl
@[outcome] theorem s_quality (x : Val F) : setField "video_quality" x c.enc = some { c with quality := x }.enc := by field; rfl
theorem s_slate (x : Option (Val F)) : setField "slate_context" (optV _root_.id x) c.enc = some { c with slate := x }.enc := by field; rfl
@[outcome] theorem s_heads (x : List (Val F)) : setField "top_heads" (.list x) c.enc = some { c with heads := x }.enc := by field; rfl
end

section
variable (q : Req F)
theorem req_eq : q.enc = .struct "ScoredPostsQuery" ([
  ("topic_ids", .list (q.base.topic_ids.map (.int .i64))),
  ("understood_languages", ColdProof.optV ColdProof.strs q.base.understood_languages),
  ("params", .struct "Params" q.base.params)] ++ q.full.rest) := rfl
local macro "field" : tactic => `(tactic| (rw [req_eq]; simp [Req.full, fieldOf, assoc]))
@[outcome] theorem q_params : fieldOf "params" q.enc = some (.struct "Params" q.base.params) := by field
@[outcome] theorem q_cached : fieldOf "has_cached_posts" q.enc = some (.bool q.hasCached) := by field
@[outcome] theorem q_rescore : fieldOf "rescore_cached_posts" q.enc = some (.bool q.rescore) := by field
@[outcome] theorem q_blob : fieldOf "cached_critic_blob" q.enc = some (optV .list q.blob) := by field
@[outcome] theorem q_columnar : fieldOf "columnar_scoring_sequence" q.enc = some (optV _root_.id q.columnar) := by field
@[outcome] theorem q_request : fieldOf "request_id" q.enc = some q.requestId := by field
@[outcome] theorem q_app : fieldOf "client_app_id" q.enc = some q.app := by field
end

section
variable (b : Built)
@[outcome] theorem b_dns : fieldOf "client" (b.enc : Val F) = some (client "dns") := by simp [Built.enc, fieldOf, assoc]
@[outcome] theorem b_xds : fieldOf "xds_client" (b.enc : Val F) = some (if b.xds then .some (client "xds") else .none) := by
  simp [Built.enc, fieldOf, assoc]
@[outcome] theorem b_phoenix : fieldOf "phoenix_dispatch" (b.enc : Val F) = some (if b.phoenix then .some (client "phoenix") else .none) := by
  simp [Built.enc, fieldOf, assoc]
@[outcome] theorem b_cold : fieldOf "author_cold_start" (b.enc : Val F) = some ColdProof.scorer := by simp [Built.enc, fieldOf, assoc]
@[outcome] theorem b_ours (vs : List (Val F)) : ours (b.enc :: vs) = true := rfl
end

@[outcome] theorem optV_none (e : α → Val F) : optV e none = .none := rfl
@[outcome] theorem optV_some (e : α → Val F) (a : α) : optV e (some a) = .some (e a) := rfl
@[outcome] theorem o_scores (o : ColdProof.Outcome F) : fieldOf "scores" o.enc = some (.list (o.scores.map .flt)) := by
  simp [ColdProof.Outcome.enc, fieldOf, assoc, ColdProof.flts]
@[outcome] theorem or_run (a b : Option F) : Lib.or (optV .flt a) [.val (optV .flt b)] = pure (optV .flt (a.or b)) := by cases a <;> rfl
@[outcome] theorem r_rows (rows : List (Row F)) : fieldOf "candidates" (respV rows) = some (.list (rows.map Row.enc)) := rfl
@[outcome] theorem r_id (r : Row F) : fieldOf "tweet_id" r.enc = some (u64 r.id) := by simp [Row.enc, fieldOf, assoc]
@[outcome] theorem r_score (r : Row F) : fieldOf "score" r.enc = some (.flt r.score) := by simp [Row.enc, fieldOf, assoc]
@[outcome] theorem r_weighted (r : Row F) : fieldOf "weighted_score" r.enc = some (optV .flt r.weighted) := by simp [Row.enc, fieldOf, assoc]
@[outcome] theorem r_heads (r : Row F) : fieldOf "top_heads" r.enc = some (.list (r.heads.map fun x =>
    .struct "HeadContribution" [("head", x.1), ("contribution", x.2.1), ("share", x.2.2)])) := by simp [Row.enc, fieldOf, assoc]
@[outcome] theorem l_negative (l : Label F) : fieldOf "negative_sentiment" l.enc = some (.bool l.negative) := by simp [Label.enc, fieldOf, assoc]
@[outcome] theorem l_quality (l : Label F) : fieldOf "video_quality" l.enc = some l.quality := by simp [Label.enc, fieldOf, assoc]

/-! ## The world -/

section
variable (O : Outside F) (fns : List (String × Fn F))
@[outcome] theorem base_fm : (base O fns).fm = O.cold.fm := rfl
@[outcome] theorem base_blank : (base O fns).blank = O.blank.enc := rfl
@[outcome] theorem base_fns : (base O fns).fns = fns := rfl
@[outcome] theorem base_pures : (base O fns).pures = O.pures := rfl
@[outcome] theorem base_ask : (base O fns).ask = O.ask := rfl
end

/-! What the functions of the outside are called. -/
section
variable (O : Outside F)
@[outcome] theorem p_weights (q : Val F) : O.pures "value_model::weights_for" [q] =
    some (.struct "ValueModelWeights" [("multiplicative", .bool (O.multiplicative q))]) := rfl
@[outcome] theorem p_value (q w c : Val F) : O.pures "value_model::weighted_score" [q, w, c] = some (.flt (O.value q c)) := rfl
@[outcome] theorem p_shape (q : Val F) : O.pures "RequestShape::from_query" [q] = some (O.shape q).enc := rfl
@[outcome] theorem p_union (a b : Val F) : O.pures "union" [a, b] = some (O.union a b) := rfl
@[outcome] theorem p_decode (b : List (Val F)) : O.pures "RankResponse::decode" [.list b] =
    some (match O.decode b with | some rows => okV (respV rows) | none => errV (.tup [])) := rfl
@[outcome] theorem p_result (o : Option (VmReply F)) : O.pures "vm_rank_result" [vmV o] = some (optV (fun r : VmReply F =>
    .struct "VmRankResult" [("error", .str r.error), ("rank_response", .list r.bytes)]) o) := rfl
@[outcome] theorem p_contains (vs : List (Val F)) : O.pures "contains_key" vs = some (.bool (O.overridden vs)) := rfl
theorem p_helper {g : String} (h : g ∈ helpers) (vs : List (Val F)) : O.pures g vs = some (O.helper g vs) := by
  simp only [helpers, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
@[outcome] theorem p_parse (vs : List (Val F)) : O.pures "VMRankerCluster::parse" vs = some (O.helper "VMRankerCluster::parse" vs) := rfl
@[outcome] theorem p_gate (vs : List (Val F)) : O.pures "gate_name" vs = some (O.helper "gate_name" vs) := rfl
@[outcome] theorem p_host (vs : List (Val F)) : O.pures "host" vs = some (O.helper "host" vs) := rfl
@[outcome] theorem p_string (vs : List (Val F)) : O.pures "to_string" vs = some (O.helper "to_string" vs) := rfl
@[outcome] theorem p_encode (vs : List (Val F)) : O.pures "encode_to_vec" vs = some (O.helper "encode_to_vec" vs) := rfl
@[outcome] theorem p_over (vs : List (Val F)) : O.pures "parse_experiment_overrides" vs = some (O.helper "parse_experiment_overrides" vs) := rfl
@[outcome] theorem p_page (vs : List (Val F)) : O.pures "page_decode_params" vs = some (O.helper "page_decode_params" vs) := rfl
@[outcome] theorem p_resolve (vs : List (Val F)) : O.pures "PhoenixScorer::resolve_cluster" vs = some (O.helper "PhoenixScorer::resolve_cluster" vs) := rfl

/-- A call that is not one of the functions above. -/
@[outcome] theorem a_topics (vs : List (Val F)) : O.pures "candidate_topics" vs = none ∧
    O.ask "candidate_topics" vs = some fun p => (O.topics vs p).map .list := ⟨rfl, rfl⟩
@[outcome] theorem a_labels (vs : List (Val F)) : O.pures "post_labels" vs = none ∧
    O.ask "post_labels" vs = some fun p => (O.labels vs p).map fun l => .list (l.map Label.enc) := ⟨rfl, rfl⟩
@[outcome] theorem a_build (vs : List (Val F)) : O.pures "build" vs = none ∧ O.ask "build" vs = some (O.build vs) := ⟨rfl, rfl⟩
@[outcome] theorem a_recent (vs : List (Val F)) : O.pures "has_recent_served_response" vs = none ∧
    O.ask "has_recent_served_response" vs = some fun p => (O.recent vs p).map .bool := ⟨rfl, rfl⟩
@[outcome] theorem a_gate (vs : List (Val F)) : O.pures "xds::use_xds_for_vm_ranker_cluster" vs = none ∧
    O.ask "xds::use_xds_for_vm_ranker_cluster" vs = some fun p => (O.gate vs p).map .bool := ⟨rfl, rfl⟩
@[outcome] theorem a_xds (vs : List (Val F)) : O.pures "rank" (client "xds" :: vs) = none ∧
    O.ask "rank" (client "xds" :: vs) = some fun p => (O.xds (client "xds" :: vs) p).map (result respV) := ⟨rfl, rfl⟩
@[outcome] theorem a_dns (vs : List (Val F)) : O.pures "rank" (client "dns" :: vs) = none ∧
    O.ask "rank" (client "dns" :: vs) = some fun p => (O.dns (client "dns" :: vs) p).map (result respV) := ⟨rfl, rfl⟩
@[outcome] theorem a_phoenix (vs : List (Val F)) : O.pures "predict" vs = none ∧
    O.ask "predict" vs = some fun p => (O.phoenix vs p).map (result vmV) := ⟨rfl, rfl⟩
@[outcome] theorem a_vm (vs : List (Val F)) : O.pures "record_ranker_vm_rank" vs = none ∧
    O.ask "record_ranker_vm_rank" vs = some fun _ => .gave (.tup []) := ⟨rfl, rfl⟩
@[outcome] theorem a_request (vs : List (Val F)) : O.pures "record_request" vs = none ∧
    O.ask "record_request" vs = some fun _ => .gave (.tup []) := ⟨rfl, rfl⟩
@[outcome] theorem a_stale (vs : List (Val F)) : O.pures "record_dpp_history_stale_cached" vs = none ∧
    O.ask "record_dpp_history_stale_cached" vs = some fun _ => .gave (.tup []) := ⟨rfl, rfl⟩
@[outcome] theorem a_fallback (vs : List (Val F)) : O.pures "record_fallback" vs = none ∧
    O.ask "record_fallback" vs = some fun _ => .gave (.tup []) := ⟨rfl, rfl⟩
@[outcome] theorem ours_client (s : String) (vs : List (Val F)) : ours (client s :: vs) = false := rfl
end

/-- An answer that was encoded can be encoded afterwards. -/
@[outcome] theorem call_map (e : Event F) (f : α → β) (r : List (Event F) → Reply α) :
    call e (fun p => (r p).map f) = f <$> call e r := by
  funext h
  show _ = M.bind (call e r) (fun a => M.pure (f a)) h
  simp only [call, M.bind, M.pure]
  cases r h.calls <;> rfl

@[outcome] theorem map_bind' (f : α → β) (m : M F α) (g : β → M F γ) : (f <$> m) >>= g = m >>= fun a => g (f a) := by
  rw [← bind_pure_comp, bind_assoc]; rfl

theorem map_as_bind (f : α → β) (m : M F α) : f <$> m = m >>= fun a => pure (f a) := (bind_pure_comp f m).symm

/-- A metric gives nothing back. -/
@[outcome] theorem call_metric (g : String) (vs : List (Val F)) (f : Val F → M F β) :
    (call ⟨g, vs⟩ fun _ => .gave (.tup [])) >>= f = metric g vs >>= fun _ => f (.tup []) := rfl

/-- Two sequences agree if their first steps are the same and the rest agrees for every value. -/
theorem after (m : M F α) {f g : α → M F β} (h : ∀ a, f a = g a) : m >>= f = m >>= g := bind_congr h

theorem lazy_bind {m m' : M F α} (f : α → M F β) (h : m = m') : m >>= f = m' >>= f := by rw [h]
theorem lazy_next {m m' : M F (Flow F α)} (f : α → Env F → M F (Flow F β)) (h : m = m') : next m f = next m' f := by rw [h]
theorem bind_pure_ (a : α) (f : α → M F β) : (pure a : M F α) >>= f = f a := rfl
theorem bind_bind_ (m : M F γ) (g : γ → M F α) (f : α → M F β) : (m >>= g) >>= f = m >>= fun a => g a >>= f := bind_assoc _ _ _

open Lean Meta Simp in
/-- Simplify the first step, use it up if it is known, and stop at the next answer from outside. -/
def lazily (congr : Name) (ways : List (Name × Name)) (m f : Expr) : SimpM Step := do
  let r ← Simp.simp m
  let first ← match r.proof? with
    | some h => some <$> mkAppM congr #[f, h]
    | none => pure none
  let whole (m : Expr) : MetaM Expr := do
    let h ← mkAppM congr #[f, ← mkEqRefl m]
    pure (← instantiateMVars (← inferType h)).appArg!
  let now ← whole r.expr
  let head := r.expr.getAppFn.constName
  let head := if head == ``Pure.pure && r.expr.appArg!.isAppOf ``Flow.ret then ``Flow.ret else head
  let head := if head == ``call then
      let answer := r.expr.appArg!
      if answer.isLambda && answer.bindingBody!.isAppOf ``Reply.gave && !answer.bindingBody!.hasLooseBVars then ``Reply.gave else head
    else head
  for (h, w) in ways do
    if h == head then
      let args := r.expr.getAppArgs
      let used := if h == ``Bind.bind then #[args[args.size-2]!, args[args.size-1]!, f]
        else if h == ``Functor.map then #[args[args.size-2]!, args[args.size-1]!, f]
        else if h == ``Reply.gave then #[args[args.size-2]!.getAppArgs[1]!, args[args.size-2]!.getAppArgs[2]!, f]
        else if h == ``Pure.pure then #[args[args.size-1]!, f]
        else if h == ``Flow.ret then #[args[args.size-1]!.appArg!, f]
        else if h == ``go then #[args[args.size-2]!, args[args.size-1]!, f]
        else if h == ``stuck then #[args[args.size-1]!, f]
        else #[f]
      let p ← mkAppM w used
      let to ← Core.betaReduce (← instantiateMVars (← inferType p)).appArg!
      let p ← match first with | some a => mkEqTrans a p | none => pure p
      return .visit { expr := to, proof? := p }
  return .done { expr := now, proof? := first }

open Lean Meta Simp in
simproc_decl lazyBind (Bind.bind (m := M _) _ _) := fun e => do
  let args := e.getAppArgs
  if args.size ≠ 6 || !args[0]!.isAppOf ``M then return .continue
  lazily ``lazy_bind [(``Pure.pure, ``bind_pure_), (``Bind.bind, ``bind_bind_), (``stuck, ``stuck_bind), (``panic, ``panic_bind),
    (``Functor.map, ``map_bind'), (``Reply.gave, ``call_metric)] args[4]! args[5]!

open Lean Meta Simp in
simproc_decl lazyNext (next _ _) := fun e => do
  let args := e.getAppArgs
  if args.size ≠ 5 then return .continue
  lazily ``lazy_next [(``go, ``next_go), (``Flow.ret, ``next_ret), (``Bind.bind, ``next_bind), (``stuck, ``next_stuck), (``panic, ``next_panic)]
    args[3]! args[4]!

/-- The tactic that runs a text up to the next answer from outside. -/
macro "steps" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [↓lazyBind, ↓lazyNext, outcome, -bind_pure_comp, -bind_assoc, -pure_bind, $l,*])

open Lean Meta Elab Term in
/-- `piece% f "x" i j`: in the text `f`, argument `j` of argument `i` of the value of `let x`. The kernel sees the piece itself. -/
elab "piece% " f:ident x:str is:num* : term => do
  let some (.defnInfo d) := (← getEnv).find? (← realizeGlobalConstNoOverload f) | throwError "no text"
  let hit := d.value.find? fun e => e.isAppOfArity ``Bridge.Rs.letS 4 &&
    (e.getArg! 0).isApp && (e.getArg! 0).appArg! == mkStrLit x.getString
  let some e := hit | throwError "no let {x}"
  is.foldlM (fun e i => return e.getArg! i.getNat) (e.getArg! 2)

open Lean Meta Elab Term in
/-- `if% f "x"`: in the text `f`, the first `if` that mentions the name `x`. -/
elab "if% " f:ident x:str : term => do
  let some (.defnInfo d) := (← getEnv).find? (← realizeGlobalConstNoOverload f) | throwError "no text"
  let some e := d.value.find? fun e => e.isAppOfArity ``Bridge.Rs.ite 3 && (e.find? (· == mkStrLit x.getString)).isSome | throwError "no if"
  return e

/-- What is left after the last answer. -/
macro "ends" : tactic => `(tactic| first | done | rfl | (refine after _ fun _ => ?_; first | rfl | steps []))

end OutcomeProof
