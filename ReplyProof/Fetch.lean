import ReplyProof.Laws

/-!
`ThunderSource::source`, run from its text.
-/
namespace ReplyProof
open Bridge (Rs)

/-- The statements of `source`. -/
def body : Rs → Rs | .fn _ _ _ (.blk ss) => ss | _ => .nil
def dropS : Nat → Rs → Rs | 0, r => r | n+1, .cons _ r => dropS n r | _, _ => .nil

def headS : Rs → Rs | .cons s _ => s | _ => .nil

/-- The closure that makes a candidate. -/
def closureBody (f : Rs) : Rs := match dropS 8 (body f) with
  | .cons (.letS _ _ (.mcall (.mcall _ _ _ (.cons (.clos _ (.blk b)) _)) _ _ _) _) _ => b
  | _ => .nil

/-- `if let Some(reply_to) = in_reply_to_tweet_id { .. }` -/
abbrev ancestorsS (f : Rs) : Rs := headS (dropS 3 (closureBody f))

/-! ## Steps -/

/-- `let x = e.and_then(|id| u64::try_from(id).ok());` -/
theorem natural_let (W : World) (x : String) (e : Rs) (o : Option Int) (s : St) (h : eval W e s = .ok (optV o) s) :
    eval W (.letS (.var x) .nil (.mcall e "and_then" .nil (.cons (.clos (.cons (.var "id") .nil)
      (.mcall (.call (.var "u64::try_from") (.cons (.var "id") .nil)) "ok" .nil .nil)) .nil)) .nil) s =
      .ok .unit { s with env := (x, optV (o.bind natural)) :: s.env } := by
  crunch [h]
  cases o with
  | none => crunch [optV]; rfl
  | some n =>
    unfold natural
    by_cases e : 0 ≤ n ∧ n < two64 <;> crunch [optV, e]

/-- `let x: ty = e.into_iter().map(|p| b).collect();` -/
theorem map_let {γ : Type} (W : World) (x : String) (ty e ps b : Rs) (cs : List γ) (k g : γ → Val) (s : St)
    (h : eval W e s = .ok (.list (cs.map k)) s) (f : ∀ c ∈ cs, closure (unlist ps) (eval W b) [k c] s = .ok (g c) s) :
    eval W (.letS (.var x) ty (.mcall (.mcall (.mcall e "into_iter" .nil .nil) "map" .nil (.cons (.clos ps b) .nil)) "collect" .nil .nil) .nil) s =
      .ok .unit { s with env := (x, .list (cs.map g)) :: s.env } := by
  have one := each_map_run (k := k) (g := g) (f := fun v => closure (unlist ps) (eval W b) [v]) cs f
  simp only [eval_let, eval_method, fn_nil, fn_clos, bind_run, changes, String.reduceEq, decide_false, or_false, Bool.false_eq_true, ite_false,
    h, args_nil, pure_run, m_into_iter, lift_run, h_maps, one, m_collect, bindTo, bindPat, push_run, List.cons_append, List.nil_append]

/-- The ancestors, pushed one by one. -/
theorem ancestors_run (W : World) (p : Light) (env : Env) (n : Nat) (c : Option Val) (hn : n ≤ env.length) :
    eval W (ancestorsS Src.source) ⟨("ancestors", .list []) :: ("conversation_id", optV (p.conversation.bind natural)) ::
        ("in_reply_to_tweet_id", optV (p.replyTo.bind natural)) :: env, n, c⟩ =
      .ok .unit ⟨("ancestors", ints (ancestorsOf p)) :: ("conversation_id", optV (p.conversation.bind natural)) ::
        ("in_reply_to_tweet_id", optV (p.replyTo.bind natural)) :: env, n, c⟩ := by
  simp only [ancestorsS, headS, closureBody, body, dropS, Src.source]
  have le : n ≤ env.length + 1 + 1 := by omega
  unfold ancestorsOf
  cases p.replyTo.bind natural with
  | none => crunch [optV]; rfl
  | some r =>
    cases p.conversation.bind natural with
    | none => crunch [optV, le]; rfl
    | some root =>
      by_cases e : root = r
      · subst e; crunch [optV, le, bne_self_eq_false]; rfl
      · have e' : (root != r) = true := by simpa using e
        crunch [optV, le, e', e]; rfl

section
variable (q : Asked) (ps : List Light) (cell : Option (List Reply)) (env : Env)

abbrev withPosts : Env := ("posts", .list (ps.map Light.val)) :: env
abbrev withReplies : Env := ("replies", .list ((repliesOf ps).map Reply.val)) :: withPosts ps env

/-- What `source` does once it has its posts. -/
theorem source_rest (o : Outside) (hq : lookup "query" env = some q.val) :
    seq o.world (dropS 6 (body Src.source)) ⟨withPosts ps env, 0, cellV cell⟩ =
      .ok (.ok (.list (ps.map (candidateV q)))) ⟨("candidates", .list (ps.map (candidateV q))) :: withReplies ps env, 0,
        cellV (writeOnce cell (repliesOf ps))⟩ := by
  simp only [body, dropS, Src.source]
  rw [seq_step (v := .unit) (s' := ⟨withReplies ps env, 0, cellV cell⟩)]
  rotate_left
  · crunch []
    rw [each_map_run (g := fun p : Light => (p.replyTo.map fun t => (⟨u64 p.author, u64 t⟩ : Reply).val).toList)]
    · crunch []
      congr 4
      simp only [repliesOf]
      induction ps with
      | nil => rfl
      | cons p ps ih => cases h : p.replyTo <;> simp_all
    · intro p _
      crunch [Light.val]
      cases p.replyTo <;> · simp only [optV]; crunch [Reply.val]; try rfl
  rw [seq_step (v := .unit) (s' := ⟨withReplies ps env, 0, cellV (writeOnce cell (repliesOf ps))⟩)]
  rotate_left
  · crunch [hq, Asked.val]
    cases cell <;> rfl
  rw [seq_step (map_let _ _ _ _ _ _ ps Light.val (candidateV q) _ (by crunch []) ?_)]
  · crunch []
  · intro p _
    show closure [.var "post"] _ _ _ = _
    rw [closure_one, eval_blk, inBlock]
    rw [seq_step (natural_let _ _ _ p.replyTo _ (by crunch [Light.val]))]
    rw [seq_step (natural_let _ _ _ p.conversation _ (by crunch [Light.val]))]
    rw [seq_step (by crunch []; rfl)]
    have ancestors := fun env n c => ancestors_run o.world p env n c
    simp only [ancestorsS, headS, closureBody, body, dropS, Src.source] at ancestors
    rw [seq_step (ancestors _ _ _ (by simp))]
    have served : ∀ env n c, lookup "query" env = some q.val → eval o.world (dropS 4 (closureBody Src.source) |> headS) ⟨env, n, c⟩ =
        .ok .unit ⟨("served_type", servedType q) :: env, n, c⟩ := by
      intro env n c h
      simp only [closureBody, body, dropS, headS, Src.source]
      cases f : q.inNetworkOnly <;> crunch [h, f, Asked.val, Outside.world, constant, Src.capiDecider, servedType]
    simp only [closureBody, body, dropS, headS, Src.source] at served
    rw [seq_step (served _ _ _ (by simp only [lookup, String.reduceEq, ite_false, hq]))]
    rw [seq_step (natural_let _ _ _ p.sourcePost _ (by crunch [Light.val]))]
    rw [seq_step (natural_let _ _ _ p.sourceUser _ (by crunch [Light.val]))]
    crunch [Light.val]
    rfl
end

/-- The variables before the request goes out. -/
abbrev asking (o : Outside) (capi : Bool) (q : Asked) : Env := [("capi", if capi && q.decider && o.viaCapi then .some (.tag "capi") else .none),
  ("request", request o q), ("following_user_ids", ints (q.followed.map u64)), ("excluded_ids", ints q.seen),
  ("following_list", ints q.followed), ("query", q.val), ("self", thunder capi)]

/-- **`ThunderSource::source` is `fetches`**, for every query, client, answer and content of the cell. -/
theorem source_run (o : Outside) (capi : Bool) (q : Asked) (cell : Option (List Reply)) :
    run o.world Src.source [thunder capi, q.val] (cellV cell) = fetches q cell (answered o capi q) := by
  have rest := fun ps => source_rest q ps cell (asking o capi q) o rfl
  have start : run o.world Src.source [thunder capi, q.val] (cellV cell) =
      match inBlock (seq o.world (body Src.source)) ⟨[("query", q.val), ("self", thunder capi)], 0, cellV cell⟩ with
      | .ok v s | .ret v s => .gave v s.cell | .panic s => .panicked s.cell | .never s => .never s.cell | _ => .stuck := rfl
  have pre : seq o.world (body Src.source) ⟨[("query", q.val), ("self", thunder capi)], 0, cellV cell⟩ =
      seq o.world (dropS 5 (body Src.source)) ⟨asking o capi q, 0, cellV cell⟩ := by
    simp only [body, dropS, Src.source]
    rw [seq_step (by crunch [Asked.val]; rfl)]
    rw [seq_step (by crunch [Asked.val, ints]; rfl)]
    rw [seq_step (v := .unit) (s' := ⟨("following_user_ids", ints (q.followed.map u64)) :: _, _, _⟩) (by
      crunch [ints]
      rw [each_map_run (g := fun n => .int (u64 n)) _ (fun n _ => by crunch [])]
      crunch [List.map_map]; rfl)]
    rw [seq_step (v := .unit) (s' := ⟨("request", request o q) :: _, _, _⟩) (by crunch [Asked.val, Outside.world, request, constant, Src.capiDecider]; rfl)]
    rw [seq_step (v := .unit) (s' := ⟨asking o capi q, 0, cellV cell⟩) (by
      cases capi <;> cases h : q.decider <;> cases h' : o.viaCapi <;>
        crunch [Asked.val, thunder, Outside.world, h, h', constant, Src.capiDecider, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false] <;>
        simp only [asking, thunder, Asked.val, h, h', Bool.and_true, Bool.and_false, ite_true, ite_false, Bool.false_eq_true, ints])]
  -- The answer, by the client that is asked.
  have posts : seq o.world (dropS 5 (body Src.source)) ⟨asking o capi q, 0, cellV cell⟩ =
    match answered o capi q with
    | .posts ps => seq o.world (dropS 6 (body Src.source)) ⟨withPosts ps (asking o capi q), 0, cellV cell⟩
    | .refused e => .ret (.err e) ⟨asking o capi q, 0, cellV cell⟩
    | .panics => .panic ⟨asking o capi q, 0, cellV cell⟩
    | .never => .never ⟨asking o capi q, 0, cellV cell⟩ := by
    unfold asking answered
    simp only [body, dropS, Src.source, seq_more _ (.letS (.var "posts") _ _ _), bind_run]
    cases capi && q.decider && o.viaCapi with
    | true =>
      simp only [Bool.true_or, ite_true]
      cases r : o.rpc true (request o q) <;> crunch [Outside.world, r, Answer.remote]
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ite_false]
      cases c : o.channel with
      | false => crunch [Outside.world, c, thunder]
      | true =>
        cases r : o.rpc false (request o q) <;> crunch [Outside.world, c, thunder, r, Answer.remote]
  rw [start]
  unfold inBlock
  rw [pre, posts]
  cases answered o capi q with
  | posts ps => simp only [rest ps]; rfl
  | _ => rfl

end ReplyProof
