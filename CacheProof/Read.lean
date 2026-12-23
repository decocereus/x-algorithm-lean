import CacheProof.Write

/-!
The reader, run from its text.
-/
namespace CacheProof
open Bridge (Rs)
variable {C : Type}

theorem find_run {α : Type} {f : Val C → M C (Val C)} {v : α → Val C} {g : C → Option α} {s : St C} (cs : List C)
    (h : ∀ c, f (.cand c) s = .ok (optV v (g c)) s) : findMap f (cs.map .cand) s = .ok (optV v (cs.findSome? g)) s := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, findMap, bind_run, h, List.findSome?_cons]
    cases g c with
    | none => exact ih
    | some b => rfl

theorem change_run {α γ : Type} {x : String} {xs : α → Env C} {body : M C Unit} {g : γ → C} {k : γ → α} {s : St C} (as : List γ)
    (h : ∀ a ∈ as, (inBlock do push (xs (k a)); body; get x) s = .ok (.cand (g a)) s) :
    change x xs body (as.map k) s = .ok (.map .cand (as.map g)) s := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, change, bind_run, h a List.mem_cons_self, ih fun b m => h b (List.mem_cons_of_mem _ m), pure_run]

/-- What `hydrate` returns. -/
def foundV : Except String (Option (Found C)) → Val C
  | .error e => .err (.str e)
  | .ok none => .ok (.struct "ScoredPostsQuery" [])
  | .ok (some f) => .ok f.val

theorem late_pieces : piecesOf "Redis GET timed out after {}ms" = [.text "Redis GET timed out after ", .hole "", .text "ms"] := by decide +kernel
theorem late_text : "Redis GET timed out after " ++ (toString (300 : Int) ++ ("ms" ++ "")) = "Redis GET timed out after 300ms" := by decide +kernel

/-- The end of `hydrate`, when the posts are there. -/
theorem read_rest (V : View C) (o : Outside C) (q : Asked) (cs : List C) (raw : Option Bytes) (env : Env C) (sent : List Cmd)
    (h₁ : lookup "rescore" env = some (.bool q.rescore)) (h₂ : lookup "cached_critic_raw" env = some (optV .bytes raw)) :
    let posts := opened V q.rescore cs
    let use := decide (500 ≤ (normal V posts).length)
    finish (seq (world V o) (dropS 11 (body Src.read)) ⟨("cached_posts", .list (cs.map .cand)) :: env, 0, sent⟩) =
      .gave (.ok (Found.val { posts, use, rescore := use && q.rescore, blob := if use then criticOf V raw posts else none })) sent := by
  intro posts use
  simp only [body, dropS, Src.read]
  rw [seq_step (v := .unit) (s' := ⟨("cached_posts", .list (posts.map .cand)) :: env, 0, sent⟩)]
  rotate_left
  · cases r : q.rescore with
    | false => crunch [h₁, r, posts, opened]
    | true =>
      crunch [h₁, r, posts, opened]
      rw [change_run (g := V.unscored) cs (fun c _ => by crunch [w_assign, View.assign])]
      crunch []
  have count : ∀ env, higher "filter" (.list (posts.map .cand)) (closure [.var "post"] (eval (world V o) (.not (.field (.var "post") "carousel_only")))) ⟨env, 0, sent⟩ =
      .ok (.list ((normal V posts).map .cand)) ⟨env, 0, sent⟩ := fun env => filter_run (p := (!V.only ·)) posts (fun c _ => by crunch [w_field, View.field])
  rw [seq_step (v := .unit) (s' := ⟨("has_cached_posts", .bool use) :: ("cached_posts", .list (posts.map .cand)) :: env, 0, sent⟩)]
  rotate_left
  · crunch [] at count ⊢
    rw [count]
    crunch [w_const, List.length_map, show ∀ n : Nat, ((500 : Int) ≤ n) = (500 ≤ n) from fun n => propext (by omega)]
    rfl
  rw [seq_step (v := .unit) (s' := ⟨("posts_pid", optV (fun n : Nat => .int n) ((normal V posts).findSome? V.prediction)) :: ("has_cached_posts", .bool use) :: ("cached_posts", .list (posts.map .cand)) :: env, 0, sent⟩)]
  rotate_left
  · crunch [] at count ⊢
    rw [count]
    crunch []
    rw [find_run (g := V.prediction) (v := fun n : Nat => .int n) _ (fun c => by crunch [w_field, View.field])]
  rw [seq_step (v := .unit) (s' := ⟨("cached_critic_blob", optV .bytes (if use then criticOf V raw posts else none)) ::
    ("posts_pid", optV (fun n : Nat => .int n) ((normal V posts).findSome? V.prediction)) :: ("has_cached_posts", .bool use) :: ("cached_posts", .list (posts.map .cand)) :: env, 0, sent⟩)]
  rotate_left
  · unfold criticOf
    cases use with
    | false => crunch []; rfl
    | true =>
      cases raw with
      | none => cases (normal V posts).findSome? V.prediction <;> crunch [h₂, optV]
      | some raw =>
        cases (normal V posts).findSome? V.prediction with
        | none => crunch [h₂, optV]
        | some pid =>
          have two : ∀ n : Nat, n + 1 + 1 - n = 2 := fun n => by omega
          have eq : ∀ p : Nat, ((p : Int) = pid) = (p = pid) := fun p => propext (by omega)
          cases h : unpack raw with
          | none => crunch [h₂, optV, w_own, own_unpack, h, Nat.add_sub_add_right, two]
          | some x =>
            by_cases e : x.1 = pid
            · crunch [h₂, optV, w_own, own_unpack, h, eq, e, Nat.add_sub_add_right, two]
            · crunch [h₂, optV, w_own, own_unpack, h, eq, e, Nat.add_sub_add_right, two]
  · crunch [h₁, Found.val]
    cases use <;> crunch [h₁, cands, Bool.false_and, Bool.true_and]

/-- The `async` block of the reader. -/
abbrev criticBody : Rs := match dropS 5 (body Src.read) with | .cons (.letS _ _ (.call _ b) _) _ => b | _ => .nil

/-- It returns `None` whatever goes wrong. -/
theorem critic_run (V : View C) (o : Outside C) (q : Asked) (env : Env C) (s : St C) (hs : s.sent = [.get (o.key q.keyOf)])
    (h₁ : lookup "fetch_critic" env = some (.bool (q.critic && !q.rescore))) (h₂ : lookup "cache_key" env = some (.str (o.key q.keyOf)))
    (h₃ : lookup "self" env = some self) :
    block (inner V o) criticBody env s = .ok (optV .bytes (criticRead o q).2) { s with sent := (criticRead o q).1 } := by
  simp only [criticBody, body, dropS, Src.read]
  unfold criticRead
  cases h : q.critic && !q.rescore with
  | false => crunch [block_task, h₁, h, optV, hs]
  | true =>
    cases r : o.reads [.get (o.key q.keyOf)] (criticKey (o.key q.keyOf)) with
    | gave b => cases b <;> crunch [block_task, h₁, h₂, h₃, h, hs, self, own_key, i_const, i_reads, send_get, r, optV, List.isEmpty, reduceCtorEq]
    | failed e => crunch [block_task, h₁, h₂, h₃, h, hs, self, own_key, i_const, i_reads, send_get, r, optV]
    | silent => crunch [block_task, h₁, h₂, h₃, h, hs, self, own_key, i_const, i_reads, send_get, r, optV]

/-- **`hydrate` is `found`**, for every query, codec and answer of Redis. It asks for the posts, and for the critic only if both
switches say so. -/
theorem read_run (V : View C) (o : Outside C) (q : Asked) :
    run (world V o) Src.read [self, q.val] = .gave (foundV (found V o q)) (criticRead o q).1 := by
  have rest := read_rest V o q
  simp only [body, dropS, Src.read] at rest
  rw [Src.read, run_fn rfl rfl]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  let env₀ : Env C := [("fetch_critic", .bool (q.critic && !q.rescore)), ("rescore", .bool q.rescore), ("start", .tag "instant"),
    ("cache_key", .str (o.key q.keyOf)), ("query", q.val), ("self", self)]
  rw [seq_step (v := .unit) (s' := ⟨env₀.drop 3, 0, []⟩) (by crunch [Asked.val, ints, as_ints, w_key, Int.toNat_natCast, Asked.keyOf]; rfl)]
  rw [seq_step (v := .unit) (s' := ⟨env₀.drop 2, 0, []⟩) (by crunch []; rfl)]
  rw [seq_step (v := .unit) (s' := ⟨env₀.drop 1, 0, []⟩) (by crunch [env₀, Asked.val, Asked.params, w_const])]
  rw [seq_step (v := .unit) (s' := ⟨env₀, 0, []⟩) (by cases h : q.critic <;> crunch [env₀, Asked.val, Asked.params, w_const, h, Bool.false_and, Bool.true_and])]
  rw [seq_step (v := .unit) (s' := ⟨("posts_fut", .timed (.get (o.key q.keyOf))) :: env₀, 0, []⟩) (by crunch [env₀, w_const, self])]
  rw [seq_step (v := .unit) (s' := ⟨("critic_fut", .task criticBody (("posts_fut", .timed (.get (o.key q.keyOf))) :: env₀)) ::
    ("posts_fut", .timed (.get (o.key q.keyOf))) :: env₀, 0, []⟩) (by crunch []; rfl)]
  let env₁ : Env C := ("critic_fut", .task criticBody (("posts_fut", .timed (.get (o.key q.keyOf))) :: env₀)) :: ("posts_fut", .timed (.get (o.key q.keyOf))) :: env₀
  let res : Val C := match o.reads [] (o.key q.keyOf) with | .gave b => .ok (.ok (.bytes b)) | .failed e => .ok (.err (.str e)) | .silent => .err (.tag "Elapsed")
  rw [seq_step (v := .unit) (s' := ⟨("cached_critic_raw", optV .bytes (criticRead o q).2) :: ("posts_res", res) :: env₁, 0, (criticRead o q).1⟩)]
  rotate_left
  · have c := critic_run V o q (("posts_fut", .timed (.get (o.key q.keyOf))) :: env₀)
    cases r : o.reads [] (o.key q.keyOf) <;>
    · crunch [both_run, w_reads, w_task', send_get, r]
      rw [c _ rfl rfl rfl rfl]
      crunch [res, r]
      rfl
  unfold found
  generalize hc : criticRead o q = c
  obtain ⟨sent, raw⟩ := c
  let env₂ : Env C := ("cached_critic_raw", optV .bytes raw) :: ("posts_res", res) :: env₁
  cases r : o.reads [] (o.key q.keyOf) with
  | failed e => crunch [res, r, env₁, env₀]; rfl
  | silent => crunch [res, r, env₁, env₀, late_pieces, fill, shown, w_const]; rfl
  | gave b =>
    rw [seq_step (v := .unit) (s' := ⟨("payload", .bytes b) :: env₂, 0, sent⟩) (by crunch [res, r, env₁, env₀, env₂])]
    cases b with
    | nil => crunch [List.isEmpty]; rfl
    | cons x b =>
      rw [seq_step (v := .unit) (s' := ⟨("payload", .bytes (x :: b)) :: env₂, 0, sent⟩) (by crunch [List.isEmpty])]
      simp only [reduceCtorEq, ite_false]
      cases u : o.unzip (x :: b) with
      | error e => crunch [w_unzip, u, Except.map]; rfl
      | ok json =>
        rw [seq_step (v := .unit) (s' := ⟨("decompressed", .bytes json) :: ("payload", .bytes (x :: b)) :: env₂, 0, sent⟩) (by crunch [w_unzip, u, Except.map])]
        cases d : o.decode json with
        | error e => crunch [w_decode, d, Except.map]; rfl
        | ok cs =>
          rw [seq_step (v := .unit) (s' := ⟨("cached_posts", .list (cs.map .cand)) :: ("decompressed", .bytes json) :: ("payload", .bytes (x :: b)) :: env₂, 0, sent⟩) (by
            crunch [w_decode, d, Except.map])]
          refine (rest cs raw (("decompressed", .bytes json) :: ("payload", .bytes (x :: b)) :: env₂) sent rfl rfl).trans ?_
          simp only [d]
          rfl

/-! ## `in_network` -/

/-- **`fetch` of `InNetworkCandidateHydrator`**: one answer for each candidate. -/
theorem mark_run {W : World C} {V : View C} (hf : W.field = V.field) (q : Asked) (cs : List C) :
    run W Src.mark [self, q.val, .list (cs.map .cand)] = .gave (.ok (.list (cs.map fun c => .bool (follows V q c)))) [] := by
  rw [Src.mark, run_fn rfl rfl]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  crunch [Asked.val, ints]
  rw [each_map_run (g := fun n => .int (u64 n)) _ (fun n _ => by crunch [])]
  crunch []
  rw [each_map_run (g := fun c => .bool (follows V q c)) _ (fun c _ => by
    rw [closure_one]
    crunch [hf, View.field]
    unfold follows
    by_cases h : V.author c = q.user
    · crunch [h, Bool.true_or]
    · have h' : ¬ (V.author c : Int) = q.user := fun e => h (by omega)
      crunch [h, h', List.map_map]
      rw [show (fun n => Val.int (u64 n)) = (Val.int : Int → Val C) ∘ u64 from rfl, ← List.map_map, as_ints]
      crunch [Bool.false_or])]
  crunch []

/-- **`apply`**: each candidate gets the answer at its place. `zs` has both lists. -/
theorem put_run {W : World C} {V : View C} (ha : W.assign = V.assign) (q w : Val C) (zs : List (C × Bool)) :
    left W Src.put [w, q, .list (zs.map fun z => .cand z.1), .list (zs.map fun z => .bool z.2)] "candidates" = some (.list ((zs.map fun z => V.mark z.1 z.2).map .cand)) := by
  have pairs : (zs.map fun z => (Val.cand z.1 : Val C)).zip (zs.map fun z => (.bool z.2 : Val C)) = zs.map fun z => (.cand z.1, .bool z.2) := by
    induction zs with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.zip_cons_cons, ih]
  have e : eval W (.blk (body Src.put)) ⟨[("in_network", .list (zs.map fun z => .bool z.2)), ("candidates", .list (zs.map fun z => .cand z.1)), ("_query", q), ("self", w)], 0, []⟩ =
      .ok .unit ⟨[("in_network", .list (zs.map fun z => .bool z.2)), ("candidates", .list ((zs.map fun z => V.mark z.1 z.2).map .cand)), ("_query", q), ("self", w)], 0, []⟩ := by
    simp only [body, Src.put]
    crunch [pairs]
    rw [change_run (g := fun z => V.mark z.1 z.2) zs (fun c _ => by crunch [ha, View.assign])]
    crunch [List.length_map]
    simp
  unfold left
  simp only [Src.put, names, Option.map_some, Option.bind_eq_bind, Option.bind_some, List.length_cons, List.length_nil, ne_eq, not_true_eq_false, ite_false]
  simp only [body, Src.put] at e
  simp only [List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, e]
  rfl

end CacheProof
