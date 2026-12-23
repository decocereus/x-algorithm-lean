import CacheProof.Laws

/-!
The writer, run from its text.
-/
namespace CacheProof
open Bridge (Rs)
open XFilters (F64)
variable {C : Type}

/-! ## The small functions -/

theorem key_pieces : piecesOf "critic-inputs_{posts_cache_key}" = [.text "critic-inputs_", .hole "posts_cache_key", .text ""] := by decide +kernel

theorem criticKey_run (W : World C) (k : String) : run W Src.criticKey [.str k] = .gave (.str (criticKey k)) [] := by
  rw [Src.criticKey, run_fn rfl rfl]
  crunch [key_pieces, fill, shown]
  simp [criticKey]

theorem pack_run (W : World C) (n : Nat) (b : Bytes) : run W Src.pack [.int n, .bytes b] = .gave (.bytes (toLe n ++ b)) [] := by
  rw [Src.pack, run_fn rfl rfl]
  crunch [Int.toNat_natCast]

theorem unpack_run (W : World C) (b : Bytes) :
    run W Src.unpack [.bytes b] = .gave (optV (fun p : Nat × Bytes => .pair (.int p.1) (.bytes p.2)) (unpack b)) [] := by
  rw [Src.unpack, run_fn rfl rfl]
  unfold unpack
  by_cases h : b.length ≤ 8
  · have h' : (b.length : Int) ≤ 8 := by omega
    crunch [h, h']
    rfl
  · have h' : ¬ (b.length : Int) ≤ 8 := by omega
    have h2 : (8 : Int) ≤ b.length := by omega
    have h3 : (b.take 8).length = 8 := by simp; omega
    crunch [h, h', h2, h3, show (8 : Int).toNat = 8 from rfl]
    rfl

/-! ## `get_candidates_to_cache` -/

theorem lt_asymm {a b : F64} (h : a.lt b = true) : b.lt a = false := by
  cases a <;> cases b <;> simp_all [F64.lt]
  next a b => exact Rat.not_lt.mpr (Rat.le_of_lt h)

/-- Where the weighted score is a number, the comparison of the text orders as `heaviest` does. -/
def byScore (V : View C) (a b : C) : Ordering := (partialCmp ((V.score b).getD .ninf) ((V.score a).getD .ninf)).getD .eq

theorem byScore_gt (V : View C) (o : Outside C) (q : Asked) (a b : C) : byScore V a b = .gt ↔ ForYou.SideEffects.lighter (writer V o q) a b = true := by
  unfold byScore ForYou.SideEffects.lighter partialCmp
  show _ ↔ ((V.score a).getD .ninf).lt ((V.score b).getD .ninf) = true
  generalize (V.score a).getD .ninf = x
  generalize (V.score b).getD .ninf = y
  by_cases n : y = .nan ∨ x = .nan
  · rcases n with rfl | rfl
    · cases x <;> simp [F64.lt]
    · simp [F64.lt]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h n)]
    cases h : y.lt x
    · cases h' : x.lt y <;> simp
    · simp [lt_asymm h]

theorem sort_heaviest (V : View C) (o : Outside C) (q : Asked) (cs : List C) : sortBy (byScore V) cs = ForYou.SideEffects.heaviest (writer V o q) cs := by
  have one : ∀ x ys, place (byScore V) x ys = ForYou.SideEffects.place (writer V o q) x ys := by
    intro x ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      unfold place ForYou.SideEffects.place
      by_cases h : byScore V x y = .gt
      · rw [ite_eq_left h, ite_eq_left ((byScore_gt V o q x y).mp h), ih]
      · rw [ite_eq_right h, ite_eq_right (fun k => h ((byScore_gt V o q x y).mpr k))]
  unfold sortBy ForYou.SideEffects.heaviest
  congr 1
  funext x ys
  exact one x ys

section
variable {W : World C} {V : View C} {o : Outside C} (hf : W.field = V.field) (hr : W.rank = o.rank) (hc : W.const = constants)
include hf hr hc

/-- **`get_candidates_to_cache` is `kept`**, for all queries and candidates. It never panics. -/
theorem toCache_run (q : Asked) (selected others : List C) :
    run W Src.toCache [q.val, cands selected, cands others] = .gave (cands (kept V o q selected others)) [] := by
  let all := selected ++ others
  let ok := all.filter fun c => ForYou.SideEffects.positive (V.score c)
  have positive : ∀ c ∈ ok, ∃ x, V.score c = some x := by
    intro c m
    have := (List.mem_filter.mp m).2
    cases h : V.score c with
    | none => simp [h, ForYou.SideEffects.positive] at this
    | some x => exact ⟨x, rfl⟩
  rw [Src.toCache, run_fn rfl rfl]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  let env₀ : Env C := [("non_selected", cands others), ("selected", cands selected), ("query", q.val)]
  rw [seq_step (v := .unit) (s' := ⟨("all_candidates", cands (ok.filter (!V.only ·))) :: ("carousel_only", cands (ok.filter V.only)) :: env₀, 0, []⟩)]
  rotate_left
  · crunch [cands, ← List.map_append]
    rw [filter_run (p := fun c => ForYou.SideEffects.positive (V.score c)) all (fun c _ => by
      rw [closure_one]
      crunch [hf, View.field]
      cases h : V.score c with
      | none => crunch [optV]; rfl
      | some x => crunch [optV]; rw [show literal 0 1 = .fin 0 by decide +kernel]; rfl)]
    crunch []
    rw [partition_run (p := V.only) ok (fun c _ => by crunch [hf, View.field])]
    crunch []
    rfl
  rw [seq_step (v := .unit) (s' := ⟨("all_candidates", cands (sortBy (byScore V) (ok.filter (!V.only ·)))) :: ("carousel_only", cands (ok.filter V.only)) :: env₀, 0, []⟩)]
  rotate_left
  · crunch [cands]
    rw [sort_run (cmp := byScore V) _ (fun a ma b mb => by
      obtain ⟨x, hx⟩ := positive a (List.mem_filter.mp ma).1
      obtain ⟨y, hy⟩ := positive b (List.mem_filter.mp mb).1
      rw [closure_two]
      crunch [hf, View.field, hx, hy, optV]
      unfold byScore
      rw [hx, hy]
      cases h : partialCmp y x <;> crunch [h])]
    crunch []
  crunch [cands, Asked.val, Asked.params, env₀, hc, Int.toNat_natCast]
  rw [sort_run (cmp := o.rank) _ (fun a _ b _ => by crunch [hr])]
  crunch [hc, Int.toNat_natCast]
  rw [sort_heaviest V o q]
  simp only [← List.map_take, ← List.map_append]
  rfl
end

/-! ## `side_effect` -/

/-- The writer and the reader: a struct with the Redis client. -/
def self : Val C := .struct "Self" [("redis_client", .tag "redis")]

def input (q : Asked) (selected others : List C) : Val C := .struct "SideEffectInput" [("query", q.val), ("selected_candidates", cands selected),
  ("non_selected_candidates", cands others)]

theorem owned_toCache (W : World C) (vs : List (Val C)) :
    owned W "Self::get_candidates_to_cache" vs = match run W Src.toCache vs with | .gave v [] => some v | _ => none := rfl
theorem owned_key (W : World C) (vs : List (Val C)) :
    owned W "cached_critic_key" vs = match run W Src.criticKey vs with | .gave v [] => some v | _ => none := rfl
theorem owned_pack (W : World C) (vs : List (Val C)) :
    owned W "pack_cached_critic_entry" vs = match run W Src.pack vs with | .gave v [] => some v | _ => none := rfl
theorem owned_unpack (W : World C) (vs : List (Val C)) :
    owned W "unpack_cached_critic_entry" vs = match run W Src.unpack vs with | .gave v [] => some v | _ => none := rfl

/-- The world of the texts for candidates of type `C`. -/
def world (V : View C) (o : Outside C) : World C := (base V o).full

/-- That world inside an `async` block, which contains no other. -/
def inner (V : View C) (o : Outside C) : World C :=
  { base V o with const := constants, own := owned { base V o with const := constants } }

section
variable (V : View C) (o : Outside C)
theorem w_const : (world V o).const = constants := rfl
theorem w_own : (world V o).own = (inner V o).own := rfl
theorem w_field : (world V o).field = V.field := rfl
theorem w_assign : (world V o).assign = V.assign := rfl
theorem w_key : (world V o).key = o.key := rfl
theorem w_encode : (world V o).encode = o.encode := rfl
theorem w_decode : (world V o).decode = o.decode := rfl
theorem w_zip : (world V o).zip = o.zip := rfl
theorem w_unzip : (world V o).unzip = o.unzip := rfl
theorem w_dies : (world V o).dies = o.dies := rfl
theorem w_reads : (world V o).reads = o.reads := rfl
theorem w_writes : (world V o).writes = o.writes := rfl
theorem w_task' : (world V o).task = block (inner V o) := rfl
theorem i_const : (inner V o).const = constants := rfl
theorem i_reads : (inner V o).reads = o.reads := rfl
theorem i_writes : (inner V o).writes = o.writes := rfl
theorem block_task (W : World C) (b : Rs) (env : Env C) (s : St C) : block W b env s = match eval W b ⟨env, 0, s.sent⟩ with
  | .ok v t => .ok v { s with sent := t.sent }
  | .ret v t => .ok v { s with sent := t.sent }
  | .panic t => .panic { s with sent := t.sent }
  | .never t => .never { s with sent := t.sent }
  | .stuck => .stuck := by unfold block; cases eval W b ⟨env, 0, s.sent⟩ <;> rfl
theorem both_run (W : World C) (v w : Val C) (s : St C) : both W v w s = match await W v s with
  | .ok a s => match await W w s with | .ok b s => .ok (.pair a b) s | .ret _ _ => .stuck | r => r
  | .never s => match await W w s with | .ok _ s | .never s => .never s | .panic s => .panic s | _ => .stuck
  | .panic s => .panic s
  | _ => .stuck := rfl

theorem own_toCache (q : Asked) (a b : List C) : (inner V o).own "Self::get_candidates_to_cache" [q.val, cands a, cands b] = some (cands (kept V o q a b)) := by
  rw [show (inner V o).own = owned _ from rfl, owned_toCache]
  rw [toCache_run (V := V) (o := o) rfl rfl rfl]
theorem own_key (k : String) : (inner V o).own "cached_critic_key" [.str k] = some (.str (criticKey k)) := by
  rw [show (inner V o).own = owned _ from rfl, owned_key]
  rw [criticKey_run]
theorem own_pack (n : Nat) (b : Bytes) : (inner V o).own "pack_cached_critic_entry" [.int n, .bytes b] = some (.bytes (toLe n ++ b)) := by
  rw [show (inner V o).own = owned _ from rfl, owned_pack]
  rw [pack_run]
theorem own_unpack (b : Bytes) :
    (inner V o).own "unpack_cached_critic_entry" [.bytes b] = some (optV (fun p : Nat × Bytes => .pair (.int p.1) (.bytes p.2)) (unpack b)) := by
  rw [show (inner V o).own = owned _ from rfl, owned_unpack]
  rw [unpack_run]
end

theorem send_set (W : World C) (k : String) (b : Bytes) (t : Int) (s : St C) : send W (.set k b t) s = match W.writes s.sent (.set k b t) with
  | .done => .ok (some (.ok .unit)) { s with sent := s.sent ++ [.set k b t] }
  | .failed e => .ok (some (.err (.str e))) { s with sent := s.sent ++ [.set k b t] }
  | .silent => .ok none { s with sent := s.sent ++ [.set k b t] } := rfl
theorem send_del (W : World C) (k : String) (s : St C) : send W (.del k) s = match W.writes s.sent (.del k) with
  | .done => .ok (some (.ok .unit)) { s with sent := s.sent ++ [.del k] }
  | .failed e => .ok (some (.err (.str e))) { s with sent := s.sent ++ [.del k] }
  | .silent => .ok none { s with sent := s.sent ++ [.del k] } := rfl
theorem send_get (W : World C) (k : String) (s : St C) : send W (.get k) s = match W.reads s.sent k with
  | .gave b => .ok (some (.ok (.bytes b))) { s with sent := s.sent ++ [.get k] }
  | .failed e => .ok (some (.err (.str e))) { s with sent := s.sent ++ [.get k] }
  | .silent => .ok none { s with sent := s.sent ++ [.get k] } := rfl

theorem blob_run {f : Val C → M C (Val C)} {V : View C} {s : St C} (cs : List C)
    (h : ∀ c, f (.cand c) s = .ok (optV .bytes ((V.blob c).filter (!·.isEmpty))) s) :
    findMap f (cs.map .cand) s = .ok (optV .bytes (firstBlob V cs)) s := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, findMap, bind_run, h, firstBlob]
    cases V.blob c with
    | none => exact ih
    | some b => cases b with
      | nil => exact ih
      | cons x b => rfl

/-- The statements after the bytes are there. -/
theorem write_rest (V : View C) (o : Outside C) (q : Asked) (a b : List C) (bytes : Bytes) (n m : Val C) :
    finish (seq (world V o) (dropS 6 (body Src.write)) ⟨[("compressed_payload", .bytes bytes), ("uncompressed_size", n), ("json_payload", m),
        ("cache_key", .str (o.key q.keyOf)), ("candidates_to_cache", cands (kept V o q a b)), ("user_id", .int q.user), ("input", input q a b), ("self", self)], 0, []⟩) =
    let posts := Cmd.set (o.key q.keyOf) bytes ttl
    match criticCmd V o q (a ++ b) with
    | none => match o.writes [] posts with
      | .done => .gave (.ok .unit) [posts]
      | .failed e => .gave (.err (.str e)) [posts]
      | .silent => .never [posts]
    | some c => match o.writes [] posts, o.writes [posts] c with
      | .silent, _ | _, .silent => .never [posts, c]
      | .done, _ => .gave (.ok .unit) [posts, c]
      | .failed e, _ => .gave (.err (.str e)) [posts, c] := by
  simp only [body, dropS, Src.write]
  -- What the critic's block does after the posts were sent, whatever came of that.
  crunch [input, Asked.val, Asked.params, self, cands, w_const]
  cases hq : q.critic with
  | false =>
    crunch [w_const, both_run, send_set, w_writes, w_task', block_task, criticCmd, hq, ttl]
    cases o.writes [] _ <;> crunch []
  | true =>
    crunch [w_const, w_field, ← List.map_append]
    rw [blob_run (V := V) (a ++ b) (fun c => by
      crunch [w_field, View.field]
      cases V.blob c with
      | none => crunch [optV]; rfl
      | some b => crunch [optV]; cases b <;> crunch [List.isEmpty] <;> rfl)]
    crunch [criticCmd, hq, ttl]
    cases firstBlob V (a ++ b) with
    | none =>
      cases h₁ : o.writes [] (.set (o.key q.keyOf) bytes 180) <;> cases h : o.writes [.set (o.key q.keyOf) bytes 180] (.del (criticKey (o.key q.keyOf))) <;>
        crunch [both_run, send_set, send_del, w_writes, w_task', block_task, optV, own_key, i_writes, h, h₁]
    | some blob =>
      cases h₁ : o.writes [] (.set (o.key q.keyOf) bytes 180) <;>
        cases h : o.writes [.set (o.key q.keyOf) bytes 180] (.set (criticKey (o.key q.keyOf)) (toLe q.prediction ++ blob) 180) <;>
        crunch [both_run, send_set, w_writes, w_task', block_task, optV, own_key, own_pack, i_const, i_writes, h, h₁]

/-- **`side_effect` is `written`**, for every query, list of posts, codec and answer of Redis. -/
theorem write_run (V : View C) (o : Outside C) (q : Asked) (a b : List C) :
    run (world V o) Src.write [self, input q a b] = written V o q a b := by
  have rest := write_rest V o q a b
  simp only [body, dropS, Src.write] at rest
  rw [Src.write, run_fn rfl rfl]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [seq_step (v := .unit) (s' := ⟨[("user_id", .int q.user), ("input", input q a b), ("self", self)], 0, []⟩) (by crunch [input, Asked.val])]
  rw [seq_step (v := .unit) (s' := ⟨[("candidates_to_cache", cands (kept V o q a b)), ("user_id", .int q.user), ("input", input q a b), ("self", self)], 0, []⟩) (by
    crunch [input, w_own, own_toCache])]
  rw [seq_step (v := .unit) (s' := ⟨[("cache_key", .str (o.key q.keyOf)), ("candidates_to_cache", cands (kept V o q a b)), ("user_id", .int q.user), ("input", input q a b), ("self", self)], 0, []⟩) (by
    crunch [input, Asked.val, ints, as_ints, w_key, Int.toNat_natCast, Asked.keyOf])]
  unfold written payload
  cases h₁ : o.encode (kept V o q a b) with
  | error e => clear rest; crunch [cands, as_cands, w_encode, h₁, Except.map]
  | ok json =>
    rw [seq_step (v := .unit) (s' := ⟨("json_payload", .bytes json) :: [("cache_key", .str (o.key q.keyOf)), ("candidates_to_cache", cands (kept V o q a b)), ("user_id", .int q.user), ("input", input q a b), ("self", self)], 0, []⟩) (by
      crunch [cands, as_cands, w_encode, h₁, Except.map])]
    rw [seq_step (v := .unit) (s' := ⟨("uncompressed_size", .int json.length) :: ("json_payload", .bytes json) :: [("cache_key", .str (o.key q.keyOf)), ("candidates_to_cache", cands (kept V o q a b)), ("user_id", .int q.user), ("input", input q a b), ("self", self)], 0, []⟩) (by
      crunch [])]
    cases h₂ : o.dies with
    | true => crunch [w_const, w_zip, w_dies, h₂]
    | false =>
      cases h₃ : o.zip json with
      | error e => crunch [w_const, w_zip, w_dies, h₂, h₃, Except.map]
      | ok bytes =>
        rw [seq_step (v := .unit) (s' := ⟨("compressed_payload", .bytes bytes) :: ("uncompressed_size", .int json.length) :: ("json_payload", .bytes json) :: [("cache_key", .str (o.key q.keyOf)), ("candidates_to_cache", cands (kept V o q a b)), ("user_id", .int q.user), ("input", input q a b), ("self", self)], 0, []⟩) (by
          crunch [w_const, w_zip, w_dies, h₂, h₃, Except.map])]
        refine (rest bytes (.int json.length) (.bytes json)).trans ?_
        simp only [Bool.false_eq_true, ite_false, h₃]
        rfl

end CacheProof
