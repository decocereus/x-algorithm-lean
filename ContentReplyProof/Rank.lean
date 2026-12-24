import ContentReplyProof.Message

/-!
The parsed `rank` with the parsed `content_dedup::apply`, on one message, in the branch without DPP.

`Setting` lists all that is assumed of the server, the parameters and the value model. Nothing in it is about content dedup.
-/
namespace ContentReplyProof
open Bridge (Rs Val FloatModel assoc)
open Bridge.Machine (Totals)
open ScoringInputs (Fn Sent paramsV)
open ReplyPathProof
open OutcomeProof (Row)
open ForYou.Scoring (Arith VmOut RankCand)
open ContentProof (applyFn cleared)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {α : Type} [Arith α]

/-! ## 1. What is assumed -/

/-- The critic does nothing: its weight is not finite or is zero, or its pool is empty. -/
def Idle (fm : FloatModel α) (k : Switches α) : Prop := fm.finite k.critic = false ∨ fm.eq k.critic (fm.lit 0 1) = true ∨ k.critic_top = 0

/-- **A server with a config, for one message.** Content dedup is on. DPP, negativity demotion and the critic are not. `vm` is what the value model gives for this very message. It may be nothing, and
then the scores are those that the message carries. -/
structure Setting (fm : FloatModel α) (O : Outside α) (v : Server α) (r : Wire α) (D : Val α) (k : Switches α) (vm : Option (VmOut α)) : Prop where
  config : v.config = true
  no_dpp : (v.dpp.isSome && dppOn (some k) r.topicRequest) = false
  has : Has (tableFor O r) k
  demotion : k.demotion = false
  critic : Idle fm k
  dedup : k.dedup = true
  model : O.compute [r.seen, .some (paramsV (tableFor O r)), .some (.ctor "AuthorRules" []), .bool true, D] = .ok (modelV vm, [none, none, none, none, none])
  /-- The value model has as many numbers as the message has posts, and as many lists of heads if it has any. -/
  even : Even vm r.rows.length
  few : r.rows.length < 2 ^ 64

/-! ## 2. What comes out -/

/-- The scores after content dedup: the rule of `RankContentDedup.lean` on the posts of this message and on the scores that `rank` has at that point. -/
def after' (md5 : Bool) (vm : Option (VmOut α)) (r : Wire α) : List (Option α) := cleared md5 (keys r) (before vm (posts r))
/-- The rows of the reply. -/
def answer (fm : FloatModel α) (md5 : Bool) (vm : Option (VmOut α)) (r : Wire α) : List (Row α) := rowsOf vm (posts r) (filled fm (after' md5 vm r))
/-- The rows with the scores before content dedup. -/
def undeduped (fm : FloatModel α) (vm : Option (VmOut α)) (r : Wire α) : List (Row α) := rowsOf vm (posts r) (filled fm (before vm (posts r)))

theorem posts_length (r : Wire α) : (posts r).length = r.rows.length := by simp [posts]
theorem keys_length (r : Wire α) : (keys r).length = r.rows.length := by simp [keys]
theorem before_each {vm : Option (VmOut α)} {r : Wire α} (E : Even vm r.rows.length) : (before vm (posts r)).length = r.rows.length := by
  have E : Even vm (posts r).length := by rw [posts_length]; exact E
  rw [before_length E, posts_length]
theorem after_each {md5 : Bool} {vm : Option (VmOut α)} {r : Wire α} (E : Even vm r.rows.length) : (after' md5 vm r).length = r.rows.length := by
  unfold after'; rw [ContentProof.cleared_length, before_each E]

/-! ## 3. The run -/

section
variable {fm : FloatModel α} {O : Outside α} {v : Server α} {r : Wire α} {D : Val α} {k : Switches α} {vm : Option (VmOut α)}

theorem demotion_idle (Q : Val α) {t : List (String × Val α)} (h : Has t k) (off : k.demotion = false) (l : List (Option α)) :
    demotionFn fm O [Q, paramsO (some t), slotsV l] = .ok (unit, [none, none, some (slotsV l)]) := by
  have e : demoted O (some k) l = .ok l := by simp [demoted, off]
  rw [demotion_run fm O Q (t := some t) (k := some k) h l, on_slots, e] <;> rfl

theorem critic_idle (Q : Val α) {t : List (String × Val α)} (h : Has t k) (off : Idle fm k) (l : List (Option α)) :
    criticFn fm O [Q, paramsO (some t), slotsV l] = .ok (unit, [none, none, some (slotsV l)]) := by
  have c : (!fm.finite k.critic || fm.eq k.critic (fm.lit 0 1) || k.critic_top == 0 || l.isEmpty) = true := by
    rcases off with h | h | h <;> simp [h]
  have e : criticised fm O (some k) l = .ok l := by simp only [criticised, c, ite_true]
  rw [critic_run fm O Q (t := some t) (k := some k) h l, on_slots, e] <;> rfl

/-- **One run of `rank`** with any function `F` for content dedup that answers on these scores with as many scores. -/
theorem rank_once {F : Fn α} (S : Setting fm O v r D k vm) {l : List (Option α)} (n : l.length = r.rows.length)
    (run : F [r.seen, paramsO (some (tableFor O r)), slotsV (before vm (posts r))] = .ok (unit, [none, none, some (slotsV l)])) :
    rankWith fm O F [r.seen, v.enc D] = .ok (.ctor "Ok" [.list ((rowsOf vm (posts r) (filled fm l)).map Row.enc)], [none, none]) := by
  have H : Steps fm O F v.config r.seen (paramsO (some (tableFor O r))) D (posts r) vm l (rowsOf vm (posts r) (filled fm l)) := {
    model := by rw [S.config]; exact S.model
    served := served_message fm r vm
    demotion := demotion_idle _ S.has S.demotion _
    dedup := run
    critic := critic_idle _ S.has S.critic _
    rows := rows_message fm r _ vm (by rw [show (filled fm l).length = r.rows.length by simp [filled, n], Nat.min_self]; exact S.even.covers) }
  have start_ := start_message (fm := fm) (O := O) (F := F) (v := v) (r := r) (D := D) S.config S.has
  have off := S.no_dpp
  refine call_once ?_
  unfold ordered
  generalize dppOn (some k) r.topicRequest = on at off start_
  generalize hs : start r.seen (paramsO (some (tableFor O r))) (ctxFields v D) true on = s at start_
  obtain ⟨s2, e2⟩ : ∃ s2, s = s2 ++ [("ctx", .val (v.enc D)), ("req", .val r.seen)] :=
    ⟨[("dpp_enabled", .val (.bool on)), ("compute_value_model", .val (.bool true)), ("params", .val _)], hs.symm⟩
  have cfg : eval (ctxWith fm O F) (.field (.var "ctx") "config") s = .ok (if v.config then .some configV else .none) s := by
    subst hs; simp [start, ctxFields, Server.enc, sir]
  have skip : eval (ctxWith fm O F) (part 3 (items Src.rank)) s = .ok unit s := by subst hs; exact skip_once v D _ _ on off
  rw [start_]
  show closes (stmts _ (.cons _ (.cons (.letS (.var "value_model") .nil _ .nil) _)) _) _ _
  rw [any_step rfl, skip]
  simp only [ScoringInputs.Res.bind]
  show closes (stmts _ (shared (.field (.var "ctx") "config") (.cons (part 9 (items Src.rank)) (.cons (part 10 (items Src.rank)) .nil))) _) _ _
  rw [shared_once H cfg (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (cx := ctxFields v D) (by subst hs; rfl) rfl
    (by subst hs; simp [called, start, ScoringInputs.look])]
  obtain ⟨s', e⟩ := end_once H (s := s) (by subst hs; rfl) (by subst hs; rfl)
  show closes (stmts _ (after 9 (items Src.rank)) _) _ _
  rw [e, e2]
  exact ⟨⟨s' ++ s2, by simp⟩, rfl⟩

/-- The parsed `apply` on what `rank` gives it. That it has a post for each score follows from the value model being `Even`. -/
theorem apply_once (fin : fm.finite = Arith.fin) (T : Totals fm) (S : Setting fm O v r D k vm) :
    applyFn fm [r.seen, paramsO (some (tableFor O r)), slotsV (before vm (posts r))] = .ok (unit, [none, none, some (slotsV (after' k.md5 vm r))]) := by
  have n := before_each S.even
  refine ContentProof.rule_run (tableFor O r) fin T (message_holds r) k.md5 _ (by rw [S.has.dedup, S.dedup]) S.has.md5 (by rw [n]; exact S.few) ?_
  intro i x h _
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
  rw [keys_length]; omega

/-- **The parsed `rank` with the parsed content dedup.** -/
theorem rank_dedups (fin : fm.finite = Arith.fin) (T : Totals fm) (S : Setting fm O v r D k vm) :
    rankWith fm O (applyFn fm) [r.seen, v.enc D] = .ok (.ctor "Ok" [.list ((answer fm k.md5 vm r).map Row.enc)], [none, none]) :=
  rank_once S (after_each S.even) (apply_once fin T S)

/-- `ReplyPathProof` takes the body of content dedup as a parameter. This is the one that belongs to the message. -/
def withRule (O : Outside α) (md5 : Bool) (r : Wire α) : Outside α := { O with dedup := fun l => .ok (cleared md5 (keys r) l) }

theorem rank_is_rule (fin : fm.finite = Arith.fin) (T : Totals fm) (S : Setting fm O v r D k vm) :
    rankFn fm (withRule O k.md5 r) [r.seen, v.enc D] = rankWith fm O (applyFn fm) [r.seen, v.enc D] := by
  have S' : Setting fm (withRule O k.md5 r) v r D k vm := ⟨S.config, S.no_dpp, S.has, S.demotion, S.critic, S.dedup, S.model, S.even, S.few⟩
  have n := before_each S.even
  have run : dedupFn fm (withRule O k.md5 r) [r.seen, paramsO (some (tableFor O r)), slotsV (before vm (posts r))] = .ok (unit, [none, none, some (slotsV (after' k.md5 vm r))]) := by
    refine (ContentProof.entry_is (tableFor O r) fin T (message_holds r) (withRule O k.md5 r) S.has S.dedup (before vm (posts r)) rfl (by rw [n]; exact S.few) ?_).trans (apply_once fin T S)
    intro i x h _
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
    rw [keys_length]; omega
  rw [rank_dedups fin T S, ← parameter_link]
  exact rank_once S' (after_each S.even) run
end

end ContentReplyProof
