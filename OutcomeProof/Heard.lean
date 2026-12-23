import OutcomeProof.Critic

/-!
Where the reply that `score` merged came from. `Results.lean` says that there is some reply. Here it is the one that the last call
of a service gave in this run, or the one that was attached to the first post.
-/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc)
variable {F α β : Type} {O : Outside F} {b : Built} {q : Req F} {k : Knobs F} {cs : List (Cand F)}

/-- No ranker and no Phoenix among these calls. -/
def Quiet (l : List (Event F)) : Prop := ∀ e ∈ l, e.name ≠ "rank" ∧ e.name ≠ "predict"

/-- **What the last service said.** `old` are the calls before `score`, and `all` those after it. `r` are the rows of a good answer,
or `none` after an error. Each answer is the one that this service gave after exactly the calls before it. -/
inductive Heard (O : Outside F) (q : Req F) (k : Knobs F) (old : List (Event F)) : Option (List (Row F)) → List (Event F) → Prop
  | dns {l more vs rows} : old <+: l → Quiet more → O.dns (client "dns" :: vs) l = .gave (.ok rows) →
      Heard O q k old (some rows) (l ++ ⟨"rank", client "dns" :: vs⟩ :: more)
  | xds {l more vs rows} : old <+: l → Quiet more → O.xds (client "xds" :: vs) l = .gave (.ok rows) →
      Heard O q k old (some rows) (l ++ ⟨"rank", client "xds" :: vs⟩ :: more)
  | critic {l more vs a rows} : old <+: l → Quiet more → wants O q k = true → O.phoenix vs l = .gave (.ok (some a)) → a.error = "" →
      a.bytes ≠ [] → O.decode a.bytes = some rows → Heard O q k old (some rows) (l ++ ⟨"predict", vs⟩ :: more)
  | dnsFailed {l more vs e} : old <+: l → Quiet more → O.dns (client "dns" :: vs) l = .gave (.error e) →
      Heard O q k old none (l ++ ⟨"rank", client "dns" :: vs⟩ :: more)
  | xdsFailed {l more vs e} : old <+: l → Quiet more → k.fallback = false → O.xds (client "xds" :: vs) l = .gave (.error e) →
      Heard O q k old none (l ++ ⟨"rank", client "xds" :: vs⟩ :: more)

theorem Quiet.one {g : String} (vs : List (Val F)) (a : g ≠ "rank") (b : g ≠ "predict") : Quiet [⟨g, vs⟩] := fun e m => by
  rw [List.mem_singleton] at m; subst m; exact ⟨a, b⟩

theorem Quiet.append {l m : List (Event F)} (x : Quiet l) (y : Quiet m) : Quiet (l ++ m) := fun e h =>
  (List.mem_append.mp h).elim (x e) (y e)

theorem Heard.more {old all m : List (Event F)} {r} (h : Heard O q k old r all) (n : Quiet m) : Heard O q k old r (all ++ m) := by
  cases h <;> rw [List.append_assoc, List.cons_append]
  · rename_i p s x; exact .dns p (s.append n) x
  · rename_i p s x; exact .xds p (s.append n) x
  · rename_i p s w x e b d; exact .critic p (s.append n) w x e b d
  · rename_i p s x; exact .dnsFailed p (s.append n) x
  · rename_i p s f x; exact .xdsFailed p (s.append n) f x

theorem Heard.older {old old' all : List (Event F)} {r} (h : Heard O q k old r all) (n : old' <+: old) : Heard O q k old' r all := by
  cases h
  · rename_i p s x; exact .dns (n.trans p) s x
  · rename_i p s x; exact .xds (n.trans p) s x
  · rename_i p s w x e b d; exact .critic (n.trans p) s w x e b d
  · rename_i p s x; exact .dnsFailed (n.trans p) s x
  · rename_i p s f x; exact .xdsFailed (n.trans p) s f x

/-! ## Calls are only added -/

def Grows (m : M F α) : Prop := ∀ h a h', m h = .ok a h' → h.calls <+: h'.calls

theorem Grows.pure (a : α) : Grows (pure a : M F α) := by
  intro h a' h' e; cases e; exact List.prefix_rfl

theorem Grows.bind {m : M F α} {f : α → M F β} (x : Grows m) (y : ∀ a, Grows (f a)) : Grows (m >>= f) := by
  intro h c h' e
  obtain ⟨a, h1, e1, e2⟩ := bind_ok e
  exact (x _ _ _ e1).trans (y a _ _ _ e2)

theorem Grows.call (e : Event F) (r : List (Event F) → Reply α) : Grows (call e r) := by
  intro h a h' x
  obtain ⟨-, rfl⟩ := call_ok x
  exact List.prefix_append _ _

theorem Grows.metric (g : String) (vs : List (Val F)) : Grows (metric g vs) := .call _ _

theorem Grows.map {m : M F α} (f : α → β) (x : Grows m) : Grows (f <$> m) := .bind x fun _ => .pure _

theorem Grows.joined {a : M F (Val F)} {m : M F α} (x : Grows a) (y : Grows m) : Grows (joined a m) := by
  intro h p h' e
  unfold OutcomeProof.joined at e
  cases u : a h with
  | ok v h1 =>
    rw [u] at e; simp only [] at e
    cases w : m h1 with
    | ok z h2 => rw [w] at e; cases e; exact (x _ _ _ u).trans (y _ _ _ w)
    | _ => rw [w] at e; cases e
  | never h1 =>
    rw [u] at e; simp only [] at e
    cases w : m h1 <;> rw [w] at e <;> cases e
  | _ => rw [u] at e; cases e

/-! ## The reply -/

/-- `a` is what `replyM` gives, and where it is from. -/
def Told (O : Outside F) (q : Req F) (k : Knobs F) (old all : List (Event F)) : Except (Val F) (List (Row F)) → Prop
  | .ok rows => Heard O q k old (some rows) all
  | .error _ => Heard O q k old none all

theorem Told.older {old old' all : List (Event F)} {a} (h : Told O q k old all a) (n : old' <+: old) : Told O q k old' all a := by
  cases a <;> exact Heard.older h n

theorem dns_told {req : Val F} {h h' : Past F} {a} (x : dnsM O k req h = .ok a h') : Told O q k h.calls h'.calls a := by
  obtain ⟨r, h1, e, x⟩ := bind_ok x
  obtain ⟨s, rfl⟩ := call_ok e
  have n : Quiet ([] : List (Event F)) := fun _ m => nomatch m
  cases r <;> cases x
  · exact .dnsFailed List.prefix_rfl n s
  · exact .dns List.prefix_rfl n s

theorem gate_told {use : M F Bool} {req : Val F} {h h' : Past F} {a} (g : Grows use) (x : (use >>= fun u =>
      if u then (do
        let vs := [client "xds", clusterV O k, req]
        match ← call ⟨"rank", vs⟩ (O.xds vs) with
        | .ok rows => pure (.ok rows)
        | .error _ =>
          if k.fallback then dnsM O k req
          else pure (.error (.ctor "format!" [.str "VMRanker xDS gRPC call failed (fallback disabled): {e}"])))
      else dnsM O k req) h = .ok a h') : Told O q k h.calls h'.calls a := by
  have n : Quiet ([] : List (Event F)) := fun _ m => nomatch m
  obtain ⟨u, h1, e, x⟩ := bind_ok x
  refine Told.older ?_ (g _ _ _ e)
  cases u with
  | false => exact dns_told x
  | true =>
    obtain ⟨r, h2, e, x⟩ := bind_ok x
    obtain ⟨s, rfl⟩ := call_ok e
    cases r with
    | ok rows => cases x; exact .xds List.prefix_rfl n s
    | error m =>
      simp only [] at x
      split at x
      · exact (dns_told x).older (List.prefix_append _ _)
      · rename_i f; cases x; exact .xdsFailed List.prefix_rfl n (by simpa using f) s

theorem rank_told {req : Val F} {h h' : Past F} {a} (x : rankM O b q k req h = .ok a h') : Told O q k h.calls h'.calls a := by
  unfold rankM at x
  simp only [] at x
  split at x
  · exact gate_told (.call _ _) x
  · exact gate_told (.pure _) x

theorem note_ok {s : String} {a a' : α} {h h' : Past F} (x : (do note (F := F) s; pure a) h = .ok a' h') :
    a' = a ∧ h'.calls = h.calls ++ [⟨"record_ranker_vm_rank", [.str s]⟩] := by cases x; exact ⟨rfl, rfl⟩

theorem unused_told {s : String} {old : List (Event F)} {h h' : Past F} {a} (g : old <+: h.calls)
    (x : (do note (F := F) s; pure (none : Option (List (Row F)))) h = .ok a h') :
    old <+: h'.calls ∧ ∀ rows, a = some rows → Heard O q k old (some rows) h'.calls := by
  obtain ⟨rfl, c⟩ := note_ok x
  exact ⟨by rw [c]; exact g.trans (List.prefix_append _ _), fun _ z => nomatch z⟩

theorem critic_told (w : wants O q k = true) {req blob : Val F} {h h' : Past F} {a} (x : criticM O q k req blob h = .ok a h') :
    h.calls <+: h'.calls ∧ ∀ rows, a = some rows → Heard O q k h.calls (some rows) h'.calls := by
  unfold criticM at x
  obtain ⟨_, h1, e1, x⟩ := bind_ok x
  have g1 := Grows.metric _ _ _ _ _ e1
  obtain ⟨r, h2, e2, x⟩ := bind_ok x
  obtain ⟨s, rfl⟩ := call_ok e2
  have g2 := g1.trans (List.prefix_append h1.calls [⟨"predict", [client "phoenix", q.enc, O.helper "PhoenixScorer::resolve_cluster" [q.enc], criticReq O q k req blob]⟩])
  match r with
  | .error _ => exact unused_told g2 x
  | .ok none => exact unused_told g2 x
  | .ok (some r) =>
    simp only [] at x
    split at x
    · rename_i good
      cases d : O.decode r.bytes with
      | none => simp only [d] at x; exact unused_told g2 x
      | some rows =>
        simp only [d] at x
        obtain ⟨rfl, c⟩ := note_ok x
        refine ⟨by rw [c]; exact g2.trans (List.prefix_append _ _), fun rows' z => ?_⟩
        cases z
        rw [c, List.append_assoc, List.singleton_append]
        exact .critic g1 (Quiet.one _ (by decide) (by decide)) w s good.1 good.2 d
    · exact unused_told g2 x

theorem reply_told {req : Val F} {h h' : Past F} {a} (x : replyM O b q k req h = .ok a h') : Told O q k h.calls h'.calls a := by
  obtain ⟨c, h1, e, x⟩ := bind_ok x
  have t : h.calls <+: h1.calls ∧ ∀ rows, c = some rows → Heard O q k h.calls (some rows) h1.calls := by
    unfold cachedM at e
    split at e
    · rename_i w
      cases hp : b.phoenix <;> cases hf : q.blob.filter (!·.isEmpty) <;> simp only [hp, hf] at e
      · exact unused_told List.prefix_rfl e
      · exact unused_told List.prefix_rfl e
      · exact unused_told List.prefix_rfl e
      · exact critic_told w e
    · cases e; exact ⟨List.prefix_rfl, fun _ z => nomatch z⟩
  cases c with
  | some rows => cases x; exact t.2 rows rfl
  | none => exact (rank_told x).older t.1

/-- What `score` returns for the labelled posts `out` and what `replyM` gave. -/
def settled (cs out : List (Cand F)) : Except (Val F) (List (Row F)) → List (Cand F)
  | .ok rows => (merge rows [] ((cs.map Cand.id).zip out)).1
  | .error _ => out

theorem answerM_calls {out x : List (Cand F)} {a} {h h' : Past F} (e : answerM cs out a h = .ok x h') :
    x = settled cs out a ∧ ∃ m, Quiet m ∧ h'.calls = h.calls ++ m := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, h1, e1, p⟩ := answerM_returns cs out a h
    rw [e] at e1; cases e1; cases a <;> exact p
  · cases a with
    | error _ => cases e; exact ⟨_, Quiet.one _ (by decide) (by decide), rfl⟩
    | ok rows =>
      unfold answerM finish at e
      simp only [] at e
      split at e
      · cases e; exact ⟨_, Quiet.one _ (by decide) (by decide), rfl⟩
      · cases e; exact ⟨[], fun _ m => (nomatch m), (List.append_nil _).symm⟩

/-- **The answer of `score` and the reply it was made from.** -/
theorem scoreM_told {o : ColdProof.Outcome F} {h h' : Past F} {out : List (Cand F)} (x : scoreM O b q k cs o h = .ok out h') :
    ∃ ls r, out = answer O q cs o ls r ∧ match cs.head?.bind (·.attached) with
      | some rows => r = some rows
      | none => Heard O q k h.calls r h'.calls := by
  cases att : cs.head?.bind (·.attached) with
  | some rows =>
    obtain ⟨h1, e, -⟩ := attached_run (O := O) (b := b) (q := q) (k := k) att o h
    rw [x] at e; cases e
    exact ⟨[], some rows, rfl, rfl⟩
  | none =>
    unfold scoreM at x
    rw [att] at x
    unfold askM at x
    obtain ⟨p, h1, e1, x⟩ := bind_ok x
    obtain ⟨req, h2, e2, x⟩ := bind_ok x
    obtain ⟨_, h3, e3, x⟩ := bind_ok x
    obtain ⟨_, h4, e4, x⟩ := bind_ok x
    obtain ⟨a, h5, e5, x⟩ := bind_ok x
    have g1 : h.calls <+: h1.calls := by
      refine Grows.joined ?_ ?_ _ _ _ e1
      · unfold topicsM; simp only []; split
        · exact .map _ (.call _ _)
        · exact .pure _
      · unfold labelsM; simp only []; split
        · exact .call _ _
        · exact .pure _
    have g4 : h3.calls <+: h4.calls := by
      refine (?_ : Grows (staleM O q)) _ _ _ e4
      unfold staleM; split
      · refine .bind (.call _ _) fun a => ?_
        cases a <;> simp only [Bool.false_eq_true, ite_true, ite_false]
        · exact .metric _ _
        · exact .pure _
      · exact .pure _
    have g := g1.trans ((Grows.call _ _ _ _ _ e2).trans ((Grows.metric _ _ _ _ _ e3).trans g4))
    have told := (reply_told e5).older g
    obtain ⟨rfl, m, n, c⟩ := answerM_calls x
    cases a with
    | ok rows => exact ⟨p.2, some rows, rfl, by rw [c]; exact Heard.more told n⟩
    | error _ => exact ⟨p.2, none, rfl, by rw [c]; exact Heard.more told n⟩
end OutcomeProof
