import FeedLimitProof.Request

/-!
The switches of the request are those that the server reads after the pipeline.

`Limits.plain` reads `EnableUnderTheHood` from the query that the pipeline returned. Here that query has the switches with which `QueryBuilder::build` admitted the request. This needs one assumption, `KeepsSwitches`: no
query hydrator of For You writes `params` in its `update`. The bodies of the hydrators are not embedded, so `checks/FeedLimit.py` reads their `update` for this.
-/
namespace FeedLimit
open ServerProof (V Query FeedItem Feed Services History statusV requestV)
open WiringProof PathProof
open OutputProof.Linked (Held Rest)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked)
open OuterComposition (World FromTexts ends)
open ForYou
variable {X : Type}

/-- **What is assumed of the query hydrators of For You**: none changes the switches of the query. -/
def KeepsSwitches (s : Live X) : Prop := ∀ h m, ∀ k ∈ forYou.query ++ forYou.dependent, ∀ q r, ((s.outerQuery h m k).update q r).params = q.params

theorem hydrate_params {hs : List (Delivery.QueryHydrator (Query X))} (keep : ∀ h ∈ hs, ∀ q r, (h.update q r).params = q.params) (q : Query X) : (Delivery.hydrateQuery hs q).params = q.params := by
  have go : ∀ (l : List (Delivery.QueryHydrator (Query X))) (f : Query X → Delivery.QueryHydrator (Query X) → Query X) (acc : Query X),
      (∀ h ∈ l, ∀ a, (f a h).params = a.params) → (l.foldl f acc).params = acc.params := by
    intro l f
    induction l with
    | nil => exact fun _ _ => rfl
    | cons h l ih => exact fun acc k => (ih _ fun h m => k h (by simp [m])).trans (k h (by simp) acc)
  refine go _ _ q fun h m a => ?_
  split
  · exact keep h (List.mem_filter.mp m).1 _ _
  · rfl

/-- No method changes the switches after `build`. -/
theorem adapt_params {K : Type} (m : Method) (S : Services X K) (meta_ : X) (p : Entry.ProtoQuery) (q : Query X) : (m.adapt S meta_ p q).params = q.params := by
  have cursor : ∀ q : Query X, (S.withCursor p.cursor q).params = q.params := fun q => by
    unfold Services.withCursor
    split
    · rfl
    · split <;> rfl
  cases m
  · rfl
  · rfl
  · exact cursor _
  · exact cursor _

/-- The query that the pipeline returned has the switches of the query that it was given. -/
theorem did_params {s : Live X} (z : KeepsSwitches s) {h : History X Built} {q : Query X} {t : StageProof.Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
    (did : s.ForYouDid h q t r) : r.query.params = q.params := by
  obtain ⟨⟨q₁, q₂, _, _, _, _, _, _, _, ⟨m, -, e1⟩, ⟨m', -, e2⟩, -, -, -, -, -, -, -, hv, -⟩, -⟩ := did
  have hq : r.query = q₂ := by
    injection hv with _ x
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at x
    exact x.2.2.2.2
  rw [hq, e2, hydrate_params (fun x mem => ?_), e1, hydrate_params (fun x mem => ?_)] <;>
  · obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mem
    exact z _ _ c (by simp [(List.mem_filter.mp mc).1])

variable {A : Type} {D : OuterSource.Reads (Held A)}

/-- **With `EnableUnderTheHood` off for the request, no response has more than 48 items.** `off` is about what the switch service answered, with the overrides that the method takes: none for the plain methods. So a request
over 48 needs a switch service that turns the switch on, or a debug method with that override. -/
theorem off_for_request (U : Rest A) (K : History (Held A) Built → Knobs A) {W : History (Held A) Built → World D} (s : Live (Held A)) (d : (liveLinked U s).Sound) (T : FromTexts D W s)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (keep : KeepsSwitches s) (e : Method)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (off : let S := (liveLinked U s).server; ∀ i h, (S.flags (S.toParams (S.overridden (S.matched i h) ((e.given os).getD [])))).flags.underTheHood = false)
    (done : ends U e h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨ ∃ q f, Shows U s e meta_ q f (h ++ t) v ∧ f.items.length ≤ 48 := by
  rcases request_limits U K s d T J z e n meta_ p os done with a | ⟨p', q₀, f, t₀, t₁, -, admitted, -, who, shows⟩
  · exact .inl a
  · refine .inr ⟨_, f, shows, ?_⟩
    rcases who with ⟨-, rfl⟩ | ⟨-, r, rows, frames, L⟩
    · exact Nat.zero_le _
    · obtain ⟨u, did⟩ := L.did
      have same := (did_params (s := liveLinked U s) keep did).trans (adapt_params e (liveLinked U s).server meta_ p' q₀)
      obtain ⟨-, _, _, -, -, rfl, -⟩ := admitted
      rw [L.plain (by show ((liveLinked U s).server.flags r.query.params.x).flags.underTheHood = false; rw [same]; exact off _ _)]
      exact L.pipeline

/-- **Without top heads the feed has at most 49 items**, whatever the switches say. The heads are from VMRanker. -/
theorem Limits.headless {U : Rest A} {s : Live (Held A)} {h : History (Held A) Built} {q : Query (Held A)} {f : Feed (Held A)} {r : Delivery.Result (Query (Held A)) (FeedItem (Held A))} {rows frames : Nat}
    (L : Limits U s h q f r rows frames) (none_ : ∀ i ∈ r.selected, ∀ p, i.item = .post p → ∀ e b, (liveLinked U s).server.cardBody p e b = none) : f.items.length ≤ 49 :=
  Nat.le_trans (L.sized.headless none_) (Nat.succ_le_succ L.pipeline)

end FeedLimit
