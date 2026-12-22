import ReplyProof.Path

/-!
From the gRPC request to the faces on a post.

`ScoredPostsQuery::new` makes an empty cell. If no query hydrator touches it, it is still empty when Phoenix fetches. So
the hydrator then reads the replies of this one answer of Thunder, and nothing else.
-/
namespace ReplyProof
open PathProof ServerProof HandlerProof WiringProof
open ForYou
open StageProof (Trace sourceCall)
variable {X : Type}

/-- The cell of `q` is the one that `Default::default()` made in `ScoredPostsQuery::new`. -/
def Blank (q : Query X) : Prop := q.hidden.inNetworkReplies = .handle "in_network_replies"

theorem admitted_blank {S : Services X Built} {p : Entry.ProtoQuery} {os : List (String × String)} {rt : Entry.RequestType} {h t : History X Built} {q : Query X}
    (a : S.Admitted p os rt h q t) : Blank q := by
  obtain ⟨-, v, r, -, -, rfl, -⟩ := a
  rfl

/-- No method touches the cell. -/
theorem adapt_blank (m : Method) (S : Services X Built) (meta_ : X) (p : Entry.ProtoQuery) {q : Query X} (b : Blank q) : Blank (m.adapt S meta_ p q) := by
  have cursor : ∀ q : Query X, Blank q → Blank (S.withCursor p.cursor q) := fun q b => by
    unfold Services.withCursor
    split
    · exact b
    · split <;> exact b
  have urt : ∀ s (q : Query X), Blank q → Blank (S.adjustUrt s p q) := fun s q b => by
    unfold Services.adjustUrt
    exact cursor _ b
  cases m
  · exact b
  · exact b
  · exact urt _ _ b
  · exact urt _ _ b

theorem hydrate_blank {hs : List (Delivery.QueryHydrator (Query X))} (keep : ∀ h ∈ hs, ∀ q r, (h.update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies)
    {q : Query X} (b : Blank q) : Blank (Delivery.hydrateQuery hs q) := by
  have go : ∀ (l : List (Delivery.QueryHydrator (Query X))) (f : Query X → Delivery.QueryHydrator (Query X) → Query X) (acc : Query X),
      (∀ h ∈ l, ∀ q, Blank q → Blank (f q h)) → Blank acc → Blank (l.foldl f acc) := by
    intro l f
    induction l with
    | nil => exact fun _ _ b => b
    | cons h l ih => exact fun acc k b => ih _ (fun h m => k h (by simp [m])) (k h (by simp) _ b)
  refine go _ _ q (fun h m q' b => ?_) b
  split
  · exact (keep h (List.mem_filter.mp m).1 _ _).trans b
  · exact b

namespace Pair
variable (P : History X Built → Pair (Query X) X) (s : Live X)

/-- **Assumed of the query hydrators**: their `update` does not write `in_network_replies`. No file of the release but
`thunder_source.rs` does (checks/ReplyContext.py looks). And `start` knows an empty cell. -/
structure Fresh : Prop where
  start : ∀ h (q : Query X), Blank q → (P h).start q = none
  outer : ∀ h m k q r, ((s.outerQuery h m k).update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies
  inner : ∀ h m k q r, ((s.innerQuery h m k).update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies

/-- **The first source gave `items`**, as `Live.Fetched` says, and the cell of the query that it had cloned for Phoenix began
empty and went as `Told` says. -/
def Fetched (h : History X Built) (q : Query X) (items : List (FeedItem X)) : Prop :=
  (q.userId ∈ Entry.testUsers ∧ items = []) ∨
  (q.userId ∉ Entry.testUsers ∧ ∃ u t r, let h' := Site.asked (h ++ u) q
    s.PhoenixDid h' q t r ∧ (P h').start r.query = none ∧ Followed P s h' q t r ∧ items = s.items (s.cells h' q t) (returned r))

/-- **`f` is the feed for `q`**, as `Live.Delivers` says. And the posts in it that come from Phoenix have the faces that
`Told` describes. -/
def Delivers (q : Query X) (h t : History X Built) (f : Feed X) : Prop :=
  (q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩ ∧ t = []) ∨
  (q.userId ∉ Entry.testUsers ∧ ∃ u r after, s.ForYouDid h q u r ∧
    t = u.map .stage ++ .call Services.summaryCall :: after ∧
    s.server.Blended (answerOf r) ((s.server.summary (h ++ u.map .stage ++ [.call Services.summaryCall])).map s.server.finishTrace) f ∧
    (s.ads.only r.query = false → ∃ items rest,
      WiringProof.Within [] u ((s.outerRun h).fetches.join ((forYou.sources.filter ((s.outer h).on · r.query)).map (sourceCall r.query))) (some items :: rest) ∧
      Fetched P s h r.query items))

variable {P s}

/-- Nothing of `Live.Delivers` is lost. -/
theorem Delivers.plain {q : Query X} {h t : History X Built} {f : Feed X} (x : Delivers P s q h t f) : s.Delivers q h t f := by
  rcases x with x | ⟨user, u, r, after, a, b, c, -⟩
  · exact .inl x
  · exact .inr ⟨user, u, r, after, a, b, c⟩

theorem fetched (d : s.Sound) (J : InPhoenix P s) (new : Fresh P s) {h : History X Built} {q : Query X} {items : List (FeedItem X)} (b : Blank q)
    (x : s.Fetched h q items) : Fetched P s h q items := by
  rcases x with x | ⟨user, u, t, r, did, e⟩
  · exact .inl x
  · have y := phoenix_told d J did
    refine .inr ⟨user, u, t, r, did, new.start _ _ ?_, y, e⟩
    obtain ⟨_, _, _, _, _, _, ⟨q₁, _, _, _, _, _, _, _, _, ⟨m, -, e1⟩, ⟨m', -, e2⟩, -⟩, -⟩ := y
    have k := fun m k => new.inner (Site.asked (h ++ u) q) m k
    rw [e2]
    refine hydrate_blank (fun x mem => ?_) (e1 ▸ hydrate_blank (fun x mem => ?_) b) <;>
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp mem
      exact k _ c

theorem delivers (d : s.Sound) (J : InPhoenix P s) (new : Fresh P s) {q : Query X} {h t : History X Built} {f : Feed X} (b : Blank q)
    (x : s.Delivers q h t f) : Delivers P s q h t f := by
  rcases x with x | ⟨user, u, r, after, did, e, bl⟩
  · exact .inl x
  · refine .inr ⟨user, u, r, after, did, e, bl, fun ads => ?_⟩
    obtain ⟨⟨q₁, q₂, rs, _, _, _, _, _, _, ⟨m, -, e1⟩, ⟨m', -, e2⟩, join, -, -, -, -, -, -, hv, -⟩, first⟩ := did
    have hq : r.query = q₂ := by
      injection hv with _ x
      simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at x
      exact x.2.2.2.2
    subst hq
    obtain ⟨items, rest, rfl, y⟩ := first _ _ join ads
    refine ⟨items, rest, join, fetched d J new ?_ y⟩
    rw [e2]
    refine hydrate_blank (fun x mem => ?_) (e1 ▸ hydrate_blank (fun x mem => ?_) b) <;>
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp mem
      exact new.outer _ _ c

end Pair
end ReplyProof
