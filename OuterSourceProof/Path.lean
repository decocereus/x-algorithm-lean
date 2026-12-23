import OuterSourceProof.Scope
import OuterFilterProof.Passes

/-!
From a gRPC request to the timeline, with the seven sources from their texts. The conclusion is that of `SharedTimeline.from_request`, about the server `s` itself and not about `onlyWired s`.
-/
namespace OuterSource
open ServerProof (V Query FeedItem History statusV tweets)
open HandlerProof WiringProof PathProof
open OutputProof (askedOf)
open OutputProof.Linked (Held Rest settled)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked Sourced Encoded Laid)
open ForYou

variable {A : Type}

/-- The conversions and the restricted join are different parts of the server. -/
theorem only_linked (U : Rest A) (s : Live (Held A)) : liveLinked U (onlyWired s) = onlyWired (liveLinked U s) := rfl

/-- **`SharedTimeline.from_request` without its assumption on sources.** `F` replaces `Passes.others` and `Passes.answers`: if one of the seven comes back, it gives what its text gives, for some
clients. `After` is the rest of `Passes`. -/
theorem from_request (U : Rest A) (K : History (Held A) Built → Knobs A) (s : Live (Held A)) (d : (liveLinked U s).Sound)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) {D : Reads (Held A)} (F : FromText Kind.text D s) (P : After s) (e : Method) (urt : e = .urt ∨ e = .urtDebug)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : settled U h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, ServerProof.requestV meta_ p (e.given os)] h) =
      .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ q f h₁ t₁ T,
      let S := (liveLinked U s).server
      let O := U.outside (h ++ t)
      let items := f.items.map U.reads.placed
      S.feed q h₁ = .ok f t₁ ∧
      OutputProof.run O.timelineFile OutputProof.Src.makeUrtTimeline ((askedOf S q).args items) = .ok T ∧ Encoded S (e.header S meta_) T v ∧
      ((q.userId ∈ Entry.testUsers ∧ f.items = []) ∨
        q.userId ∉ Entry.testUsers ∧ ∃ u r, (liveLinked U s).ForYouDid h₁ q u r ∧ tweets f.items = tweets r.selected ∧ Sourced U K s h₁ r.query f) ∧
      (O.Works (askedOf S q) items ∨ O.checks = true ∧ (∀ x ∈ items, x.kind.Wide) ∧ items.length < 2 ^ 63 → Laid U S O q f T) := by
  have same : (liveLinked U (onlyWired s)).server = (liveLinked U s).server := by rw [only_linked]; exact only_server d.outerSorts
  have sound : (liveLinked U (onlyWired s)).Sound := by rw [only_linked]; exact only_sound d
  have r := SharedTimeline.from_request U K (onlyWired s) sound J ⟨z.outer, z.inner⟩ (only_passes F P) e urt n meta_ p os (h := h) (t := t) (v := v) (outs := outs) (by rw [same]; exact done)
  rw [same] at r
  refine r.imp_right fun ⟨q, f, h₁, t₁, T, a, b, c, posts, laid⟩ => ⟨q, f, h₁, t₁, T, a, b, c, posts.imp_right fun ⟨user, u, r, did, w⟩ => ⟨user, u, r, ?_, w⟩, laid⟩
  rw [only_linked] at did
  exact only_did.1 did

/-- **`After` for filters from their texts.** Then only the selector is left, which is in `BlenderPath.lean`. -/
theorem after {X : Type} {s : Live X} {R : History X Built → OuterFilter.Reads X} (T : ∀ h, OuterFilter.FromText (R h) (s.outer h).on (s.outerRun h).leaves)
    (selector : ∀ h q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t → ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) : After s where
  filters h _ m _ _ _ _ _ _ ran x mx _ hx :=
    let ⟨y, my, e⟩ := OuterFilter.filter_payload (T h) m ran x mx
    ⟨y, my, e.trans hx⟩
  selector := selector

end OuterSource
