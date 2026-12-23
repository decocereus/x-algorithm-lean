import OuterCompositionProof.Served

/-!
From a gRPC request to the response of each of the four For You methods, through all the texts.
-/
namespace OuterComposition
open ServerProof (V Query FeedItem Feed History statusV requestV respondV feedMessage tweets)
open HandlerProof WiringProof PathProof
open StageProof (Trace)
open OutputProof (askedOf)
open OutputProof.Linked (Held Rest settled)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked Encoded Laid Entered)
open BlenderProof (postsOf)
open ForYou

variable {A : Type} {D : OuterSource.Reads (Held A)}

/-- **What the caller gets for the feed `f`.** The plain methods send its items. The URT methods run the text of `make_urt_timeline` on them. That gives a timeline `T`, and they send `T`, encoded. If
there is room for the sort indexes, `T` has one entry for each post, in the order of `f`. -/
def Response (U : Rest A) (s : Live (Held A)) (e : Method) (meta_ : Held A) (q : Query (Held A)) (f : Feed (Held A)) (now : History (Held A) Built) (v : V (Held A)) : Prop :=
  let S := (liveLinked U s).server
  match e with
  | .plain | .debug => v = .ok (respondV (e.header S meta_) (feedMessage f))
  | .urt | .urtDebug =>
    let O := U.outside now
    let items := f.items.map U.reads.placed
    ∃ T, OutputProof.run O.timelineFile OutputProof.Src.makeUrtTimeline ((askedOf S q).args items) = .ok T ∧ Encoded S (e.header S meta_) T v ∧
      (O.Works (askedOf S q) items ∨ O.checks = true ∧ (∀ x ∈ items, x.kind.Wide) ∧ items.length < 2 ^ 63 →
        Laid U S O q f T ∧ ∀ x ∈ f.items, ∀ p, x.item = .post p → Entered S q T p)

/-- How a method ends. In the URT methods the text of `make_urt_timeline` can still panic (`settled`). -/
def ends {α : Type} (U : Rest A) (e : Method) (h : History (Held A) Built) (o : ServerProof.Out (ServerProof.Event (Held A) Built) Empty α) :
    ServerProof.Out (ServerProof.Event (Held A) Built) Empty α := match e with
  | .plain | .debug => o
  | .urt | .urtDebug => settled U h o

theorem ends_ok {α : Type} {U : Rest A} {e : Method} {h t : History (Held A) Built} {o : ServerProof.Out (ServerProof.Event (Held A) Built) Empty α} {a : α} (x : ends U e h o = .ok a t) : o = .ok a t := by
  cases e <;> first | exact x | exact OutputProof.Linked.settled_ok x

/-- **One request, from the call to the response, for all four For You methods.**

`s` is any server whose components may see what others did, with the two conversions in it. Assumed are:
* `Live.Sound`: when components are on, that joins keep their order, and that the first source runs its text;
* `FromTexts`: the other seven sources, the three filters and the selector are their texts, in one outside world. The answers of the clients are free;
* `InPhoenix` and `Quiet`: the two bodies of Phoenix that share a cell are their texts, and no query hydrator writes the cell.

Nothing is assumed about which posts, ads or other items a component gives, keeps or drops. If the method comes back, it refused the request, or there are a query, a feed and the calls of three phases such that

1. the server admitted the request with the query `q₀`, and the method changed it to `q`;
2. the server's own function gave the feed `f` for `q`. For a test user it is empty. For everyone else it is `Served`;
3. the response shows `f` (`Response`).

Nothing is said about a request that panics or never ends. The bodies of Phoenix's other components are not looked at. -/
theorem request_to_response (U : Rest A) (K : History (Held A) Built → Knobs A) {W : History (Held A) Built → World D} (s : Live (Held A)) (d : (liveLinked U s).Sound) (T : FromTexts D W s)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (e : Method)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : ends U e h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ p' q₀ f t₀ t₁ t₂,
      let S := (liveLinked U s).server
      let q := e.adapt S meta_ p' q₀
      p = some p' ∧ t = t₀ ++ t₁ ++ t₂ ∧ S.Admitted p' ((e.given os).getD []) .forYou h q₀ t₀ ∧
      S.feed q (h ++ t₀) = .ok f t₁ ∧
      ((q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨ q.userId ∉ Entry.testUsers ∧ Served U K (W (h ++ t₀)) s (h ++ t₀) q f) ∧
      Response U s e meta_ q f (h ++ t) v := by
  have ran := ends_ok done
  rcases method_answers (liveLinked U s).server e n meta_ p os ran with a | ⟨p', q₀, f, t₀, t₁, t₂, g⟩
  · exact .inl a
  refine .inr ⟨p', q₀, f, t₀, t₁, t₂, g.message, g.calls, g.admitted, g.feed, ?_, ?_⟩
  · have blank := ReplyProof.adapt_blank e (liveLinked U s).server meta_ p' (ReplyProof.admitted_blank g.admitted)
    have fed := g.feed
    generalize e.adapt (liveLinked U s).server meta_ p' q₀ = q at *
    rcases Live.delivers d fed with ⟨user, rfl, -⟩ | ⟨user, u, r, _, did, -, b⟩
    · exact .inl ⟨user, rfl⟩
    · obtain ⟨rs, out, flow⟩ := flows (s := liveLinked U s) d ⟨T.sources, T.filters, T.selector⟩ did
      exact .inr ⟨user, u, r, rs, out, did, flow, ⟨_, b⟩, blended_bare b, from_run U K d J z blank did flow b⟩
  · have calls := g.calls
    have shows := g.shows_
    by_cases urt : e = .urt ∨ e = .urtDebug
    · obtain ⟨shown, rfl⟩ : ServerProof.Rendered (liveLinked U s).server (e.header (liveLinked U s).server meta_) (e.adapt (liveLinked U s).server meta_ p' q₀) f (h ++ t₀ ++ t₁) v ∧
          t₂ = [.call (ServerProof.Services.timelineCall ((liveLinked U s).server.timelineArgs (e.adapt (liveLinked U s).server meta_ p' q₀) f))] := by
        rcases urt with rfl | rfl <;> exact shows
      have done : settled U h (.ok (v, outs) t) = .ok (v, outs) t := by
        rw [ran] at done; rcases urt with rfl | rfl <;> exact done
      subst calls
      suffices w : ∀ q, ServerProof.Rendered (liveLinked U s).server (e.header (liveLinked U s).server meta_) q f (h ++ t₀ ++ t₁) v →
          settled U h (.ok (v, outs) (t₀ ++ t₁ ++ [.call (ServerProof.Services.timelineCall ((liveLinked U s).server.timelineArgs q f))])) = .ok (v, outs) (t₀ ++ t₁ ++ [.call (ServerProof.Services.timelineCall ((liveLinked U s).server.timelineArgs q f))]) →
          ∃ T, OutputProof.run (U.outside (h ++ (t₀ ++ t₁ ++ [.call (ServerProof.Services.timelineCall ((liveLinked U s).server.timelineArgs q f))]))).timelineFile OutputProof.Src.makeUrtTimeline
              ((askedOf (liveLinked U s).server q).args (f.items.map U.reads.placed)) = .ok T ∧ Encoded (liveLinked U s).server (e.header (liveLinked U s).server meta_) T v by
        obtain ⟨T, r, enc⟩ := w _ shown done
        have all := fun room => SharedTimeline.laid U s _ _ f r (OutputProof.Linked.worked _ _ _ r room)
        rcases urt with rfl | rfl <;> exact ⟨T, r, enc, fun room => ⟨all room, fun x m p hx => (all room).entered m hx⟩⟩
      clear shown done shows ran g
      intro q shown done
      rw [OutputProof.Linked.settled_call, OutputProof.Linked.converts_args] at done
      cases r : OutputProof.run (U.outside (h ++ (t₀ ++ t₁ ++ [.call (ServerProof.Services.timelineCall ((liveLinked U s).server.timelineArgs q f))]))).timelineFile
          OutputProof.Src.makeUrtTimeline ((askedOf (liveLinked U s).server q).args (f.items.map U.reads.placed)) with
      | panic => rw [r] at done; cases done
      | stuck => rw [r] at done; cases done
      | ok T =>
      refine ⟨T, rfl, ?_⟩
      have gives : (liveLinked U s).server.timeline ((liveLinked U s).server.timelineArgs q f)
          (h ++ t₀ ++ t₁ ++ [.call (ServerProof.Services.timelineCall ((liveLinked U s).server.timelineArgs q f))]) = .timeline T := by
        show Held.timeline (match U.converts _ _ with | .ok v => v | _ => .unit) = _
        rw [OutputProof.Linked.converts_args, show h ++ t₀ ++ t₁ ++ [.call (ServerProof.Services.timelineCall ((liveLinked U s).server.timelineArgs q f))] =
          h ++ (t₀ ++ t₁ ++ [.call (ServerProof.Services.timelineCall ((liveLinked U s).server.timelineArgs q f))]) by simp only [List.append_assoc], r]
      unfold Encoded
      simp only [ServerProof.Rendered, gives] at shown
      cases x : (liveLinked U s).server.serialize (.timeline T) <;> simp only [x] at shown ⊢ <;> exact shown
    · cases e with
      | plain | debug => exact shows.1
      | urt => exact absurd (.inl rfl) urt
      | urtDebug => exact absurd (.inr rfl) urt

end OuterComposition
