import FeedLimitProof.Size
import OuterCompositionProof.Posts
import OuterCompositionProof.Request
import OutputProof.Example

/-!
The limits of one request to For You, for all four methods.

`OuterComposition.request_to_response` follows the request through X's texts. Here is how long its lists can be: what the pipeline selected, what the server returns, and the entries of the timeline.
-/
namespace FeedLimit
open ServerProof (V Query FeedItem Feed Answer Services History statusV requestV respondV feedMessage tweets answerOf blended_tweets)
open HandlerProof WiringProof PathProof
open OutputProof (Outside askedOf pageOf Row Placed)
open OutputProof.Linked (Held Rest)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked Encoded Laid)
open OuterComposition (World FromTexts Served ends)
open ForYou

/-! ## Entries of a timeline -/

/-- Each item gives one entry or none. -/
theorem rendered_length (s : Entry.Surface) (init : Int) (nonce : Option Nat) (is : List Entry.Item) : ∀ last, (Entry.renderAll s init nonce last is).length ≤ is.length := by
  induction is with
  | nil => exact fun _ => Nat.le_refl _
  | cons i is ih =>
    intro last
    unfold Entry.renderAll
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.le_succ_of_le (ih _)

theorem placed_length (es : List Entry.Entry) : ∀ init, (Entry.place init es).length = es.length := by
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih => exact fun _ => congrArg (· + 1) (ih _)

/-- The entries of a timeline are the two cursors and at most one for each item. -/
theorem timeline_length (client : Entry.Client) (now : Int) (s : Entry.Surface) (t : Entry.TimelineInput) (feed : List Entry.FeedItem) :
    2 ≤ (Entry.timeline client now s t feed).entries.length ∧ (Entry.timeline client now s t feed).entries.length ≤ feed.length + 2 := by
  have := rendered_length s (Entry.initialSortIndex now t.cursor) t.nonce (feed.map (·.item)) none
  rw [List.length_map] at this
  simp only [Entry.timeline, List.length_append, List.length_cons, List.length_nil, placed_length]
  omega

variable {A : Type}

/-- **The URT timeline `T` of a feed has at most two entries more than the feed has items**: the cursors at the top and at the bottom. An empty feed has just these. -/
def Entries (q : Query (Held A)) (f : Feed (Held A)) (T : V (Held A)) : Prop :=
  ∃ orders entries acts, T = Outside.responseV (pageOf q.requestType) orders entries acts ∧ 2 ≤ entries.length ∧ entries.length ≤ f.items.length + 2

theorem laid_entries {U : Rest A} {S : Services (Held A) Built} {O : Outside (Held A)} {q : Query (Held A)} {f : Feed (Held A)} {T : V (Held A)} (L : Laid U S O q f T) : Entries q f T := by
  obtain ⟨orders, acts, top, bottom, rows, same, -, -, all⟩ := L.laid
  have := congrArg List.length (all OutputProof.Example.client .other).1
  have two := timeline_length OutputProof.Example.client O.now .home ((askedOf S q).input .other) ((f.items.map U.reads.placed).map O.feedItem)
  rw [List.length_map, List.length_map] at this
  rw [List.length_map, List.length_map, ← this] at two
  exact ⟨_, _, _, same, two⟩

/-! ## The pipeline -/

/-- `FOR_YOU_MAX_RESULT_SIZE`, as the constructor of For You has it from `params/config.rs`: 35 posts, 5 modules and 8 frames. -/
theorem for_you_size : forYou.size = 48 ∧ phoenix.size = 35 := by decide +kernel

/-- **The pipeline respects `FOR_YOU_MAX_RESULT_SIZE`, whatever its components do.** `Did` runs the text of `execute_stages`, whose last cut is at `result_size`. Nothing is assumed about the sources, filters or the selector. -/
theorem pipeline_size {X : Type} {s : Live X} {h : History X Built} {q : Query X} {t : StageProof.Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
    (did : s.ForYouDid h q t r) : r.selected.length ≤ 48 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hv, -⟩, -⟩ := did
  injection hv with _ x
  simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at x
  rw [x.2.2.1.2, List.length_take]
  exact Nat.le_trans (Nat.min_le_left ..) (by decide +kernel)

/-- **The server alone, whatever the components of the pipeline do**: 48 items, one row for each post among them, and one trace frame. So 97 is a bound without any reading of the selector. With X's
sources and selector there are at most 35 posts, and `request_limits` has 84. -/
theorem any_server {X : Type} {s : Live X} (d : s.Sound) {h t : History X Built} {q : Query X} {f : Feed X} (fed : s.server.feed q h = .ok f t) : f.items.length ≤ 97 := by
  rcases feed_sized _ q fed with ⟨-, rfl⟩ | ⟨-, a, t₁, trace, rows, frames, ran, b, z⟩
  · exact Nat.zero_le _
  · obtain ⟨u, r, did, rfl, -⟩ := Live.for_you_did d ran
    have a := pipeline_size did
    have b := z.at_most
    have c : (tweets r.selected).length ≤ r.selected.length := List.length_filterMap_le ..
    change _ ≤ r.selected.length + (tweets r.selected).length + 1 at b
    omega

/-! ## The request -/

variable {D : OuterSource.Reads (Held A)}

/-- **What the four methods share, for a user who is no test user.** `r` is the answer of For You's pipeline to this request, and `f` is the feed that the server made of it. -/
structure Limits (U : Rest A) (s : Live (Held A)) (h : History (Held A) Built) (q : Query (Held A)) (f : Feed (Held A)) (r : Delivery.Result (Query (Held A)) (FeedItem (Held A)))
    (rows frames : Nat) : Prop where
  did : ∃ u, (liveLinked U s).ForYouDid h q u r
  /-- `FOR_YOU_MAX_RESULT_SIZE` holds here. -/
  pipeline : r.selected.length ≤ 48
  posts : (tweets r.selected).length ≤ 35
  /-- The posts of the feed are those of the pipeline. -/
  same : tweets f.items = tweets r.selected
  /-- The server added `rows` cards below posts and `frames` trace frames in front, and took nothing away. -/
  sized : Sized (liveLinked U s).server (answerOf r) f rows frames
  /-- `EnableUnderTheHood` is off as published. Then the server adds nothing. -/
  plain : ((liveLinked U s).server.switches r.query).underTheHood = false → f.items = r.selected
  /-- With `EnablePostHeadsSupplementaryFrame` a card is a frame on its post, and no item. -/
  attached : ((liveLinked U s).server.switches r.query).supplementaryFrame = true → f.items.length ≤ 49
  most : f.items.length ≤ 84

theorem limits {U : Rest A} {K : History (Held A) Built → Knobs A} {W : World D} {s : Live (Held A)} (d : (liveLinked U s).Sound)
    {h t : History (Held A) Built} {q : Query (Held A)} {f : Feed (Held A)} (user : q.userId ∉ Entry.testUsers) (fed : (liveLinked U s).server.feed q h = .ok f t) (S : Served U K W s h q f) :
    ∃ r rows frames, Limits U s h q f r rows frames := by
  rcases feed_sized _ q fed with ⟨test, -⟩ | ⟨-, a, t₁, trace, rows, frames, ran, b, z⟩
  · exact absurd test user
  · obtain ⟨u, r, did, rfl, -⟩ := Live.for_you_did d ran
    have same : tweets f.items = tweets r.selected := blended_tweets b
    have size := pipeline_size did
    have posts : (tweets r.selected).length ≤ 35 := by rw [← same]; exact S.posts.1
    have most : f.items.length ≤ r.selected.length + (tweets r.selected).length + 1 := z.at_most
    exact ⟨r, rows, frames, ⟨u, did⟩, size, posts, same, z, plain_items b, fun on => Nat.le_trans (z.attached on) (Nat.succ_le_succ size), by omega⟩

/-- **What a response shows of the feed `f`.** The plain and the debug method send the items of `f`. The two URT methods send a timeline: at most one entry for each item, and the two cursors. That one is known if
the sort indexes have room. -/
def Shows (U : Rest A) (s : Live (Held A)) (e : Method) (meta_ : Held A) (q : Query (Held A)) (f : Feed (Held A)) (now : History (Held A) Built) (v : V (Held A)) : Prop :=
  let S := (liveLinked U s).server
  match e with
  | .plain | .debug => v = .ok (respondV (e.header S meta_) (feedMessage f))
  | .urt | .urtDebug =>
    let O := U.outside now
    let items := f.items.map U.reads.placed
    ∃ T, Encoded S (e.header S meta_) T v ∧
      (O.Works (askedOf S q) items ∨ O.checks = true ∧ (∀ x ∈ items, x.kind.Wide) ∧ items.length < 2 ^ 63 → Entries q f T)

/-- **One request, for each of the four For You methods.** If the method comes back, it refused the request, or it answered with a feed `f`.

* For a test user `f` is empty, and no pipeline ran.
* For everyone else `f` is as `Limits` says: at most 48 items from the pipeline, at most 35 of them posts, and at most 36 more from the server.

The assumptions are those of `OuterComposition.request_to_response`. -/
theorem request_limits (U : Rest A) (K : History (Held A) Built → Knobs A) {W : History (Held A) Built → World D} (s : Live (Held A)) (d : (liveLinked U s).Sound) (T : FromTexts D W s)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (e : Method)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : ends U e h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ p' q₀ f t₀ t₁, let q := e.adapt (liveLinked U s).server meta_ p' q₀
      p = some p' ∧ (liveLinked U s).server.Admitted p' ((e.given os).getD []) .forYou h q₀ t₀ ∧ (liveLinked U s).server.feed q (h ++ t₀) = .ok f t₁ ∧
      ((q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨ q.userId ∉ Entry.testUsers ∧ ∃ r rows frames, Limits U s (h ++ t₀) q f r rows frames) ∧
      Shows U s e meta_ q f (h ++ t) v := by
  rcases OuterComposition.request_to_response U K s d T J z e n meta_ p os done with a | ⟨p', q₀, f, t₀, t₁, t₂, message, -, admitted, fed, who, shows⟩
  · exact .inl a
  · refine .inr ⟨p', q₀, f, t₀, t₁, message, admitted, fed, who.imp _root_.id fun ⟨user, S⟩ => ⟨user, limits d user fed S⟩, ?_⟩
    cases e with
    | plain | debug => exact shows
    | urt | urtDebug =>
      obtain ⟨T, -, enc, laid⟩ := shows
      exact ⟨T, enc, fun room => laid_entries (laid room).1⟩

end FeedLimit
