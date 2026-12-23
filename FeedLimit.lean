import FeedLimitProof.Over
import FeedLimitProof.Published
import FeedLimitProof.Timelines

/-!
# How long a For You feed can be

`params/config.rs` has `RESULT_SIZE = 35` and `FOR_YOU_MAX_RESULT_SIZE = 35 + 5 + 8 = 48`. This file says where each of them holds, for `get_for_you_feed`, `get_debug_for_you_feed`, `get_for_you_feed_urt` and
`get_debug_for_you_feed_urt`. It is about X's texts, as `OuterComposition` joins them.

| | at most | theorem |
| --- | --- | --- |
| posts of the feed | 35 | `request_limits` |
| what the pipeline selected | 48 | `pipeline_size`, for all components |
| the feed of the server, `EnableUnderTheHood` off as published | 48 | `as_published`, and `off_for_request` from the switches of the request |
| the feed of the server, no post with top heads | 49 | `without_heads` |
| the feed of the server, cards on their posts | 49 | `request_limits` |
| the feed of the server | **84** | `request_limits`, reached in `over_the_limit` |
| entries of a timeline | two more than the feed has items | `request_limits`, 86 and 50 reached in `timelines` |

**So "the final feed respects FOR_YOU_MAX_RESULT_SIZE" is true of the pipeline and false of the server.** The cut at 48 is the last step of the pipeline. After it the server adds a row below each post and a trace frame, and cuts nothing.

**The feeds over 48 here are conditional examples.** They need switches that are off as published. The debug methods let a request turn them on. They also need services: Jetfuel has to answer, and for rows the posts need top
heads, which VMRanker computes only if it was started with `--config-sync-enabled`. That is off as published. `FeedLimitProof/Example.lean` assumes both answers. Nothing here says that X serves such a feed or that it is a bug.
-/
namespace FeedLimits
open FeedLimit
open ServerProof (V Query FeedItem Feed History statusV requestV respondV feedMessage tweets)
open WiringProof PathProof
open OutputProof.Linked (Held Rest)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked)
open OuterComposition (World FromTexts ends)
open ForYou

/-! ## The bounds -/

/-- The two numbers, as the constructors of the pipelines have them. -/
theorem sizes_of_pipelines : forYou.size = 48 ∧ phoenix.size = 35 := for_you_size

/-- **What the pipeline of For You selects is at most 48 items, whatever its sources, filters and selector do.** -/
theorem pipeline_size {X : Type} {s : Live X} {h : History X Built} {q : Query X} {t : StageProof.Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
    (did : s.ForYouDid h q t r) : r.selected.length ≤ 48 := FeedLimit.pipeline_size did

/-- **For any components the server returns at most 97 items**: 48, a row for each, and a trace frame. -/
theorem any_server {X : Type} {s : Live X} (d : s.Sound) {h t : History X Built} {q : Query X} {f : Feed X} (fed : s.server.feed q h = .ok f t) : f.items.length ≤ 97 := FeedLimit.any_server d fed

variable {A : Type} {D : OuterSource.Reads (Held A)}

/-- **One finished request to any of the four methods.** It was refused, or it answered with a feed `f`. For a test user `f` is empty. For everyone else `Limits` holds: the pipeline selected at most 48 items with at most 35 posts,
and `f` is these items with at most one row for each post and at most one trace frame, so at most 84. `Shows` says that a URT response has at most two entries more than `f` has items. -/
theorem request_limits (U : Rest A) (K : History (Held A) Built → Knobs A) {W : History (Held A) Built → World D} (s : Live (Held A)) (d : (liveLinked U s).Sound) (T : FromTexts D W s)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (e : Method)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : ends U e h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ p' q₀ f t₀ t₁, let q := e.adapt (liveLinked U s).server meta_ p' q₀
      p = some p' ∧ (liveLinked U s).server.Admitted p' ((e.given os).getD []) .forYou h q₀ t₀ ∧ (liveLinked U s).server.feed q (h ++ t₀) = .ok f t₁ ∧
      ((q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨ q.userId ∉ Entry.testUsers ∧ ∃ r rows frames, Limits U s (h ++ t₀) q f r rows frames) ∧
      Shows U s e meta_ q f (h ++ t) v := FeedLimit.request_limits U K s d T J z e n meta_ p os done

/-- **With `EnableUnderTheHood` off, as published, the feed is the pipeline's list and respects `FOR_YOU_MAX_RESULT_SIZE`.** The switch is read from the query that the pipeline returned. -/
theorem as_published {U : Rest A} {s : Live (Held A)} {h : History (Held A) Built} {q : Query (Held A)} {f : Feed (Held A)} {r : Delivery.Result (Query (Held A)) (FeedItem (Held A))} {rows frames : Nat}
    (L : Limits U s h q f r rows frames) (off : ((liveLinked U s).server.switches r.query).underTheHood = false) : f.items = r.selected ∧ f.items.length ≤ 48 := by
  have same := L.plain off
  exact ⟨same, same ▸ L.pipeline⟩

/-- **A feed over 48 needs that switch, and rows or a trace frame.** -/
theorem over_needs {U : Rest A} {s : Live (Held A)} {h : History (Held A) Built} {q : Query (Held A)} {f : Feed (Held A)} {r : Delivery.Result (Query (Held A)) (FeedItem (Held A))} {rows frames : Nat}
    (L : Limits U s h q f r rows frames) (over : 48 < f.items.length) : ((liveLinked U s).server.switches r.query).underTheHood = true ∧ (rows ≠ 0 ∨ frames ≠ 0) := by
  refine ⟨(Bool.not_eq_false _).mp fun off => ?_, ?_⟩
  · have := (as_published L off).2; omega
  · have sum := L.sized.length
    have := L.pipeline
    change _ = r.selected.length + _ + _ at sum
    omega

/-- **The same, from the switches of the request.** If the switch service, with the overrides that the method takes, leaves `EnableUnderTheHood` off, then a method that comes back refused the request, or it shows a feed of at
most 48 items. The plain methods take no overrides. One more assumption is needed, `KeepsSwitches`: no query hydrator of For You writes `params`. -/
theorem off_for_request (U : Rest A) (K : History (Held A) Built → Knobs A) {W : History (Held A) Built → World D} (s : Live (Held A)) (d : (liveLinked U s).Sound) (T : FromTexts D W s)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (keep : KeepsSwitches s) (e : Method)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (off : let S := (liveLinked U s).server; ∀ i h, (S.flags (S.toParams (S.overridden (S.matched i h) ((e.given os).getD [])))).flags.underTheHood = false)
    (done : ends U e h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨ ∃ q f, Shows U s e meta_ q f (h ++ t) v ∧ f.items.length ≤ 48 :=
  FeedLimit.off_for_request U K s d T J z keep e n meta_ p os off done

/-- **If no selected post has a card to send, the feed has at most 49 items**, whatever the switches say. X's `body` has none for a post without top heads. -/
theorem without_heads {U : Rest A} {s : Live (Held A)} {h : History (Held A) Built} {q : Query (Held A)} {f : Feed (Held A)} {r : Delivery.Result (Query (Held A)) (FeedItem (Held A))} {rows frames : Nat}
    (L : Limits U s h q f r rows frames) (none_ : ∀ i ∈ r.selected, ∀ p, i.item = .post p → ∀ e b, (liveLinked U s).server.cardBody p e b = none) : f.items.length ≤ 49 := L.headless none_

/-! ## They are reached -/

open FeedLimit.Example OuterComposition.Example

/-- **The assumptions of `request_limits` can be met**, by a server whose switches are off until a request overrides them. -/
theorem met (c : Case) : (liveLinked U (hooded c)).Sound ∧ FromTexts forms (fun _ => world c) (hooded c) ∧ Pair.InPhoenix (fun _ => pairOf U noReplies) (liveLinked U (hooded c)) ∧ Quiet (hooded c) :=
  FeedLimit.Example.met c

/-- **So can those of `off_for_request`**, by the same server without overrides. -/
theorem met_off (c : Case) : KeepsSwitches (hooded c) ∧ ∀ (i : Entry.SwitchInputs) h, let S := (liveLinked U (hooded c)).server
    (S.flags (S.toParams (S.overridden (S.matched i h) []))).flags.underTheHood = false := ⟨keeps c, off_alone c⟩

/-- **One request in which the pipeline selected 48 items and the server returned 84.** `get_debug_for_you_feed` with three overrides, run by the kernel from X's texts. -/
theorem over_the_limit : ∃ v outs t q f h r, ask full .debug cards = .ok (v, outs) t ∧ v = .ok (respondV (Method.debug.header (liveLinked U (hooded full)).server caller) (feedMessage f)) ∧
    Limits U (hooded full) h q f r 35 1 ∧ r.selected.length = 48 ∧ (tweets f.items).length = 35 ∧ f.items.length = 84 := FeedLimit.Example.over_the_limit

/-- Items, posts and frames for the same 35 posts and 13 prompts: with the switches as published, from the plain and the debug method, and with cards on the posts. The last one has a prompt more, and the pipeline cuts a post. -/
theorem other_feeds : sizes (feedOf full .plain cards) = some (48, 35, 0) ∧ sizes (feedOf full .debug) = some (48, 35, 0) ∧ sizes (feedOf full .debug onPosts) = some (49, 35, 1) ∧
    sizes (feedOf { full with prompts := 14 } .debug cards) = some (83, 34, 35) := ⟨FeedLimit.Example.as_published, debug_as_published, on_posts, one_more⟩

/-- **A feed over 48 needs no 13 prompts.** Without any prompt, ad or other module the same request gives 71 items. And a trace frame alone, without the switch for cards, makes 49 of 48. -/
theorem fewer_needs : sizes (feedOf { full with prompts := 0 } .debug cards) = some (71, 35, 36) ∧ sizes (feedOf full .debug traceOnly) = some (49, 35, 1) := ⟨no_modules, trace_only⟩

/-- **Entries of the timelines**: 86 with the overrides, 50 as published, 2 for a test user. -/
theorem timelines : (entriesOf full .urtDebug cards).map List.length = some 86 ∧ (entriesOf full .urt cards).map List.length = some 50 ∧ (entriesOf full .urtDebug cards 123).map List.length = some 2 :=
  ⟨longest_timeline, timeline_as_published, timeline_of_test_user⟩

/-- A test user gets an empty feed. -/
theorem test_user : feedOf full .debug cards 123 = some [] := FeedLimit.Example.test_user

end FeedLimits
