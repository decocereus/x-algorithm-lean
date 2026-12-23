import RoundTripProof.Edits
import RoundTripProof.Witness

/-!
# From the home mixer to the ranker and back

`VMRanker::score` in the home mixer sends a request to the ranker and merges the answer. `RankRequestPath.lean` says which request leaves, for any answer.
`RankReplyPath.lean` says which answer the ranker gives, for a request that is assumed to hold the right posts. Here the two are joined. The network of the parsed
`score` is the parsed gRPC method: it gets the request of that very call, and `score` goes on with what it returns. So no theorem below assumes the request, its rows,
or the reply.

* `there_and_back`: **the primary theorem**, for a server with no config and no DPP, the default of `args.rs`. In one run each post comes back at its place with the
  score that the home mixer gave it, and that score is from the row with its own id. No fallback is recorded.
* `service_copies`: the server half alone, for every message that `RequestShape::build` can make.
* `failure_same`: after a failed call from the same past the stage returns the same list, with every field of every post. That run records a fallback.
* `any_service`: the same loop for any instances that send one row for each post. The other theorems are cases of it.
* `every_pool`: the conditions can be met, for any posts with different ids, any switches of the request and any topics, labels and marks.
* `with_config`: a server with a config, without DPP and debias. The final and the weighted score of each post are those of the ranker's value model for the pool of
  this run. `config_example`: such a run with two ordinary posts, in which the answer turns the order.
* `single_repost`, `zero_and_missing`, `failed_call`, `second_route`: small runs that the kernel computes. `example_world`: they are runs of the same loop.
* `repeated_id`, `edited_pair`: runs on lists that For You does not send to this scorer. They show what the conditions and the texts are for.
* `edited_lone`: the ids of the request and of the reply, on a repost alone.

A `Round` holds the whole run: the stage returned, the request is the one of this run (`Posted`), the last call to the ranker carried it, the parsed method returned these rows
for it at that moment, every call to the ranker carried the same request, and what came back is the merge of these rows.

What stays open: the bytes between the two programs (`carried` hands the message over as it is), the evaluators, which are written by hand, and the parts of the two programs that are
parameters here. The conditions are in `Client`, `Reached`, `Plain`, `Valued` and `Steady`. The limits are in `notes/RankRoundTrip.md`. `checks/RankRoundTrip.py` sends requests of the compiled
`VMRanker::score` through the compiled ranker and back, and compares each run with this model. That is evidence and no proof against Rust.
-/
namespace RankRoundTrip
open RoundTripProof
open Bridge (Val FloatModel)
open Bridge.Machine (Reads Totals f64 ctxS)
open ReplyPathProof (order copies)
open RequestPathProof (Elsewhere Marks Flags Ask Extras Quality Reads' whole asking named answering paired)
open LocalValueProof (Drawn Pool copyOf itemsOf rankerOut Asks)
open ForYou.Scoring (Arith Post' Libm)
open OutcomeProof (Req Cand Row Built Past Event)
set_option autoImplicit false

section
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} {E : Elsewhere α}
  {marks : List (Val α) → List (Event α) → Nat → Marks} {q : Req α} {f : Flags} {a : Ask α} {cs : List (Cand α)} {ps : List (Post' α × Extras α)}
  {p : ColdProof.Switches α} {k : OutcomeProof.Knobs α}

/-! ## 1. No config and no DPP -/

/-- **There and back.** `at'` says which instance of the service a call meets, and each that is up is as in the release (`Plain`). DNS is up, and xDS is up or DNS is tried after it (`Reached`). The conditions on the client side are in `Client`: no attached
reply, no use of the cached critic, no repeated id, and the types of the schema. `sorts`: the sort for the log line of the service ends for these rows.

Then the stage returns, in one run (`Round`). Every post is at its place, has the score of the cold start, and that score is from the row with its own id (`FromRow`). -/
theorem there_and_back (C : Client fm at' M E marks q f a cs ps p k) (U : Reached at' k) (P : ∀ vs past, (at' vs past).down = none → Plain fm (at' vs past)) (b : Built) (st : Val α) (t : Past α)
    (sorts : ∀ o, Drawn (World fm at' M E marks) q cs t o → ∀ vs past, (at' vs past).down = none → ∃ l, (at' vs past).around.sorts order ((copyOf cs o.scores).map Row.enc) = .ok l) :
    ∃ o R cs' t', RankerOutcome.Local (World fm at' M E marks) q cs p o ∧ Drawn (World fm at' M E marks) q cs t o ∧
      Round fm at' M E marks q f a cs ps k b st t o R (copyOf cs o.scores) cs' t' ∧
      cs'.map Cand.id = cs.map Cand.id ∧ cs'.map Cand.score = o.scores.map some ∧
      ∀ i c, cs[i]? = some c → ∃ x, cs'[i]? = some x ∧ FromRow (World fm at' M E marks) q cs o (copyOf cs o.scores) i c x := copy_round C U P b st t sorts

/-- **The parsed method on a message of the home mixer.** It sends one row for each post of the message, with its id and its score, also if the message asks for the value model. -/
theorem service_copies {s : Site α} (P : Plain fm s) (R : Message α) (sorts : ∃ l, s.around.sorts order ((copies fm (posts R)).map Row.enc) = .ok l) :
    s.serve fm R.seen = .ok (ReplyPathProof.sentBack (copies fm (posts R)), [none, none]) := plain_serves P R sorts

/-- **The posts are those of a failed call.** `lost` is the same network without its answers. From the same past the stage then returns the same list, so no field of a post tells which of the two
happened. `empty`: a new post has no heads, as `Vec::default()` gives. The failed run ends with the fallback `rpc_error`, and the round has none (`Round.calls`). The two can also differ in the
number of calls, because an error of xDS can lead to a call through DNS. -/
theorem failure_same (C : Client fm at' M E marks q f a cs ps p k) (empty : M.blank.heads = []) {b : Built} {st : Val α} {t : Past α} {o : ColdProof.Outcome α} {R : Message α}
    {cs' : List (Cand α)} {t' : Past α} (L : RankerOutcome.Local (World fm at' M E marks) q cs p o)
    (r : Round fm at' M E marks q f a cs ps k b st t o R (copyOf cs o.scores) cs' t') (e : Val α) :
    ∃ (l : List (Event α)) (t2 : Past α), RankerOutcome.stage (World fm (lost at' e) M E marks) b q cs st t = .ok (.list (cs'.map Cand.enc)) t2 ∧
      t2.calls = t.calls ++ l ++ [⟨"record_fallback", [.str "rpc_error", Bridge.usz cs.length]⟩] := copy_is_failure C empty L r e

/-! ## 2. Any service -/

/-- **The loop closes for every service that sends one row for each post.** `serves` is about the instances that are up. It may use that the request is the one of this run. -/
theorem any_service (C : Client fm at' M E marks q f a cs ps p k) (U : Reached at' k) (b : Built) (st : Val α) (t : Past α) (rows : Message α → List (Row α))
    (serves : ∀ o R, RankerOutcome.Local (World fm at' M E marks) q cs p o → Drawn (World fm at' M E marks) q cs t o → Posted fm at' M E marks q f a cs ps b o R →
      (rows R).map (·.id) = cs.map Cand.id ∧ ∀ vs past, (at' vs past).down = none → (at' vs past).serve fm R.seen = .ok (ReplyPathProof.sentBack (rows R), [none, none])) :
    ∃ o R cs' t', RankerOutcome.Local (World fm at' M E marks) q cs p o ∧ Drawn (World fm at' M E marks) q cs t o ∧
      Round fm at' M E marks q f a cs ps k b st t o R (rows R) cs' t' := closed C U b st t rows serves

/-! ## 3. A config -/

/-- **There and back with a config**, without DPP and debias (`Valued`). The final and the weighted score of each post are those of the ranker's value model for the pool that the
home mixer scored in the same run (`Pool`). That the request holds this pool is proved here. The conditions of `RankReplyPath.with_config` remain: no weight perturbation (`off`), the pre-offset
is off, author diversity is on, no author has 128 posts, no NaN is sorted, and demotion, content dedup and the critic change nothing (`Steady`). -/
theorem with_config (Rd : Reads fm m) (T : Totals fm) (h01 : Bridge.UnitOrdered fm) (C : Client fm at' M E marks q f a cs ps p k) (U : Reached at' k) {K : LocalValueProof.Knobs α} {n : Option Int} (A : Asks q K n)
    {sw : ReplyPathProof.Switches α} {w : α} {x : Bool} {rules : Nat → α} {head : ForYou.Scoring.Cand α → List (String × α × α)}
    (V : ∀ vs past, (at' vs past).down = none → Valued fm (at' vs past) a f K sw w x rules head) (user : a.user < 2 ^ 64) (small : cs.length < 2 ^ 32)
    (off : fm.le K.sigma (fm.lit 0 1) = true) (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (authors : ∀ y, (ps.map (·.1.author_id)).count y < 128) (b : Built) (st : Val α) (t : Past α)
    (N : ∀ o R, RankerOutcome.Local (World fm at' M E marks) q cs p o → Drawn (World fm at' M E marks) q cs t o → Posted fm at' M E marks q f a cs ps b o R → ∀ vs past, (at' vs past).down = none →
      Steady fm m (at' vs past) K sw w x rules (itemsOf (paired ps R) o) ∧
      ∃ l, (at' vs past).around.sorts order ((valueRows m K w x rules head (itemsOf (paired ps R) o) R).map Row.enc) = .ok l) :
    ∃ o R cs' t', RankerOutcome.Local (World fm at' M E marks) q cs p o ∧ Drawn (World fm at' M E marks) q cs t o ∧
      let is := itemsOf (paired ps R) o
      Round fm at' M E marks q f a cs ps k b st t o R (valueRows m K w x rules head is R) cs' t' ∧ Pool cs o is ∧
      cs'.map Cand.id = cs.map Cand.id ∧ cs'.map Cand.score = (rankerOut m K (ctxS w) x (some rules) is).scores.map some ∧
      cs'.map Cand.weighted = (rankerOut m K (ctxS w) x (some rules) is).weighted.map some :=
  value_round Rd T h01 C U A V user small off pre div authors b st t N
end

/-! ## 4. The conditions can be met -/

section
open LocalValueProof.Witness (pow)

/-- **There is such a round for any posts with different ids**, on 64-bit floats, at the published values, for any switches of the request and any topics, labels and marks. -/
theorem every_pool (topics : List (Val Float) → List (Event Float) → List (Option (Val Float))) (labels : List (Val Float) → List (Event Float) → List (Bool × Quality))
    (marks : List (Val Float) → List (Event Float) → Nat → Marks) (mode : String) (f : Flags) (a : Ask Float) (ps : List (Post' Float × Extras Float × Bool × Quality))
    (count : ∀ p ∈ ps, ∀ n, p.2.1.followers = some n → -2 ^ 31 ≤ n ∧ n < 2 ^ 31) (once : (ps.map (·.1.tweet_id)).Nodup) (b : Built) (st : Val Float) (t : Past Float) :
    let at' := fun _ _ => site mode false
    let cs := ps.map fun p => whole p.1 p.2.1 p.2.2.1 p.2.2.2
    ∃ o R cs' t', Round (f64 pow) at' (answering topics labels) named marks (asking f a) f a cs (ps.map fun p => (p.1, p.2.1)) (RankerOutcome.defaults LocalValueProof.Witness.outside)
        b st t o R (copyOf cs o.scores) cs' t' ∧ cs'.map Cand.id = ps.map (·.1.tweet_id) ∧ cs'.map Cand.score = o.scores.map some :=
  copy_every_pool topics labels marks mode f a ps count once b st t

/-- **A round with a config that turns the order.** Post 1 is an ordinary post from out of network with the score 3.5, and post 2 is one of a followed author with 3.3. The ranker's
value model gives post 1 the score 2.625, because it is out of network. Each score reaches the post with the id of its row. In `o`, which is also what stays after a failed call, post 1 is first.
It is no repost, because `OONRetweetReplyFilter` drops a repost that is marked as out of network.
`checks/RankRoundTrip.py` has a run of the compiled programs with the same ids, authors, network marks and cached scores, and asks for these numbers. The rest of that input differs. -/
theorem config_example (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' t', Round (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking {} cachedRequest) {} cachedRequest poolCands poolPosts
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows cs' t' ∧ o.scores = [(f64 pow).lit 35 1, (f64 pow).lit 33 1] ∧ cs'.map Cand.id = [1, 2] ∧
      cs'.map Cand.score = [some 2.625, some ((f64 pow).lit 33 1)] ∧ cs'.map Cand.weighted = [some ((f64 pow).lit 35 1), some ((f64 pow).lit 33 1)] := value_example b st t
end

/-! ## 5. Small runs

`Case.run` runs the parsed stage in the loop. The posts have cached scores and the cold start is off. A result has: how the stage ended, the posts with score and weighted score,
the rows of the requests with id, id of the original and score, the rows of the replies with id and score, and the fallbacks that were recorded. In 5.1 the lists have no two posts
with one original, and no repost from out of network, so the two dedup filters of For You and its `OONRetweetReplyFilter` leave them as they are. That is read from the source and not proved. -/

open Examples
open OutcomeProof.Examples (seen)

/-- They are runs in the `World` of the theorems, as long as no text is edited. -/
theorem example_world (c : Case) : c.world {} = World fm c.at' LocalValueProof.Witness.outside named (fun _ _ _ => {}) := c.world_is

/-! ### 5.1 Lists that can get to this scorer -/

/-- **A single repost.** Post 2 repeats post 1. It is asked for, answered and merged as post 2. -/
theorem single_repost : { posts := [repost 2 1 3.5] : Case }.run =
    ⟨.returned, [seen 2 3.5 3.5], [(2, 1, some (3.5 : Float).toBits)], [(2, (3.5 : Float).toBits)], []⟩ := Examples.single_repost

/-- **A row with zero is not a missing row.** First a post alone whose score is zero: it has a row, and there is no fallback. Without that row the score is zero as well, and only the fallback
tells. Then two ordinary posts, and the service clears the score of the second: its row has 0.0, and that is its final score. Last the same service with a text that leaves out the last row: the
second post keeps its local score 2, and a fallback is recorded. The published text never leaves out a row here (`service_copies`), so both runs without a row need a changed text. -/
theorem zero_and_missing :
    { posts := [post 1 0] : Case }.run = ⟨.returned, [seen 1 0 0], [(1, 0, some (0 : Float).toBits)], [(1, (0 : Float).toBits)], []⟩ ∧
    { posts := [post 1 0] : Case }.run { answer := some Edited.dropLast } = ⟨.returned, [seen 1 0 0], [(1, 0, some (0 : Float).toBits)], [], ["missing_candidate"]⟩ ∧
    cleared.run = ⟨.returned, [seen 1 3.5 3.5, seen 2 0 2], [(1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits)],
      [(1, (3.5 : Float).toBits), (2, (0 : Float).toBits)], []⟩ ∧
    cleared.run { answer := some Edited.dropLast } = ⟨.returned, [seen 1 3.5 3.5, seen 2 2 2], [(1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits)],
      [(1, (3.5 : Float).toBits)], ["missing_candidate"]⟩ := ⟨zero_row, zero_dropped, cleared_row, drop_cleared⟩

/-- **Two posts with and without an answer**: the same scores, and one fallback. -/
theorem failed_call :
    two.run = ⟨.returned, [seen 1 3.5 3.5, seen 2 2 2], [(1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits)], [(1, (3.5 : Float).toBits), (2, (2 : Float).toBits)], []⟩ ∧
    { two with site := server (down := some (.str "down")) }.run =
      ⟨.returned, [seen 1 3.5 3.5, seen 2 2 2], [(1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits)], [], ["rpc_error"]⟩ := ⟨two_rows, Examples.failed_call⟩

/-- **xDS is down, and DNS answers.** `VMRankerEnableFallback` is on. The same request goes out twice, and no fallback of the scores is recorded. -/
theorem second_route : { two with xds := some (some (.str "down")) }.run =
    ⟨.returned, [seen 1 3.5 3.5, seen 2 2 2], [(1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits), (1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits)],
      [(1, (3.5 : Float).toBits), (2, (2 : Float).toBits)], []⟩ := Examples.second_route

/-- **A repost alone, with one text changed.** The service answers under the id of the original, or the home mixer asks under it. Either way no row has the id of the repost: it keeps its local
score, and only the fallback shows it. -/
theorem edited_lone :
    single.run { answer := some Edited.answerOriginal } = ⟨.returned, [seen 2 3.5 3.5], [(2, 1, some (3.5 : Float).toBits)], [(1, (3.5 : Float).toBits)], ["missing_candidate"]⟩ ∧
    single.run { ask := some Edited.askOriginal } = ⟨.returned, [seen 2 3.5 3.5], [(1, 1, some (3.5 : Float).toBits)], [(1, (3.5 : Float).toBits)], ["missing_candidate"]⟩ :=
  ⟨answer_original, ask_original.1⟩

/-! ### 5.2 Lists that For You does not send

`DropDuplicatesFilter` leaves one post with each id, and `RetweetDeduplicationFilter` one post with each original. Both run before the scorers. -/

/-- **Two posts with one id.** The first gets the score of the second, and the second counts as missing. So `there_and_back` needs different ids. -/
theorem repeated_id : { posts := [post 1 2, post 1 5] : Case }.run = ⟨.returned, [seen 1 5 2, seen 1 5 5],
    [(1, 0, some (2 : Float).toBits), (1, 0, some (5 : Float).toBits)], [(1, (2 : Float).toBits), (1, (5 : Float).toBits)], ["missing_candidate"]⟩ := twice

/-- **A post with 2 next to its repost with 3.5**, first with the published texts, where each keeps its own. Then four texts with one change each. The service answers under the id of the original:
the original gets 3.5. The home mixer asks under that id: the same. The home mixer sends the score from before this scorer, which is none: both posts end with zero, and no fallback is recorded.
The service leaves out the last row: a fallback. -/
theorem edited_pair :
    both.run = ⟨.returned, [seen 1 2 2, seen 2 3.5 3.5], [(1, 0, some (2 : Float).toBits), (2, 1, some (3.5 : Float).toBits)], [(1, (2 : Float).toBits), (2, (3.5 : Float).toBits)], []⟩ ∧
    both.run { answer := some Edited.answerOriginal } = ⟨.returned, [seen 1 3.5 2, seen 2 3.5 3.5], [(1, 0, some (2 : Float).toBits), (2, 1, some (3.5 : Float).toBits)],
      [(1, (2 : Float).toBits), (1, (3.5 : Float).toBits)], ["missing_candidate"]⟩ ∧
    both.run { ask := some Edited.askOriginal } = ⟨.returned, [seen 1 3.5 2, seen 2 3.5 3.5], [(1, 0, some (2 : Float).toBits), (1, 1, some (3.5 : Float).toBits)],
      [(1, (2 : Float).toBits), (1, (3.5 : Float).toBits)], ["missing_candidate"]⟩ ∧
    both.run { ask := some Edited.askStale } = ⟨.returned, [seen 1 0 2, seen 2 0 3.5], [(1, 0, none), (2, 1, none)], [(1, (0 : Float).toBits), (2, (0 : Float).toBits)], []⟩ ∧
    both.run { answer := some Edited.dropLast } = ⟨.returned, [seen 1 2 2, seen 2 3.5 3.5], [(1, 0, some (2 : Float).toBits), (2, 1, some (3.5 : Float).toBits)],
      [(1, (2 : Float).toBits)], ["missing_candidate"]⟩ := ⟨both_rows, answer_original_both, ask_original.2, ask_stale, drop_last⟩

end RankRoundTrip
