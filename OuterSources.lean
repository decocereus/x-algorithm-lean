import OuterSourceProof.Path
import OuterSourceProof.Edited
import OuterSourceProof.Controls
import OuterSourceProof.Selector
import OuterSourceProof.Refused

/-!
# The seven other sources of For You

`ForYouCandidatePipeline` has eight sources. `ForYouPath.lean` follows the first, `ScoredPostsSource`. This file is about the rest: `AdsSource`, `WhoToFollowSource`, `PromptsSource`,
`PushToHomeSource`, `JetfuelFrameSource`, `JetfuelDirectFrameSource` and `FeedSurveySource`. `SharedTimeline.Passes.others` and `NetworkProof.Passes.own` assume that none of them gives an
ordinary post. Here that is proved from the text of each source and of the helpers in the same files, for every query and for every answer of the clients.

1. `source_run`: what each text gives. A client may answer, fail, panic or never come back.
2. `no_post`, `one_kind`: no text gives an `Item::Post`. Each has its own kind of item.
3. `others`, `answers`, `own`: the three assumptions of the earlier files. `others` is for wired components, since `Passes.others` as it stands asks about all components and is false for
   some servers with these very texts (`unwired`). `from_request` has the conclusion of `SharedTimeline.from_request` without either assumption. `after_texts` gives the rest of `Passes` from
   the texts of the filters and of the selector.
4. `pushed_request`: a request that names a pushed post. If its lookup gives nothing, no source of the seven puts another item in its place, and the filter still removes every ordinary copy and
   plain repost. `lost` adds that no push item is there either, for a selector that makes no items. `unanswered` is about a lookup that panics or never ends.
5. `met`, `failed_push`, `finished_run`: a made-up server that meets every assumption, and its requests. `forged_push` and `still_there` show what 4 does not say.

The evaluator of `OuterSourceProof/Eval.lean` is a model of a part of Rust. `checks/OuterSources.py` compares it with compiled Rust. `notes/OuterSources.md` lists what is assumed.
-/
namespace OuterSources
open OuterSource
open ServerProof (FeedItem Query History)
open WiringProof PathProof
open StageProof (sourceCall Trace)
open ForYou

/-! ## 1. The texts -/

/-- **`Source::run` around the text of each source gives what the model says**, for all clients and all queries. -/
theorem source_run (k : Kind) (C : Clients) (a : Asked) : around C a k.text PathProof.Src.sourceRun = (k.reply C a).done itemsV := run_text k C a

/-- They are the sources of the constructor after the first, in this order. -/
theorem seven : forYou.sources.tail.map (fun k => kindOf k.type) = [some .ads, some .who, some .prompts, some .push, some .strato, some .direct, some .survey] := outer_sources

/-- **A source panics or hangs only if one of its clients does.** -/
theorem comes_back {C : Clients} (r : C.Returns) (k : Kind) (a : Asked) : ∃ x, k.reply C a = .gave x := OuterSource.comes_back r k a

/-! ## 2. The items -/

/-- **No text gives an `Item::Post`.** -/
theorem no_post (k : Kind) (C : Clients) (a : Asked) {vs : List Val} (e : around C a k.text PathProof.Src.sourceRun = .gave (.ok (.list vs))) :
    ∀ v ∈ vs, ∀ position payload, v ≠ .struct "FeedItem" [("position", position), ("item", .some (.app "Item::Post" payload))] := by
  rw [run_text] at e
  cases r : k.reply C a with
  | gave r' =>
    rw [r] at e
    cases r' with
    | error => cases e
    | ok l =>
      injection e with e
      injection e with e
      injection e with e
      subst e
      intro v mv position payload e
      obtain ⟨⟨_, m⟩, -, rfl⟩ := List.mem_map.1 mv
      cases m <;> simp [madeV, pieceV] at e
  | _ => rw [r] at e; cases e

/-- **Each source has its own kind of item.** -/
theorem one_kind (k : Kind) {C : Clients} {a : Asked} {l : List Made} (e : k.reply C a = .gave (.ok l)) : ∀ m ∈ l, k.makes m.piece := makes k e

/-! ## 3. The assumptions of the earlier files -/

variable {X : Type} {D : Reads X}

/-- **`SharedTimeline.Passes.others`, for the components that For You lists.** Nothing in the statement is about the clients, so it holds whatever they answer. If a source panics or hangs, the join
gives no `rs`. -/
theorem others {s : Live X} (F : FromText Kind.text D s) (h : History X Built) (ks : List Built) (wired : ∀ k ∈ ks, k ∈ forYou.sources) (q : Query X) (h' : Trace (Query X) (FeedItem X) Built)
    (rs : List (Option (List (FeedItem X)))) (ran : Trace (Query X) (FeedItem X) Built) (e : (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran) :
    ∀ (i : Nat) k items, ks[i]? = some k → k ≠ scoredPosts → rs[i]? = some (some items) → ∀ x ∈ items, ∀ p, x.item ≠ .post p := F.others h ks wired q h' rs ran e

/-- **`SharedTimeline.Passes.answers`**, from `Live.Sound`. -/
theorem answers {s : Live X} (d : s.Sound) (h : History X Built) (ks : List Built) (q : Query X) (h' : Trace (Query X) (FeedItem X) Built) (rs : List (Option (List (FeedItem X))))
    (ran : Trace (Query X) (FeedItem X) Built) (e : (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran) : rs.length = ks.length := answers_of d.join h ks q h' rs ran e

/-- **`SharedTimeline.Passes` for the same server**, seen with a join that refuses components that are not listed. `only_server` says that it answers every request alike. -/
theorem passes {s : Live X} (d : s.Sound) (F : FromText Kind.text D s) (A : After s) : SharedTimeline.Passes (onlyWired s) ∧ (onlyWired s).server = s.server :=
  ⟨only_passes F A, only_server d.outerSorts⟩

/-- **`NetworkProof.Passes.own`**, for components that answer from their texts. That one is about wired sources as it stands. -/
theorem own {s : Site X} (F : ∀ h, ∀ k ∈ forYou.sources, ∀ d, kindOf k.type = some d → ∀ q, ∃ C h' t, D.runOf C d.text q h' = .ok ((s.outer h).source k q) t) :
    ∀ h, ∀ k ∈ forYou.sources.tail, ∀ q cs, (s.outer h).source k q = some cs → ∀ i ∈ cs, ∀ p, ¬ NetworkProof.IsPost i p := OuterSource.own F

section
open ServerProof (V statusV tweets)
open HandlerProof
open OutputProof (askedOf)
open OutputProof.Linked (Held Rest settled)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked Sourced Encoded Laid)
variable {A : Type}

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
      (O.Works (askedOf S q) items ∨ O.checks = true ∧ (∀ x ∈ items, x.kind.Wide) ∧ items.length < 2 ^ 63 → Laid U S O q f T) :=
  OuterSource.from_request U K s d J z F P e urt n meta_ p os done
end

/-- **`After` from texts.** `BlenderProof.FromText` says that the selector gives the items that the text of `BlenderSelector` gives. So `from_request` can do without any assumption on a source, a
filter or the selector of For You but its text. -/
theorem after_texts {s : Live X} {R : History X Built → OuterFilter.Reads X} (T : ∀ h, OuterFilter.FromText (R h) (s.outer h).on (s.outerRun h).leaves) (S : BlenderProof.FromText s) : After s :=
  OuterSource.after_texts T S

/-- **All these texts fit into one server**, whatever else it does, if it is sound and its filters are the texts. -/
theorem every_text {s : Live X} (d : s.Sound) {R : History X Built → OuterFilter.Reads X} (T : ∀ h, OuterFilter.FromText (R h) (s.outer h).on (s.outerRun h).leaves) (D : Reads X)
    (C : History X Built → Trace (Query X) (FeedItem X) Built → Clients) (b : Bool) (B : History X Built → Trace (Query X) (FeedItem X) Built → BlenderProof.Reads X) (n : Nat) :
    let s' := withTexts Kind.text D C b (BlenderProof.withBlender B n s)
    s'.Sound ∧ FromText Kind.text D s' ∧ (∀ h, OuterFilter.FromText (R h) (s'.outer h).on (s'.outerRun h).leaves) ∧ BlenderProof.FromText s' ∧ After s' := OuterSource.every_text d T D C b B n

/-- **`Passes.others` as it stands is false for some servers with these very texts.** This one is sound and all its sources are X's texts. The assumption also asks about components that For You does
not list, and this server has one that would give a post. -/
theorem unwired : ∃ s : Live SharedTimeline.Example.Z, s.Sound ∧ (∃ D, FromText Kind.text D s) ∧ ¬ SharedTimeline.Passes s :=
  ⟨Example.server .missing, (Example.met .missing).1, ⟨_, (Example.met .missing).2.1⟩, Example.unwired .missing⟩

/-! ## 4. The pushed post -/

/-- **A request with a pushed post**, for any clients and any other components. If it finished:

1. the push source was on. Its answer in the join is one item with the pushed ID, or its lookup found nothing and the answer is empty or an error;
2. no other one of the seven sources gave a push item;
3. **each ordinary copy and each plain repost that a source gave was filtered out, in all of these cases**;
4. none is among the selected posts. This needs that the selector makes no posts.

`pushed` is about the query after it was hydrated. **Nothing here excludes a push item that the selector makes** (`forged_push`). For that see `push_items` and `lost`. The ID may be 0 here, and then
the filter takes out every post that is no repost (`OuterFilter.zero_id`). The server never asks for 0. -/
theorem pushed_request {s : Live X} {h : History X Built} {R : OuterFilter.Reads X} (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : FromText Kind.text D s)
    (enable : ∀ k : Built, k.type = "PushToHomeSource" → ∀ q, OuterFilter.runEnable R Activation.Src.PushToHomeSource q = .gives ((s.outer h).on k q))
    (selector : ∀ q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t → ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p)
    {q : Query X} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : s.ForYouDid h q t r) {id : Nat} (pushed : r.query.pushToHomePostId = some id) :
    ∃ rs, let ks := forYou.sources.filter ((s.outer h).on · r.query)
      WiringProof.Within [] t ((s.outerRun h).fetches.join (ks.map (sourceCall r.query))) rs ∧
      (∃ (i : Nat) (k : Built) (o : Option (List (FeedItem X))) (C : Clients), ks[i]? = some k ∧ k.type = "PushToHomeSource" ∧ rs[i]? = some o ∧
        ((∃ p, p.post = id ∧ o = some [D.feed { piece := .push p }] ∧ ∃ m c, C.core [id] = .gave m ∧ lookup id m = some (.ok (some c))) ∨
          ((o = none ∨ o = some []) ∧ ∃ m, C.core [id] = .gave m ∧ ∀ c, lookup id m ≠ some (.ok (some c))))) ∧
      (∀ (i : Nat) (k : Built) (items : List (FeedItem X)), ks[i]? = some k → k ≠ scoredPosts → k.type ≠ "PushToHomeSource" → rs[i]? = some (some items) →
        ∀ x ∈ items, ∃ m, x = D.feed m ∧ ∀ p, m.piece ≠ .push p) ∧
      (∀ y ∈ rs.flatMap (·.getD []), Copy id y → y ∈ r.filtered) ∧
      ∀ x ∈ r.selected, ¬ Copy id x :=
  OuterSource.pushed_request T F enable selector did pushed

/-- **The answer of the push source says how the lookup went**, for any clients that explain it: one item if the post was there, no items if the service did not have it or left it out, an error if
the lookup of this post failed. A lookup that panics or never ends gives no answer. -/
theorem push_decides {C : Clients} {q : Query X} {id : Nat} (on : q.pushToHomePostId = some id) {h t : Trace (Query X) (FeedItem X) Built} {o : Option (List (FeedItem X))}
    (e : D.runOf C Kind.push.text q h = .ok o t) : ∃ m, C.core [id] = .gave m ∧
      ((∃ p, p.post = id ∧ o = some [D.feed { piece := .push p }]) ↔ ∃ c, lookup id m = some (.ok (some c))) ∧
      (o = some [] ↔ lookup id m = some (.ok none) ∨ lookup id m = none) ∧
      (o = none ↔ ∃ v, lookup id m = some (.error v)) := OuterSource.push_decides on e

/-- **Every push item of a finished request is the one that the push source gave**, for the post that the request names. Here the selector may give only payloads that it got. `tells` and `carousel`
say that the server writes no other item as it writes a push item, as Rust's variants are apart. -/
theorem push_items {s : Live X} (d : s.Sound) {h : History X Built} {R : OuterFilter.Reads X} (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : FromText Kind.text D s)
    (tells : D.Tells) (carousel : ∀ v p, s.carousel v ≠ D.hold "Item::PushToHome" (pushedV p))
    (selector : ∀ q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t → ∀ x ∈ r.1, ∃ y ∈ cs, y.item = x.item)
    {q : Query X} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : s.ForYouDid h q t r) :
    ∃ rs, let ks := forYou.sources.filter ((s.outer h).on · r.query)
      WiringProof.Within [] t ((s.outerRun h).fetches.join (ks.map (sourceCall r.query))) rs ∧
      ∀ x ∈ r.selected, D.IsPush x → ∃ (i : Nat) (k : Built) (p : Pushed), ks[i]? = some k ∧ k.type = "PushToHomeSource" ∧ rs[i]? = some (some [D.feed { piece := .push p }]) ∧
        r.query.pushToHomePostId = some p.post ∧ x.item = D.inner (.push p) := OuterSource.push_items d T F tells carousel selector did

section
variable {C : History X Built → Trace (Query X) (FeedItem X) Built → Clients} {b : Bool} {s : Live X} {h : History X Built} {q : Query X} {t : Trace (Query X) (FeedItem X) Built}
  {r : Delivery.Result (Query X) (FeedItem X)}

/-- **A lookup that does not find the post takes it out of the answer** as a push item, as an ordinary post and as a plain repost. This is for a server that runs the seven texts with the clients
`C`, and `gone` is about their answers. The selector may give only payloads that it got. -/
theorem lost {R : OuterFilter.Reads X} (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves)
    (enable : ∀ k : Built, k.type = "PushToHomeSource" → ∀ q, OuterFilter.runEnable R Activation.Src.PushToHomeSource q = .gives ((s.outer h).on k q))
    (tells : D.Tells) (carousel : ∀ v p, s.carousel v ≠ D.hold "Item::PushToHome" (pushedV p))
    (selector : ∀ q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t → ∀ x ∈ r.1, ∃ y ∈ cs, y.item = x.item)
    (did : (withTexts Kind.text D C b s).ForYouDid h q t r) {id : Nat} (pushed : r.query.pushToHomePostId = some id)
    (gone : ∀ h' m c, (C h h').core [id] = .gave m → lookup id m ≠ some (.ok (some c))) :
    ∀ x ∈ r.selected, ¬ Copy id x ∧ ¬ D.IsPush x := OuterSource.lost d T enable tells carousel selector did pushed gone

/-- **A finished request had an answer from each of the seven sources that is on.** So if the clients of one panic or never come back, For You gives no answer to the request, also for the other
sources. -/
theorem unanswered {k : Built} {kind : Kind} (wired : k ∈ forYou.sources) (type : kindOf k.type = some kind) (did : (withTexts Kind.text D C b s).ForYouDid h q t r)
    (on : (s.outer h).on k r.query = true) : ∃ h' x, kind.reply (C h h') (D.asked r.query) = .gave x := OuterSource.unanswered wired type did on
end

/-- **The first two filters keep all else that is no ad**: an answer to the pushed post, also with that post among its ancestors, a quote of it, and a carousel. -/
theorem early_stays (R : OuterFilter.Reads X) (q : Query X) {id : Nat} (on : q.pushToHomePostId = some id) {cs : List (FeedItem X)} {y : FeedItem X} (m : y ∈ cs) (no : ¬ Copy id y)
    (ad : OuterFilter.adOf R y = none) : y ∈ (OuterFilter.early R q cs).1 := OuterSource.early_stays R q on m no ad

/-! ## 5. One server -/

/-- **Every assumption above holds for a server**, whatever the lookup of the pushed post gives. Its clients and its other components are made up. -/
theorem met (look : Example.Look) : (Example.server look).Sound ∧ FromText Kind.text Example.forms (Example.server look) ∧ After (Example.server look) ∧
    (∀ h, OuterFilter.FromText (OuterFilter.Example.reads false) ((Example.server look).outer h).on ((Example.server look).outerRun h).leaves) ∧ SharedTimeline.Passes (onlyWired (Example.server look)) :=
  Example.met look

/-- **All seven answer.** Two ads, one module, one prompt, the pushed post, one frame, a fetch that fails, and the survey at 12. -/
theorem all_seven : Example.ends .found (some 6) = .gave [some [(0, "ad", 100), (0, "ad", 101)], some [(0, "Item::WhoToFollow", 0)], some [(0, "Item::Prompt", 0)], some [(0, "Item::PushToHome", 6)],
    some [(0, "frame scores", 80)], none, some [(12, "Item::FeedSurvey", 0)]] := Example.all_seven

/-- **A failed push still removes the copies.** The first two filters on four posts and what the seven sources give. Post 6 is pushed and post 7 is a plain repost of it. If the lookup finds post 6,
one push item has it. If the lookup finds nothing or fails, the filter removes the same two posts and no push item is there. Without a pushed ID nothing is removed. -/
theorem failed_push : (Example.filtered .found (some 6)).map (·.2) = some [(0, "post", 6), (0, "post", 7)] ∧ (Example.filtered .missing (some 6)).map (·.2) = some [(0, "post", 6), (0, "post", 7)] ∧
    (Example.filtered .failed (some 6)) = Example.filtered .missing (some 6) ∧ (Example.filtered .missing none).map (·.2) = some [] := by
  refine ⟨?_, ?_, Example.no_copy.2.2, Example.not_pushed⟩
  · rw [Example.one_copy]; rfl
  · rw [Example.no_copy.1]; rfl

/-- **A finished run of For You with a pushed post that is gone**, as `pushed_request` assumes one. The runner's text runs all stages. -/
theorem finished_run : ∃ t r, (Example.server .missing).ForYouDid [] (Example.asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧ r.selected.map OuterSource.Example.shown = Example.without6 ∧ r.filtered.map OuterSource.Example.shown = [(0, "post", 6)] :=
  Example.finished

/-- **`lost` and `unanswered` for this server.** If the lookup does not find the post, a finished request that names one has it as no push item, no ordinary post and no plain repost. If the lookup
panics or never ends, no request that names a post finishes. -/
theorem lost_here {look : Example.Look} {h : History SharedTimeline.Example.Z Built} {q : Query SharedTimeline.Example.Z} {t : Trace (Query SharedTimeline.Example.Z) (FeedItem SharedTimeline.Example.Z) Built}
    {r : Delivery.Result (Query SharedTimeline.Example.Z) (FeedItem SharedTimeline.Example.Z)} (did : (Example.server look).ForYouDid h q t r) :
    (look ≠ .found → ∀ id, r.query.pushToHomePostId = some id → ∀ x ∈ r.selected, ¬ Copy id x ∧ ¬ Example.forms.IsPush x) ∧ (look = .panics ∨ look = .never → r.query.pushToHomePostId = none) :=
  ⟨fun no _ on => Example.lost_here no did on, fun bad => Example.no_answer bad did⟩

/-- **`pushed_request` does not exclude a push item.** This server meets all its premises. The lookup finds nothing, and the selector, which makes no post, puts a push item for post 6 in front. X's
selector is another one. -/
theorem forged_push : (∀ h, OuterFilter.FromText (OuterFilter.Example.reads false) (Example.forger.outer h).on (Example.forger.outerRun h).leaves) ∧ FromText Kind.text Example.forms Example.forger ∧
    After Example.forger ∧ ∃ t r, Example.forger.ForYouDid [] (Example.asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧ (∀ x ∈ r.selected, ¬ Copy 6 x) ∧
      r.selected.map OuterSource.Example.shown = (0, "Item::PushToHome", 6) :: Example.without6 := Example.forged_push

/-- **A lost post can still be there in another item.** Of five items the filters take out post 6 and its plain repost. They leave post 8, an answer to post 6 that has it as its ancestor, an ad for
post 6, and a carousel. -/
theorem still_there : let e := OuterFilter.early (OuterFilter.Example.reads false) (Example.asked (some 6)) Example.around6
    e.1.map OuterSource.Example.shown = [(0, "post", 8), (0, "ad", 6), (0, "?", 0)] ∧ e.2.map OuterSource.Example.shown = [(0, "post", 6), (0, "post", 7)] ∧
    (e.1.filterMap OuterFilter.postOf).map (·.ancestors) = [[6]] := Example.still_there

/-- **With another text it is false.** A push source that gives an ordinary post when the lookup finds nothing breaks `Passes`. The feed would not change, as the filter removes that post too. -/
theorem edited : ¬ SharedTimeline.Passes (onlyWired (Example.server .missing (Edited.but .push Edited.pushSource))) ∧
    (Example.filtered .missing (some 6) (Edited.but .push Edited.pushSource)).map (·.1) = (Example.filtered .missing (some 6)).map (·.1) := ⟨Edited.breaks, Edited.fallback_filtered.1⟩

end OuterSources
