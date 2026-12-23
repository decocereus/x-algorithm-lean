import PushProof.Finished
import PushProof.Found
import PushProof.LostExample
import PushProof.Forged
import PushProof.Whole
import PushProof.Example
import PushProof.Controls

/-!
# Where a push item of For You comes from

A request can name a post from a notification. `PushToHomeSource` looks it up and gives a push item, `Item::PushToHome`. If the lookup finds nothing, the source gives nothing, and `PushToHomeDedupFilter`
takes out the ordinary copies of the post all the same (`OuterSources`). What was open is `BlenderSelector`, which comes after both. It builds a push item in `pin_push_to_home`. Could it put one into the
feed that no source gave?

**No.** Every push item in what the selector gives has the payload of a push item that came in. This follows from X's texts, for any request, any items and any setting. So a lookup that did not find the
post leaves no push item in the feed.

The values are those of the evaluator of `BlenderProof`. It does not stop at a forged push item, so the theorem is not true of every text: three changed texts break it (`false_when_made`).
-/
namespace PushOrigin
open BlenderProof (Texts Val Reads Selected runM result runSelector published)
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open StageProof (sourceCall Trace)
open OuterSource (Pushed Clients Kind Copy lookup withTexts pushedV)
open PushProof (Honest pushArgs Selects SelectorText)
open ForYou

variable {X : Type}

/-! ## 1. The selector -/

/-- **`BlenderSelector` makes no push item.** `v` is what `BlenderSelector::new().run(..)` gives, with the selected items and the others. Whatever stands inside an `Item::PushToHome` of it, at any depth, is
the payload of an `Item::PushToHome` that came in.

`Honest R` is what is assumed of the functions outside the text, such as `frames::plan` and `UserAdLoad::for_request`: they make no push item themselves. -/
theorem value_origin {R : Reads X} (H : Honest R) {n : Nat} {q : Query X} {cs : List (FeedItem X)} {v : Val X} (h : result (runM published R n q cs) = .ok v) {as : List (Val X)} (m : as ∈ pushArgs v) :
    ∃ x, as = [.load x] ∧ ∃ i ∈ cs, i.item = .other x ∧ R.kind x = "Item::PushToHome" := PushProof.value_origin H h m

/-- **Every push item of the feed came in as one.** -/
theorem push_came_in {R : Reads X} (H : Honest R) {n : Nat} {q : Query X} {cs : List (FeedItem X)} {r : Selected X} (h : runSelector published R n q cs = .ok r)
    {i : FeedItem X} (m : i ∈ r.items) {x : X} (hx : i.item = .other x) (hk : R.kind x = "Item::PushToHome") : ∃ j ∈ cs, j.item = .other x := PushProof.push_came_in H h m hx hk

/-- **None in, none out.** -/
theorem no_push_made {R : Reads X} (H : Honest R) {n : Nat} {q : Query X} {cs : List (FeedItem X)} {r : Selected X} (h : runSelector published R n q cs = .ok r)
    (none_ : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ≠ "Item::PushToHome") : ∀ i ∈ r.items, ∀ x, i.item = .other x → R.kind x ≠ "Item::PushToHome" := PushProof.no_push_made H h none_

/-- **A timeline with ads only has no push item, also when one came in.** `yes` says that `query.is_ads_only_timeline()` is true. -/
theorem ads_only {R : Reads X} (H : Honest R) {n : Nat} {q : Query X} (yes : R.method "is_ads_only_timeline" (.query q) [] = .bool true) {cs : List (FeedItem X)} :
    (∀ v, result (runM published R n q cs) = .ok v → pushArgs v = []) ∧
    ∀ r, runSelector published R n q cs = .ok r → ∀ i ∈ r.items, ∀ x, i.item = .other x → R.kind x ≠ "Item::PushToHome" :=
  ⟨fun _ => PushProof.value_ads_only H yes, fun _ => PushProof.no_push_in_ads_only H yes⟩

/-! ## 2. The request -/

section
variable {D : OuterSource.Reads X} {kind : X → String} {s : Live X} {h : History X Built} {R : OuterFilter.Reads X} {q : Query X} {t : Trace (Query X) (FeedItem X) Built}
  {r : Delivery.Result (Query X) (FeedItem X)}

/-- **Every push item of a finished answer of For You is the one that `PushToHomeSource` gave**, for the post that the request names. The sources, the three filters and the selector are their texts.

`Selects published kind s` says that when the selector came back, X's text gave a value that has each push item of the answer. It says nothing of other items. `named` and `carousel` say that nothing else
is written as a push item, as the variants of `Item` do in Rust. They do not say that a push item of the source is one by `kind`. `composed` has a world in which it is. -/
theorem push_from_source (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : OuterSource.FromText Kind.text D s) (S : Selects published kind s)
    (named : ∀ tag v, kind (D.hold tag v) = "Item::PushToHome" → tag = "Item::PushToHome") (carousel : ∀ v, kind (s.carousel v) ≠ "Item::PushToHome") (did : s.ForYouDid h q t r) :
    ∃ rs, let ks := forYou.sources.filter ((s.outer h).on · r.query)
      WiringProof.Within [] t ((s.outerRun h).fetches.join (ks.map (sourceCall r.query))) rs ∧
      ∀ x ∈ r.selected, ∀ z, x.item = .other z → kind z = "Item::PushToHome" → ∃ (i : Nat) (k : Built) (p : Pushed), ks[i]? = some k ∧ k.type = "PushToHomeSource" ∧
        rs[i]? = some (some [D.feed { piece := .push p }]) ∧ r.query.pushToHomePostId = some p.post ∧ x.item = D.inner (.push p) := PushProof.push_from_source d T F S named carousel did

/-- **If the source gave no push item, there is none in the answer**, whether the lookup found nothing or failed, or the source is off. -/
theorem no_push_given (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : OuterSource.FromText Kind.text D s) (S : Selects published kind s)
    (named : ∀ tag v, kind (D.hold tag v) = "Item::PushToHome" → tag = "Item::PushToHome") (carousel : ∀ v, kind (s.carousel v) ≠ "Item::PushToHome") (did : s.ForYouDid h q t r)
    (none_ : ∀ rs, let ks := forYou.sources.filter ((s.outer h).on · r.query)
      WiringProof.Within [] t ((s.outerRun h).fetches.join (ks.map (sourceCall r.query))) rs →
      ∀ (i : Nat) (k : Built), ks[i]? = some k → k.type = "PushToHomeSource" → ∀ p, rs[i]? ≠ some (some [D.feed { piece := .push p }])) :
    ∀ x ∈ r.selected, ∀ z, x.item = .other z → kind z ≠ "Item::PushToHome" := PushProof.no_push_given d T F S named carousel did none_

/-- **A request that names no post gets no push item.** -/
theorem no_push_asked (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : OuterSource.FromText Kind.text D s) (S : Selects published kind s)
    (named : ∀ tag v, kind (D.hold tag v) = "Item::PushToHome" → tag = "Item::PushToHome") (carousel : ∀ v, kind (s.carousel v) ≠ "Item::PushToHome") (did : s.ForYouDid h q t r)
    (off : r.query.pushToHomePostId = none) : ∀ x ∈ r.selected, ∀ z, x.item = .other z → kind z ≠ "Item::PushToHome" := PushProof.no_push_asked d T F S named carousel did off

/-- **A lookup that does not find the pushed post leaves no push item, no ordinary copy and no plain repost of it.** This is `OuterSources.lost`. That one assumes that the selector gives only payloads that
it got. This one has X's text in place of that.

`known` says that a push item of the source counts as one. The post can still be in the feed in another item (`still_there`). -/
theorem lost {C : History X Built → Trace (Query X) (FeedItem X) Built → Clients} {b : Bool} (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves)
    (enable : ∀ k : Built, k.type = "PushToHomeSource" → ∀ q, OuterFilter.runEnable R Activation.Src.PushToHomeSource q = .gives ((s.outer h).on k q))
    (S : SelectorText kind s) (named : ∀ tag v, kind (D.hold tag v) = "Item::PushToHome" → tag = "Item::PushToHome") (known : ∀ p, kind (D.hold "Item::PushToHome" (pushedV p)) = "Item::PushToHome")
    (carousel : ∀ v, kind (s.carousel v) ≠ "Item::PushToHome") (did : (withTexts Kind.text D C b s).ForYouDid h q t r) {id : Nat} (pushed : r.query.pushToHomePostId = some id)
    (gone : ∀ h' m c, (C h h').core [id] = .gave m → lookup id m ≠ some (.ok (some c))) :
    ∀ x ∈ r.selected, ¬ Copy id x ∧ ¬ D.IsPush x ∧ ∀ z, x.item = .other z → kind z ≠ "Item::PushToHome" := fun x mx =>
  let ⟨a, b⟩ := PushProof.lost d T enable S named carousel did pushed gone x mx
  ⟨a, fun ⟨p, e⟩ => b _ e (known p), b⟩
end

open OuterComposition (World Agrees assembled) in
/-- **From the answer back to the lookup, in one world.** `assembled W C n s` is any server with X's texts of the seven sources, the filters and the selector, and with the clients `C`. All of them read an
item alike, by `World`. So the source's push item is a push item here, and nothing has to be said of `kind` but for the carousel, which is no item of these sources.

1. **Behind each push item of the answer is a lookup of this request that found the post.** The item has the ID that the request names, and the author, the parent and the conversation of that very answer.
2. **If no lookup of the post finds it**, the answer has no push item, no ordinary copy and no plain repost of it. -/
theorem composed {D : OuterSource.Reads X} {W : History X Built → World D} {C : History X Built → Trace (Query X) (FeedItem X) Built → Clients} {n : Nat} {s : Live X} {h : History X Built} {q : Query X}
    {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (d : s.Sound) (A : ∀ h, Agrees (W h).filters (s.outer h)) (H : Honest (W h).blender)
    (carousel : ∀ v, (W h).blender.kind (s.carousel v) ≠ "Item::PushToHome") (did : (assembled W C n s).ForYouDid h q t r) :
    (∀ x ∈ r.selected, ∀ z, x.item = .other z → (W h).blender.kind z = "Item::PushToHome" → ∃ h' id m c fs, r.query.pushToHomePostId = some id ∧ (C h h').core [id] = .gave m ∧
      lookup id m = some (.ok (some c)) ∧ fs.length ≤ 3 ∧ x.item = D.inner (.push ⟨id, c.author, c.replyTo.getD 0, c.conversation.getD 0, fs⟩)) ∧
    ∀ id, r.query.pushToHomePostId = some id → (∀ h' m c, (C h h').core [id] = .gave m → lookup id m ≠ some (.ok (some c))) →
      ∀ x ∈ r.selected, ¬ Copy id x ∧ ¬ D.IsPush x ∧ ∀ z, x.item = .other z → (W h).blender.kind z ≠ "Item::PushToHome" :=
  ⟨PushProof.composed_lookup d A H carousel did, fun _ on gone => PushProof.composed_lost d A H carousel did on gone⟩

/-- **Any server can have the text as its selector**, and then meets both premises on it. -/
theorem text_fits {kind : X → String} {B : History X Built → Trace (Query X) (FeedItem X) Built → Reads X} (H : ∀ h h', Honest (B h h')) (K : ∀ h h', (B h h').kind = kind) {n : Nat} {s : Live X} :
    SelectorText kind (BlenderProof.withBlender B n s) ∧ Selects published kind (BlenderProof.withBlender B n s) :=
  ⟨PushProof.blender_text H K, (PushProof.blender_text H K).selects⟩

/-! ## 3. Runs that the kernel does -/

open BlenderProof.Small (other) in
/-- **With each ads blender**: none in, none out, and one in, the same one out. For ads only there is none in both cases. Of two, the last stays. All these runs end. -/
theorem settings : (∀ b ∈ PushProof.Example.blenders, PushProof.Example.pushes published { blender := b } PushProof.Example.bare = some []) ∧
    (∀ b ∈ PushProof.Example.blenders, PushProof.Example.pushes published { blender := b } (PushProof.Example.bare ++ [other "PushToHome" 3]) = some [("PushToHome", 3)]) ∧
    PushProof.Example.pushes published { adsOnly := true } PushProof.Example.bare = some [] ∧
    PushProof.Example.pushes published { adsOnly := true } (PushProof.Example.bare ++ [other "PushToHome" 3]) = some [] ∧
    PushProof.Example.pushes published {} (other "PushToHome" 3 :: PushProof.Example.bare ++ [other "PushToHome" 4]) = some [("PushToHome", 4)] :=
  ⟨PushProof.Example.none_made.1, PushProof.Example.one_kept.1, PushProof.Example.none_made.2, PushProof.Example.one_kept.2, PushProof.Example.last_kept⟩

/-- **Three finished requests for the pushed post 6.** All sources, filters and the selector run X's texts, and the servers meet every premise. If the lookup finds the post, there is one push item. If it finds
nothing or fails, post 6 is there neither as a post nor as a push item, though Phoenix gave it. -/
theorem finished :
    (∃ t r, (PushProof.Example.server published .found).ForYouDid [] (OuterSource.Example.asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧
      r.selected.map OuterSource.Example.shown = PushProof.Example.with6) ∧
    (∃ t r, (PushProof.Example.server published .missing).ForYouDid [] (OuterSource.Example.asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧
      r.selected.map OuterSource.Example.shown = PushProof.Example.without6) ∧
    ∃ t r, (PushProof.Example.texts .failed).ForYouDid [] (OuterSource.Example.asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧
      r.selected.map OuterSource.Example.shown = PushProof.Example.without6 :=
  ⟨PushProof.Example.finished PushProof.Example.found, PushProof.Example.finished PushProof.Example.missing, PushProof.Example.lost_finished⟩

open OuterComposition.Example in
/-- **The server of `OuterCompositionProof.Example` meets every premise of `composed`**, for each case, and a request to it for the pushed post 6 finishes with a push item. -/
theorem composed_finished : (∀ c, (SharedTimeline.liveLinked U (base c)).Sound ∧ (∀ _ : History Z Built, OuterComposition.Agrees (world c).filters (outer c)) ∧ Honest (world c).blender ∧
      ∀ v, (world c).blender.kind ((SharedTimeline.liveLinked U (base c)).carousel v) ≠ "Item::PushToHome") ∧
    ∃ t r, (OuterComposition.assembled (fun _ => world {}) (fun _ _ => clients {}) 1000 (SharedTimeline.liveLinked U (base {}))).ForYouDid [] (asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧
      r.selected.map shown = [("Item::PushToHome", 6), ("Item::Prompt", 0), ("Item::Post", 1), ("Item::Ad", 100), ("Item::Post", 2), ("Item::Post", 3), ("Item::Post", 4), ("Item::Post", 5), ("Item::Post", 7)] :=
  ⟨fun c => ⟨(base_sound c).1, fun _ => agrees c, PushProof.Whole.honest c, PushProof.Whole.carousel c⟩, PushProof.Whole.finished PushProof.Whole.found⟩

/-- **What stays of a lost post**: an answer to it, a post that quotes its author, an ad for it and a carousel. The filter and the selector are X's texts. -/
theorem still_there : PushProof.Example.remains = some ([(0, "post", 8), (1, "ad", 6), (2, "post", 9), (3, "post", 1), (4, "post", 2), (6, "?", 0), (5, "post", 3)],
    [(8, [6], 0), (9, [], 12), (1, [], 0), (2, [], 0), (3, [], 0)]) := PushProof.Example.still_there

/-! ## 4. Other texts -/

open PushProof.Changed BlenderProof.Changed in
/-- **`value_origin` is false for three changed texts**, which make a push item from a survey, from nothing and from an ad. -/
theorem false_when_made : ¬ Origin (with_ "insert_feed_survey" surveyPushed) ∧ ¬ Origin (with_ "pin_push_to_home" pinAlways) ∧ ¬ Origin (with_ "select_ads_only" adPushed) ∧ Origin published :=
  ⟨PushProof.Changed.false_when_made.1, PushProof.Changed.false_when_made.2.1, PushProof.Changed.false_when_made.2.2, published_origin⟩

open PushProof.Changed BlenderProof.Changed in
/-- **And `push_from_source` is false with such a text.** This server meets every premise but that its selector is X's. The lookup finds nothing, and the feed has a push item for post 6. -/
theorem forged_push : let T := with_ "pin_push_to_home" pinAlways; let s := PushProof.Example.server T .missing
    (s.Sound ∧ (∀ h, OuterFilter.FromText (OuterFilter.Example.reads false) (s.outer h).on (s.outerRun h).leaves) ∧ OuterSource.FromText Kind.text OuterSource.Example.forms s ∧
      Selects T PushProof.Example.kind s) ∧
    ∃ t r, s.ForYouDid [] (OuterSource.Example.asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧ r.selected.map OuterSource.Example.shown = PushProof.Example.with6 := PushProof.Example.forged_push

open PushProof.Changed BlenderProof.Changed BlenderProof.Small in
/-- **What `value_origin` does not say**: a text that loses the push item, or puts it in twice, meets it too. -/
theorem unnoticed : PushProof.Example.pushes (with_ "pin_push_to_home" pinNothing) {} (PushProof.Example.bare ++ [other "PushToHome" 3]) = some [] ∧
    PushProof.Example.pushes (with_ "pin_push_to_home" pinTwice) {} (PushProof.Example.bare ++ [other "PushToHome" 3]) = some [("PushToHome", 3), ("PushToHome", 3)] := PushProof.Changed.unnoticed

end PushOrigin
