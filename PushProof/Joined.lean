import PushProof.Server
import OuterCompositionProof.Conditions

/-!
The same in the one outside world of `OuterComposition`, where the sources, the filters and the selector read an item alike.

`push_from_source` takes `kind` as given, and only says that nothing else is called a push item. A `kind` that calls nothing a push item would meet it, and then the theorem would say nothing. A
`World` calls what the source writes a push item (`World.named`), so that cannot happen here.
-/
namespace PushProof
open BlenderProof (published)
open ServerProof (FeedItem Query History)
open WiringProof PathProof
open StageProof (sourceCall Trace)
open OuterSource (Pushed Clients Kind Copy lookup withTexts pushedV)
open OuterComposition (FromTexts Agrees assembled withFilters assembled_meets)
open ForYou

variable {X : Type} {D : OuterSource.Reads X} {W : History X Built → OuterComposition.World D} {s : Live X} {h : History X Built} {q : Query X} {t : Trace (Query X) (FeedItem X) Built}
  {r : Delivery.Result (Query X) (FeedItem X)}

/-- The selector of `OuterComposition.FromTexts` is the text, for a world that is honest in this request. -/
theorem composed_selects (T : FromTexts D W s) (H : Honest (W h).blender) : SelectsAt published (W h).blender.kind s h := fun q cs h' r t ran => by
  obtain ⟨n, out, e, rfl⟩ := T.selector h q cs h' r t ran
  obtain ⟨v, hv, all_⟩ := read_shows e
  exact ⟨_, n, v, H, rfl, hv, fun x mx z hx hk => ⟨_, all_ x mx z hx hk, fun _ e => by injection e with e; injection e⟩⟩

/-- **The world calls a push item of the source a push item.** -/
theorem push_is_push (w : OuterComposition.World D) {x : FeedItem X} (e : D.IsPush x) : ∃ z, x.item = .other z ∧ w.blender.kind z = "Item::PushToHome" :=
  let ⟨p, e⟩ := e
  ⟨_, e, w.named _ (pushedV p)⟩

/-- **`push_from_source` with the premise of `OuterComposition`.** -/
theorem composed_push (d : s.Sound) (T : FromTexts D W s) (H : Honest (W h).blender) (carousel : ∀ v, (W h).blender.kind (s.carousel v) ≠ "Item::PushToHome") (did : s.ForYouDid h q t r) :
    ∃ rs, let ks := forYou.sources.filter ((s.outer h).on · r.query)
      WiringProof.Within [] t ((s.outerRun h).fetches.join (ks.map (sourceCall r.query))) rs ∧
      ∀ x ∈ r.selected, ∀ z, x.item = .other z → (W h).blender.kind z = "Item::PushToHome" → ∃ (i : Nat) (k : Built) (p : Pushed), ks[i]? = some k ∧ k.type = "PushToHomeSource" ∧
        rs[i]? = some (some [D.feed { piece := .push p }]) ∧ r.query.pushToHomePostId = some p.post ∧ x.item = D.inner (.push p) :=
  push_from_source_at d (T.filters h) T.sources (composed_selects T H) (fun tag v e => ((W h).named tag v).symm.trans e) carousel did

variable {C : History X Built → Trace (Query X) (FeedItem X) Built → Clients} {n : Nat}

/-- **From the answer back to the lookup**, on the server that `OuterComposition` puts together from the texts and the clients `C`. -/
theorem composed_lookup (d : s.Sound) (A : ∀ h, Agrees (W h).filters (s.outer h)) (H : Honest (W h).blender) (carousel : ∀ v, (W h).blender.kind (s.carousel v) ≠ "Item::PushToHome")
    (did : (assembled W C n s).ForYouDid h q t r) :
    ∀ x ∈ r.selected, ∀ z, x.item = .other z → (W h).blender.kind z = "Item::PushToHome" → ∃ h' id m c fs, r.query.pushToHomePostId = some id ∧ (C h h').core [id] = .gave m ∧
      lookup id m = some (.ok (some c)) ∧ fs.length ≤ 3 ∧ x.item = D.inner (.push ⟨id, c.author, c.replyTo.getD 0, c.conversation.getD 0, fs⟩) :=
  have T := (assembled_meets (C := C) (n := n) d A).2
  have S : SelectsAt published (W h).blender.kind (assembled W C n s) h := composed_selects T H
  push_looked_up (s := BlenderProof.withBlender (fun h _ => (W h).blender) n (withFilters W s)) (C := C) (b := false) (BlenderProof.blender_sound (OuterComposition.filters_sound d)) (T.filters h)
    S (fun tag v e => ((W h).named tag v).symm.trans e) carousel did

/-- **`lost` on that server.** -/
theorem composed_lost (d : s.Sound) (A : ∀ h, Agrees (W h).filters (s.outer h)) (H : Honest (W h).blender) (carousel : ∀ v, (W h).blender.kind (s.carousel v) ≠ "Item::PushToHome")
    (did : (assembled W C n s).ForYouDid h q t r) {id : Nat} (pushed : r.query.pushToHomePostId = some id) (gone : ∀ h' m c, (C h h').core [id] = .gave m → lookup id m ≠ some (.ok (some c))) :
    ∀ x ∈ r.selected, ¬ Copy id x ∧ ¬ D.IsPush x ∧ ∀ z, x.item = .other z → (W h).blender.kind z ≠ "Item::PushToHome" := by
  intro x mx
  have T := (assembled_meets (C := C) (n := n) d A).2
  obtain ⟨_, -, -, -, -, none_⟩ := OuterSource.pushed_request (T.filters h) T.sources (by intros; exact OuterComposition.push_source_on (A h) _ (by assumption) _) (T.after.selector h) did pushed
  have no : ∀ z, x.item = .other z → (W h).blender.kind z ≠ "Item::PushToHome" := fun z hx hk => by
    obtain ⟨h', _, m, c, _, on, asked, there, -⟩ := composed_lookup d A H carousel did x mx z hx hk
    cases on.symm.trans pushed
    exact gone h' m c asked there
  exact ⟨none_ x mx, fun e => let ⟨z, hx, hk⟩ := push_is_push (W h) e; no z hx hk, no⟩

end PushProof
