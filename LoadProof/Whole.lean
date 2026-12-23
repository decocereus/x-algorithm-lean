import LoadProof.Count

/-!
**The count for a whole request**, from the call of a For You method to its response, with the published load.

`Settled` lists what is assumed of the request. The load, the length of Phoenix's page and the kinds of the items are not in it: they follow from the texts.
-/
namespace LoadProof
open ServerProof (V FeedItem Feed Query History statusV requestV)
open HandlerProof WiringProof PathProof
open StageProof (Trace)
open BlenderProof (published Selected Reads postsOf Val)
open SlotProof (adsOf)
open OuterFilter (early late)
open OuterComposition
open OutputProof.Linked (Held Rest)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked madeOf)
open ForYou

/-! ## What the texts give about the page -/

section
variable {X : Type} {D : OuterSource.Reads X} {W : World D} {s : Live X} {h : History X Built} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
  {rs : List (Option (List (FeedItem X)))} {out : Selected X}

/-- **The selector gets only kinds of items that it knows.** Seven sources write one of six kinds (`World.named`). The first gives posts and a carousel, of which it is assumed that the selector sees it as one. -/
theorem kinds_known (F : Flow W s h t r rs out) (carousel : ∀ v, W.blender.kind (s.carousel v) = "Item::VideoCarousel") :
    ∀ i ∈ (early W.filters r.query (merged rs)).1, ∀ x, i.item = .other x → W.blender.kind x ∈ BlenderProof.known := by
  intro i m x e
  obtain ⟨o, mo, mi⟩ := List.mem_flatMap.1 ((OuterFilter.early_sublist W.filters r.query (merged rs)).subset m)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 mo
  obtain ⟨len, each⟩ := F.each
  have lj : j < (OuterComposition.asked s h r.query).length := len ▸ (List.getElem?_eq_some_iff.1 hj).1
  have a := each j _ o (List.getElem?_eq_getElem lj) hj
  generalize (OuterComposition.asked s h r.query)[j] = k at a
  cases a with
  | phoenix g =>
    rcases g with ⟨-, rfl⟩ | ⟨-, u, t', r', -, rfl⟩
    · cases mi
    · rcases List.mem_append.1 mi with mi | mi
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 mi; cases e
      · obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 mi)
        injection e with e; rw [← e, carousel]; decide
  | gave =>
    obtain ⟨m', -, rfl⟩ := List.mem_map.1 mi
    obtain ⟨at_, piece⟩ := m'
    cases piece with
    | frame => cases e
    | _ => injection e with e; rw [← e, W.named]; decide
  | failed => cases mi
end

section
variable {A : Type} {D : OuterSource.Reads (Held A)} {W : World D} {s : Live (Held A)} {h : History (Held A) Built} {t : Trace (Query (Held A)) (FeedItem (Held A)) Built}
  {r : Delivery.Result (Query (Held A)) (FeedItem (Held A))} {rs : List (Option (List (FeedItem (Held A))))} {out : Selected (Held A)} (U : Rest A)

/-- **The posts at the selector are Phoenix's selected candidates, 35 at most.** There are none if the source was off or the viewer is a test user. -/
theorem from_phoenix (F : Flow W (liveLinked U s) h t r rs out) : postsOf (phoenixItems (liveLinked U s) h r.query rs) = [] ∨
    ∃ v t' r', (liveLinked U s).PhoenixDid (Site.asked (h ++ v) r.query) r.query t' r' ∧ r'.selected.length ≤ 35 ∧ postsOf (phoenixItems (liveLinked U s) h r.query rs) = r'.selected.map (madeOf U s r'.query) := by
  by_cases on : ((liveLinked U s).outer h).on scoredPosts r.query = true
  · obtain ⟨len, each⟩ := F.each
    have first : (OuterComposition.asked (liveLinked U s) h r.query)[0]? = some scoredPosts := by unfold OuterComposition.asked; rw [SharedTimeline.for_you_bare.2.2.2.2, List.filter_cons, on]; rfl
    cases rs with
    | nil => rw [← List.length_eq_zero_iff.1 len.symm |>.symm] at first; cases first
    | cons o rest =>
      have a := each 0 _ o first rfl
      obtain ⟨items, rfl, got⟩ : ∃ items, o = some items ∧ (liveLinked U s).Fetched h r.query items := by
        generalize k : scoredPosts = k' at a
        cases a with
        | phoenix g => exact ⟨_, rfl, g⟩
        | gave b => rw [← k, OuterSource.not_first] at b; cases b
        | failed b => rw [← k, OuterSource.not_first] at b; cases b
      have here : phoenixItems (liveLinked U s) h r.query (some items :: rest) = items := by unfold phoenixItems; rw [on]; rfl
      rw [here]
      rcases got with ⟨-, rfl⟩ | ⟨-, v, t', r', did, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨v, t', r', did, phoenix_size did, items_posts ..⟩
  · exact .inl (by unfold phoenixItems; rw [Bool.not_eq_true] at on; rw [on]; rfl)

theorem phoenix_few (F : Flow W (liveLinked U s) h t r rs out) : (postsOf (phoenixItems (liveLinked U s) h r.query rs)).length ≤ 35 := by
  rcases from_phoenix U F with e | ⟨_, _, _, _, few, e⟩ <;> rw [e]
  · exact Nat.zero_le _
  · rwa [List.length_map]
end

/-! ## The response -/

section
variable {X : Type} (R : Reads X)

theorem carded_ads {xs ys : List (FeedItem X)} (c : ServerProof.Carded xs ys) : adsOf R ys = adsOf R xs := by
  have cons (i : FeedItem X) (l : List (FeedItem X)) : adsOf R (i :: l) = adsOf R [i] ++ adsOf R l := List.filterMap_append (l := [i])
  induction c with
  | nil => rfl
  | @same x xs ys _ ih => rw [cons x ys, cons x xs, ih]
  | on n p s _ ih => exact ih
  | under n p s o _ ih => exact ih

theorem blended_ads {K : Type} {S : ServerProof.Services X K} {a : ServerProof.Answer X} {trace : Option X} {f : Feed X} (b : S.Blended a trace f) : adsOf R f.items = adsOf R a.selected := by
  obtain ⟨frame, rest, e, carded, -⟩ := b.items
  rw [e, ← carded_ads R carded]
  cases frame <;> rfl
end

/-- **What is assumed of one request with the published configuration**, about the page `cs` that its first two filters left.

* `published`: five fields have values of their types, and no switch that the load or the blender reads is set (17 of them);
* `linked`: the blender gets the answers of `UserAdLoad::for_request` and `is_ads_only_timeline` that their texts give;
* `page`: about frames and the fields of ads and posts, see `Page`. -/
structure Settled {X : Type} (R : Reads X) (q : Query X) (cs : List (FeedItem X)) : Prop where
  published : ∃ fs, Published R q fs
  linked : Linked R q
  page : ∃ place key plan, Page R cs place key plan

section
variable {A : Type} {D : OuterSource.Reads (Held A)}

/-- **Every feed that a finished request served has the count.** `Settled` is asked of the flow behind this feed, and nothing is assumed of the load, of the number of posts, or of what the filters, the selector or
the cut did. -/
theorem served_count {U : Rest A} {K : History (Held A) Built → Knobs A} {W : World D} {s : Live (Held A)} {h : History (Held A) Built} {q : Query (Held A)} {f : Feed (Held A)} (S : Served U K W s h q f)
    (carousel : ∀ v, W.blender.kind ((liveLinked U s).carousel v) = "Item::VideoCarousel")
    (C : ∀ u r rs out, (liveLinked U s).ForYouDid h q u r → Flow W (liveLinked U s) h u r rs out → Settled W.blender r.query (early W.filters r.query (merged rs)).1) :
    ∃ u r rs out, let phoenix := phoenixItems (liveLinked U s) h r.query rs
      (liveLinked U s).ForYouDid h q u r ∧ Flow W (liveLinked U s) h u r rs out ∧ (postsOf phoenix).length ≤ 35 ∧
      (postsOf phoenix = [] ∨ ∃ v t r', (liveLinked U s).PhoenixDid (Site.asked (h ++ v) r.query) r.query t r' ∧ postsOf phoenix = r'.selected.map (madeOf U s r'.query)) ∧
      Account W.blender W.filters r.query phoenix (merged rs) out.items f.items := by
  obtain ⟨u, r, rs, out, did, F, ⟨trace, b⟩, same, -⟩ := S
  obtain ⟨⟨fs, P⟩, L, place, key, plan, G⟩ := C u r rs out did F
  have few := phoenix_few U F
  have a := account F (published_request P L G (kinds_known F carousel)) few
  have e1 : (postsOf f.items).length = (postsOf r.selected).length := by have := congrArg List.length same; simpa using this
  have e2 : adsOf W.blender f.items = adsOf W.blender r.selected := blended_ads _ b
  refine ⟨u, r, rs, out, did, F, few, ?_, ⟨by rw [e1]; exact a.posts, a.page, a.sent, a.offered, by rw [e2]; exact a.ads, a.nine, a.cut⟩⟩
  rcases from_phoenix U F with e | ⟨v, t, r', d, -, e⟩
  · exact .inl e
  · exact .inr ⟨v, t, r', d, e⟩

/-- **The published switch leaves the third filter off.** `direct` says that the query holds the switches themselves. -/
theorem third_off {W : World D} {q : Query (Held A)} {fs : List (String × Val (Held A))} (direct : W.blender.field (.query q) "params" = .struct "Params" fs)
    (unset : AtDefault W.blender fs "EnableAdAdjacentServedFilter") : OuterFilter.adjacentOn W.filters q = false := by
  have h : (W.blender.method "get" (W.blender.field (.query q) "params") [.tag "EnableAdAdjacentServedFilter"]).borrow = .bool false := by
    have := unset; unfold AtDefault at this
    rw [show declared W.blender "EnableAdAdjacentServedFilter" = .ok (.bool false) from rfl] at this
    injection this with this
    rw [direct]; exact this.symm
  have off : W.filters.flag q "EnableAdAdjacentServedFilter" = false := by
    show truth _ = false
    generalize W.blender.method "get" (W.blender.field (.query q) "params") [.tag "EnableAdAdjacentServedFilter"] = v at h
    cases v with
    | bool b => simpa [Val.borrow, truth] using h
    | _ => rfl
  unfold OuterFilter.adjacentOn; rw [off]; rfl

/-- **From the call to the response**, for the four For You methods. If the method comes back, it refused the request, or the viewer is a test user and the feed is empty, or the feed has the count. The assumptions
before `carousel` are those of `OuterComposition.request_to_response`. -/
theorem request_count (U : Rest A) (K : History (Held A) Built → Knobs A) {W : History (Held A) Built → World D} (s : Live (Held A)) (d : (liveLinked U s).Sound) (T : FromTexts D W s)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (e : Method)
    (carousel : ∀ h v, (W h).blender.kind ((liveLinked U s).carousel v) = "Item::VideoCarousel")
    (C : ∀ h q u r rs out, (liveLinked U s).ForYouDid h q u r → Flow (W h) (liveLinked U s) h u r rs out → Settled (W h).blender r.query (early (W h).filters r.query (merged rs)).1)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : ends U e h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ q f h', Response U s e meta_ q f (h ++ t) v ∧ ((q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨
      ∃ u r rs out, let phoenix := phoenixItems (liveLinked U s) h' r.query rs
        (liveLinked U s).ForYouDid h' q u r ∧ Flow (W h') (liveLinked U s) h' u r rs out ∧ (postsOf phoenix).length ≤ 35 ∧
        Account (W h').blender (W h').filters r.query phoenix (merged rs) out.items f.items) := by
  rcases OuterComposition.request_to_response U K s d T J z e n meta_ p os done with a | ⟨p', q₀, f, t₀, t₁, t₂, -, -, -, -, served, resp⟩
  · exact .inl a
  · refine .inr ⟨_, f, h ++ t₀, resp, ?_⟩
    rcases served with a | ⟨-, S⟩
    · exact .inl a
    · obtain ⟨u, r, rs, out, did, F, few, -, a⟩ := served_count S (carousel _) (C _ _)
      exact .inr ⟨u, r, rs, out, did, F, few, a⟩
end

end LoadProof
