import PushProof.Origin
import OuterSourceProof.Lost
import BlenderProof.Runner

/-!
Push items in the answer of For You, with the text of the selector.

`OuterSource.lost` asks that the selector gives only payloads that it got. That is more than is needed, and it was not proved of `BlenderSelector`. Here the premise on the selector is its text.

A server item is read from a value of the text by `Shows`, and that also reads a push item with a payload of the text's own. So a text that makes a push item can be in a server, and there it breaks the
theorems (`Example.lean`). `BlenderProof.runSelector` would refuse it, and a theorem about its answers alone would hold for each text.
-/
namespace PushProof
open Bridge (Rs)
open BlenderProof (Texts Val Reads runM result runSelector published)
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open StageProof (sourceCall Trace)
open OuterSource (Made Pushed Clients Kind Copy lookup kindOf withTexts pushedV)
open ForYou

variable {X : Type}

/-- The push item `z` of an answer is one of the value `v`. If the text put an opaque payload there, `z` is that payload. If it put anything else there, `z` may be anything. -/
def Shows (v : Val X) (z : X) : Prop := ∃ as ∈ pushArgs v, ∀ x, as = [.load x] → z = x

/-- **In the request that began after `h` the selector is the text `T`, as far as push items go.** When it comes back, a run of `T` gave a value that shows each push item of the answer. `kind` says which
variant of `Item` a payload is. -/
def SelectsAt (T : Texts) (kind : X → String) (s : Live X) (h : History X Built) : Prop := ∀ q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t →
  ∃ R n v, Honest R ∧ R.kind = kind ∧ result (runM T R n q cs) = .ok v ∧ ∀ x ∈ r.1, ∀ z, x.item = .other z → kind z = "Item::PushToHome" → Shows v z

/-- The same for each request. -/
def Selects (T : Texts) (kind : X → String) (s : Live X) : Prop := ∀ h, SelectsAt T kind s h

/-- **The published selector adds no push item.** This is all that is needed of it. -/
theorem selects_origin {kind : X → String} {s : Live X} {h : History X Built} (S : SelectsAt published kind s h) {q : Query X} {cs : List (FeedItem X)} {h' t : Trace (Query X) (FeedItem X) Built}
    {r : List (FeedItem X) × List (FeedItem X)} (ran : (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t) :
    ∀ x ∈ r.1, ∀ z, x.item = .other z → kind z = "Item::PushToHome" → ∃ y ∈ cs, y.item = .other z := by
  intro x mx z hx hk
  obtain ⟨R, n, v, H, rfl, e, all_⟩ := S q cs h' r t ran
  obtain ⟨as, m, same⟩ := all_ x mx z hx hk
  obtain ⟨y, e', i, mi, hi, -⟩ := value_origin H e m
  exact ⟨i, mi, same y e' ▸ hi⟩

/-! ## From the answer back to the source -/

section
variable {D : OuterSource.Reads X} {kind : X → String} {s : Live X} {h : History X Built} {R : OuterFilter.Reads X} {q : Query X} {t : Trace (Query X) (FeedItem X) Built}
  {r : Delivery.Result (Query X) (FeedItem X)}

/-- `push_from_source` for one request, with the premise on the selector for this request alone. -/
theorem push_from_source_at (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : OuterSource.FromText Kind.text D s) (S : SelectsAt published kind s h)
    (named : ∀ tag v, kind (D.hold tag v) = "Item::PushToHome" → tag = "Item::PushToHome") (carousel : ∀ v, kind (s.carousel v) ≠ "Item::PushToHome") (did : s.ForYouDid h q t r) :
    ∃ rs, let ks := forYou.sources.filter ((s.outer h).on · r.query)
      WiringProof.Within [] t ((s.outerRun h).fetches.join (ks.map (sourceCall r.query))) rs ∧
      ∀ x ∈ r.selected, ∀ z, x.item = .other z → kind z = "Item::PushToHome" → ∃ (i : Nat) (k : Built) (p : Pushed), ks[i]? = some k ∧ k.type = "PushToHomeSource" ∧
        rs[i]? = some (some [D.feed { piece := .push p }]) ∧ r.query.pushToHomePostId = some p.post ∧ x.item = D.inner (.push p) := by
  obtain ⟨rs, c, join, chose, sel, -, -⟩ := OuterFilter.for_you_filters T did
  refine ⟨rs, join, fun x mx z hx hk => ?_⟩
  rw [sel] at mx
  obtain ⟨y, my, hy⟩ := OuterFilter.late_payload R r.query c.1 x (List.mem_of_mem_take mx)
  obtain ⟨w, mw, hw⟩ : ∃ w ∈ (OuterFilter.early R r.query (rs.flatMap (·.getD []))).1, w.item = .other z := by
    split at chose
    · obtain ⟨_, _, _, _, ran⟩ := chose
      exact selects_origin S ran y my z (hy.trans hx) hk
    · rw [chose] at my; exact ⟨y, my, hy.trans hx⟩
  obtain ⟨o, mo, mw⟩ := List.mem_flatMap.1 ((OuterFilter.early_sublist R r.query _).subset mw)
  cases o with
  | none => cases mw
  | some items =>
  simp only [Option.getD_some] at mw
  obtain ⟨_, _, _, _, ran⟩ := join
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 mo
  have li := OuterSource.answers_of F h _ _ _ _ _ ran ▸ (List.getElem?_eq_some_iff.1 hi).1
  have hk' := List.getElem?_eq_getElem li
  have wired := (List.mem_filter.1 (List.getElem_mem li)).1
  generalize (forYou.sources.filter ((s.outer h).on · r.query))[i] = k at hk' wired
  by_cases first : k = scoredPosts
  · exfalso
    subst first
    obtain ⟨u, g⟩ := (d.join h _ _ _ _ ran).2 i _ _ (by rw [List.getElem?_map, hk']; rfl) hi r.query rfl
    obtain ⟨_, same, f⟩ := Live.fetched_of d g
    injection same with same
    subst same
    rcases f with ⟨-, rfl⟩ | ⟨-, _, _, _, -, rfl⟩
    · cases mw
    · rcases List.mem_append.1 mw with m | m
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
        cases hw
      · rw [Option.mem_toList, Option.map_eq_some_iff] at m
        obtain ⟨_, -, rfl⟩ := m
        injection hw with hw
        subst hw
        exact carousel _ hk
  · obtain ⟨d', hd⟩ := OuterSource.known wired first
    obtain ⟨C, ⟨l, got, o⟩ | ⟨_, -, o⟩⟩ := F.got ran hk' hi hd
    · injection o with o
      subst o
      obtain ⟨m, mm, rfl⟩ := List.mem_map.1 mw
      obtain ⟨p, hp⟩ : ∃ p, m.piece = .push p := by
        obtain ⟨_, piece⟩ := m
        cases piece with
        | push p => exact ⟨p, rfl⟩
        | frame => cases hw
        | _ => injection hw with hw; rw [← hw] at hk; exact absurd (named _ _ hk) (by decide)
      have made := OuterSource.makes d' got m mm
      rw [hp] at made
      cases d' with
      | push =>
        rcases OuterSource.pushed_one got with rfl | ⟨p', id, on, rfl, rfl⟩
        · cases mm
        · rw [List.mem_singleton.1 mm] at hp hw
          injection hp with hp
          subst hp
          have type := List.find?_some (p := fun d : Kind => d.type == k.type) hd
          exact ⟨i, k, p', hk', (beq_iff_eq.1 type).symm, hi, on, hx.trans hw.symm⟩
      | _ => exact made.elim
    · cases o

/-- **Every push item of a finished answer is the one that `PushToHomeSource` gave**, whole, and for the post that the request names. The sources, the three filters and the selector are their texts.
`named` says that only what a source wrote as a push item is one, and `carousel` that a carousel is none. In Rust the type says both. -/
theorem push_from_source (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : OuterSource.FromText Kind.text D s) (S : Selects published kind s)
    (named : ∀ tag v, kind (D.hold tag v) = "Item::PushToHome" → tag = "Item::PushToHome") (carousel : ∀ v, kind (s.carousel v) ≠ "Item::PushToHome") (did : s.ForYouDid h q t r) :
    ∃ rs, let ks := forYou.sources.filter ((s.outer h).on · r.query)
      WiringProof.Within [] t ((s.outerRun h).fetches.join (ks.map (sourceCall r.query))) rs ∧
      ∀ x ∈ r.selected, ∀ z, x.item = .other z → kind z = "Item::PushToHome" → ∃ (i : Nat) (k : Built) (p : Pushed), ks[i]? = some k ∧ k.type = "PushToHomeSource" ∧
        rs[i]? = some (some [D.feed { piece := .push p }]) ∧ r.query.pushToHomePostId = some p.post ∧ x.item = D.inner (.push p) := push_from_source_at d T F (S h) named carousel did

/-- **At most the answer of the source counts.** If no answer of `PushToHomeSource` in this request was a push item, the answer has none. So it is with a lookup that found nothing, one that failed, and a
source that is off. -/
theorem no_push_given (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : OuterSource.FromText Kind.text D s) (S : Selects published kind s)
    (named : ∀ tag v, kind (D.hold tag v) = "Item::PushToHome" → tag = "Item::PushToHome") (carousel : ∀ v, kind (s.carousel v) ≠ "Item::PushToHome") (did : s.ForYouDid h q t r)
    (none_ : ∀ rs, let ks := forYou.sources.filter ((s.outer h).on · r.query)
      WiringProof.Within [] t ((s.outerRun h).fetches.join (ks.map (sourceCall r.query))) rs →
      ∀ (i : Nat) (k : Built), ks[i]? = some k → k.type = "PushToHomeSource" → ∀ p, rs[i]? ≠ some (some [D.feed { piece := .push p }])) :
    ∀ x ∈ r.selected, ∀ z, x.item = .other z → kind z ≠ "Item::PushToHome" := by
  intro x mx z hx hk
  obtain ⟨rs, join, all_⟩ := push_from_source d T F S named carousel did
  obtain ⟨i, k, p, a, b, c, -, -⟩ := all_ x mx z hx hk
  exact none_ rs join i k a b p c

/-- **A request without a pushed ID gets no push item**, whatever the clients answer. -/
theorem no_push_asked (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : OuterSource.FromText Kind.text D s) (S : Selects published kind s)
    (named : ∀ tag v, kind (D.hold tag v) = "Item::PushToHome" → tag = "Item::PushToHome") (carousel : ∀ v, kind (s.carousel v) ≠ "Item::PushToHome") (did : s.ForYouDid h q t r) (off : r.query.pushToHomePostId = none) :
    ∀ x ∈ r.selected, ∀ z, x.item = .other z → kind z ≠ "Item::PushToHome" := by
  intro x mx z hx hk
  obtain ⟨rs, join, all_⟩ := push_from_source d T F S named carousel did
  obtain ⟨_, _, _, _, _, _, on, -⟩ := all_ x mx z hx hk
  rw [off] at on
  cases on
end

/-! ## The simple premise -/

/-- **The selector is its text**, in an honest outside world that knows the variants by `kind`. This is `BlenderProof.FromText` with these two things said of the world. -/
def SelectorText (kind : X → String) (s : Live X) : Prop := ∀ h q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t →
  ∃ R n out, Honest R ∧ R.kind = kind ∧ runSelector published R n q cs = .ok out ∧ out.items = r.1

theorem SelectorText.blends {kind : X → String} {s : Live X} (S : SelectorText kind s) : BlenderProof.FromText s := fun h q cs h' r t ran =>
  let ⟨R, n, out, _, _, e, same⟩ := S h q cs h' r t ran
  ⟨R, n, out, e, same⟩

/-- Reading a value back as items does not hide a push item. -/
theorem read_shows {T : Texts} {R : Reads X} {n : Nat} {q : Query X} {cs : List (FeedItem X)} {out : BlenderProof.Selected X} (e : runSelector T R n q cs = .ok out) :
    ∃ v, result (runM T R n q cs) = .ok v ∧ ∀ x ∈ out.items, ∀ z, x.item = .other z → R.kind z = "Item::PushToHome" → [.load z] ∈ pushArgs v := by
  unfold runSelector at e
  split at e
  · rename_i v hv
    refine ⟨v, hv, fun x mx z hx hk => ?_⟩
    split at e
    · rename_i s hs; cases e
      exact selected_args hs mx hx hk
    · cases e
  · cases e

theorem SelectorText.selects {kind : X → String} {s : Live X} (S : SelectorText kind s) : Selects published kind s := fun h q cs h' r t ran => by
  obtain ⟨R, n, out, H, rfl, e, same⟩ := S h q cs h' r t ran
  obtain ⟨v, hv, all_⟩ := read_shows e
  exact ⟨R, n, v, H, rfl, hv, fun x mx z hx hk => ⟨_, all_ x (same ▸ mx) z hx hk, fun _ e => by injection e with e; injection e⟩⟩

/-! ## The lookup behind it -/

section
variable {D : OuterSource.Reads X} {kind : X → String} {C : History X Built → Trace (Query X) (FeedItem X) Built → Clients} {b : Bool} {s : Live X} {h : History X Built} {q : Query X}
  {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}

/-- **Behind every push item of the answer is a lookup of this request that found the post.** `C` are the clients of this server. One of them was asked for the ID that the request names, and it knew the post.
The item has that ID, and the author, the parent and the conversation of that very answer. `push_from_source` stops at the source, whose clients could be any. -/
theorem push_looked_up {R : OuterFilter.Reads X} (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (S : SelectsAt published kind s h)
    (named : ∀ tag v, kind (D.hold tag v) = "Item::PushToHome" → tag = "Item::PushToHome") (carousel : ∀ v, kind (s.carousel v) ≠ "Item::PushToHome")
    (did : (withTexts Kind.text D C b s).ForYouDid h q t r) :
    ∀ x ∈ r.selected, ∀ z, x.item = .other z → kind z = "Item::PushToHome" → ∃ h' id m c fs, r.query.pushToHomePostId = some id ∧ (C h h').core [id] = .gave m ∧ lookup id m = some (.ok (some c)) ∧
      fs.length ≤ 3 ∧ x.item = D.inner (.push ⟨id, c.author, c.replyTo.getD 0, c.conversation.getD 0, fs⟩) := by
  intro x mx z hx hk
  obtain ⟨rs, join, only_⟩ := push_from_source_at (s := withTexts Kind.text D C b s) (OuterSource.texts_sound d) T OuterSource.texts_in S named carousel did
  obtain ⟨i, k, p, hk', type, hr, on, same⟩ := only_ x mx z hx hk
  obtain ⟨_, _, _, _, ran⟩ := join
  obtain ⟨h', _, e⟩ := (OuterSource.texts_from h _ _ _ _ ran).2 i _ _ (by rw [List.getElem?_map, hk']; rfl) hr r.query k .push rfl (by rw [type]; rfl)
  have look := OuterSource.pushed_cases (C := C h h') (a := D.asked r.query) (id := p.post) on
  rw [OuterSource.runOf_text] at e
  rcases OuterSource.answer_ok D e with ⟨l, got, o⟩ | ⟨_, -, o⟩
  · change OuterSource.pushed _ _ = _ at got
    rw [got] at look
    injection o with o
    cases look with
    | found m c fs asked there few =>
      injection o with o
      exact ⟨h', p.post, m, c, fs, on, asked, there, few, same.trans (congrArg FeedItem.item o)⟩
    | missing => cases o
  · cases o

/-- **The lookup did not find the pushed post, so the answer has no push item, no ordinary copy of the post and no plain repost of it.** `OuterSource.lost` without its premise on all payloads: here
the selector is its text. The post can still be there in an item of another kind (`OuterSource.early_stays`). -/
theorem lost {R : OuterFilter.Reads X} (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves)
    (enable : ∀ k : Built, k.type = "PushToHomeSource" → ∀ q, OuterFilter.runEnable R Activation.Src.PushToHomeSource q = .gives ((s.outer h).on k q))
    (S : SelectorText kind s) (named : ∀ tag v, kind (D.hold tag v) = "Item::PushToHome" → tag = "Item::PushToHome") (carousel : ∀ v, kind (s.carousel v) ≠ "Item::PushToHome")
    (did : (withTexts Kind.text D C b s).ForYouDid h q t r) {id : Nat} (pushed : r.query.pushToHomePostId = some id)
    (gone : ∀ h' m c, (C h h').core [id] = .gave m → lookup id m ≠ some (.ok (some c))) :
    ∀ x ∈ r.selected, ¬ Copy id x ∧ ∀ z, x.item = .other z → kind z ≠ "Item::PushToHome" := by
  intro x mx
  have S' : SelectorText kind (withTexts Kind.text D C b s) := S
  obtain ⟨_, -, -, -, -, none_⟩ := OuterSource.pushed_request (s := withTexts Kind.text D C b s) T OuterSource.texts_in enable
    (fun _ _ _ _ _ ran => BlenderProof.selected_posts S'.blends ran) did pushed
  refine ⟨none_ x mx, fun z hx hk => ?_⟩
  obtain ⟨h', _, m, c, _, on, asked, there, -⟩ := push_looked_up d T (S.selects h) named carousel did x mx z hx hk
  cases on.symm.trans pushed
  exact gone h' m c asked there
end

/-! ## Any server can have the text -/

theorem blender_text {kind : X → String} {B : History X Built → Trace (Query X) (FeedItem X) Built → Reads X} (H : ∀ h h', Honest (B h h')) (K : ∀ h h', (B h h').kind = kind) {n : Nat} {s : Live X} :
    SelectorText kind (BlenderProof.withBlender B n s) := by
  intro h q cs h' r t ran
  simp only [BlenderProof.withBlender, ite_eq_left, BlenderProof.selectorOf] at ran
  split at ran
  · next out e => injection ran with ran _; subst ran; exact ⟨_, _, _, H h h', K h h', e, rfl⟩
  · cases ran
  · cases ran

end PushProof
