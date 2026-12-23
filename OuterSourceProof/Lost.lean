import OuterSourceProof.Push
import OuterSourceProof.Into

/-!
Push items in the answer, and requests whose lookup fails or never ends.

`pushed_request` is about ordinary posts. Its premise on the selector is about posts too, so a selector that puts in a push item of its own meets it (`Controls.lean`). Here the premise is about
every payload: the selector gives only what it got.
-/
namespace OuterSource
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open StageProof (sourceCall Trace)
open ForYou

variable {X : Type} {D : Reads X}

/-! ## The lookup decides -/

/-- **What the push source gives says how the lookup went**, for any clients that explain the answer. So the choice of clients in `FromText` cannot hide a lookup that failed. -/
theorem push_decides {C : Clients} {q : Query X} {id : Nat} (on : q.pushToHomePostId = some id) {h t : Trace (Query X) (FeedItem X) Built} {o : Option (List (FeedItem X))}
    (e : D.runOf C Kind.push.text q h = .ok o t) : ∃ m, C.core [id] = .gave m ∧
      ((∃ p, p.post = id ∧ o = some [D.feed { piece := .push p }]) ↔ ∃ c, lookup id m = some (.ok (some c))) ∧
      (o = some [] ↔ lookup id m = some (.ok none) ∨ lookup id m = none) ∧
      (o = none ↔ ∃ v, lookup id m = some (.error v)) := by
  have look := pushed_cases (C := C) (a := D.asked q) (id := id) on
  rw [runOf_text] at e
  rcases answer_ok D e with ⟨l, got, rfl⟩ | ⟨v, got, rfl⟩ <;> change OuterSource.pushed _ _ = _ at got <;> rw [got] at look
  · cases look with
    | found m c fs asked there _ => exact ⟨m, asked, ⟨fun _ => ⟨c, there⟩, fun _ => ⟨_, rfl, rfl⟩⟩, by simp [there], by simp [there]⟩
    | missing m asked gone => exact ⟨m, asked, by rcases gone with g | g <;> simp [g], by simp [gone], by rcases gone with g | g <;> simp [g]⟩
  · cases look with
    | failed m v' w asked bad => exact ⟨m, asked, by simp [bad], by simp [bad], by simp [bad]⟩

/-! ## Push items -/

/-- `x` is a push item, at any position. -/
def Reads.IsPush (D : Reads X) (x : FeedItem X) : Prop := ∃ p, x.item = D.inner (.push p)

/-- The server does not write another kind of item as it writes a push item. `hold` is any function, so this has to be said. In Rust the variant says it. -/
def Reads.Tells (D : Reads X) : Prop := ∀ p tag v, D.hold "Item::PushToHome" (pushedV p) = D.hold tag v → tag = "Item::PushToHome"

theorem feed_push (w : D.Tells) {m : Made} (is : D.IsPush (D.feed m)) : ∃ p, m.piece = .push p := by
  obtain ⟨p, e⟩ := is
  obtain ⟨_, k⟩ := m
  cases k with
  | push p => exact ⟨p, rfl⟩
  | frame => cases e
  | _ => injection e with e; exact absurd (w _ _ _ e.symm) (by decide)

/-- `ScoredPostsSource` gives posts and one carousel, and no push item. -/
theorem fetched_push {s : Live X} (carousel : ∀ v p, s.carousel v ≠ D.hold "Item::PushToHome" (pushedV p)) {h : History X Built} {q : Query X} {items : List (FeedItem X)} (f : s.Fetched h q items) :
    ∀ x ∈ items, ¬ D.IsPush x := by
  rintro x mx ⟨p, e⟩
  rcases f with ⟨-, rfl⟩ | ⟨-, _, _, _, -, rfl⟩
  · cases mx
  · rcases List.mem_append.1 mx with m | m
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      cases e
    · rw [Option.mem_toList, Option.map_eq_some_iff] at m
      obtain ⟨_, -, rfl⟩ := m
      injection e with e
      exact carousel _ _ e

/-- **Every push item of the answer is the one that the push source gave**, and that has the ID of the request. This needs that the selector gives only payloads that it got. -/
theorem push_items {s : Live X} (d : s.Sound) {h : History X Built} {R : OuterFilter.Reads X} (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : FromText Kind.text D s)
    (tells : D.Tells) (carousel : ∀ v p, s.carousel v ≠ D.hold "Item::PushToHome" (pushedV p))
    (selector : ∀ q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t → ∀ x ∈ r.1, ∃ y ∈ cs, y.item = x.item)
    {q : Query X} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : s.ForYouDid h q t r) :
    ∃ rs, let ks := forYou.sources.filter ((s.outer h).on · r.query)
      WiringProof.Within [] t ((s.outerRun h).fetches.join (ks.map (sourceCall r.query))) rs ∧
      ∀ x ∈ r.selected, D.IsPush x → ∃ (i : Nat) (k : Built) (p : Pushed), ks[i]? = some k ∧ k.type = "PushToHomeSource" ∧ rs[i]? = some (some [D.feed { piece := .push p }]) ∧
        r.query.pushToHomePostId = some p.post ∧ x.item = D.inner (.push p) := by
  obtain ⟨rs, join, from_⟩ := OuterFilter.from_sources T did fun cs c w => let ⟨_, _, _, _, ran⟩ := w; selector _ _ _ _ _ ran
  refine ⟨rs, join, fun x mx is => ?_⟩
  obtain ⟨items, mi, y, my, e⟩ := from_ x mx
  have isy : D.IsPush y := let ⟨p, hp⟩ := is; ⟨p, e.trans hp⟩
  obtain ⟨_, _, _, _, ran⟩ := join
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 mi
  have li := answers_of F h _ _ _ _ _ ran ▸ (List.getElem?_eq_some_iff.1 hi).1
  have hk := List.getElem?_eq_getElem li
  have wired := (List.mem_filter.1 (List.getElem_mem li)).1
  generalize (forYou.sources.filter ((s.outer h).on · r.query))[i] = k at hk wired
  by_cases first : k = scoredPosts
  · subst first
    obtain ⟨u, g⟩ := (d.join h _ _ _ _ ran).2 i _ _ (by rw [List.getElem?_map, hk]; rfl) hi r.query rfl
    obtain ⟨_, same, f⟩ := Live.fetched_of d g
    injection same with same
    subst same
    exact absurd isy (fetched_push carousel f y my)
  · obtain ⟨kind, hd⟩ := known wired first
    obtain ⟨C, ⟨l, got, o⟩ | ⟨_, -, o⟩⟩ := F.got ran hk hi hd
    · injection o with o
      subst o
      obtain ⟨m, mm, rfl⟩ := List.mem_map.1 my
      obtain ⟨p, hp⟩ := feed_push tells isy
      have made := makes kind got m mm
      rw [hp] at made
      cases kind with
      | push =>
        rcases pushed_one got with rfl | ⟨p', id, on, rfl, rfl⟩
        · cases mm
        · rw [List.mem_singleton.1 mm] at hp e
          injection hp with hp
          subst hp
          have type := List.find?_some (p := fun d : Kind => d.type == k.type) hd
          exact ⟨i, k, p', hk, (beq_iff_eq.1 type).symm, hi, on, e.symm⟩
      | _ => exact made.elim
    · cases o

/-! ## With clients that are known -/

section
variable {C : History X Built → Trace (Query X) (FeedItem X) Built → Clients} {b : Bool} {s : Live X} {h : History X Built} {q : Query X} {t : Trace (Query X) (FeedItem X) Built}
  {r : Delivery.Result (Query X) (FeedItem X)}

/-- **The lookup did not find the post, so the answer has no push item, no ordinary copy and no plain repost of it**, though the ranking may have brought it. The lookup is the one of this server.
It may answer in another way each time. The post can still be in an item of another kind (`early_stays`). -/
theorem lost {R : OuterFilter.Reads X} (d : s.Sound) (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves)
    (enable : ∀ k : Built, k.type = "PushToHomeSource" → ∀ q, OuterFilter.runEnable R Activation.Src.PushToHomeSource q = .gives ((s.outer h).on k q))
    (tells : D.Tells) (carousel : ∀ v p, s.carousel v ≠ D.hold "Item::PushToHome" (pushedV p))
    (selector : ∀ q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t → ∀ x ∈ r.1, ∃ y ∈ cs, y.item = x.item)
    (did : (withTexts Kind.text D C b s).ForYouDid h q t r) {id : Nat} (pushed : r.query.pushToHomePostId = some id)
    (gone : ∀ h' m c, (C h h').core [id] = .gave m → lookup id m ≠ some (.ok (some c))) :
    ∀ x ∈ r.selected, ¬ Copy id x ∧ ¬ D.IsPush x := by
  intro x mx
  obtain ⟨_, -, -, -, -, none_⟩ := pushed_request (s := withTexts Kind.text D C b s) T texts_in enable
    (fun q cs h' r t e x mx p hx => let ⟨y, my, e⟩ := selector q cs h' r t e x mx; ⟨y, my, e.trans hx⟩) did pushed
  refine ⟨none_ x mx, fun is => ?_⟩
  obtain ⟨rs, join, only_⟩ := push_items (s := withTexts Kind.text D C b s) (texts_sound d) T texts_in tells carousel selector did
  obtain ⟨i, k, p, hk, type, hr, -, -⟩ := only_ x mx is
  obtain ⟨_, _, _, _, ran⟩ := join
  obtain ⟨h', _, e⟩ := (texts_from h _ _ _ _ ran).2 i _ _ (by rw [List.getElem?_map, hk]; rfl) hr r.query k .push rfl (by rw [type]; rfl)
  obtain ⟨m, asked, found, -⟩ := push_decides pushed e
  rw [runOf_text] at e
  rcases answer_ok D e with ⟨l, e, same⟩ | ⟨_, -, same⟩
  · rcases pushed_one e with rfl | ⟨p', id', on, is, rfl⟩
    · cases same
    · have : id = id' := Option.some.inj (pushed.symm.trans on)
      obtain ⟨c, there⟩ := found.1 ⟨p', is.trans this.symm, same⟩
      exact gone h' m c asked there
  · cases same

/-- **A source that is on and never answers ends the request**, and so does one that panics. No answer of For You came from such a request. -/
theorem unanswered {k : Built} {kind : Kind} (wired : k ∈ forYou.sources) (type : kindOf k.type = some kind) (did : (withTexts Kind.text D C b s).ForYouDid h q t r)
    (on : (s.outer h).on k r.query = true) : ∃ h' x, kind.reply (C h h') (D.asked r.query) = .gave x := by
  obtain ⟨⟨_, _, rs, _, _, _, _, _, _, -, -, join, -, -, -, -, -, -, hv, -⟩, -⟩ := did
  injection hv with _ x
  simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at x
  obtain ⟨-, -, -, -, rfl⟩ := x
  obtain ⟨_, _, _, _, ran⟩ := join
  have all_ := texts_from h _ _ _ _ ran
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((List.mem_filter (p := (((withTexts Kind.text D C b s).outer h).on · r.query))).2 ⟨wired, on⟩)
  have li : i < rs.length := by rw [all_.1, List.length_map]; exact (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨h', _, e⟩ := all_.2 i _ _ (by rw [List.getElem?_map, hi]; rfl) (List.getElem?_eq_getElem li) _ k kind rfl type
  rw [runOf_text] at e
  rcases answer_ok D e with ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> exact ⟨h', _, e⟩
end

/-! ## What the filter leaves -/

/-- **Anything else stays**, if it is no ad: an answer to the pushed post, also with that post among its ancestors, a quote of it, and a carousel that has it. An ad for it stays too, unless the first
filter takes it out for its author. -/
theorem early_stays (R : OuterFilter.Reads X) (q : Query X) {id : Nat} (on : q.pushToHomePostId = some id) {cs : List (FeedItem X)} {y : FeedItem X} (m : y ∈ cs) (no : ¬ Copy id y)
    (ad : OuterFilter.adOf R y = none) : y ∈ (OuterFilter.early R q cs).1 := by
  have active : OuterFilter.pushOn q = true := by unfold OuterFilter.pushOn; rw [on]; rfl
  unfold OuterFilter.early
  simp only [active, OuterFilter.when, ite_true]
  have first : y ∈ (if OuterFilter.organicOn R q = true then OuterFilter.organic R cs else (cs, [])).1 := by
    split
    · refine (List.mem_append.1 ((OuterFilter.organic_keeps R cs).2.mem_iff.2 m)).resolve_right fun g => ?_
      obtain ⟨-, _, _, a, -⟩ := (OuterFilter.organic_gone (R := R) cs y).1 g
      rw [ad] at a
      cases a
    · exact m
  exact (List.mem_append.1 ((OuterFilter.push_keeps q _).2.mem_iff.2 first)).resolve_right fun g => no ((OuterFilter.push_gone q on _ y).1 g).2

end OuterSource
