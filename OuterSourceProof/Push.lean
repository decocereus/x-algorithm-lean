import OuterSourceProof.Shape
import OuterFilterProof.Passes

/-!
A pushed post that cannot be looked up, and the filter that removes its other copies.

`PushToHomeSource` and `PushToHomeDedupFilter` have the same condition: the query has a pushed ID. The source asks a service for the post and gives nothing if it is not there. The filter
does not look at what the source gave. It removes each ordinary post with that ID and each plain repost of it.
-/
namespace OuterSource
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open StageProof (sourceCall Trace)
open ForYou

variable {X : Type}

/-- **The source and the filter have the same `enable`.** -/
theorem same_enable : Activation.Src.PushToHomeSource = Activation.Src.PushToHomeDedupFilter := by decide +kernel

/-- `y` is the pushed post as an ordinary one, or a plain repost of it. -/
def Copy (id : Nat) (y : FeedItem X) : Prop := ∃ p, y.item = .post p ∧ (p.tweetId = id ∨ p.retweetedTweetId = id)

/-- What the first two filters do with a copy. -/
theorem early_copy (R : OuterFilter.Reads X) (q : Query X) {id : Nat} (on : q.pushToHomePostId = some id) (cs : List (FeedItem X)) :
    (∀ y ∈ (OuterFilter.early R q cs).1, ¬ Copy id y) ∧ ∀ y ∈ cs, Copy id y → y ∈ (OuterFilter.early R q cs).2 := by
  have active : OuterFilter.pushOn q = true := by unfold OuterFilter.pushOn; rw [on]; rfl
  unfold OuterFilter.early
  simp only [active, OuterFilter.when, ite_true]
  constructor
  · intro y m c
    have back := (OuterFilter.push_keeps q _).1.subset m
    have away := (OuterFilter.push_gone q on _ y).2 ⟨back, c⟩
    unfold OuterFilter.push_ at m away
    have a := (List.mem_filter.1 m).2
    have b := (List.mem_filter.1 away).2
    simp only [Bool.not_eq_true'] at b
    rw [a] at b
    cases b
  · intro y m c
    by_cases kept : y ∈ (if OuterFilter.organicOn R q = true then OuterFilter.organic R cs else (cs, [])).1
    · exact List.mem_append_right _ ((OuterFilter.push_gone q on _ y).2 ⟨kept, c⟩)
    · refine List.mem_append_left _ ?_
      split at kept
      · next h =>
        rw [ite_eq_left h]
        exact (List.mem_append.1 ((OuterFilter.organic_keeps R cs).2.mem_iff.2 m)).resolve_left kept
      · exact absurd m kept

/-- **A request with a pushed post**, for any clients and any other components. If it finished:

1. the push source was on. Its answer in the join is one item with the pushed ID, or its lookup found nothing and the answer is empty or an error;
2. no other one of the seven sources gave a push item;
3. **each ordinary copy and each plain repost that a source gave was filtered out, in all of these cases**;
4. none is among the selected posts. This needs that the selector makes no posts. It may still make a push item (`Example.forged_push`), and `push_items` has the condition against that. -/
theorem pushed_request {s : Live X} {h : History X Built} {R : OuterFilter.Reads X} {D : Reads X} (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) (F : FromText Kind.text D s)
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
      ∀ x ∈ r.selected, ¬ Copy id x := by
  obtain ⟨rs, c, join, sel, chosen, filtered, -⟩ := OuterFilter.for_you_filters T did
  refine ⟨rs, join, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, mk, tk⟩ : ∃ k ∈ forYou.sources, k.type = "PushToHomeSource" := by decide +kernel
    have on : (s.outer h).on k r.query = true := by
      have a := enable k tk r.query
      rw [same_enable, OuterFilter.push_on] at a
      rw [← OuterFilter.gives_inj a, OuterFilter.pushOn, pushed]; rfl
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_filter.2 ⟨mk, on⟩ : k ∈ forYou.sources.filter ((s.outer h).on · r.query))
    obtain ⟨_, _, _, _, ran⟩ := join
    have len := answers_of F h _ _ _ _ _ ran
    have li : i < rs.length := len ▸ (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨C, w⟩ := F.got ran hi (List.getElem?_eq_getElem li) (d := .push) (by rw [tk]; rfl) mk
    refine ⟨i, k, _, C, hi, tk, List.getElem?_eq_getElem li, ?_⟩
    have look := pushed_cases (C := C) (a := D.asked r.query) (id := id) pushed
    rcases w with ⟨l, e, o⟩ | ⟨v, e, o⟩ <;> rw [o] <;> change OuterSource.pushed _ _ = _ at e <;> rw [e] at look
    · cases look with
      | found m c fs asked there _ => exact .inl ⟨_, rfl, rfl, m, c, asked, there⟩
      | missing m asked gone =>
        refine .inr ⟨.inr rfl, m, asked, fun c e => ?_⟩
        rcases gone with g | g <;> rw [g] at e <;> cases e
    · cases look with
      | failed m v' w asked bad => exact .inr ⟨.inl rfl, m, asked, fun c e => by rw [bad] at e; cases e⟩
  · intro i k items hk ne other hr x mx
    obtain ⟨_, _, _, _, ran⟩ := join
    obtain ⟨d, hd⟩ := known (List.mem_filter.1 (List.mem_of_getElem? hk)).1 ne
    have nd : d ≠ .push := by
      rintro rfl
      have a := List.find?_some hd
      exact other (beq_iff_eq.1 a).symm
    obtain ⟨C, ⟨l, e, o⟩ | ⟨_, -, o⟩⟩ := F.got ran hk hr hd
    · injection o with o
      subst o
      obtain ⟨m, mm, rfl⟩ := List.mem_map.1 mx
      refine ⟨m, rfl, fun p hp => ?_⟩
      have a := makes d e m mm
      rw [hp] at a
      cases d <;> first | exact a | exact nd rfl
    · cases o
  · intro y my cy
    rw [filtered]
    exact List.mem_append_left _ ((early_copy R r.query pushed _).2 y my cy)
  · rintro x mx ⟨p, hp, is⟩
    rw [chosen] at mx
    obtain ⟨y, my, hy⟩ := OuterFilter.late_payload R r.query c.1 x (List.mem_of_mem_take mx)
    obtain ⟨z, mz, hz⟩ : ∃ z ∈ (OuterFilter.early R r.query (rs.flatMap (·.getD []))).1, z.item = .post p := by
      split at sel
      · obtain ⟨_, _, _, _, ran⟩ := sel
        exact selector _ _ _ _ _ ran y my p (hy.trans hp)
      · rw [sel] at my; exact ⟨y, my, hy.trans hp⟩
    exact (early_copy R r.query pushed _).1 z mz ⟨p, hz, is⟩

end OuterSource
