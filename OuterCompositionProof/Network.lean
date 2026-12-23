import OuterCompositionProof.Conditions
import OuterSourceProof.Wired
import NetworkProof.Feed
import OutputProof.Linked

/-!
The same texts for the other proof that goes through For You, `NetworkFlag`. It follows the posts of a flagged request from Thunder and the cache to the feed, and assumes in `NetworkProof.Passes` that
nothing on the way adds a post. Two of its four parts are about For You. Here they follow from the texts.
-/
namespace OuterComposition
open ServerProof (FeedItem Query History)
open WiringProof PathProof
open NetworkProof (NoNew IsPost)
open BlenderProof (published runSelector)
open ForYou

variable {X : Type} {D : OuterSource.Reads X}

/-- **The texts are the components of a `Site`.** There a component always gives something, so a run that panics or hangs has no place in it. For the sources and the selector, "nothing" may stand for
such a run. -/
structure InSite (D : OuterSource.Reads X) (W : History X Built → World D) (s : Site X) : Prop where
  sources : ∀ h k d, OuterSource.kindOf k.type = some d → ∀ q, ((s.outer h).source k q).getD [] = [] ∨ ∃ C h' t, D.runOf C d.text q h' = .ok ((s.outer h).source k q) t
  filters : ∀ h, OuterFilter.FromText (W h).filters (s.outer h).on (s.outer h).leaves
  selector : ∀ h q cs, ((s.outer h).select forYou.selector q cs).1 = [] ∨ ∃ n out, runSelector published (W h).blender n q cs = .ok out ∧ out.items = ((s.outer h).select forYou.selector q cs).1

variable {W : History X Built → World D} {s : Site X}

/-- `NetworkProof.Passes.own` and `NetworkProof.Passes.outer`. -/
theorem InSite.adds_none (T : InSite D W s) :
    (∀ h, ∀ k ∈ forYou.sources.tail, ∀ q cs, (s.outer h).source k q = some cs → ∀ i ∈ cs, ∀ p, ¬ IsPost i p) ∧ ∀ h, NoNew ((s.outer h).pipeline forYou) IsPost := by
  refine ⟨fun h k mk q cs e i mi p is => ?_, fun h => OuterFilter.noNew (T.filters h) fun q cs x mx i is => ?_⟩
  · have ne : k ≠ scoredPosts := fun e => SharedTimeline.for_you_bare.2.2.2.1 (e ▸ mk)
    obtain ⟨d, hd⟩ := OuterSource.known (by rw [SharedTimeline.for_you_bare.2.2.2.2]; exact List.mem_cons_of_mem _ mk) ne
    rcases T.sources h k d hd q with none_ | ⟨C, _, _, ran⟩
    · rw [e] at none_
      change cs = [] at none_
      rw [none_] at mi
      cases mi
    · rw [OuterSource.runOf_text, e] at ran
      rcases OuterSource.answer_ok D ran with ⟨l, -, e⟩ | ⟨_, -, e⟩
      · injection e with e
        subst e
        obtain ⟨m, -, rfl⟩ := List.mem_map.1 mi
        obtain ⟨p, hp, -⟩ := is
        exact OuterSource.feed_no_post D m p hp
      · cases e
  · rcases T.selector h q cs with none_ | ⟨n, out, ran, same⟩
    · rw [none_] at mx; cases mx
    · obtain ⟨p, hp, hi⟩ := is
      obtain ⟨y, my, e⟩ := BlenderProof.runSelector_mem ran (same ▸ mx) hp
      exact ⟨y, my, p, e, hi⟩

/-- **`NetworkProof.Passes` from the texts of For You.** Left to assume is what it says about Phoenix (`inner`), whose components are parameters, and about the conversion of its candidates (`rows`). -/
theorem InSite.passes (T : InSite D W s) {id : X → Nat} (inner : ∀ h, NoNew ((s.inner h).pipeline phoenix) fun x p => id x = p)
    (rows : ∀ w cs, ∀ x ∈ s.servers.posts w cs, ∃ c ∈ cs, id c = (s.post x).tweetId) : NetworkProof.Passes s id :=
  ⟨inner, rows, T.adds_none.1, T.adds_none.2⟩

/-- **With X's text of `candidates_to_scored_posts` in the server, `rows` holds too.** Each post has the ID of the candidate that it is made of. Then only Phoenix is left. -/
theorem InSite.linked_passes {A : Type} {D : OuterSource.Reads (OutputProof.Linked.Held A)} {W : History (OutputProof.Linked.Held A) Built → World D} {s : Site (OutputProof.Linked.Held A)}
    (U : OutputProof.Linked.Rest A) (T : InSite D W s) (inner : ∀ h, NoNew ((s.inner h).pipeline phoenix) fun x p => (U.reads.candidate x).tweetId = p) :
    NetworkProof.Passes (OutputProof.Linked.linked U s) fun x => (U.reads.candidate x).tweetId := by
  refine InSite.passes (W := W) (s := OutputProof.Linked.linked U s) ⟨T.sources, T.filters, T.selector⟩ inner fun w cs x mx => ?_
  obtain ⟨p, mp, rfl⟩ := List.mem_map.1 mx
  obtain ⟨c, mc, rfl⟩ := List.mem_map.1 mp
  exact ⟨c, mc, rfl⟩

/-! ## Any site can have the texts -/

/-- `w` with the texts of the sources, the filters and the selector as its functions. A source or a selector whose text gives no answer gives nothing. -/
def texted (R : World D) (C : OuterSource.Clients) (n : Nat) (w : Works (Query X) (FeedItem X)) : Works (Query X) (FeedItem X) := { w with
  source := fun k q => match OuterSource.kindOf k.type with
    | some d => match D.runOf C d.text q [] with | .ok r _ => r | _ => none
    | none => w.source k q
  filter := fun k q cs => match OuterFilter.textOf k.type with
    | some (f, _) => match OuterFilter.runFilter OuterFilter.file R.filters f (OuterFilter.enough cs) q cs with | .gives r => r | _ => (cs, [])
    | none => w.filter k q cs
  select := fun _ q cs => match runSelector published R.blender n q cs with | .ok r => (r.items, r.left.map BlenderProof.Left.item) | .error _ => ([], cs) }

/-- Every filter text gives an answer in this many rounds. -/
theorem filter_gives (R : OuterFilter.Reads X) {type : String} {f e : Bridge.Rs} (known : OuterFilter.textOf type = some (f, e)) (q : Query X) (cs : List (FeedItem X)) :
    ∃ r, OuterFilter.runFilter OuterFilter.file R f (OuterFilter.enough cs) q cs = .gives r := by
  unfold OuterFilter.textOf at known
  split at known
  · cases known; exact ⟨_, OuterFilter.organic_text ..⟩
  split at known
  · cases known; exact ⟨_, OuterFilter.push_text ..⟩
  split at known
  · cases known; exact ⟨_, OuterFilter.adjacent_enough _ _ _ (Nat.le_refl _)⟩
  · cases known

/-- **`InSite` holds for any site with the texts in it**, for any clients, if its store says what the world says. So the premise can be met. -/
theorem texted_in (C : History X Built → OuterSource.Clients) (n : Nat) (s : Site X) (A : ∀ h, Agrees (W h).filters (s.outer h)) :
    InSite D W { s with outer := fun h => texted (W h) (C h) n (s.outer h) } where
  sources h k d hd q := by
    show (match OuterSource.kindOf k.type with
      | some d => match D.runOf (C h) d.text q [] with | .ok r _ => r | _ => none
      | none => (s.outer h).source k q).getD [] = [] ∨ ∃ C' h' t, D.runOf C' d.text q h' = .ok (match OuterSource.kindOf k.type with
      | some d => match D.runOf (C h) d.text q [] with | .ok r _ => r | _ => none
      | none => (s.outer h).source k q) t
    rw [hd]
    dsimp only
    cases e : D.runOf (C h) d.text q [] with
    | ok r t => exact .inr ⟨C h, [], t, e⟩
    | _ => exact .inl rfl
  filters h := by
    have a : Agrees (W h).filters (texted (W h) (C h) n (s.outer h)) := ⟨(A h).organic, (A h).adjacent, (A h).bottom, (A h).pushed, (A h).quiet⟩
    refine ⟨fun k f e known q cs st h' r t ran => ⟨OuterFilter.enough cs, ?_⟩, on_texts a⟩
    injection ran with ran _
    change (match OuterFilter.textOf k.type with
      | some (f, _) => match OuterFilter.runFilter OuterFilter.file (W h).filters f (OuterFilter.enough cs) q cs with | .gives r => r | _ => (cs, [])
      | none => (s.outer h).filter k q cs) = r at ran
    obtain ⟨r', e'⟩ := filter_gives (W h).filters known q cs
    rw [known] at ran
    dsimp only at ran
    rw [e'] at ran ⊢
    rw [← ran]
  selector h q cs := by
    show (match runSelector published (W h).blender n q cs with | .ok r => (r.items, r.left.map BlenderProof.Left.item) | .error _ => ([], cs)).1 = [] ∨
      ∃ n' out, runSelector published (W h).blender n' q cs = .ok out ∧ out.items = (match runSelector published (W h).blender n q cs with | .ok r => (r.items, r.left.map BlenderProof.Left.item) | .error _ => ([], cs)).1
    cases e : runSelector published (W h).blender n q cs with
    | ok out => exact .inr ⟨n, out, e, rfl⟩
    | error => exact .inl rfl

end OuterComposition
