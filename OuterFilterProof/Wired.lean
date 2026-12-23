import OuterFilterProof.Plain
import OuterFilterProof.Results
import OuterFilterProof.Enable
import PathProof.State

/-!
The three texts in the pipeline that the constructor of For You builds.

`WiringProof.Did` says which filters a finished request ran, and in which order, but not what they do. Here each of the three is its text. Then a request
fixes both lists of filters completely: the feed is a function of what the sources and the selector gave.
-/
namespace OuterFilter
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open StageProof (Leaves Trace)
open ForYou

variable {X : Type}

/-! ## The filters by type -/

theorem outer_filters : forYou.filters.map (·.type) = ["OrganicSameAuthorAdFilter", "PushToHomeDedupFilter"] ∧
    forYou.postFilters.map (·.type) = ["AdAdjacentServedFilter"] ∧ forYou.size = 48 := by decide +kernel

/-- The texts of `filter` and of `enable` for a type. -/
def textOf (type : String) : Option (Bridge.Rs × Bridge.Rs) :=
  if type = "OrganicSameAuthorAdFilter" then some (Src.organic, Activation.Src.OrganicSameAuthorAdFilter)
  else if type = "PushToHomeDedupFilter" then some (Src.push, Activation.Src.PushToHomeDedupFilter)
  else if type = "AdAdjacentServedFilter" then some (Src.adjacent, Activation.Src.AdAdjacentServedFilter)
  else none

/-- **What is assumed.** If one of the three filters came back with `r`, its text gives `r`, with some number of rounds for the loops. And it is on if the text of
its `enable` says so. Nothing is said about other components, nor that a filter comes back. -/
structure FromText (R : Reads X) (on : Built → Query X → Bool) (L : Leaves (Query X) (FeedItem X) Built) : Prop where
  body : ∀ k f e, textOf k.type = some (f, e) → ∀ q cs st h r t, L.filterRun k q cs st h = .ok r t → ∃ n, runFilter file R f n q cs = .gives r
  on : ∀ k f e, textOf k.type = some (f, e) → ∀ q, runEnable R e q = .gives (on k q)

theorem gives_inj {α : Type} {a b : α} (h : Ran.gives a = Ran.gives b) : a = b := by injection h

section
variable {R : Reads X} {on : Built → Query X → Bool} {L : Leaves (Query X) (FeedItem X) Built} (T : FromText R on L)
  {k : Built} {q : Query X} {cs : List (FeedItem X)} {st : String} {h : Trace (Query X) (FeedItem X) Built} {r : List (FeedItem X) × List (FeedItem X)}
  {t : Trace (Query X) (FeedItem X) Built}
include T

theorem FromText.organic (e : k.type = "OrganicSameAuthorAdFilter") (ran : L.filterRun k q cs st h = .ok r t) : r = organic R cs := by
  obtain ⟨n, g⟩ := T.body k _ _ (by rw [e]; rfl) _ _ _ _ _ _ ran
  rw [organic_text] at g
  exact (gives_inj g).symm
theorem FromText.push (e : k.type = "PushToHomeDedupFilter") (ran : L.filterRun k q cs st h = .ok r t) : r = push_ q cs := by
  obtain ⟨n, g⟩ := T.body k _ _ (by rw [e]; rfl) _ _ _ _ _ _ ran
  rw [push_text] at g
  exact (gives_inj g).symm
theorem FromText.adjacent (e : k.type = "AdAdjacentServedFilter") (ran : L.filterRun k q cs st h = .ok r t) : r = adjacent R q cs := by
  obtain ⟨n, g⟩ := T.body k _ _ (by rw [e]; rfl) _ _ _ _ _ _ ran
  rcases adjacent_text R n q cs with a | a <;> rw [a] at g
  · cases g
  · exact (gives_inj g).symm

theorem FromText.organicOn (e : k.type = "OrganicSameAuthorAdFilter") : on k q = organicOn R q :=
  (gives_inj ((organic_on R q).symm.trans (T.on k _ _ (by rw [e]; rfl) q))).symm
theorem FromText.pushOn (e : k.type = "PushToHomeDedupFilter") : on k q = pushOn q :=
  (gives_inj ((push_on R q).symm.trans (T.on k _ _ (by rw [e]; rfl) q))).symm
theorem FromText.adjacentOn (e : k.type = "AdAdjacentServedFilter") : on k q = adjacentOn R q :=
  (gives_inj ((adjacent_on R q).symm.trans (T.on k _ _ (by rw [e]; rfl) q))).symm
end

/-! ## One pass through a list of filters -/

theorem row {on : Built → Bool} {L : Leaves (Query X) (FeedItem X) Built} {q : Query X} {st : String} {t : Trace (Query X) (FeedItem X) Built} {k : Built} {ks : List Built}
    {acc g : List (FeedItem X) × List (FeedItem X)} {b : Bool} {F : List (FeedItem X) → List (FeedItem X) × List (FeedItem X)}
    (is : on k = b) (does : ∀ cs st h r t, L.filterRun k q cs st h = .ok r t → r = F cs)
    (w : Within [] t (((k :: ks).filter on).foldlM (L.filterStep q st) acc) g) :
    Within [] t ((ks.filter on).foldlM (L.filterStep q st) ((when b (F acc.1) acc.1).1, acc.2 ++ (when b (F acc.1) acc.1).2)) g := by
  rw [List.filter_cons, is] at w
  cases b with
  | false => simpa only [when, Bool.false_eq_true, ite_false, List.append_nil] using w
  | true =>
    simp only [ite_true, List.foldlM_cons] at w
    obtain ⟨b, a, w⟩ := w.bind
    obtain ⟨r, m, y⟩ := a.bind
    obtain ⟨_, _, _, _, m⟩ := m.call.2
    rw [y.pure, does _ _ _ _ _ m] at w
    exact w

theorem early_within {R : Reads X} {on : Built → Query X → Bool} {L : Leaves (Query X) (FeedItem X) Built} (T : FromText R on L) {q : Query X} {st : String}
    {t : Trace (Query X) (FeedItem X) Built} {cs : List (FeedItem X)} {g : List (FeedItem X) × List (FeedItem X)}
    (w : Within [] t ((forYou.filters.filter (on · q)).foldlM (L.filterStep q st) (cs, [])) g) : g = early R q cs := by
  obtain ⟨a, l, e, ha, hl⟩ := List.map_eq_cons_iff.1 outer_filters.1
  obtain ⟨b, l, rfl, hb, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain rfl := List.map_eq_nil_iff.1 hl
  rw [e] at w
  have w := row (b := organicOn R q) (F := organic R) (T.organicOn ha) (fun _ _ _ _ _ => T.organic ha) w
  have w := row (b := pushOn q) (F := push_ q) (T.pushOn hb) (fun _ _ _ _ _ => T.push hb) w
  exact w.pure

theorem late_within {R : Reads X} {on : Built → Query X → Bool} {L : Leaves (Query X) (FeedItem X) Built} (T : FromText R on L) {q : Query X} {st : String}
    {t : Trace (Query X) (FeedItem X) Built} {cs : List (FeedItem X)} {g : List (FeedItem X) × List (FeedItem X)}
    (w : Within [] t ((forYou.postFilters.filter (on · q)).foldlM (L.filterStep q st) (cs, [])) g) : g = late R q cs := by
  obtain ⟨a, l, e, ha, hl⟩ := List.map_eq_cons_iff.1 outer_filters.2.1
  obtain rfl := List.map_eq_nil_iff.1 hl
  rw [e] at w
  have w := row (b := adjacentOn R q) (F := adjacent R q) (T.adjacentOn ha) (fun _ _ _ _ _ => T.adjacent ha) w
  exact w.pure

/-! ## The request -/

/-- **What a finished request of For You did with its items.** `rs` are the answers of the sources that are on. `c` is the choice of the selector from what the first two
filters kept, and what it left out. The third filter ran on the choice. The response has the first 48 of what that kept. `filtered` is what the three took out, whole and
in order. What the selector left out, and what came after the first 48, only goes to the side effects. -/
theorem for_you_filters {s : Live X} {h : History X Built} {R : Reads X} (T : FromText R (s.outer h).on (s.outerRun h).leaves) {q : Query X}
    {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : s.ForYouDid h q t r) :
    ∃ rs c, Within [] t ((s.outerRun h).fetches.join ((forYou.sources.filter ((s.outer h).on · r.query)).map (StageProof.sourceCall r.query))) rs ∧
      let e := early R r.query (rs.flatMap (·.getD []))
      let l := late R r.query c.1
      (if (s.outer h).on forYou.selector r.query then Within [] t ((s.outerRun h).leaves.selectorRun forYou.selector r.query e.1) c else c = (e.1, [])) ∧
      r.selected = l.1.take 48 ∧ r.filtered = e.2 ++ l.2 ∧
      ⟨.unit, "tokio::spawn", [StageRunner.taskOf forYou.effects { r with nonSelected := c.2 ++ l.1.drop 48 }]⟩ ∈ t := by
  obtain ⟨⟨q₁, q₂, rs, hydrated, f, scored, c, post, g, -, -, join, ⟨m, lost, -, -, hyd⟩, fil, sco, sel, ⟨m', -, after⟩, fil', hv, eff⟩, -⟩ := did
  have bare : forYou.hydrators = [] ∧ forYou.scorers = [] ∧ forYou.post = [] := by decide +kernel
  rw [bare.1] at hyd
  rw [bare.2.1] at sco
  rw [bare.2.2] at after
  obtain rfl : hydrated = rs.flatMap (·.getD []) := hyd
  obtain rfl : post = c.1 := after
  obtain rfl := early_within T fil
  obtain rfl := late_within T fil'
  obtain rfl := sco.pure
  injection hv with _ x
  simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at x
  obtain ⟨⟨-, ret⟩, ⟨-, fl⟩, ⟨-, se⟩, -, rfl⟩ := x
  rw [outer_filters.2.2] at se eff
  refine ⟨rs, c, join, sel, se, fl, ?_⟩
  rw [← ret, ← fl, ← se] at eff
  exact eff

/-! ## What that means for a post -/

theorem when_payload {b : Bool} {F cs : List (FeedItem X)} {G : List (FeedItem X)} (f : ∀ x ∈ F, ∃ y ∈ cs, y.item = x.item) :
    ∀ x ∈ (when b (F, G) cs).1, ∃ y ∈ cs, y.item = x.item := by
  cases b
  · exact fun x m => ⟨x, m, rfl⟩
  · exact f

/-- The first two filters keep whole items, in order. -/
theorem early_sublist (R : Reads X) (q : Query X) (cs : List (FeedItem X)) : (early R q cs).1.Sublist cs := by
  unfold early when
  dsimp only
  split <;> split
  · exact (push_keeps q _).1.trans (organic_keeps R cs).1
  · exact (push_keeps q _).1
  · exact (organic_keeps R cs).1
  · exact List.Sublist.refl _

theorem late_payload (R : Reads X) (q : Query X) (cs : List (FeedItem X)) : ∀ x ∈ (late R q cs).1, ∃ y ∈ cs, y.item = x.item := when_payload (adjacent_payload R q cs)

/-- **The third filter costs no post, but the limit of 48 can.** All posts of the choice are among the kept items, which are never more than the choice. So none is lost if the
choice has at most 48 items. -/
theorem late_posts (R : Reads X) (q : Query X) (cs : List (FeedItem X)) (few : cs.length ≤ 48) : (((late R q cs).1.take 48).filterMap postOf).Perm (cs.filterMap postOf) := by
  have len : (late R q cs).1.length ≤ 48 := by
    unfold late when
    split
    · have := (adjacent_perm R q cs).length_eq
      simp only [List.length_append, List.length_map] at this
      omega
    · exact few
  rw [List.take_of_length_le len]
  unfold late when
  split
  · exact adjacent_posts R q cs
  · exact List.Perm.refl _

/-- **Positions in the response.** Either the third filter left the choice as it was, or each item says at which place it is. -/
theorem late_positions (R : Reads X) (q : Query X) (cs : List (FeedItem X)) : late R q cs = (cs, []) ∨
    ∀ (i : Nat) (x : FeedItem X), ((late R q cs).1.take 48)[i]? = some x → x.position = i := by
  unfold late when
  split
  · refine (adjacent_positions R q cs).imp_right fun p i x hx => ?_
    have lt : i < 48 := by
      have := (List.getElem?_eq_some_iff.1 hx).1
      rw [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt lt] at hx
    rw [p i x hx]
    unfold i32; omega
  · exact .inl rfl

/-- **On a request for which it is on, no ad of the response is next to a post that the viewer was served before.** -/
theorem late_calm (R : Reads X) (q : Query X) (on : adjacentOn R q = true) (cs : List (FeedItem X)) : Calm R q.servedIds ((late R q cs).1.take 48) := by
  unfold late when
  rw [on]
  intro i a b ha hb
  have lt := (List.getElem?_eq_some_iff.1 hb).1
  rw [List.length_take] at lt
  rw [List.getElem?_take_of_lt (by omega)] at ha hb
  exact adjacent_calm R q cs i a b ha hb

end OuterFilter
