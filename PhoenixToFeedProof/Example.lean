import OuterCompositionProof.Finished
import PhoenixToFeedProof.Feed

/-!
One finished For You request with a second run behind its Phoenix.

`OuterComposition.Example.finished` is a request that comes back with the ordinary posts 1, 2, 3, 4, 5 and 7. Its server has the texts of the sources, filters and selector of For You, and the text of
`ThunderSource` in the join of Phoenix. Here a pipeline on other posts is put behind that Phoenix. These posts have a field that the live ones do not have, `scored`. Each scorer raises it and each
filter reads it. So the full list changes while the live one stays as it is, and `runs` needs a relation that knows how many scorers are left.

**This pipeline is made up. It does not have X's texts for the filters, the scorers and the selector.** So it shows that `Matches` can be met by the server of a request with posts, and that `runs` then
gives the ids of that feed. It does not show that `Behind` can be met. `notes/PhoenixToFeed.md` says what is missing for that.
-/
namespace PhoenixToFeedProof.Example
open StageProof RunnerProof
open StageRunner (Returns Ensures inTurn)
open WiringProof (Built Works Obeys phoenix works_obeyed works_obeyed_gives returns_reading gives_reading)
open HydrationProof (QueryComp)
open ServerProof (Query tweets)
open OuterComposition.Example (U Z Case inner server noReplies)
open SharedTimeline (pairOf)
open ReplyProof (Pair)

/-- A post with a field that `Entry.Candidate` does not have. -/
structure Card where
  id : Nat
  /-- How many scorers wrote to it. -/
  scored : Nat
  deriving DecidableEq, Repr

/-- As many scorers as Phoenix lists. -/
def rounds : Nat := phoenix.scorers.length

def raise (x : Card) : Card := { x with scored := x.scored + 1 }
def fine (x : Card) : Bool := decide (x.scored ≤ rounds)

/-- The id that the server reads from a live post. -/
def tid (x : Z) : Nat := (U.reads.candidate x).tweetId

def cards (c : Case) : List Card := c.candidates.map fun x => ⟨x.tweetId, 0⟩

/-- **The pipeline on cards.** Each component is on when the live one is. A scorer raises `scored`. A filter keeps what was not raised too often. -/
def full (c : Case) : Works (Query Z) Card where
  store := (inner c).store
  other := (inner c).other
  on := (inner c).on
  on_text := (inner c).on_text
  flag := (inner c).flag
  flag_store := (inner c).flag_store
  query := (inner c).query
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source k _ := some (if k.type = "PopularPostsSource" then cards c else [])
  filter _ _ cs := (cs.filter fine, cs.filter fun x => !fine x)
  score _ _ cs := cs.map fun x => some (raise x)
  update _ _ d := d
  select _ _ cs := (cs, [])

abbrev pair : Pair (Query Z) Z := pairOf U noReplies

/-! ## The two crews, and what the live components are -/

abbrev fullCrew (c : Case) : Crew (Query Z) Card Built := (full c).crew phoenix (fun _ => { unstable := RunnerComposition.sortKeys }) fun _ => false
abbrev liveCrew (c : Case) : Crew (Query Z) Z Built :=
  phoenix.crew (fun _ => (inner c).queryComp) (fun past k => pair.part (inner c) past k) (fun _ => { unstable := RunnerComposition.sortKeys }) fun _ => false

/-- The same ids in the same order, and no card was raised more than `n` times. -/
structure Same (n : Nat) (cs' : List Card) (cs : List Z) : Prop where
  ids : cs'.map Card.id = cs.map tid
  low : ∀ x ∈ cs', x.scored ≤ n

theorem Same.wider {n m : Nat} (le : n ≤ m) {cs' : List Card} {cs : List Z} (r : Same n cs' cs) : Same m cs' cs := ⟨r.1, fun x h => Nat.le_trans (r.2 x h) le⟩

theorem Same.append {n : Nat} {as' bs' : List Card} {as bs : List Z} (a : Same n as' as) (b : Same n bs' bs) : Same n (as' ++ bs') (as ++ bs) := by
  refine ⟨by rw [List.map_append, List.map_append, a.1, b.1], fun x m => ?_⟩
  rcases List.mem_append.mp m with m | m
  · exact a.2 x m
  · exact b.2 x m

/-- **What stands for what.** While scorers are left, there is room for them. -/
def stands : Stands (Query Z) Card (Query Z) Z where
  moments := Moments.any
  start q' q := q' = q
  asked q' q := q' = q
  query q' q := q' = q
  fetched := Same 0
  filtering _ := Same 0
  scoring left cs' cs := ∃ n, n + left.length ≤ rounds ∧ Same n cs' cs
  picked := Same rounds
  late _ := Same rounds

/-! ## Rules for components that are known -/

section
variable {Q' C' Q C : Type}

theorem sim_known {α' α : Type} {R : α' → α → Prop} {m' : M Q' C' Built α'} {m : M Q C Built α} {a' : α'} (x : Returns m' a') (y : Ensures m (R a')) : Sim Moments.any R m' m := by
  intro h' h _ a t e
  obtain ⟨t', c⟩ := x h'
  exact ⟨a', t', c, y h a t e, trivial⟩

theorem ends_known {α : Type} {d c : Bool} {a b : α} {h t : Trace Q C Built} (e : (RunnerProof.ends d c a : M Q C Built α) h = .ok b t) : b = a := by
  simp only [RunnerProof.ends] at e
  split at e
  · cases e
  · split at e
    · injection e with e _
      exact e.symm
    · cases e

/-- Hydrators that keep `f` of each post keep it as a stage, whichever tasks were cancelled. -/
theorem after_keep {β : Type} (f : C → β) (S : HydrationProof.Sched Q C) (ps : List (Hydration.Part Q C)) (keep : ∀ p ∈ ps, ∀ q cs o, (p.comp.apply q cs o).map f = cs.map f) (sp : Bool) (q : Q)
    (cs : List C) : (Hydration.after S ps sp q cs).map f = cs.map f := by
  unfold Hydration.after HydrationProof.merge
  generalize Hydration.applied S ps sp q = ids
  have go : ∀ acc : List C, (ids.foldl (HydrationProof.applyAt (ps.map Hydration.Part.comp) q cs) acc).map f = acc.map f := by
    induction ids with
    | nil => intro acc; rfl
    | cons i ids ih =>
      intro acc
      rw [List.foldl_cons, ih]
      unfold HydrationProof.applyAt
      split
      · next _ o hx _ =>
        rw [List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        exact keep p (List.mem_of_getElem? hp) q acc o
      · rfl
  exact go cs
end

theorem updated {cs : List Card} : Delivery.updateAll (fun _ d => d) cs (cs.map fun x => some (raise x)) = cs.map raise := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show raise c :: Delivery.updateAll (fun _ d => d) cs (cs.map fun x => some (raise x)) = raise c :: cs.map raise
    rw [ih]

theorem raised (cs : List Card) : Delivery.updateAll (fun _ d => d) cs (Delivery.checkedLen (cs.map fun x => some (raise x)) cs.length) = cs.map raise := by
  have e : Delivery.checkedLen (cs.map fun x => some (raise x)) cs.length = cs.map fun x => some (raise x) := by
    unfold Delivery.checkedLen
    exact ite_eq_left (by rw [List.length_map])
  rw [e, updated]

theorem stays {C : Type} (cs : List C) (rs : List (Option C)) : Delivery.updateAll (fun c _ => c) cs rs = cs := by
  induction cs generalizing rs with
  | nil => cases rs <;> rfl
  | cons c cs ih => cases rs with
    | nil => rfl
    | cons r rs => cases r <;> simp only [Delivery.updateAll, ih]

theorem kept {n : Nat} (le : n ≤ rounds) {cs' : List Card} {cs : List Z} (r : Same n cs' cs) : Same n (cs'.filter fine) cs := by
  have e : cs'.filter fine = cs' := List.filter_eq_self.mpr fun x m => decide_eq_true (Nat.le_trans (r.2 x m) le)
  rw [e]
  exact r

/-! ## Stage by stage -/

/-- Both sides have the query hydrators of the server. -/
theorem asks_alike (c : Case) {list' : Team (Query Z) Card → List (QueryComp (Query Z))} {list : Team (Query Z) Z → List (QueryComp (Query Z))} (ks : List Built)
    (e' : ∀ h, list' ((fullCrew c).team h) = ks.map (inner c).queryComp) (e : ∀ h, list ((liveCrew c).team h) = ks.map (inner c).queryComp) (q : Query Z) :
    Sim Moments.any (fun q' q => q' = q) ((fullCrew c).ask list' q) ((liveCrew c).ask list q) := by
  have calm : answered (ks.map (inner c).queryComp) q = true := RunnerComposition.answered_calm (fun _ m _ _ => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp m
    rfl) q
  refine sim_known (a' := asked (ks.map (inner c).queryComp) q) (fun h => ⟨[], ?_⟩) (fun h b t x => ?_)
  · exact WiringProof.ends_ok (h := h) rfl ((congrArg (answered · q) (e' h)).trans calm) (congrArg (asked · q) (e' h))
  · have x : (RunnerProof.ends false (answered (list ((liveCrew c).team h)) q) (asked (list ((liveCrew c).team h)) q) : M (Query Z) Z Built (Query Z)) h = .ok b t := x
    exact ((ends_known x).trans (congrArg (asked · q) (e h))).symm

/-- The hydrators of the server change no id. One of them runs X's text, `FollowingRepliedUsersHydrator`. -/
theorem live_part (c : Case) (past : Trace (Query Z) Z Built) (k : Built) (q : Query Z) (cs : List Z) (o : HydrationProof.Val (Query Z) Z) :
    ((pair.part (inner c) past k).comp.apply q cs o).map tid = cs.map tid := by
  unfold Pair.part
  split
  · exact SharedTimeline.applies_keep (pair.reader past) tid (fun _ _ => rfl) q cs o
  · exact congrArg (List.map tid) (ReplyProof.Example.idle_applies _ (fun _ _ => rfl) q cs o)

theorem full_after (c : Case) (ks : List Built) (S : HydrationProof.Sched (Query Z) Card) (sp : Bool) (q : Query Z) (cs : List Card) :
    Hydration.after S (ks.map (full c).hydrator) sp q cs = cs := by
  have a := after_keep (id : Card → Card) S (ks.map (full c).hydrator) (fun _ m q cs o => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp m
    exact congrArg (List.map id) (ReplyProof.Example.idle_applies _ (fun _ _ => rfl) q cs o)) sp q cs
  rwa [List.map_id, List.map_id] at a

theorem full_calm (c : Case) (ks : List Built) (S : HydrationProof.Sched (Query Z) Card) (sp : Bool) (q : Query Z) (cs : List Card) :
    Hydration.calm S (ks.map (full c).hydrator) sp q cs = true := Hydration.calm_iff S _ q cs (fun _ m _ => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp m
  rfl) sp

theorem live_after (c : Case) (past : Trace (Query Z) Z Built) (ks : List Built) (S : HydrationProof.Sched (Query Z) Z) (sp : Bool) (q : Query Z) (cs : List Z) :
    (Hydration.after S (ks.map (pair.part (inner c) past)) sp q cs).map tid = cs.map tid := after_keep tid S _ (fun _ m q cs o => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp m
  exact live_part c past k q cs o) sp q cs

theorem hydrate_alike (c : Case) {n : Nat} (q : Query Z) {cs' : List Card} {cs : List Z} (r : Same n cs' cs) : Sim Moments.any (Same n) ((fullCrew c).hydrate q cs') ((liveCrew c).hydrate q cs) := by
  refine sim_known (a' := cs') (fun h => ⟨[], WiringProof.ends_ok (h := h) rfl (full_calm c phoenix.hydrators _ _ q cs') (full_after c phoenix.hydrators _ _ q cs')⟩) (fun h _ _ x => ?_)
  have e := ends_known (h := h) x
  exact ⟨r.1.trans ((congrArg (List.map tid) e).trans (live_after c h phoenix.hydrators _ _ q cs)).symm, r.2⟩

theorem late_alike (c : Case) {n : Nat} (q : Query Z) {cs' : List Card} {cs : List Z} (r : Same n cs' cs) : Sim Moments.any (Same n) ((fullCrew c).hydratePost q cs') ((liveCrew c).hydratePost q cs) := by
  refine sim_known (a' := cs') (fun h => ⟨[], WiringProof.ends_ok (h := h) rfl (full_calm c phoenix.post _ _ q cs') (full_after c phoenix.post _ _ q cs')⟩) (fun h _ _ x => ?_)
  have e := ends_known (h := h) x
  exact ⟨r.1.trans ((congrArg (List.map tid) e).trans (live_after c h phoenix.post _ _ q cs)).symm, r.2⟩

/-- Thunder has no posts for this server, and its text then gives none. -/
theorem thunder_empty (past : Trace (Query Z) Z Built) (q : Query Z) : pair.got past q = some [] := by
  simp [Pair.got, ReplyProof.answered, pair, pairOf, noReplies]

theorem thunder_none {h t : Trace (Query Z) Z Built} {q : Query Z} {r : Option (List Z)} (e : pair.fetching q h = .ok r t) : r.getD [] = [] := by
  have b : pair.reply (pair.source h q none) = some r := by
    unfold Pair.fetching at e
    split at e
    · next x => injection e with e _; rw [x, ← e]; rfl
    · next x => injection e with e _; rw [x, ← e]; rfl
    all_goals cases e
  have a := (pair.source_did h q none b).1
  rw [thunder_empty] at a
  subst a
  rfl

/-- **The join of the server**, with X's text of `ThunderSource` in it. -/
theorem joined (c : Case) (q : Query Z) (ks : List Built) : Ensures (StageProof.each (pair.ask (inner c)) (ks.map (sourceCall q)))
    (fun rs => Same 0 ((ks.map ((full c).source · q)).flatMap (·.getD [])) (rs.flatMap (·.getD []))) := by
  induction ks with
  | nil => exact Ensures.pure ⟨rfl, fun _ m => by simp at m⟩
  | cons k ks ih =>
    have one : Ensures (pair.ask (inner c) (sourceCall q k)) (fun r => Same 0 (((full c).source k q).getD []) (r.getD [])) := by
      show Ensures (StageProof.call _ (if k.type = "ThunderSource" then pair.fetching q else Pure.pure ((inner c).source k q))) _
      refine Ensures.call _ ?_
      split
      · next thunder =>
        intro h r t e
        have none_ : ((full c).source k q).getD [] = [] := by
          show (if k.type = "PopularPostsSource" then cards c else []) = []
          rw [thunder]
          exact ite_eq_right (by decide)
        show Same 0 _ (r.getD [])
        rw [none_, thunder_none e]
        exact ⟨rfl, fun _ m => by simp at m⟩
      · refine Ensures.pure ?_
        show Same 0 (if k.type = "PopularPostsSource" then cards c else []) (if k.type = "PopularPostsSource" then c.candidates.map OutputProof.Linked.Held.candidate else [])
        split
        · refine ⟨?_, fun _ m => ?_⟩
          · unfold cards
            rw [List.map_map, List.map_map] <;> rfl
          · obtain ⟨y, -, rfl⟩ := List.mem_map.mp m
            exact Nat.le_refl 0
        · exact ⟨rfl, fun _ m => by simp at m⟩
    show Ensures (pair.ask (inner c) (sourceCall q k) >>= fun v => StageProof.each (pair.ask (inner c)) (ks.map (sourceCall q)) >>= fun rs => Pure.pure (v :: rs)) _
    refine Ensures.bind _ one fun r a => Ensures.bind _ ih fun rs b => Ensures.pure ?_
    show Same 0 (((full c).source k q).getD [] ++ (ks.map ((full c).source · q)).flatMap (·.getD [])) (r.getD [] ++ rs.flatMap (·.getD []))
    exact a.append b

/-- One scorer: the full posts are raised and the live ones stay. -/
theorem scorer_alike (c : Case) (k : Built) (q : Query Z) {n : Nat} {left : List Built} (room : n + (k :: left).length ≤ rounds) {cs' : List Card} {cs : List Z} (r : Same n cs' cs) :
    Sim Moments.any (fun as' as => ∃ n, n + left.length ≤ rounds ∧ Same n as' as) ((full c).leaves.scoreStep q cs' k) ((inner c).leaves.scoreStep q cs k) := by
  have x : Returns ((full c).leaves.scoreStep q cs' k) (Delivery.updateAll (fun _ d => d) cs' (Delivery.checkedLen (cs'.map fun x => some (raise x)) cs'.length)) :=
    returns_reading.bind (returns_reading.call _ ((works_obeyed (full c) false).scorerRun k q cs')) (returns_reading.call _ ((works_obeyed (full c) false).scorerApply k cs' _))
  have y : Gives ((inner c).leaves.scoreStep q cs k) (Delivery.updateAll (fun c _ => c) cs (Delivery.checkedLen (cs.map some) cs.length)) :=
    gives_reading.bind (gives_reading.call _ ((works_obeyed_gives (inner c) false).scorerRun k q cs)) (gives_reading.call _ ((works_obeyed_gives (inner c) false).scorerApply k cs _))
  rw [raised] at x
  rw [stays] at y
  refine sim_known x fun h b t e => ?_
  have e : b = cs := y h b t e
  subst e
  rw [List.length_cons] at room
  refine ⟨n + 1, by omega, ?_, fun _ m => ?_⟩
  · rw [List.map_map]
    exact r.1
  · obtain ⟨w, mw, rfl⟩ := List.mem_map.mp m
    exact Nat.succ_le_succ (r.2 w mw)

theorem selector_on (c : Case) (q : Query Z) : (inner c).on phoenix.selector q = true := by
  show (SharedTimeline.Example.text (SharedTimeline.askedIn q).cached false false phoenix.selector).getD false = true
  cases (SharedTimeline.askedIn q).cached <;> decide +kernel

/-- **The pipeline on cards stands behind the Phoenix of this server**, one component at a time. -/
theorem alike (c : Case) : Matches stands phoenix (inner c).on (full c).leaves (inner c).leaves ((full c).fetches false) (pair.fetches (inner c)) (fullCrew c) (liveCrew c) where
  first q' q e := by
    have e : q' = q := e
    subst e
    exact asks_alike c (list' := Team.query) (list := Team.query) phoenix.query (fun _ => rfl) (fun _ => rfl) _
  second q' q e := by
    have e : q' = q := e
    subst e
    exact asks_alike c (list' := Team.dependent) (list := Team.dependent) phoenix.dependent (fun _ => rfl) (fun _ => rfl) _
  hydrate q' q _ _ e r := by
    have e : q' = q := e
    subst e
    exact hydrate_alike c _ r
  hydratePost q' q _ _ e r := by
    have e : q' = q := e
    subst e
    exact late_alike c _ r
  sourceOn k _ q' q e := by
    have e : q' = q := e
    subst e
    exact Sim.pure rfl
  join q' q e := by
    have e : q' = q := e
    subst e
    exact sim_known ((works_obeyed (full c) false).join _ _) (joined c _ _)
  filterOn k _ q' q e := by
    have e : q' = q := e
    subst e
    exact Sim.pure rfl
  filter _ _ _ _ _ _ _ _ _ r := Sim.pure (kept (Nat.zero_le _) r)
  filtered _ _ cs' cs _ r := by
    show ∃ n, n + _ ≤ rounds ∧ Same n cs' cs
    exact ⟨0, by rw [Nat.zero_add]; exact List.length_filter_le _ _, r⟩
  scorerOn k _ q' q e := by
    have e : q' = q := e
    subst e
    exact Sim.pure rfl
  scorer k _ _ q' q _ _ _ e r := by
    have e : q' = q := e
    subst e
    obtain ⟨n, room, r⟩ := r
    exact scorer_alike c k _ room r
  selectorOn q' q e := by
    have e : q' = q := e
    subst e
    exact Sim.pure ⟨selector_on c q', selector_on c q'⟩
  selector _ _ _ _ _ r := by
    obtain ⟨n, room, r⟩ := r
    exact Sim.pure (r.wider (Nat.le_trans (Nat.le_add_right _ _) room))
  lateFilter _ _ _ _ _ _ _ _ _ r := Sim.pure (kept (Nat.le_refl _) r)
  telemetry _ _ _ := Sim.pure trivial
  spawn _ _ := Sim.pure trivial

/-! ## The request -/

abbrev live (c : Case) := SharedTimeline.liveLinked U (server c)

/-- The parsed `execute_stages` on cards. -/
def onCards (c : Case) (q : Query Z) := StageProof.run (composed (phoenix.leaves (full c).flag (full c).leaves) (phoenix.fetches ((full c).fetches false)) (fullCrew c)) Src.executeStages [.self, .query q] []

/-- **Behind every finished run of the Phoenix of this server there is a finished run on cards**, with the same ids in the same order. -/
theorem behind_cards (c : Case) {h : ServerProof.History Z Built} {q : Query Z} {t : Trace (Query Z) Z Built} {r : Delivery.Result (Query Z) Z} (did : (live c).PhoenixDid h q t r) :
    ∃ r₀ t₀, onCards c q = .ok (ResponseV r₀, []) t₀ ∧ r₀.selected.map Card.id = r.selected.map tid ∧ ∀ x ∈ r₀.selected, x.scored ≤ rounds := by
  have ran : StageProof.run (composed (phoenix.leaves (inner c).flag (inner c).leaves) (phoenix.fetches (pair.fetches (inner c))) (liveCrew c)) Src.executeStages [.self, .query q] [] =
      .ok (ResponseV r, []) t := did.1
  have o := works_obeyed_gives (inner c) false
  obtain ⟨r₀, r₁, t₀, ran₀, e, -, as', as, l, e₀, e₁⟩ := runs (flag' := (full c).flag) (alike c) o.filterOn o.scorerOn o.sourceOn (fun _ => RunnerComposition.sortKeys_sorts)
    (fun _ => RunnerComposition.sortKeys_sorts) (show stands.start q q from rfl) (show stands.moments.same [] [] from trivial) ran
  have same : r.selected = r₁.selected := congrArg selectedIn e
  have l : Same rounds as' as := l
  refine ⟨r₀, t₀, ran₀, ?_, fun x m => ?_⟩
  · rw [e₀, same, e₁, List.map_take, List.map_take, l.1]
  · rw [e₀] at m
    exact l.2 x (List.mem_of_mem_take m)

/-- **A finished For You request with six ordinary posts.** Its method came back, Phoenix ran inside it, a run on cards stands behind that run, and no id is in the feed more often than on the selected cards. -/
theorem finished_behind : ∃ v outs t, OuterComposition.Example.answer { look := .missing } .plain 6 = .ok (v, outs) t ∧
    ∃ (f : ServerProof.Feed Z) (h : ServerProof.History Z Built) (q : Query Z) (t' : Trace (Query Z) Z Built) (r' : Delivery.Result (Query Z) Z) (r₀ : Delivery.Result (Query Z) Card)
        (t₀ : Trace (Query Z) Card Built),
      v = .ok (ServerProof.respondV (PathProof.Method.plain.header (OuterComposition.Example.linked_ { look := .missing }).server OuterComposition.Example.caller) (ServerProof.feedMessage f)) ∧
      tweets f.items = [1, 2, 3, 4, 5, 7] ∧ (live { look := .missing }).PhoenixDid h q t' r' ∧ onCards { look := .missing } q = .ok (ResponseV r₀, []) t₀ ∧
      r₀.selected.map Card.id = r'.selected.map tid ∧ (∀ i, (tweets f.items).count i ≤ (r₀.selected.map Card.id).count i) ∧ r₀.selected ≠ [] := by
  obtain ⟨v, outs, t, done, -, q₁, f, h₁, -, ids, S, shows⟩ := OuterComposition.Example.finished
  refine ⟨v, outs, t, done, ?_⟩
  rcases S.posts.2 with none_ | ⟨u, r, rs, w, t', r', -, -, inner_, -, -, -, -, -, count⟩
  · rw [ids] at none_
    cases none_
  obtain ⟨r₀, t₀, ran, same, -⟩ := behind_cards { look := .missing } inner_
  have few : ∀ i, (tweets f.items).count i ≤ (r₀.selected.map Card.id).count i := fun i => by
    rw [same]
    exact count i
  refine ⟨f, _, _, t', r', r₀, t₀, shows, ids, inner_, ran, same, few, fun none_ => ?_⟩
  have one := few 1
  rw [ids, none_] at one
  exact absurd one (by decide)

/-! ## Without the premises -/

/-- `full` with filters that keep a card only while no scorer wrote to it. -/
def strict (c : Case) : Works (Query Z) Card := { full c with filter := fun _ _ cs => (cs.filter (·.scored == 0), cs.filter (·.scored != 0)) }

/-- **`Matches` is needed.** Three pipelines with the same lists, the same conditions and the same posts from their sources. The first two select one list of ids. In the third the late filters read the
field that the live posts do not have, and it selects nothing. No relation of the live posts to themselves would show that. -/
theorem not_for_free : (((inner {}).pipeline phoenix).execute (OuterComposition.Example.asked none)).selected.map tid = [1, 2, 3, 4, 5, 6, 7] ∧
    (((full {}).pipeline phoenix).execute (OuterComposition.Example.asked none)).selected.map Card.id = [1, 2, 3, 4, 5, 6, 7] ∧
    (((strict {}).pipeline phoenix).execute (OuterComposition.Example.asked none)).selected.map Card.id = [] := by decide +kernel

end PhoenixToFeedProof.Example
