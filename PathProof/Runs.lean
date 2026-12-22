import PathProof.Chain

/-!
The assumptions of `Site.Sound` can be met. `Site.running` takes any components for both pipelines and joins them for
real: the first source of For You runs its text, and that runs Phoenix. If no hydrator panics, both pipelines come back.
-/
namespace PathProof
open ServerProof HandlerProof WiringProof
open ForYou
open StageRunner (Returns Ensures inTurn inTurn_contract)
open RunnerProof (Gives composed)
open RunnerComposition (sortKeys sortKeys_sorts)
variable {X : Type}

/-! ## Reading the reply of the source -/

/-- A feed item as the source wrote it, with its position. -/
def readItem (s : Site X) : V X → Option (FeedItem X)
  | .struct _ [(_, .int p), (_, .some (.con _ (.ext x)))] => some ⟨p, .post (s.post x)⟩
  | .struct _ [(_, .int p), (_, .some (.con _ (.struct _ [(_, vs)])))] => (asExts vs).map fun vs => ⟨p, .other (s.carousel vs)⟩
  | _ => none

def readReply (s : Site X) : V X → Option (Option (List (FeedItem X)))
  | .ok (.list vs) => (vs.mapM (readItem s)).map some
  | .err _ => some none
  | _ => none

theorem read_reply (s : Site X) (r : Option (List (Fed X))) : readReply s (replyV r) = some (r.map (·.map s.item)) := by
  cases r with
  | none => rfl
  | some fs =>
    have : (fs.map fedV).mapM (readItem s) = some (fs.map s.item) := by
      induction fs with
      | nil => rfl
      | cons f fs ih => cases f <;> simp [fedV, readItem, ih, asExts_enc, Site.item]
    simp only [replyV, readReply, this, Option.map_some]

/-! ## The join -/

/-- The components answer and no task is cancelled. -/
def calmRun {Q C : Type} (W : Works Q C) : Run Q C := ⟨W.leaves, W.fetches false, fun _ => { unstable := sortKeys }, fun _ => false⟩

namespace Site
variable (s : Site X)

/-- The first source, run from `text`. -/
def fromText (text : Bridge.Rs) (h : History X Built) (q : Query X) :
    StageProof.M (Query X) (FeedItem X) Built (Option (List (FeedItem X))) := fun _ =>
  match ServerProof.run (outerWorld s.posts s.ads text 5) Src.sourceRun [self s.posts, queryV q, .tag "PipelineStage::Source"] h with
  | .ok (v, []) _ => match readReply s v with | some r => .ok r [] | none => .stuck
  | .panic _ => .panic []
  | .never _ => .never []
  | _ => .stuck

/-- One future of the join. `ScoredPostsSource` runs `text`, which is `Src.source` except in the negative controls. -/
def ask (text : Bridge.Rs) (h : History X Built) :
    StageProof.Val (Query X) (FeedItem X) Built → StageProof.M (Query X) (FeedItem X) Built (Option (List (FeedItem X)))
  | .fut (.comp .source k) _ [.query q, t] => StageProof.call ⟨.comp .source k, "run", [.query q, t]⟩ <|
    if k = scoredPosts then s.fromText text h q else pure ((s.outer h).source k q)
  | _ => StageProof.panic

/-- Phoenix with components that answer. -/
def calmInner : Site X := { s with innerRun := fun h => calmRun (s.inner h) }

/-- **Both pipelines with components that answer**, and the source between them. -/
def running (text : Bridge.Rs := Src.source) : Site X := { s.calmInner with
  outerRun := fun h => { calmRun (s.outer h) with
    fetches := { (s.outer h).fetches false with join := inTurn (s.calmInner.ask text h) false } } }

variable {s}

theorem ask_gives (h : History X Built) (v : StageProof.Val (Query X) (FeedItem X) Built) :
    Ensures (s.calmInner.ask Src.source h v) fun r => ∀ k q, v = StageProof.sourceCall q k →
      Answer₁ (s.outer h) scoredPosts (fun q r => ∃ u, s.running.SourceGives (h ++ u) q r) k q r := by
  unfold ask
  split
  · next k _ q t =>
    refine .call _ fun h' r t' e => ?_
    rintro k' q' v'
    injection v' with a _ b
    injection a with _ a
    injection b with b _
    injection b with b
    subst a b
    split at e
    · next first =>
      refine ⟨fun _ => ⟨[], ?_⟩, fun ne => absurd first ne⟩
      rw [List.append_nil]
      unfold fromText at e
      have text := source_text (s := s.calmInner) 0 q
      show s.calmInner.SourceGives h q r
      unfold SourceGives
      rw [text] at e ⊢
      unfold gives at e ⊢
      split at e
      · next v t'' e' =>
        obtain ⟨a, t1, t2, ran, made, rfl⟩ := ok_bind.mp e'
        obtain ⟨pair, rfl⟩ := ok_pure.mp made
        obtain rfl : replyV a = v := congrArg Prod.fst pair
        rw [read_reply] at e
        injection e with e _
        exact ⟨a, _, e', e.symm⟩
      all_goals cases e
    · next first =>
      injection e with e _
      exact ⟨fun eq => absurd eq first, fun _ => e.symm⟩
  · intro _ _ _ e; cases e

/-- **`Sound` can be met**, for every choice of the components. Only the switch has to be the one of the text. -/
theorem running_sound (enable : ∀ h q, (s.outer h).on scoredPosts q = !s.ads.only q) : s.running.Sound where
  outer h := { works_obeyed_gives (s.outer h) false with join := fun _ _ _ _ _ e => by cases e }
  inner h := works_obeyed_gives (s.inner h) false
  join h := inTurn_contract _ _ (ask_gives h) false
  enable h q := by rw [enable_source]; show _ = ServerProof.Out.ok (V.bool ((s.outer h).on scoredPosts q), []) []; rw [enable]; rfl
  outerSorts _ _ := sortKeys_sorts
  innerSorts _ _ := sortKeys_sorts

/-! ## It comes back -/

theorem postsOf_ok {T : Servers X Built} {q : Query X} {h : History X Built}
    (inner : ∃ f t, T.stages .phoenix q (h ++ [.call (stagesCall .phoenix q)]) = .ok f t) : ∃ r t, T.postsOf q h = .ok r t := by
  obtain ⟨f, t, e⟩ := inner
  unfold Servers.postsOf
  split
  · exact ⟨_, _, rfl⟩
  · have ask : T.ask .phoenix q h = .ok f ([.call (stagesCall .phoenix q)] ++ t) := by
      show (T.stages .phoenix q _).after _ = _
      rw [e]; rfl
    have traced : ∃ r t, T.traced .phoenix q h = .ok r t := by
      unfold Servers.traced
      rw [Services.bind_ok ask, Services.bind_ok (Services.observed_ok _ _ _)]
      exact ⟨_, _, rfl⟩
    obtain ⟨r, t, e⟩ := traced
    rw [Services.bind_ok e]
    exact ⟨_, _, rfl⟩

theorem source_returns (inner : ∀ h, Calm (s.inner h) phoenix) (h : History X Built) (q : Query X) :
    ∃ is, Returns (s.calmInner.fromText Src.source h q) (some is) := by
  have phoenix_ok : ∃ f t, s.calmInner.posts.stages .phoenix q (h ++ [.call (stagesCall .phoenix q)]) = .ok f t := by
    change ∃ f t, s.calmInner.phoenixStages q _ = .ok f t
    generalize h ++ [Event.call (stagesCall Pipe.phoenix q)] = h'
    obtain ⟨before, e⟩ := wired_delivery (works_obeyed (s.inner h') false) (sched := fun _ => { unstable := sortKeys }) (dropped := fun _ => false)
      (fun _ => sortKeys_sorts) (inner h') (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) q []
    have e : (s.calmInner.innerRun h').text (s.calmInner.inner h') phoenix q = _ := e
    unfold phoenixStages
    rw [e]
    exact ⟨_, _, rfl⟩
  obtain ⟨r, t, e⟩ := postsOf_ok phoenix_ok
  have text := source_text (s := s.calmInner) 0 q
  have ran : ServerProof.run (outerWorld s.calmInner.posts s.calmInner.ads Src.source 5) Src.sourceRun
      [self s.calmInner.posts, queryV q, .tag "PipelineStage::Source"] h = .ok (replyV (some (fedOf r)), []) t := by
    rw [text, gives, bind_assoc, Services.bind_ok e]
    show ServerProof.Out.ok _ (t ++ []) = _
    rw [List.append_nil]
  refine ⟨(fedOf r).map s.item, fun h' => ⟨[], ?_⟩⟩
  unfold fromText
  rw [ran]
  simp only [read_reply]
  rfl

/-- **Both pipelines come back.** -/
theorem running_returns (inner : ∀ h, Calm (s.inner h) phoenix) (outer : ∀ h, Calm (s.outer h) forYou) (q : Query X) (h : History X Built) :
    ∃ r t, s.running.server.stages q h = .ok r t := by
  let gave q := Classical.choose (source_returns inner h q)
  have gives_ : ∀ q, Returns (s.calmInner.fromText Src.source h q) (some (gave q)) := fun q => Classical.choose_spec (source_returns inner h q)
  let W : Works (Query X) (FeedItem X) := { s.outer h with source := fun k q => if k = scoredPosts then some (gave q) else (s.outer h).source k q }
  have each : ∀ (ks : List Built) q, Returns (StageProof.each (s.calmInner.ask Src.source h) (ks.map (StageProof.sourceCall q))) (ks.map (W.source · q)) := by
    intro ks q
    induction ks with
    | nil => exact .pure _
    | cons k ks ih =>
      refine (Returns.call _ ?_).bind (ih.bind (.pure _))
      show Returns _ (if k = scoredPosts then some (gave q) else (s.outer h).source k q)
      split
      · exact gives_ q
      · exact .pure _
  have o : Obeys Returns W (s.running.outerRun h).leaves (s.running.outerRun h).fetches :=
    { works_obeyed (s.outer h) false with join := each }
  obtain ⟨before, e⟩ := wired_delivery (w := forYou) o (sched := fun _ => { unstable := sortKeys }) (dropped := fun _ => false)
    (fun _ => sortKeys_sorts) ⟨(outer h).query, (outer h).hydrators⟩ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) q []
  change ∃ r t, s.running.forYouStages q h = .ok r t
  unfold forYouStages onRunner
  have e : StageProof.run (composed (forYou.leaves (s.running.outer h).flag (s.running.outerRun h).leaves) (forYou.fetches (s.running.outerRun h).fetches)
    ((s.running.outer h).crew forYou (s.running.outerRun h).sched (s.running.outerRun h).dropped)) StageProof.Src.executeStages [.self, .query q] [] = _ := e
  rw [e]
  exact ⟨_, _, rfl⟩

end Site
end PathProof
