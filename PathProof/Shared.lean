import PathProof.State
import PathProof.Example

/-!
Runs for `Live`, so its theorems are about something.

`Live.joined` joins the texts for real, for any Phoenix whose conditions are fixed. Then one request that the kernel runs,
in which `FollowingRepliedUsersHydrator` reads what `ThunderSource` wrote. That is the case that `Site.Sound` leaves out.
-/
namespace PathProof
open ServerProof HandlerProof WiringProof
open ForYou
open StageRunner (Ensures inTurn inTurn_contract)
open RunnerComposition (sortKeys sortKeys_sorts)
open RouteProof (Store)

namespace Live
variable {X : Type} (s : Live X)

/-- The first source, run from `text`. That is `Src.source`, except where checks/ForYouPath.py tries others. -/
def fromText (text : Bridge.Rs) (h : History X Built) (q : Query X) : StageProof.M (Query X) (FeedItem X) Built (Option (List (FeedItem X))) := fun _ =>
  match ServerProof.run (outerWorld s.posts s.ads text 5) Src.sourceRun [self s.posts, queryV q, .tag "PipelineStage::Source"] h with
  | .ok (v, []) _ => match readReply s.toSite v with | some r => .ok r [] | none => .stuck
  | .panic _ => .panic []
  | .never _ => .never []
  | _ => .stuck

def ask (text : Bridge.Rs) (h : History X Built) :
    StageProof.Val (Query X) (FeedItem X) Built → StageProof.M (Query X) (FeedItem X) Built (Option (List (FeedItem X)))
  | .fut (.comp .source k) _ [.query q, t] => StageProof.call ⟨.comp .source k, "run", [.query q, t]⟩ <|
    if k = scoredPosts then s.fromText text h q else pure ((s.outer h).source k q)
  | _ => StageProof.panic

/-- `s` with the components of For You as in `outer`, and with the source between the pipelines. Phoenix stays as it is. -/
def joined (text : Bridge.Rs := Src.source) : Live X := { s with
  outerRun := fun h => { calmRun (s.outer h) with fetches := { (s.outer h).fetches false with join := inTurn (s.ask text h) false } }
  outerQuery := fun h _ => (s.outer h).queryComp, outerPart := fun h _ => (s.outer h).hydrator }

variable {s}

/-- **`Live.Sound` can be met** for every Phoenix whose conditions are fixed, whatever its components do. -/
theorem joined_sound (enable : ∀ h q, (s.outer h).on scoredPosts q = !s.ads.only q)
    (inner : ∀ h, Conditioned (s.inner h).on (s.innerRun h).leaves (s.innerRun h).fetches (s.innerQuery h) (s.innerPart h))
    (sorts : ∀ h, (phoenix.crew (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched (s.innerRun h).dropped).Sorts) : s.joined.Sound where
  outer h :=
    have o := works_obeyed_gives (s.outer h) false
    ⟨o.filterOn, o.scorerOn, o.selectorOn, o.sourceOn, fun _ _ => rfl, fun _ k => withEnable_on _ _⟩
  inner := inner
  join h := by
    refine inTurn_contract _ _ (fun v => ?_) false
    unfold ask
    split
    · next k _ q t =>
      refine .call _ fun h' r t' e => ?_
      intro q' v'
      injection v' with a _ b
      injection a with _ a
      injection b with b _
      injection b with b
      subst a b
      simp only [ite_true] at e
      refine ⟨[], ?_⟩
      rw [List.append_nil]
      unfold fromText at e
      show s.SourceGives h q r
      unfold SourceGives
      have text := Site.source_text_of s.posts s.ads 0 q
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
    · intro _ _ _ e; cases e
  enable h q := by rw [enable_source]; show _ = ServerProof.Out.ok (V.bool ((s.outer h).on scoredPosts q), []) []; rw [enable]; rfl
  outerSorts _ _ := sortKeys_sorts
  innerSorts := sorts

end Live

namespace Example

/-! `FollowingRepliedUsersHydrator` is for viewers with enough followers, under a switch that is off by default. Here
both hold. -/

def replied (k : Built) : Bool := k.type == "FollowingRepliedUsersHydrator"

def facepile : Store := { store false with
  switch := fun p => if p = "EnableFollowingRepliedUsersFacepile" then .ofBool true else (store false).switch p }

def repliedText (more : Bool) (k : Built) : Option Bool := (condition k).bind (facepile.enabled fun _ => .ofBool more)

/-- The components of Phoenix in `Example`, for such a viewer. -/
def followed : Works (Query X) X := { inner none with
  store := fun _ => facepile
  other := fun k q _ => .ofBool (more none k q || replied k)
  on := fun k q => (repliedText (more none k q || replied k) k).getD false
  on_text := fun k c q b h e => by simp only [repliedText, h, Option.bind_some, e, Option.getD_some]
  flag := (inner none).flag
  flag_store := (inner none).flag_store }

/-- Whether `ThunderSource` ran, and so wrote its cell. -/
def written (t : StageProof.Trace (Query X) X Built) : Bool := t.any fun e => match e.who, e.name with
  | .comp .source k, "run" => k.type == "ThunderSource"
  | _, _ => false

/-- The hydrators of Phoenix. `FollowingRepliedUsersHydrator` adds 1000 to a post if it finds the cell written, and 5000
if it is empty. The others pass on what they get. -/
def reading (t : StageProof.Trace (Query X) X Built) (k : Built) : Hydration.Part (Query X) X :=
  if replied k then
    .one { enable := followed.on k, hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c + if written t then 1000 else 5000 }
  else followed.hydrator k

/-- The server of `Example` with this one hydrator. -/
def shared : Live X :=
  { ({ site none with inner := fun _ => followed, innerRun := fun _ => calmRun followed } : Site X).live with
    innerPart := fun _ => reading }.joined

theorem reading_on (t : StageProof.Trace (Query X) X Built) (k : Built) : (reading t k).comp.enable = followed.on k := by
  unfold reading
  split
  · rfl
  · exact withEnable_on _ _

theorem shared_sound : shared.Sound :=
  Live.joined_sound (enabled none)
    (fun _ =>
      have o := works_obeyed_gives followed false
      ⟨o.filterOn, o.scorerOn, o.selectorOn, o.sourceOn, fun _ _ => rfl, fun t k => reading_on t k⟩)
    fun _ _ => sortKeys_sorts

/-- **A request in which one component reads what another one wrote.** The posts 1 and 3 of `ThunderSource` carry its mark. -/
theorem shared_run : got (run (shared.server.world 5) ServerProof.Src.forYouHandler
    [shared.server.server, requestV 1 (some { viewerId := 5 }) none] []) =
      .items [(0, .post 1101), (0, .post 1103), (0, .other 109), (7, .other 70)] := by decide +kernel

/-- **`Site.Sound` does not cover it.** For the same query and posts the hydrator answers in two ways, so no `Works` has it. -/
theorem shared_is_state (W : Works (Query X) X) : ¬ ∀ t k, reading t k = W.hydrator k := by
  intro same
  let k : Built := .made "FollowingRepliedUsersHydrator" "" .nil
  let t : StageProof.Trace (Query X) X Built := [⟨.comp .source (.made "ThunderSource" "" .nil), "run", []⟩]
  have e : reading [] k = reading t k := (same [] k).trans (same t k).symm
  have a : reading [] k = .one { enable := followed.on k, hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c + 5000 } := rfl
  have b : reading t k = .one { enable := followed.on k, hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c + 1000 } := rfl
  rw [a, b] at e
  injection e with e
  have := congrArg (fun h => h.update 0 0) e
  exact absurd this (by decide)

end Example
end PathProof
