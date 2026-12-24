import OuterCompositionProof.Finished
import PhoenixToFeed
import PhoenixWitnessProof.Lists

/-!
One finished For You request with X's texts behind its Phoenix.

The seven posts of `ActivePhoenixProof.Examples.active` arrive without scores. The kernel calls the texts on them, and `script` writes down what each call left. A server plays the script on `Entry.Candidate`,
and a viewer calls `get_for_you_feed`. No list of ids is given to it: `script (whole active)` is a term, and the kernel computes it.
-/
namespace PhoenixWitnessProof
open ServerProof (Query requestV tweets)
open WiringProof (Built phoenix)
open PathProof (Method)
open SharedTimeline (liveLinked)
open OuterComposition.Example (U Z noReplies world forms caller message postsIn posts_in)
open ActivePhoenixProof.Examples (active)
open PhoenixToFeedProof

/-- What For You gets besides Phoenix: no ads, and one prompt. -/
def outside : OuterComposition.Example.Case := { look := .missing, ads := [] }

/-- What X's texts make of the seven posts. -/
def played : Script := script (whole active)

/-! ## The computations -/

theorem active_agreeing : agreeing active = true := by decide +kernel
/-- **The calls of X's texts come back, and the script is what they leave.** The live posts can follow it: each call keeps some of the notes, or changes only scores. -/
theorem active_walk : walk (whole active) played = true := by decide +kernel

theorem active_replays : Replays (whole active) played := whole_replays active active_agreeing active_walk

/-- **What the script does.** Seven posts arrive. The filters leave four, the selector puts 3 and 4 before 2 and 1, and the late filters leave two. These lists are results of the kernel and no input. -/
theorem active_script : played.arrived.map Note.id = [2, 1, 30, 1, 5, 3, 4] ∧ (played.turn phoenix.selector).map Note.id = [3, 4, 2, 1] ∧
    (phoenix.postFilters.filter isOn).map (fun k => (k.type, (played.turn k).map Note.id)) = [("VFFilter", [3, 2, 1]), ("AncillaryVFFilter", [3, 2, 1]), ("DedupConversationFilter", [3, 2])] := by
  decide +kernel

/-- The live posts have scores only after the scorers. -/
theorem active_scores : (played.arrived.all fun n => n.score.isNone) = true ∧ ((played.turn phoenix.selector).all fun n => n.score.isSome) = true := by decide +kernel

/-! ## The request -/

abbrev live := liveLinked U (server outside played)

/-- `get_for_you_feed` from its text, for viewer 5 and without a pushed post. -/
def answer := OuterComposition.ends U .plain [] (ServerProof.run (live.server.world 6) Method.plain.text [live.server.server, requestV caller (some (message 0)) (Method.plain.given [])] [])

theorem answer_posts : (match answer with | .ok (v, _) _ => postsIn v | _ => none) = some [3, 2] := by decide +kernel

/-- The ids that the texts select in the run of the parsed `execute_stages` on the full posts. -/
def fullIds : Option (List (Option Nat)) := match (whole active).run with
  | .ok (v, _) _ => some ((selectedIn v).map tweetOf)
  | _ => none

theorem full_ids : fullIds = some [some 3, some 2] := by decide +kernel

/-- `PhoenixWitness.finished` explains the statement. -/
theorem finished : ∃ v outs t, answer = .ok (v, outs) t ∧ ∃ (f : ServerProof.Feed Z) (h : ServerProof.History Z Built) (q : Query Z),
    v = .ok (ServerProof.respondV (Method.plain.header live.server caller) (ServerProof.feedMessage f)) ∧ tweets f.items = [3, 2] ∧
    Origin U (server outside played) (fun _ _ => whole active) h q f ∧
    ∃ r₀ t₀, (whole active).run = .ok (StageProof.ResponseV r₀, []) t₀ ∧ r₀.selected.map tweetOf = (tweets f.items).map some ∧ Explained active (tweets f.items) := by
  have ids := answer_posts
  split at ids
  · next v outs t done =>
    obtain ⟨d, T, J, z⟩ := met outside played
    refine ⟨v, outs, t, done, ?_⟩
    rcases PhoenixToFeed.request_to_feed U (fun _ => noReplies) (server outside played) d T J z (c := fun _ _ => whole active) (R := fun _ _ => stands (whole active) played)
      (fun h q _ _ _ => replayed active_replays outside h q) .plain 0 caller (some (message 0)) [] done with ⟨err, rfl, -⟩ | ⟨p, q₀, f, t₀, t₁, t₂, -, -, -, -, shows, from_⟩
    · cases ids
    · have shows : v = .ok (ServerProof.respondV (Method.plain.header live.server caller) (ServerProof.feedMessage f)) := shows
      rw [shows, posts_in] at ids
      have ids : tweets f.items = [3, 2] := Option.some.inj ids
      rcases from_ with none_ | origin
      · rw [ids] at none_
        cases none_
      refine ⟨f, _, _, shows, ids, origin, ?_⟩
      obtain ⟨u, r, rs, w, t', r', -, -, -, -, r₀, u₀, ran, -, -⟩ := origin
      have ran : (whole active).run = .ok (StageProof.ResponseV r₀, []) u₀ := ran
      have those := full_ids
      unfold fullIds at those
      rw [ran] at those
      have those : r₀.selected.map tweetOf = [some 3, some 2] := Option.some.inj those
      have same : r₀.selected.map tweetOf = (tweets f.items).map some := those.trans (congrArg (List.map some) ids).symm
      exact ⟨r₀, u₀, ran, same, explained active (by decide) ran same⟩
  · cases ids

end PhoenixWitnessProof
