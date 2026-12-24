import PhoenixWitnessProof.Clash
import PhoenixWitnessProof.Finished

/-!
# A For You request with X's Phoenix texts behind it

`PhoenixToFeed.request_to_feed` has one premise about Phoenix, `Behind`: each component of the live Phoenix does on `Entry.Candidate` what X's text does on the full post. That file shows no request with posts
that meets it. Here is one.

1. `replayed`: **take any Phoenix on full posts with X's texts for the 27 filters, the five scorers and the selector.** Let its calls on one request not look at earlier calls, and let the kernel check that they
   come back (`Replays`). Then `Behind` holds for a server whose Phoenix leaves the reduced posts that these calls left, at every moment and for every query;
2. `finished`: with the seven unscored posts of `ActivePhoenix`, a For You request comes back with the ordinary posts 3 and 2. Every premise of `request_to_feed` holds, `Behind` among them, and so does every
   condition of `PhoenixSelection` on the posts;
3. `what_it_does`: seven posts arrive, four pass the filters, the selector puts them in another order, and the late filters leave two;
4. `active_has_no_match`: the components of `ActivePhoenix` themselves cannot stand behind a live Phoenix. They have `VideoFilter` on and `AncestorVideoFilter` off, and both ask for `exclude_videos`.

**The Phoenix of this server is made up.** It follows a script, and the script is read off the calls of X's texts on the full posts. It does not run these texts on `Entry.Candidate`. So `Behind` can be met,
and `request_to_feed` is not empty. It does not follow that X's server meets it: that is still a premise. `notes/PhoenixWitness.md` lists what is supplied and what is not run.

The texts are from xai-org/x-algorithm at 706805eb64838b32149655d53aad106794f71122, under Apache-2.0. No text is new here: they come with the files that this one imports.
-/
namespace PhoenixWitness
open PhoenixWitnessProof
open PhoenixToFeedProof
open ServerProof (Query History tweets)
open WiringProof (Built Works phoenix)
open PathProof (Method)
open OuterComposition.Example (U Z Case caller)
open ActivePhoenixProof.Examples (active)

/-- **A Phoenix that replays a run on full posts has that run behind it.**

`c` has X's texts for the filters, the scorers and the selector, as `PhoenixSelection` asks (`Full.Sound`, a part of `Replays`). `Replays` is about single calls of its components on the one request `c.q₀`: they do not
look at earlier calls, each is on when its parsed `enable` says so for a request without cached posts, and `walk c p` is `true`. `walk` calls them one after another and compares what each leaves with `p`.

`server o p` is the server of `OuterComposition`, with a Phoenix that plays `p` on `Entry.Candidate`. The relation `stands c p` says more than `Behind` asks. At each stage the live posts are, one by one, the
reductions of the full ones: id, author, repost, reply, score, network and ancestors.

That the two runs agree, or that the run on full posts comes back, is not assumed. But this also shows how little `Behind` says about a server: whatever the texts do on one request, some Phoenix has it behind it. -/
theorem replayed {c : FullSide} {p : Script} (f : Replays c p) (o : Case) (h : History Z Built) (q : Query Z) : Behind U (server o p) h q c (stands c p) := PhoenixWitnessProof.replayed f o h q

/-- **The premises are met by the texts on seven posts.** `whole active` has X's texts for the 27 filters, the five scorers and the selector. The script is computed from its calls. -/
theorem active_replays : Replays (whole active) played := PhoenixWitnessProof.active_replays

/-- **What the texts do with the seven posts**, as the script has it. The filters remove a copy, a second repost of one post and a repost from outside the network. The selector puts the last two first. The filter for visibility
removes 4, and the one for conversations removes 1, because 3 answers it. No post has a score when it arrives, and each has one when the selector gets it. -/
theorem what_it_does : played.arrived.map Note.id = [2, 1, 30, 1, 5, 3, 4] ∧ (played.turn phoenix.selector).map Note.id = [3, 4, 2, 1] ∧
    (phoenix.postFilters.filter isOn).map (fun k => (k.type, (played.turn k).map Note.id)) = [("VFFilter", [3, 2, 1]), ("AncillaryVFFilter", [3, 2, 1]), ("DedupConversationFilter", [3, 2])] ∧
    (played.arrived.all fun n => n.score.isNone) = true ∧ ((played.turn phoenix.selector).all fun n => n.score.isSome) = true :=
  ⟨active_script.1, active_script.2.1, active_script.2.2, active_scores.1, active_scores.2⟩

/-- **A finished For You request with the ordinary posts 3 and 2, and X's Phoenix texts behind it.**

`answer` is `get_for_you_feed` from its text, on the server that plays the script. It came back, and its response shows the feed `f`. By `request_to_feed` this feed has an `Origin`: one run of Phoenix, and behind it
one finished run of the parsed `execute_stages` with X's texts for the 27 filters, five scorers and the selector on full posts. That run selected the same ids. `Explained` has the lists of that run, and says
that no id is twice in the feed, that each is from its response, had one of the first 50 places and was hydrated, and that nothing was refilled. No condition is left open.

The posts, the predictions, the rows of the ranker, the value model, the verdicts, the answers of 19 filters and all clients are supplied. -/
theorem finished : ∃ v outs t, answer = .ok (v, outs) t ∧ ∃ (f : ServerProof.Feed Z) (h : History Z Built) (q : Query Z),
    v = .ok (ServerProof.respondV (Method.plain.header live.server caller) (ServerProof.feedMessage f)) ∧ tweets f.items = [3, 2] ∧
    Origin U (server outside played) (fun _ _ => whole active) h q f ∧
    ∃ r₀ t₀, (whole active).run = .ok (StageProof.ResponseV r₀, []) t₀ ∧ r₀.selected.map tweetOf = (tweets f.items).map some ∧ Explained active (tweets f.items) := PhoenixWitnessProof.finished

/-- **An interface that cannot be met.** `ActivePhoenixProof.Examples.live active` are the components of `ActivePhoenix`. Let a relation `S` relate the query of that request to a live query, at moments that belong
together, and let the store of the live query have a Boolean `exclude_videos`. Then `S` does not match them with the live Phoenix. Upstream, `VideoFilter` and
`AncestorVideoFilter` both ask for that field alone. In `ActivePhoenix` a written list has the first on, and the parsed text has the second off. So its components need other conditions before they can stand behind a server, and `whole` has them. Nothing in `ActivePhoenix` is wrong by this: it is about one run on full posts, and no filter that this changes removes a post there. -/
theorem active_has_no_match {Q C : Type} {S : Stands (AttachProof.Query Float) (Bridge.Val Float) Q C} {W : Works Q C} {F' : StageProof.Fetches (AttachProof.Query Float) (Bridge.Val Float) Built}
    {F : StageProof.Fetches Q C Built} {H' : RunnerProof.Crew (AttachProof.Query Float) (Bridge.Val Float) Built} {H : RunnerProof.Crew Q C Built}
    (m : Matches S phoenix W.on (ActivePhoenixProof.Examples.live active) W.leaves F' F H' H) {q : Q} (r : S.query active.query q)
    {h' : StageProof.Trace (AttachProof.Query Float) (Bridge.Val Float) Built} {h : StageProof.Trace Q C Built} (now : S.moments.same h' h) {b : Bool}
    (field : (W.store q).field "exclude_videos" = .ofBool b) : False := PhoenixWitnessProof.active_has_no_match m r now field

end PhoenixWitness
