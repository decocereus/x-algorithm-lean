import ReplyProof.Feed
import ReplyProof.Runs
import ReplyProof.Changed

/-!
# The replies that `ThunderSource` saves and `FollowingRepliedUsersHydrator` reads

`ForYouPath.shared_path` runs both pipelines for components that share state, but it does not say that a component reads
what another one wrote. Here it is for one cell of the query that Phoenix uses in this way, `in_network_replies`:

1. what the two bodies do with it, from their texts and for all inputs;
2. when they run, from the texts of `enable`, and that nothing else writes the field of the candidate;
3. that in a request which ended the hydrator read what the source had written in that request, because the join of the
   sources comes first and nobody writes in between;
4. the same from the gRPC request to the posts of the For You response.

A *face* is a user id in `following_replied_user_ids` of a candidate. That is a field of the answer. Nothing here says that a
client displays it. `notes/ReplyContext.md` says what is assumed and what is missing.
-/
namespace ReplyContext
open ReplyProof WiringProof
open StageProof (Trace Leaves Fetches)
open HydrationProof (QueryComp)

/-! ## 1. The bodies -/

/-- **`source`.** For every query, answer of Thunder and content of the cell. If posts came, `source` returns their
candidates and saves their replies, unless the cell was set before. If there was an error, it returns that error. If the
call panicked or never ended, `source` does the same. In these cases the cell stays as it was. -/
theorem source_body (o : Outside) (capi : Bool) (q : Asked) (cell : Option (List Reply)) :
    run o.world Src.source [thunder capi, q.val] (cellV cell) = match answered o capi q with
      | .posts ps => .gave (.ok (.list (ps.map (candidateV q)))) (cellV (writeOnce cell (repliesOf ps)))
      | .refused e => .gave (.err e) (cellV cell)
      | .panics => .panicked (cellV cell)
      | .never => .never (cellV cell) := by
  rw [source_run]
  cases answered o capi q <;> rfl

/-- **`hydrate`.** One answer for each candidate, never an error, and the cell stays as it was. An empty cell counts as no
replies. -/
theorem hydrate_body (min max : Int) (hmin : min < two64) (hmax : max < two64) (q : Asked) (cs : List Seen) (cell : Option (List Reply)) :
    run (hydrating min max) Src.hydrate [.unit, q.val, .list (cs.map Seen.val)] (cellV cell) =
      .gave (.list ((faces (Max.max min 0) (Max.max max 0) q.excluded (cell.getD []) 0 cs).map faceV)) (cellV cell) :=
  hydrate_run min max hmin hmax q cs cell

/-- **What the answer for the candidate `i` is.** The first three, by id, of the accounts that replied to it, without those
whom the viewer blocked or muted and without its own author. It gets them if it is a root post, enough such accounts replied,
and fewer than `max` posts before it met these two conditions. Else the list is empty. -/
theorem face_list (min max : Int) (ex : List Int) (rs : List Reply) (cs : List Seen) (i : Nat) :
    (faces min max ex rs 0 cs)[i]? = cs[i]?.map fun c =>
      if eligible min ex rs c ∧ (slotsBefore min ex rs cs i : Int) < max then (othersOf ex rs c).take 3 else [] := by
  simpa using faces_at min max ex rs cs 0 i

/-- **Whose ids.** The accounts in this list, each once, in ascending order of id. So no time, score or follower count decides
which three come first. -/
theorem whose_ids (ex : List Int) (rs : List Reply) (c : Seen) :
    (∀ x, x ∈ othersOf ex rs c ↔ x ∉ ex ∧ x ≠ c.author ∧ ∃ r ∈ rs, r.author = x ∧ r.target = c.tweet) ∧
      (othersOf ex rs c).Pairwise (· < ·) := ⟨fun _ => mem_others, others_ascending ex rs c⟩

/-- **Empty slots.** With a minimum of 0, the published default, a root post without any reply takes a slot. Here it takes the
only one, and the next post gets no ids although 20 replied to it. With a minimum of 1 it does. -/
theorem empty_slots : faces 0 1 [] [⟨20, 2⟩] 0 [{ tweet := 1, author := 10 }, { tweet := 2, author := 10 }] = [[], []] ∧
    faces 1 1 [] [⟨20, 2⟩] 0 [{ tweet := 1, author := 10 }, { tweet := 2, author := 10 }] = [[], [20]] := by decide +kernel

/-! ## 2. When they run, and who writes -/

/-- **The conditions.** The source runs unless there are cached posts. The hydrator runs if at least 1000 accounts follow the
viewer and the switch is on. -/
theorem conditions (capi switch : Bool) (q : Asked) (c : Option Val) :
    run {} Activation.Src.ThunderSource [thunder capi, q.val] c = .gave (.bool !q.cached) c ∧
    run (gate switch) Activation.Src.FollowingRepliedUsersHydrator [.unit, q.val] c =
      .gave (.bool (q.followers.any (fun n => decide (1000 ≤ n)) && switch)) c := ⟨thunder_gate _ _ q c, reader_gate switch _ q c⟩

/-- **The feature is off in this release.** The published default of its switch is `false`. A limit of 0 posts gives every
candidate an empty list. That 0 is the published default of the limit is checked by `checks/ReplyContext.py` and not here. -/
theorem off_by_default : Activation.published "EnableFollowingRepliedUsersFacepile" = some (.ofBool false) ∧
    ∀ (min : Int) (ex : List Int) (rs : List Reply) (cs : List Seen), faces min 0 ex rs 0 cs = cs.map fun _ => [] :=
  ⟨by decide +kernel, fun min ex rs cs => faces_of_zero min 0 (Int.le_refl 0) ex rs cs⟩

/-- **One source and one hydrator, and only in Phoenix.** Of all published `update`, `merge` and `apply` functions only the
`update` of this hydrator writes the field, and none after the selection writes a field that `hydrate` reads. -/
theorem one_of_each : Nonempty (Places phoenix) ∧
    (∀ w ∈ [forYou, rankedFollowing, following, reverseChron, phoenixScores], ∀ k ∈ w.sources, k.type ≠ "ThunderSource") ∧
    (HydrationProof.Published.updates ++ HydrationProof.Published.merges).filter (fun f =>
      !Hydration.spares ["following_replied_user_ids"] (HydrationProof.Fields.updateWrites f)) = [HydrationProof.Published.followingRepliedUsersUpdate] ∧
    (HydrationProof.Published.applies ++ HydrationProof.Published.otherApplies).all (fun f =>
      Hydration.spares ["following_replied_user_ids"] (HydrationProof.Fields.applyWrites f)) = true :=
  ⟨⟨phoenixPlaces⟩, fun w m => (only_phoenix w m).1, one_writer.1, one_writer.2.1⟩

/-! ## 3. In one request -/

section
variable {Q C : Type} {P : Pair Q C}

/-- **What the hydrator finds is what the source left.** For any pipeline with the two in these places, other components as in
`Joined`, and any run that ended. The calls are split at the join of the sources (`Timeline`), and `Told` says what the source
left, that this is what the hydrator found, and which user ids the selected candidates have.

Proved from the runner's text: the join comes first, it is one stretch of calls, and no `ThunderSource` call is outside of it.
Assumed in `Joined.reader`: the hydrator looks at the cell that the calls before it made. The runner gives both of them the
same `&hydrated_query`, and a run of the release's runner tests that this is the same cell. -/
theorem reads_what_was_written {w : Wiring} (pl : Places w) (flag : String → Q → Bool) {on : Built → Q → Bool} {L : Leaves Q C Built} {F : Fetches Q C Built}
    {query : Trace Q C Built → Built → QueryComp Q} {part : Trace Q C Built → Built → Hydration.Part Q C}
    {sched : Trace Q C Built → HydrationProof.Sched Q C} {dropped : Trace Q C Built → Bool}
    (J : P.Joined w on L F part) (o : Conditioned on L F query part) (sorts : (w.crew query part sched dropped).Sorts)
    {q : Q} {t : Trace Q C Built} {r : Delivery.Result Q C} {outs : List (StageProof.Val Q C Built)}
    (done : StageProof.run (RunnerProof.composed (w.leaves flag L) (w.fetches F) (w.crew query part sched dropped)) StageProof.Src.executeStages
      [.self, .query q] [] = .ok (StageProof.ResponseV r, outs) t) :
    ∃ before ran mid rs picked got, Timeline on w L F query part sched dropped q t before ran mid rs picked r ∧
      P.Told r.query before ran mid rs picked r.selected got := by
  obtain ⟨before, ran, mid, rs, picked, T⟩ := timeline J.still o w flag sorts done
  obtain ⟨got, x⟩ := Pair.told J pl o T
  exact ⟨before, ran, mid, rs, picked, got, T, x⟩

/-- **Each face comes from this run.** The query began with an empty cell and the hydrator was on. Then a user id on a selected
candidate `c` is the author of a post `p` that Thunder gave to the source in this run. `p` replies to `c`, and its own candidate
was in the answer of the source. The viewer has not blocked or muted the account, it is not the author of `c`, and `c` is a root
post. There are at most three, each once. Without `on` this is false: see `cached_requests`. -/
theorem face_from_this_request (f : P.Faithful) {q : Q} {before ran mid : Trace Q C Built} {rs : List (Option (List C))} {picked selected : List C}
    {got : Option (List Light)} (T : P.Told q before ran mid rs picked selected got) (new : P.start q = none) (on : P.reads q = true)
    {c : C} (m : c ∈ selected) :
    (P.shown c).length ≤ 3 ∧ (P.shown c).Pairwise (· < ·) ∧ ∀ x ∈ P.shown c,
      x ∉ (P.asked q).excluded ∧ x ≠ (P.seen c).author ∧ (P.seen c).replyTo = none ∧
      ∃ ps answers, got = some ps ∧ rs.head? = some (some answers) ∧
        ∃ p ∈ ps, ∃ target, p.replyTo = some target ∧ u64 target = (P.seen c).tweet ∧ u64 p.author = x ∧
          ∃ a ∈ answers, P.seen a = seenOf p := by
  obtain ⟨i, c₀, hi, same, sh⟩ := T.posts c m
  rw [on, ite_eq_left rfl, Pair.expected, face_list, List.getElem?_map, hi] at sh
  simp only [Option.map_some, Option.some.injEq] at sh
  rw [same]
  split at sh
  · next e =>
    have sub : ∀ x ∈ P.shown c, x ∈ othersOf (P.asked q).excluded ((Pair.leave (P.start q) got).getD []) (P.seen c₀) := fun x h => List.mem_of_mem_take (sh ▸ h)
    refine ⟨by rw [sh, List.length_take]; omega, by rw [sh]; exact (others_ascending _ _ _).sublist (List.take_sublist ..), fun x h => ?_⟩
    obtain ⟨a, b, r, mr, ra, rt⟩ := mem_others.mp (sub x h)
    refine ⟨a, b, by simpa [eligible] using (by simpa [eligible] using e.1 : _ ∧ _).1, ?_⟩
    rw [new] at mr
    cases hg : got with
    | none => rw [hg] at mr; simp [Pair.leave] at mr
    | some ps =>
      rw [hg] at mr
      have src := T.source
      cases hc : (P.asked q).cached with
      | true => rw [hc, ite_eq_left rfl, hg] at src; cases src.1
      | false =>
        rw [hc] at src
        obtain ⟨past, -, -, -, y⟩ := src
        rw [hg] at y
        obtain ⟨p, mp, e⟩ := List.mem_filterMap.mp (show r ∈ repliesOf ps from mr)
        cases ht : p.replyTo with
        | none => rw [ht] at e; cases e
        | some t =>
          rw [ht] at e
          injection e with e
          subst e
          exact ⟨ps, _, rfl, y, p, mp, t, ht, rt, ra, _, List.mem_map.mpr ⟨p, mp, rfl⟩, f.made _ p⟩
  · rw [sh]; exact ⟨by simp, by simp, by simp⟩

/-- **Nothing to read, no ids.** With cached posts, or after an error of Thunder, no selected candidate has a user id, if the
query began with an empty cell and the hydrator is on. It overwrites ids that a cached post brought along. -/
theorem no_faces_without_posts {q : Q} {before ran mid : Trace Q C Built} {rs : List (Option (List C))} {picked selected : List C}
    (T : P.Told q before ran mid rs picked selected none) (new : P.start q = none) (on : P.reads q = true) : ∀ c ∈ selected, P.shown c = [] := by
  intro c m
  obtain ⟨i, c₀, hi, -, sh⟩ := T.posts c m
  rw [on, ite_eq_left rfl, new, Pair.expected, show (Pair.leave none none).getD [] = [] from rfl, faces_of_none, List.map_map, List.getElem?_map, hi] at sh
  exact Option.some.inj sh

/-- **When the hydrator is off, the cell does not matter.** Each candidate keeps the list that it was selected with. For a
cached post that can be the list of an earlier request. -/
theorem off_changes_nothing {q : Q} {before ran mid : Trace Q C Built} {rs : List (Option (List C))} {picked selected : List C}
    {got : Option (List Light)} (T : P.Told q before ran mid rs picked selected got) (off : P.reads q = false) :
    ∀ c ∈ selected, ∃ c₀ ∈ picked, P.seen c = P.seen c₀ ∧ P.shown c = P.shown c₀ := by
  intro c m
  obtain ⟨i, c₀, hi, same, sh⟩ := T.posts c m
  rw [off] at sh
  exact ⟨c₀, List.mem_of_getElem? hi, same, Option.some.inj sh⟩
end

/-! ## 4. From the request to the response -/

section
open PathProof ServerProof HandlerProof
open ForYou
variable {X : Type} {s : Live X} {P : History X Built → Pair (Query X) X}

/-- **The whole path with the cell.** `ForYouPath.shared_path`, for a server whose Phoenix has the two texts in it. The query
that `build` made had an empty cell, and so had the clone that Phoenix got. If the feed is not one of ads only, its first
source gave the posts that Phoenix selected, and `Pair.Fetched` says with `Told` what happened to the cell meanwhile. -/
theorem reply_path (d : s.Sound) (J : Pair.InPhoenix P s) (new : Pair.Fresh P s) (e : Method) (n : Nat) (meta_ : X) (p : Option Entry.ProtoQuery)
    (os : List (String × String)) {h t : History X Built} {v : V X} {outs : List (V X)}
    (done : ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ Refused p err t) ∨
    ∃ p' q f t₀ t₁ t₂, p = some p' ∧ s.server.Admitted p' ((e.given os).getD []) .forYou h q t₀ ∧
      Pair.Delivers P s (e.adapt s.server meta_ p' q) (h ++ t₀) t₁ f ∧
      e.Shows s.server meta_ (e.adapt s.server meta_ p' q) f (h ++ t₀ ++ t₁) v t₂ ∧ t = t₀ ++ t₁ ++ t₂ := by
  rcases ForYouPath.shared_path d e n meta_ p os done with a | ⟨p', q, f, t₀, t₁, t₂, a, b, c, g⟩
  · exact .inl a
  · exact .inr ⟨p', q, f, t₀, t₁, t₂, a, b, Pair.delivers d J new (adapt_blank e s.server meta_ p' (admitted_blank b)) c, g⟩

/-- It says all that `shared_path` says. -/
theorem still_shared_path {q : Query X} {h t : History X Built} {f : Feed X} (x : Pair.Delivers P s q h t f) : s.Delivers q h t f := x.plain

/-- **The assumptions can be met**, for any other components that leave the faces alone. The join asks one source after the
other. -/
theorem met {s : Site X} (f : ∀ h, (P h).Faithful) (enable : ∀ h q, (s.outer h).on scoredPosts q = !s.ads.only q)
    (thunder : ∀ h k q, k.type = "ThunderSource" → (s.inner h).on k q = !((P h).asked q).cached)
    (reader : ∀ h k q, k.type = "FollowingRepliedUsersHydrator" → (s.inner h).on k q = (P h).reads q)
    (others : ∀ h, ∀ k ∈ phoenix.post, k.type ≠ "FollowingRepliedUsersHydrator" → ∀ q cs o,
      ((((s.inner h).hydrator k).comp.apply q cs o).map fun c => ((P h).shown c, (P h).seen c)) = cs.map fun c => ((P h).shown c, (P h).seen c))
    (filters : ∀ h, ∀ k ∈ phoenix.postFilters, ∀ q cs, ∀ c ∈ ((s.inner h).filter k q cs).1, c ∈ cs) :
    (Pair.living P s).Sound ∧ Pair.InPhoenix P (Pair.living P s) := Pair.living_sound f enable thunder reader others filters
end

/-! ## 5. Requests that the kernel runs -/

section
open ReplyProof.Example

/-- **One request with user ids, and three without.** The server meets all assumptions, and its candidates are records with the
types of Rust. Viewer 5 has 1000 followers and gets the ids of who replied to post 1 and post 6. Viewer 6 has 999, for viewer 4
the number is unknown, and viewer 8 has the switch as published. They get the same posts without ids. -/
theorem example_requests : server.Sound ∧ Pair.InPhoenix (fun _ => pair) server ∧ Pair.Fresh (fun _ => pair) server ∧
    request 5 = .posts [(1, [20, 30]), (2, []), (3, []), (4, []), (11, []), (12, []), (5, []), (6, [20]), (13, []), (7, []), (14, []), (9, [])] ∧
    request 6 = bare ∧ request 4 = bare ∧ request 8 = bare := ⟨sound.1, sound.2, fresh, shown, not_shown⟩

/-- **Ids of an earlier request can come back.** Both requests get post 1 from the cache, where it has the user id 20. The
hydrator removes it if it is on. For viewer 12 the switch is as published, and the id is in the response. -/
theorem cached_requests : request 7 = .posts [(1, [])] ∧ request 12 = .posts [(1, [20])] := cached_posts

/-- **The theorems depend on the texts.** Without `set`, or with a `set` before the call, there are no ids. Three changes of the
hydrator give other ids. -/
theorem changed_texts : ({} : Case).faces = some [(1, [20, 30]), (6, [20])] ∧
    ({ source := Edited.noWrite } : Case).faces = some [] ∧ ({ source := Edited.earlyWrite } : Case).faces = some [] ∧
    ({ hydrate := Edited.wrongLimit } : Case).faces = some [(1, [20, 30])] ∧
    ({ hydrate := Edited.withSelf } : Case).faces = some [(1, [10, 20, 30]), (6, [20])] ∧
    ({ map := Edited.withBlocked } : Case).faces = some [(1, [20, 30, 40]), (6, [20])] :=
  ⟨published.2, other_source.2.1, other_source.2.2.2.1, other_hydrate.1, other_hydrate.2.1, other_hydrate.2.2⟩
end

end ReplyContext
