import QuotePipelineProof.Filters
import QuotePipelineProof.Select

/-!
The steps in one definition, `journey`: each step gets the value that the one before it returned.

**The composition is written here.** It is not the parsed `execute_stages`, and it leaves out steps that that program has. `Filters.lean` and `notes/QuotePipeline.md` say which.
-/
namespace QuotePipelineProof
open Bridge (Val fieldV ctorV)
open Bridge.Machine
open SelectorProof (me)
open RequestPathProof (named)
open LocalValueProof.Witness (pow outside)
open OutcomeProof (Req Cand Built Past M Outside)
open RoundTripProof (configured plainMarks Round World)
open ContentRoundTripProof (Live Trip)
open ContentReplyProof (keys)
open ContentProof (quotedOf)
open FreshQuotesProof (near far freshRequest sending final weight)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## 1. The chain -/

/-- **From the retrieved ids to the result of the selector.** `before` gives the values for the scorer, the parsed `VMRanker` stage runs on them in the network `O`, and the parsed selector runs on what the stage returns.
If a step gives no list, so does the whole. -/
def journey (O : Outside Float) (size : Nat) (found : Bool) (q : Req Float) (b : Built) (st : Val Float) : M Float (Val Float) := fun t =>
  match before found q.enc with
  | none => .stuck "before the scorer"
  | some vs => match OutcomeProof.stageFn O (OutcomeProof.scoreFn O) (OutcomeProof.updateFn O OutcomeProof.Src.update) b.enc q.enc st vs t with
    | .ok (.list ws) t' => selector size [me, q.enc, .list ws, ctorV selectorStage] t'
    | .ok _ _ => .stuck "the scorer gave no list"
    | .panic t' => .panic t'
    | .never t' => .never t'
    | .stuck w => .stuck w

theorem journey_of {O : Outside Float} {size : Nat} {found : Bool} {q : Req Float} {b : Built} {st : Val Float} {t t' : Past Float} {vs ws : List (Val Float)} (h1 : before found q.enc = some vs)
    (h2 : OutcomeProof.stageFn O (OutcomeProof.scoreFn O) (OutcomeProof.updateFn O OutcomeProof.Src.update) b.enc q.enc st vs t = .ok (.list ws) t') :
    journey O size found q b st t = selector size [me, q.enc, .list ws, ctorV selectorStage] t' := by
  unfold journey
  simp only [h1, h2]

/-! ## 2. What the result shows -/

/-- The list in this field of a `SelectResult`. -/
def listIn (name : String) (v : Val Float) : List (Val Float) := match fieldV name v with
  | some (.list vs) => vs
  | _ => []
def quotedIn (v : Val Float) : Nat := match fieldV "quoted_tweet_id" v with
  | some (.some (.int _ n)) => n.toNat
  | _ => 0
def scoreIn (v : Val Float) : Option Float := match fieldV "score" v with
  | some (.some (.flt x)) => some x
  | _ => none
/-- The selected posts, in order: the id and the quoted id, and the score. -/
def picked (v : Val Float) : List (Nat × Nat) := (listIn "selected" v).map fun p => (idOf p, quotedIn p)
def scores (v : Val Float) : List (Option Float) := (listIn "selected" v).map scoreIn
/-- The posts that are not selected, by id. -/
def left (v : Val Float) : List Nat := (listIn "non_selected" v).map idOf

theorem listed (a b : List Seat) : listIn "selected" (TopKProof.resultV (a.map seat.enc) (b.map seat.enc)) = a.map seat.enc ∧
    listIn "non_selected" (TopKProof.resultV (a.map seat.enc) (b.map seat.enc)) = b.map seat.enc := ⟨rfl, rfl⟩
theorem id_in (s : Seat) : idOf (seat.enc s) = s.id := rfl
theorem ids_in (l : List Seat) : (l.map seat.enc).map idOf = l.map Seat.id := by
  rw [List.map_map]
  exact List.map_congr_left fun s _ => id_in s
theorem score_in {s : Seat} {x : Float} (h : s.out.score = some x) : scoreIn (seat.enc s) = some x := by
  have e : fieldV "score" (seat.enc s) = some (OutcomeProof.optV .flt s.out.score) := rfl
  unfold scoreIn
  rw [e, h] <;> rfl

/-- The quoted id of both posts as the selector returns them. -/
def quotedId (found : Bool) : Nat := if found then 99 else 0

/-! ## 3. A server with a config -/

/-- **The two posts, from the retrieved ids to the selected list.** The statement for a reader is `QuotePipeline.two_quotes`. -/
theorem pair_journey (found dedup debias : Bool) (size : Nat) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' v t', Trip (f64 pow) configured outside named plainMarks (query dedup debias) (sending dedup debias) freshRequest (cands found) (asks found) (RankerOutcome.defaults outside)
        b st t o R rows cs' t' ∧
      journey (Live (f64 pow) configured outside named plainMarks) size found (query dedup debias) b st t = .ok v t' ∧
      (keys R).map quotedOf = (if found && (dedup || debias) then [99, 99] else [0, 0]) ∧ (valued found o R).scores = [final 0, final 1] ∧
      rows.map (·.id) = [1, 2] ∧ rows.map (·.score) = [final 0, second found dedup debias] ∧
      listIn "selected" v = cs'.map Cand.enc ∧ picked v = [(1, quotedId found), (2, quotedId found)] ∧ scores v = [some (final 0), some (second found dedup debias)] ∧ left v = [] := by
  obtain ⟨o, R, rows, x, y, t', r, k, n, i, s, hx, hy, -, -⟩ := pair_trip found dedup debias {} b st t
  have order : ranked (placed found x y) = placed found x y := ranked_same (List.pairwise_pair.mpr (by
    show (f64 pow).le (key _) (key _) = true
    rw [key_near hx, key_far hy]
    cases e : (found && (dedup || debias)) with
    | false => rw [second_off e]; exact compared.1.1
    | true => rw [second_on e]; exact compared.1.2.1))
  have clean : ∀ s ∈ placed found x y, (f64 pow).nan (key s) = false := by
    intro s m
    simp only [placed, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [key_near hx]; exact compared.2.2.1
    · rw [key_far hy]; exact second_clean found dedup debias
  have pick := selected size dedup debias {} (placed found x y) (placed_plain found x y) clean (show (2 : Nat) < 99 by decide) t'
  rw [order] at pick
  refine ⟨o, R, rows, _, _, t', r, (journey_of (before_is found dedup debias) r.run).trans pick, k, n, i, s, ?_, ?_, ?_, rfl⟩
  · show (placed found x y).map seat.enc = ((placed found x y).map Seat.cand).map Cand.enc
    rw [List.map_map] <;> rfl
  · cases found <;> rfl
  · show [scoreIn (seat.enc ⟨near (f64 pow), quoteOf found, from_ inside found, x⟩), scoreIn (seat.enc ⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩)] = _
    rw [score_in (s := ⟨near (f64 pow), quoteOf found, from_ inside found, x⟩) hx, score_in (s := ⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩) hy]

/-! ## 4. A server without a config -/

/-- **The same at a server without a config.** The scores come back as they were sent, and post 2 is first. -/
theorem plain_journey (found dedup debias : Bool) (size : Nat) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' v t', Round (f64 pow) unconfigured outside named plainMarks (query dedup debias) (sending dedup debias) freshRequest (cands found) (asks found) (RankerOutcome.defaults outside)
        b st t o R rows cs' t' ∧
      journey (World (f64 pow) unconfigured outside named plainMarks) size found (query dedup debias) b st t = .ok v t' ∧
      picked v = [(2, quotedId found), (1, quotedId found)] ∧ scores v = [some (weight 1), some (weight 0)] ∧ left v = [] := by
  obtain ⟨o, R, rows, x, y, t', r, hx, hy⟩ := plain_trip found dedup debias {} b st t
  have clean : ∀ s ∈ placed found x y, (f64 pow).nan (key s) = false := by
    intro s m
    simp only [placed, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [key_near hx]; exact compared.2.2.2.2.1
    · rw [key_far hy]; exact compared.2.2.2.2.2
  have st' := SelectorOrder.descending_stable (SelectorOrder.f64_laws pow) key (placed found x y) clean
  have order : ranked (placed found x y) = [⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩, ⟨near (f64 pow), quoteOf found, from_ inside found, x⟩] :=
    turned (r := SelectorProof.desc (f64 pow) key) st'.perm st'.ordered (by
      show (f64 pow).le (key _) (key _) = false
      rw [key_near hx, key_far hy]
      exact compared.2.1) (fun e => absurd (show (1 : Nat) = 2 from congrArg Seat.id e) (by decide))
  have pick := selected size dedup debias {} (placed found x y) (placed_plain found x y) clean (show (2 : Nat) < 99 by decide) t'
  rw [order] at pick
  refine ⟨o, R, rows, _, _, t', r, (journey_of (before_is found dedup debias) r.run).trans pick, ?_, ?_, rfl⟩
  · cases found <;> rfl
  · show [scoreIn (seat.enc ⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩), scoreIn (seat.enc ⟨near (f64 pow), quoteOf found, from_ inside found, x⟩)] = _
    rw [score_in (s := ⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩) hy, score_in (s := ⟨near (f64 pow), quoteOf found, from_ inside found, x⟩) hx]

/-! ## 5. One post too many -/

/-- **The two posts as this scorer run left them, and 49 made-up posts with the score 0.1.** The parsed selector takes 50 of the 51. Post 2 is the one that is left out if its score is 0. If it kept its score, another
one is. The 49 did not go through the filters or the scorer. -/
theorem crowded (found dedup debias : Bool) (size : Nat) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' v t', Trip (f64 pow) configured outside named plainMarks (query dedup debias) (sending dedup debias) freshRequest (cands found) (asks found) (RankerOutcome.defaults outside)
        b st t o R rows cs' t' ∧
      cs'.map Cand.score = [some (final 0), some (second found dedup debias)] ∧
      selector size [me, (query dedup debias).enc, .list (cs'.map Cand.enc ++ ((List.range 49).map filler).map seat.enc), ctorV selectorStage] t' = .ok v t' ∧
      left v = (if found && (dedup || debias) then [2] else [51]) ∧ (2 ∈ (picked v).map (·.1) ↔ (found && (dedup || debias)) = false) := by
  obtain ⟨o, R, rows, x, y, t', r, -, -, -, -, hx, hy, -, -⟩ := pair_trip found dedup debias {} b st t
  have pick := selected size dedup debias {} (crowd found x y) (crowd_plain found x y) (crowd_clean hx hy compared.2.2.1 (second_clean found dedup debias))
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (crowd_length found x y)) (show (51 : Nat) < 99 by decide)) t'
  have same : ((crowd found x y).map Seat.cand).map Cand.enc = ((placed found x y).map Seat.cand).map Cand.enc ++ ((List.range 49).map filler).map seat.enc := by
    unfold crowd
    rw [List.map_append, List.map_append]
    refine congrArg (fun l => ((placed found x y).map Seat.cand).map Cand.enc ++ l) ?_
    exact List.map_map
  rw [same] at pick
  have cut := crowd_cut (found := found) hx (y := y)
  have ids : ∀ l : List Seat, ((l.map seat.enc).map fun p => (idOf p, quotedIn p)).map (·.1) = l.map Seat.id := fun l => by
    rw [List.map_map]
    exact ids_in l
  have gone : left (TopKProof.resultV (((ranked (crowd found x y)).take 50).map seat.enc) (((ranked (crowd found x y)).drop 50).map seat.enc)) = ((ranked (crowd found x y)).drop 50).map Seat.id := by
    unfold left
    rw [(listed _ _).2, ids_in]
  have kept : (picked (TopKProof.resultV (((ranked (crowd found x y)).take 50).map seat.enc) (((ranked (crowd found x y)).drop 50).map seat.enc))).map (·.1) = ((ranked (crowd found x y)).take 50).map Seat.id := by
    unfold picked
    rw [(listed _ _).1, ids]
  refine ⟨o, R, rows, _, _, t', r, ?_, pick, ?_, ?_⟩
  · show [x.score, y.score] = _
    rw [hx, hy]
  · rw [gone]
    cases e : (found && (dedup || debias)) with
    | false => rw [second_off e] at hy; exact (cut.2 hy).2
    | true => rw [second_on e] at hy; exact (cut.1 hy).2
  · rw [kept]
    cases e : (found && (dedup || debias)) with
    | false =>
      rw [second_off e] at hy
      rw [(cut.2 hy).1]
      exact ⟨fun _ => rfl, fun _ => by decide⟩
    | true =>
      rw [second_on e] at hy
      exact ⟨fun m => absurd m (cut.1 hy).1, fun h => nomatch h⟩

end QuotePipelineProof
