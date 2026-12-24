import QuotePipelineProof.Scorer
import PageProof.Stage
import TopKSelection

/-!
The parsed `Selector::run` and `TopKScoreSelector::select` on posts as the scorer leaves them.

`selected` is the run on any list of `Seat`. Then come the two posts of the example, and the same two posts beside 49 others. The scores of the 49 are given and do not come from the scorer. They show what a score of 0
does once there are more posts than places.
-/
namespace QuotePipelineProof
open Bridge (Val Arg)
open Bridge.Machine
open SelectorProof (me descending)
open LocalValueProof.Witness (pow liked)
open OutcomeProof (Cand Past Fn)
open FreshQuotesProof (near far final weight)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## 1. The run -/

/-- What `select` gets from outside. The library sorts are the sorts of `PageProof/Kernel.lean`, which keep the contracts. The carousel is off, so its scoring is never asked. -/
def top (size : Nat) : TopKProof.World Float where
  sel := { fm := f64 pow, size := size, fuel := 99, score := SelectorOrder.scoreMeth (f64 pow), stable := PageProof.isortV, unstable := PageProof.isortV }
  scoring _ := .unit
  carouselScore _ s := .ok (.flt 0) s
/-- Statistics and tracing that answer. There is no statistics receiver. -/
def quiet : TopKProof.Probes Float := ⟨fun _ => some "TopKScoreSelector", fun _ => some "TopKScoreSelector", fun _ => some [], fun _ => some (), fun _ => some [], fun _ => some (),
  fun _ => some none, fun _ => some [], fun _ => some (), fun _ => some ()⟩
/-- **The parsed `Selector::run` around the parsed `select`.** `size` is the size of a `PostCandidate`, on which the kind of sort depends. -/
def selector (size : Nat) : Fn Float := PageProof.asScore (quiet.run (f64 pow) (top size).select)
abbrev selectorStage : String := "PipelineStage::Selector"

/-- What the selector sorts by. A missing score counts as negative infinity. -/
def key (s : Seat) : Float := TopKProof.scoreOf (f64 pow) (seat.post s)
theorem key_of {s : Seat} {v : Float} (h : s.out.score = some v) : key s = v := by
  show s.out.score.getD _ = v
  rw [h] <;> rfl
/-- Highest score first, and equal scores in the order of the list. -/
def ranked (seats : List Seat) : List Seat := descending (f64 pow) key seats
/-- The post is for the carousel only, so it cannot take one of the places. -/
def aside (s : Seat) : Bool := TopKProof.carouselOnly ({} : TopKProof.Request Float) (seat.post s)

theorem as_score {run : List (Arg Float) → Bridge.Env Float → Bridge.Res Float (Val Float)} {vs : List (Val Float)} {v : Val Float} {e : Bridge.Env Float} (r : run (vs.map .val) [] = .ok v e) (h : Past Float) :
    PageProof.asScore run vs h = .ok v h := by
  unfold PageProof.asScore
  rw [r]

/-- **What the parsed selector returns for the values of any such posts**: the first 50 by score, and the others. There is no lower limit for a score. -/
theorem selected (size : Nat) (dedup debias : Bool) (habits : Habits) (seats : List Seat) (plain : ∀ s ∈ seats, aside s = false) (clean : ∀ s ∈ seats, (f64 pow).nan (key s) = false) (small : seats.length < 99)
    (h : Past Float) : selector size [me, (query dedup debias habits).enc, .list ((seats.map Seat.cand).map Cand.enc), Bridge.ctorV selectorStage] h =
      .ok (TopKProof.resultV (((ranked seats).take 50).map seat.enc) (((ranked seats).drop 50).map seat.enc)) h := by
  have rivals : FiveProof.rivals seat ({} : TopKProof.Request Float) seats = seats := List.filter_eq_self.mpr fun s m => by
    show (!aside s) = true
    rw [plain s m] <;> rfl
  have none' : seats.filter (fun s => TopKProof.carouselOnly ({} : TopKProof.Request Float) (seat.post s)) = [] := List.filter_eq_nil_iff.mpr fun s m => by
    show ¬ aside s = true
    rw [plain s m]
    exact Bool.false_ne_true
  have sorts : ∀ s, (top size).sel.sort [.val me, .val (.list ((FiveProof.rivals seat ({} : TopKProof.Request Float) seats).map seat.enc))] s = .ok (.list ((ranked seats).map seat.enc)) s := fun s => by
    rw [rivals]
    exact (SelectorOrder.sort_source (L := (top size).sel) (enc := seat.enc) (score := key) s (SelectorOrder.f64_laws pow) PageProof.kernel_contracts.1 PageProof.kernel_contracts.2.1
      (FiveProof.lens_scored seat (top size).sel rfl) seats clean small).1
  have parts : FiveProof.chosen seat ({} : TopKProof.Request Float) (top size).sel.fm (fun _ => (0 : Float)) (ranked seats) seats = ((ranked seats).take 50, (ranked seats).drop 50) := by
    unfold FiveProof.chosen FiveProof.rest
    rw [none']
    refine Prod.ext ?_ ?_
    · exact List.append_nil _
    · exact List.append_nil _
  have run := TopKProof.run_eq quiet (f64 pow) selectorStage (top size).select (fieldsOf (query dedup debias habits).enc) (seats.map seat.enc) (((ranked seats).take 50).map seat.enc) (((ranked seats).drop 50).map seat.enc) []
    (TopKSelection.count64 pow (by simp only [List.length_map, List.length_take]; omega)) (fun s => by
      have x := FiveProof.select_sorted seat (query_wants dedup debias habits) (T := top size) (score := fun _ => (0 : Float)) ⟨rfl, fun _ _ => rfl⟩ (TopKSelection.total64 pow) PageProof.kernel_contracts.1
        seats (ranked seats) s sorts
      rw [parts] at x
      exact x)
  have run : quiet.run (f64 pow) (top size).select [.val me, .val (.struct "ScoredPostsQuery" (fieldsOf (query dedup debias habits).enc)), .val (.list (seats.map seat.enc)), .val (Bridge.ctorV selectorStage)] [] =
      .ok (TopKProof.resultV (((ranked seats).take 50).map seat.enc) (((ranked seats).drop 50).map seat.enc)) [] := run.trans rfl
  have same : (seats.map Seat.cand).map Cand.enc = seats.map seat.enc := by rw [List.map_map] <;> rfl
  rw [same]
  exact as_score (vs := [me, .struct "ScoredPostsQuery" (fieldsOf (query dedup debias habits).enc), .list (seats.map seat.enc), Bridge.ctorV selectorStage]) run h

/-! ## 2. Orders -/

/-- A list that is in order stays as it is. -/
theorem ranked_same {seats : List Seat} (o : seats.Pairwise fun a b => (f64 pow).le (key b) (key a) = true) : ranked seats = seats := List.mergeSort_of_pairwise o

/-- Two posts of which the second has the higher score are turned. -/
theorem turned {C : Type} {r : C → C → Bool} {x y : C} {l : List C} (p : l.Perm [x, y]) (o : l.Pairwise fun a b => r a b = true) (n : r x y = false) (ne : x ≠ y) : l = [y, x] := by
  have len := p.length_eq
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · exact absurd (show (0 : Nat) = 2 from len) (by decide)
  · exact absurd (show (1 : Nat) = 2 from len) (by decide)
  · have ab : r a b = true := (List.pairwise_cons.mp o).1 b List.mem_cons_self
    have ha : a = x ∨ a = y := by simpa using p.mem_iff.mp (show a ∈ [a, b] from List.mem_cons_self)
    have hb : b = x ∨ b = y := by simpa using p.mem_iff.mp (show b ∈ [a, b] from List.mem_cons_of_mem a List.mem_cons_self)
    have nd : a ≠ b := by
      have two : [x, y].Nodup := List.pairwise_pair.mpr ne
      exact List.pairwise_pair.mp (p.nodup_iff.mpr two)
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) nd
    · rw [ha, hb, n] at ab; cases ab
    · rw [ha, hb]
    · exact absurd (ha.trans hb.symm) nd
  · have len : l.length + 1 + 1 + 1 = 2 := len
    omega

/-- **Of `n + 1` posts the one that is strictly behind each other one is not among the first `n`**, and it is the only one that is not. -/
theorem last_out {C : Type} {r : C → C → Bool} {l cs : List C} {z : C} {n : Nat} (p : l.Perm cs) (o : l.Pairwise fun a b => r a b = true) (nd : cs.Nodup) (len : cs.length = n + 1) (hz : z ∈ cs)
    (low : ∀ c ∈ cs, c ≠ z → r z c = false) : z ∉ l.take n ∧ l.drop n = [z] := by
  have nd' := p.nodup_iff.mpr nd
  have split := List.take_append_drop n l
  have one : (l.drop n).length = 1 := by rw [List.length_drop, p.length_eq, len]; omega
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp one
  have wm : w ∈ cs := p.mem_iff.mp (List.mem_of_mem_drop (i := n) (by rw [hw]; exact List.mem_cons_self))
  have zl := p.mem_iff.mpr hz
  rw [← split, hw] at o nd' zl
  have out : z ∉ l.take n := fun m => by
    have a := (List.pairwise_append.mp o).2.2 z m w List.mem_cons_self
    have b := (List.nodup_append.mp nd').2.2 z m w List.mem_cons_self
    rw [low w wm b.symm] at a
    cases a
  refine ⟨out, ?_⟩
  rcases List.mem_append.mp zl with m | m
  · exact absurd m out
  · rw [hw, List.mem_singleton.mp m]

/-! ## 3. The two posts, and 49 others -/

theorem placed_plain (found : Bool) (x y : Cand Float) : ∀ s ∈ placed found x y, aside s = false := by
  intro s m
  simp only [placed, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> rfl

/-- **A made-up post with the score 0.1**, which is given. Its id is `n + 3`. -/
def filler (n : Nat) : Seat := ⟨liked (f64 pow) (n + 3) (n + 100) 10, {}, from_ inside false,
  { post := { tweet_id := 0, author_id := 0 }, score := some ((f64 pow).lit 1 1), quality := ({} : RequestPathProof.Quality).enc }⟩
/-- **One post more than there are places**: the two posts as the scorer left them, and 49 others. -/
def crowd (found : Bool) (x y : Cand Float) : List Seat := placed found x y ++ (List.range 49).map filler

theorem crowd_length (found : Bool) (x y : Cand Float) : (crowd found x y).length = 51 := by
  unfold crowd
  rw [List.length_append, List.length_map, List.length_range] <;> rfl
theorem crowd_ids (found : Bool) (x y : Cand Float) : ((crowd found x y).map Seat.id).Nodup := by
  have e : (crowd found x y).map Seat.id = [1, 2] ++ ((List.range 49).map filler).map Seat.id := by unfold crowd; rw [List.map_append] <;> rfl
  rw [e]
  decide +kernel
theorem crowd_once (found : Bool) (x y : Cand Float) : (crowd found x y).Nodup := List.Pairwise.of_map Seat.id (fun _ _ ne e => ne (congrArg Seat.id e)) (crowd_ids found x y)
theorem in_crowd {found : Bool} {x y : Cand Float} {s : Seat} (m : s ∈ crowd found x y) :
    s = ⟨near (f64 pow), quoteOf found, from_ inside found, x⟩ ∨ s = ⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩ ∨ ∃ n, s = filler n := by
  unfold crowd at m
  rcases List.mem_append.mp m with m | m
  · simp only [placed, List.mem_cons, List.not_mem_nil, or_false] at m
    exact m.elim .inl fun e => .inr (.inl e)
  · obtain ⟨n, -, e⟩ := List.mem_map.mp m
    exact .inr (.inr ⟨n, e.symm⟩)
theorem crowd_plain (found : Bool) (x y : Cand Float) : ∀ s ∈ crowd found x y, aside s = false := by
  intro s m
  rcases in_crowd m with rfl | rfl | ⟨n, rfl⟩ <;> rfl

theorem key_near {found : Bool} {x : Cand Float} {v : Float} (h : x.score = some v) : key ⟨near (f64 pow), quoteOf found, from_ inside found, x⟩ = v := key_of (s := ⟨near (f64 pow), quoteOf found, from_ inside found, x⟩) h
theorem key_far {found : Bool} {y : Cand Float} {v : Float} (h : y.score = some v) : key ⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩ = v := key_of (s := ⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩) h
theorem key_filler (n : Nat) : key (filler n) = (f64 pow).lit 1 1 := key_of (s := filler n) rfl

theorem crowd_clean {found : Bool} {x y : Cand Float} {u v : Float} (hx : x.score = some u) (hy : y.score = some v) (nu : (f64 pow).nan u = false) (nv : (f64 pow).nan v = false) :
    ∀ s ∈ crowd found x y, (f64 pow).nan (key s) = false := by
  intro s m
  rcases in_crowd m with rfl | rfl | ⟨n, rfl⟩
  · rw [key_near hx]; exact nu
  · rw [key_far hy]; exact nv
  · rw [key_filler]; exact constants.2.1

/-- **Which of the 51 is left out.** With the score 0 it is post 2. With the score that the value model gave, it is the last of the others. -/
theorem crowd_cut {found : Bool} {x y : Cand Float} (hx : x.score = some (final 0)) :
    (y.score = some ((f64 pow).lit 0 1) → 2 ∉ ((ranked (crowd found x y)).take 50).map Seat.id ∧ ((ranked (crowd found x y)).drop 50).map Seat.id = [2]) ∧
    (y.score = some (final 1) → ((ranked (crowd found x y)).take 50).map Seat.id = (List.range 50).map (· + 1) ∧ ((ranked (crowd found x y)).drop 50).map Seat.id = [51]) := by
  constructor
  · intro hy
    have st := SelectorOrder.descending_stable (SelectorOrder.f64_laws pow) key (crowd found x y) (crowd_clean hx hy compared.2.2.1 constants.1)
    have cut := last_out (r := SelectorProof.desc (f64 pow) key) (z := ⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩) (n := 50) st.perm st.ordered (crowd_once found x y) (crowd_length found x y)
      (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by
        intro c m ne
        show (f64 pow).le (key c) (key _) = false
        rw [key_far hy]
        rcases in_crowd m with rfl | rfl | ⟨n, rfl⟩
        · rw [key_near hx]; exact compared.1.2.2.1
        · exact absurd rfl ne
        · rw [key_filler]; exact constants.2.2.1)
    have rest : (ranked (crowd found x y)).drop 50 = [⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩] := cut.2
    refine ⟨fun two => ?_, by rw [rest] <;> rfl⟩
    -- the ids differ, and post 2 is behind the cut
    have ids : ((ranked (crowd found x y)).map Seat.id).Nodup := (st.perm.map Seat.id).nodup_iff.mpr (crowd_ids found x y)
    rw [← List.take_append_drop 50 (ranked (crowd found x y)), List.map_append, rest] at ids
    exact (List.nodup_append.mp ids).2.2 2 two 2 List.mem_cons_self rfl
  · intro hy
    have order : ranked (crowd found x y) = crowd found x y := ranked_same (by
      show List.Pairwise _ (⟨near (f64 pow), quoteOf found, from_ inside found, x⟩ :: ⟨far (f64 pow), quoteOf found, from_ retrieval found, y⟩ :: (List.range 49).map filler)
      refine List.Pairwise.cons (fun s m => ?_) (List.Pairwise.cons (fun s m => ?_) (List.pairwise_map.mpr (List.pairwise_of_forall fun a b => ?_)))
      · rw [key_near hx]
        rcases List.mem_cons.mp m with rfl | m
        · rw [key_far hy]; exact compared.1.1
        · obtain ⟨n, -, rfl⟩ := List.mem_map.mp m
          rw [key_filler]; exact compared.1.2.2.2.1
      · rw [key_far hy]
        obtain ⟨n, -, rfl⟩ := List.mem_map.mp m
        rw [key_filler]; exact compared.1.2.2.2.2
      · rw [key_filler, key_filler]; exact constants.2.2.2)
    rw [order]
    exact ⟨by same_run, by same_run⟩

end QuotePipelineProof
