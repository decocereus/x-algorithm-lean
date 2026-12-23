import OuterSourceProof.Model

/-!
`frames::requests` and `frames::collect`, and the two sources between them, do what `Model.lean` says.
-/
namespace OuterSource
open ForYou
open Bridge (Rs)
set_option maxRecDepth 100000

variable (C : Clients) (a : Asked)

/-! ## `collect` -/

/-- A fetched pair as the text sees it. -/
def requestV (r : Request) : Val := .struct "FrameRequest" [("frame", frameV r.frame), ("occurrence", nat r.occurrence), ("fetch_route", .str r.route)]
def payloadsV (p : Request × Payload) : Val := .tup [requestV p.1, result (opt payloadV) p.2]

/-- The variables of `collect` during its first loop: the items and the failed routes. -/
def collecting (component : String) (l : Val) (s : List Made × List String) : St :=
  { env := [("failed_routes", .list (s.2.map .str)), ("items", .list (s.1.map madeV)), ("fetched", l), ("component", .str component)] }

def collectStep (s : List Made × List String) (p : Request × Payload) : List Made × List String :=
  (s.1 ++ (kept p).toList, s.2 ++ (failed p).toList)

theorem collect_round (component : String) (l : Val) (s : List Made × List String) (p : Request × Payload) :
    inBlock (loopAt (leaf C a) Src.collectFrames 0 (payloadsV p)) (collecting component l s) = .ok () (collecting component l (collectStep s p)) := by
  obtain ⟨items, routes⟩ := s
  obtain ⟨r, e | _ | ⟨p, h⟩⟩ := p
  · unfold collectStep collecting kept failed
    simp only [Option.toList_none, List.append_nil, Option.toList_some, List.map_append]
    by_kernel
  · unfold collectStep collecting kept failed
    simp only [Option.toList_none, List.append_nil]
    by_kernel
  · unfold collectStep collecting kept failed
    cases e : p == "" <;> simp only [e, Bool.cond_true, Bool.cond_false, Option.toList_none, List.append_nil, Option.toList_some, List.map_append] <;> resume e <;> by_kernel

theorem collect_fold (l : List (Request × Payload)) (s : List Made × List String) :
    l.foldl collectStep s = (s.1 ++ l.filterMap kept, s.2 ++ l.filterMap failed) := by
  induction l generalizing s with
  | nil => simp
  | cons p l ih => rw [List.foldl_cons, ih]; cases h : kept p <;> cases h' : failed p <;> simp [collectStep, h, h']

theorem metric_round (component : String) (l m : Val) (s : List Made × List String) (route : String) :
    let e : St := { env := ("metric", m) :: ("receiver", .tag "receiver") :: (collecting component l s).env }
    inBlock (loopAt (leaf C a) Src.collectFrames 1 (.str route)) e = .ok () e := by by_kernel

theorem collect_text (component : String) (l : List (Request × Payload)) :
    run (leaf C a) Src.collectFrames [.str component, .list (l.map payloadsV)] = .gave (itemsV (collected l)) := by
  have first := loop_run (k := payloadsV) (body := loopAt (leaf C a) Src.collectFrames 0) (collecting component (.list (l.map payloadsV))) collectStep l
    (fun s p _ => collect_round C a component _ s p) ([], [])
  rw [collect_fold] at first
  simp only [List.nil_append] at first
  unfold collected
  cases hf : l.filterMap failed with
  | nil => rw [hf] at first; resume first; by_kernel
  | cons f fs =>
    rw [hf] at first
    resume first
    cases hs : C.stats with
    | false =>
      resume hs
      cases hk : l.filterMap kept <;> by_kernel
    | true =>
      resume hs
      have second := loop_run (k := Val.str) (body := loopAt (leaf C a) Src.collectFrames 1)
        (fun _ : Unit => { env := ("metric", message "{component}.payload_failed") :: ("receiver", .tag "receiver") ::
          (collecting component (.list (l.map payloadsV)) (l.filterMap kept, f :: fs)).env }) (fun u _ => u) (f :: fs)
        (fun _ r _ => metric_round C a component _ _ _ r) ()
      resume second
      cases hk : l.filterMap kept <;> by_kernel

/-! ## `requests` -/

/-- Which of the two functions the sources pass, and which frames it takes. -/
inductive Via | strato | jetfuel
def Via.name : Via → String | .strato => "via_strato" | .jetfuel => "via_jetfuel"
def Via.takes : Via → Frame → Bool | .strato, f => f.height.isNone | .jetfuel, f => f.height.isSome

/-- A frame and an occurrence. -/
def pairV (p : Frame × Nat) : Val := .tup [frameV p.1, nat p.2]

/-- The variables of `requests` during its loops. -/
def wanting (via : Via) (w : List (Frame × Nat)) : St :=
  { env := [("wanted", .list (w.map pairV)), ("include", .tag via.name), ("query", queryV a)] }

theorem takes (via : Via) (fs : List Frame) (s : St) (h : s.env = [("include", .tag via.name), ("query", queryV a)] ∨ s = wanting a via []) :
    each (fun x => do match ← closureAt (leaf C a) Src.frameRequests 0 [x] with | .bool b => pure (bif b then [x] else []) | _ => stuck) (fs.map frameV) s =
      .ok (fs.map fun f => bif via.takes f then [frameV f] else []) s := by
  rcases h with h | rfl
  · obtain ⟨env, outer, turn⟩ := s
    dsimp only at h
    subst h
    refine each_run _ fun f _ => ?_
    obtain ⟨route, _ | height, d, i, p⟩ := f <;> cases via <;> by_kernel
  · refine each_run _ fun f _ => ?_
    obtain ⟨route, _ | height, d, i, p⟩ := f <;> cases via <;> by_kernel

theorem taken (fs : List Frame) (p : Frame → Bool) : (fs.map fun f => bif p f then [frameV f] else []).flatten = (fs.filter p).map frameV := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases h : p f <;> simp_all

/-- One occurrence. -/
theorem occurrence_round (via : Via) (f : Frame) (w : List (Frame × Nat)) (n : Nat) :
    let e (w : List (Frame × Nat)) : St := { wanting a via w with env := ("frame", frameV f) :: (wanting a via w).env }
    inBlock (loopAt (leaf C a) Src.frameRequests 1 (nat n)) (e w) = .ok () (e (w ++ [(f, n % 4294967296)])) := by
  intro e
  unfold e wanting
  rw [List.map_append]
  by_kernel

/-- One frame: all of its occurrences. -/
theorem frame_round (via : Via) (w : List (Frame × Nat)) (f : Frame) :
    inBlock (loopAt (leaf C a) Src.frameRequests 0 (frameV f)) (wanting a via w) =
      .ok () (wanting a via (w ++ (List.range (C.occurrences f.placement)).map fun n => (f, n % 4294967296))) := by
  have inner := loop_run (k := nat) (body := loopAt (leaf C a) Src.frameRequests 1)
    (fun w => { wanting a via w with env := ("frame", frameV f) :: (wanting a via w).env }) (fun w n => w ++ [(f, n % 4294967296)])
    (List.range (C.occurrences f.placement)) (fun w n _ => occurrence_round C a via f w n) w
  have fold : ∀ (ns : List Nat) (w : List (Frame × Nat)), ns.foldl (fun w n => w ++ [(f, n % 4294967296)]) w = w ++ ns.map fun n => (f, n % 4294967296) := by
    intro ns
    induction ns with
    | nil => simp
    | cons n ns ih => intro w; rw [List.foldl_cons, ih]; simp
  rw [fold] at inner
  obtain ⟨route, height, d, i, p⟩ := f
  cases p <;> resume inner <;> by_kernel

/-- The key of the sort. -/
def sortKey (p : Frame × Nat) : Bool × Int := (recurs p.1.placement, (p.2 : Int))

theorem keys (via : Via) (l : List (Frame × Nat)) :
    each (fun v => do let k ← closureAt (leaf C a) Src.frameRequests 1 [v]; let k ← lift (keyOf k); pure (k, v)) (l.map pairV) (wanting a via l) =
      .ok (l.map fun p => (sortKey p, pairV p)) (wanting a via l) := each_run _ fun p _ => by
  obtain ⟨⟨route, height, d, i, p⟩, n⟩ := p
  cases p <;> by_kernel

theorem insertKey_map {α β : Type} (f : α → β) (x : (Bool × Int) × α) (l : List ((Bool × Int) × α)) :
    insertKey (x.1, f x.2) (l.map fun p => (p.1, f p.2)) = (insertKey x l).map fun p => (p.1, f p.2) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.map_cons, insertKey, ih]; split <;> rfl

theorem sortKeys_map {α β : Type} (f : α → β) (l : List ((Bool × Int) × α)) : sortKeys (l.map fun p => (p.1, f p.2)) = (sortKeys l).map fun p => (p.1, f p.2) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sortKeys, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, insertKey_map]

theorem request_item (via : Via) (l : List (Frame × Nat)) (i : Nat) (p : Frame × Nat) :
    closureAt (leaf C a) Src.frameRequests 2 [pairV p] { wanting a via l with turn := i } =
      .ok (requestV ⟨p.1, p.2, routeOf C p.1 p.2⟩) { wanting a via l with turn := i } := by
  obtain ⟨⟨route, height, d, i, p⟩, n⟩ := p
  rcases p with r | s | ⟨f, e, _ | _⟩
  · by_kernel
  · by_kernel
  · by_kernel
  · unfold routeOf
    dsimp only
    cases h : C.resume route <;> resume h <;> by_kernel

/-- The occurrences of every frame, in the order of `eligible`. -/
def gathered (C : Clients) (via : Frame → Bool) : List (Frame × Nat) :=
  (C.eligible.filter via).flatMap fun f => (List.range (C.occurrences f.placement)).map fun n => (f, n % 4294967296)

theorem wanted_eq (via : Frame → Bool) : wanted C via = ((sortKeys ((gathered C via).map fun p => (sortKey p, p))).map (·.2)).take 8 := rfl

theorem gather_fold (fs : List Frame) (w : List (Frame × Nat)) :
    fs.foldl (fun w f => w ++ (List.range (C.occurrences f.placement)).map fun n => (f, n % 4294967296)) w =
      w ++ fs.flatMap fun f => (List.range (C.occurrences f.placement)).map fun n => (f, n % 4294967296) := by
  induction fs generalizing w with
  | nil => simp
  | cons f fs ih => rw [List.foldl_cons, ih]; simp

theorem requests_text (via : Via) : run (leaf C a) Src.frameRequests [queryV a, .tag via.name] = .gave (.list ((requests C via.takes).map requestV)) := by
  have rounds := loop_run (k := frameV) (body := loopAt (leaf C a) Src.frameRequests 0) (wanting a via)
    (fun w f => w ++ (List.range (C.occurrences f.placement)).map fun n => (f, n % 4294967296)) (C.eligible.filter via.takes)
    (fun w f _ => frame_round C a via w f) []
  rw [← taken, gather_fold, List.nil_append] at rounds
  have sorted := keys C a via (gathered C via.takes)
  have values : ((sortKeys ((gathered C via.takes).map fun p => (sortKey p, pairV p))).map (·.2)).take 8 = (wanted C via.takes).map pairV := by
    have e := sortKeys_map pairV ((gathered C via.takes).map fun p => (sortKey p, p))
    rw [List.map_map] at e
    rw [wanted_eq, List.map_take, List.map_map]
    refine congrArg (List.take 8) ?_
    refine (congrArg (List.map (·.2)) e).trans ?_
    rw [List.map_map]; rfl
  have made := eachAt_same (k := pairV) (f := fun x => closureAt (leaf C a) Src.frameRequests 2 [x]) (s := wanting a via (wanted C via.takes)) (wanted C via.takes) 0
    fun i p _ => request_item C a via _ i p
  unfold wanting at made
  rw [← values] at made
  resume takes C a via C.eligible _ (.inr rfl)
  resume rounds
  resume sorted
  resume made
  unfold requests
  rw [List.map_map]
  by_kernel

/-! ## The two sources -/

/-- `join_all` over futures that each give a pair. -/
theorem joined_all {α : Type} (f : α → Val) (cs : List (Call α)) : joined (cs.map (Call.future f)) = some ((all cs).future fun l => .list (l.map f)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, joined, ih, all]
    cases c <;> cases all cs <;> rfl

/-- One future of the Strato source. -/
def stratoAsk (i : Nat) (r : Request) : Call Payload := (C.strato i r.route C.viewer).then fun
  | .ok p => .gave (.ok p)
  | .error e => .gave (.error (said e))

/-- One future of the direct source. -/
def directAsk (i : Nat) (r : Request) : Call Payload := (C.jetfuel i r.route (viewOf a)).then fun
  | .ok p => .gave (.ok (p.map fun p => (p, r.frame.height.getD 0)))
  | .error e => .gave (.error (said e))

theorem strato_future (i : Nat) (r : Request) :
    let s : St := { env := [("viewer", C.viewer), ("viewer", C.viewer), ("query", queryV a), ("self", .tag "self")], turn := i }
    closureAt (world C a) Src.frameSource 0 [requestV r] s = .ok (((stratoAsk C i r).then fun p => .gave (r, p)).future payloadsV) s := by
  intro s
  cases h : C.strato i r.route C.viewer with
  | gave p =>
    simp only [stratoAsk, h, Call.then]
    resume h
    revert h
    rcases p with e | _ | p <;> intro _
    · cases e <;> by_kernel
    all_goals by_kernel
  | _ => simp only [stratoAsk, h, Call.then]; resume h; by_kernel

theorem direct_future (i : Nat) (r : Request) (hr : r.frame.height.isSome) :
    let s : St := { env := [("view", viewOf a), ("view", viewOf a), ("query", queryV a), ("self", .tag "self")], turn := i }
    closureAt (world C a) Src.directSource 0 [requestV r] s = .ok (((directAsk C a i r).then fun p => .gave (r, p)).future payloadsV) s := by
  intro s
  obtain ⟨⟨route, _ | height, d, k, p⟩, n, route'⟩ := r
  · cases hr
  · cases h : C.jetfuel i route' (viewOf a) with
    | gave p =>
    simp only [directAsk, h, Call.then]
    resume h
    revert h
    rcases p with e | _ | p <;> intro _
    · cases e <;> by_kernel
    all_goals by_kernel
    | _ => simp only [directAsk, h, Call.then]; resume h; by_kernel

/-- What is asked for passed the test. -/
theorem requests_take {via : Frame → Bool} {r : Request} (m : r ∈ requests C via) : via r.frame = true := by
  obtain ⟨p, mp, rfl⟩ := List.mem_map.1 (show r ∈ (wanted C via).map _ from m)
  rw [wanted_eq] at mp
  have mp := List.mem_of_mem_take mp
  obtain ⟨x, mx, rfl⟩ := List.mem_map.1 mp
  have mem : ∀ {α : Type} (l : List ((Bool × Int) × α)) (y), y ∈ sortKeys l → y ∈ l := by
    intro α l
    induction l with
    | nil => intro y m; exact m
    | cons x l ih =>
      have ins : ∀ (l : List ((Bool × Int) × α)) (y), y ∈ insertKey x l → y = x ∨ y ∈ l := by
        intro l
        induction l with
        | nil => intro y m; exact .inl (List.mem_singleton.1 m)
        | cons z l ih' =>
          intro y m
          unfold insertKey at m
          split at m
          · exact List.mem_cons.1 m
          · rcases List.mem_cons.1 m with rfl | m
            · exact .inr List.mem_cons_self
            · exact (ih' y m).imp id (List.mem_cons_of_mem _)
      intro y m
      rcases ins _ y m with rfl | m
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih y m)
  have mx := mem _ _ mx
  obtain ⟨p, mg, rfl⟩ := List.mem_map.1 mx
  obtain ⟨f, mf, mn⟩ := List.mem_flatMap.1 mg
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 mn
  exact (List.mem_filter.1 mf).2

/-- The answers of all requests, as futures. -/
theorem futures (rs : List Request) (ask : Nat → Request → Call Payload) :
    joined (rs.mapIdx fun i r => ((ask (0 + i) r).then fun p => Call.gave (r, p)).future payloadsV) =
      some ((all (rs.mapIdx fun i r => (ask i r).then fun p => .gave (r, p))).future fun l => .list (l.map payloadsV)) := by
  rw [← joined_all]
  refine congrArg joined (List.ext_getElem? fun i => ?_)
  simp only [Nat.zero_add, List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  rfl

theorem strato_text : sourceOf C a Src.frameSource = (strato C a).done itemsV := by
  have made := eachAt_run (k := requestV) (f := fun x => closureAt (world C a) Src.frameSource 0 [x])
    (s := { env := [("viewer", C.viewer), ("viewer", C.viewer), ("query", queryV a), ("self", .tag "self")] })
    (requests C Via.strato.takes) 0 fun i r _ => strato_future C a i r
  have joins := futures (requests C Via.strato.takes) (stratoAsk C)
  show _ = (answered (requests C Via.strato.takes) (stratoAsk C)).done itemsV
  unfold answered
  cases h : all ((requests C Via.strato.takes).mapIdx fun i r => (stratoAsk C i r).then fun p => .gave (r, p)) with
  | gave l =>
    have last := collect_text C a "JetfuelFrameSource" l
    rw [h] at joins
    simp only [Call.then]
    cases e : collected l <;> rw [e] at last <;> resume requests_text C a .strato <;> resume made <;> resume joins <;> resume last <;> by_kernel
  | _ => rw [h] at joins; resume requests_text C a .strato; resume made; resume joins; by_kernel

theorem direct_text : sourceOf C a Src.directSource = (direct C a).done itemsV := by
  have made := eachAt_run (k := requestV) (f := fun x => closureAt (world C a) Src.directSource 0 [x])
    (s := { env := [("view", viewOf a), ("view", viewOf a), ("query", queryV a), ("self", .tag "self")] })
    (requests C Via.jetfuel.takes) 0 fun i r m => direct_future C a i r (requests_take C m)
  have joins := futures (requests C Via.jetfuel.takes) (directAsk C a)
  show _ = (answered (requests C Via.jetfuel.takes) (directAsk C a)).done itemsV
  unfold answered
  cases h : all ((requests C Via.jetfuel.takes).mapIdx fun i r => (directAsk C a i r).then fun p => .gave (r, p)) with
  | gave l =>
    have last := collect_text C a "JetfuelDirectFrameSource" l
    rw [h] at joins
    simp only [Call.then]
    cases e : collected l <;> rw [e] at last <;> resume requests_text C a .jetfuel <;> resume made <;> resume joins <;> resume last <;> by_kernel
  | _ => rw [h] at joins; resume requests_text C a .jetfuel; resume made; resume joins; by_kernel

end OuterSource
