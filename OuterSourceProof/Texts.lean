import OuterSourceProof.Model

/-!
The Rust texts do what `Model.lean` says, for every query and every answer of the clients. So no run is stuck, and a run that ends in a panic or
never completes does so because a client did.
-/
namespace OuterSource
open ForYou
open Bridge (Rs)
set_option maxRecDepth 100000

variable (C : Clients) (a : Asked)

abbrev me : String × Val := ("self", .tag "self")
abbrev asked (a : Asked) : String × Val := ("query", queryV a)

/-- How `each` ends for a predicate. -/
theorem each_bool {γ : Type} {k : γ → Val} {f : Val → M Bool} {g : γ → Bool} {s : St} (cs : List γ) (h : ∀ c ∈ cs, f (k c) s = .ok (g c) s) :
    each f (cs.map k) s = .ok (cs.map g) s := each_run cs h

/-! ## Survey -/

theorem survey_text : sourceOf C a Src.surveySource = (survey C a).done itemsV := by by_kernel

/-! ## Ads -/

theorem seen_ids (s : St) : eachAt (fun x => closureAt (leaf C a) Src.adsRequest 3 [x]) 0 (a.seenIds.map nat) s =
    .ok (a.seenIds.map fun (n : Nat) => .int (i64 n)) s := eachAt_same _ 0 fun _ _ _ => by by_kernel

/-- The closure of `any` in the request of the ads source. -/
theorem signals (gs : List String) (s : St) :
    each (fun x => do match ← closureAt (leaf C a) Src.adsRequest 2 [x] with | .bool b => pure b | _ => stuck) (gs.map .str) s =
      .ok (gs.map fun s => !(s == "")) s := each_bool gs fun _ _ => by by_kernel

theorem adsRequest_text : run (leaf C a) Src.adsRequest [queryV a] = .gave (adsRequest a) := by
  have ids := seen_ids C a
  have sig := signals C a
  cases a with | mk userId requestType clientAppId countryCode languageCode ipAddress userAgent userRoles deviceId mobileDeviceId mobileDeviceAdId clientVersion timeZoneName requestContext cursor seenIds dsp decider history pushedPost
  rcases dsp with _ | ⟨_ | ⟨g, gs⟩, rest⟩
  · cases requestType <;> resume ids <;> by_kernel
  · cases requestType <;> resume ids <;> by_kernel
  · unfold adsRequest
    dsimp only [Dsp.sent]
    cases e : g == ""
    · cases requestType <;> resume e <;> resume ids <;> by_kernel
    · cases requestType <;> resume e <;> resume sig gs <;> resume ids <;> by_kernel

theorem ads_item (v : Val) (s : St) : closureAt (world C a) Src.adsSource 2 [v] s = .ok (madeV { piece := .ad v }) s := by by_kernel

theorem ads_items (l : List Val) (s : St) : eachAt (fun x => closureAt (world C a) Src.adsSource 2 [x]) 0 l s = .ok ((l.map fun v => { piece := .ad v }).map madeV) s := by
  have e := eachAt_same (k := id) (s := s) (f := fun x => closureAt (world C a) Src.adsSource 2 [x]) l 0 fun _ v _ => ads_item C a v _
  rw [List.map_id] at e
  rw [e, List.map_map]; rfl

theorem ads_text : sourceOf C a Src.adsSource = (ads C a).done itemsV := by
  have req := adsRequest_text C a
  unfold ads router
  resume req
  cases hd : a.decider with
  | none =>
    resume hd
    cases h : C.ads (adsRequest a) false with
    | gave r =>
      resume h
      cases r with
      | ok l =>
        resume ads_items C a l { env := [("response", adsV l), ("sr_router_enabled", .bool false), ("request", adsRequest a), asked a, me] }
        by_kernel
      | error e => by_kernel
    | _ => resume h; by_kernel
  | some d =>
    resume hd
    resume hd
    cases h : C.ads (adsRequest a) (d "SR_ROUTER_DECIDER") with
    | gave r =>
      resume h
      cases r with
      | ok l =>
        resume ads_items C a l { env := [("response", adsV l), ("sr_router_enabled", .bool (d "SR_ROUTER_DECIDER")), ("request", adsRequest a), asked a, me] }
        by_kernel
      | error e => by_kernel
    | _ => resume h; by_kernel

/-! ## Who to follow -/

theorem who_entries (hs : List (List ServedEntry)) (s : St) :
    each (fun x => do match ← closureAt (leaf C a) Src.whoExcluded 0 [x] with | .list y => pure y | _ => stuck) (hs.map servedV) s =
      .ok (hs.map (·.map entryV)) s := each_run _ fun _ _ => by by_kernel

theorem who_kinds (es : List ServedEntry) (s : St) :
    each (fun x => do match ← closureAt (leaf C a) Src.whoExcluded 1 [x] with | .bool b => pure (bif b then [x] else []) | _ => stuck) (es.map entryV) s =
      .ok (es.map fun e => bif e.kind == "EntityIdType::WHO_TO_FOLLOW" then [entryV e] else []) s := each_run _ fun _ _ => by by_kernel

theorem who_ids (us : List (Option Int)) (s : St) :
    each (fun x => do match ← closureAt (leaf C a) Src.whoExcluded 3 [x] with | .some y => pure [y] | .none => pure [] | _ => stuck) (us.map userV ++ []) s =
      .ok (us.map fun u => (u.map Val.int).toList) s := by rw [List.append_nil]; exact each_run _ fun u _ => by cases u <;> by_kernel

theorem flat_users (us : List (Option Int)) : (us.map fun u => (u.map Val.int).toList).flatten = (us.filterMap id).map .int := by
  induction us with
  | nil => rfl
  | cons u us ih => cases u <;> simp_all

theorem who_items (es : List ServedEntry) (s : St) :
    each (fun x => do match ← closureAt (leaf C a) Src.whoExcluded 2 [x] with | .list y => pure y | _ => stuck) (es.map entryV) s =
      .ok (es.map fun e => ((e.users.getD []).filterMap id).map .int) s := each_run _ fun e _ => by
  obtain ⟨kind, _ | us⟩ := e
  · by_kernel
  · resume who_ids C a us
    rw [show ((some us).getD []) = us from rfl, ← flat_users]
    by_kernel

theorem flat_history (hs : List (List ServedEntry)) : (hs.map (·.map entryV)).flatten = hs.flatten.map entryV := by rw [List.map_flatten]

theorem kept_kinds (es : List ServedEntry) (p : ServedEntry → Bool) : (es.map fun e => bif p e then [entryV e] else []).flatten = (es.filter p).map entryV := by
  induction es with
  | nil => rfl
  | cons e es ih => cases h : p e <;> simp_all

theorem excluded_text : run (leaf C a) Src.whoExcluded [queryV a] = .gave (.list ((excluded a).map .int)) := by
  have kinds := who_kinds C a a.history.flatten
  have items := who_items C a (a.history.flatten.filter fun e => e.kind == "EntityIdType::WHO_TO_FOLLOW")
  rw [← flat_history] at kinds
  rw [← kept_kinds] at items
  have shape : (excluded a).map Val.int = (((a.history.flatten.filter fun e => e.kind == "EntityIdType::WHO_TO_FOLLOW").map fun e =>
      ((e.users.getD []).filterMap id).map Val.int).flatten).take 200 := by
    rw [excluded, List.map_take, List.map_flatMap, List.flatMap_def]
  rw [shape]
  resume who_entries C a a.history
  resume kinds
  resume items
  by_kernel

theorem whoRequest_text : run (helped C a) Src.whoRequest [queryV a] = .gave (whoRequest a) := by
  resume excluded_text C a
  unfold whoRequest
  cases h : a.requestType <;> resume h <;> by_kernel

theorem who_text : sourceOf C a Src.whoSource = (who C a).done itemsV := by
  have req := whoRequest_text C a
  unfold who
  cases h : C.recommend (whoRequest a) with
  | gave r =>
    resume req
    resume h
    rcases r with e | ⟨us, rest⟩
    · by_kernel
    · cases us <;> by_kernel
  | _ => resume req; resume h; by_kernel

/-! ## Prompts -/

theorem promptsRequest_text : run (leaf C a) Src.promptsRequest [queryV a] = .gave (promptsRequest a) := by
  cases a with | mk userId requestType clientAppId countryCode languageCode ipAddress userAgent userRoles deviceId mobileDeviceId mobileDeviceAdId clientVersion timeZoneName requestContext cursor seenIds dsp decider history pushedPost
  unfold promptsRequest
  cases e : deviceId == "" <;> cases requestType <;> resume e <;> cases userRoles <;> by_kernel

/-- What the closure of the prompts source gives. -/
def promptR (C : Clients) (v : Val) : Val := match C.serialize v with
  | .ok b => .ok (madeV { piece := .prompt b })
  | .error _ => .err (message "PromptsSource: serialization failed: {e}")

theorem prompt_item (v l r : Val) (i : Nat) : let s : St := { env := [("injections", l), ("request", r), asked a, me], turn := i }
    closureAt (world C a) Src.promptsSource 1 [v] s = .ok (promptR C v) s := by
  intro s
  unfold promptR
  cases h : C.serialize v <;> resume h <;> by_kernel

theorem gather_prompts (l : List Val) : gather (l.map (promptR C)) = some (itemsV (serialized C l)) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map_cons, serialized]
    unfold promptR at ih ⊢
    cases C.serialize v with
    | error e => rfl
    | ok b =>
      simp only [gather, ih]
      cases serialized C l <;> rfl

theorem prompts_text : sourceOf C a Src.promptsSource = (prompts C a).done itemsV := by
  have req := promptsRequest_text C a
  unfold prompts
  cases h : C.injections (promptsRequest a) with
  | gave r =>
    resume req
    resume h
    cases r with
    | error e => by_kernel
    | ok l =>
      have e := eachAt_same (k := id) (s := { env := [("injections", .list l), ("request", promptsRequest a), asked a, me] })
        (f := fun x => closureAt (world C a) Src.promptsSource 1 [x]) l 0 fun _ v _ => prompt_item C a v _ _ _
      rw [List.map_id] at e
      resume e
      resume gather_prompts C l
      by_kernel
  | _ => resume req; resume h; by_kernel

end OuterSource
