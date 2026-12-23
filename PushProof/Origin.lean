import PushProof.Select

/-!
**Where a push item of the feed comes from.** `BlenderSelector::new().run(…)` on any request, any items and any fuel: every `Item::PushToHome` in what it gives holds the payload of an `Item::PushToHome` that
came in (`push_came_in`). So with none in, none comes out (`no_push_made`).
-/
namespace PushProof
open BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type}

/-- The payload of a push item that came in. -/
def CameIn (R : Reads X) (cs : List (FeedItem X)) (x : X) : Prop := ∃ i ∈ cs, i.item = .other x ∧ R.kind x = "Item::PushToHome"

theorem items_plain (R : Reads X) (cs : List (FeedItem X)) : Plain (CameIn R cs) (.list (cs.map (itemV R))) := by
  intro W hW
  simp only [Fine]
  refine fines_map fun i m => ?_
  obtain ⟨p, i⟩ := i
  cases i with
  | other x => simp only [itemV, Fine, fields_cons, fields_nil, fines_cons, fines_nil, and_true]; exact ⟨by simp, trivial, fun e => ⟨x, rfl, hW ▸ ⟨_, m, rfl, e⟩⟩⟩
  | _ => simp [itemV]

/-- The frame of `run`. After the call of `select` nothing reads `candidates`. -/
def running (O : X → Prop) : World X where
  below := []
  kept := (· = 1)
  names := ["candidates"]
  holds _ _ := True
  calls := ["Span::current"]
  quiet := false
  O := O
theorem running_free {O : X → Prop} : (running O).Free := ⟨rfl, rfl⟩

section
variable {R : Reads X}

theorem new_known (n : Nat) : (∃ w, runText (eval published R n) "BlenderSelector" "selector" Src.newBlender [] [] = .no w) ∨ runText (eval published R n) "BlenderSelector" "selector" Src.newBlender [] [] = .ok selfV [] := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  iterate 9 first | exact .inl ⟨_, rfl⟩ | exact .inr rfl
  right
  simp only [Src.newBlender]
  blends [show published.function "selector" "SafeGapAdsBlender::default" = some ("safe_gap", Src.newSafeGap) from rfl, Src.newSafeGap, show published.constant "RESULT_SIZE" = some Src.resultSize from rfl, Src.resultSize,
    show published.constant "PartitionOrganicAdsBlender" = none from rfl, show published.constant "MultiRiskAdsBlender" = none from rfl, show published.constant "LeastMovementAdsBlender" = none from rfl]
  rfl

/-- The statements of `run` before the call. -/
abbrev runText' (k : Nat) : Rs := match statements k 1 (bodyOf Src.selectorRun) with | .cons e _ => e | _ => .nil

theorem run_first (n : Nat) (q : Query X) (v : Val X) :
    let env := [("self", selfV), ("query", .query q), ("candidates", v), ("stage", .tag "PipelineStage::Selector")]
    (∃ w, eval published R n (runText' 0) [⟨env, "BlenderSelector", "selector"⟩] = .no w) ∨ eval published R n (runText' 0) [⟨env, "BlenderSelector", "selector"⟩] = .ok .unit [⟨("stats", .tag "telemetry") :: env, "BlenderSelector", "selector"⟩] := by
  intro env
  rcases n with _ | _ | _ | _ | _ | _ | n
  iterate 6 first | exact .inl ⟨_, rfl⟩ | exact .inr rfl
  right
  simp only [runText', statements, bodyOf, Src.selectorRun]
  blends [env, leave_query, borrowFields, anyField, leave_free, show outsideMethod "name" = true from by decide, show published.function "selector" "ComponentStats::begin" = none from rfl,
    show published.function "selector" "type_name_of_val" = none from rfl, show published.method "BlenderSelector" "name" = none from rfl]

theorem run_second (n : Nat) (q : Query X) (l : List (Val X)) :
    let env := [("stats", .tag "telemetry"), ("self", selfV), ("query", .query q), ("candidates", .list l), ("stage", .tag "PipelineStage::Selector")]
    (∃ w, eval published R n (runText' 1) [⟨env, "BlenderSelector", "selector"⟩] = .no w) ∨ eval published R n (runText' 1) [⟨env, "BlenderSelector", "selector"⟩] = .ok .unit [⟨("input_count", nat l.length) :: env, "BlenderSelector", "selector"⟩] := by
  intro env
  rcases n with _ | _ | n
  iterate 2 exact .inl ⟨_, rfl⟩
  right
  simp only [runText', statements, bodyOf, Src.selectorRun]
  blends [env]

theorem self_plain (O : X → Prop) : Plain O (selfV : Val X) := by intro W _; simp

/-- The call of `select`. -/
theorem run_third (H : Honest R) {O : X → Prop} (n : Nat) (q : Query X) {v : Val X} (hv : Plain O v) (k : Nat) :
    let env := [("input_count", nat k), ("stats", .tag "telemetry"), ("self", selfV), ("query", .query q), ("candidates", v), ("stage", .tag "PipelineStage::Selector")]
    (∃ w, eval published R n (runText' 2) [⟨env, "BlenderSelector", "selector"⟩] = .no w) ∨ ∃ r, Fine (running O) r ∧ eval published R n (runText' 2) [⟨env, "BlenderSelector", "selector"⟩] =
      .ok .unit [⟨[("result", r), ("input_count", nat k), ("stats", .tag "telemetry"), ("self", selfV), ("query", .query q), ("candidates", leave v), ("stage", .tag "PipelineStage::Selector")], "BlenderSelector", "selector"⟩] := by
  intro env
  rcases n with _ | _ | _ | n
  iterate 3 exact .inl ⟨_, rfl⟩
  have called : ∀ ev e as v s, callText (X := X) ev e as v "selector" Src.select s = (do let vs ← args ev as; runText ev (typeOf v) "selector" Src.select (v :: vs) : M X (Val X)) s := fun _ _ _ _ _ => rfl
  have g := select_gives H (O := O) (s := [⟨[("input_count", nat k), ("stats", .tag "telemetry"), ("self", selfV), ("query", .query q), ("candidates", leave v), ("stage", .tag "PipelineStage::Selector")], "BlenderSelector", "selector"⟩])
    (n+1) (self_plain O) hv q
  simp only [runText', statements, bodyOf, Src.selectorRun]
  blends [env, ↓called, leave_query, borrowFields, anyField, leave_free, show published.method "BlenderSelector" "select" = some ("selector", Src.select) from rfl]
  rcases g with ⟨w, e⟩ | ⟨r, e, W, hs, hO, h⟩ <;> rw [e]
  · exact .inl ⟨w, rfl⟩
  · refine .inr ⟨r, fine_lift ?_ (fun x o => hO ▸ o) h, rfl⟩
    simp [running, World.base, hs]

/-- The variables of `run` before the call of `select`. -/
abbrev callEnv (q : Query X) (v : Val X) (k : Nat) : List (String × Val X) :=
  [("input_count", nat k), ("stats", .tag "telemetry"), ("self", selfV), ("query", .query q), ("candidates", v), ("stage", .tag "PipelineStage::Selector")]

/-- What a run gives, if it is known of the call of `select`. -/
theorem run_from (H : Honest R) {O : X → Prop} {n : Nat} {q : Query X} {cs : List (FeedItem X)} {v : Val X} (h : result (runM published R n q cs) = .ok v)
    (called : ∀ n k, (∃ w, eval published R n (runText' 2) [⟨callEnv q (.list (cs.map (itemV R))) k, "BlenderSelector", "selector"⟩] = .no w) ∨
      ∃ r, Fine (running O) r ∧ eval published R n (runText' 2) [⟨callEnv q (.list (cs.map (itemV R))) k, "BlenderSelector", "selector"⟩] =
        .ok .unit [⟨[("result", r), ("input_count", nat k), ("stats", .tag "telemetry"), ("self", selfV), ("query", .query q), ("candidates", leave (.list (cs.map (itemV R)))),
          ("stage", .tag "PipelineStage::Selector")], "BlenderSelector", "selector"⟩]) : Fine (running O) v := by
  suffices g : ∀ o, runM published R n q cs [] = o → match o with | .ok v _ => Fine (running O) v | _ => True by
    unfold result at h
    have g := g _ rfl
    revert g h
    cases runM published R n q cs [] with
    | ok u t => intro h g; cases h; exact g
    | _ => intro h; cases h
  rintro _ rfl
  unfold runM
  rw [run_bind]
  rcases new_known (R := R) n with ⟨w, e⟩ | e <;> rw [e]
  · trivial
  dsimp only
  show match inFrame ⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (itemV R))), ("stage", .tag "PipelineStage::Selector")], "BlenderSelector", "selector"⟩
    (eval published R n (.blk (bodyOf Src.selectorRun))) [] with | .ok v _ => Fine (running O) v | _ => True
  suffices g : Ends (Fine (running O)) [] (eval published R n (.blk (bodyOf Src.selectorRun)) [⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (itemV R))), ("stage", .tag "PipelineStage::Selector")], "BlenderSelector", "selector"⟩]) by
    rcases frame_ends g with ⟨w, e⟩ | ⟨v, e, hv⟩ <;> rw [e]
    · trivial
    · exact hv
  rcases n with _ | n
  · trivial
  refine block_ends ?_
  have no : ∀ w, Ends (Fine (running O)) [] (.no w) := fun _ => trivial
  show Ends _ _ (seq (eval published R n) (.cons (runText' 0) (.cons (runText' 1) (.cons (runText' 2) (statements 3 6 (bodyOf Src.selectorRun))))) _)
  refine seq_known no (run_first n q _) (by simp) ?_
  refine seq_known no (run_second n q _) (by simp) ?_
  rcases called n (cs.map (itemV R)).length with ⟨w, e⟩ | ⟨r, hr, e⟩
  · rw [seq_no e]; trivial
  refine seq_known no (.inr e) (by simp [statements, bodyOf, Src.selectorRun]) ?_
  have start : Frames (running O) [⟨[("result", r), ("input_count", nat (cs.map (itemV R)).length), ("stats", .tag "telemetry"), ("self", selfV), ("query", .query q), ("candidates", leave (.list (cs.map (itemV R)))),
      ("stage", .tag "PipelineStage::Selector")], "BlenderSelector", "selector"⟩] := by
    refine ⟨by simp, .inl ⟨rfl, ⟨.inr ⟨?_, rfl, hr⟩, .inr ⟨?_, rfl, by simp⟩, .inr ⟨?_, rfl, by simp⟩, .inr ⟨?_, rfl, self_plain O _ rfl⟩, .inr ⟨?_, rfl, by simp⟩, .inl ⟨rfl, rfl, rfl, trivial⟩,
      .inr ⟨?_, rfl, by simp⟩, trivial⟩, fun j hj => by simp [running] at hj ⊢; omega⟩⟩ <;> simp [running]
  exact (stays_seq (fun c e h k => eval_stays (W := running O) published_tidy H running_free n c e h k) (c := true) (e := statements 3 6 (bodyOf Src.selectorRun)) rfl (fun _ => rfl) _ start (by simp [running, World.base])).ends
    (by simp [running, World.base]) (fun _ h => h) (fun _ _ h => h)

/-- What a run gives, as the evaluator's own value. -/
theorem run_gives (H : Honest R) {n : Nat} {q : Query X} {cs : List (FeedItem X)} {v : Val X} (h : result (runM published R n q cs) = .ok v) : Fine (running (CameIn R cs)) v :=
  run_from H h fun n k => run_third H n q (items_plain R cs) k
end

/-! ## In plain terms -/

mutual
/-- What stands inside each `Item::PushToHome` of a value, at any depth. -/
def pushArgs : Val X → List (List (Val X))
  | .some v => pushArgs v
  | .list vs | .tup vs => pushArgsAll vs
  | .con n vs => (if n = "Item::PushToHome" then [vs] else []) ++ pushArgsAll vs
  | .struct _ fs => pushArgsFields fs
  | _ => []
def pushArgsAll : List (Val X) → List (List (Val X))
  | [] => []
  | v :: vs => pushArgs v ++ pushArgsAll vs
def pushArgsFields : List (String × Val X) → List (List (Val X))
  | [] => []
  | (_, v) :: r => pushArgs v ++ pushArgsFields r
end

mutual
theorem fine_args {W : World X} {v : Val X} (h : Fine W v) {as} (m : as ∈ pushArgs v) : ∃ x, as = [.load x] ∧ W.O x := by
  cases v with
  | some v => exact fine_args (v := v) (by simpa using h) m
  | list vs => exact fines_args (vs := vs) (by simpa using h) m
  | tup vs => exact fines_args (vs := vs) (by simpa using h) m
  | con n vs =>
    simp only [Fine] at h
    simp only [pushArgs, List.mem_append] at m
    rcases m with m | m
    · split at m
      · rename_i e; simp only [List.mem_singleton] at m; subst m; exact h.1 e
      · cases m
    · exact fines_args h.2 m
  | struct n fs => simp only [Fine] at h; exact fields_args h.2 m
  | _ => simp [pushArgs] at m
theorem fines_args {W : World X} {vs : List (Val X)} (h : Fines W vs) {as} (m : as ∈ pushArgsAll vs) : ∃ x, as = [.load x] ∧ W.O x := by
  cases vs with
  | nil => simp [pushArgsAll] at m
  | cons v vs =>
    simp only [fines_cons] at h; simp only [pushArgsAll, List.mem_append] at m
    exact m.elim (fine_args h.1) (fines_args h.2)
theorem fields_args {W : World X} {fs : List (String × Val X)} (h : FineFields W fs) {as} (m : as ∈ pushArgsFields fs) : ∃ x, as = [.load x] ∧ W.O x := by
  cases fs with
  | nil => simp [pushArgsFields] at m
  | cons p fs =>
    obtain ⟨f, v⟩ := p
    simp only [fields_cons] at h; simp only [pushArgsFields, List.mem_append] at m
    exact m.elim (fine_args h.1) (fields_args h.2)
end

/-- **No push item is made**, at the level of the evaluator's values, before anything is read back as a feed item. Whatever stands inside an `Item::PushToHome` of the result, selected or not, is exactly the
payload of an `Item::PushToHome` that came in. An ad or a new struct inside one would make this false. -/
theorem value_origin {R : Reads X} (H : Honest R) {n : Nat} {q : Query X} {cs : List (FeedItem X)} {v : Val X} (h : result (runM published R n q cs) = .ok v) {as : List (Val X)} (m : as ∈ pushArgs v) :
    ∃ x, as = [.load x] ∧ ∃ i ∈ cs, i.item = .other x ∧ R.kind x = "Item::PushToHome" := fine_args (run_gives H h) m

theorem asItems_mem {R : Reads X} {vs : List (Val X)} {is : List (FeedItem X)} (h : asItems R vs = some is) {i} (m : i ∈ is) : ∃ v ∈ vs, asItem R v = some i := by
  induction vs generalizing is with
  | nil => simp [asItems] at h; subst h; cases m
  | cons v vs ih =>
    simp only [asItems] at h; split at h
    · rename_i j js h1 h2; simp at h; subst h
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨v, by simp, h1⟩
      · obtain ⟨u, mu, e⟩ := ih h2 m; exact ⟨u, by simp [mu], e⟩
    · simp at h

theorem asItem_other {R : Reads X} {v : Val X} {i : FeedItem X} {x : X} (h : asItem R v = some i) (hx : i.item = .other x) : ∃ p b, v = .struct "FeedItem" [("position", .int p b), ("item", .some (.con (R.kind x) [.load x]))] := by
  unfold asItem at h
  repeat' split at h
  all_goals first | (simp at h; done) | skip
  all_goals (simp at h; subst h; simp at hx)
  subst hx; rename_i hk; subst hk; exact ⟨_, _, rfl⟩

theorem args_all {vs : List (Val X)} {v as} (m : v ∈ vs) (h : as ∈ pushArgs v) : as ∈ pushArgsAll vs := by
  induction vs with
  | nil => cases m
  | cons u vs ih => simp only [pushArgsAll, List.mem_append]; rcases List.mem_cons.1 m with rfl | m; exact .inl h; exact .inr (ih m)
theorem args_field {fs : List (String × Val X)} {f v as} (m : fieldOf f fs = some v) (h : as ∈ pushArgs v) : as ∈ pushArgsFields fs := by
  induction fs with
  | nil => cases m
  | cons p fs ih =>
    obtain ⟨g, u⟩ := p
    simp only [pushArgsFields, List.mem_append]; simp only [fieldOf] at m
    split at m
    · cases m; exact .inl h
    · exact .inr (ih m)

/-- A push item that is read from a value stands in it. -/
theorem selected_args {R : Reads X} {v : Val X} {s : Selected X} (h : asSelected R v = some s) {i : FeedItem X} (m : i ∈ s.items) {x : X} (hx : i.item = .other x)
    (hk : R.kind x = "Item::PushToHome") : [.load x] ∈ pushArgs v := by
  unfold asSelected at h
  repeat' split at h
  all_goals first | (simp at h; done) | skip
  rename_i fs _ _ a b ha hb _ _ is ls hi hl
  simp at h; subst h
  obtain ⟨u, mu, e⟩ := asItems_mem hi m
  obtain ⟨p, b, rfl⟩ := asItem_other e hx
  refine args_field ha (args_all mu ?_)
  simp [pushArgs, pushArgsFields, pushArgsAll, hk]

/-- **Every push item of the feed came in as one**: same payload, for any request, any items, any settings and any fuel. -/
theorem push_came_in {R : Reads X} (H : Honest R) {n : Nat} {q : Query X} {cs : List (FeedItem X)} {r : Selected X} (h : runSelector published R n q cs = .ok r)
    {i : FeedItem X} (m : i ∈ r.items) {x : X} (hx : i.item = .other x) (hk : R.kind x = "Item::PushToHome") : ∃ j ∈ cs, j.item = .other x := by
  unfold runSelector at h
  split at h
  · rename_i v hv
    split at h
    · rename_i s hs; cases h
      obtain ⟨y, e, j, mj, hj, _⟩ := value_origin H hv (selected_args hs m hx hk)
      cases e
      exact ⟨j, mj, hj⟩
    · cases h
  · cases h

/-- **None in, none out.** -/
theorem no_push_made {R : Reads X} (H : Honest R) {n : Nat} {q : Query X} {cs : List (FeedItem X)} {r : Selected X} (h : runSelector published R n q cs = .ok r)
    (none : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ≠ "Item::PushToHome") : ∀ i ∈ r.items, ∀ x, i.item = .other x → R.kind x ≠ "Item::PushToHome" :=
  fun _ m x hx hk => let ⟨j, mj, hj⟩ := push_came_in H h m hx hk; none j mj x hj hk

end PushProof
