import BlenderProof.NoAdsFeed
import BlenderProof.Runner
import BlenderProof.Small

/-!
**A request without ads, as a whole.** For every setting of the ads blender and any number of posts, the text of `BlenderSelector` comes back with all posts
in the order in which they came, the modules at their places, and nothing left out. So a post that is lost or moved needs an ad in the request.
-/
namespace BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou
variable {X : Type} (R : Reads X)

/-! ## From start to end -/

/-- One part of a block after another. -/
theorem run_chain (ev : Rs → M X (Val X)) {a b : Rs} {s t : St X} (h : seq ev a s = .ok .unit t) (hb : ∃ e r, b = .cons e r) (ha : ∃ e r, a = .cons e r) : seq ev (chain a b) s = seq ev b t := by
  induction a generalizing s t with
  | cons e r _ ih =>
    obtain ⟨e', r', rfl⟩ := hb
    cases r with
    | nil =>
      simp only [chain, run_seq, run_seq1, run_bind] at h ⊢
      rw [h]
    | cons e'' r'' =>
      simp only [chain] at ih ⊢
      rw [run_seq, run_bind] at h ⊢
      cases hv : ev e s with
      | ok v u => rw [hv] at h; exact ih h ⟨_, _, rfl⟩
      | _ => rw [hv] at h; cases h
    | _ => rw [show seq ev (.cons e _) s = (do let _ ← ev e; seq ev _ : M X (Val X)) s from rfl, run_bind] at h; cases hv : ev e s <;> rw [hv] at h <;> cases h
  | _ => simp at ha

theorem select_is : bodyOf Src.select = chain (selectText 0 1) (chain (selectText 1 1) (chain (selectText 2 1) (chain (selectText 3 4) (chain (selectText 7 1) (chain (selectText 8 3) (chain insertions (selectText 17 4))))))) := by
  decide +kernel

/-! ### What is put aside -/

variable {R}
/-- What holds after each item of a list without ads. -/
structure Aside (R : Reads X) (cs : List (FeedItem X)) (P : Parts X) : Prop where
  posts : P.posts = postsOf cs
  ads : P.ads = []
  few : P.posts.length + P.prompts.length ≤ cs.length
  prompts : ∀ x ∈ P.prompts, R.kind x = "Item::Prompt"
  who : ∀ x ∈ P.whoToFollow, R.kind x = "Item::WhoToFollow"
  carousel : ∀ x, P.carousel = some x → R.kind x = "Item::VideoCarousel"
  push : ∀ x, P.push = some x → R.kind x = "Item::PushToHome"
  survey : ∀ x, P.survey = some x → R.kind x = "Item::FeedSurvey"

theorem aside_add {cs : List (FeedItem X)} {P : Parts X} (F : Aside R cs P) (i : FeedItem X) (h : ∀ x, i.item = .other x → R.kind x ≠ "Item::Ad") : Aside R (cs ++ [i]) (P.add R i) := by
  obtain ⟨position, item⟩ := i
  have hp : ∀ i : FeedItem X, postsOf (cs ++ [i]) = postsOf cs ++ postsOf [i] := fun i => List.filterMap_append ..
  have few := F.few
  cases item with
  | post p => exact { F with posts := by rw [hp, ← F.posts]; rfl, few := by simp [Parts.add]; omega }
  | frame f => exact { F with posts := by rw [hp, ← F.posts]; simp [Parts.add, postsOf], few := by simp [Parts.add]; omega }
  | unset => exact { F with posts := by rw [hp, ← F.posts]; simp [Parts.add, postsOf], few := by simp [Parts.add]; omega }
  | other x =>
    have e : postsOf (cs ++ [⟨position, .other x⟩]) = P.posts := by rw [hp, ← F.posts]; simp [postsOf]
    have h := h x rfl
    simp only [Parts.add, h, ite_false]
    split
    · next k => exact { F with posts := e.symm, few := by simp; omega, who := by intro y m; rcases List.mem_append.1 m with m | m; exact F.who y m; simp at m; exact m ▸ k }
    split
    · next k => exact { F with posts := e.symm, few := by simp; omega, prompts := by intro y m; rcases List.mem_append.1 m with m | m; exact F.prompts y m; simp at m; exact m ▸ k }
    split
    · next k => exact { F with posts := e.symm, few := by simp; omega, push := by intro y m; injection m with m; exact m ▸ k }
    split
    · next k => exact { F with posts := e.symm, few := by simp; omega, survey := by intro y m; injection m with m; exact m ▸ k }
    split
    · next k => exact { F with posts := e.symm, few := by simp; omega, carousel := by intro y m; injection m with m; exact m ▸ k }
    · exact { F with posts := e.symm, few := by simp; omega }

theorem aside (cs : List (FeedItem X)) (h : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ≠ "Item::Ad") : Aside R cs (partsOf R cs) := by
  suffices ∀ (r l : List (FeedItem X)) (P : Parts X), Aside R l P → (∀ i ∈ r, ∀ x, i.item = .other x → R.kind x ≠ "Item::Ad") → Aside R (l ++ r) (r.foldl (Parts.add R) P) from
    this cs [] {} ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp, by simp⟩ h
  intro r; induction r with
  | nil => intro l P F _; simpa using F
  | cons i r ih =>
    intro l P F h
    have := ih (l ++ [i]) (P.add R i) (aside_add F i (h i (by simp))) fun j m => h j (by simp [m])
    simpa using this

/-! ### The whole text -/

/-- What `select` puts in besides the posts, for a request without ads. `p` is `VideoCarouselPosition`, and `plan` what `frames::plan` answers. -/
def modulesOf (R : Reads X) (cs : List (FeedItem X)) (p : Nat) (plan : Nat → List (Nat × Entry.Frame)) : Modules X :=
  let P := partsOf R cs
  { prompts := P.prompts, whoToFollow := P.whoToFollow, carousel := if P.whoToFollow = [] then P.carousel else none, carouselPosition := p, push := P.push, frames := P.frames, plan, survey := P.survey }

theorem kinds {cs : List (FeedItem X)} (F : Aside R cs (partsOf R cs)) (p : Nat) (plan) : Kinds R (modulesOf R cs p plan) where
  prompts := F.prompts
  who := F.who
  push := F.push
  survey := F.survey
  carousel x h := by
    simp only [modulesOf] at h
    split at h
    · exact F.carousel x h
    · cases h

/-- What a request without ads needs from outside: the switches have values of their types, the timeline is not for ads only, and `frames::plan` gives slots
and frames. `b` is the setting of the ads blender, and any text will do. -/
structure World (R : Reads X) (q : Query X) (cs : List (FeedItem X)) (b : String) (p : Nat) (plan : Nat → List (Nat × Entry.Frame)) : Prop where
  switches : ∃ gap fs, Asked R q b gap fs ∧ (R.method "get" (.struct "Params" fs) [.tag "VideoCarouselPosition"]).borrow = nat p
  small : p < 2 ^ 64
  planned : ∀ len, (R.function "frames::plan" [.list ((partsOf R cs).frames.map .frame), nat len]).borrow = planV (plan len)
  fits : ∀ len, (plan len).length < 2 ^ 63 ∧ ∀ f ∈ plan len, f.1 < 2 ^ 63

variable (R)
theorem blends_any (ps : List Entry.Post) (P : Parts X) (q : Query X) (b : String) (gap : Int) (fs : List (String × Val X)) (s : St X) (vc vc' cs : Val X) (n : Nat) :
    seq (eval published R (n+70)) (selectText 8 3) (⟨picked (chosen R q gap fs b) ps.length vc' (apart P vc (.list (ps.map .post)) q cs), "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (holding (after ps P (chosen R q gap fs b) vc vc' q cs) "BlenderSelector" s (numbered ps)) := by
  unfold chosen
  dsimp only
  repeat' split
  · exact blends_safe_gap ..
  · exact blends_multi_risk ..
  · exact blends_slot_spread _ _ _ _ _ _ _ _ _ _ _ _ (borrow_free _) (borrow_borrow _)
  · exact blends_least_movement ..
  · exact blends_time_gap _ _ _ _ _ _ _ _ _ _ _ _ (by simp [Val.holds, anyField, borrow_free]) (by simp [Val.borrow, borrowFields, borrow_borrow])
  · exact blends_partition ..

theorem has_modules {q : Query X} {cs : List (FeedItem X)} {b p plan} (W : World R q cs b p plan) {gap fs} (A : Asked R q b gap fs)
    (hp : (R.method "get" (.struct "Params" fs) [.tag "VideoCarouselPosition"]).borrow = nat p) (ps : List Entry.Post) (v : Val X × Val X × Val X) (vc c : Val X) :
    Has R (modulesOf R cs p plan) (after ps (partsOf R cs) v vc (opt ((modulesOf R cs p plan).carousel.map .load)) q c) where
  prompts := ⟨_, rfl⟩
  who := ⟨_, rfl⟩
  carousel := ⟨_, rfl⟩
  push := ⟨_, rfl⟩
  frames := ⟨_, rfl⟩
  survey := ⟨_, rfl⟩
  query := ⟨_, q, fs, rfl, A.params, hp⟩
  small := W.small
  plan := W.planned
  fits := W.fits
  fresh := by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with h | h | h | h | h | h <;> subst h <;> rfl

/-- **`select` from its first statement to its last, without an ad.** -/
theorem selects {q : Query X} {cs : List (FeedItem X)} {b p plan} (W : World R q cs b p plan) (hk : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known ∧ R.kind x ≠ "Item::Ad")
    (room : cs.length + 3 < 2 ^ 63) (n : Nat) (s : St X) :
    ∃ t, seq (eval published R (n+70)) (bodyOf Src.select) (⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (itemV R)))], "BlenderSelector", "selector"⟩ :: s) =
      .ok (.struct "SelectResult" [("selected", .list (addAll (modulesOf R cs p plan) (numbered (postsOf cs)))), ("non_selected", .list [])]) (t :: s) := by
  obtain ⟨gap, fs, A, hp⟩ := W.switches
  have F := aside cs fun i m x h => (hk i m x h).2
  have few := F.few
  have K : Kinds R (modulesOf R cs p plan) := kinds F p plan
  have H := has_modules R W A hp (postsOf cs) (chosen R q gap fs b) (opt ((partsOf R cs).carousel.map .load)) (leave (.list (cs.map (itemV R))))
  have tidy := tidy_all K (tidy_numbered (R := R) (postsOf cs))
  have count : ((addAll (modulesOf R cs p plan) (numbered (postsOf cs))).filterMap postV).length = (postsOf cs).length := by rw [(addAll_same _ _).1, numbered_posts]
  have len : (numbered (postsOf cs) : List (Val X)).length = (postsOf cs).length := by simp [numbered]
  have h1 := splits R q cs (fun i m x h => (hk i m x h).1) F.ads (n+30) s
  rw [F.posts] at h1 few
  obtain ⟨t, h7⟩ := ends R (postsOf cs) (partsOf R cs) (chosen R q gap fs b) (opt ((partsOf R cs).carousel.map .load)) (opt ((modulesOf R cs p plan).carousel.map .load)) q
    (leave (.list (cs.map (itemV R)))) tidy count s (n+30)
  refine ⟨t, ?_⟩
  rw [select_is]
  refine (run_chain _ (not_ads_only R q A (n+30) _ s) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ h1 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (one_carousel R _ q _ _ (n+30) s) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (counted R _ _ q _ _ _ (n+30) s) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (chooses R _ A (n+30) s _ _ _ _ _) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (blends_any R _ _ q b gap fs s _ _ _ n) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (run_insertions (n := n+38) H (by rw [len]; show _ + (partsOf R cs).prompts.length + 3 < _; omega)) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  exact h7

set_option maxRecDepth 8000 in
/-- **`BlenderSelector` on a request without ads**: it comes back, with the feed `addAll` of the numbered posts and nothing left out. -/
theorem runs_without_ads {q : Query X} {cs : List (FeedItem X)} {b p plan} (W : World R q cs b p plan) (hk : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known ∧ R.kind x ≠ "Item::Ad")
    (room : cs.length + 3 < 2 ^ 63) (n : Nat) :
    ∃ is, runSelector published R (n+80) q cs = .ok ⟨is, []⟩ ∧ asItems R (addAll (modulesOf R cs p plan) (numbered (postsOf cs))) = some is ∧ postsOf is = postsOf cs := by
  have F := aside cs fun i m x h => (hk i m x h).2
  have K : Kinds R (modulesOf R cs p plan) := kinds F p plan
  obtain ⟨is, e, same⟩ := tidy_items (tidy_all K (tidy_numbered (R := R) (postsOf cs)))
  rw [(addAll_same _ _).1, numbered_posts] at same
  refine ⟨is, ?_, e, same⟩
  have body : ∀ s : St X, ∃ t, eval published R (n+77) (.blk (bodyOf Src.select)) (⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (itemV R)))], "BlenderSelector", "selector"⟩ :: s) =
      .ok (.struct "SelectResult" [("selected", .list (addAll (modulesOf R cs p plan) (numbered (postsOf cs)))), ("non_selected", .list [])]) (t :: s) := by
    intro s
    obtain ⟨t, h⟩ := selects R W hk room (n+6) s
    refine ⟨{ t with env := t.env.drop (t.env.length - 3) }, ?_⟩
    rw [run_eval, run_blk, run_block, h]; rfl
  have picks : ∀ f s, runText (eval published R (n+77)) "BlenderSelector" "selector" Src.select [selfV, .query q, .list (cs.map (itemV R))] (f :: s) =
      .ok (.struct "SelectResult" [("selected", .list (addAll (modulesOf R cs p plan) (numbered (postsOf cs)))), ("non_selected", .list [])]) (f :: s) := by
    intro f s
    obtain ⟨t, h⟩ := body (f :: s)
    show inFrame ⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (itemV R)))], "BlenderSelector", "selector"⟩ (eval published R (n+77) (.blk (bodyOf Src.select))) (f :: s) = _
    rw [run_frame, h]; rfl
  have made : runText (eval published R (n+80)) "BlenderSelector" "selector" Src.newBlender [] [] = .ok selfV [] := by
    simp only [Src.newBlender]
    blends [show published.function "selector" "SafeGapAdsBlender::default" = some ("safe_gap", Src.newSafeGap) from rfl, Src.newSafeGap, show published.constant "RESULT_SIZE" = some Src.resultSize from rfl, Src.resultSize,
      show published.constant "PartitionOrganicAdsBlender" = none from rfl, show published.constant "MultiRiskAdsBlender" = none from rfl, show published.constant "LeastMovementAdsBlender" = none from rfl]
    rfl
  generalize addAll (modulesOf R cs p plan) (numbered (postsOf cs)) = out at picks e
  have called : ∀ ev e as v s, callText (X := X) ev e as v "selector" Src.select s = (do let vs ← args ev as; runText ev (typeOf v) "selector" Src.select (v :: vs) : M X (Val X)) s := fun _ _ _ _ _ => rfl
  have ran : ∃ s, runText (eval published R (n+80)) "BlenderSelector" "selector" Src.selectorRun [selfV, .query q, .list (cs.map (itemV R)), .tag "PipelineStage::Selector"] [] =
      .ok (.struct "SelectResult" [("selected", .list out), ("non_selected", .list [])]) s := by
    apply Exists.intro
    simp only [Src.selectorRun]
    blends [↓called, ↓picks, leave_query, borrowFields, anyField, leave_free, fieldOf, ↓run_look_field, field, ↓run_look_addr, show outsideMethod "name" = true from by decide,
      show published.function "selector" "ComponentStats::begin" = none from rfl, show published.function "selector" "type_name_of_val" = none from rfl, show published.function "selector" "Span::current" = none from rfl,
      show published.method "telemetry" "finish_with_input" = none from rfl, show published.method "telemetry" "record" = none from rfl, show published.method "BlenderSelector" "name" = none from rfl, show published.method "BlenderSelector" "stat" = none from rfl, show published.method "BlenderSelector" "select" = some ("selector", Src.select) from rfl]
    rfl
  obtain ⟨s, ran⟩ := ran
  have : runM published R (n+80) q cs [] = .ok (.struct "SelectResult" [("selected", .list out), ("non_selected", .list [])]) s := by
    unfold runM; rw [run_bind, made]; exact ran
  unfold runSelector result
  rw [this]
  simp [asSelected, fieldOf, e, asLefts]
/-- **Without an ad no post is lost and none moves.** If the feed has other posts than came in, or another order, an ad came in with them. -/
theorem change_needs_ad {q : Query X} {cs : List (FeedItem X)} {b p plan} (W : World R q cs b p plan) (hk : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known)
    (room : cs.length + 3 < 2 ^ 63) {n : Nat} {r : Selected X} (ran : runSelector published R (n+80) q cs = .ok r) (other : postsOf r.items ≠ postsOf cs ∨ r.left ≠ []) :
    ∃ i ∈ cs, ∃ x, i.item = .other x ∧ R.kind x = "Item::Ad" := by
  refine Classical.byContradiction fun none => ?_
  obtain ⟨is, e, -, same⟩ := runs_without_ads R W (fun i m x h => ⟨hk i m x h, fun k => none ⟨i, m, x, h, k⟩⟩) room n
  rw [e] at ran; injection ran with ran; subst ran
  rcases other with h | h
  · exact h same
  · exact h rfl

/-! ### There are such requests -/

/-- Posts alone, in the small world, for any setting of the ads blender. -/
theorem small_world (blender : String) (ps : List Entry.Post) : World (Small.reads { blender }) Small.query (ps.map fun p => ⟨0, .post p⟩) blender 6 fun _ => [] where
  switches := ⟨3, [], ⟨rfl, rfl, rfl, false, rfl⟩, rfl⟩
  small := by decide
  planned len := by
    have : (partsOf (Small.reads { blender }) (ps.map fun p => ⟨0, .post p⟩)).frames = [] := by
      unfold partsOf
      suffices ∀ P : Parts Small.Thing, P.frames = [] → ((ps.map fun p => (⟨0, .post p⟩ : Small.I)).foldl (Parts.add (Small.reads { blender })) P).frames = [] from this {} rfl
      induction ps with
      | nil => intro P h; exact h
      | cons p ps ih => intro P h; exact ih _ h
    rw [this]; rfl
  fits _ := ⟨by decide, by simp⟩
theorem small_posts (blender : String) (ps : List Entry.Post) (few : ps.length + 3 < 2 ^ 63) :
    ∃ is, runSelector published (Small.reads { blender }) 80 Small.query (ps.map fun p => ⟨0, .post p⟩) = .ok ⟨is, []⟩ ∧ postsOf is = ps := by
  obtain ⟨is, e, -, same⟩ := runs_without_ads _ (small_world blender ps) (by intro i m x h; simp only [List.mem_map] at m; obtain ⟨p, -, rfl⟩ := m; cases h) (by simpa using few) 0
  refine ⟨is, e, same.trans ?_⟩
  unfold postsOf; rw [List.filterMap_map]; exact List.filterMap_some

/-! ### In a server -/

open WiringProof PathProof SharedTimeline ServerProof in
/-- The selector of a server that has the text, on a request without ads. -/
theorem server_without_ads {A : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → Reads X} {n : Nat} {s : Live X} {h : History X Built} {q : Query X} {cs : List (FeedItem X)}
    {h' : StageProof.Trace (Query X) (FeedItem X) Built} {b p plan} (W : World (A h h') q cs b p plan) (hk : ∀ i ∈ cs, ∀ x, i.item = .other x → (A h h').kind x ∈ known ∧ (A h h').kind x ≠ "Item::Ad")
    (room : cs.length + 3 < 2 ^ 63) :
    ∃ is, ((withBlender A (n+80) s).outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok (is, []) [] ∧ postsOf is = postsOf cs := by
  obtain ⟨is, e, -, same⟩ := runs_without_ads _ W hk room n
  refine ⟨is, ?_, same⟩
  simp only [withBlender, ite_eq_left, selectorOf, e]; rfl
end BlenderProof
