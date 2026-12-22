import GuardProof.Agrees

/-! # The engine's requests cover every context -/
namespace GuardProof
open Visibility
open DecisionProof (Req)
set_option autoImplicit false
variable {w : World} {k : Matcher}

/-! ## A request for every context -/

def fieldsOf : Val → List (String × Val) | .data _ _ fs => fs | _ => []
/-- A request of the engine that shows `c` with the post `p`. -/
def requestOf (w : World) (c : Ctx) (p : Post) : Req where
  viewer := match c.facts.viewer with
    | .LoggedOut => none
    | v => some (backFields (fieldsOf (viewerV v)))
  facts := back (requestV w c.facts)
  author := backFields (fieldsOf (authorV c.author))
  edges := c.edges
  post := backFields (fieldsOf (postV w p))
  placement := c.placement
  countries := backFields (fieldsOf (countriesV c.facts))
/-- What the matcher says about the muted keywords of the viewer of `c`. -/
def matcherOf (c : Ctx) : Matcher := fun _ excluding text => match c.facts.viewer with
  | .LoggedOut => false
  | .LoggedIn _ p _ => if excluding then p.mutesExcludingFollowed text else p.mutesFromAnyone text

theorem good_nil {t n : String} (o : okName n = true) (e : TimelineProof.enumOf n = t) : Good w k (.data t n []) :=
  good_data o e fun _ m => nomatch m
theorem good_some {v : Val} (h : Good w k v) : Good w k (.opt (some v)) := by
  show Val.opt (some (conv w k (back v))) = _; rw [h]
/-- Proves `Good` of a struct whose fields are good. -/
macro "good" : tactic => `(tactic| repeat' first
  | exact good_int _ | exact good_bool _ | exact good_str _ | exact good_i32 _ | exact label_good _
  | (refine good_opt fun _ => ?_)
  | (refine good_some ?_)
  | (refine good_nil (by decide +kernel) (by decide +kernel))
  | (refine good_data (by decide +kernel) (by decide +kernel) ?_; simp only [List.forall_mem_cons])
  | (refine good_list (List.forall_mem_map.2 fun _ _ => ?_))
  | (refine good_list ?_; simp only [List.forall_mem_cons])
  | exact fun _ m => nomatch m
  | refine And.intro ?_ ?_)
theorem blur_good (b : VerifyBlurSupport) : Good w k (blurV b) := by unfold Good; cases b <;> krfl
theorem arm_good (a : ControlArm) : Good w k (armV a) := by unfold Good; cases a <;> krfl
theorem lifecycle_good (l : ArticleLifecycle) : Good w k (lifecycleV l) := by unfold Good; cases l <;> krfl
theorem takedown_good (r : TakedownReason) : Good w k (takedownV r) := by unfold Good; cases r <;> krfl
theorem control_good (c : Control) : Good w k (controlV c) := by
  unfold controlV; good; exact arm_good _
theorem tweet_good (t : Tweet) : Good w k (tweetV t) := by
  unfold tweetV; good; exact takedown_good _
theorem raw_good (r : RawSet) : Good w k r.val := by unfold RawSet.val wrap; good
theorem labels_good (l : Labels) : Good w k (labelsV w l) := by
  unfold labelsV; refine good_data (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  repeat' first | exact raw_good _ | exact fun _ m => nomatch m | refine And.intro ?_ ?_
theorem post_good (p : Post) : Good w k (postV w p) := by
  unfold postV
  refine good_data (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  repeat' first
    | exact fun _ m => nomatch m | exact good_int _ | exact good_bool _ | exact tweet_good _ | exact labels_good _
    | exact control_good _ | exact lifecycle_good _ | exact good_opt fun _ => good_int _
    | exact good_opt lifecycle_good | exact good_opt control_good
    | exact good_opt good_bool
    | exact good_data (by decide +kernel) (by decide +kernel) (List.forall_mem_cons.2 ⟨good_bool _,
        List.forall_mem_cons.2 ⟨good_bool _, fun _ m => nomatch m⟩⟩)
    | refine And.intro ?_ ?_
theorem author_good (a : Author) : Good w k (authorV a) := by unfold authorV wrap; good
theorem countries_good (f : Facts) : Good w k (countriesV f) := by unfold countriesV listsV wrap; good
theorem scope_good (b : Bool) : Good w k (scopeV b) := by unfold Good; cases b <;> krfl
theorem search_good (f : Facts) : Good w k (searchV w f) := by
  unfold searchV; split
  · rfl
  · unfold searchContextV; good; exact scope_good _
theorem request_good (f : Facts) : Good w k (requestV w f) := by
  unfold requestV clientV switchesV ruleSwitchesV wrap
  good
  · exact blur_good _
  · exact search_good _
theorem age_good (a : ViewerAge) : Good w k (ageV a) := by unfold ageV; cases a <;> good
theorem viewer_good (c : Ctx) : Good w (matcherOf c) (viewerV c.facts.viewer) := by
  cases e : c.facts.viewer with
  | LoggedOut => exact good_nil (by decide +kernel) (by decide +kernel)
  | LoggedIn i p v =>
    have m : Good w (matcherOf c) (.data "NotificationMutedKeywords" "NotificationMutedKeywords"
        [("from_anyone", .pred p.mutesFromAnyone), ("excluding_followed", .pred p.mutesExcludingFollowed)]) := by
      have h (x : TVal) : matcherOf c x false = p.mutesFromAnyone ∧ matcherOf c x true = p.mutesExcludingFollowed := by
        constructor <;> funext t <;> simp [matcherOf, e]
      show conv w (matcherOf c) (.struct "NotificationMutedKeywords" _) = _
      rw [conv, ite_eq_left rfl, (h _).1, (h _).2]
    unfold viewerV profileV; good
    · exact age_good _
    · exact m

/-! ## The request shows the context -/

theorem back_struct {t n : String} {fs : List (String × Val)} (h : 2 ≤ fs.length) :
    back (.data t n fs) = .struct n (backFields fs) := by
  match fs, h with
  | (_, _) :: _ :: _, _ => rfl
theorem good_struct {t n : String} {fs : List (String × Val)} (h : 2 ≤ fs.length) (g : Good w k (.data t n fs)) :
    conv w k (.struct n (backFields fs)) = .data t n fs := by rw [← back_struct h]; exact g

/-- `requestOf w c p` is `c`, for every context with a post and without a quoting author. -/
theorem shows_requestOf (c : Ctx) (p : Post) (hq : c.quote = none) (hp : c.post = some p) :
    Shows w (matcherOf c) (requestOf w c p) true c where
  features := by
    have v : conv w (matcherOf c) (requestOf w c p).viewerVal = viewerV c.facts.viewer := by
      have g := viewer_good (w := w) c
      unfold requestOf DecisionProof.Req.viewerVal
      cases e : c.facts.viewer with
      | LoggedOut => rw [e] at g; exact g
      | LoggedIn i p v => rw [e] at g; exact good_struct (Nat.le_add_left 2 1) g
    have e : conv w (matcherOf c) (requestOf w c p).features = .data "ViewerFeatures" "ViewerFeatures"
        [("viewer", conv w (matcherOf c) (requestOf w c p).viewerVal),
         ("facts", conv w (matcherOf c) (requestOf w c p).facts)] := by krfl
    rw [e, v]; exact congrArg (fun x => Val.data _ _ [_, ("facts", x)]) (request_good c.facts)
  author := good_struct (Nat.le_add_left 2 _) (author_good c.author)
  edges := rfl
  post := by
    rw [hp]
    show Val.opt (some (conv w _ (.struct "PostEntity" (backFields (fieldsOf (postV w p)))))) = _
    rw [show conv w (matcherOf c) (.struct "PostEntity" (backFields (fieldsOf (postV w p)))) = postV w p from
      good_struct (Nat.le_add_left 2 _) (post_good p)]; rfl
  placement := rfl
  countries := good_struct (Nat.le_add_left 2 _) (countries_good c.facts)
  quote := hq
end GuardProof
