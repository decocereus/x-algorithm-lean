import GuardProof.Flags

/-! # `request_facts` -/
namespace GuardProof
open Visibility
open Bridge (Rs)
set_option maxRecDepth 20000

theorem land_pow (n k : Nat) : (!(n &&& 2 ^ k == 0)) = (n &&& 2 ^ k != 0) := rfl
theorem blur_beq (a b : VerifyBlurSupport) : (blurName a == blurName b) = (a == b) := by
  cases a <;> cases b <;> rfl
theorem age_beq (a : ViewerAge) : equal (ageV a) (ageV .NotStated) = some (a == .NotStated) := by
  cases a <;> rfl
theorem idx_client : ∀ a b : ClientSwitch, a.ctorIdx = b.ctorIdx → a = b := by
  intro a b; cases a <;> cases b <;> decide
theorem idx_rule : ∀ a b : RuleSwitch, a.ctorIdx = b.ctorIdx → a = b := by
  intro a b; cases a <;> cases b <;> decide
theorem idx_list : ∀ a b : CountryList, a.ctorIdx = b.ctorIdx → a = b := by
  intro a b; cases a <;> cases b <;> decide
theorem lists_test (p : CountryList → Bool) (l : CountryList) :
    (bitsOf (·.ctorIdx) (allLists.filter p) &&& 2 ^ l.ctorIdx != 0) = p l := by
  rw [bitsOf_test idx_list, Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
  exact ⟨And.right, fun h => ⟨by cases l <;> decide, h⟩⟩

def underage (p : Profile) : Bool := match p.age with | .Known y => decide (y < 18) | _ => false
theorem is_underage (n : Nat) (p : Profile) :
    (G (n + 3)).call "ViewerProfile::is_underage" [profileV p] = some (.bool (underage p)) := by
  obtain ⟨_, age⟩ := p
  cases age with
  | Known y =>
    have c : (G (n + 2)).const "ADULT_AGE_YEARS" = some (.i32 18) := by krfl
    rw [call_eq (n + 2) _ (r := Src.viewerProfileIsUnderage.code) (by krfl), Src.viewerProfileIsUnderage.code_eq]
    simp only [profileV, ageV]
    rust
    rw [c]
    show _ = some (Val.bool (decide (y < 18)))
    simp only [binop, String.reduceEq, ite_false, ite_true, Option.map_some, Option.bind_some, valOf]
    cases decide (y < 18) <;> rfl
  | NotStated => krfl
  | Unknown => krfl

theorem underage_step (n : Nat) (p : Profile) (s : Env) (h : assoc "profile" s = some (profileV p)) :
    val (exec (G (n + 5)) [] (.mcall (.var "profile") "is_underage" .nil .nil) s) = some (.bool (underage p)) := by
  have e : exec (G (n + 5)) [] (.mcall (.var "profile") "is_underage" .nil .nil) s =
      pure s ((G (n + 5)).call "ViewerProfile::is_underage" [profileV p]) := by
    simp only [exec, args, h, outNames_eq]; rfl
  rw [e, val_pure, is_underage]

variable (w : World) (c : Ctx) (used : Nat)

/-- The variables before `bits`. -/
def requestBase : Env :=
  [("wanted", .int (used &&& (2 ^ 27 - 1))), ("used_mask", .int used), ("countries", countriesV c.facts),
   ("viewer", viewerFeaturesV w c.facts)]
def requestEnv (b : Nat) : Env := ("cap", clientV c.facts) :: ("bits", .int b) :: requestBase w c used
theorem requestEnv_bits : HasBits (requestEnv w c used) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ f => by cases f <;> krfl⟩

abbrev R (k : Nat) : Rs := after k Src.requestFacts.code
literal clientFlags := flags (R 5)
literal countryFlags := flags (R 12)

theorem client_flags (n : Nat) : Each (fun x => ∀ b,
    val (exec (G (n + 5)) [] x.1 (requestEnv w c used b)) = some (.bool (c.fact x.2))) clientFlags := by
  have h (s : ClientSwitch) : (!(bitsOf (·.ctorIdx) c.facts.switches &&& 2 ^ s.ctorIdx == 0)) =
    c.facts.switches.contains s := bitsOf_test idx_client _ s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro b <;>
    refine Eq.trans ?_ (congrArg (fun b => some (Val.bool b)) (h _)) <;> krfl
theorem country_flags (n : Nat) : Each (fun x => ∀ b,
    val (exec (G (n + 5)) [] x.1 (requestEnv w c used b)) = some (.bool (c.fact x.2))) countryFlags := by
  have h (l : CountryList) := lists_test (c.facts.listed · c.facts.country) l
  have k (l : CountryList) := lists_test c.facts.accountOrRequest l
  have r (s : RuleSwitch) : (!(bitsOf (·.ctorIdx) c.facts.ruleSwitches &&& 2 ^ s.ctorIdx == 0)) =
    c.facts.ruleSwitches.contains s := bitsOf_test idx_rule _ s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro b
  · exact Eq.trans (by krfl) (congrArg (fun b => some (Val.bool b)) (h _))
  · exact Eq.trans (by krfl) (congrArg (fun b => some (Val.bool b)) (h _))
  · exact Eq.trans (by krfl) (congrArg (fun b => some (Val.bool b)) (h _))
  · exact Eq.trans (by krfl) (congrArg (fun b => some (Val.bool b)) (k _))
  · exact Eq.trans (by krfl) (congrArg (fun b => some (Val.bool b)) (r _))

/-! ## The viewer -/

def requestViewerFacts : List Fact := [.VIEWER_UNDERAGE, .VIEWER_NO_STATED_AGE, .VIEWER_ALLOWS_SENSITIVE,
  .VIEWER_AGE_VERIFIED, .VIEWER_READ_ONLY, .VIEWER_IS_SUSPENDED, .VIEWER_IS_DEACTIVATED, .VIEWER_HAS_UQF,
  .VIEWER_MENTION_FOLLOWING, .VIEWER_HAS_VERIFIED_BADGE]
abbrev loggedIn : Rs := secondArm (headOf (R 4))
literal profileFlags := flags loggedIn
literal filterFlags := flags (dropS 11 loggedIn)

def profileEnv (p : Profile) (v : Bool) (b : Nat) : Env :=
  ("has_age_verified_18_label", .bool v) :: ("profile", profileV p) :: requestEnv w c used b
theorem profileEnv_bits (p : Profile) (v : Bool) : HasBits (profileEnv w c used p v) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ f => by cases f <;> krfl⟩
def filtersEnv (p : Profile) (v : Bool) (b : Nat) : Env :=
  ("filters", .data "NotificationFilters" "NotificationFilters"
     [("no_confirmed_email", .bool p.noEmail), ("no_confirmed_phone", .bool p.noPhone),
      ("default_profile_image", .bool p.defaultImage), ("new_users", .bool p.newUsers),
      ("not_followed_by", .bool p.notFollowedBy)]) :: profileEnv w c used p v b
theorem filtersEnv_bits (p : Profile) (v : Bool) : HasBits (filtersEnv w c used p v) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ f => by cases f <;> krfl⟩

theorem viewer_match (n b : Nat) : exec (G (n + 5)) [] (headOf (R 4)) (requestEnv w c used b) =
    some (.go unit (requestEnv w c used (b |||
      bits (([Fact.VIEWER_LOGGED_OUT] ++ requestViewerFacts ++ [Fact.VIEWER_HAS_NOTIF_FILTERS]).filter c.fact)))) := by
  obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ := c
  cases viewer with
  | LoggedOut => krfl
  | LoggedIn i p v =>
    generalize hc : (⟨⟨.LoggedIn i p v, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ : Ctx) = c
    have hv : c.facts.viewer = .LoggedIn i p v := by rw [← hc]
    have e1 : Each (fun x => ∀ b, val (exec (G (n + 5)) [] x.1 (profileEnv w c used p v b)) =
        some (.bool (c.fact x.2))) profileFlags := by
      subst hc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro b
      · exact underage_step n p _ rfl
      · obtain ⟨_, age⟩ := p; cases age <;> krfl
      all_goals krfl
    have e2 : Each (fun x => ∀ b, val (exec (G (n + 5)) [] x.1 (filtersEnv w c used p v b)) =
        some (.bool (c.fact x.2))) filterFlags := by
      subst hc; intro b; krfl
    have r1 := run_flags_of (profileEnv_bits w c used p v) rfl c.fact loggedIn profileFlags requestViewerFacts
      (by krfl) (by krfl) e1
    have r2 := run_flags_of (filtersEnv_bits w c used p v) rfl c.fact (dropS 11 loggedIn) filterFlags
      [.VIEWER_HAS_NOTIF_FILTERS] (by krfl) (by krfl) e2
    have m : exec (G (n + 5)) [] (headOf (R 4)) (requestEnv w c used b) =
        ((stmts (G (n + 5)) [] loggedIn (profileEnv w c used p v b)).map
          (·.pop (profileEnv w c used p v b).length)).map (·.pop (requestEnv w c used b).length) := by
      subst hc; krfl
    have l : ∀ b, stmts (G (n + 5)) [] (afterFlags loggedIn) (profileEnv w c used p v b) =
        stmts (G (n + 5)) [] (dropS 11 loggedIn) (filtersEnv w c used p v b) := fun b => by krfl
    have z : c.fact .VIEWER_LOGGED_OUT = false := by simp [Ctx.fact, hv, Viewer.id]
    have z' : [Fact.VIEWER_LOGGED_OUT].filter c.fact = [] := by simp [z]
    rw [m, r1, l, r2, List.filter_append, List.filter_append, z', List.nil_append, bits_append, ← Nat.or_assoc]
    krfl

def blurFacts : List Fact :=
  [.VERIFY_BLUR_SUPPORTED, .VERIFY_BLUR_UNSUPPORTED, .VERIFY_BLUR_IOS, .VERIFY_BLUR_ANDROID]
theorem blur_match (n b : Nat) : exec (G (n + 5)) [] (headOf (R 11)) (requestEnv w c used b) =
    some (.go unit (requestEnv w c used (b ||| bits (blurFacts.filter c.fact)))) := by
  obtain ⟨⟨viewer, f1, f2, blur, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ := c
  cases blur with
  | none => exact Eq.trans (by krfl) (congrArg (fun b => some (Out.go unit (requestEnv w _ used b))) (Nat.or_zero b).symm)
  | some s =>
    let word : VerifyBlurSupport → Nat
      | .Supported => 131072 | .Unsupported => 262144 | .IosNeedsUpdate => 524288 | .AndroidNeedsUpdate => 1048576
    refine Eq.trans (b := some (.go unit (requestEnv w
      ⟨⟨viewer, f1, f2, some s, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ used (b ||| word s)))) ?_ ?_ <;> cases s <;> krfl

/-! ## The function -/

def requestFactList : List Fact := [.VIEWER_LOGGED_OUT] ++ requestViewerFacts ++ [.VIEWER_HAS_NOTIF_FILTERS] ++
  clientFlags.map (·.2) ++ blurFacts ++ countryFlags.map (·.2)

theorem request_end (n b : Nat) : (stmts (G (n + 5)) [] (afterFlags (R 12)) (requestEnv w c used b)).map result =
    some (.int (b &&& (used &&& (2 ^ 27 - 1)))) := by krfl
theorem request_run (n : Nat) : (stmts (G (n + 5)) [] (R 4) (requestEnv w c used 0)).map result =
    some (.int (bits (requestFactList.filter c.fact) &&& (used &&& (2 ^ 27 - 1)))) := by
  have go4 := viewer_match w c used n 0
  have go11 := fun b => blur_match w c used n b
  have a4 : R 4 = .cons (headOf (R 4)) (R 5) := by krfl
  have a11 : afterFlags (R 5) = .cons (headOf (R 11)) (R 12) := by krfl
  rw [show stmts (G (n + 5)) [] (R 4) _ = _ from (congrArg (stmts _ _ · _) a4).trans (stmts_go go4),
    run_flags_of (requestEnv_bits w c used) rfl c.fact (R 5) clientFlags (clientFlags.map (·.2)) (by krfl) rfl
      (client_flags w c used n), a11, stmts_go (go11 _),
    run_flags_of (requestEnv_bits w c used) rfl c.fact (R 12) countryFlags (countryFlags.map (·.2)) (by krfl) rfl
      (country_flags w c used n), request_end]
  simp only [requestFactList, blurFacts, List.filter_append, bits_append, Nat.zero_or, Nat.or_assoc]

abbrev requestTest : Rs := .bin "==" (.var "wanted") (.int 0 "")
abbrev requestStop : Rs := .blk (.cons (.semi (.ret (.int 0 ""))) .nil)
theorem request_start (n : Nat) :
    runFn (G (n + 5)) Src.requestFacts.code [viewerFeaturesV w c.facts, countriesV c.facts, .int used] =
      ((stmts (G (n + 5)) [] (R 1) (requestBase w c used)).map (·.pop 3)).map result := by krfl
theorem request_second : R 1 = .cons (.ite requestTest requestStop (.tup .nil)) (R 2) := by krfl
theorem request_test (n : Nat) : exec (G (n + 5)) [] requestTest (requestBase w c used) =
    some (.go (.bool (used &&& (2 ^ 27 - 1) == 0)) (requestBase w c used)) := by krfl
theorem request_lets (n : Nat) : stmts (G (n + 5)) [] (R 2) (requestBase w c used) =
    stmts (G (n + 5)) [] (R 4) (requestEnv w c used 0) := by krfl

/-- `request_facts` is the word of the facts that hold, cut to the facts asked for among the first 27. -/
theorem request_facts (n : Nat) :
    (G (n + 6)).call "request_facts" [viewerFeaturesV w c.facts, countriesV c.facts, .int used] =
      some (.int (word c.fact &&& (used &&& (2 ^ 27 - 1)))) := by
  rw [← word_mask c.fact requestFactList _ (by
    intro f h _
    have : (2 ^ 27 - 1).testBit f.ctorIdx = true := by
      rw [Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
    revert this; clear h; cases f <;> decide)]
  rw [call_eq (n + 5) _ (r := Src.requestFacts.code) (by krfl), request_start, request_second]
  by_cases z : used &&& (2 ^ 27 - 1) = 0
  · rw [stmts_return (request_test w c used n) (by simp [z]) (v := .int 0) rfl, z]
    simp only [Option.map_some, Out.pop, result, Nat.and_zero]
  · rw [stmts_go (exec_skip (request_test w c used n) (by simp [z]) rfl), request_lets, Option.map_map]
    refine Eq.trans ?_ (request_run w c used n)
    congr 1; funext o; cases o <;> rfl
end GuardProof
