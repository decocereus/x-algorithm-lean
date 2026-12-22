import GuardProof.Candidate
import GuardProof.Request

/-! # `UserLeaf::holds` -/
namespace GuardProof
open Visibility
set_option maxRecDepth 20000

variable (w : World) (n : Nat) (c : Ctx)

/-- `l.holds(ctx)`. -/
def userHolds (l : UserLeaf) : Option Val := (G (n + 9)).call "UserLeaf::holds" [userLeafV l, ctxV w c]

theorem idx_author : ∀ a b : AuthorLabel, a.ctorIdx = b.ctorIdx → a = b := by
  intro a b h
  have (a : AuthorLabel) : (AuthorLabel.ofNat a.ctorIdx) = a := by cases a <;> rfl
  rw [← this a, ← this b, h]
theorem underage_leaf (i : Nat) (p : Profile) (v : Bool) (h : c.facts.viewer = .LoggedIn i p v) :
    userHolds w n c .ViewerUnderage = some (.bool (underage p)) := by
  have e : userHolds w n c .ViewerUnderage =
      ((((match (G (n + 8)).call "ViewerProfile::is_underage" [profileV p] with
        | some (.bool b) => some (Val.bool b)
        | _ => none).map (fun v => Out.go v [("ctx", ctxV w c), ("self", userLeafV .ViewerUnderage)])).map
          (Out.pop 2)).map (Out.pop 2)).map result := by
    obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ := c
    cases (show viewer = .LoggedIn i p v from h)
    krfl
  rw [e, is_underage (n + 5) p]; rfl

theorem user_holds (l : UserLeaf) : userHolds w n c l = some (.bool (l.holds c)) := by
  cases l with
  | RequestCountryIn x =>
    refine bool_congr ?_ (lists_test (c.facts.listed · c.facts.country) x); cases x <;> krfl
  | ViewerAccountOrRequestCountryIn x =>
    refine bool_congr ?_ (lists_test c.facts.accountOrRequest x); cases x <;> krfl
  | ClientHas x => refine bool_congr ?_ (bitsOf_test idx_client c.facts.switches x); cases x <;> krfl
  | RuleSwitchEnabled x => refine bool_congr ?_ (bitsOf_test idx_rule c.facts.ruleSwitches x); cases x <;> krfl
  | ViewerFollowsAuthor | ViewerBlocksAuthor | ViewerMutesAuthor | ViewerIsBlockedByAuthor
  | AuthorFollowsViewer => exact bool_congr (by krfl) (edge_test c.edges _)
  | AuthorHasLabel x => refine bool_congr ?_ (bitsOf_test idx_author c.author.labels x); cases x <;> krfl
  | AuthorBlocksOuterAuthor | OuterAuthorFollowsAuthor =>
    obtain ⟨c1, c2, c3, quote, c5, c6, c7⟩ := c
    cases quote with
    | none => krfl
    | some q => exact bool_congr (by krfl) (edge_test q.2 _)
  | IsQuotedInnerTweet | IsSourceTweet => obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c; cases c7 <;> krfl
  | IsSelfQuote => obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c; cases c4 <;> krfl
  | RequestCountryIs s =>
    obtain ⟨⟨viewer, country, f2, f3, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ := c
    cases country <;> krfl
  | ClientVerifyBlurSupportIs s =>
    obtain ⟨⟨viewer, f1, f2, blur, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ := c
    cases blur with
    | none => krfl
    | some b => cases b <;> cases s <;> krfl
  | SearchQueryScopedToAuthor | ViewerOptInSafeSearch | ViewerOptInHideBlockedAndMuted =>
    -- with and without a `SearchContext`
    obtain ⟨code, inj, bare⟩ := w
    obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ := c
    cases bare <;> cases f6 <;> cases f7 <;> cases f8 <;> krfl
  | ViewerUnderage =>
    cases h : c.facts.viewer with
    | LoggedOut =>
      obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ := c
      cases (show viewer = .LoggedOut from h); krfl
    | LoggedIn i p v =>
      rw [underage_leaf w n c i p v h, UserLeaf.holds, Ctx.profile, h]; rfl
  | ViewerNoStatedAge =>
    obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ := c
    cases viewer with
    | LoggedOut => krfl
    | LoggedIn i p v => obtain ⟨_, age⟩ := p; cases age <;> krfl
  | AuthorIsSuspended | AuthorIsDeactivated | AuthorIsErased
  | AuthorIsOffboarded | AuthorIsProtected | AuthorIsNsfwUser | AuthorIsNsfwAdmin | AuthorHasDefaultProfileImage
  | AuthorIsNewAccount | AuthorHasConfirmedEmail | AuthorHasVerifiedPhone => krfl
  | _ =>
    obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, c3, c4, c5, c6, c7⟩ := c
    cases viewer <;> krfl
end GuardProof
