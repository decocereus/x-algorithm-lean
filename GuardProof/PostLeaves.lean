import GuardProof.CandidatePost

/-! # `PostLeaf::holds`: the leaves that read a field or an edge -/
namespace GuardProof
open Visibility
set_option maxRecDepth 20000

variable (w : World) (n : Nat) (c : Ctx)

/-- `l.holds(ctx)`. -/
def postHolds (l : PostLeaf) : Option Val := (G (n + 9)).call "PostLeaf::holds" [postLeafV w l, ctxV w c]

theorem some_leaf {α} {P : Prop} (o : Option α) (_ : o = none → P) (_ : ∀ a, o = some a → P) : P := by
  cases o <;> simp_all
/-- The leaves that need a lemma about a list, a number or a label set. -/
def PostLeaf.computes : PostLeaf → Bool
  | .TweetCreatedAfter _ | .TweetHasLabel _ | .ReactedToPostHasLabel _ | .TweetLegalTakedownInRequestCountry
  | .TweetLocalLawsTakedownInRequestCountry | .TweetMediaGeoRestrictedInRequestCountry
  | .ViewerIsInvitedToConversation | .ViewerIsInAllowedCountry => true
  | _ => false

theorem plain_holds (l : PostLeaf) (h : PostLeaf.computes l = false) : postHolds w n c l = some (.bool (l.holds c)) := by
  obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, edges, c4, post, c6, c7⟩ := c
  cases l with
  | TweetCreatedAfter _ | TweetHasLabel _ | ReactedToPostHasLabel _ | TweetLegalTakedownInRequestCountry
  | TweetLocalLawsTakedownInRequestCountry | TweetMediaGeoRestrictedInRequestCountry
  | ViewerIsInvitedToConversation | ViewerIsInAllowedCountry => cases h
  | ViewerMutesRetweetsFromAuthor | ViewerIsFollowedByConversationRootAuthor | ViewerFollowsConversationRootAuthor
  | ViewerSuperFollowsConversationRootAuthor | ViewerIsTrustedFriendsListMemberOrOwner
  | ViewerIsOutsideNarrowcastPlace => exact bool_congr (by krfl) (edge_test edges _)
  | ViewerIsInConversationRootAuthorNetwork =>
    exact bool_congr (a := (!(edges.toNat &&& 2 ^ Hydrator.RootFollowsViewer.ctorIdx == 0)) ||
        !(edges.toNat &&& 2 ^ Hydrator.RootFollowsViewerSecondDegree.ctorIdx == 0)) (by krfl)
      (by rw [edge_test, edge_test]; rfl)
  | TweetIsCommunityTweet => exact some_leaf post (fun h => by cases h; krfl) fun p h => by cases h; exact isSome_flag _ .int _ (by krfl)
  | TweetHasExclusiveContent => exact some_leaf post (fun h => by cases h; krfl) fun p h => by cases h; exact isSome_flag _ .int _ (by krfl)
  | TweetIsTrustedFriendsTweet => exact some_leaf post (fun h => by cases h; krfl) fun p h => by cases h; exact isSome_flag _ .int _ (by krfl)
  | TweetHasArticle => exact some_leaf post (fun h => by cases h; krfl) fun p h => by cases h; exact isSome_flag _ .int _ (by krfl)
  | TweetHasNarrowcastPlace => exact some_leaf post (fun h => by cases h; krfl) fun p h => by cases h; exact isSome_flag _ .int _ (by krfl)
  | TweetIsRetweet =>
    cases post with
    | none => krfl
    | some p => obtain ⟨_, source⟩ := p; cases source <;> krfl
  | ViewerIsConversationAuthor =>
    cases post with
    | none => krfl
    | some p =>
      obtain ⟨_, _, t⟩ := p; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, author⟩ := t
      cases author <;> cases viewer <;> krfl
  | ViewerSuperFollowsAuthor =>
    cases post with
    | none => krfl
    | some p =>
      obtain ⟨_, _, t⟩ := p; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, author⟩ := t
      cases author
      · krfl
      · exact bool_congr (by krfl) (congrArg (true && ·) (edge_test edges .SuperFollowsExclusive))
  | TweetHasConversationControl a =>
    cases post with
    | none => krfl
    | some p =>
      obtain ⟨_, _, _, _, control⟩ := p
      cases control with
      | none => krfl
      | some k => obtain ⟨arm⟩ := k; cases a <;> cases arm <;> krfl
  | ViewerIsConversationRootAuthor =>
    cases post with
    | none => cases viewer <;> krfl
    | some p => obtain ⟨_, _, _, _, control⟩ := p; cases control <;> cases viewer <;> krfl
  | ViewerIsCommunityModerator =>
    cases post with
    | none => cases viewer <;> krfl
    | some p => obtain ⟨_, _, _, _, _, _, _, m⟩ := p; cases m <;> cases viewer <;> krfl
  | TweetArticleIsPublished =>
    cases post with
    | none => krfl
    | some p =>
      obtain ⟨_, _, _, _, _, _, _, _, _, l⟩ := p
      cases l with
      | none => krfl
      | some l => cases l <;> krfl
  | TweetIsSupersededEdit =>
    cases post with
    | none => krfl
    | some p =>
      obtain ⟨_, _, t⟩ := p; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, latest⟩ := t
      cases latest <;> krfl
  | ViewerAgeVerified =>
    cases viewer with
    | LoggedOut => krfl
    | LoggedIn i p v => cases v <;> krfl
  | ViewerHasMatchingMutedKeyword | ViewerHasMatchingMutedKeywordExcludingFollowed =>
    cases post <;> cases viewer <;> krfl
  | TweetNsfwUserFlag | TweetNsfwAdminFlag | TweetHasDmcaMedia | TweetIsNullcast | TweetCommunityTweetIsHidden
  | TweetCommunityTweetAuthorIsRemoved | ViewerIsRemovedFromCommunity | ReactedToAuthorIsProtected | TweetHasMedia
  | ViewerIsBlockedByConversationRootAuthor => cases post <;> krfl
end GuardProof
