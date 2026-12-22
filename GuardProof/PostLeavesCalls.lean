import GuardProof.PostLeaves
import GuardProof.Takedowns

/-! # `PostLeaf::holds`: the leaves that compute, and all leaves together -/
namespace GuardProof
open Visibility
set_option maxRecDepth 20000

variable (w : World) (n : Nat) (c : Ctx)

theorem holds_through {l : PostLeaf} {f : String} {us : List Val} {b : Bool} {x : Option Val}
    (only : ∀ h : Fn, runFn ((G (n + 8)).patch f h) Src.postLeafHolds.code [postLeafV w l, ctxV w c] =
      runFn ((G (n + 8)).patch f fun _ => h us) Src.postLeafHolds.code [postLeafV w l, ctxV w c])
    (k : (G (n + 8)).call f us = some (.bool b))
    (e : runFn ((G (n + 8)).patch f fun _ => some (.bool b)) Src.postLeafHolds.code [postLeafV w l, ctxV w c] = x) :
    postHolds w n c l = x := by
  rw [postHolds, call_eq (n + 8) _ (r := Src.postLeafHolds.code) (by krfl)]
  exact through only k e

/-- The comparison with a post's time, for any clock. -/
theorem created_call (ms t : Nat) (facts c2 edges c4 p c6 c7) :
    runFn ((G (n + 8)).patch "tweet_timestamp_ms" fun _ => some (.int t)) Src.postLeafHolds.code
      [postLeafV w (.TweetCreatedAfter ms), ctxV w ⟨facts, c2, edges, c4, some p, c6, c7⟩] = some (.bool (decide (ms < t))) := by
  krfl
theorem created_after (ms : Nat) (h : ∀ p, c.post = some p → p.id < 2 ^ 64) :
    postHolds w n c (.TweetCreatedAfter ms) = some (.bool ((PostLeaf.TweetCreatedAfter ms).holds c)) := by
  cases hp : c.post with
  | none =>
    obtain ⟨facts, c2, edges, c4, post, c6, c7⟩ := c
    cases (show post = _ from hp); krfl
  | some p =>
    rw [PostLeaf.holds, hp, Option.any_some]
    have k := timestamp (n + 7) p.id (h p hp)
    generalize timestampMs p.id = t at k ⊢
    obtain ⟨facts, c2, edges, c4, post, c6, c7⟩ := c
    cases (show post = _ from hp)
    rw [postHolds, call_eq (n + 8) _ (r := Src.postLeafHolds.code) (by krfl)]
    exact through (f := "tweet_timestamp_ms") (us := [.int p.id]) (fun h => by krfl) k (created_call w n ..)
theorem has_tweet_label (l : Label) :
    postHolds w n c (.TweetHasLabel l) = some (.bool ((PostLeaf.TweetHasLabel l).holds c)) := by
  obtain ⟨facts, c2, edges, c4, post, c6, c7⟩ := c
  cases post with
  | none => krfl
  | some p =>
    exact holds_through w n _ (f := "SafetyLabelMap::has_label") (us := [labelsV w p.labels, labelV w l])
      (fun h => by krfl) (has_label w (n + 4) p.labels l) (by krfl)
theorem has_reacted_label (l : Label) :
    postHolds w n c (.ReactedToPostHasLabel l) = some (.bool ((PostLeaf.ReactedToPostHasLabel l).holds c)) := by
  obtain ⟨facts, c2, edges, c4, post, c6, c7⟩ := c
  cases post with
  | none => krfl
  | some p =>
    exact holds_through w n _ (f := "SafetyLabelMap::has_label") (us := [labelsV w p.reactedLabels, labelV w l])
      (fun h => by krfl) (has_label w (n + 4) p.reactedLabels l) (by krfl)
theorem in_legal_takedown : postHolds w n c .TweetLegalTakedownInRequestCountry =
    some (.bool (PostLeaf.TweetLegalTakedownInRequestCountry.holds c)) := by
  obtain ⟨facts, c2, edges, c4, post, c6, c7⟩ := c
  cases post with
  | none => krfl
  | some p =>
    exact holds_through w n _ (f := "TweetFeatures::legal_takedown_in")
      (us := [tweetV p.tweet, optV .str facts.country]) (fun h => by krfl)
      (legal_takedown (n + 2) p.tweet facts.country) (by krfl)
theorem in_local_takedown : postHolds w n c .TweetLocalLawsTakedownInRequestCountry =
    some (.bool (PostLeaf.TweetLocalLawsTakedownInRequestCountry.holds c)) := by
  obtain ⟨facts, c2, edges, c4, post, c6, c7⟩ := c
  cases post with
  | none => krfl
  | some p =>
    exact holds_through w n _ (f := "TweetFeatures::local_laws_takedown_in")
      (us := [tweetV p.tweet, optV .str facts.country]) (fun h => by krfl)
      (local_takedown (n + 2) p.tweet facts.country) (by krfl)
theorem in_geo : postHolds w n c .TweetMediaGeoRestrictedInRequestCountry =
    some (.bool (PostLeaf.TweetMediaGeoRestrictedInRequestCountry.holds c)) := by
  obtain ⟨facts, c2, edges, c4, post, c6, c7⟩ := c
  cases post with
  | none => krfl
  | some p =>
    exact holds_through w n _ (f := "TweetFeatures::media_restricted_in")
      (us := [tweetV p.tweet, optV .str facts.country]) (fun h => by krfl)
      (geo_restricted (n + 5) p.tweet facts.country) (by krfl)
theorem in_allowed_country : postHolds w n c .ViewerIsInAllowedCountry =
    some (.bool (PostLeaf.ViewerIsInAllowedCountry.holds c)) := by
  obtain ⟨facts, c2, edges, c4, post, c6, c7⟩ := c
  cases post with
  | none => krfl
  | some p =>
    obtain ⟨p1, p2, p3, p4, control, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := p
    cases control with
    | none => krfl
    | some k =>
      obtain ⟨arm, root, invited, codes, country⟩ := k
      cases country with
      | none => krfl
      | some s =>
        exact holds_through w n _ (f := "allows_country") (us := [.list (codes.map .str), .str s])
          (fun h => by krfl) (allows_country (n + 5) codes s) (by krfl)
theorem invited_logged_in (i : Nat) (p : Profile) (v : Bool) (q : Post) (k : Control)
    (hv : c.facts.viewer = .LoggedIn i p v) (hq : c.post = some q) (hk : q.control = some k) :
    postHolds w n c .ViewerIsInvitedToConversation = some (.bool (k.invited.contains i)) := by
  have e : postHolds w n c .ViewerIsInvitedToConversation =
      ((((match (((hasV (.int i) (k.invited.map .int)).map Val.bool).map (fun v => Out.go v
          [("viewer_id", .int i), ("control", .data "ConversationControl" "ConversationControl"
              [("arm", armV k.arm), ("conversation_tweet_author_id", .int k.rootAuthor),
              ("invited_user_ids", .list (k.invited.map .int)), ("allowed_country_codes", .list (k.allowedCodes.map .str))]),
             ("ctx", ctxV w c), ("self", postLeafV w .ViewerIsInvitedToConversation)])).map result with
        | some (.bool b) => some (Val.bool b)
        | _ => none).map (fun v => Out.go v [("ctx", ctxV w c), ("self", postLeafV w .ViewerIsInvitedToConversation)])).map
          (Out.pop 2)).map (Out.pop 2)).map result := by
    obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, edges, c4, post, c6, c7⟩ := c
    obtain ⟨p1, p2, p3, p4, control, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := q
    cases (show viewer = _ from hv); cases (show control = _ from hk); cases (show post = _ from hq)
    krfl
  rw [e, hasV_enc .int (fun _ _ => rfl) i k.invited]; rfl
theorem is_invited : postHolds w n c .ViewerIsInvitedToConversation =
    some (.bool (PostLeaf.ViewerIsInvitedToConversation.holds c)) := by
  cases hq : c.post with
  | none =>
    obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, edges, c4, post, c6, c7⟩ := c
    cases (show post = _ from hq); cases viewer <;> krfl
  | some p =>
    cases hk : p.control with
    | none =>
      obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, edges, c4, post, c6, c7⟩ := c
      obtain ⟨p1, p2, p3, p4, control, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := p
      cases (show control = _ from hk); cases (show post = _ from hq); cases viewer <;> krfl
    | some k =>
      cases hv : c.facts.viewer with
      | LoggedOut =>
        obtain ⟨⟨viewer, f1, f2, f3, f4, f5, f6, f7, f8⟩, c2, edges, c4, post, c6, c7⟩ := c
        obtain ⟨p1, p2, p3, p4, control, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := p
        cases (show control = _ from hk); cases (show post = _ from hq); cases (show viewer = _ from hv); krfl
      | LoggedIn i q v =>
        rw [invited_logged_in w n c i q v p k hv hq hk, PostLeaf.holds, hq, Option.any_some, hk, Option.any_some, hv]
        rfl

/-- What a `Ctx` must satisfy to stand for a Rust value: post numbers are `u64`. -/
def Valid (c : Ctx) : Prop := ∀ p, c.post = some p → p.id < 2 ^ 64

/-- `PostLeaf::holds` is the model's `PostLeaf.holds`, for every leaf. -/
theorem post_holds (v : Valid c) (l : PostLeaf) : postHolds w n c l = some (.bool (l.holds c)) := by
  cases h : PostLeaf.computes l with
  | false => exact plain_holds w n c l h
  | true =>
    cases l with
    | TweetCreatedAfter ms => exact created_after w n c ms v
    | TweetHasLabel l => exact has_tweet_label w n c l
    | ReactedToPostHasLabel l => exact has_reacted_label w n c l
    | TweetLegalTakedownInRequestCountry => exact in_legal_takedown w n c
    | TweetLocalLawsTakedownInRequestCountry => exact in_local_takedown w n c
    | TweetMediaGeoRestrictedInRequestCountry => exact in_geo w n c
    | ViewerIsInvitedToConversation => exact is_invited w n c
    | ViewerIsInAllowedCountry => exact in_allowed_country w n c
    | _ => cases h
end GuardProof
