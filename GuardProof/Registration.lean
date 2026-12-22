import DecisionEngine

/-!
# Start-up with X's own checks and names

`named_policy` calls three functions that are not parsed: `rule::validate`, `Rule::is_user_only` and
`interned_name`. For the engine they are arbitrary, and each can stop the service. `registered` writes them
out by hand from `rules/rule_spec/rule.rs`, `rules/engine.rs` and `rule_name` in `rules/rule_spec.rs`, for the
actions that `decodeRule` reads. With them, `registers` runs the published `named_policy` on both timeline
levels, in the order and with the table of names of `RuleEngine::with_country_lists`. It does not panic.

Several rules share a name here, as in X's service: `rule_name` depends on the ID and the action only. So
the check for a rule that is wired twice compares rules, not only names.
`checks/VisibilityGuards.py` compares the names with those that the published Rust hands out.
-/
namespace GuardProof
open TimelineProof (assoc)
open DecisionProof (beq project)
open DecisionEngine (levelLists)
set_option autoImplicit false

/-- `strum(serialize_all = "snake_case")`. -/
def snake (s : String) : List Char := match s.toList with
  | [] => []
  | c :: cs => c.toLower :: cs.flatMap fun c => if c.isUpper then ['_', c.toLower] else [c]
/-- `X` of `T::X`. -/
def variant (s : String) : String := String.ofList ((s.toList.dropWhile (· != ':')).drop 2)

/-- The `strum(serialize = ..)` names of `DropAs`. The other variants have their own name. -/
def dropNames : List (String × String) := [
  ("UnspecifiedReason", "unspecified"), ("PossiblyUndesirable", "undesirable"), ("ContainNsfwMedia", "nsfw_media"),
  ("AuthorAccountIsInactive", "inactive"), ("AuthorIsSuspended", "suspended"), ("AuthorIsDeactivated", "deactivated"),
  ("AuthorIsProtected", "protected"), ("TweetIsBounced", "bounced"), ("TweetIsNullcast", "nullcast"),
  ("NsfwHighPrecisionSafetyResult", "safety_result"), ("NsfwViewerLoggedOut", "logged_out"),
  ("NsfwViewerIsUnderage", "underage"), ("NsfwViewerHasNoStatedAge", "no_stated_age")]

/-- `part` occurs in the list. -/
def occurs (part : List Char) : List Char → Bool
  | [] => part.isEmpty
  | c :: cs => part.isPrefixOf (c :: cs) || occurs part cs

/-- `rule_name`, for a drop and for a blur without a prompt. The reason is left out if the ID contains it,
underscores aside. -/
def ruleName (id action : TimelineProof.Val) : Option String := do
  let .ctor i [] := id | none
  let (kind, reason) ← match action with
    | .ctor "ActionSpec::Drop" [.ctor r []] =>
      some ("/drop", ((assoc (variant r) dropNames).map (·.toList)).getD (snake (variant r)))
    | .ctor "ActionSpec::MediaRestriction" [.ctor "MediaRestriction::MediaInterstitial"
        [.struct "MediaInterstitial" [("reason", .ctor r _), ("prompt", .ctor "None" [])]]] =>
      some ("/blur", if variant r = "PossiblyUndesirable" then "undesirable".toList else snake (variant r))
    | _ => none
  let id := snake (variant i)
  let squashed := List.filter (· != '_')
  return String.ofList (id ++ kind.toList ++ if occurs (squashed reason) (squashed id) then [] else '/' :: reason)

/-- An entry `(id, action, name)` of the table. -/
def nameIn : TimelineProof.Val → Option String | .tup [_, _, .str n] => some n | _ => none
/-- `interned_name`: the name that this ID and action have, or a new one. It panics if another ID or action
has that name. -/
def internedName (T : List TimelineProof.Val) (id action : TimelineProof.Val) : Option (String × List TimelineProof.Val) :=
  match T.find? fun | .tup [i, a, _] => beq i id && beq a action | _ => false with
  | some e => (nameIn e).map (·, T)
  | none => (ruleName id action).bind fun n =>
    if T.any (nameIn · == some n) then none else some (n, T ++ [.tup [id, action, .str n]])

mutual
/-- The `NamedCond`s in a condition, with their names. -/
def namedIn : TimelineProof.Val → List (String × TimelineProof.Val)
  | .struct "NamedCond" [("name", .str n), ("condition", c)] => (n, c) :: namedIn c
  | .ctor _ vs | .list vs => namedInAll vs
  | _ => []
def namedInAll : List TimelineProof.Val → List (String × TimelineProof.Val)
  | [] => []
  | v :: vs => namedIn v ++ namedInAll vs
end
/-- `rule::validate`: two conditions with one name must be equal. A value is a finite tree, so it has no
cycle, which is the other thing that the function looks for. No audience has a named condition. -/
def conflicting : List (String × TimelineProof.Val) → Option TimelineProof.Val
  | [] => none
  | (n, c) :: t => if t.any fun d => d.1 == n && !beq d.2 c then some (.ctor "DescriptionError::ConflictingName" [.str n])
      else conflicting t
def validated (rs : List TimelineProof.Val) : Option TimelineProof.Val :=
  conflicting (rs.flatMap fun r => ((project "when" r).map namedIn).getD [])

/-- `Rule::is_user_only`. Drops and blurs, the actions that `decodeRule` reads, are allowed. -/
def readsNoPost (v : TimelineProof.Val) : Bool := match TimelineProof.decodeRule v with
  | some r => (r.audience.cond.leaves ++ r.cond.leaves).all fun | .user _ => true | .post _ => false
  | none => false

/-- `W` with X's checks and names. -/
def registered (W : DecisionProof.World) : DecisionProof.World :=
  { W with invalid := validated, userOnly := readsNoPost, intern := internedName }

/-- `named_policy(names, l.spec().rules().lists())`: the policy and the table after it. -/
def register (W : DecisionProof.World) (T : List TimelineProof.Val) (l : String) : Option (TimelineProof.Val × List TimelineProof.Val) :=
  (levelLists l).bind fun lists => match DecisionProof.call W 6 "named_policy" [.list T, lists] with
    | .ok pol [.list T] => some (pol, T)
    | _ => none

/-- The table after `FilterAll`, the first level and the only one before `TimelineHome`. It has one rule. -/
def afterFilterAll : List TimelineProof.Val := ((internedName [] (.ctor "RuleId::FilterAll" [])
  (.ctor "ActionSpec::Drop" [.ctor "DropAs::UnspecifiedReason" []])).map (·.2)).getD []

/-- The names after the first three levels. -/
def startUpNames (W : DecisionProof.World) : Option (List String) :=
  (register (registered W) afterFilterAll "SafetyLevel::TimelineHome").bind fun (_, T) =>
    (register (registered W) T "SafetyLevel::TimelineHomeRecommendations").map fun (_, T) => T.filterMap nameIn

/-- What they are. The check compares this list with the published Rust. -/
def handedOut : List String :=
  ["filter_all/drop/unspecified", "suspended_author/drop", "deactivated_author/drop",
   "erased_author/drop/inactive", "offboarded_author/drop/inactive", "protected_author/drop",
   "viewer_blocks_author/drop", "viewer_mutes_author/drop", "viewer_mutes_retweets/drop/unspecified",
   "pdna/drop/safety_result", "bounce/drop/bounced", "spam/drop/undesirable",
   "for_emergency_use_only/drop/unspecified", "fosnr_hateful_conduct/drop/undesirable",
   "fosnr_violent_speech/drop/undesirable", "fosnr_abuse/drop/undesirable",
   "fosnr_civic_integrity/drop/undesirable", "nullcasted_tweet/drop", "stale_tweet/drop/unspecified",
   "legal_takedown/drop/unspecified", "local_laws_takedown/drop/unspecified",
   "regulated_goods_gambling/drop/local_laws_withheld", "sensitive_viewer_logged_out/drop",
   "sensitive_viewer_underage/drop", "sensitive_viewer_no_stated_age/drop", "exclusive_tweet/drop",
   "trusted_friends_tweet/drop/unspecified", "geo_restricted_media/drop/unspecified",
   "nsfw_high_precision/blur/nudity", "nsfw_high_precision/blur/sensitive",
   "gore_and_violence_high_precision/blur", "nsfw_card_image/blur/sensitive", "nsfw_admin/blur/sensitive",
   "nsfw_user/blur/sensitive_user", "nsfw_user_author/drop/nsfw_media", "nsfw_admin_author/drop/nsfw_media",
   "nsfw_high_recall_user_label/drop/unspecified", "nsfw_high_precision_user_label/drop/unspecified",
   "nsfw_avatar_image_user_label/drop/unspecified", "nsfw_banner_image_user_label/drop/unspecified",
   "nsfw_near_perfect_user_label/drop/unspecified", "spam_high_recall_user_label/drop/unspecified",
   "compromised_user_label/drop/unspecified", "read_only_user_label/drop/unspecified",
   "impersonation_high_precision_user_label/drop/unspecified",
   "abusive_high_recall_user_label/drop/unspecified", "do_not_amplify_user_label/drop/unspecified",
   "dmca_media/drop/unspecified", "nsfw_user_tweet_flag/drop/nsfw_media",
   "nsfw_admin_tweet_flag/drop/nsfw_media", "gore_and_violence_high_precision/drop/nsfw_media",
   "nsfw_high_recall/drop/nsfw_media", "nsfw_high_precision/drop/nsfw_media",
   "nsfw_card_image/drop/nsfw_media", "do_not_amplify/drop/undesirable", "malicious_url/drop/undesirable",
   "spam_high_recall/drop/undesirable", "brazil_election_legal/drop/undesirable",
   "fosnr_abuse_insults/drop/undesirable"]

-- The kernel registers both levels once, for all guards, facts and conditions.
set_option maxRecDepth 100000 in
kernel_eq registers : startUpNames = fun _ => some handedOut

theorem register_some {W : DecisionProof.World} {T : List TimelineProof.Val} {l : String} {x : TimelineProof.Val × List TimelineProof.Val}
    (h : register W T l = some x) : ∃ lists, levelLists l = some lists ∧
      DecisionProof.call W 6 "named_policy" [.list T, lists] = .ok x.1 [.list x.2] := by
  obtain ⟨lists, e, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨lists, e, ?_⟩
  split at h
  · next k => cases h; exact k
  · cases h
/-- With X's checks and names, `named_policy` returns for `TimelineHome` and then for
`TimelineHomeRecommendations`, whatever the guards, the facts and the conditions are. -/
theorem registered_returns (W : DecisionProof.World) : ∃ lh lr ph pr T T',
    levelLists "SafetyLevel::TimelineHome" = some lh ∧ levelLists "SafetyLevel::TimelineHomeRecommendations" = some lr ∧
    DecisionProof.call (registered W) 6 "named_policy" [.list afterFilterAll, lh] = .ok ph [.list T] ∧
    DecisionProof.call (registered W) 6 "named_policy" [.list T, lr] = .ok pr [.list T'] := by
  obtain ⟨⟨ph, T⟩, a, h⟩ := Option.bind_eq_some_iff.1 (congrFun registers W)
  obtain ⟨⟨pr, T'⟩, b, -⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨lh, eh, ch⟩ := register_some a
  obtain ⟨lr, er, cr⟩ := register_some b
  exact ⟨lh, lr, ph, pr, T, T', eh, er, ch, cr⟩

/-! ### These checks can fail -/

/-- A post rule in a user list, one name for two actions, and one name for two conditions are found. -/
theorem checks_fail : readsNoPost (.struct "Rule" [("id", .ctor "RuleId::Spam" []), ("audience", .ctor "Audience::Everyone" []),
      ("when", .ctor "RuleCond::Leaf" [.ctor "Predicate::Post" [.ctor "PostLeaf::TweetIsRetweet" []]]),
      ("action", .ctor "ActionSpec::Drop" [.ctor "DropAs::UnspecifiedReason" []])]) = false ∧
    internedName [.tup [.ctor "RuleId::Pdna" [], .tup [], .str "spam/drop/unspecified"]] (.ctor "RuleId::Spam" [])
      (.ctor "ActionSpec::Drop" [.ctor "DropAs::UnspecifiedReason" []]) = none ∧
    (conflicting [("a", .bool true), ("a", .bool false)]).isSome = true := by decide +kernel
end GuardProof
