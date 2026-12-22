import DecisionProof.Engine

/-!
# `MUST_HAVE`, from its text

`Engine.lean` gives the parsed `Hydrators::must_have` the set of `Visibility.lean`. Upstream computes that
set in a constant: a `while let` loop over all nodes that asks each for the tier of its declared stake.
Here the loop, `Hydrator::is_best_effort`, `Hydrator::spec` with its helpers, the builders of `NodeSpec` and
`Stake::tier` are parsed, and `must_have_source` says that they give the same set.

By hand, from what these texts do not contain:

* `Hydrators::of(h)` is bit `h as u8`. Its text, `Self(1 << hydrator as u8)`, is outside the fragment. The
  position of a variant in the parsed `enum` is its discriminant, as `variants_match_discriminants` asserts
  upstream.
* `Hydrator::VARIANTS`, which `strum` derives, is the list of the variants in the order of the `enum`.
* The items inside a function, and `use`, mean what `within` says. `while let` means what `spin` says.
-/
namespace DecisionProof

/-! ## Source text -/
namespace Src

/-! ### `visibility-filtering/hydration/inventory.rs` -/

engine_item tier r#"const fn tier(self) -> Tier {
        match self {
            Stake::Exists | Stake::MustHave => Tier::MustHave,
            Stake::BestEffort => Tier::BestEffort,
            Stake::Absent(tier) => tier,
        }
    }"#

/-! ### `visibility-filtering/hydration/hydrator.rs` -/

engine_item actors r#"const ACTORS: &str = "actor_profile";"#

engine_item viewerEdges r#"const VIEWER_EDGES: &str = "viewer_author_edges";"#

engine_item hydratorDecl r#"enum Hydrator {
    PureCore,
    Tweet,
    ConversationControl,
    TweetSafetyLabels,
    ViewerAccount,
    ViewerExtendedProfile,
    ViewerSafety,
    ViewerLabels,
    AuthorSafety,
    AuthorLabels,
    Blocks,
    Mutes,
    Follows,
    MuteRetweets,
    BlockedByAuthor,
    BlockedByReplyRoot,
    SuperFollowsExclusive,
    RootFollowsViewer,
    RootFollowsViewerSecondDegree,
    SuperFollowsRoot,
    ViewerFollowsRoot,
    BlockedByConversationRoot,
    ConversationRootPost,
    BlockedByConversationRootPost,
    ViewerCountry,
    CommunityModeration,
    CommunityModerator,
    CommunityViewerRemoved,
    ArticleLifecycle,
    ArticleMedia,
    TrustedFriends,
    OutsideNarrowcastPlace,
    QuotedTweet,
    AuthorBlocksOuterAuthor,
    OuterAuthorFollowsAuthor,
    ReactedToPostSafetyLabels,
    ReactedToAuthorSafety,
    ViewerNotificationFilters,
    ViewerMutedKeywords,
    AuthorProfile,
    AuthorFollowsViewer,
    AuthorConfirmedEmail,
    AuthorVerifiedPhone,
    TweetState,
}"#

engine_item hydratorsWith r#"const fn with(self, hydrator: Hydrator) -> Self {
        self.union(Self::of(hydrator))
    }"#

engine_item nodeSpecNew r#"const fn new(part: Part, call: &'static str, declared: Stake, key_label: &'static str) -> Self {
        Self {
            part,
            call,
            declared,
            key_label,
            input: None,
            also_reads: Hydrators::empty(),
            names: Names::Related,
            needs_viewer: false,
            relation: None,
            is_quote_pair: false,
            quote_only_viewer_edge: false,
        }
    }"#

engine_item specAfter r#"const fn after(mut self, input: Hydrator) -> Self {
        self.input = Some(input);
        self
    }"#

engine_item specAlso r#"const fn also(mut self, reads: Hydrators) -> Self {
        self.also_reads = reads;
        self
    }"#

engine_item specNames r#"const fn names(mut self, names: Names) -> Self {
        self.names = names;
        self
    }"#

engine_item specViewer r#"const fn viewer(mut self) -> Self {
        self.needs_viewer = true;
        self
    }"#

engine_item specRelation r#"const fn relation(mut self, relation: Relation) -> Self {
        self.relation = Some(relation);
        self
    }"#

engine_item specQuotePair r#"const fn quote_pair(mut self) -> Self {
        self.relation = Some(Relation::QuoteOuter);
        self.is_quote_pair = true;
        self
    }"#

engine_item authorKeyed r#"const fn author_keyed(self) -> Self {
        self.after(Hydrator::PureCore)
            .also(Hydrators::of(Hydrator::QuotedTweet))
            .names(Names::Author)
    }"#

engine_item spec r#"const fn spec(self) -> NodeSpec {
        use Edge as E;
        use Hydrator as H;
        use QueryFields as Q;
        use Source as S;
        use Stake::{Absent, BestEffort, MustHave};
        const fn col(s: Source, call: &'static str, stake: Stake, key: &'static str) -> NodeSpec {
            NodeSpec::new(Part::Column(s), call, stake, key)
        }
        const fn fields(
            s: Source,
            f: &'static [QueryFields],
            call: &'static str,
            stake: Stake,
            key: &'static str,
        ) -> NodeSpec {
            NodeSpec::new(Part::Fields(s, f), call, stake, key)
        }
        const fn edge(e: Edge, call: &'static str, stake: Stake, key: &'static str) -> NodeSpec {
            NodeSpec::new(Part::Edge(e), call, stake, key)
        }
        const fn viewer_field(f: &'static [QueryFields]) -> NodeSpec {
            fields(S::GizmoduckViewer, f, "viewer_profile", MustHave, "viewer")
                .names(Names::Viewer)
                .viewer()
        }
        const ROOT_EDGES: &str = "conversation_root_author_edges";

        match self {
            H::PureCore => col(
                S::TesPureCoreData,
                "tweet_pure_core_data",
                MustHave,
                "tweets",
            )
            .names(Names::Post),
            H::Tweet => col(
                S::TesTweetForVisibility,
                "tweet_for_visibility",
                MustHave,
                "tweets",
            )
            .names(Names::Post),
            H::ConversationControl => col(
                S::TesConversationControl,
                "tweet_conversation_control",
                BestEffort,
                "tweets",
            )
            .names(Names::Post)
            .viewer(),
            H::TweetSafetyLabels => {
                col(S::SafetyLabels, "tweet_safety_labels", MustHave, "tweets").names(Names::Post)
            }
            H::ViewerAccount => viewer_field(&[Q::ACCOUNT]),
            H::ViewerExtendedProfile => viewer_field(&[Q::EXTENDED_PROFILE]),
            H::ViewerSafety => viewer_field(&[Q::SAFETY]),
            H::ViewerLabels => viewer_field(&[Q::LABELS]),
            H::AuthorSafety => fields(
                S::GizmoduckAuthor,
                &[Q::SAFETY],
                "author_profile",
                MustHave,
                "author",
            )
            .author_keyed(),
            H::AuthorLabels => fields(
                S::GizmoduckAuthor,
                &[Q::LABELS],
                "author_profile",
                MustHave,
                "author",
            )
            .author_keyed(),
            H::Follows => edge(E::Follows, VIEWER_EDGES, BestEffort, "author").author_keyed(),
            H::Blocks => edge(E::Blocks, VIEWER_EDGES, MustHave, "author").author_keyed(),
            H::Mutes => edge(E::Mutes, VIEWER_EDGES, MustHave, "author").author_keyed(),
            H::MuteRetweets => {
                edge(E::MuteRetweets, VIEWER_EDGES, MustHave, "retweeter").after(H::PureCore)
            }
            H::BlockedByAuthor => {
                edge(E::BlockedBy, VIEWER_EDGES, BestEffort, "author").author_keyed()
            }
            H::BlockedByReplyRoot => {
                edge(E::BlockedBy, VIEWER_EDGES, BestEffort, "reply_root").after(H::PureCore)
            }
            H::SuperFollowsExclusive => edge(
                E::SuperFollows,
                "exclusive_super_follow",
                MustHave,
                "exclusive_author",
            )
            .after(H::Tweet),
            H::RootFollowsViewer => edge(
                E::FollowedBy,
                ROOT_EDGES,
                BestEffort,
                "root:Community|MyNetwork",
            )
            .after(H::ConversationControl),
            H::RootFollowsViewerSecondDegree => edge(
                E::SecondDegree,
                "conversation_root_author_second_degree",
                Absent(Tier::BestEffort),
                "root:MyNetwork:not_followed",
            )
            .after(H::RootFollowsViewer)
            .also(Hydrators::of(H::ConversationControl)),
            H::SuperFollowsRoot => {
                edge(E::SuperFollows, ROOT_EDGES, BestEffort, "root:Subscribers")
                    .after(H::ConversationControl)
            }
            H::ViewerFollowsRoot => edge(E::Follows, ROOT_EDGES, BestEffort, "root:Followers")
                .after(H::ConversationControl),
            H::BlockedByConversationRoot => {
                edge(E::BlockedBy, ROOT_EDGES, BestEffort, "control_root_author")
                    .after(H::ConversationControl)
                    .also(Hydrators::of(H::PureCore))
            }
            H::ConversationRootPost => col(
                S::TesPureCoreData,
                "conversation_root_pure_core_data",
                BestEffort,
                "related_tweet",
            )
            .relation(Relation::ConversationRoot),
            H::BlockedByConversationRootPost => edge(
                E::BlockedBy,
                "conversation_root_author_blocked_by",
                BestEffort,
                "conversation_root_post_author",
            )
            .after(H::ConversationRootPost)
            .relation(Relation::ConversationRoot),
            H::ViewerCountry => col(
                S::ViewerCountry,
                "viewer_country",
                BestEffort,
                "viewer:co_allowed_list",
            )
            .after(H::ConversationControl)
            .names(Names::Viewer)
            .viewer(),
            H::CommunityModeration => col(
                S::CommunityModeration,
                "community_moderation",
                MustHave,
                "community_post",
            )
            .after(H::Tweet)
            .also(Hydrators::of(H::PureCore)),
            H::CommunityModerator => col(
                S::CommunityModerator,
                "community_moderator",
                MustHave,
                "moderated_community",
            )
            .after(H::CommunityModeration)
            .viewer(),
            H::CommunityViewerRemoved => col(
                S::CommunityViewerRemoved,
                "community_viewer_removed",
                BestEffort,
                "tweet_community",
            )
            .after(H::Tweet)
            .viewer(),
            H::ArticleLifecycle => col(
                S::ArticleLifecycle,
                "article_lifecycle",
                MustHave,
                "article",
            )
            .after(H::Tweet),
            H::ArticleMedia => col(
                S::ArticleMedia,
                "article_media",
                Absent(Tier::MustHave),
                "article:no_media",
            )
            .after(H::Tweet)
            .also(
                Hydrators::of(H::PureCore)
                    .with(H::TweetSafetyLabels)
                    .with(H::AuthorSafety),
            ),
            H::TrustedFriends => edge(
                E::TrustedFriends,
                "trusted_friends_membership",
                Absent(Tier::MustHave),
                "trusted_friends_list",
            )
            .after(H::Tweet),
            H::OutsideNarrowcastPlace => edge(
                E::OutsidePlace,
                "viewer_location",
                BestEffort,
                "narrowcast_place",
            )
            .after(H::Tweet),
            H::AuthorBlocksOuterAuthor => edge(
                E::Blocks,
                "quote_author_edges",
                MustHave,
                "quoted_author>quoting_author",
            )
            .after(H::PureCore)
            .also(Hydrators::of(H::QuotedTweet))
            .quote_pair(),
            H::OuterAuthorFollowsAuthor => edge(
                E::Follows,
                "quote_follow_edges",
                BestEffort,
                "quoting_author>protected_quoted_author",
            )
            .after(H::AuthorSafety)
            .also(Hydrators::of(H::PureCore).with(H::QuotedTweet))
            .quote_pair(),
            H::QuotedTweet => col(
                S::TesQuotedTweet,
                "quoted_tweet",
                BestEffort,
                "outer_of_missing_quote",
            )
            .after(H::PureCore),
            H::ReactedToPostSafetyLabels => col(
                S::SafetyLabels,
                "reacted_to_safety_labels",
                BestEffort,
                "related_tweet",
            )
            .relation(Relation::ReactedTo),
            H::ReactedToAuthorSafety => fields(
                S::GizmoduckAuthor,
                &[Q::SAFETY],
                "reacted_to_author_profile",
                BestEffort,
                "related_author",
            )
            .relation(Relation::ReactedTo),
            H::ViewerNotificationFilters => viewer_field(&[Q::MUTE_SETTINGS]),
            H::ViewerMutedKeywords => viewer_field(&[Q::MUTE_SETTINGS, Q::EXTENDED_ACCOUNT]),
            H::AuthorProfile => fields(S::GizmoduckActor, &[Q::PROFILE], ACTORS, MustHave, "users")
                .names(Names::Author),
            H::AuthorFollowsViewer => edge(
                E::FollowedBy,
                "author_follows_viewer",
                MustHave,
                "users:viewer_filters_not_followed_by",
            )
            .after(H::ViewerNotificationFilters)
            .names(Names::Author),
            H::AuthorConfirmedEmail => col(
                S::ActorEmails,
                "actor_emails",
                MustHave,
                "users:viewer_filters_no_confirmed_email",
            )
            .after(H::ViewerNotificationFilters)
            .names(Names::Author),
            H::AuthorVerifiedPhone => col(
                S::ActorPhones,
                "actor_phones",
                MustHave,
                "users:viewer_filters_no_confirmed_phone",
            )
            .after(H::ViewerNotificationFilters)
            .names(Names::Author),
            H::TweetState => col(
                S::TesTweetState,
                "tweet_state",
                Absent(Tier::BestEffort),
                "missing_request_tweet",
            )
            .after(H::Tweet)
            .names(Names::Post),
        }
    }"#

engine_item isBestEffort r#"const fn is_best_effort(self) -> bool {
        matches!(self.spec().declared.tier(), Tier::BestEffort)
    }"#

engine_item mustHaveSet r#"const MUST_HAVE: Hydrators = {
    let mut must_have = Hydrators::empty();
    let mut rest = Hydrator::VARIANTS;
    while let [node, tail @ ..] = rest {
        if !node.is_best_effort() {
            must_have = must_have.with(*node);
        }
        rest = tail;
    }
    must_have
};"#


end Src

/-! ## Items inside a function -/

open Bridge (Rs)
open TimelineProof (Val Env assoc unit enumOf)

/-- `use A as B;`: `B` stands for `A`. -/
def aliases (e : Rs) : List (String × String) :=
  Bridge.gather (fun | .init "use" (.init b (.path a)) => [(b, a)] | _ => []) e
/-- `use A::{X, Y};`. -/
def imports (e : Rs) : List (String × String) :=
  Bridge.gather (fun
    | .init "use" (.init a (.tup ps)) =>
      Bridge.gather (fun | .path x => if x = a then [] else [(x, a ++ "::" ++ x)] | _ => []) ps
    | _ => []) e
/-- The statements that are not items. -/
def body : Rs → Rs
  | .blk ss => .blk (body ss)
  | .cons (.init "use" _) t | .cons (.fn ..) t | .cons (.const ..) t => body t
  | .cons h t => .cons h (body t)
  | r => r
/-- The path `B::X` for `use A as B`, with its full name. -/
def through (as : List (String × String)) (e : Rs) : List (String × String) :=
  Bridge.gather (fun
    | .path p => match assoc (enumOf p) as with
      | some a => if enumOf p = p then [] else [(p, a ++ String.ofList (p.toList.drop (enumOf p).length))]
      | none => []
    | _ => []) e

def named? (g : String) : List Rs → Option Rs
  | [] => none
  | .fn n ps t b :: r => if n = g then some (.fn n ps t b) else named? g r
  | _ :: r => named? g r

/-- The context of a function body: what surrounds it, and the items inside, which all of them see. -/
def within (G : Ctx) (b : Rs) : Ctx :=
  let items := nested b
  let known := imports b ++ (b :: items.map bodyOf).flatMap (through (aliases b))
  let G := { G with imported := known ++ G.imported }
  let consts := items.filterMap fun
    | .const n t e => (constOf G (.const n t e)).map (n, ·)
    | _ => none
  let G := { G with consts := consts ++ G.consts }
  items.foldl (init := G) fun H _ => { G with fns := fun g => match named? g items with
    | some f => some (fnOf H f)
    | none => G.fns g }

/-- A function with items inside it. -/
def fnWithin (G : Ctx) : Rs → Fn
  | .fn n ps t b => fnOf (within G b) (.fn n ps t (body b))
  | _ => { run := fun _ => .stuck }

/-! ## `while let` -/

/-- `while let [x, y @ ..] = e { b }`, for at most `n` rounds. -/
def spin (G : Ctx) (x y : String) (e b : Rs) : Nat → Env → Res Val
  | 0, _ => .stuck
  | n+1, s => (eval G e s).bind fun v s => match v with
    | .list [] => .ok unit s
    | .list (v :: vs) => match Res.pop s.length (eval G b ((y, .list vs) :: (x, v) :: s)) with
      | .ok _ s | .next s => spin G x y e b n s
      | .brk s => .ok unit s
      | r => r
    | _ => .stuck

/-- The statements of a block with such loops. The rest is left to `eval`. -/
def spinning (G : Ctx) (n : Nat) : Rs → Env → Res Val
  | .cons (.init "while" (.ite (.letc (.arr (.cons (.var x) (.cons (.init y (.init ".." .wild)) .nil))) e) b .nil)) t, s =>
    (spin G x y e b n s).bind fun _ s => spinning G n t s
  | .cons (.letS (.bindMut x) _ i .nil) t, s => (eval G i s).bind fun v s =>
    if (asRef v).isSome then .stuck else spinning G n t ((x, v) :: s)
  | .cons h .nil, s => eval G h s
  | _, _ => .stuck

/-! ## The tiers -/

/-- The variants of a parsed `enum`, in order. -/
def variantsOf (T : String) : Rs → List Val
  | .structDecl _ vs => Bridge.gather (fun | .param (.path v) .nil => [.ctor (T ++ "::" ++ v) []] | _ => []) (.arr vs)
  | _ => []
def hydrators : List Val := variantsOf "Hydrator" Src.hydratorDecl

/-- `Hydrators::of`. -/
def bitOf : List Val → Option Val
  | [v] => if hydrators.any (beq v) then some (.ctor "Hydrators" [.nat (1 <<< hydrators.findIdx (beq v))]) else none
  | _ => none

def tierTable : List (String × String × Rs) :=
  [("Hydrators::empty", "Hydrators", Src.hydratorsEmpty), ("Hydrators::union", "Hydrators", Src.hydratorsUnion),
   ("Hydrators::with", "Hydrators", Src.hydratorsWith), ("Stake::tier", "Stake", Src.tier),
   ("NodeSpec::new", "NodeSpec", Src.nodeSpecNew), ("NodeSpec::after", "NodeSpec", Src.specAfter),
   ("NodeSpec::also", "NodeSpec", Src.specAlso), ("NodeSpec::names", "NodeSpec", Src.specNames),
   ("NodeSpec::viewer", "NodeSpec", Src.specViewer), ("NodeSpec::relation", "NodeSpec", Src.specRelation),
   ("NodeSpec::quote_pair", "NodeSpec", Src.specQuotePair), ("NodeSpec::author_keyed", "NodeSpec", Src.authorKeyed),
   ("Hydrator::spec", "Hydrator", Src.spec), ("Hydrator::is_best_effort", "Hydrator", Src.isBestEffort)]

def tierConsts : List (String × Val) :=
  ("Hydrator::VARIANTS", .list hydrators) ::
    [("ACTORS", Src.actors), ("VIEWER_EDGES", Src.viewerEdges)].filterMap fun p => (constOf {} p.2).map (p.1, ·)

def tierCtx (fns : String → Option Fn) (self : String) : Ctx where
  self := self
  fns := fns
  consts := tierConsts
  enums := ["Hydrator", "Stake", "Tier", "Part", "Names", "Relation", "Edge", "Source", "QueryFields"]

/-- `edits` replaces parsed functions. It is empty in the theorems, and `checks/DecisionEngine.py` uses it. -/
def tiers (edits : List (String × Rs)) : Nat → String → Option Fn
  | 0 => fun _ => none
  | n+1 => fun g => match assoc g tierTable with
    | some (self, f) => some (fnWithin (tierCtx (tiers edits n) self) ((assoc g edits).getD f))
    | none => if g = "Hydrators::of" then some (pureFn bitOf) else none

/-- The value of the constant. Its calls are six deep. -/
def mustHaveOf (edits : List (String × Rs)) : Option Val :=
  match (assoc "MUST_HAVE" edits).getD Src.mustHaveSet with
  | .const _ _ (.blk ss) => match spinning (tierCtx (tiers edits 8) "") (hydrators.length + 1) ss [] with
    | .ok v _ => some v
    | _ => none
  | _ => none

-- `MUST_HAVE` is the set of `Visibility.lean`.
kernel_eq must_have_source : mustHaveOf [] = some (hyd Visibility.MUST_HAVE)

/-- So the constants that `Engine.lean` gives the engine are those of the text. -/
theorem base_consts_source : (mustHaveOf []).map (fun v => [("MUST_HAVE", v)]) = some baseConsts := by
  rw [must_have_source]; rfl
end DecisionProof
