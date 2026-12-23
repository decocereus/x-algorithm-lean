#!/usr/bin/env python3
"""Compares SharedTimeline.lean with compiled Rust: usage `python3 -B checks/SharedTimeline.py X-CHECKOUT`.

One program holds both sides of the claim. It has X's handlers, both pipelines, the runner, `thunder_source.rs`,
`following_replied_users_hydrator.rs`, `scored_posts_source.rs`, `candidates_to_scored_posts` and `make_urt_timeline` with most of its
marshallers. Thunder, the other components, the encoder and unpublished crates are stand-ins. The program is the one of
checks/TimelineOutput.py, in which no component reads what another one left. Here the two that do are X's own.

1. The texts on this path equal upstream, and the edits in SharedTimelineProof/Edited.lean are edits of them.
2. Requests get the same reply in Rust and in Lean, with the ids below every post. Lean runs `settled` on `serverOf`, the server
   of `SharedTimeline.met`.
   For each request that server meets every assumption of `SharedTimeline.answered` (`Case.meets`). Lean checks this here, on
   imports without their proofs. VerifyAll.py checks those.
3. Without Lean: each account in the replies of Rust wrote a reply to that post in the answer of Thunder. A post whose topic the
   timeline would show loses it when it gets accounts.
4. Five edits of the conversions change the replies, and Lean follows each.
5. Programs that break the link between the two components, or drop the ids, no longer agree with Lean.
"""

import os
import re
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Entry  # noqa: E402
import ForYouPath  # noqa: E402
import ReplyContext  # noqa: E402
import ServerPath  # noqa: E402
import TimelineOutput  # noqa: E402
from TimelineOutput import between, swap  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CASES, EDIT_CASES = 420, 90
THUNDER, READER, RUNNER = ReplyContext.THUNDER, ReplyContext.READER, ReplyContext.RUNNER
EDITED = "SharedTimelineProof/Edited.lean"
# Every file of home-mixer that names the ids outside its tests. No scorer, filter, selector or blender is among them.
FIELD = "following_replied_user_ids"
NAMING = {"home-mixer/" + f for f in (
    "models/candidate.rs", "candidate_hydrators/following_replied_users_hydrator.rs", "candidate_hydrators/topic_feedback_context_hydrator.rs",
    "candidate_hydrators/ai_trend_feedback_context_hydrator.rs", "scored_posts_server.rs", "sources/reverse_chron_posts_source.rs",
    "util/urt/mod.rs", "util/urt/convo_marshaller.rs", "util/urt/post_marshaller.rs")}


def need(ok, text):
    if not ok:
        raise SystemExit(f"SharedTimeline: {text}")


# --- Rust ---------------------------------------------------------------------------

# Thunder, its two clients and the other names that the two files import. `DRIVER` has the same functions.
EXT = r"""
pub mod rustc_hash { pub type FxHashSet<T> = std::collections::HashSet<T>; }
pub mod xai_thunder_proto { use super::world;
  #[derive(Clone, Default, Debug)] pub struct LightPost { pub post_id: i64, pub author_id: i64, pub in_reply_to_post_id: Option<i64>, pub conversation_id: Option<i64>, pub source_post_id: Option<i64>, pub source_user_id: Option<i64> }
  #[derive(Clone, Debug)] pub struct GetInNetworkPostsRequest { pub user_id: u64, pub following_user_ids: Vec<u64>, pub max_results: u32, pub exclude_tweet_ids: Vec<u64>, pub algorithm: String, pub debug: bool, pub is_video_request: bool, pub per_author_limits: Option<u32> }
  pub struct Posts { pub posts: Vec<LightPost> }
  /// Everything in the request changes the posts. It answers with roots 100 to 105, replies to them, and replies to other posts.
  pub async fn ask(r: GetInNetworkPostsRequest, capi: bool) -> Result<Posts, String> { let seed = world(|w| w.seed);
    match seed / 8 % 16 { 3 => return Err("down".into()), 7 => panic!("thunder"), 11 => std::future::pending::<()>().await, _ => {} }
    let mut h: i64 = if capi { 7 } else { 3 }; let mut add = |x: u64| h = ((h as i128 * 31 + x as i128) % 1000003) as i64;
    add(r.user_id); add(r.following_user_ids.len() as u64); r.following_user_ids.iter().for_each(|x| add(*x)); add(r.max_results as u64); add(r.exclude_tweet_ids.len() as u64); r.exclude_tweet_ids.iter().for_each(|x| add(*x));
    add(r.algorithm.len() as u64); add(r.debug as u64); add(r.is_video_request as u64); add(r.per_author_limits.is_some() as u64);
    let posts: Vec<LightPost> = (0..14 + h % 5).map(|i| { let x = (h * 31 + i * 7919 + i * i * 101) % 100003;
      let target = (x % 3 != 0).then(|| if x % 41 == 0 { -1 } else if x % 5 < 2 { x / 7 % 23 + 1 } else { 100 + x / 3 % 6 });
      LightPost { post_id: if target.is_some() { 1000 + x % 1000 } else { 100 + x / 3 % 6 }, author_id: if x % 7 == 0 { -3 } else { x / 13 % 9 + 1 }, in_reply_to_post_id: target,
        conversation_id: (x % 4 == 0).then_some(100 + x / 5 % 6), source_post_id: (x % 19 == 0).then_some(x), source_user_id: (x % 19 == 0).then_some(5) } }).collect();
    world(|w| w.replies = posts.iter().filter_map(|p| p.in_reply_to_post_id.map(|t| (p.author_id, t))).collect());
    Ok(Posts { posts }) }
  pub mod in_network_posts_service_client { use super::*; pub struct Answer(Posts); impl Answer { pub fn into_inner(self) -> Posts { self.0 } }
    pub struct InNetworkPostsServiceClient(u8); impl InNetworkPostsServiceClient { pub fn new(c: u8) -> Self { Self(c) }
      pub async fn get_in_network_posts(&mut self, r: GetInNetworkPostsRequest) -> Result<Answer, String> { ask(r, false).await.map(Answer) } } } }
"""
CLIENTS = r"""
      pub struct ThunderClient; impl ThunderClient { pub fn get_random_channel(&self) -> Option<u8> { (world(|w| w.seed) / 3 % 8 != 5).then_some(1) } }
      pub trait ThunderCapiClient { fn get_in_network_posts(&self, r: crate::ext::xai_thunder_proto::GetInNetworkPostsRequest) -> Fut<'_, Result<crate::ext::xai_thunder_proto::Posts, String>>; }
      pub struct Capi; impl ThunderCapiClient for Capi { fn get_in_network_posts(&self, r: crate::ext::xai_thunder_proto::GetInNetworkPostsRequest) -> Fut<'_, Result<crate::ext::xai_thunder_proto::Posts, String>> { Box::pin(crate::ext::xai_thunder_proto::ask(r, true)) } }
"""
# A post keeps its ID on its way, so that a reply can meet it. What the other hydrators and scorers write shows in another field.
BUMP = "self.last_scored_at_ms = Some((self.last_scored_at_ms.unwrap_or(0) * 31 + by) % 100003 + 1)"
QUERY = r"""q.served_ids.push(code($n)); let seed = world(|w| w.seed); match $n { "BlockedUserIdsQueryHydrator" => q.user_features.blocked_user_ids = vec![(seed % 9 + 1) as i64],
        "MutedUserIdsQueryHydrator" => q.user_features.muted_user_ids = if seed % 6 == 1 { vec![-3, 2] } else { vec![] },
        "FollowedUserIdsQueryHydrator" => q.user_features.followed_user_ids = (1..=(seed % 4) as i64).collect(), "CachedPostsQueryHydrator" => q.has_cached_posts = seed % 7 == 2, _ => {} }"""
LINES = r"""  let pile = |i: &TimelineItem| match &i.content { I::Tweet(t) => vec![match &t.tweet_facepile { None => "-".into(), Some(f) => format!("{}{}", f.display_type.as_ref().map_or("?", |d| ["MUTUAL_REPLIED", "MUTUAL_FOLLOW"][d.0 as usize]), joined(&f.user_ids)) }], _ => vec![] };
  let piles = match &e.content { C::Item(i) => pile(i), C::TimelineModule(m) => m.items.iter().flat_map(|i| pile(&i.item)).collect(), _ => vec![] };
  let below: Vec<&TimelineItem> = match &e.content { C::Item(i) => vec![i], C::TimelineModule(m) => m.items.iter().map(|i| &i.item).collect(), _ => vec![] };
  let topics: String = below.iter().filter_map(|i| match &i.content { I::Tweet(t) => Some(if t.tweet_context.is_some() { '1' } else { '0' }), _ => None }).collect();
  if let Some(t) = tweets.last() { world(|w| w.topics.push(format!("{}:{t}:{topics}", e.entry_id))); }
  format!("{}@{}{}{}{}/{}{{{}}}", """
FLAGS = r"""  for (name, value) in [("enable_following_replied_users_facepile", (seed % 6 != 5).to_string()), ("following_replied_users_facepile_min_users", [1, 0, 1, 2, -1][seed as usize / 3 % 5].to_string()),
    ("following_replied_users_facepile_max_posts", [20, 3, 1, 20, 0, 2, -1][seed as usize / 2 % 7].to_string())] { switches.push((format!("rust_home_mixer_{name}"), value)); }
"""


def real(text):
    """A component of X without its tests. `async_trait` boxes futures as the real macro does, without `Send`."""
    text = ReplyContext.untested(text)
    return "use crate::ext::*;\n" + text.replace("use tonic::async_trait;", "use helper::boxed as async_trait;") + "\n"


def naming(texts):
    return {f for f, t in texts.items() if re.search(rf"\b{FIELD}\b", ReplyContext.untested(t))}


def cut(main, first, last):
    """`main` without the lines from the one that starts with `first` to the one that starts with `last`."""
    start = ServerPath.once(main, "\n" + first, "MAIN")
    end = main.index("\n", ServerPath.once(main, "\n" + last, "MAIN") + 1)
    return main[:start] + main[end:]


def harness_of(joined):
    whole = TimelineOutput.whole_harness(joined)

    def harness(files):
        ext, main, files = whole(files)
        ext = swap(ext, "\npub mod xai_decider {", EXT + "\npub mod xai_decider {")
        ext = swap(ext, "pub fn with_recipient(&self, _: u64) -> Self { Self } }", "pub fn with_recipient(&self, _: u64) -> Self { Self } "
                   "pub fn enabled(&self, d: &str) -> bool { d == \"enable_thunder_capi_home_mixer\" && super::world(|w| w.seed) % 3 == 0 } }")
        ext = swap(ext, "      pub struct ProdJetfuelClient;\n", CLIENTS + "      pub struct ProdJetfuelClient;\n")
        ext = swap(ext, "    pub mod utils { use crate::ext::world;\n", "    pub mod utils { use crate::ext::world; pub mod quality_factor { pub fn apply(x: u32) -> u32 { x / 2 + 1 } }\n")
        ext = swap(ext, "ForYouInNetwork = 3 }", "ForYouInNetwork = 3, RankedFollowing = 4 }")
        ext = swap(ext, '"FOR_YOU_IN_NETWORK"]', '"FOR_YOU_IN_NETWORK", "RANKED_FOLLOWING"]')
        ext = swap(ext, "TweetFacepileDisplayType { MUTUAL_REPLIED = 0 }", "TweetFacepileDisplayType { MUTUAL_REPLIED = 0, MUTUAL_FOLLOW = 1 }")
        ext = swap(ext, "pub struct World { ", "pub struct World { pub on_cached: std::collections::HashSet<String>, pub replies: Vec<(i64, i64)>, pub topics: Vec<String>, ")
        # The two components of X in place of two made-up ones.
        main = cut(main, "#[derive(Clone)] pub struct ThunderSource<", 'component!(Source, "ThunderSource"')
        main = cut(main, "#[derive(Clone)] pub struct FollowingRepliedUsersHydrator;", 'component!(Hydrator, "FollowingRepliedUsersHydrator"')
        main = cut(main, "pub trait ThunderCapiClient: Show", "pub trait ThunderCapiClient: Show")
        main = cut(main, "#[derive(Clone)] pub struct ThunderClient(", "impl ThunderClient {") if "\nimpl ThunderClient {" in main else cut(main, "#[derive(Clone)] pub struct ThunderClient(", "#[derive(Clone)] pub struct ThunderClient(")
        main = swap(main, "  pub mod phoenix_candidate_pipeline { use super::{*, Duration};", f"  pub mod thunder_text {{ {real(files[THUNDER])} }}\n  pub mod reader_text {{ {real(files[READER])} }}\n"
                    "  pub mod phoenix_candidate_pipeline { use super::{*, Duration, thunder_text::ThunderSource, reader_text::FollowingRepliedUsersHydrator}; use crate::ext::xai_candidate_pipeline::component_library::clients::{Capi, ThunderCapiClient, ThunderClient};")
        main = swap(main, 'Arc::new(ThunderClient("thunder_client".into())), Some(Arc::new(Named("?thunder_capi_client".into())))', "Arc::new(ThunderClient), if world(|w| w.seed) % 4 != 1 { Some(Arc::new(Capi)) } else { None }")
        # What the other components see of the cache, and what they do.
        main = swap(main, "fn on(t: &str) -> bool { world(|w| w.on.contains(t)) }", "fn on(t: &str, q: &Q) -> bool { let cached = q.has_cached_posts; world(|w| if cached { &w.on_cached } else { &w.on }.contains(t)) }")
        main, n = re.subn(r"fn enable\(&self, _: (&Q|Arc<Q>)\) -> bool \{ on\(\$n\) \}", lambda m: f"fn enable(&self, q: {m[1]}) -> bool {{ on($n, &q) }}", main)
        need(n == 7, f"{n} conditions of the made-up components")
        main = swap(main, "q.served_ids.push(code($n))", QUERY)
        main = swap(main, "*self = dress((self.tweet_id * 31 + by) % 100003 + 1)", BUMP)
        main = swap(main, "fn make(id: u64) -> Self { dress(id) }", "fn make(id: u64) -> Self { dress(id % 23 + 1) } fn post(&self) -> PostCandidate { self.clone() }")
        main = swap(main, "fn make(id: u64) -> Self; }", "fn make(id: u64) -> Self; fn post(&self) -> PostCandidate { unreachable!() } fn number(&mut self, _: usize) {} }")
        # `AdAdjacentServedFilter` writes new positions if it removed something, as in X's file.
        main = swap(main, "FeedItem { position: id as i32, item: own(id) } }", "FeedItem { position: id as i32, item: own(id) } } fn number(&mut self, i: usize) { self.position = i as i32; }")
        main = swap(main, "FilterResult { kept, removed } } } };", 'let mut kept = kept; if $n == "AdAdjacentServedFilter" && !removed.is_empty() { kept.iter_mut().enumerate().for_each(|(i, c)| c.number(i)); } FilterResult { kept, removed } } } };')
        main = swap(main, 'fill($n, q, kept.iter().map(|c| PostCandidate::make(c.key())).collect());', 'if $n == "VideoCarouselFilter" { fill($n, q, kept.iter().map(|c| c.post()).collect()); }')
        main = swap(main, "vec![id / 2 + 1, id / 3 + 1, id / 5 + 1] } else { vec![] },\n", "vec![id / 2 + 1, id / 3 + 1, id / 5 + 1] } else { vec![] }, in_reply_to_tweet_id: (id % 8 == 1).then_some(id / 2 + 1), topic_feedback_topic: (id % 3 != 1).then(|| \"cats\".into()),\n"
                    "    following_replied_user_ids: if id % 6 == 3 { vec![id % 9 + 1, 77] } else { vec![] }, ancestor_users: if id % 10 == 3 { vec![55] } else { vec![] },\n")
        # The request, and what the reply shows.
        main = swap(main, "let on: HashSet<String> = r.l(R::t).into_iter().collect();", "let on: HashSet<String> = r.l(R::t).into_iter().collect(); let on_cached: HashSet<String> = r.l(R::t).into_iter().collect();")
        main = swap(main, "*x = World { seed, on, switches,", "*x = World { seed, on, on_cached, switches,")
        main = swap(main, "hangs: false, ms: 10, value: Some(Default::default()) }", "hangs: false, ms: 10, value: Some(clients::gizmoduck_client::ViewerData { follower_count: [Some(1000), Some(5000), Some(999), Some(1000), Some(1001), None][seed as usize / 5 % 6], ..Default::default() }) }")
        main = swap(main, "  let b = server::QueryBuilder::mock();\n  let phoenix", FLAGS.replace("switches.push", "world(|w| w.switches.push").replace("value)); }", "value))); }") + "  let b = server::QueryBuilder::mock();\n  let phoenix")
        main = swap(main, "request_id: 4000 + seed, cursor:", "request_id: 4000 + seed, seen_ids: vec![seed % 50], cursor:")
        main = swap(main, '  format!("{}@{}{}{}{}/{}", ', LINES)
        main = swap(main, 'frame.unwrap_or("-".into()), cursor.unwrap_or("-".into())) }\npub fn lines_text', 'frame.unwrap_or("-".into()), cursor.unwrap_or("-".into()), piles.join("+")) }\npub fn lines_text')
        main = swap(main, 'format!("{} {} {} {} {}", p.tweet_id,', 'format!("{} {} {} {} {} {} {} {} {}", p.tweet_id,')
        main = swap(main, "p.score.to_bits().to_string() }, joined(&p.ancestors));", "p.score.to_bits().to_string() }, joined(&p.ancestors), joined(&p.following_replied_user_ids), p.in_reply_to_tweet_id, p.last_scored_timestamp_ms, p.served_type);")
        nest = main.index("fn nest(r: &mut R)")
        main = main[:nest] + swap(main[nest:], "spawn(1, task)" if "spawn(1, task)" in main[nest:] else "  out\n}\nfn ids(", '  format!("{out}\\t{}\\t{}", world(|w| w.replies.iter().map(|(a, t)| format!("{a}>{t}")).collect::<Vec<_>>().join(",")), world(|w| w.topics.join(",")))\n}\nfn ids(')
        return ext, main, files
    return harness


# --- Lean ---------------------------------------------------------------------------

DRIVER = r"""import SharedTimelineProof.Met
open PathProof ServerProof HandlerProof WiringProof RouteProof OutputProof OutputProof.Linked ForYou SharedTimeline
open Bridge (Rs)
open ReplyProof (Light)

/-! The server of `SharedTimeline.met`, with the components of the compiled program. -/

abbrev X := Held Nat
def candidate : X → Entry.Candidate | .candidate c => c | _ => { tweetId := 0 }
def key (x : X) : Nat := (candidate x).tweetId
def dress (id : Nat) : X := .candidate {
  tweetId := id, authorId := id % 11, retweetedTweetId := if id % 5 = 0 then some (id * 7 + 1) else none
  ancestors := if id % 4 = 1 then [id / 2 + 1, id / 3 + 1, id / 5 + 1] else [], inReplyToTweetId := if id % 8 = 1 then some (id / 2 + 1) else none
  followingRepliedUserIds := if id % 6 = 3 then [id % 9 + 1, 77] else [], ancestorUsers := if id % 10 = 3 then [55] else []
  score := match id / 3 % 8 with
    | 0 => none | 1 => some 0x3FF0000000000000 | 2 => some 0x3FF0000000000001 | 3 => some 0xBFF0000000000000 | 4 => some 0x7FF8000000000000
    | 5 => some 0x7FEFFFFFFFFFFFFF | 6 => some 1 | _ => some (Float.ofNat id).toBits.toNat }
def bump (x : X) (n : Nat) : X := .candidate { candidate x with lastScoredAtMs := some (((candidate x).lastScoredAtMs.getD 0 * 31 + n) % 100003 + 1) }

@ITEMS@
@SHARED@

/-! ## Conditions. They depend on whether posts are cached, and one on the followers. -/

def Case.shows (c : Case) : Bool := c.seed % 6 != 5
def Case.cachedStore (c : Case) (cached : Bool) : Store where
  field f := if f == "has_cached_posts" then .ofBool cached else c.store.field f
  switch p := if p = "EnableFollowingRepliedUsersFacepile" then .ofBool c.shows else c.store.switch p
def Case.beside (c : Case) (only enough : Bool) (t : String) (π : List Nat) : Activation.V := if t = "FollowingRepliedUsersHydrator" then .ofBool enough else c.other only t π
def Case.tells (c : Case) (only cached enough : Bool) (t : String) : Option Bool := (components.find? (·.name == t)).bind ((c.cachedStore cached).enabled (c.beside only enough t))
theorem Case.tells_same (c : Case) (only cached a b : Bool) {t : String} (h : t ≠ "FollowingRepliedUsersHydrator") : c.tells only cached a t = c.tells only cached b t := by
  unfold Case.tells
  have : c.beside only a t = c.beside only b t := funext fun π => by unfold Case.beside; rw [ite_eq_right h, ite_eq_right h]
  rw [this]

abbrev Memos (c : Case) := (only cached : Bool) → Memo (c.tells only cached false)
def cachedIn (q : Query X) : Bool := (askedIn q).cached
def enoughIn (q : Query X) : Bool := (askedIn q).followers.any fun n => decide (1000 ≤ n)
def Case.isOn (c : Case) (m : Memos c) (k : Built) (q : Query X) : Bool :=
  (if k.type = "FollowingRepliedUsersHydrator" then c.tells (c.ads.contains q.userId) (cachedIn q) (enoughIn q) k.type else (m (c.ads.contains q.userId) (cachedIn q)).get k.type).getD false

def features (c : Case) (t : String) (q : Query X) : Query X :=
  let u := q.userFeatures
  if t = "BlockedUserIdsQueryHydrator" then { q with userFeatures := { u with blockedUserIds := .list [.int (c.seed % 9 + 1 : Nat)] } }
  else if t = "MutedUserIdsQueryHydrator" then { q with userFeatures := { u with mutedUserIds := .list (if c.seed % 6 = 1 then [.int (-3), .int 2] else []) } }
  else if t = "FollowedUserIdsQueryHydrator" then { q with userFeatures := { u with followedUserIds := .list ((List.range (c.seed % 4)).map fun i => .int (i + 1 : Nat)) } }
  else if t = "CachedPostsQueryHydrator" then { q with hidden := { q.hidden with hasCachedPosts := .bool (c.seed % 7 == 2) } } else q

def Case.works (c : Case) (m : Memos c) {C : Type} (key : C → Nat) (bump : C → Nat → C) (make : Nat → C) : Works (Query X) C where
  store q := c.cachedStore (cachedIn q)
  other k q := c.beside (c.ads.contains q.userId) (enoughIn q) k.type
  on := c.isOn m
  on_text k x q b h e := by
    have s : c.tells (c.ads.contains q.userId) (cachedIn q) (enoughIn q) k.type = some b := by
      show (condition k).bind _ = _
      rw [h]; exact e
    unfold Case.isOn
    split
    · rw [s]; rfl
    · next ne => rw [Memo.get_eq, c.tells_same _ _ false (enoughIn q) ne, s]; rfl
  flag f q := (c.cachedStore (cachedIn q)).field f == .ofBool true
  flag_store f q b h := by rw [h]; cases b <;> rfl
  query k := { hydrate := fun q => if c.seed % 8 == 5 && c.coin k.type 2 12 then none else some (if c.coin k.type 1 5 then .error "down" else .ok q)
               update := fun q _ => features c k.type { q with servedIds := q.servedIds ++ [code k.type] } }
  part k := .one { hydrate := fun _ cs => some (cs.map fun x => if (key x + code k.type) % 9 == 2 then .error "down" else .ok x)
                   update := fun x h => bump x (code k.type + key h) }
  source k q := if c.coin k.type 3 6 then none else
    some ((List.range (2 + code k.type % 5)).map fun i => make ((code k.type * 1000 + sum q * 7 + i) % 100003 + 1))
  filter k q cs := cs.partition fun x => !drops k.type q (key x)
  score k _ cs := cs.map fun x => if (key x + code k.type) % 9 == 4 then none else some x
  update k x s := bump x (code k.type + key s)
  select _ _ cs := (cs.reverse.drop (cs.length / 2) ++ cs.reverse.take (cs.length / 2)).partition fun x => key x % 13 != 5

/-! ## Thunder -/

def Case.thunder (c : Case) (capi : Bool) : ReplyProof.Val → ReplyProof.Answer
  | .struct _ [(_, .int user), (_, followed), (_, .int most), (_, seen), (_, .str alg), (_, .bool d), (_, .bool v), (_, limits)] =>
    if c.seed / 8 % 16 = 3 then .refused (.str "down") else if c.seed / 8 % 16 = 7 then .panics else if c.seed / 8 % 16 = 11 then .never else
    let ints : ReplyProof.Val → List Int := fun | .list vs => (ReplyProof.asInts vs).getD [] | _ => []
    let add (h x : Int) := (h * 31 + x) % 1000003
    let all := fun h (xs : List Int) => xs.foldl add (add h xs.length)
    let h := add (all (add (all (add (if capi then 7 else 3) user) (ints followed)) most) (ints seen)) alg.length
    let h := add (add (add h (if d then 1 else 0)) (if v then 1 else 0)) (match limits with | .none => 0 | _ => 1)
    .posts ((List.range (14 + h % 5).toNat).map fun (i : Nat) =>
      let x := (h * 31 + i * 7919 + i * i * 101) % 100003
      let target := if x % 3 = 0 then none else some (if x % 41 = 0 then -1 else if x % 5 < 2 then x / 7 % 23 + 1 else 100 + x / 3 % 6)
      { post := if target.isSome then 1000 + x % 1000 else 100 + x / 3 % 6, author := if x % 7 = 0 then -3 else x / 13 % 9 + 1, replyTo := target
        conversation := if x % 4 = 0 then some (100 + x / 5 % 6) else none, sourcePost := if x % 19 = 0 then some x else none, sourceUser := if x % 19 = 0 then some 5 else none })
  | _ => .panics
def Case.knobs (c : Case) : Knobs Nat where
  capi := c.seed % 4 != 1
  outside _ _ := { maxResults := .int 1200, algorithm := .str "default", quality := fun | .int n => .int (n / 2 + 1) | v => v
                   viaCapi := c.seed % 3 == 0, channel := c.seed / 3 % 8 != 5, rpc := c.thunder }
  switch _ := c.shows
  min _ := [1, 0, 1, 2, -1].getD (c.seed / 3 % 5) 0
  max _ := [20, 3, 1, 20, 0, 2, -1].getD (c.seed / 2 % 7) 0
  served t := if t = "ServedType::ForYouInNetwork" then 3 else if t = "ServedType::RankedFollowing" then 4 else 0

/-! ## The server -/

def itemKey (i : FeedItem X) : Nat := match i.item with | .post p => p.tweetId | _ => i.position.toNat
/-- `AdAdjacentServedFilter` writes new positions if it removed something, as in the release. -/
def served (k : Built) (r : List (FeedItem X) × List (FeedItem X)) : List (FeedItem X) × List (FeedItem X) :=
  if k.type == "AdAdjacentServedFilter" && !r.2.isEmpty then (numbered r.1, r.2) else r

def Case.site (c : Case) (m : Memos c) : Site X :=
  let outer := { c.works m itemKey (fun i _ => i) own with filter := fun k q cs => served k (cs.partition fun x => !drops k.type q (itemKey x)) }
  let inner := c.works m key bump (fun id => dress (id % 23 + 1))
  let x : X := .other 0
  let cursor := match c.seed % 20 with | 1 => -(2 ^ 63) + (c.seed / 20 % 40 : Nat) | 11 => 2 ^ 63 - 1 - 9980 - (c.seed / 20 % 40 : Nat) | _ => (c.seed : Int)
  let followers : Option Int := [some 1000, some 5000, some 999, some 1000, some 1001, none].getD (c.seed / 5 % 6) none
  { servers := { servers x with base := { base x with
        viewer := fun _ _ => .returns 10 false (some { followerCount := followers })
        flags := fun _ => ⟨{ entryIdRandomHash := c.flag 1 }, c.flag 2, c.flag 3⟩
        cursor := fun _ => some (some ⟨cursor, some 7, some (cursorType (c.seed % 4)), none⟩)
        serialize := fun x => if c.seed % 9 == 4 then none else some x } }
    ads := ⟨fun _ => c.viewers.isSome, fun _ => c.viewers.getD []⟩
    post := fun _ => {}, carousel := fun _ => x
    outer := fun _ => outer, inner := fun _ => inner, outerRun := fun _ => calmRun outer, innerRun := fun _ => calmRun inner
    cells := fun _ _ t => cellsOf inner t }

/-- The texts of the conversions. An edit replaces one. -/
structure Texts where
  posts : Rs := OutputProof.Src.candidatesToScoredPosts
  timeline : Rs := OutputProof.Src.makeUrtTimeline
  module_ : Rs := OutputProof.Src.marshalConversation
  facepile : Rs := OutputProof.Src.facepile

/-- `Outside.timelineFile` with other texts. -/
def Texts.world (T : Texts) : World X :=
  let file := outside.file [("ENTRY_NAMESPACE_TWEET", OutputProof.Src.tweetNamespace), ("ENTRY_NAMESPACE_CONVERSATION", OutputProof.Src.conversationNamespace),
    ("NUM_INTERMEDIATE_ANCESTORS", OutputProof.Src.intermediateAncestors)] (("following_replied_facepile", T.facepile, outside.file [] []) :: outside.helpers)
  outside.file [("HEADS_CARD_ROUTE", OutputProof.Src.cardRoute)] (("convo_marshaller::marshal_conversation_module", T.module_, file) :: outside.timelineFns)
def Texts.converts (T : Texts) : List (V X) → Ans X
  | is :: rest => match asItems is with
    | some is => OutputProof.run T.world T.timeline (.list ((is.map U.reads.placed).map Placed.v) :: rest)
    | none => .stuck
  | [] => .stuck

def nats (o : Option (V X)) : List Nat := match o with | some (.list vs) => vs.filterMap (fun | .nat n => some n | _ => none) | _ => []
/-- A post as the text made it, with the fields that show in this check. -/
def readPost (v : V X) : X :=
  let f (n : String) : Nat := match OutputProof.fieldOf n v with | some (.nat n) => n | some (.int n) => n.toNat | some (.con _ (.nat n)) => n | _ => 10 ^ 9
  .post { tweetId := f "tweet_id", authorId := f "author_id", retweetedTweetId := f "retweeted_tweet_id", score := f "score", ancestors := nats (OutputProof.fieldOf "ancestors" v)
          followingRepliedUserIds := nats (OutputProof.fieldOf "following_replied_user_ids" v), inReplyToTweetId := f "in_reply_to_tweet_id", lastScoredMs := f "last_scored_timestamp_ms", servedType := f "served_type" }

/-- `linked` with other texts, as in checks/TimelineOutput.py. -/
def follow (T : Texts) (s : Site X) : Site X :=
  let l := linked U s
  { l with servers := { l.servers with
      base := { l.servers.base with timeline := fun as _ => .timeline (match T.converts as with | .ok v => v | _ => .unit) }
      posts := fun q xs => match OutputProof.run (needsOf l.servers.base U.label q).full T.posts [queryV q, .list ((xs.map U.reads.candidate).map candV)] with
        | .ok (.list vs) => vs.map readPost
        | _ => [.post { tweetId := 10 ^ 9 + 1 }] } }

def ids {α : Type} [ToString α] (v : List α) : String := "[" ++ ",".intercalate (v.map toString) ++ "]"
def nan (b : Nat) : Bool := 0x7F800000 < b % 2 ^ 31
def showPost (p : Entry.Post) : String :=
  s!"{p.tweetId} {p.authorId} {p.retweetedTweetId} {if nan p.score then "nan" else toString p.score} {ids p.ancestors} {ids p.followingRepliedUserIds} {p.inReplyToTweetId} {p.lastScoredMs} {p.servedType}"
def showItem (i : FeedItem X) : String := s!"{i.position}:" ++ match i.item with
  | .post p => s!"post {showPost p}" | .other (.carousel vs) => "carousel " ++ " + ".intercalate (vs.map showPost) | .unset => "unset" | _ => "own"
/-- The facepile of a post, whatever its kind. -/
def pile (item : V X) : Option String := ((OutputProof.fieldOf "content" item).bind (inner "TimelineItemContent::Tweet")).map fun t => match OutputProof.fieldOf "tweet_facepile" t with
  | some .none => "-"
  | some (.some (.con "TweetFacepile::new" (.tup [us, .none]))) => "?" ++ ids (OutputProof.ints us)
  | some (.some f) => (match OutputProof.fieldOf "display_type" f with | some (.some (.tag d)) => ((d.splitOn "::").getLastD "stuck") | _ => "stuck") ++ ids (match OutputProof.fieldOf "user_ids" f with | some us => OutputProof.ints us | none => [])
  | _ => "stuck"
def piles : V X → List String
  | .con c v => if c = "TimelineEntryContent::Item" then (pile v).toList else if c = "TimelineEntryContent::TimelineModule" then (moduleItems v).filterMap pile else []
  | _ => []
def showLine (l : Outside.Line × V X) : String :=
  s!"{l.1.id}@{l.1.sort}{ids l.1.shows_.tweets}{ids l.1.shows_.conversation}{l.1.shows_.frame.getD "-"}/{l.1.shows_.cursor.getD "-"}\{{"+".intercalate (piles l.2)}}"
def contents : V X → List (V X)
  | .struct _ [_, (_, .struct _ [_, (_, .list is), _, _])] => match is.getLast? with
    | some (.con _ (.struct _ [(_, .list es)])) => es.map fun e => (OutputProof.fieldOf "content" e).getD .unit
    | _ => []
  | _ => []
def showTimeline (v : V X) : String := match v, OutputProof.Example.lines v with
  | .struct _ [_, (_, .struct _ ((_, .str page) :: (_, .list is) :: _))], some ls => if (contents v).length ≠ ls.length then "stuck" else
    s!"{page} covers={(is.filter fun | .con "TimelineInstruction::ShowCover" _ => true | _ => false).length} " ++ " ".intercalate ((ls.zip (contents v)).map showLine)
  | _, _ => "stuck"

/-- `settled`, with the text of `T`. -/
def settle {α : Type} (T : Texts) : Out (Event X Built) Empty α → Out (Event X Built) Empty α
  | .ok a t => match t.getLast? with
    | some (.call c) => if c.name = "urt::make_urt_timeline" then (match T.converts c.args with | .ok _ => .ok a t | .panic => .panic t | .stuck => .stuck) else .ok a t
    | _ => .ok a t
  | o => o

def Case.run (c : Case) (m : Memos c) (T : Option Texts) : String :=
  let s := c.site m
  let L : Live X := match T with | none => serverOf U (fun _ => c.knobs) s | some T => ReplyProof.Pair.living (fun _ => pairOf U c.knobs) (follow T s)
  let done := ServerProof.run (L.server.world 6) c.method.text [L.server.server, requestV (.other 0) (some c.proto) (c.method.given [])] []
  match (match T with | some T => settle T done | none => settled U [] done) with
  | .ok (.ok (.struct "Response" ((_, .struct _ ((_, v) :: _)) :: _)), _) _ => (match c.method, v with
    | .urt, .con "bytes" (.ext (.timeline v)) | .urtDebug, .con "bytes" (.ext (.timeline v)) => showTimeline v
    | .plain, v | .debug, v => (asItems v).elim "stuck" fun is => s!"[{", ".intercalate (is.map showItem)}]"
    | _, _ => "stuck")
  | .ok (.err _, _) _ => "refused"
  | .panic _ => "panic"
  | .never _ => "hangs"
  | _ => "stuck"

/-- `run FILE EDIT..`: the requests, on the server of the theorem and then with each edit. `posts:FILE` holds a text. -/
def main (args : List String) : IO Unit := do
  let file :: edits := args | throw (.userError "arguments")
  let edits ← edits.mapM fun e => do
    let [which, f] := e.splitOn ":" | throw (.userError "edit")
    let some r := OutputProof.parseItem (← IO.FS.readFile f) | throw (.userError s!"{e}: refused")
    return some (if which = "candidatesToScoredPosts" then { posts := r } else if which = "makeUrtTimeline" then { timeline := r } else if which = "marshalConversation" then { module_ := r } else ({ facepile := r } : Texts))
  for l in (← IO.FS.readFile file).splitOn "\n" do
    if let m :: viewer :: seed :: ads := (l.splitOn " ") then
      let c : Case := ⟨if m = "2" then .plain else if m = "3" then .urt else if m = "4" then .debug else .urtDebug, viewer.toNat!, seed.toNat!, ads.map String.toNat!⟩
      let one (o k : Bool) : Memo (c.tells o k false) := Memo.of _ (allTypes.filter (· ≠ "FollowingRepliedUsersHydrator"))
      let (a, b, d, e) := (one false false, one false true, one true false, one true true)
      let m : Memos c := fun | false, false => a | false, true => b | true, false => d | true, true => e
      for k in [false, true] do
        let on := (m (c.ads.contains c.viewer) k).list
        unless on.all (·.2.isSome) do throw (.userError s!"a condition is open in {l}")
        IO.println (" ".intercalate (on.filterMap fun (t, b) => if b.getD false then some t else none))
      for T in none :: edits do IO.println (c.run m T)
"""

# Lean checks this once, for every request that `Driver.lean` can run.
MEETS = r"""import Driver
open PathProof ServerProof HandlerProof WiringProof RouteProof OutputProof OutputProof.Linked ForYou SharedTimeline
/-! ## The server of a request meets the conditions of `SharedTimeline.met` -/

open Lean Elab Tactic in
/-- `rfl` that only the kernel checks. -/
elab "kernel_rfl" : tactic => do
  let some (_, l, _) := (← instantiateMVars (← (← getMainGoal).getType)).eq? | throwError "not an equation"
  (← getMainGoal).assign (← Meta.mkEqRefl l)

theorem first_text (c : Case) (u : Nat) (cached : Bool) : c.tells (c.ads.contains u) cached false "ScoredPostsSource" = some (!c.ads.contains u) := by
  obtain ⟨m, v, s, ads⟩ := c
  cases ads with
  | nil => cases cached <;> kernel_rfl
  | cons a as =>
    show Case.tells ⟨m, v, s, a :: as⟩ ((a :: as).contains u) _ _ _ = some (!(a :: as).contains u)
    cases (a :: as).contains u <;> cases cached <;> kernel_rfl
theorem thunder_text (c : Case) (only cached : Bool) : c.tells only cached false "ThunderSource" = some (!cached) := by
  cases cached <;> kernel_rfl
theorem reader_text (c : Case) (only cached enough : Bool) : c.tells only cached enough "FollowingRepliedUsersHydrator" = some (enough && c.shows) := by
  have go : ∀ (f g : String → Activation.V) (a b : Bool), (RouteProof.components.find? (·.name == "FollowingRepliedUsersHydrator")).bind
      (RouteProof.Store.enabled ⟨f, fun p => if p = "EnableFollowingRepliedUsersFacepile" then .ofBool b else g p⟩ fun _ => .ofBool a) = some (a && b) := by
    intro f g a b; cases a <;> cases b <;> kernel_rfl
  have e : c.beside only enough "FollowingRepliedUsersHydrator" = fun _ => .ofBool enough := funext fun _ => ite_eq_left rfl
  unfold Case.tells
  rw [e]
  exact go _ _ _ _

theorem mem_split {α : Type} {p : α → Bool} {cs : List α} {x : α} (m : x ∈ (cs.partition p).1) : x ∈ cs := by
  rw [List.partition_eq_filter_filter] at m; exact (List.mem_filter.1 m).1

theorem own_no_post (n : Nat) (p : Entry.Post) : (own n).item ≠ .post p := by
  unfold own; dsimp only; split <;> intro h <;> cases h

/-- **The server that the check runs meets every assumption of `answered`**, for each request. -/
theorem Case.meets (c : Case) (m : Memos c) : let s := serverOf U (fun _ => c.knobs) (c.site m)
    liveLinked U s = s ∧ (liveLinked U s).Sound ∧ ReplyProof.Pair.InPhoenix (fun _ => pairOf U c.knobs) (liveLinked U s) ∧ Quiet s ∧ Passes s := by
  have quiet : ∀ (t : String) (q : Query X), (features c t q).hidden.inNetworkReplies = q.hidden.inNetworkReplies := fun t q => by
    unfold features; dsimp only; repeat' split
    all_goals rfl
  have both := server_met (U := U) (K := fun _ => c.knobs) (s := c.site m) (fun _ q => ?_) (fun _ k q e => ?_) (fun _ k q e => ?_) (fun _ k _ _ q cs o => ?_)
    (fun _ k _ q cs x mx => mem_split mx)
  refine ⟨rfl, both.1, both.2, server_quiet (fun _ k q _ => quiet k.type { q with servedIds := q.servedIds ++ [code k.type] }) (fun _ k q _ => quiet k.type { q with servedIds := q.servedIds ++ [code k.type] }),
    server_passes (fun _ k q items _ e x mx p hx => ?_) (fun _ k _ q cs x mx p hx => ?_) fun _ q cs x mx p hx => ⟨x, ?_, hx⟩⟩
  · unfold Case.site Case.works at e
    dsimp only at e
    split at e
    · cases e
    · injection e with e
      subst e
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 mx
      exact own_no_post _ p hx
  · change x ∈ (served k (cs.partition fun x => !drops k.type q (itemKey x))).1 at mx
    unfold served at mx
    split at mx
    · exact numbered_posts (fun _ h => mem_split h) x mx p hx
    · exact ⟨x, mem_split mx, hx⟩
  · have a := mem_split mx
    rcases List.mem_append.1 a with a | a
    · exact List.mem_reverse.1 (List.mem_of_mem_drop a)
    · exact List.mem_reverse.1 (List.mem_of_mem_take a)
  · show c.isOn m scoredPosts q = !(c.viewers.isSome && (c.viewers.getD []).any (· == q.userId))
    unfold Case.isOn
    rw [ite_eq_right (by decide), Memo.get_eq]
    show (c.tells _ _ false "ScoredPostsSource").getD false = _
    rw [first_text]
    unfold Case.viewers
    have e : c.ads.contains q.userId = c.ads.any (· == q.userId) := by
      rw [List.contains_eq_any_beq]; exact congrArg _ (funext fun _ => Bool.beq_comm)
    rw [e]
    cases c.ads <;> rfl
  · show c.isOn m k q = _
    unfold Case.isOn
    rw [e, ite_eq_right (by decide), Memo.get_eq, thunder_text]; rfl
  · show c.isOn m k q = _
    unfold Case.isOn
    rw [e, ite_eq_left rfl, reader_text]; rfl
  · exact applies_keep _ _ (fun c d => by cases c <;> rfl) q cs o
"""


def driver():
    """The driver, with what checks/ForYouPath.py and checks/TimelineOutput.py have of the same program."""
    d, t = ForYouPath.DRIVER, TimelineOutput.WHOLE_DRIVER
    shared = between(d, "def code (t : String)", "def Case.says") + between(d, "/-- Some values of `f`", "def Case.works")
    shared += between(d, "/-- What `VideoCarouselFilter` left", "/-- How many replies") + between(t, "def num : V X", "/-- The texts of both conversions.")
    shared = swap(swap(shared, "Viewers", "Option (List Nat)"), 'requestId := 4000 + c.seed,', 'requestId := 4000 + c.seed, seenIds := [c.seed % 50],')
    return swap(swap(DRIVER, "@ITEMS@", between(t, "def rich (t : String)", "@SHARED@")), "@SHARED@", shared)


# --- Texts and edits ----------------------------------------------------------------

def lean_edits(have):
    """The edits of `SharedTimelineProof/Edited.lean`: the text, what is there and what comes in its place."""
    found = re.findall(r'^edited_output (\w+) of OutputProof\.Src\.(\w+), "((?:[^"\\]|\\.)*)" => "((?:[^"\\]|\\.)*)"$', (ROOT / EDITED).read_text(), re.M)
    need(len(found) == 5, f"{len(found)} edits in {EDITED}")
    for name, item, old, _ in found:
        need(have[item][1].count(old) == 1, f"{name}: {old!r} is not once in {item}")
    return {name: (item, old, new) for name, item, old, new in found}


# Programs in which the ids cannot get from Thunder to the timeline as in the release: whether replies must change, file, old and new text.
FETCH, POST = ReplyContext.FETCH, ReplyContext.POST
LINKS = {
    "no write": (True, THUNDER, [(ReplyContext.WRITE, "")]),
    "the sources get a clone": (True, RUNNER, [(FETCH, "self.fetch_candidates(&hydrated_query.clone())")]),
    "the late hydrators get a clone made before the join": (True, RUNNER, [("let candidates = " + FETCH, "let early = hydrated_query.clone();\n        let candidates = " + FETCH), (POST, ".hydrate_post_selection(&early, ")]),
    "the hydrator writes no ids": (True, READER, [("        candidate.following_replied_user_ids = hydrated.following_replied_user_ids;\n", "")]),
    "the late hydrators get a clone made after the write": (False, RUNNER, [(POST, ".hydrate_post_selection(&hydrated_query.clone(), ")]),
}


def requests():
    """Method, viewer, seed and the viewers with an ads-only feed. No task is cancelled, as in checks/TimelineOutput.py."""
    viewers, ads = [5, 6, 7, 5, 6, 7, 5, 123, 6, 7, 5, 6, 0, 7], [[], [], [], [], [5], [], [], [], [6, 7]]
    seeds = [k for k in range(2 * CASES) if k % 8 not in (3, 6)][:CASES]
    return [" ".join(map(str, [[3, 5, 3, 2, 5, 3, 5, 4][i % 8], viewers[i % len(viewers)], k, *ads[i % len(ads)]])) for i, k in enumerate(seeds)]


def reader_on(seed):
    return seed % 6 != 5 and [1000, 5000, 999, 1000, 1001, None][seed // 5 % 6] not in (999, None)


def named(reply):
    """(entry, focal post, posts, facepiles) of each entry with a facepile."""
    out = []
    for e in reply.split(" "):
        m = re.fullmatch(r"([\w-]+)@-?\d+\[([-\d,]*)\]\[[-\d,]*\].*\{(.*)\}", e)
        if m and re.search(r"[A-Z]", m[3]):
            out.append((m[1], int(m[2].split(",")[-1]), m[2].split(","), m[3].split("+")))
    return out


REACHED = {
    "accounts of this request": lambda s, r, a: reader_on(s) and any(e.startswith("home-c") for e, *_ in named(r)),
    "three accounts": lambda s, r, a: reader_on(s) and re.search(r"MUTUAL_REPLIED\[\d+,\d+,\d+\]", r),
    "a negative account": lambda s, r, a: re.search(r"MUTUAL_REPLIED\[[\d,]*-3\]", r),
    "accounts on a post of another source": lambda s, r, a: reader_on(s) and any(e.startswith("home-c") and f < 100 for e, f, *_ in named(r)),
    "a root post without accounts beside one with": lambda s, r, a: reader_on(s) and " tweet-1" in r and any(e.startswith("home-c") for e, *_ in named(r)),
    "accounts of an earlier request": lambda s, r, a: not reader_on(s) and "MUTUAL_REPLIED[" in r and ",77]" in r,
    "earlier accounts on every post of a conversation": lambda s, r, a: any(len(p) > 1 and len(set(x)) == 1 and e.startswith("home-c") for e, _, p, x in named(r)),
    "Thunder fails": lambda s, r, a: s // 8 % 16 == 3 and "@" in r and not a, "Thunder panics": lambda s, r, a: s // 8 % 16 == 7 and r == "panic", "Thunder never answers": lambda s, r, a: r == "hangs",
    "no channel": lambda s, r, a: s // 3 % 8 == 5 and (s % 4 == 1 or s % 3) and "@" in r and not a, "cached posts": lambda s, r, a: s % 7 == 2 and "@" in r and not a,
    "a refused request": lambda s, r, a: r == "refused", "a reply that is a post": lambda s, r, a: re.search(r"home-conversation-1\d\d\d(-\d+)?@", r),
    "accounts on a post with ancestors but no parent": lambda s, r, a: reader_on(s) and any(len(p) > 1 and e.startswith("home-c") for e, _, p, _ in named(r)),
    "a feed that a filter numbered": lambda s, r, a: (n := re.findall(r"[\[ ](\d+):(?:post|own|unset|carousel)", r)) and len(n) > 2 and n == [str(i) for i in range(len(n))],
    "a carousel": lambda s, r, a: "video-carousel-" in r, "a post in the plain feed": lambda s, r, a: re.search(r":post 10\d \d+ \d+ \S+ \[\] \[\d", r),
}


def replied(cases, rust):
    """Without Lean: whom Rust names under `home-conversation-`, against what Thunder answered."""
    count = above = 0
    for c, (reply, sent, _) in zip(cases, rust):
        seed = int(c.split()[2])
        pairs = {(int(a), int(t) % 2**64) for a, t in (p.split(">") for p in sent.split(",") if p)}
        for entry, focal, posts, piles in named(reply):
            if not entry.startswith("home-c") or not reader_on(seed):
                continue
            users = [int(x) for x in re.fullmatch(r"MUTUAL_REPLIED\[(.*)\]", piles[-1])[1].split(",")]
            need(len(set(piles)) == 1 and 1 <= len(users) <= 3 and len(set(users)) == len(users), f"request {c}: {entry} {posts} {users}")
            need(all((a, focal) in pairs for a in users), f"request {c}: {users} under {entry}, but Thunder sent {sorted(pairs)}")
            count += len(users)
            above += sum((a, int(p)) not in pairs for p in posts[:-1] for a in users)
    return count, above


def topics(line):
    """{post: (entry, whether each of its posts has a topic or trend)}"""
    return {int(t): (e, "1" in shown) for e, t, shown in (x.split(":") for x in line[2].split(",") if x)}


def lost_topics(cases, rust, without):
    """Without Lean: posts that have a topic in the program whose hydrator writes no ids, and none in X's, where they have accounts."""
    kept = lost = 0
    for c, a, b in zip(cases, rust, without):
        mine, theirs = topics(a), topics(b)
        need(not any(shown and not e.startswith("tweet-") for e, shown in [*mine.values(), *theirs.values()]), f"request {c}: a topic in a conversation")
        kept += sum(shown for _, shown in mine.values())
        lost += sum(e.startswith("home-c") and theirs.get(t, ("", False))[1] for t, (e, _) in mine.items())
    need(kept and lost, f"{kept} topics shown and {lost} lost")
    return kept, lost


def main():
    need(len(sys.argv) == 2, __doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    have, files = TimelineOutput.embedded(), Entry.read_sources(up)
    for file in {f for f, _ in have.values()} | set(TimelineOutput.AROUND):
        files.setdefault(file, (up / file).read_bytes().decode())
    bad = TimelineOutput.problems(files, have)
    texts = ReplyContext.rust_files(up)
    bad += ReplyContext.problems(texts, ReplyContext.embedded())
    if naming(texts) != NAMING:
        bad.append(f"other files name {FIELD}: {sorted(naming(texts) ^ NAMING)}")
    blender = "home-mixer/ads/partition_organic_blender.rs"
    need(naming({**texts, blender: f"fn key(p: &ScoredPost) -> usize {{ p.{FIELD}.len() }}\n" + texts[blender]}) == NAMING | {blender}, "a blender that reads the ids was not noticed")
    need(not bad, "\n".join(bad))
    for f, t in {**texts, **ForYouPath.all_files(up)}.items():
        files.setdefault(f, t)
    edits, cases = lean_edits(have), requests()
    print(f"ok    {len(have)} texts of the conversions and {len(ReplyContext.ITEMS)} of the two components equal upstream. {len(edits)} edits in {EDITED} are edits of them. "
          f"{len(NAMING)} files name {FIELD}, and none of them is a scorer, filter, selector or blender")

    joined = ServerPath.joined_harness
    ServerPath.joined_harness = harness_of(joined)
    try:
        with tempfile.TemporaryDirectory(prefix="shared-timeline-") as folder, ThreadPoolExecutor(4) as pool:
            tmp = Path(folder).resolve()
            lib = tmp / "lean"
            lib.mkdir()
            env = {**os.environ, "LEAN_PATH": str(lib), "LEAN_NUM_THREADS": "1"}
            build = lambda name, changed: pool.submit(ServerPath.build_rust, tmp / name, {**files, **changed}, env, False, True)
            builds = {"published": build("published", {})}
            for name, (item, old, new) in edits.items():
                file, text = have[item]
                builds[name] = build(name, {file: swap(files[file], text, swap(text, old, new))})
                (lib / name).write_text(swap(text, old, new))
            for i, (name, (_, file, swaps)) in enumerate(LINKS.items()):
                text = files[file]
                for old, new in swaps:
                    text = swap(text, old, new)
                builds[name] = build(f"link{i}", {file: text})
            TimelineOutput.compile_lean(pool, lib, env, ["SharedTimelineProof.Met"])
            (lib / "Driver.lean").write_text(driver())
            (lib / "Meets.lean").write_text(MEETS)

            def meets():
                TimelineOutput.run(["lean", "-o", "Driver.olean", "Driver.lean"], lib, env)
                return TimelineOutput.run(["lean", "-DwarningAsError=true", "Meets.lean"], lib, env)
            met = pool.submit(meets)
            parts = 3
            for k in range(parts):
                (lib / f"cases{k}").write_text("\n".join(cases[k::parts]))
            (lib / "some").write_text("\n".join(cases[:EDIT_CASES]))
            lean = lambda *args: TimelineOutput.run(["lean", "--run", "Driver.lean", *args], lib, env).stdout.splitlines()
            jobs = [pool.submit(lean, f"cases{k}") for k in range(parts)]
            edited = pool.submit(lean, "some", *[f"{item}:{name}" for name, (item, _, _) in edits.items()])
            given, answers = [None] * len(cases), [None] * len(cases)
            for k, job in enumerate(jobs):
                lines, mine = job.result(), cases[k::parts]
                need(len(lines) == 3 * len(mine), f"{len(lines)} lines from Lean")
                for i, c in enumerate(mine):
                    on, cached, answers[k + parts * i] = lines[3 * i:3 * i + 3]
                    method, viewer, seed, *ads = c.split()
                    given[k + parts * i] = " ".join(["nest", method, viewer, seed, str(len(ads)), *ads, str(len(on.split())), on, str(len(cached.split())), cached])
            for b in builds.values():
                b.result()
            met = met.result()
            need(not (met.stdout + met.stderr).strip(), met.stdout + met.stderr)
            ask = lambda name, n: [r.split("\t") for r in Entry.answers([tmp / name / "pinned"], tmp, env, given[:n])]
            rust = ask("published", len(cases))
            for c, r, x in zip(cases, rust, answers):
                need(r[0] == x, f"request {c}\n  rust {r[0]}\n  lean {x}")
            counts = {n: sum(bool(f(int(c.split()[2]), *r[:2])) for c, r in zip(cases, rust)) for n, f in REACHED.items()}
            need(all(counts.values()), f"never reached: {counts}")
            print(f"ok    {len(cases)} requests through the server, both pipelines, X's two components with their cell and both conversions get the same reply in compiled Rust and in Lean, "
                  f"with the accounts below each post. {sum('@' in r[0] for r in rust)} replies are timelines. Reached: " + ", ".join(f"{n} {k}" for n, k in counts.items())
                  + ". Lean checks that this server meets the assumptions of SharedTimeline.answered for every request")
            count, above = replied(cases, rust)
            need(above, "no account above a post that it did not reply to")
            print(f"ok    {count} times Rust names an account while the hydrator is on. Each time Thunder had sent a reply of that account to that post. "
                  f"{above} times it is also below an ancestor that it did not reply to")

            theirs, step, shown = edited.result(), 3 + len(edits), {}
            need(len(theirs) == step * EDIT_CASES, f"{len(theirs)} lines from Lean")
            for i, name in enumerate(edits):
                out = ask(name, EDIT_CASES)
                shown[name] = sum(a[0] != b[0] for a, b in zip(out, rust))
                need(shown[name], f"no request shows {name}")
                for c, r, x in zip(cases, out, theirs[3 + i::step]):
                    need(r[0] == x, f"{name}, request {c}\n  rust {r[0]}\n  lean {x}")
            print(f"ok    {len(edits)} edits of the conversions change {', '.join(f'{n} {k}' for n, k in shown.items())} of {EDIT_CASES} replies, and Lean follows each")
            shown, removed = {}, 0
            for i, (name, (breaks, _, _)) in enumerate(LINKS.items()):
                lines = ask(f"link{i}", len(cases))
                out = [r[0] for r in lines]
                shown[name] = sum(a != b for a, b in zip(out, answers))
                need(bool(shown[name]) == breaks, f"{name}: {shown[name]} replies differ from Lean")
                if name == "the hydrator writes no ids":
                    removed = sum(reader_on(int(c.split()[2])) and ",77]" in a and ",77]" not in b for c, a, b in zip(cases, out, answers))
                    kept, lost = lost_topics(cases, rust, lines)
            need(removed, "no request in which the hydrator removes earlier accounts")
            print("ok    the number of replies in which a program with another link disagrees with Lean: " + ", ".join(f"{n} {k}" for n, k in shown.items())
                  + f" of {len(cases)}. In {removed}, X's hydrator took away accounts of an earlier request")
            print(f"ok    {kept} posts show a topic, none of them in a conversation. {lost} posts lose theirs because the hydrator gives them accounts")
    finally:
        ServerPath.joined_harness = joined
    print(f"PASS in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
