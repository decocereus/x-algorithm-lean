import FieldProof.Nested
import NetworkProof.Example

/-!
Requests that the kernel runs, to show that the two failures which leave no default can happen.

`site` is the server of `NetworkProof.Example`: all components of both constructors, each under the condition in its text, at the published
switches. Two things differ. `ServedHistoryQueryHydrator` returns `history`, or an `Err` if it is `none`. `PreviouslyServedPostsFilter` of Phoenix
drops the posts in `served_ids`, as the published one does for posts that are no reply, quote or repost.
-/
namespace FieldProof
open ServerProof HandlerProof NetworkProof WiringProof RouteProof PathProof
open ForYou

namespace Example
abbrev X := Nat
open NetworkProof.Example (blank five Got)

/-! ## `served_ids` -/

def query (history : Option (List Nat)) (k : Built) : HydrationProof.QueryComp (Query X) where
  hydrate _ := some (if k.type = "ServedHistoryQueryHydrator" then match history with
    | some ids => .ok { blank with servedIds := ids }
    | none => .error "down" else .ok blank)
  update := effect k.type

def outer (history : Option (List Nat)) : Works (Query X) (FeedItem X) := { NetworkProof.Example.outer {} with query := query history }

def inner (history : Option (List Nat)) : Works (Query X) X := { NetworkProof.Example.inner {} with
  query := query history
  filter := fun k q cs => if k.type = "PreviouslyServedPostsFilter" then cs.partition (!q.servedIds.contains ·) else (cs, []) }

def site (history : Option (List Nat)) : Site X := { NetworkProof.Example.site {} with
  outer := fun _ => outer history, inner := fun _ => inner history
  outerRun := fun _ => calmRun (outer history), innerRun := fun _ => calmRun (inner history) }

/-- The assumptions of `request_left` hold for it. -/
theorem faithful (history : Option (List Nat)) : Faithful (site history).running where
  outer _ := fun k hk q h => update_text k.type (wired_have_text.1 forYou (by decide +kernel) k hk) q h
  inner _ := fun k hk q h => update_text k.type (wired_have_text.1 phoenix (by decide +kernel) k hk) q h
  reads _ := show Reads (inner history) from ⟨fun _ => rfl, fun q b h => (NetworkProof.Example.reads {} fun _ _ => none).cached q b h⟩

theorem sound (history : Option (List Nat)) : (site history).running.Sound := Site.running_sound fun h q =>
  (PathProof.Site.switched (NetworkProof.Example.sound {}) h q)

/-- `get_for_you_feed`. -/
def ask (history : Option (List Nat)) (p : Entry.ProtoQuery) : Got :=
  let S := (site history).running.server
  match PathProof.Example.got (ServerProof.run (S.world 5) ServerProof.Src.forYouHandler [S.server, requestV 1 (some p) none] []) with
  | .items is => .posts (is.filterMap fun i => match i.2 with | .post n | .other n => some n | _ => none)
  | _ => .other

/-- The client says that it showed the post 1. -/
def shown : Entry.ProtoQuery := { five with servedIds := [1] }

/-! ## Shared fields

At the published switches at most one writer of each is on. Here the switches of all are on, for a request to For You with an eligible carousel.
-/

def every : Store where
  field f := .ofBool (f == "video_carousel_eligible")
  switch p := if p = "VideoCarouselBackoffIgnoredCount" then .lit (.int 3 "") else
    if p = "AdsUserStateKeepPct" ∨ p = "VideoCarouselBackoffScheduleMinutes" then .lit (.arr (.cons (.int 60 "") .nil)) else .ofBool true

/-- So these are on, by the texts of their conditions. -/
theorem every_on : ["VideoCarouselSeeLessOftenQueryHydrator", "VideoCarouselBackoffQueryHydrator", "VideoCarouselBackoffScheduleQueryHydrator",
    "AdsUserStateQueryHydrator", "UserDemographicsQueryHydrator"].all (fun n => (components.find? (·.name == n)).bind
      (every.enabled fun _ => .ofBool true) == some true) = true := by decide +kernel

/-- Any hydrators, at these switches. `says` is what `hydrate` returns. -/
def busy (C : Type) (says : String → Except String (Query X)) : Works (Query X) C where
  store _ := every
  other _ _ _ := .ofBool true
  on k _ := ((condition k).bind (every.enabled fun _ => .ofBool true)).getD false
  on_text k c q b h e := by rw [h, Option.bind_some, e]; rfl
  flag f _ := f == "video_carousel_eligible"
  flag_store f q b h := by injection h with h; injection h
  query k := { hydrate := fun _ => some (says k.type), update := effect k.type }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source _ _ := none
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

def hidden (b : Bool) : Query X := { blank with hidden.videoCarouselHidden := .bool b }

end Example

/-! ## Texts that upstream does not have -/

namespace Edited

-- The last line is new.
flag_item writesMuted r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.user_features.blocked_user_ids = hydrated.user_features.blocked_user_ids;
        query.user_features.muted_user_ids = hydrated.user_features.muted_user_ids;
    }"##

-- `followed_user_ids_hydrated: true` is missing.
field_item forgetsFlag r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let followed_user_ids = self
            .socialgraph_client
            .get_followed_user_ids(query.user_id)
            .await
            .map_err(|e| e.to_string())?;

        Ok(ScoredPostsQuery {
            user_features: UserFeatures {
                followed_user_ids,
                ..Default::default()
            },
            ..Default::default()
        })
    }"##

end Edited

/-- **Both edits break `own_fields`.** The first one writes a field that its `hydrate` never fills. The second one never fills a field that is written. -/
theorem edited_own : (writesText Edited.writesMuted).map (·.1) = [["user_features", "blocked_user_ids"], ["user_features", "muted_user_ids"]] ∧
    fills "BlockedUserIdsQueryHydrator" = [["user_features", "blocked_user_ids"]] ∧
    exitsText Edited.forgetsFlag = [.err, .made [["user_features", "followed_user_ids"]]] ∧
    ["followed_user_ids_hydrated"] ∈ fields "FollowedUserIdsQueryHydrator" := by decide +kernel

set_option maxRecDepth 100000 in
/-- The first edit loses the muted accounts of every query. -/
theorem edited_loses {X : Type} (q h : Query X) : NetworkProof.run (fun _ _ => none) Edited.writesMuted (queryV q) (queryV h) =
    some (queryV { effect "BlockedUserIdsQueryHydrator" q h with userFeatures.mutedUserIds := h.userFeatures.mutedUserIds }) := by computes

end FieldProof
