import OuterSourceProof.Requests

/-!
The same server with one edit in the text of a source. Each edit makes an `Item::Post`, and then the conclusions fail. So they depend on what the texts say, and not on how `Reads` writes items.
-/
namespace OuterSource.Edited
open Bridge (Rs)
open ServerProof (Query FeedItem)
open WiringProof PathProof
open StageProof (sourceCall)
open ForYou
open OuterSource.Example
open SharedTimeline.Example (Z)

-- `PushToHomeSource` that falls back to an ordinary post when the service does not know the pushed one.
source_item pushSource r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let focal_tweet_id = match query.push_to_home_post_id {
            Some(id) => id,
            None => return Ok(vec![]),
        };

        let core_data = self
            .tes_client
            .get_tweet_core_datas(vec![focal_tweet_id])
            .await;

        let core_data = match core_data.get(&focal_tweet_id) {
            Some(Ok(Some(cd))) => cd,
            Some(Ok(None)) => {
                return Ok(vec![FeedItem {
                    position: 0,
                    item: Some(feed_item::Item::Post(ScoredPost {
                        tweet_id: focal_tweet_id,
                        ..Default::default()
                    })),
                }]);
            }
            Some(Err(e)) => {
                return Err(format!(
                    "PushToHomeSource: TES error for tweet {focal_tweet_id}: {e}"
                ));
            }
            None => return Ok(vec![]),
        };

        let is_root = core_data.in_reply_to_tweet_id.is_none();

        let facepile_ids = if is_root {
            self.fetch_top_repliers(query.user_id, focal_tweet_id, core_data.author_id)
                .await
        } else {
            vec![]
        };

        let pth_post = PushToHomePost {
            tweet_id: focal_tweet_id,
            author_id: core_data.author_id,
            in_reply_to_tweet_id: core_data.in_reply_to_tweet_id.unwrap_or(0),
            conversation_id: core_data.conversation_id.unwrap_or(0),
            facepile_user_ids: facepile_ids,
            served_type: ServedType::ForYouPushToHome as i32,
        };

        Ok(vec![FeedItem {
            position: 0,
            item: Some(feed_item::Item::PushToHome(pth_post)),
        }])
    }"##

-- `AdsSource` that gives its ads as posts.
source_item adsSource r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let request = build_ad_index_request(query);
        let sr_router_enabled = query
            .decider
            .as_ref()
            .is_some_and(|d| d.enabled(SR_ROUTER_DECIDER));

        let response = self
            .ad_index_client
            .get_eligible_ads(request, sr_router_enabled)
            .await
            .map_err(|e| format!("AdsSource: {e}"))?;

        let feed_items = response
            .ad_info
            .into_iter()
            .map(|ad| FeedItem {
                position: 0,
                item: Some(feed_item::Item::Post(ad)),
            })
            .collect();
        Ok(feed_items)
    }"##

/-- X's texts, but `text` for the source `d`. -/
def but (d : Kind) (text : Rs) : Kind → Rs := fun k => if k = d then text else k.text

/-- **The fallback gives post 6 as an ordinary post**, where X's text gives nothing. -/
theorem fallback : ends .missing (some 6) (but .push pushSource) = .gave [some [(0, "ad", 100), (0, "ad", 101)], some [(0, "Item::WhoToFollow", 0)], some [(0, "Item::Prompt", 0)], some [(0, "post", 6)],
    some [(0, "frame scores", 80)], none, some [(12, "Item::FeedSurvey", 0)]] := by decide +kernel

/-- It would not help. The filter takes that copy out too. The feed keeps what it has with X's text, and one more item is removed. -/
theorem fallback_filtered : (filtered .missing (some 6) (but .push pushSource)).map (·.1) = (filtered .missing (some 6)).map (·.1) ∧
    (filtered .missing (some 6) (but .push pushSource)).map (·.2) = some [(0, "post", 6), (0, "post", 7), (0, "post", 6)] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- The edit changes nothing when the post is there. -/
theorem fallback_unused : ends .found (some 6) (but .push pushSource) = ends .found (some 6) := by decide +kernel

theorem ads_as_posts : ends .found none (but .ads adsSource) = .gave [some [(0, "post", 0), (0, "post", 0)], some [(0, "Item::WhoToFollow", 0)], some [(0, "Item::Prompt", 0)], some [],
    some [(0, "frame scores", 80)], none, some [(12, "Item::FeedSurvey", 0)]] := by decide +kernel

/-- Whether source `i` of the seven gave a post. -/
def postAt (i : Nat) (T : Kind → Rs) : Bool :=
  match ((server .missing T).outerRun []).fetches.join (forYou.sources.tail.map (sourceCall (Example.asked (some 6)))) [] with
  | .ok rs _ => ((rs[i]?.getD none).getD []).any fun x => match x.item with | .post _ => true | _ => false
  | _ => false

theorem post_at : postAt 3 (but .push pushSource) = true ∧ postAt 3 Kind.text = false := by constructor <;> decide +kernel

/-- **With an edited text `Passes` fails**, also for wired sources only. So `only_passes` is about X's texts. -/
theorem breaks : ¬ SharedTimeline.Passes (onlyWired (server .missing (but .push pushSource))) := by
  intro P
  have f := post_at.1
  unfold postAt at f
  split at f
  · next rs t ran =>
    have ran' : ((onlyWired (server .missing (but .push pushSource))).outerRun []).fetches.join (forYou.sources.tail.map (sourceCall (Example.asked (some 6)))) [] = .ok rs t := by
      show (only forYou.sources _).join _ _ = _
      rw [only_same _ _ fun k m => List.mem_of_mem_tail m]
      exact ran
    cases ho : rs[3]? with
    | none => rw [ho] at f; cases f
    | some o =>
      rw [ho] at f
      cases o with
      | none => cases f
      | some items =>
        obtain ⟨x, mx, hx⟩ := List.any_eq_true.1 f
        have li : 3 < forYou.sources.tail.length := by decide +kernel
        have ne : forYou.sources.tail[3] ≠ scoredPosts := fun e => SharedTimeline.for_you_bare.2.2.2.1 (e ▸ List.getElem_mem li)
        have no := P.others [] _ _ [] rs t ran' 3 _ _ (List.getElem?_eq_getElem li) ne ho x mx
        split at hx
        · next p e => exact no p e
        · cases hx
  · cases f

end OuterSource.Edited
