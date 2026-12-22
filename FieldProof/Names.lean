import FieldProof.Exits
import NetworkProof.Update

/-!
The names of all fields of a query, what `update` leaves in one, and `Default::default()` of those that some hydrator writes. `checks/QueryFields.py`
compares the defaults with compiled Rust, and runs `merged` on real results.
-/
namespace FieldProof
open ServerProof NetworkProof
variable {X : Type}

/-- All fields, with the six of `user_features` in place of that one. -/
def leaves : List Path := [
  ["user_id"], ["client_app_id"], ["country_code"], ["language_code"], ["seen_ids"], ["served_ids"], ["in_network_only"],
  ["request_type"], ["is_bottom_request"], ["is_top_request"], ["bloom_filter_entries"], ["cross_account_bloom_filter_entries"],
  ["device_account_seen_ms"], ["device_accounts_read"], ["scoring_sequence"], ["columnar_scoring_sequence"], ["history_topics"],
  ["stats_history_topics"], ["recent_views"], ["recent_view_topics"], ["immersive_columnar_scoring_sequence"], ["retrieval_sequence"],
  ["columnar_retrieval_sequence"], ["user_features", "muted_keywords"], ["user_features", "blocked_user_ids"],
  ["user_features", "muted_user_ids"], ["user_features", "followed_user_ids"], ["user_features", "subscribed_user_ids"],
  ["user_features", "follower_count"], ["followed_user_ids_hydrated"], ["user_roles"], ["params"], ["decider"], ["request_id"],
  ["prediction_id"], ["request_time_ms"], ["cached_posts"], ["has_cached_posts"], ["rescore_cached_posts"], ["cached_critic_blob"],
  ["return_backbone_scores"], ["is_debug_request"], ["topic_ids"], ["excluded_topic_ids"], ["exclude_videos"], ["in_network_replies"],
  ["viewer_minhash"], ["ip_address"], ["user_agent"], ["time_zone"], ["time_zone_name"], ["device_network_type"], ["client_version"],
  ["device_id"], ["mobile_device_id"], ["mobile_device_ad_id"], ["device_state"], ["dsp_client_context"], ["user_demographics"],
  ["ip_location"], ["user_age_in_years"], ["user_created_at_msec"], ["resurrection_time_ms"], ["fs_recipient_inputs"],
  ["user_inferred_gender"], ["user_inferred_gender_score"], ["viewer_nsfw_consumption"], ["understood_languages"],
  ["followed_grok_topics"], ["followed_starter_packs"], ["explicit_engagement_signals"], ["implicit_engagement_signals"],
  ["user_installed_apps"], ["recent_search_queries"], ["subscription_level"], ["is_shadow_traffic"], ["is_under_the_hood_request"],
  ["under_the_hood_setting_enabled"], ["under_the_hood_trace_limited"], ["is_preview"], ["is_polling"], ["cursor"], ["request_context"],
  ["served_history"], ["frame_dismissals"], ["who_to_follow_eligible"], ["feed_survey_eligible"], ["video_carousel_eligible"],
  ["video_carousel_hidden"], ["seen_carousel_video_ids"], ["non_polling_timestamps"], ["impressed_post_ids"], ["push_to_home_post_id"],
  ["seed_candidate_post_ids"], ["following_pagination_meta"], ["ad_drops"], ["video_carousel"], ["video_carousel_ctr_model"],
  ["served_post_score_infos"]]

/-- What `update` leaves in a field: `old` was there, and `new` is what `hydrate` returned. -/
def merged : Option How → V X → V X → V X
  | some .copy, _, new => new
  | some .or, old, new => old.or new
  | some .once, old, new => setOnce old new
  | _, old, _ => old

/-- Those of type `bool`. -/
def flags : List Path := [["device_accounts_read"], ["followed_user_ids_hydrated"], ["has_cached_posts"], ["rescore_cached_posts"],
  ["under_the_hood_setting_enabled"], ["under_the_hood_trace_limited"], ["who_to_follow_eligible"], ["feed_survey_eligible"],
  ["video_carousel_eligible"], ["video_carousel_hidden"]]

/-- The vectors, sets and maps, and the cell `video_carousel_ctr_model`. An empty one is `list []`. -/
def collections : List Path := [["served_ids"], ["bloom_filter_entries"], ["cross_account_bloom_filter_entries"], ["recent_views"], ["recent_view_topics"],
  ["user_features", "blocked_user_ids"], ["user_features", "muted_user_ids"], ["user_features", "followed_user_ids"],
  ["user_features", "subscribed_user_ids"], ["cached_posts"], ["served_history"], ["seen_carousel_video_ids"], ["impressed_post_ids"],
  ["video_carousel_ctr_model"]]

/-- Those of type `Option`. -/
def options : List Path := [
  ["device_account_seen_ms"], ["scoring_sequence"], ["columnar_scoring_sequence"], ["history_topics"], ["stats_history_topics"],
  ["immersive_columnar_scoring_sequence"], ["retrieval_sequence"], ["columnar_retrieval_sequence"], ["cached_critic_blob"],
  ["viewer_minhash"], ["user_demographics"], ["ip_location"], ["user_inferred_gender"], ["user_inferred_gender_score"],
  ["viewer_nsfw_consumption"], ["understood_languages"], ["followed_grok_topics"], ["followed_starter_packs"],
  ["explicit_engagement_signals"], ["implicit_engagement_signals"], ["user_installed_apps"], ["recent_search_queries"],
  ["frame_dismissals"], ["non_polling_timestamps"]]

/-- `Default::default()` of a field in `written`. -/
def dflt (p : Path) : V X := if p ∈ flags then .bool false else if p ∈ collections then .list [] else .none

end FieldProof
