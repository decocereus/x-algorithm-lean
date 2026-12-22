# Media models

`MediaModels.lean` models the published code around the media models: calibration, CLIP similarity and data preparation, the combined media and account classifier, the model proxy, and the rules that turn scores into labels. It has 154 theorems in the `MediaModels` namespace.

The trained weights are not published, so every result holds for any weights. Nothing here says that a score or a label is accurate.

The definitions are transcriptions of the source at [706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122). The Python routines listed below were also run against them. This check does not run the Scala, Java or BotMaker code. The [Python bridge](PythonBridge.md) covers some of the scoring and calibration functions. The full score-to-label obligation `media-models-1` stays open.

## Run the check

```sh
python3 -B checks/MediaModels.py UPSTREAM_ROOT
```

It needs `lean` and Python 3, and takes about 10 seconds. It checks:

- SHA-256 digests of the upstream files it uses.
- 34 formulas, tables and thresholds read from the source text, each proved equal to the Lean definition. One is the Scala function `translateModelSupportedMediaCategory`.
- That Lean and the original Python functions agree on the inputs below, including which runs fail.

| Original routine | Cases |
| --- | ---: |
| `calibrate_scores`, whole table or failure | 700 |
| CLIP logits, GeLU, LayerNorm, running loss, checkpoint condition | 1,300 |
| `aspect_preserving_resize` | 3,000 |
| `clean_text` | 4,000 |
| Shard writer and notebook row ranges | 750 |
| pnsfwmedia `call` and the adult-content label | 545 |

The functions are cut from the source unmodified. NumPy, pandas, scikit-learn, PyTorch and TensorFlow are replaced by small exact stand-ins written for this check, so it does not test those libraries. The 3,000 image sizes are also computed with float64, and none changes.

Two further tests were run once and are not in the script:

- `calibration.py` ran on real NumPy 2.4.3, pandas 3.0.1 and scikit-learn 1.8.0 with 400 generated datasets. 319 tables matched to within 3.3e-16. The other 81 failed in both. Scores and thresholds were chosen to be exact in float32.
- Ten single changes were made to copies of the source. The check failed on all ten. One of those failures was a stand-in that lacked an operator, not a mismatch.

## What is proved

| Area | Results | Source |
| --- | --- | --- |
| Calibration metrics | Precision, recall and false positive rate are in 0 to 1. Recall and false positive rate never rise with the threshold. Precision can fall. The metrics exist only when both classes are present. | [calibration.py:12-35](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/adult-content/calibration.py#L12-L35) |
| Calibration targets | Each target is the positive rate of a nonempty window around the score. | [calibration.py:38-58](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/adult-content/calibration.py#L38-L58) |
| Calibration table | One row per threshold, holding that threshold's metrics. Calibrated probability never falls as the threshold rises and stays in 0 to 1. The fit has the least squared error of any nondecreasing fit. The conditions for the run to succeed are exact. | [calibration.py:61-97](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/adult-content/calibration.py#L61-L97) |
| CLIP similarity | A logit is the cosine times a scale of at most 100. Normalising twice changes nothing. Nothing is more similar to an image than itself. Images and texts play symmetric roles. | [model_utils.py:4-11](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/clip/utils/model_utils.py#L4-L11), [model.py:225-243](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/clip/model.py#L225-L243) |
| CLIP layers | GeLU stays between 0 and its input. LayerNorm centres its input and ignores a constant shift. | [modules.py:6-28](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/clip/modules.py#L6-L28) |
| CLIP training loop | The running loss is the mean of the batch losses. The last checkpoint holds exactly `num_training_steps` updates. | [training.py:122-230](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/clip/training.py#L122-L230), [train_utils.py:6-7](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/clip/utils/train_utils.py#L6-L7) |
| CLIP images | The shorter side becomes the target size and the longer side is at least that, so the crop fits. | [data_utils.py:235-265](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/clip/utils/data_utils.py#L235-L265) |
| CLIP shards and captions | With the true record count, every record is written once, in order, to its own file. Cleaned captions have single spaces and none at the ends. | [data_utils.py:188-232](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/clip/utils/data_utils.py#L188-L232), [data_utils.py:44-53](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/clip/utils/data_utils.py#L44-L53) |
| Combined media and account classifier | The combined vector loses no information: media features, three account scores, a follower term and a missing flag for each score. For any weights, a cut on the score is a cut on the logit. | [model_experimental.py:44-95](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/pnsfwmedia/model_experimental.py#L44-L95) |
| Proxy categories | A translated category is always one that the model declares. The requests a model refuses are listed exactly. | [ModelDescriptor.scala:29-46](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/ModelDescriptor.scala#L29-L46) |
| Proxy predictions | A prediction is the successful answers of the available clients, at most one per client. | [ModelsService.scala:38-120](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/services/ModelsService.scala#L38-L120) |
| Proxy responses | A response has one entry per requested model. If one model refuses, the whole request fails. Inline bytes win over the stored path. | [ProxyController.scala:33-93](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/controllers/ProxyController.scala#L33-L93) |
| Proxy traffic, startup and logging | A switching client makes one answering call and at most one extra dark call. The startup check and the logging rule are given exactly. | [SwitchingModelClient.scala:11-30](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/clients/SwitchingModelClient.scala#L11-L30), [ModelClientValidator.scala:19-41](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/app/ModelClientValidator.scala#L19-L41), [ScribeLogger.scala:41-44](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/util/ScribeLogger.scala#L41-L44) |
| Scores to rule features | Bucket flags are set exactly when a bucket of that level is exceeded. Only `xxnsfw` tags set the values that the published NSFW rules read. | [FeaturesOfMediaUpdate.java:47-130](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker/scarecrow_features/src/main/java/com/twitter/scarecrow/features/FeaturesOfMediaUpdate.java#L47-L130) |
| NSFW thresholds | Near perfect implies high precision. Video needs a lower recall than other media to count as high recall. | [IsHighPrecisionNsfwNewModelLogic.df:1-7](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker-rules/scarecrow/derived-feature/IsHighPrecisionNsfwNewModelLogic.df#L1-L7), [IsHighRecallNsfwNewModelLogic.df:1-12](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker-rules/scarecrow/derived-feature/IsHighRecallNsfwNewModelLogic.df#L1-L12), [IsNearPerfectNsfwNewModelLogic.df:1-7](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker-rules/scarecrow/derived-feature/IsNearPerfectNsfwNewModelLogic.df#L1-L7) |
| Post media and Grok image rules | The labels each rule requests are given for every input. | [NsfwTweetMediaProcessor.bot:1-43](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker-rules/scarecrow/bot/NsfwTweetMediaProcessor.bot#L1-L43), [NSFW_Grok_Generated_Image_To_URL_Verdict.bot:1-31](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker-rules/scarecrow/bot/NSFW_Grok_Generated_Image_To_URL_Verdict.bot#L1-L31) |
| Card image rule | It can add a verdict and never removes one. | [NSFW_Card_Image_Media_To_URL_Verdict.bot:1-33](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker-rules/scarecrow/bot/NSFW_Card_Image_Media_To_URL_Verdict.bot#L1-L33) |
| Violence and gore rule | The condition and the choice between label, review and nothing are given for every category. | [ViolenceAndGore_ImageModel_MTT.bot:1-107](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker-rules/scarecrow/bot/ViolenceAndGore_ImageModel_MTT.bot#L1-L107) |

## Edge cases found

These follow from the published code or from the models of it. None is evidence of what happens in production, where configuration and data are unknown.

Calibration:

- **A calibration run fails** unless both classes are present and every score lies strictly between the lowest and highest thresholds (`calibrate_succeeds_iff`).
- **A score equal to a threshold uses the bins on both sides of it** (`score_on_threshold_uses_two_bins`).
- **A precision cut is not always a score cut.** Precision can fall as the threshold rises, so a higher score can lose the high-precision flag (`high_precision_is_not_a_cut`). A recall cut is always a score cut (`high_recall_is_a_cut`). Both assume that a score is looked up in the calibration table, and that lookup is not published.

CLIP:

- **Two export paths normalise images differently.** The Keras model uses the `TWITTER` channel statistics and the serving export uses the `PRETRAINED` ones. They agree on at most one pixel value per channel (`export_paths_differ`). Which one is deployed is unknown.
- **Training preprocessing discards a transpose.** [data_utils.py:79-80](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/clip/utils/data_utils.py#L79-L80) calls `tf.transpose` without keeping the result, then asks for the channel-first shape. The validation function keeps it. This was found by reading and is not modelled.
- **Deleting line breaks joins words** and can create a new link that stays in the caption (`breaks_join_words`).
- **Too low a record count overwrites a shard** (`wrong_count_reuses_a_file`). The published notebook passes the true count.

Proxy:

- **An empty answer has several causes.** The model may be switched off, the category may be blocked, or every call may have failed (`empty_is_ambiguous`).
- **The greyscale image error never reaches the caller.** It is created and then dropped with the other failures (`greyscale_error_not_returned`).
- **One refused model fails the whole request** (`one_refusal_fails_all`). Asking for the NSFW model without a category is one way to cause this (`nsfw_without_category_fails`).
- **The startup check passes a model whose every call failed**, because there are no records to check (`failed_model_passes_startup`).
- **Requests without a user id are always logged** (`logged_iff`).
- **Tunable names differ.** The published `instances.json` uses the prefix `com.twitter.cortex_media_annotator`. The code reads `com.twitter.media_understanding.model_proxy`. The effect is unknown.

Rules:

- **Card rule 7429 cannot remove its verdict.** It runs only on near-perfect scores, and its removal branch needs a score that is not high precision (`card_never_deletes`). Its age test also subtracts the current time from the creation time, so it is false for any existing verdict (`card_age_test_false`).
- **Violence rule 20616 uses one score per event.** The score is cached under a fixed key, so the first matching annotation decides for all of them (`violence_uses_first`). With one annotation this changes nothing (`single_annotation_agrees`).
- **GIFs have no cut in rule 20616**, although the violence model accepts them (`gif_has_no_violence_cut`). No published BotMaker rule mentions `TWEET_GIF`.

## Limits of the models

- Numbers are exact rationals. Float rounding, overflow and NaN are not covered.
- Weights, norms, standard deviations, tanh, logarithm, exponential and sigmoid are parameters with stated properties.
- The isotonic fit is the standard pool-adjacent-violators method, not a transcription of scikit-learn. scikit-learn also merges scores that are closer than float resolution.
- Scala futures are immediate results. Timeouts, retries, concurrency and counters are left out. Feature switches do not change during a call.
- `MediaCategoryUtil` is not published and is a parameter.
- The violence rule is assumed to visit annotations in list order and to keep its cache for one event. Both were read from the published BotMaker code.
- The feature model covers one tag at a time, not several tags in one update.
- Labels are what a rule requests. Writers, account limits, stores and errors from missing values are left out.

## What is not covered

- The optimiser, learning rate schedule, mixed precision and multi-GPU code, and all training of the other models.
- The CLIP encoders, image resampling, dataset reading, model downloads, ONNX export, and the SQL and Dataflow notebooks.
- Proxy authentication, load shedding, dark traffic setup, the blobstore client, the placeholder embeddings client and the proxy's tests.
- Media rules other than the four listed, and side effects such as reports, notes and counts.
- The published adult-content training scripts and configuration values.
