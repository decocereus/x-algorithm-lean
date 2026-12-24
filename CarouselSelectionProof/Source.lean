import Bridge.SourceFilters
import LateSelectionProof.Context
import CarouselSelectionProof.Syntax

/-!
The texts that this proof adds: `select_videos`, `take_distinct` and what they call, and their constants. The kernel parses each of them.
`checks/CarouselSelection.py` compares them, byte for byte, with commit 706805eb64838b32149655d53aad106794f71122 of xai-org/x-algorithm, and the texts
`TopKProof.Src.isCarouselVideo`, `TopKProof.Src.videoOpenScore`, `TopKProof.Src.rank` and `LateSelectionProof.Src.md5Hashes` that are used as well. All of these
texts are upstream's, under its Apache License 2.0.
-/
namespace CarouselSelectionProof.Src
open Bridge

-- home-mixer/util/video_carousel.rs
carousel_item maxAspectRatio r##"const MAX_VERTICAL_ASPECT_RATIO: f32 = 1.0;"##

-- home-mixer/params/config.rs
rust_item maxVideos r##"pub const VIDEO_CAROUSEL_MAX_VIDEOS: usize = 5;"##

-- home-mixer/params/config.rs
rust_item minVideos r##"pub const VIDEO_CAROUSEL_MIN_VIDEOS: usize = 3;"##

-- home-mixer/util/video_carousel.rs
carousel_item selectVideos r##"pub(crate) fn select_videos<'a>(
    candidates: impl IntoIterator<Item = &'a PostCandidate>,
    main_feed: &'a [PostCandidate],
    scoring: &CarouselScoring,
    dedupe_by_author: bool,
    semantic_id_dedupe_levels: usize,
    embedding_dedupe_threshold: Option<f64>,
) -> Vec<PostCandidate> {
    let mut videos: Vec<&PostCandidate> = candidates
        .into_iter()
        .filter(|candidate| is_carousel_video(candidate) && is_vertical(candidate))
        .collect();
    videos.sort_by(|a, b| scoring.rank(a, b));
    let videos = take_distinct(
        videos,
        main_feed,
        dedupe_by_author,
        semantic_id_dedupe_levels,
        embedding_dedupe_threshold,
    );
    if videos.len() < VIDEO_CAROUSEL_MIN_VIDEOS {
        return Vec::new();
    }
    videos.into_iter().cloned().collect()
}"##

-- home-mixer/util/video_carousel.rs
carousel_item takeDistinct r##"fn take_distinct<'a>(
    ranked: Vec<&'a PostCandidate>,
    main_feed: &'a [PostCandidate],
    dedupe_by_author: bool,
    semantic_id_dedupe_levels: usize,
    embedding_dedupe_threshold: Option<f64>,
) -> Vec<&'a PostCandidate> {
    let mut authors = HashSet::new();
    let mut prefixes: HashSet<&[i32]> = HashSet::new();
    let mut embeddings: Vec<&[f32]> = Vec::new();
    let mut media_ids: HashSet<u64> = main_feed
        .iter()
        .filter_map(|post| post.video_media_id)
        .collect();
    let mut hashes: HashSet<&str> = main_feed.iter().flat_map(md5_hashes).collect();
    let mut kept = Vec::with_capacity(VIDEO_CAROUSEL_MAX_VIDEOS);
    for video in ranked {
        if kept.len() == VIDEO_CAROUSEL_MAX_VIDEOS {
            break;
        }
        if video
            .video_media_id
            .is_some_and(|id| media_ids.contains(&id))
            || md5_hashes(video).any(|hash| hashes.contains(hash))
        {
            continue;
        }
        let author = video.get_original_author_id();
        if dedupe_by_author && authors.contains(&author) {
            continue;
        }
        let prefix = video.semantic_id_prefix(semantic_id_dedupe_levels);
        if prefix.is_some_and(|prefix| prefixes.contains(prefix)) {
            continue;
        }
        let embedding = match (embedding_dedupe_threshold, &video.video_embedding) {
            (Some(_), Some(embedding)) if video.quoted_tweet_id.is_none() => {
                Some(embedding.as_slice())
            }
            _ => None,
        };
        if let (Some(threshold), Some(embedding)) = (embedding_dedupe_threshold, embedding)
            && embeddings
                .iter()
                .any(|picked| cosine_similarity(picked, embedding) >= threshold)
        {
            continue;
        }
        authors.insert(author);
        prefixes.extend(prefix);
        embeddings.extend(embedding);
        media_ids.extend(video.video_media_id);
        hashes.extend(md5_hashes(video));
        kept.push(video);
    }
    kept
}"##

-- home-mixer/util/video_carousel.rs
carousel_item cosineSimilarity r##"fn cosine_similarity(a: &[f32], b: &[f32]) -> f64 {
    let (dot, norm_a, norm_b) = a
        .iter()
        .zip(b)
        .fold((0.0, 0.0, 0.0), |(d, na, nb), (&x, &y)| {
            let (x, y) = (f64::from(x), f64::from(y));
            (d + x * y, na + x * x, nb + y * y)
        });
    if norm_a == 0.0 || norm_b == 0.0 {
        return 0.0;
    }
    dot / (norm_a.sqrt() * norm_b.sqrt())
}"##

-- home-mixer/util/video_carousel.rs
carousel_item isVertical r##"fn is_vertical(candidate: &PostCandidate) -> bool {
    candidate
        .video_aspect_ratio
        .is_some_and(|ratio| ratio < MAX_VERTICAL_ASPECT_RATIO)
}"##

-- home-mixer/models/candidate.rs
late_item originalAuthor r##"    fn get_original_author_id(&self) -> u64 {
        self.retweeted_user_id.unwrap_or(self.author_id)
    }"##

-- home-mixer/models/candidate.rs
late_item semanticIdPrefix r##"    fn semantic_id_prefix(&self, levels: usize) -> Option<&[i32]> {
        self.semantic_ids
            .as_deref()
            .filter(|codes| codes.len() >= levels && levels > 0)
            .map(|codes| &codes[..levels])
    }"##

end CarouselSelectionProof.Src

namespace CarouselSelectionProof
open LateSelectionProof
-- The text of `semantic_id_prefix` with `codes[..levels]` read as a call: see `LateSelectionProof.prefixes`.
read_forms codeBody Src.semanticIdPrefix
end CarouselSelectionProof
