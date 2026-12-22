"""Check the two counterexamples against isolated routines from the pinned release."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
import subprocess

DIGESTS = {
    "candidate-pipeline/filter.rs": "d6b17cc6d4576a3ed5edc907c34ae1a0450417fb743514ce809d30e636139d12",
    "candidate-pipeline/candidate_pipeline.rs": "f85a47c175c4d12b5e8a88e9222ba6de3198a7535d4f74d4ffcd43951c05c15f",
    "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs": "414fea0e9fbe7ecfa35867490c70ba29f168e81e124fd80d473c8dbee620d288",
    "home-mixer/params/param.rs": "688e95662af47f9d064b20f89b5afbf74c071396f362a574e128bde84b7b33f0",
    "home-mixer/filters/fair_share_ranking_filter.rs": "67e5b307182e218f06d3e6e6cc326b9ce0c10a364e293ca51b5e3af0438771b0",
    "home-mixer/filters/drop_duplicates_filter.rs": "5cd6847edb55c5e7288d11743a8e85ba54b2d14c240cde00ada7cf9a6f6c48cb",
    "home-mixer/filters/retweet_deduplication_filter.rs": "35d55140b996eeb9d14dd8218ae8119efec4b22c6cb12e554b44af42a6587d27",
    "home-mixer/filters/author_socialgraph_filter.rs": "e0fad0d6c2036552eba80a9c2f3cb462f5cbe527f0cc8c54f71dca3e21c17952",
    "home-mixer/filters/oon_retweet_reply_filter.rs": "f9b2b9928c99ee0c2969f5cf4f280fb5d69f4003ebd36d5537e16da370b2490b",
}

# Only fields consumed by the extracted functions. All IDs are synthetic.
PRELUDE = """
#![allow(dead_code)]
use std::collections::{HashMap as FxHashMap, HashSet as FxHashSet, hash_map::Entry};
type ServedType = u32;
#[derive(Default, Clone)]
struct Source { served_type: u32 }
#[derive(Default, Clone)]
struct PostCandidate {
    tweet_id: u64, author_id: u64, retweeted_tweet_id: Option<u64>,
    retrieval_sources: Vec<Source>, served_type: Option<ServedType>,
    author_blocks_viewer: Option<bool>, quoted_author_blocks_viewer: Option<bool>,
    quoted_user_id: Option<u64>, retweeted_user_id: Option<u64>, in_network: Option<bool>,
    in_reply_to_tweet_id: Option<u64>, conversation_id: Option<u64>, ancestors: Vec<u64>,
}
#[derive(Default)]
struct Features { blocked_user_ids: Vec<i64>, muted_user_ids: Vec<i64> }
struct ScoredPostsQuery { user_features: Features, params: Params }
struct Params;
const ENABLE_OON: bool = false;
use ENABLE_OON as EnablePhoenixOonReplies;
use ENABLE_OON as PhoenixOonRepliesRootOnly;
impl Params { fn get(&self, b: bool) -> bool { b } }
fn is_phoenix_home_retrieval(_: &PostCandidate) -> bool { false }
trait Filter<Q,C> {
    fn filter(&self, query:&Q, candidates: Vec<C>) -> FilterResult<C>;
}
"""

MAIN = """
fn main() {
    for (counts, budget, expected) in [
        ([6,6,2], 10, [4,4,2]), ([6,6,2], 11, [5,5,1]),
        ([1200,1200,430], 2800, [1187,1187,426]),
        ([1200,1200,430], 2801, [1188,1188,425])
    ] {
        assert_eq!(fair_share_counts(&counts,budget),expected);
        let pool: Vec<_> = counts.iter().enumerate().flat_map(|(i,&n)| (0..n).map(move |j|
            PostCandidate { tweet_id: (10000*i+j) as u64, served_type:Some(i as u32),
                ..Default::default() })).collect();
        let mask=selection_mask(&pool,budget);
        let mut offset=0;
        for (d,k) in counts.iter().zip(expected) {
            assert_eq!(&mask[offset..offset+d], (0..*d).map(|i| i<k).collect::<Vec<_>>());
            offset+=d;
        }
        println!("budget {budget} => {expected:?}");
    }
    let original=PostCandidate{ tweet_id:100, author_id:1, in_network:Some(true),..Default::default() };
    let repost=PostCandidate{ tweet_id:200, author_id:2, in_network:Some(true),
        retweeted_tweet_id:Some(100), retweeted_user_id:Some(1), ..Default::default() };
    for (items, expected) in [
        (vec![repost.clone(),original.clone()], vec![]),
        (vec![original.clone(),repost.clone()],vec![100]),
        (vec![original.clone()],vec![100])
    ] {
        let q=ScoredPostsQuery{user_features:Features{muted_user_ids:vec![2],..Default::default()},params:Params};
        let xs=DropDuplicatesFilter.filter(&q,items).kept;
        let xs=OONRetweetReplyFilter.filter(&q,xs).kept;
        let xs=RetweetDeduplicationFilter.filter(&q,xs).kept;
        let xs=AuthorSocialgraphFilter.filter(&q,xs).kept;
        assert_eq!(xs.iter().map(|x|x.tweet_id).collect::<Vec<_>>(),expected);
        println!("surviving IDs: {expected:?}");
    }
    for a in 0..=8 {
        for b in 0..=8 {
            for c in 0..=8 {
                for k in 0..=25 {
                    let v=fair_share_counts(&[a,b,c],k);
                    println!("{} {} {}",v[0],v[1],v[2]);
                }
            }
        }
    }
}
"""

LEAN = """
open ForYou
def main : IO Unit := do
  for a in [:9] do
    for b in [:9] do
      for c in [:9] do
        for k in [:26] do
          let v := allocate [a,b,c] k
          IO.println (String.intercalate " " (v.map toString))
"""


def compare_filters(tmp, local, sha, model):
    files = {}
    for name, digest in DIGESTS.items():
        if local:
            data = (local / name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/xai-org/x-algorithm/{sha}/{name}"
            with urlopen(url, timeout=30) as response:
                data = response.read()
        if sha256(data).hexdigest() != digest:
            raise ValueError(name)
        files[Path(name).stem] = data.decode()
    path = files["phoenix_candidate_pipeline"]
    order = ["DropDuplicatesFilter", "OONRetweetReplyFilter", "RetweetDeduplicationFilter",
             "AuthorSocialgraphFilter", "FairShareRankingFilter"]
    indices = [path.index(f"Box::new({name})") for name in order]
    assert indices == sorted(indices)
    assert "candidates = result.kept;" in files["candidate_pipeline"]
    assert '"rust_home_mixer_phoenix_scores_result_size",\n    2800' in files["param"]
    for name in ("enable_phoenix_oon_replies", "phoenix_oon_replies_root_only"):
        assert f'"rust_home_mixer_{name}",\n    false' in files["param"]
    def extract(key, start, stop="#[cfg(test)]"):
        source = files[key]
        return source[source.index(start):source.index(stop)]
    src = PRELUDE + extract("filter", "pub struct FilterResult", "pub trait Filter")
    for key in ("drop_duplicates", "oon_retweet_reply", "retweet_deduplication", "author_socialgraph"):
        src += extract(key + "_filter", "pub struct ")
    src += extract("fair_share_ranking_filter", "fn served_type(") + MAIN
    (tmp / "filters.rs").write_text(src)
    subprocess.run(["rustc","--edition=2024",tmp / "filters.rs","-o",tmp / "filters"],check=True)
    actual = subprocess.check_output([tmp / "filters"],text=True).splitlines()
    print(*actual[:7],sep="\n")
    (tmp / "Counts.lean").write_text(model + LEAN)
    expected = subprocess.check_output(["lean","--run",tmp / "Counts.lean"],text=True).splitlines()
    if actual[7:] != expected or len(expected) != 9**3 * 26:
        raise ValueError("Rust and Lean allocations differ")
    print(f"Matched {len(expected)} small quota cases across Lean and Rust.")
