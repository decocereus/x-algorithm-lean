import OuterFilterProof.Plain
import OuterFilterProof.Results

/-!
X's texts on small feeds, and the same feeds with one edit in a text. Each edit breaks a law of `Results.lean`, so the laws depend on what the texts say.
-/
namespace OuterFilter.Edited
open ServerProof (Query)
open Small

/-! ## The edits -/

-- `PushToHomeDedupFilter` without the test for reposts.
feed_item push r##"    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<FeedItem>,
    ) -> FilterResult<FeedItem> {
        let push_to_home_id = query.push_to_home_post_id.unwrap_or(u64::MAX);
        let (kept, removed) = candidates.into_iter().partition(|item| match &item.item {
            Some(feed_item::Item::Post(post)) => {
                post.tweet_id != push_to_home_id
            }
            _ => true,
        });

        FilterResult { kept, removed }
    }"##

-- `OrganicSameAuthorAdFilter` that only knows the author of a post, and not whom it reposts.
feed_item organic r##"    fn filter(
        &self,
        _query: &ScoredPostsQuery,
        candidates: Vec<FeedItem>,
    ) -> FilterResult<FeedItem> {
        let organic_authors: HashSet<u64> = candidates
            .iter()
            .filter_map(|item| match &item.item {
                Some(feed_item::Item::Post(post)) => Some(post),
                _ => None,
            })
            .flat_map(|post| {
                [post.author_id]
                    .into_iter()
                    .chain(post.ancestor_users.iter().copied())
            })
            .filter(|&author| author > 0)
            .collect();
        FilterResult::partition(candidates, |item| match &item.item {
            Some(feed_item::Item::Ad(ad)) => u64::try_from(ad.author_id)
                .ok()
                .is_none_or(|author| !organic_authors.contains(&author)),
            _ => true,
        })
    }"##

-- The post that should move is taken out and not put back.
feed_item insertEligibleNeighbour r##"fn insert_eligible_neighbour(items: &mut Vec<FeedItem>, ad_idx: usize, side: Side, c_idx: usize) {
    let cand = items.remove(c_idx);
}"##

-- A served post may move too.
feed_item isEligibleNeighbour r##"fn is_eligible_neighbour(ad: &AdIndexInfo, post: &ScoredPost, served: &HashSet<u64>) -> bool {
    !has_avoid(post)
        && !should_drop_bsr_low(ad, Some(post), None)
        && !should_drop_handle(ad, Some(post), None)
        && !should_drop_keyword(ad, Some(post), None)
}"##

/-- X's texts, but `text` for the function `name`. -/
def but (name : String) (text : Bridge.Rs) : Texts := fun n => if n = name then some text else file n

/-! ## What they do -/

/-- Post 1, which was served, an ad, and three posts. -/
def feed : List I := [post 0 1, ad 1 100, post 2 5, post 3 6, post 4 7]

/-- **X's text**: post 6 moves between post 1 and the ad. -/
theorem original : ran (runFilter file reads Src.adjacent 11 (query [1]) feed) =
    .gives ([(0, "post", 1), (1, "post", 6), (2, "ad", 100), (3, "post", 5), (4, "post", 7)], []) := by decide +kernel

/-- **A post is lost** if `insert_eligible_neighbour` does not put it back, against `adjacent_posts`. Post 6 goes, then post 7. Then the ad goes and post 5 stays. -/
theorem lost : ran (runFilter (but "insert_eligible_neighbour" insertEligibleNeighbour) reads Src.adjacent 11 (query [1]) feed) =
    .gives ([(0, "post", 1), (1, "post", 5)], [(1, "ad", 100)]) := by decide +kernel

/-- **The loop never ends** if a served post may move: posts 1 and 6 were served, 6 moves to the ad, and then again one of them. With X's text the ad stays, below post 7. -/
theorem endless : ran (runFilter (but "is_eligible_neighbour" isEligibleNeighbour) reads Src.adjacent 60 (query [1, 6]) feed) = .tired ∧
    ran (runFilter file reads Src.adjacent 11 (query [1, 6]) feed) =
      .gives ([(0, "post", 1), (1, "post", 7), (2, "ad", 100), (3, "post", 5), (4, "post", 6)], []) := by constructor <;> decide +kernel

/-- **A repost of the pushed post stays** without the second test, against `push_gone`. -/
theorem repost : ran (runFilter file reads push 1 (query [] (some 5)) [post 0 5, post 1 8 0 5, post 2 9]) = .gives ([(1, "post", 8), (2, "post", 9)], [(0, "post", 5)]) ∧
    ran (runFilter file reads Src.push 1 (query [] (some 5)) [post 0 5, post 1 8 0 5, post 2 9]) = .gives ([(2, "post", 9)], [(0, "post", 5), (1, "post", 8)]) := by constructor <;> decide +kernel

/-- Account 7 reposted a post of account 40. -/
def reposted : List I := [⟨0, .post { tweetId := 1, authorId := 7, retweetedUserId := 40 }⟩, ad 1 100 40, ad 2 101 7, ad 3 102 (-7), ad 4 103 0, ad 5 104 9]

/-- **An ad of the reposted account stays** if only authors count, against `organic_gone`. With X's text the ads of 40 and 7 go. A negative author and 0 are nobody. -/
theorem same_author : ran (runFilter file reads organic 1 (query []) reposted) =
      .gives ([(0, "post", 1), (1, "ad", 100), (3, "ad", 102), (4, "ad", 103), (5, "ad", 104)], [(2, "ad", 101)]) ∧
    ran (runFilter file reads Src.organic 1 (query []) reposted) =
      .gives ([(0, "post", 1), (3, "ad", 102), (4, "ad", 103), (5, "ad", 104)], [(1, "ad", 100), (2, "ad", 101)]) := by constructor <;> decide +kernel

/-- **An answer counts only if its ancestors were loaded.** Both posts answer post 9 of account 40. The first came without ancestors, as happens when their lookup fails, and the ad stays.
The second names 40, and the ad goes. -/
theorem answers : ran (runFilter file reads Src.organic 1 (query []) [⟨0, .post { tweetId := 1, authorId := 7, inReplyToTweetId := 9 }⟩, ad 1 100 40]) =
      .gives ([(0, "post", 1), (1, "ad", 100)], []) ∧
    ran (runFilter file reads Src.organic 1 (query []) [⟨0, .post { tweetId := 1, authorId := 7, inReplyToTweetId := 9, ancestorUsers := [40] }⟩, ad 1 100 40]) =
      .gives ([(0, "post", 1)], [(1, "ad", 100)]) := by constructor <;> decide +kernel

/-! ## More of X's text -/

/-- **No post can move**: brand safety has the verdict 4 against post 6, and post 5 is next to the ad. So the ad goes, and with it the ad that is then last. -/
theorem no_candidate : ran (runFilter file reads Src.adjacent 11 (query [1]) [post 0 1, ad 1 100, post 2 5, post 3 6 (verdict := 4), ad 4 101]) =
    .gives ([(0, "post", 1), (1, "post", 5), (2, "post", 6)], [(1, "ad", 100), (4, "ad", 101)]) := by decide +kernel

/-- **An untouched feed keeps its positions**, whatever they were. The last ad stays, as no ad was dropped. -/
theorem untouched : ran (runFilter file reads Src.adjacent 7 (query [9]) [post 4 1, ad 2 100, ad 8 101]) = .gives ([(4, "post", 1), (2, "ad", 100), (8, "ad", 101)], []) := by decide +kernel

/-- **A prompt is no post**: it is neither served nor able to move. -/
theorem prompt : ran (runFilter file reads Src.adjacent 7 (query [1]) [other 0, ad 1 100, post 2 1]) = .gives ([(0, "other", 0), (1, "post", 1)], [(1, "ad", 100)]) := by decide +kernel

/-- **With one round too few** the text is still running. The bound `enough` of the proof is `2 * 5 + 1`. -/
theorem rounds : ran (runFilter file reads Src.adjacent 1 (query [1]) feed) = .tired := by decide +kernel

end OuterFilter.Edited
