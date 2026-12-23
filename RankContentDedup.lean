import ContentProof.Examples

/-!
# Content dedup in the ranker

`content_dedup::apply` in `vm-ranker/scoring/content_dedup.rs` clears the score of a post that shares a key with a post that is visited before it and keeps its own. Here the parsed Rust runs from its first line to its last, and what it
does to the scores is the rule below.

**The rule.** The posts with a finite score are visited from the highest score down, by `f64::total_cmp`, and on a tie the smaller index comes first. A post has up to three kinds of keys:
post ids (its own or, for a repost, that of the original; the quoted post; the posts that its media are from), media ids, and with the second switch the strings in `content_media_md5s`, called digests here. Zero and the
empty string are no keys. If a key of the same kind was seen, the score becomes `None`. Otherwise the keys of the post count as seen. A post that loses its score adds no key.

* `text_is_rule`: the text gives the scores of the rule. `entry`: so the parameter `dedup` of `RankReplyPath.lean` can be the rule.
* `no_config`, `switched_off`: nothing changes. `no_post`: a finite score without a post stops the function.
* `one_row`: a row loses its score iff a row above it keeps its own and shares a key. `above_is` says what "above" means. `not_ranked`, `no_repeat_left`, `best_stays`: what follows.
* `same_as_scoring`: the rule is `Scoring.dedup`, so what `Scoring.lean` proves about it holds of the text.
* `repeats`, `different`, `order_matters`, `special_values`, `other_lengths`: small requests, all with different ids. `every_message`: each list of posts has a message.
* `declared_switches`: both switches are on in the declared parameters.

All of this is about the scores right after this one function. The reply of the ranker, the feed, and how often a post loses its score are no part of it.

A digest is a string here, and two of them are the same key iff they are equal. Nothing is said about what a digest is made of, or about two files with one digest. The same goes for media ids.

What stays open: `Bridge.eval` and the functions of `ContentProof/Semantics.lean` (the sort, the sets, `decode`, the metrics) are written by hand. A message is what `Message` says, and its
bytes are not modelled. The counters are run, but no theorem is about their values. `checks/RankContentDedup.py` compares the same text with rustc on samples. That is evidence and no proof
against Rust. The limits are in `notes/RankContentDedup.md`.
-/
namespace RankContentDedup
open ContentProof
open Bridge (Val FloatModel assoc)
open Bridge.Machine (Totals f64)
open ReplyPathProof (slotsV)
open ForYou.Scoring (Arith RankCand VmParams)
set_option autoImplicit false

section
variable {α : Type} [Arith α] {fm : FloatModel α} {t : List (String × Val α)} {Q : Val α} {cs : List (RankCand α)}

/-! ## 1. The text -/

/-- **The parsed `apply` gives the scores of the rule.** `F` and `T`: `is_finite` and `total_cmp` are those of `Scoring.lean`. Both hold on `f64` and on exact fractions. `M`: the message has the
posts `cs`. `on` and `h5` are the two switches. `posts`: each finite score has a post, which holds if there are as many scores as posts, as in `rank`. -/
theorem text_is_rule (F : fm.finite = Arith.fin) (T : Totals fm) (M : Message Q cs) (md5 : Bool) (l : List (Option α))
    (on : assoc "ContentDedupEnabled" t = some (.bool true)) (h5 : assoc "ContentDedupUseMd5" t = some (.bool md5)) (few : l.length < 2 ^ 64)
    (posts : ∀ i x, l[i]? = some (some x) → Arith.fin x = true → i < cs.length) :
    applyFn fm [Q, .some (.struct "Params" t), slotsV l] = .ok (.unit, [none, none, some (slotsV (cleared md5 cs l))]) := rule_run t F T M md5 l on h5 few posts

/-- **Its place in `rank`.** `RankReplyPath.lean` runs the switches of this text and has its body as a parameter, `O.dedup`. If that is the rule, its `dedupFn` is the whole text. -/
theorem entry (F : fm.finite = Arith.fin) (T : Totals fm) (M : Message Q cs) (O : ReplyPathProof.Outside α) {k : ReplyPathProof.Switches α}
    (H : ReplyPathProof.Has t k) (on : k.dedup = true) (l : List (Option α)) (rule : O.dedup l = .ok (cleared k.md5 cs l)) (few : l.length < 2 ^ 64)
    (posts : ∀ i x, l[i]? = some (some x) → Arith.fin x = true → i < cs.length) :
    ReplyPathProof.dedupFn fm O [Q, .some (.struct "Params" t), slotsV l] = applyFn fm [Q, .some (.struct "Params" t), slotsV l] := entry_is t F T M O H on l rule few posts

/-- **Without parameters nothing changes.** That is a server without config sync, the default of `args.rs`. -/
theorem no_config {n : String} {fs : List (String × Val α)} (s : Val α) : applyFn fm [.struct n fs, .none, s] = .ok (.unit, [none, none, some s]) := apply_none s
/-- **With the switch off nothing changes**, whatever the second switch says. -/
theorem switched_off {n : String} {fs : List (String × Val α)} (s : Val α) (off : assoc "ContentDedupEnabled" t = some (.bool false)) :
    applyFn fm [.struct n fs, .some (.struct "Params" t), s] = .ok (.unit, [none, none, some s]) := apply_off t s off

/-- **A finite score without a post is an index out of range**, and Rust panics. `rank` makes one score for each post, so this is about other callers. -/
theorem no_post (F : fm.finite = Arith.fin) (T : Totals fm) (M : Message Q cs) (md5 : Bool) (l : List (Option α))
    (on : assoc "ContentDedupEnabled" t = some (.bool true)) (h5 : assoc "ContentDedupUseMd5" t = some (.bool md5)) (few : l.length < 2 ^ 64)
    {i : Nat} {x : α} (hi : l[i]? = some (some x)) (fx : Arith.fin x = true) (out : cs.length ≤ i) :
    applyFn fm [Q, .some (.struct "Params" t), slotsV l] = .panic := range_run t F T M md5 l on h5 few hi fx out

/-! ## 2. One row -/

/-- **What happens to the score of one post.** It has a finite score `x`. It loses it iff a row above it stays and shares a key with it. Otherwise the score is `x` as before. -/
theorem one_row (T : Totals fm) (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) {i : Nat} {x : α} {c : RankCand α}
    (hi : l[i]? = some (some x)) (fx : Arith.fin x = true) (hc : cs[i]? = some c) :
    ((cleared md5 cs l)[i]? = some none ↔ ∃ j d, Above l j i ∧ Stays md5 cs l j ∧ cs[j]? = some d ∧ Shares md5 c d) ∧
      ((cleared md5 cs l)[i]? = some none ∨ (cleared md5 cs l)[i]? = some (some x)) := greedy T md5 cs l hi fx hc

/-- **Row `j` is above row `i`** iff both scores are finite and that of `j` is higher, or they are the same and `j` is the smaller index. That is the order in which the text visits them. -/
theorem above_is (T : Totals fm) (l : List (Option α)) (j i : Nat) : [j, i].Sublist (order l) ↔ ∃ y x, l[j]? = some (some y) ∧ l[i]? = some (some x) ∧
    Arith.fin y = true ∧ Arith.fin x = true ∧ Arith.totalLe x y = true ∧ (Arith.totalLe y x = true → j < i) := above_iff T l j i

/-- **A score that is missing, NaN or infinite stays as it is**, and such a row is above no other, so its keys do not count. The number of scores stays too. -/
theorem not_ranked (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) (i : Nat) (h : ∀ x, l[i]? = some (some x) → Arith.fin x = false) :
    (cleared md5 cs l)[i]? = l[i]? ∧ (∀ j, ¬Above l i j) ∧ (cleared md5 cs l).length = l.length := by
  refine ⟨untouched md5 cs l i h, fun j => ?_, cleared_length md5 cs l⟩
  rintro ⟨y, x, hy, _, fy, _⟩
  rw [h y hy] at fy
  cases fy

/-- **No key is left twice.** Two different rows that stay with finite scores share no key. -/
theorem no_repeat_left (T : Totals fm) (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) {i j : Nat} {x y : α} {c d : RankCand α} (ne : i ≠ j)
    (hi : l[i]? = some (some x)) (fx : Arith.fin x = true) (hj : l[j]? = some (some y)) (fy : Arith.fin y = true) (hc : cs[i]? = some c) (hd : cs[j]? = some d)
    (si : Stays md5 cs l i) (sj : Stays md5 cs l j) : ¬Shares md5 c d := apart T md5 cs l ne hi fx hj fy hc hd si sj

/-- **The first row in the order keeps its score.** -/
theorem best_stays (T : Totals fm) (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) {i : Nat} {x : α} {c : RankCand α}
    (hi : l[i]? = some (some x)) (fx : Arith.fin x = true) (hc : cs[i]? = some c) (top : ∀ j, ¬Above l j i) : (cleared md5 cs l)[i]? = some (some x) :=
  ContentProof.best_stays T md5 cs l hi fx hc top

/-- **The rule is `Scoring.dedup`.** That one sorts by the score alone and keeps the order of equal scores. -/
theorem same_as_scoring (T : Totals fm) (p : VmParams α) (cs : List (RankCand α)) (l : List (Option α)) :
    ForYou.Scoring.dedup p cs l = if p.dedup_enabled then cleared p.dedup_md5 cs l else l := cleared_is T p cs l

/-- **Every list of posts has a message**, so `text_is_rule` is about something for each of them. -/
theorem every_message (cs : List (RankCand α)) : Message (Examples.messageV cs) cs := Examples.message_holds cs

omit [Arith α] in
/-- **Both switches are on in the declared parameters.** They count only with a config. What X sets there is not in the release. -/
theorem declared_switches (fm : FloatModel α) : assoc "ContentDedupEnabled" (Bridge.featureTable fm Bridge.Src.vmParams) = some (.bool true) ∧
    assoc "ContentDedupUseMd5" (Bridge.featureTable fm Bridge.Src.vmParams) = some (.bool true) := Examples.released fm
end

/-! ## 3. Small requests

`run rat md5 posts scores` is the text with dedup on and exact fractions, and `gives` is its answer with the new scores. The numbers are made up. -/

open Examples (run gives post repost quote shows)

/-- **Repeats.** In order: a repost below and above its original; a quote below and above the quoted post; two quotes of a post that is not there; one media id in common; media from a post that is
there; and one digest in common, with the second switch on. -/
theorem repeats :
    run Bridge.rat true [post 11, repost 12 11] [some 5, some 3] = gives [some 5, none] ∧ run Bridge.rat true [post 11, repost 12 11] [some 3, some 5] = gives [none, some 5] ∧
    run Bridge.rat true [post 11, quote 21 11] [some 5, some 3] = gives [some 5, none] ∧ run Bridge.rat true [post 11, quote 21 11] [some 3, some 5] = gives [none, some 5] ∧
    run Bridge.rat true [quote 21 99, quote 22 99] [some 5, some 3] = gives [some 5, none] ∧
    run Bridge.rat true [shows 31 [701], shows 32 [702, 701]] [some 5, some 3] = gives [some 5, none] ∧
    run Bridge.rat true [post 11, shows 32 [701] [] [11]] [some 5, some 3] = gives [some 5, none] ∧
    run Bridge.rat true [shows 31 [701] ["d1"], shows 32 [702] ["d2", "d1"]] [some 5, some 3] = gives [some 5, none] :=
  ⟨Examples.repost_of.1, Examples.repost_of.2, Examples.quote_of.1, Examples.quote_of.2, Examples.quotes_of_absent, Examples.shared_media, Examples.source_of_media, Examples.shared_digest.1⟩

/-- **No repeats.** In order: nothing in common; a media id with the number of a post id; the same digest with the second switch off; and zeros and empty strings in both posts. -/
theorem different :
    run Bridge.rat true [post 11, repost 12 13, quote 21 14, shows 31 [701] ["d1"] [15]] [some 5, some 3, some 4, some 2] = gives [some 5, some 3, some 4, some 2] ∧
    run Bridge.rat true [post 701, shows 32 [701]] [some 5, some 3] = gives [some 5, some 3] ∧
    run Bridge.rat false [shows 31 [701] ["d1"], shows 32 [702] ["d2", "d1"]] [some 5, some 3] = gives [some 5, some 3] ∧
    run Bridge.rat true [shows 31 [0] [""] [0], shows 32 [0] [""] [0]] [some 5, some 3] = gives [some 5, some 3] :=
  ⟨Examples.all_different, Examples.two_kinds, Examples.shared_digest.2, Examples.zero_is_no_key⟩

/-- **The order decides.** Post 32 shares one media id with post 31 and another with post 33. Below post 31 it loses its score, its keys do not count, and post 33 stays. On top it clears both. Then
two ties, where the smaller index stays whatever the ids are, and two scores below zero. -/
theorem order_matters :
    run Bridge.rat true [shows 31 [701], shows 32 [701, 702], shows 33 [702]] [some 9, some 5, some 3] = gives [some 9, none, some 3] ∧
    run Bridge.rat true [shows 31 [701], shows 32 [701, 702], shows 33 [702]] [some 5, some 9, some 3] = gives [none, some 9, none] ∧
    run Bridge.rat true [shows 31 [701], shows 32 [701]] [some 5, some 5] = gives [some 5, none] ∧
    run Bridge.rat true [shows 32 [701], shows 31 [701]] [some 5, some 5] = gives [some 5, none] ∧
    run Bridge.rat true [shows 31 [701], shows 32 [701]] [some (-2), some (-1)] = gives [none, some (-1)] :=
  ⟨Examples.chain, Examples.chain_turned, Examples.tie.1, Examples.tie.2, Examples.below_zero⟩

open Examples (bits nan inf) in
/-- **NaN, infinity and the two zeros**, on `f64`, for posts with the same media id. NaN, infinity and a missing score stay and clear nothing. `0.0` is above `-0.0`, so that is no tie. -/
theorem special_values (pow : Float → Float → Float) :
    (run (f64 pow) true [shows 31 [701], shows 32 [701], shows 33 [701], shows 34 [701], shows 35 [701]] [some nan, some inf, none, some 1.0, some 2.0] =
        gives (cleared true [shows 31 [701], shows 32 [701], shows 33 [701], shows 34 [701], shows 35 [701]] [some nan, some inf, none, some 1.0, some 2.0]) ∧
      bits (cleared true [shows 31 [701], shows 32 [701], shows 33 [701], shows 34 [701], shows 35 [701]] [some nan, some inf, none, some 1.0, some 2.0]) =
        bits [some nan, some inf, none, none, some 2.0]) ∧
    run (f64 pow) true [shows 31 [701], shows 32 [701]] [some (-0.0), some 0.0] = gives (cleared true [shows 31 [701], shows 32 [701]] [some (-0.0), some 0.0]) ∧
      bits (cleared true [shows 31 [701], shows 32 [701]] [some (-0.0), some 0.0]) = bits [none, some 0.0] := ⟨Examples.not_finite pow, Examples.two_zeros pow⟩

/-- **As many scores as posts?** A second finite score for one post stops the function. A missing one does not. With one score for two posts the second post is not looked at. -/
theorem other_lengths :
    run Bridge.rat true [post 11] [some 5, some 3] = .panic ∧ run Bridge.rat true [post 11] [some 5, none] = gives [some 5, none] ∧
    run Bridge.rat true [post 11, repost 12 11] [some 5] = gives [some 5] := ⟨Examples.no_post.1, Examples.no_post.2, Examples.no_score⟩

end RankContentDedup
