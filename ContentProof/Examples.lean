import ContentProof.Runs

/-!
Small requests. The kernel computes the rule for each, and `Runs.lean` says that the text does the same.

The ids of the posts of one request are different. The numbers are made up. Unless a line says something else, the scores are exact fractions.
-/
namespace ContentProof.Examples
open Bridge
open Bridge.Machine (f64 totals_float totals_rat)
open ForYou.Scoring (Arith RankCand Payload)
open ReplyPathProof (slotsV)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## 1. A message for each list of posts -/

section
variable {α : Type} [Arith α]
def payloadV (p : Payload α) : Val α := .struct "CandidatePayload" [("quoted_tweet_id", u64 p.quoted_tweet_id),
  ("content_media_source_post_ids", .list (p.source_post_ids.map u64)), ("content_media_ids", .list (p.media_ids.map u64)), ("content_media_md5s", .list (p.md5s.map .str))]
/-- The bytes: whether they are empty, and what `decode` returns. -/
def bytesV : Option (Payload α) → Val α
  | none => .ctor "Bytes" [.bool true, .ctor "Err" [.str "empty"]]
  | some p => .ctor "Bytes" [.bool false, .ctor "Ok" [payloadV p]]
def postV (c : RankCand α) : Val α := .struct "RankCandidate" [("tweet_id", u64 c.tweet_id), ("retweeted_tweet_id", u64 c.retweeted_tweet_id), ("experiment_payload", bytesV c.payload)]
def messageV (cs : List (RankCand α)) : Val α := .struct "RankRequest" [("candidates", .list (cs.map postV))]

theorem bytes_hold : ∀ p : Option (Payload α), Decodes (bytesV p) p
  | none => .empty _ _
  | some p => .message _ _ _ p ⟨rfl, rfl, rfl, rfl⟩
theorem post_holds (c : RankCand α) : Post (postV c) c := .mk _ _ c (bytesV c.payload) rfl (.inl rfl) rfl (bytes_hold c.payload)
/-- **Every list of posts has a message**, so the condition `Message` can be met. -/
theorem message_holds (cs : List (RankCand α)) : Message (messageV cs) cs := by
  have h := posts_map postV id cs fun c _ => post_holds c
  rw [List.map_id] at h
  exact .mk _ _ _ _ rfl h

/-- The two switches. -/
def switches (md5 : Bool) : List (String × Val α) := [("ContentDedupEnabled", .bool true), ("ContentDedupUseMd5", .bool md5)]
/-- The text on these posts and scores, with dedup on. -/
def run (fm : FloatModel α) (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) := applyFn fm [messageV cs, .some (.struct "Params" (switches md5)), slotsV l]
/-- What it hands back: `()`, and the new scores in the place of the old. -/
def gives (l : List (Option α)) : ScoringInputs.Ans (Val α × List (Option (Val α))) := .ok (.unit, [none, none, some (slotsV l)])

theorem run_is {fm : FloatModel α} (F : fm.finite = Arith.fin) (T : Machine.Totals fm) (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) (few : l.length < 2 ^ 64)
    (one : l.length ≤ cs.length) : run fm md5 cs l = gives (cleared md5 cs l) :=
  rule_run (switches md5) F T (message_holds cs) md5 l rfl rfl few fun i x h _ => by
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
    omega
end

theorem exact_run (md5 : Bool) (cs : List (RankCand Rat)) (l out : List (Option Rat)) (few : l.length < 2 ^ 64) (one : l.length ≤ cs.length)
    (h : cleared md5 cs l = out) : run rat md5 cs l = gives out := by
  rw [run_is (fm := rat) rfl totals_rat md5 cs l few one, h]

section
variable {α : Type}
def post (id : Nat) : RankCand α := { tweet_id := id }
/-- Post `id` repeats post `of`. -/
def repost (id of : Nat) : RankCand α := { tweet_id := id, retweeted_tweet_id := of }
def quote (id of : Nat) : RankCand α := { tweet_id := id, payload := some { quoted_tweet_id := of } }
/-- A post with media: their ids, their digests, and the posts that they are from. -/
def shows (id : Nat) (media : List Nat) (md5s : List String := []) (sources : List Nat := []) : RankCand α :=
  { tweet_id := id, payload := some { media_ids := media, md5s := md5s, source_post_ids := sources } }
end

/-! ## 2. Repeats -/

/-- A post and its repost. The one with the higher score stays, in either order. -/
theorem repost_of : run rat true [post 11, repost 12 11] [some 5, some 3] = gives [some 5, none] ∧ run rat true [post 11, repost 12 11] [some 3, some 5] = gives [none, some 5] :=
  ⟨exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel), exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)⟩
/-- A post and a quote of it, in either order. So a post can lose its score to its own quote. -/
theorem quote_of : run rat true [post 11, quote 21 11] [some 5, some 3] = gives [some 5, none] ∧ run rat true [post 11, quote 21 11] [some 3, some 5] = gives [none, some 5] :=
  ⟨exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel), exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)⟩
/-- Two quotes of post 99, which is not in the request. -/
theorem quotes_of_absent : run rat true [quote 21 99, quote 22 99] [some 5, some 3] = gives [some 5, none] := exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)
/-- One media id in common, among others. -/
theorem shared_media : run rat true [shows 31 [701], shows 32 [702, 701]] [some 5, some 3] = gives [some 5, none] := exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)
/-- The media of post 32 are from post 11. -/
theorem source_of_media : run rat true [post 11, shows 32 [701] [] [11]] [some 5, some 3] = gives [some 5, none] := exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)
/-- One digest in common, under different media ids. It counts only with the second switch. -/
theorem shared_digest : run rat true [shows 31 [701] ["d1"], shows 32 [702] ["d2", "d1"]] [some 5, some 3] = gives [some 5, none] ∧
    run rat false [shows 31 [701] ["d1"], shows 32 [702] ["d2", "d1"]] [some 5, some 3] = gives [some 5, some 3] :=
  ⟨exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel), exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)⟩

/-! ## 3. No repeats -/

/-- Nothing in common. -/
theorem all_different : run rat true [post 11, repost 12 13, quote 21 14, shows 31 [701] ["d1"] [15]] [some 5, some 3, some 4, some 2] = gives [some 5, some 3, some 4, some 2] :=
  exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)
/-- A media id is no post id, also if the numbers are the same. -/
theorem two_kinds : run rat true [post 701, shows 32 [701]] [some 5, some 3] = gives [some 5, some 3] := exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)
/-- Zero and the empty string are in both posts, and are no keys. -/
theorem zero_is_no_key : run rat true [shows 31 [0] [""] [0], shows 32 [0] [""] [0]] [some 5, some 3] = gives [some 5, some 3] :=
  exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)

/-! ## 4. The order -/

/-- **A post without its score blocks no other.** The second shares a media id with the first and another with the third. The third stays, because the keys of the second do not count. -/
theorem chain : run rat true [shows 31 [701], shows 32 [701, 702], shows 33 [702]] [some 9, some 5, some 3] = gives [some 9, none, some 3] :=
  exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)
/-- The same posts, with the second one on top: now both others lose. -/
theorem chain_turned : run rat true [shows 31 [701], shows 32 [701, 702], shows 33 [702]] [some 5, some 9, some 3] = gives [none, some 9, none] :=
  exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)
/-- On a tie the smaller index stays, whatever the ids are. -/
theorem tie : run rat true [shows 31 [701], shows 32 [701]] [some 5, some 5] = gives [some 5, none] ∧ run rat true [shows 32 [701], shows 31 [701]] [some 5, some 5] = gives [some 5, none] :=
  ⟨exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel), exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)⟩
/-- Scores below zero take part. -/
theorem below_zero : run rat true [shows 31 [701], shows 32 [701]] [some (-2), some (-1)] = gives [none, some (-1)] := exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)

/-! ## 5. Special values, on `f64` -/

section
variable (pow : Float → Float → Float)
def nan : Float := 0.0 / 0.0
def inf : Float := 1.0 / 0.0
def bits (l : List (Option Float)) : List (Option UInt64) := l.map (·.map Float.toBits)

/-- Five posts with the same media id. NaN, infinity and a missing score stay as they are and add no key. Of the two finite scores the higher one stays. -/
theorem not_finite : run (f64 pow) true [shows 31 [701], shows 32 [701], shows 33 [701], shows 34 [701], shows 35 [701]] [some nan, some inf, none, some 1.0, some 2.0] =
      gives (cleared true [shows 31 [701], shows 32 [701], shows 33 [701], shows 34 [701], shows 35 [701]] [some nan, some inf, none, some 1.0, some 2.0]) ∧
    bits (cleared true [shows 31 [701], shows 32 [701], shows 33 [701], shows 34 [701], shows 35 [701]] [some nan, some inf, none, some 1.0, some 2.0]) =
      bits [some nan, some inf, none, none, some 2.0] :=
  ⟨run_is rfl (totals_float pow) _ _ _ (by decide) (by decide), by decide +kernel⟩
/-- `total_cmp` puts `0.0` above `-0.0`, so this is no tie, and the larger index stays. -/
theorem two_zeros : run (f64 pow) true [shows 31 [701], shows 32 [701]] [some (-0.0), some 0.0] = gives (cleared true [shows 31 [701], shows 32 [701]] [some (-0.0), some 0.0]) ∧
    bits (cleared true [shows 31 [701], shows 32 [701]] [some (-0.0), some 0.0]) = bits [none, some 0.0] :=
  ⟨run_is rfl (totals_float pow) _ _ _ (by decide) (by decide), by decide +kernel⟩
end

/-! ## 6. Lists of another length -/

/-- More scores than posts: a finite one without a post stops the function. A missing one does not. -/
theorem no_post : run rat true [post 11] [some 5, some 3] = .panic ∧ run rat true [post 11] [some 5, none] = gives [some 5, none] := by
  constructor
  · exact range_run (fm := rat) (switches true) rfl totals_rat (message_holds [post 11]) true [some 5, some 3] rfl rfl (by decide) (i := 1) (x := 3) rfl rfl (by decide)
  · have h : cleared true [post 11] [some (5 : Rat), none] = [some 5, none] := by decide +kernel
    have r := rule_run (fm := rat) (switches true) rfl totals_rat (message_holds [post 11]) true [some (5 : Rat), none] rfl rfl (by decide) (by
      intro i x e _
      match i, e with
      | 0, _ => decide
      | 1, e => simp at e
      | i + 2, e => simp at e)
    rw [h] at r
    exact r
/-- Fewer scores than posts: the last posts are not looked at. -/
theorem no_score : run rat true [post 11, repost 12 11] [some 5] = gives [some 5] := exact_run _ _ _ _ (by decide) (by decide) (by decide +kernel)

/-! ## 7. The release -/

/-- Both switches are on in the parameters that `params.rs` declares, if there is a config at all. -/
theorem released {α : Type} (fm : FloatModel α) : assoc "ContentDedupEnabled" (featureTable fm Src.vmParams) = some (.bool true) ∧
    assoc "ContentDedupUseMd5" (featureTable fm Src.vmParams) = some (.bool true) := ⟨rfl, rfl⟩

end ContentProof.Examples
