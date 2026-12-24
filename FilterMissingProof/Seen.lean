import FilterMissingProof.SourceSeen
import FilterMissingProof.Common

/-!
# `PreviouslySeenPostsFilter`

The filter removes a post if one of its related IDs was seen: by the viewer, in a Bloom filter of the viewer, or in one of the viewer's other accounts. The last check has an
exemption for posts in the network.

**Missing data.** `related` leaves out a missing repost or parent ID, so nothing is looked up for it. A missing `in_network` is not `Some(true)`, so the post gets no exemption.

`BloomFilter` comes from a crate that is not published here. `from_parts` keeps its three arguments, and `may_contain` is any function `hit` that writes nothing.
-/
namespace FilterMissing
open Bridge
variable {F : Type}

/-- `ImpressionBloomFilterEntry`, as far as the filter reads it. -/
structure Bloom (F : Type) where
  cap : Val F
  rate : Val F
  bits : Val F
def Bloom.enc (e : Bloom F) : Val F := .struct "ImpressionBloomFilterEntry" [("size_cap", e.cap), ("false_positive_rate", e.rate), ("bloom_filter", e.bits)]
/-- What `BloomFilter::from_parts` makes of it. -/
def Bloom.made (e : Bloom F) : Val F := .struct "BloomFilter" [("size_cap", e.cap), ("false_positive_rate", e.rate), ("bits", e.bits)]

def fromParts : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val a, .val b, .val c] => .ok (.struct "BloomFilter" [("size_cap", a), ("false_positive_rate", b), ("bits", c)]) s
  | _ => .stuck "from_parts"
def mayContain (hit : Val F → Nat → Bool) : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val v, .val (.int .u64 n)] => .ok (.bool (hit v n.toNat)) s
  | _ => .stuck "may_contain"
theorem mayContain_eq (hit : Val F → Nat → Bool) (v : Val F) (n : Nat) (s : Env F) : mayContain hit [.val v, .val (u64 n)] s = .ok (.bool (hit v n)) s := by
  simp [mayContain, u64]

def bloomFn (fm : FloatModel F) := callFn { fm, fns := [("BloomFilter::from_parts", fromParts)] } "Self" Src.bloomFilters
theorem bloom_eq (fm : FloatModel F) (es : List (Bloom F)) (s : Env F) :
    bloomFn fm [.val (.list (es.map Bloom.enc))] s = .ok (.list (es.map Bloom.made)) s := by
  simp [bloomFn, rust, Src.bloomFilters]
  rw [mapF_eq _ Bloom.enc id Bloom.made]
  · simp [rust]
  · intro e _
    simp [rust, Bloom.enc, Bloom.made, fromParts]

/-- The post is exempt from the check of the other accounts. -/
def exemptSpec (ex : String) (c : Cand F) : Bool := c.in_network == .some true && (ex == "all" || (ex == "original_posts" && c.retweeted_tweet_id.isNone))
def exemptFn (fm : FloatModel F) := callFn { fm } "Self" Src.exemptFromCrossAccount
theorem exempt_eq (fm : FloatModel F) (ex : String) (c : Cand F) (s : Env F) :
    exemptFn fm [.val c.enc, .val (.str ex)] s = .ok (.bool (exemptSpec ex c)) s := by
  by_cases h : ex = "all"
  · subst h
    simp [exemptFn, rust, Src.exemptFromCrossAccount, exemptSpec] <;> grind
  · by_cases h' : ex = "original_posts"
    · subst h'
      simp [exemptFn, rust, Src.exemptFromCrossAccount, exemptSpec] <;> grind
    · simp [exemptFn, rust, Src.exemptFromCrossAccount, exemptSpec, h, h'] <;> grind

/-- The post is kept. -/
def unseen (hit : Val F → Nat → Bool) (seen : List Nat) (own cross : List (Bloom F)) (ex : String) (c : Cand F) : Bool :=
  !(related c).any fun n => seen.contains n || own.any (fun e => hit e.made n) || (!exemptSpec ex c && cross.any fun e => hit e.made n)

def seenCtx (fm : FloatModel F) (hit : Val F → Nat → Bool) : Ctx F :=
  { pctx fm [("related_post_ids_iter", relatedFn fm), ("bloom_filters", bloomFn fm), ("exempt_from_cross_account", exemptFn fm)] with
    meths := [("may_contain", false, mayContain hit)] }

/-- **`PreviouslySeenPostsFilter::filter`**, for all posts, seen IDs, Bloom filters and exemption texts. -/
theorem previouslySeen_source (fm : FloatModel F) (hit : Val F → Nat → Bool) (q : Query F) (cs : List (Cand F)) (seen : List Nat) (own cross : List (Bloom F))
    (ex : String) (h1 : assoc "bloom_filter_entries" q.rest = .some (.list (own.map Bloom.enc)))
    (h2 : assoc "cross_account_bloom_filter_entries" q.rest = .some (.list (cross.map Bloom.enc)))
    (h3 : assoc "seen_ids" q.rest = .some (.list (seen.map u64)))
    (h4 : assoc "CrossAccountSeenInNetworkExemption" q.params = .some (.str ex)) :
    runFilter (seenCtx fm hit) Src.previouslySeenFilter q cs = .some (keeps (unseen hit seen own cross ex) cs) := by
  simp [runFilter, seenCtx, rust, Src.previouslySeenFilter, h1, h2, h3, h4, bloom_eq]
  rw [partition_eq fm cs (unseen hit seen own cross ex)]
  · simp [rust]
  · intro c _
    simp [rust, exempt_eq]
    rw [anyF_eq _ u64 fun n => seen.contains n || own.any (fun e => hit e.made n) || (!exemptSpec ex c && cross.any fun e => hit e.made n)]
    · simp [rust, unseen]
    · intro n _
      have blooms : ∀ (f : Fun F) (es : List (Bloom F)) (s : Env F), (∀ e ∈ es, f [e.made] s = .ok (.bool (hit e.made n)) s) →
          anyF f (es.map Bloom.made) s = .ok (.bool (es.any fun e => hit e.made n)) s := fun f es s h => anyF_eq f Bloom.made _ s es h
      have made : ∀ (s : Env F) (e : Bloom F), rd fm s e.made = .some e.made := fun _ _ => rfl
      by_cases a : n ∈ seen
      · simp [rust, a]
      · simp [rust, a]
        rw [blooms _ own]
        · cases b : own.any fun e => hit e.made n
          · cases d : exemptSpec ex c
            · simp [rust]
              rw [blooms _ cross]
              · simp [rust]
              · intro e _
                simp [rust, made, mayContain_eq]
            · simp [rust]
          · simp [rust]
        · intro e _
          simp [rust, made, mayContain_eq]

/-! ## Missing data -/

/-- **A missing `in_network` gives no exemption.** The other accounts' Bloom filters count for the post, whatever the exemption setting is. -/
theorem no_network_no_exemption (ex : String) (c : Cand F) (h : c.in_network = .none) : exemptSpec ex c = false := by simp [exemptSpec, h]

/-- **A post without repost and parent IDs** is looked up by its own ID only. -/
theorem seen_by_own_id (hit : Val F → Nat → Bool) (seen : List Nat) (own cross : List (Bloom F)) (ex : String) (c : Cand F) (h : c.retweeted_tweet_id = .none)
    (h' : c.in_reply_to_tweet_id = .none) (n : c.in_network = .none) :
    unseen hit seen own cross ex c = !(seen.contains c.tweet_id || own.any (fun e => hit e.made c.tweet_id) || cross.any fun e => hit e.made c.tweet_id) := by
  simp [unseen, related, h, h', no_network_no_exemption ex c n]

end FilterMissing
