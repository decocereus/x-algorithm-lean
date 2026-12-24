import AttachProof.Examples
import LateSelectionProof.Examples
import OuterCompositionProof.Example

/-!
What a full post and an `Entry.Candidate` both have.

A full post is a value of `Bridge` with every field. A live post is an `Entry.Candidate`. `Note` has seven fields that both have. `look` reads them from the value, and `noteOf` from the candidate. Nothing
leads back from a note to the full post.
-/
namespace PhoenixWitnessProof
open Bridge (fieldV)
open LateSelectionProof.Examples (V)
open OuterComposition.Example (U Z)
open ForYou

/-- Seven fields of a post. `score` is the `f64` as bits. -/
structure Note where
  id : Nat
  author : Nat
  repost : Option Nat
  reply : Option Nat
  score : Option Nat
  network : Option Bool
  ancestors : List Nat
  deriving DecidableEq, Repr

/-- A field that is an integer. -/
def numberIn (f : String) (v : V) : Nat := match fieldV f v with
  | some (.int _ n) => n.toNat
  | _ => 0

/-- A field that is an `Option` of an integer. -/
def maybeIn (f : String) (v : V) : Option Nat := match fieldV f v with
  | some (.some (.int _ n)) => some n.toNat
  | _ => none

/-- **The note of a full post.** -/
def look (v : V) : Note where
  id := numberIn "tweet_id" v
  author := numberIn "author_id" v
  repost := maybeIn "retweeted_tweet_id" v
  reply := maybeIn "in_reply_to_tweet_id" v
  score := (AttachProof.Examples.float (fieldV "score" v)).map UInt64.toNat
  network := match fieldV "in_network" v with
    | some (.some (.bool b)) => some b
    | _ => none
  ancestors := match fieldV "ancestors" v with
    | some (.list vs) => vs.filterMap fun
      | .int _ n => some n.toNat
      | _ => none
    | _ => []

/-- **The note of a live post**, read as the server reads it. -/
def noteOf (x : Z) : Note :=
  let c := U.reads.candidate x
  { id := c.tweetId, author := c.authorId, repost := c.retweetedTweetId, reply := c.inReplyToTweetId, score := c.score, network := c.inNetwork, ancestors := c.ancestors }

/-- A live post with this note. **The verdict on brand safety is supplied.** The ads blender of For You reads it, and Phoenix does not write it here. -/
def Note.post (n : Note) : Z := .candidate
  { tweetId := n.id, authorId := n.author, retweetedTweetId := n.repost, inReplyToTweetId := n.reply, score := n.score, inNetwork := n.network, ancestors := n.ancestors, brandSafetyVerdict := some 1 }

theorem note_post (n : Note) : noteOf n.post = n := rfl

theorem notes_posts (ns : List Note) : (ns.map Note.post).map noteOf = ns := by
  rw [List.map_map]
  exact (List.map_congr_left fun n _ => note_post n).trans (List.map_id' ns)

/-! ## Taking posts by their notes -/

/-- The posts of `cs` with these notes, in the order of the notes. Of two posts with one note it takes the first. -/
def pick : List Note → List Z → List Z
  | [], _ => []
  | n :: want, cs => (cs.find? fun x => decide (noteOf x = n)).toList ++ pick want cs

theorem pick_notes {want : List Note} {cs : List Z} (all : ∀ n ∈ want, n ∈ cs.map noteOf) : (pick want cs).map noteOf = want := by
  induction want with
  | nil => rfl
  | cons n want ih =>
    have rest := ih fun m i => all m (List.mem_cons_of_mem _ i)
    show ((cs.find? fun x => decide (noteOf x = n)).toList ++ pick want cs).map noteOf = n :: want
    obtain ⟨x, mx, e⟩ := List.mem_map.mp (all n (List.mem_cons_self ..))
    cases found : cs.find? fun x => decide (noteOf x = n) with
    | none => exact absurd (decide_eq_true e) (List.find?_eq_none.mp found x mx)
    | some y =>
      have same : noteOf y = n := of_decide_eq_true (List.find?_some (p := fun x => decide (noteOf x = n)) found)
      show noteOf y :: (pick want cs).map noteOf = n :: want
      rw [same, rest]

/-- It makes no post. -/
theorem pick_mem {want : List Note} {cs : List Z} {x : Z} (m : x ∈ pick want cs) : x ∈ cs := by
  induction want with
  | nil => exact absurd (show x ∈ ([] : List Z) from m) List.not_mem_nil
  | cons n want ih =>
    have m : x ∈ (cs.find? fun x => decide (noteOf x = n)).toList ++ pick want cs := m
    rcases List.mem_append.mp m with m | m
    · cases found : cs.find? fun x => decide (noteOf x = n) with
      | none =>
        rw [found] at m
        exact absurd (show x ∈ ([] : List Z) from m) List.not_mem_nil
      | some y =>
        rw [found] at m
        have e : x = y := List.mem_singleton.mp (show x ∈ [y] from m)
        rw [e]
        exact List.mem_of_find?_eq_some found
    · exact ih m

/-! ## Writing a score -/

def Note.rescore (n d : Note) : Note := { n with score := d.score }
/-- `update` of a live scorer. It writes the score and no other field of the note. -/
def rescore (x d : Z) : Z := ((noteOf x).rescore (noteOf d)).post

theorem rescored (xs : List Z) (ds : List Note) :
    (Delivery.updateAll rescore xs (ds.map fun d => some d.post)).map noteOf = Delivery.updateAll Note.rescore (xs.map noteOf) (ds.map some) := by
  induction xs generalizing ds with
  | nil => cases ds <;> rfl
  | cons x xs ih => cases ds with
    | nil => rfl
    | cons d ds => exact congrArg (List.cons ((noteOf x).rescore d)) (ih ds)

end PhoenixWitnessProof
