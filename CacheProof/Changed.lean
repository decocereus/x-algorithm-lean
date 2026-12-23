import CacheProof.Edited
import CacheProof.Example

/-!
The bodies on a few posts, for the published texts and for those of `CacheProof.Edited`. The theorems of `CacheProof.Write` and `CacheProof.Read` are about
the published texts only: each change here gives another result.
-/
namespace CacheProof.Changed
open CacheProof.Example (Item view)
open Bridge (Rs)

def post (id : Nat) (author : UInt64) (score : Option Int) (only : Bool := false) : Item := { post := { tweet := .ofNat id, author }, score := score.map .fin, only }
def ids : Val Item → List Nat
  | .list vs => vs.filterMap fun | .cand i => some i.post.tweet.toNat | _ => none
  | _ => []

/-! ## What is stored -/

def picked : List Item := [post 1 10 (some 5), post 2 11 (some 0), post 3 11 (some 7) true]
def others : List Item := [post 4 11 (some 9), post 5 11 none, post 6 11 (some 1), post 7 11 (some (-3))]

/-- Services on which everything works. -/
def out (gives : Bytes := []) : Outside Item := { CacheProof.Example.outside [] with key := fun _ => "k", reads := fun _ _ => .gave gives }

/-- The ids that `get_candidates_to_cache` keeps, with a limit of `cap`. -/
def stored (f : Rs) (cap : Nat := 2) : Option (List Nat) := match run (world view out) f [({ cap } : Asked).val, cands picked, cands others] with | .gave v _ => some (ids v) | _ => none

/-- **The published text**: 4 has the highest score and was not selected, then 1. 6 is over the limit of 2. 3 is only for the carousel and has its own limit. 2 has
the score 0, 7 a negative one and 5 none. -/
theorem published : stored Src.toCache = some [4, 1, 3] := by decide +kernel

theorem other_choice : stored Edited.pickedOnly = some [1, 3] ∧ stored Edited.lowest = some [6, 1, 3] ∧ stored Edited.oneLimit = some [4, 1] := by decide +kernel

/-- With room for all, 2 with the score 0 and 7 with a negative one are still left out. If any score counted, they would be stored. -/
theorem zero_matters : stored Src.toCache 750 = some [4, 1, 6, 3] ∧ stored Edited.anyScore 750 = some [4, 1, 6, 2, 7, 3] := by decide +kernel

/-- The time that Redis is asked to keep an entry, in seconds. -/
def seconds (f : Rs) : List Int := (run (world view out) f [self, input {} picked others]).sent.filterMap fun | .set _ _ t => some t | _ => none

theorem other_time : seconds Src.write = [180] ∧ seconds Edited.lateWrite = [3600] := by decide +kernel

/-! ## What is read -/

def flag : Val Item → Option Bool
  | .struct _ fs => match lookup "has_cached_posts" fs with
    | some (.bool b) => some b
    | _ => none
  | _ => none
def scores : Val Item → List Bool
  | .struct _ fs => match lookup "cached_posts" fs with
    | some (.list vs) => vs.filterMap fun | .cand i => some i.score.isSome | _ => none
    | _ => []
  | _ => []

/-- `n` posts that count and one for the carousel, as they are in Redis. The bytes of this example do not have the scores, so `decode` gives one to each. -/
def entry (n : Nat) : List Item := (List.range n).map (fun i => post (i + 1) 11 (some 1)) ++ [post 1000 11 (some 1) true]
def reader (n : Nat) : Outside Item := { out [1] with decode := fun _ => .ok (entry n) }
def answer (f : Rs) (n : Nat) (rescore : Bool := false) : Val Item := match run (world view (reader n)) f [self, ({ rescore } : Asked).val] with | .gave (.ok v) _ => v | _ => .unit

set_option maxRecDepth 100000 in
/-- **499 posts and one for the carousel are not enough.** The edited text takes them. -/
theorem other_count : flag (answer Src.read 499) = some false ∧ flag (answer Src.read 500) = some true ∧ flag (answer Edited.carouselToo 499) = some true := by decide +kernel

theorem other_score : scores (answer Src.read 1) = [true, true] ∧ scores (answer Src.read 1 true) = [false, false] ∧
    scores (answer Edited.clearsOthers 1) = [false, false] ∧ scores (answer Edited.clearsOthers 1 true) = [true, true] := by decide +kernel

/-! ## What is marked -/

/-- Viewer 5 follows 10. The posts are of 10, of 11 and of 5. -/
def marks (fetch apply : Rs) : Option (List (Option Bool)) :=
  let cs := [post 1 10 none, post 2 11 none, post 3 5 none]
  match run (world view out) fetch [self, ({ user := 5, followed := [10] } : Asked).val, cands cs] with
  | .gave (.ok v) _ => match left (world view out) apply [self, ({} : Asked).val, cands cs, v] "candidates" with
    | some (.list vs) => some (vs.map fun | .cand i => i.net | _ => none)
    | _ => none
  | _ => none

theorem other_mark : marks Src.mark Src.put = some [some true, some false, some true] ∧ marks Edited.ownOnly Src.put = some [some false, some false, some true] ∧
    marks Src.mark Edited.othersMarked = some [some false, some true, some false] := by decide +kernel

end CacheProof.Changed
