import SlotProof.Changed

/-!
Pages for the examples. They are apart from the runs, so that `Example` and `Spoiled` can compile at the same time.
-/
namespace SlotProof.Example
open BlenderProof BlenderProof.Example Small SlotProof.Changed

/-- Twelve ads that wish for the places after posts 1, 4, 7 and so on. -/
def twelve : List I := (List.range 12).map fun i : Nat => ad (100+i) (1+3*i)
/-- Nine ads, each with three posts to the next, and one post at each end. -/
def full : List (String × Int) := posts 1 1 ++ (List.range 8).flatMap (fun i : Nat => ("Ad", (100+i : Int)) :: posts (3*i+2) (3*i+4)) ++ [("Ad", 108), ("Post", 26)]
/-- 36 safe posts by author 7. -/
def bySeven : List I := (List.range 36).map fun i => post (i+1) 1 0 7
/-- An ad that avoids this author. -/
def avoids : I := ad 100 1 "BsrMedium" [7]
/-- Five posts, the last with the verdict `MediumRisk`. The first ad may stand next to such a post, the second may not. -/
def lastMedium : List I := page 5 (fun i => if i = 5 then 3 else 1) ++ [ad 100 1 "BsrHigh", ad 101 4]
end SlotProof.Example
