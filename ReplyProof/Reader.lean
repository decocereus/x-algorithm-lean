import ReplyProof.Cell
import ReplyProof.Faces
import ReplyProof.Hydrate

/-!
`FollowingRepliedUsersHydrator` as a hydrator of the pipeline, run from its three texts on the cell of its own moment.
-/
namespace ReplyProof
open StageProof (Trace)
open WiringProof
open HydrationProof (Hyd Comp)
variable {Q C : Type}

/-- The fields of a candidate that `hydrate` reads. -/
def seenIn (fs : List (String × Val)) : Seen where
  tweet := match lookup "tweet_id" fs with | some (.int n) => n | _ => 0
  author := match lookup "author_id" fs with | some (.int n) => n | _ => 0
  replyTo := match lookup "in_reply_to_tweet_id" fs with | some (.some (.int n)) => some n | _ => none

/-- `following_replied_user_ids` of a candidate. -/
def shownIn (fs : List (String × Val)) : List Int := match lookup "following_replied_user_ids" fs with
  | some (.list vs) => (asInts vs).getD []
  | _ => []

namespace Pair
variable (P : Pair Q C)

def seen (c : C) : Seen := seenIn (P.fields c)
/-- The faces that a candidate carries. -/
def shown (c : C) : List Int := shownIn (P.fields c)

/-- The answer of `hydrate` for one candidate, as a value of the pipeline. -/
def hydrated (ids : List Int) : C := P.read (.struct "PostCandidate" [("following_replied_user_ids", ints ids)])

/-- Candidates and values agree. Only values that the two texts make are asked for, with ids that are `u64`. So a record
with typed fields qualifies, as `PostCandidate` is one (`ReplyProof.Example.faithful`). `update` is the text of `update`, for
a hydrated value that has the field, as every one has in Rust. -/
structure Faithful : Prop where
  /-- The candidate that `source` makes of a post has the id, author and parent that the text gives it. -/
  made : ∀ q p, P.seen (P.read (candidateV q p)) = seenOf p
  /-- What `hydrate` makes has the list that the text gives it. -/
  hydrated : ∀ ids, (∀ x ∈ ids, IsU64 x) → lookup "following_replied_user_ids" (P.fields (P.hydrated ids)) = some (ints ids)
  /-- The cell is a `Vec<InNetworkReply>`, whatever is in it at the start. -/
  held : ∀ q rs, P.start q = some rs → ∀ r ∈ rs, IsU64 r.author
  update : ∀ c d v, lookup "following_replied_user_ids" (P.fields d) = some v →
    updated {} HydrationProof.Published.followingRepliedUsersUpdate .unit (.struct "PostCandidate" (P.fields c)) (.struct "PostCandidate" (P.fields d)) =
      some (.struct "PostCandidate" (P.fields (P.update c d)))
  /-- Parameters fit in an `i64`. -/
  small : ∀ q, P.min q < two64 ∧ P.max q < two64

/-- One answer of `hydrate` for the pipeline. The text of an error is not kept. -/
def answer : Val → Except String C
  | .ok v => .ok (P.read v)
  | _ => .error "Err"

/-- A run of the text of `hydrate`. -/
def hydrates (cell : Option Val) (q : Q) (cs : List C) : Done :=
  run (hydrating (P.min q) (P.max q)) Src.hydrate [.unit, (P.asked q).val, .list (cs.map fun c => (P.seen c).val)] cell

/-- **The hydrator after the calls `past`.** Its `enable`, `hydrate` and `update` run their texts. `hydrate` finds in the
cell what `past` left there. -/
def reader (past : Trace Q C Built) : Hyd Q C where
  enable q := match run (gate (P.switch q)) Activation.Src.FollowingRepliedUsersHydrator [.unit, (P.asked q).val] none with
    | .gave (.bool b) _ => b
    | _ => false
  hydrate q cs := match P.hydrates (P.cell [] (cellV (P.start q)) past) q cs with
    | .gave (.list vs) _ => some (vs.map P.answer)
    | _ => none
  update := P.update

/-- The viewer has at least 1000 followers and the switch is on. -/
def reads (q : Q) : Bool := (P.asked q).followers.any (fun n => decide (1000 ≤ n)) && P.switch q

theorem reader_on (past : Trace Q C Built) (q : Q) : (P.reader past).enable q = P.reads q := by
  show (match run (gate (P.switch q)) Activation.Src.FollowingRepliedUsersHydrator [.unit, (P.asked q).val] none with
    | .gave (.bool b) _ => b | _ => false) = _
  rw [reader_gate]
  rfl

/-- What the texts give for these candidates when the cell holds `rs`. -/
def expected (rs : List Reply) (q : Q) (cs : List C) : List (List Int) :=
  faces (Max.max (P.min q) 0) (Max.max (P.max q) 0) (P.asked q).excluded rs 0 (cs.map P.seen)

theorem expected_length (rs : List Reply) (q : Q) (cs : List C) : (P.expected rs q cs).length = cs.length := by
  rw [expected, faces_length, List.length_map]

variable {P} (f : P.Faithful)
include f

theorem reader_hydrates {past : Trace Q C Built} {q : Q} {c : Option (List Reply)} (e : P.cell [] (cellV (P.start q)) past = cellV c) (cs : List C) :
    (P.reader past).hydrate q cs = some ((P.expected (c.getD []) q cs).map fun ids => .ok (P.hydrated ids)) := by
  show (match P.hydrates (P.cell [] (cellV (P.start q)) past) q cs with | .gave (.list vs) _ => some (vs.map P.answer) | _ => none) = _
  have map : (cs.map fun c => (P.seen c).val) = (cs.map P.seen).map Seen.val := by rw [List.map_map]; rfl
  rw [e, hydrates, map, hydrate_run _ _ (f.small q).1 (f.small q).2]
  simp only [List.map_map]
  rfl

/-- **`update` moves this one field.** -/
theorem update_fields (c d : C) (v : Val) (h : lookup "following_replied_user_ids" (P.fields d) = some v) :
    P.fields (P.update c d) = withField "following_replied_user_ids" v (P.fields c) := by
  have u := f.update c d v h
  rw [update_run _ _ _ _ _ _ v h] at u
  injection u with u
  injection u with _ u
  exact u.symm

theorem shown_update (c : C) {ids : List Int} (u : ∀ x ∈ ids, IsU64 x) : P.shown (P.update c (P.hydrated ids)) = ids := by
  unfold shown
  rw [update_fields f _ _ (ints ids) (f.hydrated _ u)]
  unfold shownIn
  rw [lookup_withField, ite_eq_left rfl]
  simp only [ints, as_ints, Option.getD_some]

theorem seen_update (c : C) {ids : List Int} (u : ∀ x ∈ ids, IsU64 x) : P.seen (P.update c (P.hydrated ids)) = P.seen c := by
  unfold seen
  rw [update_fields f _ _ (ints ids) (f.hydrated _ u)]
  unfold seenIn
  simp only [lookup_withField, String.reduceEq, ite_false]

/-- **What the hydrator makes of a list.** `cs` is what the stage began with and `acc` what the hydrators before this one
made of it. At each position the faces are those that the text gives for `cs`. -/
theorem reader_applies {past : Trace Q C Built} {q : Q} {c : Option (List Reply)} (e : P.cell [] (cellV (P.start q)) past = cellV c) (cs acc : List C)
    (u : ∀ r ∈ c.getD [], IsU64 r.author) (l : acc.length = cs.length) :
    let made := (P.reader past).comp.toDelivery.apply q acc ((P.reader past).comp.toDelivery.fetch q cs)
    made.map P.shown = P.expected (c.getD []) q cs ∧ made.map P.seen = acc.map P.seen := by
  intro made
  have h := reader_hydrates f e cs
  obtain ⟨o, ho⟩ : ∃ o, (P.reader past).comp.fetch q cs = some o := by
    show ∃ o, (P.reader past).out q cs = some o
    unfold Hyd.out
    rw [h]
    exact ⟨_, rfl⟩
  have t : made = (P.reader past).comp.apply q acc o := by
    simp only [made, HydrationProof.Comp.toDelivery, ho]
  have n := P.expected_length (c.getD []) q cs
  have at_ : ∀ i (hi : i < cs.length), made[i]? = some (P.update acc[i] (P.hydrated (P.expected (c.getD []) q cs)[i])) := fun i hi => by
    rw [t, Hydration.one_apply _ q cs acc o ho l i, List.getElem?_eq_getElem (l ▸ hi), Option.map_some]
    simp only [Hydration.slot, h, List.length_map, n, ite_true, List.getElem?_map, List.getElem?_eq_getElem (n ▸ hi), Option.map_some]
    rfl
  have m : made.length = cs.length := by rw [t, (P.reader past).comp.len, l]
  have us : ∀ i (hi : i < cs.length), ∀ x ∈ (P.expected (c.getD []) q cs)[i], IsU64 x := fun i hi => faces_are u (List.getElem_mem _)
  constructor <;> refine List.ext_getElem? fun i => ?_ <;> rw [List.getElem?_map] <;> by_cases hi : i < cs.length
  · rw [at_ i hi, Option.map_some, shown_update f _ (us i hi), List.getElem?_eq_getElem (n ▸ hi)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
  · rw [at_ i hi, Option.map_some, seen_update f _ (us i hi), List.getElem?_map, List.getElem?_eq_getElem (l ▸ hi)]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_map, List.getElem?_eq_none (by omega)]

end Pair
end ReplyProof
