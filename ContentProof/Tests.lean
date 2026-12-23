import ContentProof.Parts

/-! The second part of a pass: whether the post is a repeat, and what happens then. -/
namespace ContentProof
open Bridge
open ForYou.Scoring (Arith RankCand Payload)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α]


/-- The three tests of the text. The later ones ask only if the earlier ones did not. -/
def postHit (t : State α) (c : RankCand α) : Bool :=
  (own c != 0 && t.posts.contains (own c)) || (quotedOf c != 0 && t.posts.contains (quotedOf c)) || (list (·.source_post_ids) c).any fun k => k != 0 && t.posts.contains k
def mediaHit (t : State α) (c : RankCand α) : Bool := !postHit t c && (list (·.media_ids) c).any fun k => k != 0 && t.media.contains k
def md5Hit (md5 : Bool) (t : State α) (c : RankCand α) : Bool :=
  !postHit t c && !mediaHit t c && md5 && (list (·.md5s) c).any fun k => k != "" && t.md5s.contains k
def repeated (md5 : Bool) (t : State α) (c : RankCand α) : Bool := postHit t c || mediaHit t c || md5Hit md5 t c

theorem quoted_cases (c : RankCand α) : quotedV c = (u64 (quotedOf c) : Val α) ∨ (quotedOf c = 0 ∧ (quotedV c : Val α) = .int .lit 0) := by
  unfold quotedV quotedOf
  cases c.payload with
  | none => exact .inr ⟨rfl, rfl⟩
  | some p => exact .inl rfl

def test1 : Rs := reduced% headS hits
def test2 : Rs := reduced% headS (dropS 1 hits)
def test3 : Rs := reduced% headS (dropS 2 hits)
theorem hits_parts : hits = .cons test1 (.cons test2 (.cons test3 .nil)) := rfl

/-- The three tests without the ones before. -/
def anyId (seen ks : List Nat) : Bool := ks.any fun k => k != 0 && seen.contains k
def anyMd5 (seen ks : List String) : Bool := ks.any fun k => k != "" && seen.contains k

variable (fm : FloatModel α) (q P : Val α) (md5 : Bool) (o : List (Val α)) (t : State α) (v pv : Val α) (c : RankCand α) (r i : Nat) (X Y : Rs)

theorem post_run : stmts (library fm) (.cons test1 (.cons X Y)) (rowEnv v pv c r i (t.env q P md5 o)) =
    stmts (library fm) (.cons X Y) (("post_hit", .bool (postHit t c)) :: rowEnv v pv c r i (t.env q P md5 o)) := by
  unfold postHit
  have z := quoted_cases c
  simp only [rowEnv]
  generalize own c = w
  generalize list (·.source_post_ids) c = ss
  generalize quotedOf c = z' at z ⊢
  generalize (quotedV c : Val α) = zv at z ⊢
  -- The quoted id is a `u64`, or a literal zero, which is not looked up.
  rcases z with rfl | ⟨rfl, rfl⟩
  · simp [rust, test1, library, State.env, is_zero]
    rw [anyF_eq _ u64 (fun k => k != 0 && t.posts.contains k)]
    · split
      · next h => rw [show (w != 0 && decide (w ∈ t.posts) || z' != 0 && decide (z' ∈ t.posts)) = true by simpa using h]; simp
      · next h => rw [show (w != 0 && decide (w ∈ t.posts) || z' != 0 && decide (z' ∈ t.posts)) = false by simpa using h]; simp
    · intro k _
      by_cases h : k = 0 <;> simp [rust, h, is_zero]
  · simp [rust, test1, library, State.env, is_zero]
    rw [anyF_eq _ u64 (fun k => k != 0 && t.posts.contains k)]
    · split
      · next h => rw [show (w != 0 && decide (w ∈ t.posts)) = true by simpa using h]; simp
      · next h => rw [show (w != 0 && decide (w ∈ t.posts)) = false by simpa using h]; simp
    · intro k _
      by_cases h : k = 0 <;> simp [rust, h, is_zero]

theorem media_run (b : Bool) : stmts (library fm) (.cons test2 (.cons X Y)) (("post_hit", .bool b) :: rowEnv v pv c r i (t.env q P md5 o)) =
    stmts (library fm) (.cons X Y) (("media_hit", .bool (!b && anyId t.media (list (·.media_ids) c))) :: ("post_hit", .bool b) :: rowEnv v pv c r i (t.env q P md5 o)) := by
  simp only [rowEnv]
  generalize list (·.media_ids) c = ms
  cases b <;> simp [rust, test2, library, State.env, is_zero]
  rw [anyF_eq _ u64 (fun k => k != 0 && t.media.contains k)]
  · simp [anyId]
  · intro k _
    by_cases h : k = 0 <;> simp [rust, h, is_zero]

theorem md5_run (b b' : Bool) : stmts (library fm) (.cons test3 (.cons X Y)) (("media_hit", .bool b') :: ("post_hit", .bool b) :: rowEnv v pv c r i (t.env q P md5 o)) =
    stmts (library fm) (.cons X Y) (("md5_hit", .bool (!b && !b' && md5 && anyMd5 t.md5s (list (·.md5s) c))) :: ("media_hit", .bool b') :: ("post_hit", .bool b) ::
      rowEnv v pv c r i (t.env q P md5 o)) := by
  simp only [rowEnv]
  generalize list (·.md5s) c = hs
  cases b <;> cases b' <;> cases md5 <;> simp [rust, test3, library, State.env]
  rw [anyF_eq _ .str (fun k => k != "" && t.md5s.contains k)]
  · simp [anyMd5]
  · intro k _
    by_cases h : k = "" <;> simp [rust, h, isEmpty, str_keys, str_contains]

theorem hits_run : stmts (library fm) (hits.app (.cons X Y)) (rowEnv v pv c r i (t.env q P md5 o)) =
    stmts (library fm) (.cons X Y) (("md5_hit", .bool (md5Hit md5 t c)) :: ("media_hit", .bool (mediaHit t c)) :: ("post_hit", .bool (postHit t c)) ::
      rowEnv v pv c r i (t.env q P md5 o)) := by
  rw [hits_parts]
  simp only [Rs.app]
  rw [post_run, media_run, md5_run]
  rfl

end ContentProof
