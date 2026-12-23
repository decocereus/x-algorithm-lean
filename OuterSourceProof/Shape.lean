import OuterSourceProof.Wired

/-!
Which items each source can give, how many, in which order, and when none.

All of it is read off `Model.lean`, so through `source_text` it is about the texts.
-/
namespace OuterSource
open ServerProof (FeedItem Item Query)
open ForYou

/-- The kind of item that a source makes. -/
def Kind.makes : Kind → Piece → Prop
  | .ads, .ad _ | .who, .who _ _ | .prompts, .prompt _ | .push, .push _ | .strato, .frame _ | .direct, .frame _ | .survey, .survey => True
  | _, _ => False

variable {C : Clients} {a : Asked} {l : List Made}

theorem then_gave {α β : Type} {c : Call α} {f : α → Call β} {b : β} (e : c.then f = .gave b) : ∃ x, c = .gave x ∧ f x = .gave b := by
  cases c with
  | gave x => exact ⟨x, rfl, e⟩
  | _ => cases e

/-- **All ads of the answer, in its order**, each at position 0. -/
theorem ads_all (e : ads C a = .gave (.ok l)) : ∃ given, C.ads (adsRequest a) (router a) = .gave (.ok given) ∧ l = given.map fun ad => { piece := .ad ad } := by
  obtain ⟨r, c, e⟩ := then_gave e
  cases r with
  | ok given => injection e with e; injection e with e; exact ⟨given, c, e.symm⟩
  | error => injection e with e; cases e

/-- **At most one module, with one to three users.** They are the first ones of the answer. -/
theorem who_one (e : who C a = .gave (.ok l)) : l = [] ∨ ∃ us rest, l = [{ piece := .who us rest }] ∧ us ≠ [] ∧ us.length ≤ 3 := by
  obtain ⟨r, c, e⟩ := then_gave e
  cases r with
  | error => injection e with e; cases e
  | ok r =>
    obtain ⟨us, rest⟩ := r
    cases us with
    | nil => injection e with e; injection e with e; exact .inl e.symm
    | cons u us => injection e with e; injection e with e; exact .inr ⟨_, rest, e.symm, by simp, by simp; omega⟩

theorem serialized_all {vs : List Val} (e : serialized C vs = .ok l) : l.length = vs.length ∧ ∀ m ∈ l, ∃ b, m = { piece := .prompt b } := by
  induction vs generalizing l with
  | nil => injection e with e; subst e; exact ⟨rfl, fun _ m => by cases m⟩
  | cons v vs ih =>
    unfold serialized at e
    split at e
    · cases e
    · next b _ =>
      split at e
      · next l' e' =>
        injection e with e; subst e
        obtain ⟨n, x⟩ := ih e'
        refine ⟨by simp [n], fun m mm => ?_⟩
        rcases List.mem_cons.1 mm with rfl | mm
        · exact ⟨b, rfl⟩
        · exact x m mm
      · cases e

/-- **One prompt for each injection, or none at all.** -/
theorem prompts_all (e : prompts C a = .gave (.ok l)) : ∃ given, C.injections (promptsRequest a) = .gave (.ok given) ∧ l.length = given.length ∧ ∀ m ∈ l, ∃ b, m = { piece := .prompt b } := by
  obtain ⟨r, c, e⟩ := then_gave e
  cases r with
  | ok given => injection e with e; exact ⟨given, c, serialized_all e⟩
  | error => injection e with e; cases e

theorem all_length {α : Type} {cs : List (Call α)} {as : List α} (e : all cs = .gave as) : as.length = cs.length := by
  induction cs generalizing as with
  | nil => injection e with e; subst e; rfl
  | cons c cs ih =>
    unfold all at e
    split at e <;> first | cases e | skip
    next h => simp [ih h]

theorem frames_few {rs : List Request} {ask : Nat → Request → Call Payload} (e : answered rs ask = .gave (.ok l)) :
    l.length ≤ rs.length ∧ ∀ m ∈ l, ∃ f, m = { piece := .frame f } := by
  obtain ⟨got, c, e⟩ := then_gave e
  have n := all_length c
  rw [List.length_mapIdx] at n
  injection e with e
  have e : l = got.filterMap kept := by
    unfold collected at e
    split at e
    · injection e with e; exact e.symm
    · cases e
    · injection e with e; exact e.symm
  subst e
  refine ⟨n ▸ List.length_filterMap_le _ _, fun m mm => ?_⟩
  obtain ⟨⟨r, p⟩, -, e⟩ := List.mem_filterMap.1 mm
  unfold kept at e
  split at e
  · next p h _ => cases b : p == "" <;> rw [b] at e <;> cases e; exact ⟨_, rfl⟩
  · cases e

/-- **At most eight frames.** -/
theorem frames_eight {via : Frame → Bool} {ask : Nat → Request → Call Payload} (e : answered (requests C via) ask = .gave (.ok l)) : l.length ≤ 8 := by
  have a := (frames_few e).1
  have b : (requests C via).length ≤ 8 := by unfold requests wanted; rw [List.length_map]; exact List.length_take_le ..
  omega

theorem faces_few {viewer post author : Nat} {fs : List Int} (e : faces C viewer post author = .gave fs) : fs.length ≤ 3 := by
  obtain ⟨r, -, e⟩ := then_gave e
  cases r <;> injection e with e <;> subst e
  · exact Nat.zero_le _
  · exact List.length_take_le ..

/-- What the lookup of the pushed post can be. -/
inductive Lookup (C : Clients) (id : Nat) : Reply → Prop
  /-- The post is there. One item has its ID. -/
  | found (m) (c : Core) (fs : List Int) (asked : C.core [id] = .gave m) (there : lookup id m = some (.ok (some c))) (few : fs.length ≤ 3) :
      Lookup C id (.gave (.ok [{ piece := .push ⟨id, c.author, c.replyTo.getD 0, c.conversation.getD 0, fs⟩ }]))
  /-- The service does not know it, or its answer leaves it out. **No item, and no error.** -/
  | missing (m) (asked : C.core [id] = .gave m) (gone : lookup id m = some (.ok none) ∨ lookup id m = none) : Lookup C id (.gave (.ok []))
  /-- The lookup of this post failed. **An error.** -/
  | failed (m v w) (asked : C.core [id] = .gave m) (bad : lookup id m = some (.error v)) : Lookup C id (.gave (.error w))
  /-- One of the two services panicked. -/
  | panicked : Lookup C id .panics
  /-- One of the two never answers, or the task is dropped before it does. -/
  | dropped : Lookup C id .never

/-- **How `PushToHomeSource` ends, in all cases.** -/
theorem pushed_cases {id : Nat} (on : a.pushedPost = some id) : Lookup C id (pushed C a) := by
  unfold pushed
  rw [on]
  dsimp only
  cases c : C.core [id] with
  | panics => exact .panicked
  | never => exact .dropped
  | gave m =>
    simp only [Call.then]
    split
    · next c' there =>
      obtain ⟨author, parent, conversation⟩ := c'
      cases parent with
      | some _ => exact .found m _ [] c there (Nat.zero_le _)
      | none =>
        dsimp only
        cases f : faces C a.userId id author with
        | gave fs => exact .found m _ fs c there (faces_few f)
        | panics => exact .panicked
        | never => exact .dropped
    · next h => exact .missing m c (.inl h)
    · next h => exact .failed m _ _ c h
    · next h => exact .missing m c (.inr h)

theorem pushed_one (e : pushed C a = .gave (.ok l)) : l = [] ∨ ∃ p id, a.pushedPost = some id ∧ p.post = id ∧ l = [{ piece := .push p }] := by
  cases on : a.pushedPost with
  | none => unfold pushed at e; rw [on] at e; injection e with e; injection e with e; exact .inl e.symm
  | some id =>
    have c := pushed_cases (C := C) on
    rw [e] at c
    cases c with
    | found => exact .inr ⟨_, id, rfl, rfl, rfl⟩
    | missing => exact .inl rfl

/-- **Each source gives only its own kind of item.** None of the seven kinds is `Item::Post`. -/
theorem makes (d : Kind) (e : d.reply C a = .gave (.ok l)) : ∀ m ∈ l, d.makes m.piece := by
  intro m mm
  cases d with
  | ads => obtain ⟨_, -, rfl⟩ := ads_all e; obtain ⟨_, -, rfl⟩ := List.mem_map.1 mm; trivial
  | who => rcases who_one e with rfl | ⟨_, _, rfl, -⟩ <;> cases mm <;> first | trivial | contradiction
  | prompts => obtain ⟨_, -, -, x⟩ := prompts_all e; obtain ⟨_, rfl⟩ := x m mm; trivial
  | push => rcases pushed_one e with rfl | ⟨_, _, -, -, rfl⟩ <;> cases mm <;> first | trivial | contradiction
  | strato => obtain ⟨_, rfl⟩ := (frames_few e).2 m mm; trivial
  | direct => obtain ⟨_, rfl⟩ := (frames_few e).2 m mm; trivial
  | survey => injection e with e; injection e with e; subst e; cases mm <;> first | trivial | contradiction

/-- **The survey is always one item at position 12.** All other items come at position 0. -/
theorem positions (d : Kind) (e : d.reply C a = .gave (.ok l)) : (d = .survey → l = [{ position := 12, piece := .survey }]) ∧ (d ≠ .survey → ∀ m ∈ l, m.position = 0) := by
  refine ⟨?_, fun ne m mm => ?_⟩
  · rintro rfl; injection e with e; injection e with e; exact e.symm
  cases d with
  | ads => obtain ⟨_, -, rfl⟩ := ads_all e; obtain ⟨_, -, rfl⟩ := List.mem_map.1 mm; rfl
  | who => rcases who_one e with rfl | ⟨_, _, rfl, -⟩ <;> cases mm <;> first | rfl | contradiction
  | prompts => obtain ⟨_, -, -, x⟩ := prompts_all e; obtain ⟨_, rfl⟩ := x m mm; rfl
  | push => rcases pushed_one e with rfl | ⟨_, _, -, -, rfl⟩ <;> cases mm <;> first | rfl | contradiction
  | strato => obtain ⟨_, rfl⟩ := (frames_few e).2 m mm; rfl
  | direct => obtain ⟨_, rfl⟩ := (frames_few e).2 m mm; rfl
  | survey => exact absurd rfl ne

/-! ## Panics and calls that never end -/

/-- Every call of a client comes back, with an answer or an error. -/
structure Clients.Returns (C : Clients) : Prop where
  ads : ∀ r b, ∃ x, C.ads r b = .gave x
  recommend : ∀ r, ∃ x, C.recommend r = .gave x
  injections : ∀ r, ∃ x, C.injections r = .gave x
  core : ∀ ids, ∃ x, C.core ids = .gave x
  replies : ∀ a b c d, ∃ x, C.replies a b c d = .gave x
  strato : ∀ n r v, ∃ x, C.strato n r v = .gave x
  jetfuel : ∀ n r v, ∃ x, C.jetfuel n r v = .gave x

theorem then_returns {α β : Type} {c : Call α} {f : α → Call β} (h : ∃ x, c = .gave x) (g : ∀ x, ∃ y, f x = .gave y) : ∃ y, c.then f = .gave y := by
  obtain ⟨x, rfl⟩ := h
  exact g x

theorem all_returns {α : Type} {cs : List (Call α)} (h : ∀ c ∈ cs, ∃ x, c = .gave x) : ∃ l, all cs = .gave l := by
  induction cs with
  | nil => exact ⟨_, rfl⟩
  | cons c cs ih =>
    obtain ⟨x, rfl⟩ := h c (List.mem_cons_self ..)
    obtain ⟨l, e⟩ := ih fun c m => h c (List.mem_cons_of_mem _ m)
    exact ⟨x :: l, by unfold all; rw [e]⟩

theorem answered_returns {rs : List Request} {ask : Nat → Request → Call Payload} (h : ∀ i r, ∃ x, ask i r = .gave x) : ∃ r, answered rs ask = .gave r := by
  refine then_returns (all_returns fun c m => ?_) fun _ => ⟨_, rfl⟩
  obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 m
  exact then_returns (h _ _) fun _ => ⟨_, rfl⟩

/-- **A source panics or hangs only if one of its clients does.** -/
theorem comes_back (r : C.Returns) (d : Kind) (a : Asked) : ∃ x, d.reply C a = .gave x := by
  cases d with
  | ads => exact then_returns (r.ads _ _) fun x => by cases x <;> exact ⟨_, rfl⟩
  | who =>
    refine then_returns (r.recommend _) fun x => ?_
    cases x with
    | error => exact ⟨_, rfl⟩
    | ok p => obtain ⟨us, _⟩ := p; cases us <;> exact ⟨_, rfl⟩
  | prompts => exact then_returns (r.injections _) fun x => by cases x <;> exact ⟨_, rfl⟩
  | push =>
    show ∃ x, pushed C a = _
    unfold pushed
    split
    · exact ⟨_, rfl⟩
    · refine then_returns (r.core _) fun m => ?_
      split
      · refine then_returns ?_ fun _ => ⟨_, rfl⟩
        split
        · exact then_returns (r.replies _ _ _ _) fun x => by cases x <;> exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      all_goals exact ⟨_, rfl⟩
  | strato => exact answered_returns fun _ _ => then_returns (r.strato _ _ _) fun x => by cases x <;> exact ⟨_, rfl⟩
  | direct => exact answered_returns fun _ _ => then_returns (r.jetfuel _ _ _) fun x => by cases x <;> exact ⟨_, rfl⟩
  | survey => exact ⟨_, rfl⟩

end OuterSource
