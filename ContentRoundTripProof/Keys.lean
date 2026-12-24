import ContentRoundTripProof.Value

/-!
Which posts share a key, said about the candidates of the home mixer and the switches of the request.

`Repeats` of `Value.lean` is about the posts as the ranker reads them. The payload of a row is made by `candidate_payload`, and its fields depend on two switches:

* the id of the quoted post is sent if `VMRankerSendContentDedupInputs` is on **or debias inputs are sent**;
* the media, their digests and their sources are sent only if `VMRankerSendContentDedupInputs` is on.

The id of the post and that of its original are always there. So without the first switch two quotes of one post still count as repeats in a request with debias inputs, and media do not.
-/
namespace ContentRoundTripProof
open Bridge (Val FloatModel)
open Bridge.Machine (Totals)
open RoundTripProof (Site Message Posted)
open ContentReplyProof (Repeats keys)
open ContentProof (cleared Above Stays Shares own quotedOf list)
open RequestPathProof (Elsewhere Marks Flags Ask Extras Sent Shape About shapeOf sheetOf pays both readsHeads Rest paired)
open LocalValueProof (Holds itemsOf)
open ForYou.Scoring (Arith Post' RankCand postIds mediaIds hashes)
open OutcomeProof (Req Cand Row Built Past Event)
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α]

/-! ## 1. One row -/

theorem quoted_read (r : RequestPathProof.Row α) : quotedOf r.rank = r.sheet.quoted := by
  show (r.payload.map (·.quoted_tweet_id)).getD 0 = _
  unfold RequestPathProof.Row.payload
  cases b : r.sheet.blank with
  | false => rfl
  | true =>
    simp only [RequestPathProof.Sheet.blank, Bool.and_eq_true, decide_eq_true_eq] at b
    exact b.1.1.1.1.1.1.1.2.symm
theorem media_read (r : RequestPathProof.Row α) : list (·.media_ids) r.rank = r.sheet.mediaIds := by
  show (r.payload.map (·.media_ids)).getD [] = _
  unfold RequestPathProof.Row.payload
  cases b : r.sheet.blank with
  | false => rfl
  | true =>
    simp only [RequestPathProof.Sheet.blank, Bool.and_eq_true] at b
    exact (List.isEmpty_iff.mp b.1.1.2).symm
theorem digests_read (r : RequestPathProof.Row α) : list (·.md5s) r.rank = r.sheet.md5s := by
  show (r.payload.map (·.md5s)).getD [] = _
  unfold RequestPathProof.Row.payload
  cases b : r.sheet.blank with
  | false => rfl
  | true =>
    simp only [RequestPathProof.Sheet.blank, Bool.and_eq_true] at b
    exact (List.isEmpty_iff.mp b.1.2).symm
theorem sources_read (r : RequestPathProof.Row α) : list (·.source_post_ids) r.rank = r.sheet.sources := by
  show (r.payload.map (·.source_post_ids)).getD [] = _
  unfold RequestPathProof.Row.payload
  cases b : r.sheet.blank with
  | false => rfl
  | true =>
    simp only [RequestPathProof.Sheet.blank, Bool.and_eq_true] at b
    exact (List.isEmpty_iff.mp b.2).symm

/-- The id of the original for a repost, and the own id for any other post. -/
def original (y : Post' α) : Nat := if y.retweeted.getD 0 ≠ 0 then y.retweeted.getD 0 else y.tweet_id

/-- The media of a quoted post are given only with its id. Without this `candidate` may send no payload for a post whose quoted media are known. -/
def Tidy (x : Extras α) : Prop := x.quoted = none → x.quotedMedia = none

section
variable {E : Elsewhere α} {h : Shape} {p : Post' α × Extras α} {c : Cand α} {s : Option α} {lift : Option Nat} {T : Option (Val α)} {l : Option (OutcomeProof.Label α)}
  {mk : Marks} {r : RequestPathProof.Row α}

theorem own_read (A : About E h p c s lift T l mk r) : own r.rank = original p.1 := by
  show own r.rank = original p.1
  rw [← A.post] <;> rfl

/-- **What the payload of a row holds for content dedup.** -/
theorem row_sends (A : About E h p c s lift T l mk r) (tidy : Tidy p.2) :
    r.sheet.quoted = (if h.debias || h.dedup then p.2.quoted.getD 0 else 0) ∧ r.sheet.mediaIds = (if h.dedup then (both p.2).flatMap (·.ids) else []) ∧
      r.sheet.md5s = (if h.dedup then (both p.2).flatMap (·.md5s) else []) ∧ r.sheet.sources = (if h.dedup then (both p.2).flatMap (·.sources) else []) := by
  obtain ⟨L, sh⟩ : ∃ L, r.sheet = if pays h p.2 T L then sheetOf E h c.enc p.2 T L else {} := ⟨_, A.sheet⟩
  rw [sh]
  cases y : pays h p.2 T L with
  | true => exact ⟨rfl, rfl, rfl, rfl⟩
  | false =>
    simp only [pays, Bool.or_eq_false_iff] at y
    have deb : h.debias = false := y.1.1.1.1
    have e := y.2
    cases d : h.dedup with
    | false => rw [deb]; exact ⟨rfl, rfl, rfl, rfl⟩
    | true =>
      rw [d, Bool.true_and, Bool.or_eq_false_iff] at e
      have none' : ∀ {β : Type} (o : Option β), o.isSome = false → o = none := fun o h => by
        cases o with
        | none => rfl
        | some _ => exact absurd h (by simp)
      have q := none' _ e.1
      have m := none' _ e.2
      have b : both p.2 = [] := by unfold both; rw [m, tidy q] <;> rfl
      rw [deb, q, b]; exact ⟨rfl, rfl, rfl, rfl⟩
end

/-! ## 2. Two posts -/

/-- **Post `p` gives the post id `k`** in a request of the shape `h`: its own or its original, the quoted post if it is sent, or a source of the media if they are sent. -/
def Names (h : Shape) (p : Post' α × Extras α) (k : Nat) : Prop :=
  k ≠ 0 ∧ (k = original p.1 ∨ ((h.debias || h.dedup) = true ∧ p.2.quoted = some k) ∨ (h.dedup = true ∧ k ∈ (both p.2).flatMap (·.sources)))

/-- **`p` and `p'` have a key in common**, from the fields of the two candidates. `md5` is the switch of the ranker for digests. -/
def Common (h : Shape) (md5 : Bool) (p p' : Post' α × Extras α) : Prop := (∃ k, Names h p k ∧ Names h p' k) ∨
  h.dedup = true ∧ ((∃ k, k ≠ 0 ∧ k ∈ (both p.2).flatMap (·.ids) ∧ k ∈ (both p'.2).flatMap (·.ids)) ∨
    md5 = true ∧ ∃ k, k ≠ "" ∧ k ∈ (both p.2).flatMap (·.md5s) ∧ k ∈ (both p'.2).flatMap (·.md5s))

theorem quoted_key {b : Bool} {x : Option Nat} {k : Nat} (z : k ≠ 0) : k = (if b then x.getD 0 else 0) ↔ b = true ∧ x = some k := by
  cases b with
  | false => exact ⟨fun e => absurd e z, fun e => absurd e.1 (by decide)⟩
  | true =>
    cases x with
    | none => exact ⟨fun e => absurd e z, fun e => nomatch e.2⟩
    | some v => exact ⟨fun e => ⟨rfl, congrArg some (show k = v from e).symm⟩, fun e => (Option.some.inj e.2).symm⟩
theorem list_key {β : Type} {b : Bool} {l : List β} {k : β} : k ∈ (if b then l else []) ↔ b = true ∧ k ∈ l := by
  cases b with
  | false => exact ⟨fun m => absurd m List.not_mem_nil, fun m => absurd m.1 (by decide)⟩
  | true => exact ⟨fun m => ⟨rfl, m⟩, fun m => m.2⟩

section
variable {E : Elsewhere α} {h : Shape} {p p' : Post' α × Extras α} {c c' : Cand α} {s s' : Option α} {lift lift' : Option Nat} {T T' : Option (Val α)} {l l' : Option (OutcomeProof.Label α)}
  {mk mk' : Marks} {r r' : RequestPathProof.Row α} {md5 : Bool}

theorem mem_names (A : About E h p c s lift T l mk r) (y : Tidy p.2) (k : Nat) : k ∈ postIds r.rank ↔ Names h p k := by
  obtain ⟨e1, -, -, e4⟩ := row_sends A y
  rw [ContentProof.mem_postIds, own_read A, quoted_read, sources_read, e1, e4]
  unfold Names
  exact and_congr_right fun z => or_congr Iff.rfl (or_congr (quoted_key z) list_key)
theorem mem_media (A : About E h p c s lift T l mk r) (y : Tidy p.2) (k : Nat) : k ∈ mediaIds r.rank ↔ k ≠ 0 ∧ h.dedup = true ∧ k ∈ (both p.2).flatMap (·.ids) := by
  obtain ⟨-, e, -, -⟩ := row_sends A y
  rw [ContentProof.mem_mediaIds, media_read, e]
  exact and_congr_right fun _ => list_key
theorem mem_digests (A : About E h p c s lift T l mk r) (y : Tidy p.2) (k : String) :
    k ∈ hashes md5 r.rank ↔ md5 = true ∧ k ≠ "" ∧ h.dedup = true ∧ k ∈ (both p.2).flatMap (·.md5s) := by
  obtain ⟨-, -, e, -⟩ := row_sends A y
  rw [ContentProof.mem_hashes, digests_read, e]
  exact and_congr_right fun _ => and_congr_right fun _ => list_key

/-- **The ranker sees a key in common exactly where the two candidates have one that was sent.** -/
theorem shares_iff (A : About E h p c s lift T l mk r) (A' : About E h p' c' s' lift' T' l' mk' r') (y : Tidy p.2) (y' : Tidy p'.2) : Shares md5 r.rank r'.rank ↔ Common h md5 p p' := by
  constructor
  · rintro (⟨k, a, b⟩ | ⟨k, a, b⟩ | ⟨k, a, b⟩)
    · exact .inl ⟨k, (mem_names A y k).mp a, (mem_names A' y' k).mp b⟩
    · obtain ⟨z, d, a⟩ := (mem_media A y k).mp a
      exact .inr ⟨d, .inl ⟨k, z, a, ((mem_media A' y' k).mp b).2.2⟩⟩
    · obtain ⟨m, z, d, a⟩ := (mem_digests A y k).mp a
      exact .inr ⟨d, .inr ⟨m, k, z, a, ((mem_digests A' y' k).mp b).2.2.2⟩⟩
  · rintro (⟨k, a, b⟩ | ⟨d, ⟨k, z, a, b⟩ | ⟨m, k, z, a, b⟩⟩)
    · exact .inl ⟨k, (mem_names A y k).mpr a, (mem_names A' y' k).mpr b⟩
    · exact .inr (.inl ⟨k, (mem_media A y k).mpr ⟨z, d, a⟩, (mem_media A' y' k).mpr ⟨z, d, b⟩⟩)
    · exact .inr (.inr ⟨k, (mem_digests A y k).mpr ⟨m, z, d, a⟩, (mem_digests A' y' k).mpr ⟨m, z, d, b⟩⟩)
end

/-! ## 3. The switches -/

/-- **Two quotes of one post have a key in common** as soon as one of the two switches lets the quoted id through. -/
theorem quotes_common {h : Shape} {md5 : Bool} {p p' : Post' α × Extras α} {k : Nat} (on : (h.debias || h.dedup) = true) (z : k ≠ 0) (e : p.2.quoted = some k) (e' : p'.2.quoted = some k) :
    Common h md5 p p' := .inl ⟨k, ⟨z, .inr (.inl ⟨on, e⟩)⟩, ⟨z, .inr (.inl ⟨on, e'⟩)⟩⟩

/-- **With both off only the originals are left.** -/
theorem silent_common {h : Shape} {md5 : Bool} {p p' : Post' α × Extras α} (deb : h.debias = false) (off : h.dedup = false) (H : Common h md5 p p') : original p.1 = original p'.1 := by
  have no : (h.debias || h.dedup) = false := by rw [deb, off] <;> rfl
  have lone : ∀ {x : Post' α × Extras α} {k : Nat}, Names h x k → k = original x.1 := by
    rintro x k ⟨-, e | ⟨e, -⟩ | ⟨e, -⟩⟩
    · exact e
    · rw [no] at e; cases e
    · rw [off] at e; cases e
  rcases H with ⟨k, a, b⟩ | ⟨e, -⟩
  · exact (lone a).symm.trans (lone b)
  · rw [off] at e; cases e

/-- **When the switch really silences content dedup**: the request reuses cached scores in additive mode and shows no heads (`readsHeads`), or debias inputs are off as well. -/
theorem no_debias {f : Flags} {a : Ask α} (e : readsHeads f a = false ∨ f.debias = false) : (shapeOf f a).debias = false := by
  show (readsHeads f a && f.debias) = false
  rcases e with e | e
  · rw [e] <;> rfl
  · rw [e, Bool.and_false]
/-- And when it does not. -/
theorem debias_sends {f : Flags} {a : Ask α} (reads : readsHeads f a = true) (on : f.debias = true) : ((shapeOf f a).debias || (shapeOf f a).dedup) = true := by
  have e : (shapeOf f a).debias = true := by show (readsHeads f a && f.debias) = true; rw [reads, on] <;> rfl
  rw [e, Bool.true_or]
/-- With `VMRankerSendContentDedupInputs` on the quoted id is always sent. -/
theorem dedup_sends {f : Flags} {a : Ask α} (on : f.dedup = true) : ((shapeOf f a).debias || (shapeOf f a).dedup) = true := by
  have e : (shapeOf f a).dedup = true := on
  rw [e, Bool.or_true]

/-! ## 4. The request of a run -/

section
variable {fm : FloatModel α} {E : Elsewhere α} {q : Req α} {f : Flags} {a : Ask α} {cs : List (Cand α)} {ps : List (Post' α × Extras α)} {o : ColdProof.Outcome α}
  {ts : List (Option (Val α))} {ls : List (OutcomeProof.Label α)} {mk : Nat → Marks} {R : Message α} {md5 : Bool} {l : List (Option α)}

/-- Post `i` of the request is about candidate `i`. -/
theorem key_at (S : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) {i : Nat} {p : Post' α × Extras α} (hp : ps[i]? = some p) :
    ∃ c r, (keys R)[i]? = some r.rank ∧ About E (shapeOf f a) p c o.scores[i]? (OutcomeProof.liftOf o i) (ts[i]?.join) ls[i]? (mk i) r := by
  have lt : i < cs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨r, hr, A⟩ := S.each i _ p (List.getElem?_eq_getElem lt) hp
  exact ⟨_, r, by unfold keys; rw [List.getElem?_map, hr] <;> rfl, A⟩
theorem key_of (S : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) {i : Nat} {d : RankCand α} (h : (keys R)[i]? = some d) : ∃ p, ps[i]? = some p := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have n : (keys R).length = cs.length := by unfold keys; rw [List.length_map]; exact S.length
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- **Which post repeats a better one**, from the fields of the candidates. `l` are the scores before content dedup. -/
theorem repeats_iff (S : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (tidy : ∀ p ∈ ps, Tidy p.2) (i : Nat) : Repeats md5 (keys R) l i ↔
    ∃ x p j p', l[i]? = some (some x) ∧ Arith.fin x = true ∧ ps[i]? = some p ∧ Above l j i ∧ Stays md5 (keys R) l j ∧ ps[j]? = some p' ∧ Common (shapeOf f a) md5 p p' := by
  constructor
  · rintro ⟨x, d, j, d', hi, fx, hd, up, st, hd', sh⟩
    obtain ⟨p, hp⟩ := key_of S len hd
    obtain ⟨p', hp'⟩ := key_of S len hd'
    obtain ⟨_, r, hr, A⟩ := key_at S len hp
    obtain ⟨_, r', hr', A'⟩ := key_at S len hp'
    cases hd.symm.trans hr
    cases hd'.symm.trans hr'
    exact ⟨x, p, j, p', hi, fx, hp, up, st, hp', (shares_iff A A' (tidy p (List.mem_of_getElem? hp)) (tidy p' (List.mem_of_getElem? hp'))).mp sh⟩
  · rintro ⟨x, p, j, p', hi, fx, hp, up, st, hp', co⟩
    obtain ⟨_, r, hr, A⟩ := key_at S len hp
    obtain ⟨_, r', hr', A'⟩ := key_at S len hp'
    exact ⟨x, _, j, _, hi, fx, hr, up, st, hr', (shares_iff A A' (tidy p (List.mem_of_getElem? hp)) (tidy p' (List.mem_of_getElem? hp'))).mpr co⟩

theorem above_ne {i j : Nat} (h : Above l j i) : j ≠ i := by
  rintro rfl
  obtain ⟨y, x, hy, hx, -, -, le, tie⟩ := h
  rw [hy] at hx
  cases hx
  exact Nat.lt_irrefl _ (tie le)

/-- **Nothing repeats** if both switches are off and no two candidates have one original. `RetweetDeduplicationFilter` is there for the second. -/
theorem nothing_repeats (S : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (tidy : ∀ p ∈ ps, Tidy p.2) (deb : (shapeOf f a).debias = false) (off : f.dedup = false)
    (once : (ps.map (original ·.1)).Nodup) (i : Nat) : ¬Repeats md5 (keys R) l i := by
  intro h
  obtain ⟨_, p, j, p', -, -, hp, up, -, hp', co⟩ := (repeats_iff S len tidy i).mp h
  have e := silent_common deb off co
  have a1 : (ps.map (original ·.1))[i]? = some (original p.1) := by rw [List.getElem?_map, hp] <;> rfl
  have a2 : (ps.map (original ·.1))[j]? = some (original p'.1) := by rw [List.getElem?_map, hp'] <;> rfl
  exact above_ne up ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp a2).1 once).mp (a2.trans ((congrArg some e.symm).trans a1.symm)))

/-- **Of two posts with a key in common one loses its score**, if both scores are finite. The other may lose its own to a third post. -/
theorem one_of_two (To : Totals fm) (S : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (tidy : ∀ p ∈ ps, Tidy p.2) {i j : Nat} (ne : i ≠ j) {p p' : Post' α × Extras α}
    (hp : ps[i]? = some p) (hp' : ps[j]? = some p') (co : Common (shapeOf f a) md5 p p') (co' : Common (shapeOf f a) md5 p' p) {x y : α} (hi : l[i]? = some (some x)) (hj : l[j]? = some (some y))
    (fx : Arith.fin x = true) (fy : Arith.fin y = true) : Repeats md5 (keys R) l i ∨ Repeats md5 (keys R) l j := by
  -- the better one keeps its score or is itself a repeat
  have step : ∀ {u v : Nat} {w w' : α} {g g' : Post' α × Extras α}, ps[u]? = some g → ps[v]? = some g' → Common (shapeOf f a) md5 g g' → l[u]? = some (some w) → l[v]? = some (some w') →
      Arith.fin w = true → Above l v u → Repeats md5 (keys R) l u ∨ Repeats md5 (keys R) l v := by
    intro u v w w' g g' hg hg' c hu hv fw up
    by_cases rv : Repeats md5 (keys R) l v
    · exact .inr rv
    · obtain ⟨_, r, hr, -⟩ := key_at S len hg'
      exact .inl ((repeats_iff S len tidy u).mpr ⟨w, g, v, g', hu, fw, hg, up, ⟨w', hv, (ContentReplyProof.cleared_row (fm := fm) (md5 := md5) To hv hr).2 rv⟩, hg', c⟩)
  by_cases up : Arith.totalLe x y = true ∧ (Arith.totalLe y x = true → j < i)
  · exact step hp hp' co hi hj fx ⟨y, x, hj, hi, fy, fx, up.1, up.2⟩
  · refine (step hp' hp co' hj hi fy ⟨x, y, hi, hj, fx, fy, ?_, fun le => ?_⟩).symm
    · by_cases le : Arith.totalLe x y = true
      · by_cases le' : Arith.totalLe y x = true
        · exact le'
        · exact absurd ⟨le, fun h => absurd h le'⟩ up
      · exact (ContentProof.total_le To x y).resolve_left le
    · have : ¬j < i := fun lt => up ⟨le, fun _ => lt⟩
      omega

/-- The posts of the request as the ranker reads them are the rows of the pool. -/
theorem keys_pool (S : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (scored : o.scores.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) (K : LocalValueProof.Knobs α) (mode : f.mode = K.mode) :
    keys R = LocalValueProof.rows K (itemsOf (paired ps R) o) := by
  rw [← S.rows len scored hold K mode]
  unfold keys
  simp only [RequestPathProof.Request.req, List.map_map]
  rfl
end

/-! ## 5. The end of a run -/

section
variable {fm : FloatModel α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} {E : Elsewhere α} {marks : List (Val α) → List (Event α) → Nat → Marks}
  {q : Req α} {f : Flags} {a : Ask α} {cs cs' : List (Cand α)} {ps : List (Post' α × Extras α)} {b : Built} {o : ColdProof.Outcome α} {R : Message α} {md5 : Bool} {scores weighted : List α}

/-- **Both switches off**: every post ends with the final and the weighted score of the ranker's value model. -/
theorem quiet_end (P : Posted fm at' M E marks q f a cs ps b o R) (len : ps.length = cs.length) (tidy : ∀ p ∈ ps, Tidy p.2) (deb : readsHeads f a = false ∨ f.debias = false) (off : f.dedup = false)
    (once : (ps.map (original ·.1)).Nodup) (H : Each fm md5 cs cs' (keys R) scores weighted) {i : Nat} {c : Cand α} (hc : cs[i]? = some c) :
    ∃ y, cs'[i]? = some y ∧ y.id = c.id ∧ y.score = scores[i]? ∧ y.weighted = weighted[i]? := by
  obtain ⟨ts, ls, mk, -, -, S⟩ := P
  obtain ⟨y, s, v, hy, id, hs, hv, e⟩ := H i c hc
  exact ⟨y, hy, id, by rw [hs]; exact e.stays (nothing_repeats S len tidy (no_debias deb) off once i), by rw [hv]; exact e.weighted⟩

/-- **Two quotes of one post, and the quoted id was sent**: one of the two ends with 0. `x` and `y` are the scores of the value model for them. -/
theorem quotes_end (To : Totals fm) (P : Posted fm at' M E marks q f a cs ps b o R) (len : ps.length = cs.length) (tidy : ∀ p ∈ ps, Tidy p.2) (on : ((shapeOf f a).debias || (shapeOf f a).dedup) = true)
    (H : Each fm md5 cs cs' (keys R) scores weighted) {i j k : Nat} (ne : i ≠ j) {p p' : Post' α × Extras α} (hp : ps[i]? = some p) (hp' : ps[j]? = some p') (z : k ≠ 0)
    (e : p.2.quoted = some k) (e' : p'.2.quoted = some k) {x y : α} (hx : scores[i]? = some x) (hy : scores[j]? = some y) (fx : Arith.fin x = true) (fy : Arith.fin y = true) :
    ∃ d, (cs'[i]? = some d ∨ cs'[j]? = some d) ∧ d.score = some (fm.lit 0 1) := by
  obtain ⟨ts, ls, mk, -, -, S⟩ := P
  have li : i < cs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hp).1
  have lj : j < cs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hp').1
  rcases one_of_two (md5 := md5) (l := scores.map some) To S len tidy ne hp hp' (quotes_common on z e e') (quotes_common on z e' e) (x := x) (y := y)
    (by rw [List.getElem?_map, hx] <;> rfl) (by rw [List.getElem?_map, hy] <;> rfl) fx fy with r | r
  · obtain ⟨d, _, _, hd, -, -, -, w⟩ := H i _ (List.getElem?_eq_getElem li)
    exact ⟨d, .inl hd, w.taken r⟩
  · obtain ⟨d, _, _, hd, -, -, -, w⟩ := H j _ (List.getElem?_eq_getElem lj)
    exact ⟨d, .inr hd, w.taken r⟩
end

end ContentRoundTripProof
