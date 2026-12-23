import PageProof.Shown
import PageProof.Cut

/-!
One post, read by all five scorers and by selection.

`AttachProof` and `PageProof` write the same `PostCandidate` as two different lists of fields. A theorem about one list says nothing about the
other. So the texts of the last two scorers and of `select` are run again here, on any type of post whose fields can be read and written by name.
`Lens` has these fields, one law for each. `Whole.lean` proves the laws for the posts that the first three scorers leave.
-/
namespace FiveProof
open Bridge SelectorProof
open PageProof (oflt u32)
open OutcomeProof (setField)
variable {F C : Type}
set_option linter.unusedSimpArgs false

/-- **A type of post and its fields by name.** `view` has what the last two scorers and `select` read. -/
structure Lens (F C : Type) where
  fields : C → List (String × Val F)
  view : C → PageProof.Cand F
  id_ : ∀ c, assoc "tweet_id" (fields c) = .some (u64 (view c).post.tweet_id)
  repost_ : ∀ c, assoc "retweeted_tweet_id" (fields c) = .some (optV u64 (view c).post.retweeted_tweet_id)
  reply_ : ∀ c, assoc "in_reply_to_tweet_id" (fields c) = .some (optV u64 (view c).post.in_reply_to_tweet_id)
  score_ : ∀ c, assoc "score" (fields c) = .some (oflt (view c).post.score)
  slot_ : ∀ c, assoc "page_decode_slot" (fields c) = .some (optV u32 (view c).slot)
  video_ : ∀ c, assoc "has_video" (fields c) = .some (optV boolV (view c).post.has_video)
  media_ : ∀ c, assoc "media_count" (fields c) = .some (optV i32V (view c).post.media_count)
  only_ : ∀ c, assoc "carousel_only" (fields c) = .some (.bool (view c).post.carousel_only)
  sources_ : ∀ c, assoc "retrieval_sources" (fields c) = .some (.list ((view c).post.retrieval_sources.map Source.enc))
  /-- The fields of `phoenix_scores`. -/
  predictions : C → List (String × Val F)
  predictions_ : ∀ c, assoc "phoenix_scores" (fields c) = .some (.struct "PhoenixScores" (predictions c))
  open_ : ∀ c, assoc "video_open_score" (predictions c) = .some (optV .flt (view c).post.video_open_score)
  /-- The post with another `score` and `page_rl_exploration_prob`. -/
  page : C → Option F → Option F → C
  page_score : ∀ c x, setAssoc "score" (oflt x) (fields c) = .some (fields (page c x (view c).prob))
  page_prob : ∀ c y, setAssoc "page_rl_exploration_prob" (oflt y) (fields c) = .some (fields (page c (view c).post.score y))
  page_view : ∀ c x y, view (page c x y) = { view c with post := { (view c).post with score := x }, prob := y }
  page_page : ∀ c x y x' y', page (page c x y) x' y' = page c x' y'
  page_self : ∀ c, page c (view c).post.score (view c).prob = c
  /-- The two copies that `select` makes. -/
  clear : C → C
  clear_ : ∀ c, overlay [("score", .none), ("carousel_only", .bool true)] (fields c) = fields (clear c)
  clear_view : ∀ c, view (clear c) = { view c with post := (view c).post.clear }
  mark : C → C
  mark_ : ∀ c, overlay [("video_carousel_extra", .bool true)] (fields c) = fields (mark c)
  mark_view : ∀ c, view (mark c) = { view c with post := (view c).post.mark }

variable (V : Lens F C)
/-- The value that the texts see. -/
def Lens.enc (c : C) : Val F := .struct "PostCandidate" (V.fields c)
/-- The post in the terms of `TopKProof`. -/
def Lens.post (c : C) : TopKProof.Post F := (V.view c).full
abbrev Lens.score (c : C) : Option F := (V.view c).post.score
abbrev Lens.slot (c : C) : Option Nat := (V.view c).slot
abbrev Lens.views (cs : List C) : List (PageProof.Cand F) := cs.map V.view

theorem Lens.scores_eq (cs : List C) : cs.map V.score = PageProof.scores (V.views cs) := by simp [PageProof.scores, Function.comp_def, PageProof.Cand.score]
theorem Lens.slots_eq (cs : List C) : cs.map V.slot = PageProof.slots (V.views cs) := by simp [PageProof.slots, Function.comp_def]

@[rust] theorem Lens.isRef (c : C) : Bridge.isRef (V.enc c) = false := rfl
@[rust] theorem Lens.rd (fm : FloatModel F) (s : Env F) (c : C) : Bridge.rd fm s (V.enc c) = .some (V.enc c) := rfl
@[rust] theorem Lens.field (f : String) (c : C) : fieldV f (V.enc c) = assoc f (V.fields c) := rfl
@[rust] theorem Lens.coerce (t : Rs) (c : C) : Bridge.coerce t (V.enc c) = V.enc c := by
  induction t <;> simp_all [Bridge.coerce, Lens.enc]
theorem Lens.set (f : String) (v : Val F) (c : C) : setField f v (V.enc c) = (setAssoc f v (V.fields c)).map (.struct "PostCandidate") := rfl
attribute [rust] Lens.id_ Lens.repost_ Lens.reply_ Lens.score_ Lens.slot_ Lens.video_ Lens.media_ Lens.only_ Lens.sources_ Lens.predictions_ Lens.open_

/-- `cs'` has the posts of `cs` at the same places, and only `score` and `page_rl_exploration_prob` may be others. -/
def Lens.Same (cs cs' : List C) : Prop := cs'.length = cs.length ∧ ∀ (i : Nat) (c : C), cs[i]? = .some c → ∃ x y, cs'[i]? = .some (V.page c x y)

variable {V}
theorem Lens.Same.refl (cs : List C) : V.Same cs cs := ⟨rfl, fun _ c h => ⟨(V.view c).post.score, (V.view c).prob, by rw [V.page_self]; exact h⟩⟩
theorem Lens.Same.trans {a b c : List C} (h : V.Same a b) (g : V.Same b c) : V.Same a c :=
  ⟨g.1.trans h.1, fun i x e => let ⟨_, _, e'⟩ := h.2 i x e; let ⟨p, q, e''⟩ := g.2 i _ e'; ⟨p, q, by rw [e'', V.page_page]⟩⟩
/-- Everything that does not depend on these two fields stays. -/
theorem Lens.Same.map {B : Type} {cs cs' : List C} (h : V.Same cs cs') (f : C → B) (hf : ∀ c x y, f (V.page c x y) = f c) : cs'.map f = cs.map f := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases e : cs[i]? with
  | none => rw [List.getElem?_eq_none_iff] at e; rw [List.getElem?_eq_none (by have := h.1; omega)]
  | some c => obtain ⟨x, y, e'⟩ := h.2 i c e; rw [e']; exact congrArg some (hf c x y)
end FiveProof
