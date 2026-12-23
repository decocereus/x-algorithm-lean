import FiveProof.Request

/-!
A post as the filters before the scorers read it.

The scorers read a `PostCandidate` in the encoding `FiveProof.Whole`. The filters read four more fields of the same value, which `Whole` keeps in `rest`. `Kind` lists
them, and `Early` is a whole post in which they can be found by name. Nothing is encoded twice: `Early.enc` is `Whole.enc`. So what the filters return is what the
scorers get.
-/
namespace EarlySelectionProof
open Bridge SelectorProof
open FiveProof (Whole More)
variable {F : Type}
set_option linter.unusedSimpArgs false

/-- The four fields that `OONRetweetReplyFilter` reads and the scorers do not name. -/
structure Kind where
  conversation_id : Option Nat := none
  in_network : Option Bool := none
  /-- A variant of `ServedType`, by its path. -/
  served_type : Option String := none
  ancestors : List Nat := []

/-- The fields `fs` have these values, with the types of their declarations. -/
structure Kind.In (k : Kind) (fs : List (String × Val F)) : Prop where
  convo : assoc "conversation_id" fs = some (optV u64 k.conversation_id)
  network : assoc "in_network" fs = some (optV boolV k.in_network)
  served : assoc "served_type" fs = some (optV ctorV k.served_type)
  ancestors : assoc "ancestors" fs = some (.list (k.ancestors.map u64))

/-- **A well-formed post**: the four fields are there with their types. Their values are arbitrary. -/
def Typed (w : Whole F) : Prop := ∃ k : Kind, k.In w.post.post.rest

/-- The post with other `retrieval_sources`. `deduplicate` writes no other field. -/
def give (w : Whole F) (rs : List (Source F)) : Whole F := { w with more := { w.more with sources := rs } }
/-- **Everything in a post except its `retrieval_sources`.** -/
def unsourced (w : Whole F) : Whole F := give w []

theorem unsourced_give (w : Whole F) (rs : List (Source F)) : unsourced (give w rs) = unsourced w := rfl
theorem unsourced_id (w : Whole F) : (unsourced w).id = w.id := rfl
theorem unsourced_original (w : Whole F) : (unsourced w).original = w.original := rfl
theorem unsourced_post (w : Whole F) : (unsourced w).post = w.post := rfl

/-- A well-formed post with the values of the four fields. -/
structure Early (F : Type) where
  whole : Whole F
  kind : Kind
  has : kind.In whole.post.post.rest

def Early.fields (e : Early F) : List (String × Val F) := e.whole.fields
def Early.enc (e : Early F) : Val F := .struct "PostCandidate" e.fields
def Early.id (e : Early F) : Nat := e.whole.post.post.tweet_id
def Early.repost (e : Early F) : Option Nat := e.whole.post.post.retweeted_tweet_id
def Early.reply (e : Early F) : Option Nat := e.whole.post.post.in_reply_to_tweet_id
def Early.sources (e : Early F) : List (Source F) := e.whole.more.sources
/-- `retweeted_tweet_id.unwrap_or(tweet_id)` -/
def Early.original (e : Early F) : Nat := e.repost.getD e.id
def Early.give (e : Early F) (rs : List (Source F)) : Early F := { whole := EarlySelectionProof.give e.whole rs, kind := e.kind, has := e.has }
def Early.bare (e : Early F) : Whole F := unsourced e.whole

/-- **It is the value that the scorers read.** -/
theorem early_enc (e : Early F) : e.enc = e.whole.enc := rfl
theorem early_encs (es : List (Early F)) : es.map Early.enc = (es.map Early.whole).map Whole.enc := by
  rw [List.map_map]; rfl
theorem bare_give (e : Early F) (rs : List (Source F)) : (e.give rs).bare = e.bare := rfl
theorem bare_id (e : Early F) : e.bare.id = e.id := rfl
theorem bare_original (e : Early F) : e.bare.original = e.original := rfl

@[rust] theorem Early.isRef (e : Early F) : Bridge.isRef e.enc = false := rfl
@[rust] theorem Early.rd (fm : FloatModel F) (s : Env F) (e : Early F) : Bridge.rd fm s e.enc = some e.enc := rfl
@[rust] theorem Early.field (f : String) (e : Early F) : fieldV f e.enc = assoc f e.fields := rfl
@[rust] theorem Early.coerce (t : Rs) (e : Early F) : Bridge.coerce t e.enc = e.enc := by
  induction t <;> simp_all [Bridge.coerce, Early.enc]

section
variable (e : Early F)
@[rust] theorem early_id : assoc "tweet_id" e.fields = some (u64 e.id) := (FiveProof.whole (F := F)).id_ e.whole
@[rust] theorem early_repost : assoc "retweeted_tweet_id" e.fields = some (optV u64 e.repost) := (FiveProof.whole (F := F)).repost_ e.whole
@[rust] theorem early_reply : assoc "in_reply_to_tweet_id" e.fields = some (optV u64 e.reply) := (FiveProof.whole (F := F)).reply_ e.whole
@[rust] theorem early_sources : assoc "retrieval_sources" e.fields = some (.list (e.sources.map Source.enc)) := (FiveProof.whole (F := F)).sources_ e.whole

local macro "in_rest" h:term : tactic => `(tactic| simpa [Early.fields, Whole.fields, AttachProof.Post.fields, AttachProof.Post.extra, More.fields, assoc] using $h)
@[rust] theorem early_convo : assoc "conversation_id" e.fields = some (optV u64 e.kind.conversation_id) := by in_rest e.has.convo
@[rust] theorem early_network : assoc "in_network" e.fields = some (optV boolV e.kind.in_network) := by in_rest e.has.network
@[rust] theorem early_served : assoc "served_type" e.fields = some (optV ctorV e.kind.served_type) := by in_rest e.has.served
@[rust] theorem early_ancestors : assoc "ancestors" e.fields = some (.list (e.kind.ancestors.map u64)) := by in_rest e.has.ancestors
end

/-! ## Reading and writing the sources in place -/

theorem early_write (e : Early F) (rs : List (Source F)) : setAssoc "retrieval_sources" (.list (rs.map Source.enc)) e.fields = some (e.give rs).fields := by
  simp [Early.fields, Early.give, give, Whole.fields, AttachProof.Post.fields, AttachProof.Post.extra, More.fields, setAssoc]
theorem early_writeP (fm : FloatModel F) (e : Early F) (rs : List (Source F)) :
    writeP fm (.list (rs.map Source.enc)) [.fld "retrieval_sources"] e.enc = some (e.give rs).enc := by
  simp only [Early.enc, writeP, early_sources, Option.bind_some, early_write, Option.map_some]
theorem early_readP (fm : FloatModel F) (e : Early F) : readP fm [.fld "retrieval_sources"] e.enc = some (.list (e.sources.map Source.enc)) := by
  simp only [Early.enc, readP, early_sources, Option.bind_some]

/-- Well-formed posts, with the values of the four fields at hand. -/
theorem typed_list : ∀ ws : List (Whole F), (∀ w ∈ ws, Typed w) → ∃ es : List (Early F), es.map Early.whole = ws
  | [], _ => ⟨[], rfl⟩
  | w :: ws, h => by
    obtain ⟨k, hk⟩ := h w (by simp)
    obtain ⟨es, e⟩ := typed_list ws fun w m => h w (by simp [m])
    exact ⟨⟨w, k, hk⟩ :: es, by simp [e]⟩

/-! ## What later stages keep of earlier ones -/

/-- **`ds` came from `es`**: some of the posts, in the same order, equal in every field except `retrieval_sources`. -/
def Came (es ds : List (Early F)) : Prop := (ds.map Early.bare).Sublist (es.map Early.bare)

section
variable {es ds rs : List (Early F)}
theorem Came.refl (es : List (Early F)) : Came es es := List.Sublist.refl _
theorem Came.trans (a : Came es ds) (b : Came ds rs) : Came es rs := List.Sublist.trans b a
theorem Came.of_sublist (h : ds.Sublist es) : Came es ds := List.Sublist.map Early.bare h
theorem Came.keys (c : Came es ds) (key : Whole F → Nat) : (ds.map fun e => key e.bare).Sublist (es.map fun e => key e.bare) := by
  have h := List.Sublist.map key c
  rw [List.map_map, List.map_map] at h
  exact h
/-- Once all ids are different they stay so. The same for the originals. -/
theorem Came.ids (c : Came es ds) (h : (es.map Early.id).Nodup) : (ds.map Early.id).Nodup := List.Nodup.sublist (c.keys Whole.id) h
theorem Came.originals (c : Came es ds) (h : (es.map Early.original).Nodup) : (ds.map Early.original).Nodup := List.Nodup.sublist (c.keys Whole.original) h
end
end EarlySelectionProof
