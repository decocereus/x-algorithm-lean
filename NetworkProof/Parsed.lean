import NetworkProof.Shared

/-!
Components whose `update` and conditions are the parsed texts, so that `Follows` and `Reads` are proved and not assumed.

`Works.parsed` takes any components and replaces three things. The `update` of each query hydrator runs its text on `queryV` of the
two queries and reads the result back. The fields that a condition reads are those of `queryV`, so the ones that the server and the
`update` texts write. Each condition is what its text gives, where the text gives a Boolean. What the text does not hold stays that of
the given components: `hydrate`, sources, filters, scorers, switches, deciders and the result of calls such as `frames::eligible`.
-/
namespace NetworkProof
open ServerProof WiringProof RouteProof PathProof PathProof.Site HandlerProof
open ForYou
variable {X C : Type}

/-! ## The three parts -/

/-- `update` of the component `type`: its text, run. The query stays as it is if this file gives the text no meaning. -/
def textUpdate (type : String) (q h : Query X) : Query X := ((applied type (queryV q) (queryV h)).bind asQuery).getD q

/-- For the published texts it always has one. -/
theorem textUpdate_runs {type : String} (known : type ∈ Src.updates.map (·.1)) (q h : Query X) :
    applied type (queryV q) (queryV h) = some (queryV (textUpdate type q h)) := by
  unfold textUpdate
  rw [update_text type known q h, Option.bind_some, asQuery_enc, Option.getD_some]

/-- A value of a query as a condition sees it. Only Booleans and the empty vector are told apart. -/
def seen : V X → Activation.V
  | .bool b => .ofBool b
  | .list [] => .empty
  | _ => .other

/-- The field `f` of the query, by its Rust name. -/
def fieldOfQuery (q : Query X) (f : String) : Activation.V := ((fieldOf f (queryV q)).map seen).getD .other

/-- A condition, from its text. `free` is for a text that gives no Boolean. -/
def textOn (S : Store) (other : List Nat → Activation.V) (k : Built) (free : Bool) : Bool :=
  ((condition k).bind (S.enabled other)).getD free

end NetworkProof

namespace WiringProof.Works
open NetworkProof ServerProof RouteProof
variable {X C : Type}

/-- `W` with the parsed `update` texts and conditions. -/
def parsed (W : Works (Query X) C) : Works (Query X) C :=
  let store (q : Query X) : Store := { field := fieldOfQuery q, switch := (W.store q).switch }
  { W with
    store := store
    on := fun k q => textOn (store q) (W.other k q) k (W.on k q)
    on_text := fun k c q b h e => by simp only [textOn, h, Option.bind_some, e, Option.getD_some]
    flag := fun f q => match fieldOfQuery q f with | .lit (.bool b) => b | _ => W.flag f q
    flag_store := fun f q b h => by simp only [show fieldOfQuery q f = _ from h]
    query := fun k => { W.query k with update := textUpdate k.type } }

/-- **`Follows` holds**, for each pipeline. -/
theorem parsed_follows (W : Works (Query X) C) {w : Wiring} (m : w ∈ pipelines) : Follows W.parsed w :=
  fun k hk q h => textUpdate_runs (wired_have_text.1 w m k hk) q h

/-- **`Reads` holds.** The two fields are the ones of the query, by their Rust names. -/
theorem parsed_reads (W : Works (Query X) C) : Reads W.parsed where
  flag _ := rfl
  cached q b h := by show (((some q.hidden.hasCachedPosts).map seen).getD .other) = _; rw [h]; rfl

end WiringProof.Works

namespace NetworkProof
open ServerProof WiringProof RouteProof PathProof PathProof.Site HandlerProof
open ForYou
variable {X : Type}

/-! ## A server with these components -/

/-- `s` with parsed components in both pipelines, and both joined for real. -/
def _root_.PathProof.Site.parsed (s : Site X) : Site X :=
  ({ s with outer := fun h => (s.outer h).parsed, inner := fun h => (s.inner h).parsed } : Site X).running

/-- **No assumption is left about `update` and about what the conditions read.** -/
theorem parsed_faithful (s : Site X) : Faithful s.parsed where
  outer h := (s.outer h).parsed_follows (by decide +kernel)
  inner h := (s.inner h).parsed_follows (by decide +kernel)
  reads h := (s.inner h).parsed_reads

/-- `Site.Sound` needs one thing: the switches of `s.ads` are those that the condition of `ScoredPostsSource` reads. -/
theorem parsed_sound (s : Site X) (ads : ∀ h q, (s.outer h).parsed.on scoredPosts q = !s.ads.only q) : s.parsed.Sound :=
  Site.running_sound ads

/-- `CacheTyped` is about what `hydrate` returned, which is not parsed. It stays that of the given components. -/
theorem parsed_typed {s : Site X} (c : ∀ h, CacheTyped (s.inner h)) (h : History X Built) : CacheTyped (s.parsed.inner h) := c h

/-- The same for components that share state. The query hydrators and conditions are parsed, and all else is as in `s`. -/
def _root_.PathProof.Live.parsed (s : Live X) : Live X := { s with
  outer := fun h => (s.outer h).parsed, inner := fun h => (s.inner h).parsed
  outerQuery := fun h t k => { s.outerQuery h t k with update := textUpdate k.type }
  innerQuery := fun h t k => { s.innerQuery h t k with update := textUpdate k.type } }

theorem parsed_live (s : Live X) : FaithfulLive s.parsed where
  outer _ _ k hk q r := textUpdate_runs (wired_have_text.1 forYou (by decide +kernel) k hk) q r
  inner _ _ k hk q r := textUpdate_runs (wired_have_text.1 phoenix (by decide +kernel) k hk) q r
  reads h := (s.inner h).parsed_reads

end NetworkProof
