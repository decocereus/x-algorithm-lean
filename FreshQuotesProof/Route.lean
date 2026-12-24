import RetrievalRoutes
import FreshQuotesProof.Run

/-!
How the two posts of `Run.lean` can be retrieved for one request.

`RetrievalRoutes.lean` runs the parsed sources and the parsed `execute_stages`. A request reuses cached posts only if the cache holds at least 500 usable ones, and otherwise it starts the sources that retrieve.
Here `ThunderSource` returns post 1 and `PhoenixSource` post 2. What they return is made up.
-/
namespace FreshQuotesProof
open Activation RouteProof
open RetrievalRoutes (flag seen usable)
set_option autoImplicit false

/-- `ThunderSource` returns post 1, `PhoenixSource` post 2, and the other sources that run nothing. `CachedPostsSource` returns what the cache gave to the query, as its text says. -/
def fetched (c : Component) (q : RetrievalRoutes.Req) : Option (List Nat) :=
  if c.name = "CachedPostsSource" then some q.posts
  else if c.name = "ThunderSource" then some [1]
  else if c.name = "PhoenixSource" then some [2] else some []

/-- **The field that the request of `Run.lean` has opens the fresh route**, on any query with this value, whatever else it holds. -/
theorem fresh_opens {s : Store} (h : s.field flag = .ofBool freshRequest.cached) (other : List Nat → V) :
    s.enabled other .CachedPostsSource = some false ∧ s.enabled other .ThunderSource = some true := RetrievalRoutes.on_fresh h other

/-- **The two posts, retrieved for one request**, by the parsed runner at the published defaults: with an empty cache, and with a cache that holds only these two. In neither is the cache used. With 500 usable
posts the cache is used. The cache in this example holds other IDs, so neither post appears. -/
theorem fresh_route :
    seen {} (answers := fetched) = some ⟨false, 0, ["ThunderSource", "PopularPostsSource", "PhoenixSource"], [1, 2]⟩ ∧
    seen { read := .posts [1, 2] } (answers := fetched) = some ⟨false, 2, ["ThunderSource", "PopularPostsSource", "PhoenixSource"], [1, 2]⟩ ∧
    seen { read := .posts (usable.map (· + 10)) } (answers := fetched) = some ⟨true, 500, ["CachedPostsSource"], usable.map (· + 10)⟩ := by decide +kernel

/-- The ids and the flag are those of the run. -/
theorem route_is_run : freshRequest.cached = false ∧ freshRequest.rescore = false ∧ cands.map OutcomeProof.Cand.id = [1, 2] := ⟨rfl, rfl, rfl⟩

end FreshQuotesProof
