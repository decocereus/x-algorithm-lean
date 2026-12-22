import Ranking

/-!
A composed model for the ordinary organic path at 706805eb.
All upstream service decisions and learned predictions are inputs. This file
does not identify arbitrary Rust machine arithmetic with exact Lean arithmetic.
See COVERAGE.md for which steps are abstract and which are executable.
-/
namespace ForYou
set_option maxHeartbeats 2000000

-- fair_share_ranking_filter.rs:59-89. Groups follow first encounter order.
def insertRem (a : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [a]
  | b :: bs => if a.1 > b.1 || (a.1 == b.1 && a.2 ≤ b.2)
    then a :: b :: bs else b :: insertRem a bs

def allocate (demand : List Nat) (budget : Nat) : List Nat :=
  let n := demand.sum
  if n ≤ budget then demand else
    let base := demand.map fun d => d * budget / n
    let rems := demand.zipIdx.map fun (d,i) => (d * budget % n, i)
    let sorted := rems.foldr insertRem []
    let extra := (sorted.take (budget - base.sum)).map Prod.snd
    base.zipIdx.map fun (k,i) => if extra.contains i && k < demand[i]?.getD 0 then k+1 else k

theorem allocation_fits (ds : List Nat) (n : Nat) (h : ds.sum ≤ n) :
    allocate ds n = ds := by simp [allocate,h]

theorem extra_slot_loss :
    allocate [6,6,2] 10 = [4,4,2] ∧ allocate [6,6,2] 11 = [5,5,1] := by decide +kernel

theorem published_budget_loss :
    allocate [1200,1200,430] 2800 = [1187,1187,426] ∧
    allocate [1200,1200,430] 2801 = [1188,1188,425] := by decide +kernel

theorem source_monotonicity_fails :
    ¬ (∀ ds : List Nat, ∀ b i : Nat,
        (allocate ds b)[i]?.getD 0 ≤ (allocate ds (b+1))[i]?.getD 0) := by
  intro h
  have bad := h [6,6,2] 10 2
  rw [extra_slot_loss.1, extra_slot_loss.2] at bad
  exact (by decide : ¬ (2:Nat) ≤ 1) bad

-- Project to tweet identity, author and eligibility. The appended list of
-- retrieval sources is outside this projection. A repost uses the original ID.
structure Item where
  post : Post
  originalId : Option Nat := none
  source : Nat := 0
  subscription : Option Nat := none
  related : List Nat := []
  earlyOK : Bool := true
  seenOrKeyword : Bool := false

def firstOnly (key : Item → Nat) (seen : List Nat) : List Item → List Item
  | [] => []
  | x :: xs => if seen.contains (key x) then firstOnly key seen xs
    else x :: firstOnly key (key x :: seen) xs

theorem firstOnly_subset (key : Item → Nat) (seen : List Nat) (xs : List Item) (p : Item)
    (h : p ∈ firstOnly key seen xs) : p ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [firstOnly] at h
  | cons a xs ih =>
    rw [firstOnly] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (ih _))

def sourceId (p : Item) := p.originalId.getD p.post.id

structure Query where
  viewer : Nat
  muted : List Nat := []
  subscribed : List Nat := []
  served : List Nat := []
  limit : Nat := 50
  budget : Option Nat := some 2800

def early (q : Query) (x : Item) : Bool :=
  x.earlyOK && x.post.age.any (· ≤ 172800) && x.post.author != q.viewer &&
    passesKind x.post.ctx x.post.hasAncestors false false false false

def afterDedup (q : Query) (x : Item) : Bool :=
  x.subscription.all q.subscribed.contains &&
    !x.seenOrKeyword && !x.related.any q.served.contains &&
    !q.muted.contains x.post.author && !x.post.blockedOrMuted && x.post.otherFilters

def eligible (q : Query) (xs : List Item) :=
  let unique := firstOnly (fun x => x.post.id) [] xs
  (firstOnly sourceId [] (unique.filter (early q))).filter (afterDedup q)

theorem eligible_subset (q : Query) (xs : List Item) (x : Item) (h : x ∈ eligible q xs) :
    x ∈ xs ∧ early q x = true ∧ afterDedup q x = true := by
  have hf := List.mem_filter.mp h
  have he := List.mem_filter.mp (firstOnly_subset _ _ _ _ hf.1)
  exact ⟨firstOnly_subset _ _ _ _ he.1, he.2, hf.2⟩

-- Select each group's first k members while preserving interleaving.
-- Requires unique tweet IDs after the first deduplication.
def quotas (xs : List Item) (budget : Nat) :=
  let keys := (xs.map Item.source).eraseDups
  let demand := keys.map fun k => (xs.filter (·.source == k)).length
  let keep := allocate demand budget
  xs.filter fun p =>
    let i := keys.findIdx (· == p.source)
    let pos := ((xs.takeWhile (·.post.id != p.post.id)).filter (·.source == p.source)).length
    pos < keep[i]?.getD 0

def admitted (q : Query) (xs : List Item) :=
  let pool := eligible q xs
  match q.budget with
  | none => pool
  | some n => quotas pool n

-- Existing feed performs weighted scoring, adjustment, top 50, visibility
-- and conversation uniqueness. Its repeated eligibility checks are idempotent.
def organic (q : Query) (sources : List (List Item)) : List Post :=
  (feed q.viewer ((admitted q sources.flatten).map Item.post)).take q.limit

theorem organic_contract (q : Query) (sources : List (List Item)) :
    (organic q sources).length ≤ min q.limit 50 ∧
    ((organic q sources).map Post.conversation).Nodup ∧
    (∀ p ∈ organic q sources, ∃ src ∈ sources, ∃ x ∈ src,
      x.post = p ∧ early q x = true ∧ afterDedup q x = true ∧
      accept q.viewer p = true ∧ p.keepAfterRank = true ∧ p.visible = true) := by
  unfold organic
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_take]
    have h := organic_limit q.viewer ((admitted q sources.flatten).map Item.post)
    omega
  · rw [List.map_take]
    exact (List.take_sublist _ _).nodup (one_per_conversation _)
  · intro p hp
    have h := must_qualify _ _ _ (List.mem_of_mem_take hp)
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp h.1
    have he : x ∈ eligible q sources.flatten := by
      unfold admitted at hx
      split at hx
      · exact hx
      · exact (List.mem_filter.mp hx).1
    have pass := eligible_subset _ _ _ he
    obtain ⟨src, hs, member⟩ := List.mem_flatten.mp pass.1
    exact ⟨src, hs, x, member, eq, pass.2.1, pass.2.2, h.2⟩

-- Example: both authors followed, same original, one muted reposter.
def viewerCase : Query := {viewer := 9, muted := [2]}
def originalCase : Item := {post := {id := 100, author := 1, conversation := 100}}
def repostCase : Item :=
  {post := {id := 200, author := 2, conversation := 100, ctx := {repost := true}},
   originalId := some 100}

theorem repost_order_matters :
    (eligible viewerCase [repostCase,originalCase]).map (·.post.id) = [] ∧
    (eligible viewerCase [originalCase,repostCase]).map (·.post.id) = [100] ∧
    (eligible viewerCase [originalCase]).map (·.post.id) = [100] := by decide +kernel

theorem lost_before_scoring (a b : Heads) :
    organic viewerCase [[{repostCase with post := {repostCase.post with heads := a}}],
      [{originalCase with post := {originalCase.post with heads := b}}]] = [] := by
  have empty (xs : List Item) (h : eligible viewerCase xs = []) :
      organic viewerCase [xs] = [] := by
    have hb : viewerCase.budget = some 2800 := rfl
    simp [organic, admitted, h, hb, quotas, feed, ordered, uniqueConvos]
  change organic viewerCase [[{repostCase with post := {repostCase.post with heads := a}},
    {originalCase with post := {originalCase.post with heads := b}}]] = []
  apply empty
  rfl

end ForYou
