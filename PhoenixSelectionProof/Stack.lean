import LateSelectionProof.Wired
import PartitionFilterProof.Wired

/-!
One set of components for the whole Phoenix pipeline.

`earlyLeaves`, `partitionLeaves` and `lateLeaves` each answer the runner's calls to some filters with their parsed texts, by type name. `stack` puts the three on top of each
other. The runner asks by type name alone, so a filter of one table must not be hidden by one of another. `names_apart` has the names, read from the parsed constructor, and
`stack_late` says that the late table may as well be the outermost one. So what is proved about each table holds of this one set of components, and of one run.
-/
set_option maxRecDepth 100000
namespace PhoenixSelectionProof
open Bridge (Val FloatModel)
open FiveProof (Components History Run)
open WiringProof (Built phoenix)
open EarlySelectionProof (Wrap earlyLeaves earlyFilter early_other dropName oonName retweetName)
open PartitionFilterProof (Worlds partitionLeaves partitionRun withRun readOf readAll read_names Read)
open LateSelectionProof (lateLeaves lateFilter late_filterOn Picker Meters)
variable {F : Type}

/-! ## The names -/

/-- The 22 filters before the scorers. -/
def earlyNames : List String := ["DropDuplicatesFilter", "ZeroFavCodivertFilter", "CoreDataHydrationFilter", "NewUserSoftNsfwFilter", "NonNsfwConsumerSoftNsfwFilter", "AgeFilter",
  "SelfTweetFilter", "OONRetweetReplyFilter", "OONNsfwSimclustersFilter", "RetweetDeduplicationFilter", "IneligibleSubscriptionFilter", "PreviouslySeenPostsFilter",
  "PreviouslySeenPostsBackupFilter", "PreviouslyServedPostsFilter", "ViewerMutedKeywordFilter", "AuthorSocialgraphFilter", "VideoFilter", "TopicIdsFilter",
  "NewUserMinEngagementFilter", "InventoryHoldoutFilter", "FavHoldoutFilter", "FairShareRankingFilter"]
/-- The five after the selection. -/
def lateNames : List String := ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"]

/-- **These are the filters of the parsed constructor**, in its order. -/
theorem names_listed : phoenix.filters.map (·.type) = earlyNames ∧ phoenix.postFilters.map (·.type) = lateNames := by decide +kernel
/-- **No two of the 27 have one name**, and no late filter has the name of an early one. `VideoFilter`, `AncestorVideoFilter` and `VideoCarouselFilter` are three filters. -/
theorem names_apart : (earlyNames ++ lateNames).Nodup ∧ ∀ t ∈ lateNames, t ∉ earlyNames := by decide +kernel

/-- The table of the late filters has these names only. -/
theorem late_name {fm : FloatModel F} {P : Picker F} {t : String} {f : LateSelectionProof.Late.Filter F} (h : lateFilter fm P t = some f) : t ∈ lateNames := by
  unfold lateFilter at h
  split at h
  all_goals first
    | (cases h; done)
    | (simp [lateNames]; done)
    | (simp_all [lateNames]; done)

/-- **A name of the late table is in neither of the other two.** -/
theorem late_apart {fm : FloatModel F} {P : Picker F} {t : String} {f : LateSelectionProof.Late.Filter F} (h : lateFilter fm P t = some f) :
    earlyFilter fm t = none ∧ readOf t = none := by
  have out : t ∉ earlyNames := names_apart.2 t (late_name h)
  have three : dropName ∈ earlyNames ∧ oonName ∈ earlyNames ∧ retweetName ∈ earlyNames := by decide +kernel
  refine ⟨early_other fm (fun e => out (by rw [e]; exact three.1)) (fun e => out (by rw [e]; exact three.2.1)) (fun e => out (by rw [e]; exact three.2.2)), ?_⟩
  cases found : readOf t with
  | none => rfl
  | some r =>
    exfalso
    have named := List.find?_some (p := fun r : Read => r.name == t) found
    have named : r.name = t := beq_iff_eq.mp named
    have listed : r ∈ readAll := List.mem_of_find?_eq_some found
    have listed : t ∈ readAll.map (·.name) := List.mem_map.mpr ⟨r, listed, named⟩
    rw [read_names] at listed
    have listed := (List.mem_filter.mp listed).1
    rw [names_listed.1] at listed
    exact out listed

/-! ## The components -/

/-- The components `L` with the 22 early filters answered by their texts. -/
def base (fm : FloatModel F) (wrap inner : Built → History F → Wrap) (w : Worlds F) (L : Components F) : Components F := earlyLeaves fm wrap (partitionLeaves inner w L)
/-- **The components `L` with all 27 filters answered by their texts.** Three early ones and the five late ones are run by the interpreter of `Bridge`. The other 19 are run by the
reading of `PartitionFilterProof`, in which `w` gives every answer that is not about the flow of posts. -/
def stack (fm : FloatModel F) (wrap inner : Built → History F → Wrap) (w : Worlds F) (P : Picker F) (meters : History F → Meters F) (L : Components F) : Components F :=
  earlyLeaves fm wrap (partitionLeaves inner w (lateLeaves fm P meters L))

section
variable {fm : FloatModel F} {wrap inner : Built → History F → Wrap} {w : Worlds F} {P : Picker F} {meters : History F → Meters F} {L M : Components F} {k : Built}

theorem early_on_none (n : earlyFilter fm k.type = none) (q : AttachProof.Query F) : (earlyLeaves fm wrap L).filterOn k q = L.filterOn k q := by simp only [earlyLeaves, n]
theorem early_run_none (n : earlyFilter fm k.type = none) (q : AttachProof.Query F) (cs : List (Val F)) (stage : String) :
    (earlyLeaves fm wrap L).filterRun k q cs stage = L.filterRun k q cs stage := by simp only [earlyLeaves, n]
theorem early_on_some {f : EarlySelectionProof.Parsed F} (e : earlyFilter fm k.type = some f) (q : AttachProof.Query F) :
    (earlyLeaves fm wrap L).filterOn k q = (earlyLeaves fm wrap M).filterOn k q := by simp only [earlyLeaves, e]
theorem early_run_some {f : EarlySelectionProof.Parsed F} (e : earlyFilter fm k.type = some f) (q : AttachProof.Query F) (cs : List (Val F)) (stage : String) :
    (earlyLeaves fm wrap L).filterRun k q cs stage = (earlyLeaves fm wrap M).filterRun k q cs stage := by
  simp only [earlyLeaves, e]
  rfl

theorem partition_on (q : AttachProof.Query F) : (partitionLeaves inner w L).filterOn k q = L.filterOn k q := rfl
theorem partition_run_none (n : readOf k.type = none) (q : AttachProof.Query F) (cs : List (Val F)) (stage : String) :
    (partitionLeaves inner w L).filterRun k q cs stage = L.filterRun k q cs stage := by simp only [partitionLeaves, withRun, partitionRun, n]
theorem partition_run_some {r : Read} (e : readOf k.type = some r) (q : AttachProof.Query F) (cs : List (Val F)) (stage : String) :
    (partitionLeaves inner w L).filterRun k q cs stage = (partitionLeaves inner w M).filterRun k q cs stage := by
  simp only [partitionLeaves, withRun, partitionRun, e]
  rfl

theorem late_on_none (n : lateFilter fm P k.type = none) (q : AttachProof.Query F) : (lateLeaves fm P meters L).filterOn k q = L.filterOn k q := by simp only [lateLeaves, n]
theorem late_run_none (n : lateFilter fm P k.type = none) (q : AttachProof.Query F) (cs : List (Val F)) (stage : String) :
    (lateLeaves fm P meters L).filterRun k q cs stage = L.filterRun k q cs stage := by simp only [lateLeaves, n]
theorem late_run_some {f : LateSelectionProof.Late.Filter F} (e : lateFilter fm P k.type = some f) (q : AttachProof.Query F) (cs : List (Val F)) (stage : String) :
    (lateLeaves fm P meters L).filterRun k q cs stage = (lateLeaves fm P meters M).filterRun k q cs stage := by
  simp only [lateLeaves, e]
  rfl

theorem stack_on (q : AttachProof.Query F) : (stack fm wrap inner w P meters L).filterOn k q = (lateLeaves fm P meters (base fm wrap inner w L)).filterOn k q := by
  unfold stack base
  cases p : lateFilter fm P k.type with
  | some f =>
    rw [early_on_none (late_apart p).1, partition_on]
    exact (late_filterOn meters L p q).trans (late_filterOn meters _ p q).symm
  | none =>
    rw [late_on_none p]
    cases e : earlyFilter fm k.type with
    | some f => exact early_on_some e q
    | none =>
      rw [early_on_none e, early_on_none e, partition_on, partition_on]
      exact late_on_none p q

theorem stack_run (q : AttachProof.Query F) (cs : List (Val F)) (stage : String) :
    (stack fm wrap inner w P meters L).filterRun k q cs stage = (lateLeaves fm P meters (base fm wrap inner w L)).filterRun k q cs stage := by
  unfold stack base
  cases p : lateFilter fm P k.type with
  | some f =>
    rw [early_run_none (late_apart p).1, partition_run_none (late_apart p).2]
    exact late_run_some p q cs stage
  | none =>
    rw [late_run_none p]
    cases e : earlyFilter fm k.type with
    | some f => exact early_run_some e q cs stage
    | none =>
      rw [early_run_none e, early_run_none e]
      cases r : readOf k.type with
      | some r' => exact partition_run_some r q cs stage
      | none =>
        rw [partition_run_none r, partition_run_none r]
        exact late_run_none p q cs stage
end

/-- `L` with other answers for the filters. -/
def over (L : Components F) (on : Built → AttachProof.Query F → Run F Bool)
    (run : Built → AttachProof.Query F → List (Val F) → String → Run F (List (Val F) × List (Val F))) : Components F := { L with filterOn := on, filterRun := run }

/-- **The three tables do not get in each other's way.** With the late table outside or inside the other two, the components are the same. -/
theorem stack_late (fm : FloatModel F) (wrap inner : Built → History F → Wrap) (w : Worlds F) (P : Picker F) (meters : History F → Meters F) (L : Components F) :
    stack fm wrap inner w P meters L = lateLeaves fm P meters (base fm wrap inner w L) := by
  have on_ : (stack fm wrap inner w P meters L).filterOn = (lateLeaves fm P meters (base fm wrap inner w L)).filterOn := funext fun _ => funext fun q => stack_on q
  have run_ : (stack fm wrap inner w P meters L).filterRun = (lateLeaves fm P meters (base fm wrap inner w L)).filterRun :=
    funext fun _ => funext fun q => funext fun cs => funext fun stage => stack_run q cs stage
  have a : stack fm wrap inner w P meters L = over L (stack fm wrap inner w P meters L).filterOn (stack fm wrap inner w P meters L).filterRun := rfl
  have b : lateLeaves fm P meters (base fm wrap inner w L) =
      over L (lateLeaves fm P meters (base fm wrap inner w L)).filterOn (lateLeaves fm P meters (base fm wrap inner w L)).filterRun := rfl
  exact a.trans ((congr (congrArg (over L) on_) run_).trans b.symm)
end PhoenixSelectionProof
