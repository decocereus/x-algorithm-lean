import OuterCompositionProof.Stages

/-!
Three requests with seven posts of Phoenix, run by the kernel: without a pushed post, with one, and with one that cannot be looked up.
-/
namespace OuterComposition.Example

/-- **Without a pushed post.** Phoenix has seven posts. The ad 101 is by the author of post 3, so it goes before the selector runs. The ad 100 is placed after post 1. -/
theorem plain : stages {} (asked none) = some ⟨[("Item::Ad", 101)], 0, [("Item::Prompt", 0), ("Item::Post", 1), ("Item::Ad", 100), ("Item::Post", 2), ("Item::Post", 3), ("Item::Post", 4), ("Item::Post", 5),
    ("Item::Post", 6), ("Item::Post", 7)]⟩ := by decide +kernel

/-- **With the pushed post 6.** The push item is first, and the ordinary post 6 is filtered out. -/
theorem found : stages {} (asked (some 6)) = some ⟨[("Item::Ad", 101), ("Item::Post", 6)], 0, [("Item::PushToHome", 6), ("Item::Prompt", 0), ("Item::Post", 1), ("Item::Ad", 100), ("Item::Post", 2), ("Item::Post", 3),
    ("Item::Post", 4), ("Item::Post", 5), ("Item::Post", 7)]⟩ := by decide +kernel

/-- **When the lookup of post 6 finds nothing, or fails, these answers have no push item 6 and no post 6**, though Phoenix selected it. This goes through the published ads blender. That is about
these requests, in which nothing else carries post 6. See `still_there`. -/
theorem lost : ∀ look ∈ [OuterSource.Example.Look.missing, .absent, .failed], stages { look } (asked (some 6)) =
    some ⟨[("Item::Ad", 101), ("Item::Post", 6)], 0, [("Item::Prompt", 0), ("Item::Post", 1), ("Item::Ad", 100), ("Item::Post", 2), ("Item::Post", 3), ("Item::Post", 4), ("Item::Post", 5), ("Item::Post", 7)]⟩ := by decide +kernel

/-- **Two items that the filter leaves alone.** The lookup of post 6 finds nothing and the ordinary post 6 is taken out, as above. An ad for post 6 stays, and so does a carousel with it. -/
theorem still_there :
    stages { look := .missing, ads := [(6, 900, 1)] } (asked (some 6)) = some ⟨[("Item::Post", 6)], 0, [("Item::Prompt", 0), ("Item::Post", 1), ("Item::Ad", 6), ("Item::Post", 2), ("Item::Post", 3),
      ("Item::Post", 4), ("Item::Post", 5), ("Item::Post", 7)]⟩ ∧
    stages { look := .missing, ads := [], video := [6, 8, 9] } (asked (some 6)) = some ⟨[("Item::Post", 6)], 0, [("Item::Prompt", 0), ("Item::Post", 1), ("Item::Post", 2), ("Item::Post", 3),
      ("Item::Post", 4), ("Item::VideoCarousel", 6), ("Item::Post", 5), ("Item::Post", 7)]⟩ := by decide +kernel

end OuterComposition.Example
