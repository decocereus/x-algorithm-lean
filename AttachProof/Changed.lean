import AttachProof.Edited
import AttachProof.Examples

/-! The edited texts give other results on the requests of `AttachProof/Examples.lean`, so the theorems are false for them. -/
namespace AttachProof.Changed
open Examples

/-- A failure takes the earlier scores of post 1. -/
theorem reset_on_error : failing.with (published.swap "phoenixScore" Edited.resetOnError) = ⟨.returned, [{ id := 1 }, { id := 2 }], [.home]⟩ := by
  decide +kernel

/-- Without a sequence the earlier scores stay. -/
theorem keep_without_sequence : unseen.with (published.swap "phoenixScore" Edited.keepWithoutSequence) = ⟨.returned, kept, []⟩ := by decide +kernel

/-- The repost 9 has the slot of its own id. -/
theorem own_id : (reposts.with (published.swap "phoenixScore" Edited.ownId)).posts.map (·.slot) = [some 2, some 3, some 1, none] := by decide +kernel

/-- Post 4 is asked about and loses its 0.75. -/
theorem overwrite : (videos.with (published.swap "immersiveScore" Edited.overwrite)).posts.map (·.immersive) =
    [some (bits 0.125), none, none, some (bits 0.125)] := by decide +kernel

/-- Post 4 is not asked about and has no immersive score any more. -/
theorem drop_existing : (videos.with (published.swap "immersiveScore" Edited.dropExisting)).posts.map (·.immersive) =
    [some (bits 0.125), none, none, none] := by decide +kernel

/-- A ranking with an error is used. -/
theorem trust_errors : ({ ranked with vm := some ⟨"bad", [.bool true], .str "blob"⟩ } : Case).with (published.swap "rankedByRanker" Edited.trustErrors) =
    ⟨.returned, [{ id := 1, request := some 77, attached := true, score := bits 3 }, { id := 2, request := some 77, attached := true, score := bits 7 }],
      [.home]⟩ := by decide +kernel

/-- Phoenix answers, and no post has its scores. -/
theorem never_written : reposts.with (published.swap "pipelineScore" Edited.neverWritten) =
    ⟨.returned, [{ id := 1 }, { id := 9 }, { id := 2 }, { id := 8 }], [.home]⟩ := by decide +kernel

/-- **With rows looked up under the original id the repost has the 3 of post 1**, and its own row is not used. The published text gives 7 and 6. -/
theorem row_of_original : (lone [forOriginal]).withRanker Edited.rowOfOriginal = ⟨.returned, loneSeen true 3, [.home]⟩ ∧
    (lone [forRepost]).withRanker Edited.rowOfOriginal = ⟨.returned, loneSeen true 7, [.home]⟩ ∧
    (lone [forOriginal]).withRanker OutcomeProof.Src.score = (lone [forOriginal]).run := by decide +kernel
end AttachProof.Changed
