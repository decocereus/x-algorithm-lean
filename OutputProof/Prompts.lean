import OutputProof.Marshal

/-! The entry or cover of a prompt, from the text of `prompt_marshaller.rs`. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

variable {X : Type}
namespace Outside
variable (O : Outside X)

def promptFile : World X := O.file
  [("ENTRY_NAMESPACE", Src.promptNamespace)]
  ([])

theorem prompt_checks : O.promptFile.checks = O.checks := rfl
theorem prompt_const (p : String) : O.promptFile.const p =
    match lookup p [("ENTRY_NAMESPACE", (.str "flip-prompt-message" : V X))] with
    | .some c => .some c | .none => if isText p then .some (.str (O.text p)) else .none := by
  by_cases h0 : "ENTRY_NAMESPACE" = p
  · subst h0; rfl
  simp only [promptFile, file, lookup, h0, ite_false]
theorem prompt_call (f : String) (as : List (V X)) : O.promptFile.call f as =
    match lookup f ([]) with | .some (r, W) => run W r as | .none => O.reach f as := rfl

theorem callbacks (deep : Rs → Env X → Res X (V X)) (vs : List (V X)) (env : Env X) (h : found "convert_callback" env = .none) :
    each (fun w => named O.promptFile deep "convert_callback" [w]) vs env = .ok (vs.map fun v => O.content "convert_callback" [v]) env :=
  O.each_content _ deep _ vs env rfl h (by funext as; rfl) fun _ => rfl

theorem inline_makes (p : Inline X) (sort : Int) : ∃ content, run O.promptFile Src.marshalInline [p.v, .int sort] =
    .ok (.some (entryV s!"flip-prompt-message-{p.id.getD "0"}" sort content)) ∧ showing content = {} := by
  unfold Src.marshalInline
  goes [prompt_call, prompt_const, prompt_checks, Inline.v, Rich.v, callbacks]
  exact some_of rfl (by glue) rfl

theorem relevance_makes (p : Relevance X) (sort : Int) : ∃ content, run O.promptFile Src.marshalRelevance [p.v, .int sort] =
    .ok (.some (entryV s!"flip-prompt-message-{p.id}" sort content)) ∧ showing content = {} := by
  unfold Src.marshalRelevance
  cases h : p.displayType <;> goes [prompt_call, prompt_const, prompt_checks, Relevance.v, Rich.v, Display.v, h, callbacks] <;>
    exact some_of rfl (by glue) rfl

theorem full_makes (c : Cover X) : ∃ v, run O.promptFile Src.marshalFullCover [c.v] = .ok (.some (.con "TimelineInstruction::ShowCover" v)) := by
  unfold Src.marshalFullCover
  goes [prompt_call, prompt_const, prompt_checks, Cover.v, callbacks]
  exact ⟨_, rfl⟩

theorem half_makes (c : Cover X) : ∃ v, run O.promptFile Src.marshalHalfCover [c.v] = .ok (.some (.con "TimelineInstruction::ShowCover" v)) := by
  unfold Src.marshalHalfCover
  goes [prompt_call, prompt_const, prompt_checks, Cover.v, callbacks, elim_else]
  exact ⟨_, rfl⟩

/-! `marshal_prompt` -/

def promptsFile : World X := O.file []
  [("marshal_inline_prompt", Src.marshalInline, O.promptFile), ("marshal_relevance_prompt", Src.marshalRelevance, O.promptFile),
   ("marshal_full_cover", Src.marshalFullCover, O.promptFile), ("marshal_half_cover", Src.marshalHalfCover, O.promptFile)]

/-- The name of the entry of a prompt. Covers have none: they become instructions. -/
def _root_.OutputProof.Injection.entryId : Injection X → Option String
  | .inline p => some s!"flip-prompt-message-{p.id.getD "0"}"
  | .relevance p => some s!"flip-prompt-message-{p.id}"
  | .full _ | .half _ => none

/-- What `marshal_prompt` gives for a decoded prompt. -/
def Prompted (sort : Int) (i : Injection X) (r : V X) : Prop := match i.entryId with
  | some id => ∃ c, r = .some (.con "PromptUrtResult::Entry" (entryV id sort c)) ∧ showing c = {}
  | none => ∃ v, r = .some (.con "PromptUrtResult::Instruction" (.con "TimelineInstruction::ShowCover" v))

theorem prompt_none (b e : V X) (sort : Int) (h : O.injection b = .error e) :
    run O.promptsFile Src.marshalPrompt [.struct "Prompt" [("injection", b)], .int sort] = .ok .none := by
  unfold Src.marshalPrompt
  goes [promptsFile, call_file, const_file, checks_file, h]

theorem prompt_makes (b : V X) (i : Injection X) (sort : Int) (h : O.injection b = .ok i) :
    ∃ r, run O.promptsFile Src.marshalPrompt [.struct "Prompt" [("injection", b)], .int sort] = .ok r ∧ Prompted sort i r := by
  unfold Src.marshalPrompt
  cases i with
  | inline p =>
    obtain ⟨c, e, s⟩ := O.inline_makes p sort
    goes [promptsFile, call_file, const_file, checks_file, h, Injection.v, e]
    exact ⟨_, rfl, c, rfl, s⟩
  | relevance p =>
    obtain ⟨c, e, s⟩ := O.relevance_makes p sort
    goes [promptsFile, call_file, const_file, checks_file, h, Injection.v, e]
    exact ⟨_, rfl, c, rfl, s⟩
  | full c =>
    obtain ⟨v, e⟩ := O.full_makes c
    goes [promptsFile, call_file, const_file, checks_file, h, Injection.v, e]
    exact ⟨_, rfl, v, rfl⟩
  | half c =>
    obtain ⟨v, e⟩ := O.half_makes c
    goes [promptsFile, call_file, const_file, checks_file, h, Injection.v, e]
    exact ⟨_, rfl, v, rfl⟩

end Outside
end OutputProof
