import GuardProof.Encode

/-! # A Rust value for each rule of the model, and one numbering of the labels -/
namespace GuardProof
open Visibility

mutual
/-- A condition written without names. -/
def plainCond : Cond → SCond
  | .leaf l => .leaf l | .all cs => .all (plainConds cs) | .any cs => .any (plainConds cs) | .no c => .no (plainCond c)
def plainConds : List Cond → List SCond | [] => [] | c :: cs => plainCond c :: plainConds cs
end
mutual
theorem plainCond_cond : (c : Cond) → (plainCond c).cond = c
  | .leaf _ => rfl
  | .all cs => by rw [plainCond, SCond.cond, plainConds_conds]
  | .any cs => by rw [plainCond, SCond.cond, plainConds_conds]
  | .no c => by rw [plainCond, SCond.cond, plainCond_cond]
theorem plainConds_conds : (cs : List Cond) → SCond.conds (plainConds cs) = cs
  | [] => rfl
  | c :: cs => by rw [plainConds, SCond.conds, plainCond_cond, plainConds_conds]
end
/-- Every rule of the model is written by some Rust value. -/
def written (r : Rule) : SRule := ⟨r, .tup [], plainCond r.cond, .tup [], plainCond_cond _⟩
/-- The labels that have a name in the model. -/
def namedLabels : List Label :=
  [.ABUSIVE, .BOUNCE, .BRAZIL_ELECTION_LEGAL, .BYSTANDER_ABUSIVE, .COPYPASTA_SPAM, .DOWNRANK_SPAM_REPLY,
   .DO_NOT_AMPLIFY, .DUPLICATE_CONTENT, .DUPLICATE_MENTION, .DYNAMIC_PRODUCT_AD, .FOR_EMERGENCY_USE_ONLY,
   .FOSNR_ABUSE, .FOSNR_ABUSE_INSULTS, .FOSNR_APPEAL_SUBMITTED, .FOSNR_CIVIC_INTEGRITY,
   .FOSNR_HATEFUL_CONDUCT, .FOSNR_VIOLENT_SPEECH, .GORE_AND_VIOLENCE, .GORE_AND_VIOLENCE_HIGH_PRECISION,
   .GORE_AND_VIOLENCE_REPORTED_HEURISTICS, .GORE_AND_VIOLENCE_TOPIC_HIGH_RECALL, .IPI_DEVELOPMENT_ONLY,
   .LOW_QUALITY, .MALICIOUS_URL, .MISINFO_CIVIC, .MISINFO_CRISIS, .MISINFO_GENERIC, .MISINFO_MEDICAL,
   .NSFW_CARD_IMAGE, .NSFW_HIGH_PRECISION, .NSFW_HIGH_RECALL, .NSFW_REPORTED_HEURISTICS, .NSFW_TEXT,
   .NSFW_TEXT_HIGH_PRECISION, .NSFW_VIDEO, .PDNA, .REGULATED_GOODS_GAMBLING, .RISKY_HIGH_VIZ_REPLY,
   .SEARCH_BLACKLIST, .SEARCH_BLACKLIST_HIGH_RECALL, .SMYTE_SPAM_TWEET, .SPAM, .SPAM_HIGH_RECALL,
   .UNTRUSTED_URL]
/-- One numbering of the post labels, and the way back. -/
def someCode : Label → Int | .other i => if i < 0 then i else i + 100 | l => l.ctorIdx
def ofCode (i : Int) : Label := if i < 0 then .other i else (namedLabels[i.toNat]?).getD (.other (i - 100))
theorem ofCode_someCode (l : Label) : ofCode (someCode l) = l := by
  cases l with
  | other i =>
    simp only [someCode]
    split
    · next h => simp only [ofCode, h, ite_true]
    · next h =>
      have a : ¬ i + 100 < 0 := by omega
      have b : namedLabels.length ≤ (i + 100).toNat := Nat.le_trans (by decide : _ ≤ 100) (by omega)
      rw [ofCode, ite_eq_right a, List.getElem?_eq_none b, Option.getD_none, Int.add_sub_cancel]
  | _ => rfl
def someWorld : World := ⟨someCode, fun a b h => by rw [← ofCode_someCode a, h, ofCode_someCode], true⟩

end GuardProof
