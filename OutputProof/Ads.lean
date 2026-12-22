import OutputProof.Marshal

/-! The entry of an ad, from the text of `ad_marshaller.rs`. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

variable {X : Type}
namespace Outside
variable (O : Outside X)

def adLeafFile : World X := O.file
  [("ENTRY_NAMESPACE_PROMOTED_TWEET", Src.promotedNamespace), ("ENTRY_NAMESPACE_RTB_IMAGE_AD", Src.rtbNamespace), ("ENTRY_NAMESPACE_HEADER_IMAGE_PROMPT_AD", Src.headerNamespace), ("DSP_IMPRESSION_PREAMBLE", Src.dspPreamble)]
  ([])

theorem adLeaf_checks : O.adLeafFile.checks = O.checks := rfl
theorem adLeaf_const (p : String) : O.adLeafFile.const p =
    match lookup p [("ENTRY_NAMESPACE_PROMOTED_TWEET", (.str "promoted-tweet" : V X)),
     ("ENTRY_NAMESPACE_RTB_IMAGE_AD", (.str "rtb-image-ad" : V X)),
     ("ENTRY_NAMESPACE_HEADER_IMAGE_PROMPT_AD", (.str "header-image-prompt-ad" : V X)),
     ("DSP_IMPRESSION_PREAMBLE", (.str "IS1:" : V X))] with
    | .some c => .some c | .none => if isText p then .some (.str (O.text p)) else .none := by
  by_cases h0 : "ENTRY_NAMESPACE_PROMOTED_TWEET" = p
  · subst h0; rfl
  by_cases h1 : "ENTRY_NAMESPACE_RTB_IMAGE_AD" = p
  · subst h1; rfl
  by_cases h2 : "ENTRY_NAMESPACE_HEADER_IMAGE_PROMPT_AD" = p
  · subst h2; rfl
  by_cases h3 : "DSP_IMPRESSION_PREAMBLE" = p
  · subst h3; rfl
  simp only [adLeafFile, file, lookup, h0, h1, h2, h3, ite_false]
theorem adLeaf_call (f : String) (as : List (V X)) : O.adLeafFile.call f as =
    match lookup f ([]) with | .some (r, W) => run W r as | .none => O.reach f as := rfl

def adFile : World X := O.file
  [("ENTRY_NAMESPACE_PROMOTED_TWEET", Src.promotedNamespace), ("ENTRY_NAMESPACE_RTB_IMAGE_AD", Src.rtbNamespace), ("ENTRY_NAMESPACE_HEADER_IMAGE_PROMPT_AD", Src.headerNamespace), ("DSP_IMPRESSION_PREAMBLE", Src.dspPreamble)]
  (("marshal_header_image_prompt_ad", Src.marshalHeaderAd, O.adLeafFile) :: ("marshal_ssp_ad", Src.marshalSspAd, O.adLeafFile) :: ("contextual_ref", Src.contextualRef, O.file [] []) :: O.helpers)

theorem ad_checks : O.adFile.checks = O.checks := rfl
theorem ad_const (p : String) : O.adFile.const p =
    match lookup p [("ENTRY_NAMESPACE_PROMOTED_TWEET", (.str "promoted-tweet" : V X)),
     ("ENTRY_NAMESPACE_RTB_IMAGE_AD", (.str "rtb-image-ad" : V X)),
     ("ENTRY_NAMESPACE_HEADER_IMAGE_PROMPT_AD", (.str "header-image-prompt-ad" : V X)),
     ("DSP_IMPRESSION_PREAMBLE", (.str "IS1:" : V X))] with
    | .some c => .some c | .none => if isText p then .some (.str (O.text p)) else .none := by
  by_cases h0 : "ENTRY_NAMESPACE_PROMOTED_TWEET" = p
  · subst h0; rfl
  by_cases h1 : "ENTRY_NAMESPACE_RTB_IMAGE_AD" = p
  · subst h1; rfl
  by_cases h2 : "ENTRY_NAMESPACE_HEADER_IMAGE_PROMPT_AD" = p
  · subst h2; rfl
  by_cases h3 : "DSP_IMPRESSION_PREAMBLE" = p
  · subst h3; rfl
  simp only [adFile, file, lookup, h0, h1, h2, h3, ite_false]
theorem ad_call (f : String) (as : List (V X)) : O.adFile.call f as =
    match lookup f (("marshal_header_image_prompt_ad", Src.marshalHeaderAd, O.adLeafFile) :: ("marshal_ssp_ad", Src.marshalSspAd, O.adLeafFile) :: ("contextual_ref", Src.contextualRef, O.file [] []) :: O.helpers) with | .some (r, W) => run W r as | .none => O.reach f as := rfl

theorem same_zero (a : Int) : same (X := X) (.int a) (.nat 0) = .some (Decidable.decide (a = 0)) := rfl
theorem elim_isSome {α : Type} (f : α → V X) (o : Option α) (s : Ans X) :
    elim (optV f o) (.ok (.bool false)) (fun _ => .ok (.bool true)) s = .ok (.bool o.isSome) := by cases o <;> rfl
theorem fieldOf_ad (f : String) (a : Ad X) : fieldOf f a.v = lookup f a.fields := rfl

theorem header_makes (a : Ad X) (h : Header X) (sort : Int) (rt : V X) (hex : String) :
    Makes (run O.adLeafFile Src.marshalHeaderAd [a.v, h.v, .int sort, rt, .str hex]) s!"header-image-prompt-ad-{hex}" sort {} := by
  unfold Src.marshalHeaderAd
  goes [adLeaf_call, adLeaf_const, adLeaf_checks, Header.v, ite_opt]
  exact makes_of rfl (by glue) rfl

theorem ssp_makes (a : Ad X) (sort : Int) (hex : String) :
    Makes (run O.adLeafFile Src.marshalSspAd [a.v, .int sort, .str hex]) s!"rtb-image-ad-{hex}" sort {} := by
  unfold Src.marshalSspAd
  goes [adLeaf_call, adLeaf_const, adLeaf_checks, fieldOf_ad, Ad.fields]
  exact makes_of rfl (by glue) rfl

/-- The entry ID of an ad. -/
def _root_.OutputProof.Ad.entryId (a : Ad X) : String :=
  if a.header.isSome then s!"header-image-prompt-ad-{a.hex}"
  else if a.postId = 0 ∧ a.rtb.isSome then s!"rtb-image-ad-{a.hex}"
  else s!"promoted-tweet-{a.postId}-{a.hex}"

theorem elim_bool {α : Type} (o : Option α) (b : Bool) (g : α → Bool) :
    (o.elim (.bool b) fun a => .bool (g a) : V X) = .bool (o.elim b g) := by cases o <;> rfl

theorem promoted_makes (a : Ad X) (sort : Int) (rt : V X) (h : a.header = none) (n : ¬(a.postId = 0 ∧ a.rtb.isSome)) :
    Makes (run O.adFile Src.marshalAd [a.v, .int sort, rt]) s!"promoted-tweet-{a.postId}-{a.hex}" sort {} := by
  have n' : (if a.postId = 0 then a.rtb.isSome else false) = false := by
    by_cases e : a.postId = 0
    · rw [ite_eq_left e]; simpa [e] using n
    · rw [ite_eq_right e]
  unfold Src.marshalAd
  goes [ad_call, ad_const, ad_checks, helpers, fieldOf_ad, Ad.fields, h, a.prints, same_zero, elim_isSome, n']
  rw [each_map _ pairV pairV _ _ (fun p _ => by goes [pairV])]
  goes [ad_call, ad_const, ad_checks, helpers, fieldOf_ad, Ad.fields, h, same_zero, elim_isSome, Preroll.v, elim_bool]
  rw [each_map _ pairV pairV _ _ (fun p _ => by goes [pairV])]
  goes [ad_call, ad_const, ad_checks, helpers, fieldOf_ad, Ad.fields, h, same_zero, elim_isSome, Preroll.v, elim_bool]
  cases q : a.preroll with
  | none =>
    goes [ad_call, ad_const, ad_checks, helpers]
    exact makes_of rfl (by glue) rfl
  | some i =>
    goes []
    rw [each_map _ _ (fun v : V X × V X × V X => .struct "VideoVariant" [("url", .some v.1), ("content_type", .some v.2.1), ("bitrate", .some v.2.2)])
      _ _ (fun p _ => by goes [])]
    goes [ad_call, ad_const, ad_checks, helpers, fieldOf_ad, Ad.fields]
    exact makes_of rfl (by glue) rfl

theorem ad_makes (a : Ad X) (sort : Int) (rt : V X) : Makes (run O.adFile Src.marshalAd [a.v, .int sort, rt]) a.entryId sort {} := by
  cases h : a.header with
  | some i =>
    obtain ⟨c, e, s⟩ := O.header_makes a i sort rt a.hex
    have e' : a.entryId = s!"header-image-prompt-ad-{a.hex}" := by simp [Ad.entryId, h]
    refine ⟨c, ?_, s⟩
    rw [e', ← e]
    unfold Src.marshalAd
    goes [ad_call, ad_const, ad_checks, helpers, fieldOf_ad, Ad.fields, h, a.prints, String.append_empty, e, optV]
  | none =>
    by_cases n : a.postId = 0 ∧ a.rtb.isSome
    · obtain ⟨c, e, s⟩ := O.ssp_makes a sort a.hex
      have e' : a.entryId = s!"rtb-image-ad-{a.hex}" := by simp [Ad.entryId, h, n]
      refine ⟨c, ?_, s⟩
      rw [e', ← e]
      unfold Src.marshalAd
      goes [ad_call, ad_const, ad_checks, helpers, fieldOf_ad, Ad.fields, h, a.prints, String.append_empty, same_zero, elim_isSome, e, n]
    · have e' : a.entryId = s!"promoted-tweet-{a.postId}-{a.hex}" := by simp [Ad.entryId, h, n]
      rw [e']
      exact O.promoted_makes a sort rt h n

end Outside
end OutputProof
