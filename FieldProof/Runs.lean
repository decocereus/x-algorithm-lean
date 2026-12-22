import FieldProof.Example

/-! What the kernel gets for the requests and stages of `FieldProof.Example`. -/
namespace FieldProof.Example
open ServerProof NetworkProof WiringProof PathProof
open ForYou
open NetworkProof.Example (blank five Got)

/-- The history is there and has the post 2. It takes the place of what the client said. -/
theorem from_history : ask (some [2]) shown = .posts [101, 140, 150] := by decide +kernel
/-- **The hydrator fails: the list of the client counts**, so post 1 is dropped. The default would be an empty list. -/
theorem failed : ask none shown = .posts [102, 140, 150] := by decide +kernel
/-- **The history is empty: nothing is dropped.** This is an `Ok` with the default. -/
theorem empty : ask (some []) shown = .posts [101, 102, 140, 150] := by decide +kernel
/-- Without a list from the client a failure and an empty history give the same. -/
theorem failed_alone : ask none five = .posts [101, 102, 140, 150] := by decide +kernel

/-- **`video_carousel_hidden` after a failure is what another hydrator says.** Two answer `false` and `true`, and the third one fails. -/
theorem hidden_after_failure : get ["video_carousel_hidden"] (((busy X fun t => if t = "VideoCarouselSeeLessOftenQueryHydrator" then .error "down" else
    if t = "VideoCarouselBackoffQueryHydrator" then .ok (hidden false) else if t = "VideoCarouselBackoffScheduleQueryHydrator" then .ok (hidden true)
    else .error "down").pipeline phoenix).query blank) = .bool true := by computes

/-- `AdsUserStateQueryHydrator` of For You found the demographics 7. -/
def ads : Query X := (((busy (FeedItem X) fun t => if t = "AdsUserStateQueryHydrator" then .ok { blank with hidden.userDemographics := .some (.nat 7) }
  else .error "down").pipeline forYou).query blank)

/-- **`UserDemographicsQueryHydrator` of Phoenix fails: the value from For You stays.** -/
theorem demographics_after_failure : get ["user_demographics"] (((busy X fun _ => .error "down").pipeline phoenix).query ads) = .some (.nat 7) := by computes

/-- It finds none: the value is gone. -/
theorem demographics_after_none : get ["user_demographics"] (((busy X fun t => if t = "UserDemographicsQueryHydrator" then .ok blank else .error "down").pipeline
    phoenix).query ads) = .none := by computes

end FieldProof.Example
