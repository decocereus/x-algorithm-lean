import VisibilityTransferProof.Hydrators

/-!
# The premises can be met, and what is refused

One post with any earlier action and flag, and three made-up clients: one fails, one has no entry, one says `Drop`. These are worlds of the model. They say nothing about what
X's clients answer.
-/
namespace VisibilityTransfer
open TimelineProof (World Val Cand optAct optBool encAct)
open FilterMissing (Reads broken forYouReply followingReply)
set_option autoImplicit false

/-- Post 1, which holds `p`. -/
def post (p : Shown) : Cand :=
  { id := 1, inNetwork := some true, rest := [("visibility_action", optAct p.1), ("visibility_reason", .none), ("drop_ancillary_posts", optBool p.2)] }

theorem post_reads (p : Shown) : Reads (post p).enc p.1 p.2 := ⟨(post p).fields, rfl, ⟨rfl, ⟨.none, rfl⟩, rfl⟩⟩

/-- **The premise on the earlier values can be met with every action and flag.** -/
theorem post_looks (p : Shown) : ([post p].map Cand.enc).map look = [p].map some :=
  congrArg (fun x : Option Shown => [x]) (look_iff.mpr (post_reads p))

/-- A client that has no entry for any post. -/
def silent : World := { broken with ask := fun _ _ _ _ _ => [] }
/-- A client that says `Drop` for every post. -/
def dropping : World := { broken with ask := fun _ is _ _ _ => is.map fun i => (i, .ok .Drop .none) }

/-- **Failed, no entry and answered are three different things**, for every earlier pair and in both hydrators. -/
theorem three_answers (p : Shown) :
    settledAll (forYouReply broken .none .none 0 false [] [] [post p]) [post p] [p] = [p] ∧
    settledAll (followingReply broken .none .none 0 false [] [] [post p]) [post p] [p] = [p] ∧
    settledAll (forYouReply silent .none .none 0 false [] [] [post p]) [post p] [p] = [(none, some false)] ∧
    settledAll (followingReply silent .none .none 0 false [] [] [post p]) [post p] [p] = [(none, some false)] ∧
    settledAll (forYouReply dropping .none .none 0 false [] [] [post p]) [post p] [p] = [(some .Drop, some false)] ∧
    settledAll (followingReply dropping .none .none 0 false [] [] [post p]) [post p] [p] = [(some .Drop, some false)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A `PostCandidate` with these three values. -/
def raw (a r d : Val) : Val := .struct "PostCandidate" [("visibility_action", a), ("visibility_reason", r), ("drop_ancillary_posts", d)]

/-- **Values that are refused**: not a post, a post without a flag, without a reason, an action that is not in an `Option`, an unknown one, a `Drop` without its data, an `Allow`
with data, and a flag that is not a Boolean. The last line is the control: the same post, written correctly, is read. -/
theorem refuses_malformed :
    look (.nat 1) = none ∧
    look (.struct "Post" [("visibility_action", .none), ("visibility_reason", .none), ("drop_ancillary_posts", .none)]) = none ∧
    look (.struct "PostCandidate" [("visibility_action", .none), ("visibility_reason", .none)]) = none ∧
    look (.struct "PostCandidate" [("visibility_action", .none), ("drop_ancillary_posts", .none)]) = none ∧
    look (raw (encAct .Allow) .none .none) = none ∧
    look (raw (.some (.ctor "Action::Hide" [])) .none .none) = none ∧
    look (raw (.some (.ctor "Action::Drop" [])) .none .none) = none ∧
    look (raw (.some (.ctor "Action::Allow" [.nat 1])) .none .none) = none ∧
    look (raw .none .none (.some (.str "true"))) = none ∧
    look (raw (optAct (some .Drop)) .none (optBool (some true))) = some (some .Drop, some true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end VisibilityTransfer
