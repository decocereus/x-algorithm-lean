import OutputProof.Marshal

/-! The entry of Who to Follow, from the text of `wtf_marshaller.rs`. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

variable {X : Type}
namespace Outside
variable (O : Outside X)

def peopleFile : World X := O.file
  [("ENTRY_NAMESPACE_USER", Src.userNamespace), ("ENTRY_NAMESPACE_WTF", Src.wtfNamespace)]
  ([])

theorem people_checks : O.peopleFile.checks = O.checks := rfl
theorem people_const (p : String) : O.peopleFile.const p =
    match lookup p [("ENTRY_NAMESPACE_USER", (.str "user" : V X)), ("ENTRY_NAMESPACE_WTF", (.str "who-to-follow" : V X))] with
    | .some c => .some c | .none => if isText p then .some (.str (O.text p)) else .none := by
  by_cases h0 : "ENTRY_NAMESPACE_USER" = p
  · subst h0; rfl
  by_cases h1 : "ENTRY_NAMESPACE_WTF" = p
  · subst h1; rfl
  simp only [peopleFile, file, lookup, h0, h1, ite_false]
theorem people_call (f : String) (as : List (V X)) : O.peopleFile.call f as =
    match lookup f ([]) with | .some (r, W) => run W r as | .none => O.reach f as := rfl

theorem people_none (sort page : Int) (app : Int) :
    run O.peopleFile Src.marshalWtf [.struct "WhoToFollowModule" [("who_to_follow_response", .none)], .int sort, .int app, .int page] = .ok .none := by
  unfold Src.marshalWtf
  goes [people_call, people_const, people_checks]

/-- A module item that shows no post and no frame. -/
def Plain (b : V X) : Prop := ∃ item, fieldOf "item" b = .some item ∧ tweetOf item = none ∧ frameOf item = none

theorem plain_shows (items : List (V X)) (plain : ∀ b ∈ items, Plain b) (a b c d : V X) :
    showing (.con "TimelineEntryContent::TimelineModule" (.struct "TimelineModule"
      [("items", .list items), ("display_type", a), ("header", b), ("footer", c), ("client_event_info", d), ("feedback_info", .none),
       ("metadata", .none), ("show_more_behavior", .none)])) = {} := by
  have none_ : ∀ v ∈ items.filterMap (fieldOf "item"), tweetOf v = none ∧ frameOf v = none := fun v h => by
    obtain ⟨b, hb, e⟩ := List.mem_filterMap.1 h
    obtain ⟨item, e', t⟩ := plain b hb
    rw [e] at e'; cases e'; exact t
  show ({ tweets := (items.filterMap (fieldOf "item")).filterMap tweetOf, conversation := [],
          frame := (items.filterMap (fieldOf "item")).getLast?.bind frameOf } : Shown) = {}
  have t : (items.filterMap (fieldOf "item")).filterMap tweetOf = [] := List.filterMap_eq_nil_iff.2 fun v h => (none_ v h).1
  have l : (items.filterMap (fieldOf "item")).getLast?.bind frameOf = none := by
    cases e : (items.filterMap (fieldOf "item")).getLast? with
    | none => rfl
    | some v => exact (none_ v (List.mem_of_getLast? e)).2
  rw [t, l]

theorem people_makes (r : Persons X) (sort page : Int) (app : Int) :
    ∃ content, run O.peopleFile Src.marshalWtf [.struct "WhoToFollowModule" [("who_to_follow_response", .some r.v)], .int sort, .int app, .int page] =
      .ok (.some (entryV s!"who-to-follow-{page}" sort content)) ∧ showing content = {} := by
  unfold Src.marshalWtf
  goes [people_call, people_const, people_checks, Persons.v]
  generalize made : each _ (r.persons.map Person.v) _ = items
  obtain ⟨items, rfl, plain⟩ := each_exists' (P := Plain) made fun p _ => by
    cases h : p.contextType <;> goes [people_call, people_const, people_checks, Person.v, Context.v, h] <;>
      exact ⟨_, rfl, _, rfl, rfl, rfl⟩
  clear made
  rcases h : r.persons with _ | ⟨p, ps⟩ <;>
    goes [people_call, people_const, people_checks, List.map_nil, List.map_cons, List.head?_nil, List.head?_cons, Person.v] <;>
    refine some_of rfl (by glue) ?_ <;>
    exact plain_shows items plain _ _ _ _

end Outside
end OutputProof
