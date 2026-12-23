import OuterSourceProof.Decode
import SharedTimelineProof.Met
import NetworkProof.Feed

/-!
The seven texts in the join of For You.

`Runner.join_all` is any join that keeps the order of its futures. `FromText` says of it: if the future of one of the seven sources gave `r`, then the text of that source, inside the
text of `Source::run`, gives `r` for some answers of the clients. The clients may answer each call in another way. Nothing is said of a join that panics or never ends.
-/
namespace OuterSource
open Bridge (Rs)
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open StageProof (sourceCall)
open StageRunner (KeepsOrder Ensures inTurn inTurn_contract)
open ForYou

variable {X : Type}

/-! ## The sources of the constructor -/

def kinds : List Kind := [.ads, .who, .prompts, .push, .strato, .direct, .survey]
def kindOf (type : String) : Option Kind := kinds.find? fun k => k.type == type

/-- **After `ScoredPostsSource` the constructor lists these seven, in this order.** -/
theorem outer_sources : forYou.sources.tail.map (fun k => kindOf k.type) = kinds.map some := by decide +kernel

theorem known {k : Built} (m : k ∈ forYou.sources) (ne : k ≠ scoredPosts) : ∃ d, kindOf k.type = some d := by
  rw [SharedTimeline.for_you_bare.2.2.2.2] at m
  rcases List.mem_cons.1 m with rfl | m
  · exact absurd rfl ne
  · have a := List.mem_map_of_mem (f := fun k => kindOf k.type) m
    rw [outer_sources] at a
    obtain ⟨d, -, e⟩ := List.mem_map.1 a
    exact ⟨d, e.symm⟩

/-- `ScoredPostsSource` is none of them. -/
theorem not_first : kindOf scoredPosts.type = none := by decide +kernel

/-! ## What is assumed -/

/-- **If the join got `r` from one of the seven sources, the text of that source gives `r`**, for some clients. `T` is the table of texts. The join keeps the order of its futures. Only the
components that For You lists are meant, so nothing is asked of another one, also if its type has the same name. -/
def FromText (T : Kind → Rs) (D : Reads X) (s : Live X) : Prop := ∀ h, KeepsOrder (s.outerRun h).fetches.join fun v r =>
  ∀ q, ∀ k ∈ forYou.sources, ∀ d, v = sourceCall q k → kindOf k.type = some d → ∃ C h' t, D.runOf C (T d) q h' = .ok r t

variable {D : Reads X} {s : Live X}

/-- The answer of the join for one of the sources, in the model. For the sources of a request, `wired` follows from `hk`, so it can be left out. -/
theorem FromText.got (F : FromText Kind.text D s) {h : History X Built} {ks : List Built} {q : Query X} {h' t : StageProof.Trace (Query X) (FeedItem X) Built}
    {rs : List (Option (List (FeedItem X)))} (ran : (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs t) {i : Nat} {k : Built} {r : Option (List (FeedItem X))}
    (hk : ks[i]? = some k) (hr : rs[i]? = some r) {d : Kind} (hd : kindOf k.type = some d)
    (wired : k ∈ forYou.sources := by first | assumption | exact (List.mem_filter.1 (List.mem_of_getElem? (by assumption))).1) :
    ∃ C, (∃ l, d.reply C (D.asked q) = .gave (.ok l) ∧ r = some (l.map D.feed)) ∨ ∃ v, d.reply C (D.asked q) = .gave (.error v) ∧ r = none := by
  obtain ⟨C, _, _, e⟩ := (F h _ _ _ _ ran).2 i _ r (by rw [List.getElem?_map, hk]; rfl) hr q k wired d rfl hd
  rw [runOf_text] at e
  exact ⟨C, answer_ok D e⟩

/-- **`Passes.others` for the sources that are wired.** -/
theorem FromText.others (F : FromText Kind.text D s) (h : History X Built) (ks : List Built) (wired : ∀ k ∈ ks, k ∈ forYou.sources) (q : Query X)
    (h' : StageProof.Trace (Query X) (FeedItem X) Built) (rs : List (Option (List (FeedItem X)))) (ran : StageProof.Trace (Query X) (FeedItem X) Built)
    (e : (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran) :
    ∀ (i : Nat) k items, ks[i]? = some k → k ≠ scoredPosts → rs[i]? = some (some items) → ∀ x ∈ items, ∀ p, x.item ≠ .post p := by
  intro i k items hk ne hr x mx p
  obtain ⟨d, hd⟩ := known (wired k (List.mem_of_getElem? hk)) ne
  obtain ⟨C, ⟨l, -, e⟩ | ⟨_, -, e⟩⟩ := F.got e hk hr hd (wired k (List.mem_of_getElem? hk))
  · injection e with e
    subst e
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 mx
    exact feed_no_post D m p
  · cases e

/-- **`Passes.answers`.** It needs only that the join keeps its order. So it also follows from `Live.Sound`. -/
theorem answers_of {gave : History X Built → StageProof.Val (Query X) (FeedItem X) Built → Option (List (FeedItem X)) → Prop} (j : ∀ h, KeepsOrder (s.outerRun h).fetches.join (gave h))
    (h : History X Built) (ks : List Built) (q : Query X) (h' : StageProof.Trace (Query X) (FeedItem X) Built) (rs : List (Option (List (FeedItem X))))
    (ran : StageProof.Trace (Query X) (FeedItem X) Built) (e : (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran) : rs.length = ks.length := by
  simpa using (j h _ _ _ _ e).1

/-- **`NetworkProof.Passes.own`**, for components that answer from their texts. That list has the wired sources only. -/
theorem own {s : Site X} (F : ∀ h, ∀ k ∈ forYou.sources, ∀ d, kindOf k.type = some d → ∀ q, ∃ C h' t, D.runOf C d.text q h' = .ok ((s.outer h).source k q) t) :
    ∀ h, ∀ k ∈ forYou.sources.tail, ∀ q cs, (s.outer h).source k q = some cs → ∀ i ∈ cs, ∀ p, ¬ NetworkProof.IsPost i p := by
  intro h k mk q cs e i mi p is
  have ne : k ≠ scoredPosts := fun e => SharedTimeline.for_you_bare.2.2.2.1 (e ▸ mk)
  have wired : k ∈ forYou.sources := List.mem_of_mem_tail mk
  obtain ⟨d, hd⟩ := known wired ne
  obtain ⟨C, _, _, ran⟩ := F h k wired d hd q
  rw [runOf_text, e] at ran
  rcases answer_ok D ran with ⟨l, -, e⟩ | ⟨_, -, e⟩
  · injection e with e
    subst e
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 mi
    obtain ⟨p, hp, -⟩ := is
    exact feed_no_post D m p hp
  · cases e

end OuterSource
