import FullPostFeedProof.Feed
import OuterCompositionProof.Finished
import PhoenixSelectionProof.Met

/-!
The requests of `PhoenixSelectionProof.Examples` behind the For You server of `OuterComposition.Example`.

Phoenix is X's parsed `execute_stages` with the parsed constructor, all 27 filters and the parsed selector. For You has its parsed runner, sources, filters and selector. The posts, the clients and the
answers of the services are made up. No scorer is on, so the posts come with their scores.

**The posts are fixed by the case.** They do not depend on the viewer or on the message, and the query of Phoenix is that of the case, not one made from the request.
-/
namespace FullPostFeed.Example
open ServerProof (Feed History tweets)
open WiringProof (Built)
open PathProof
open OutputProof.Linked (Held Rest)
open SharedTimeline (Links)
open FiveProof (Whole Selected)
open EarlySelectionProof (Settled)
open LateSelectionProof (Late)
open LateSelectionProof.Examples (V idOf)
open PhoenixSelectionProof (Answered)
open PhoenixSelectionProof.Examples (Case Row ran_ through through_is holds)
open OuterComposition.Example (Z Thing U forms message caller postsIn posts_in)

/-! ## Phoenix -/

/-- A whole number in the field `f`, or 0. -/
def number (f : String) (v : V) : Nat := match Bridge.fieldV f v with | some (.int _ n) => n.toNat | _ => 0
/-- An optional one. -/
def optional (f : String) (v : V) : Option Nat := match Bridge.fieldV f v with | some (.some (.int _ n)) => some n.toNat | _ => none

/-- **What the server reads of a full post**: its id, its author and the post that it reposts. The verdict is made up, since no hydrator writes one in these runs. All other fields are left out. -/
def seen (v : V) : ForYou.Entry.Candidate :=
  { tweetId := idOf v, authorId := number "author_id" v, retweetedTweetId := optional "retweeted_tweet_id" v, brandSafetyVerdict := some 1 }

variable {A : Type}

/-- **The components of the case**, the same at each moment. -/
def full (c : Case) : Full (AttachProof.Query Float) V A where
  flag _ _ _ := true
  leaves _ := PhoenixSelectionProof.Examples.live c
  fetches _ := PhoenixSelectionProof.Examples.fetches c
  query _ := PhoenixSelectionProof.Examples.query c
  part _ := PhoenixSelectionProof.Examples.part c
  sched _ _ := { unstable := RunnerComposition.sortKeys }
  dropped _ _ := false
  sorts _ := PhoenixSelectionProof.Examples.sorts c
  enter _ _ := c.query
  back q _ := q
  read := seen

/-- Its run is the one that `PhoenixSelection` is about. -/
theorem same_run (c : Case) (h : History (Held A) Built) (q : ServerProof.Query (Held A)) : (full c).run h q = ran_ c := rfl

/-- **What `PhoenixSelection` proves of a finished run** with the response `r₀`: from the posts of the case through the 22 early filters (`Settled`), the 50 places (`Selected`) and the five late filters
to the response (`Answered`). -/
def Traced (c : Case) (r₀ : Delivery.Result (AttachProof.Query Float) V) : Prop :=
  (∃ t₀, ran_ c = .ok (StageProof.ResponseV r₀, []) t₀) ∧
  ∃ (ws final order : List (Whole Float)) (hs : List (Late Float)), Settled (c.rows.map Row.whole) ws ∧ Selected c.outer c.rules.request final order ∧
    Answered c.outer.fm c.rules (fun _ => 0) (c.rows.map Row.whole) ws final order hs ∧ (c.rules.result c.outer.fm hs).map Late.id = r₀.selected.map idOf

/-- **The ordinary posts of a feed whose Phoenix is that of the case.** They are from one finished run on full posts, and no id is there twice. -/
theorem feed_traced (c : Case) (n : c.rows.length < 999) {U : Rest A} {s : Live (Held A)} {h t : History (Held A) Built} {f : Feed (Held A)} {q : ServerProof.Query (Held A)}
    {r₀ : Delivery.Result (AttachProof.Query Float) V} (R : FromRun U (full c) s h t f q r₀) :
    Traced c r₀ ∧ (tweets f.items).Nodup ∧ (∀ i ∈ tweets f.items, i ∈ r₀.selected.map idOf) ∧ (tweets f.items).length ≤ r₀.selected.length := by
  obtain ⟨v, t₀, ran⟩ := R.ran
  have ran : ran_ c = .ok (StageProof.ResponseV r₀, []) t₀ := ran
  have count : ∀ i, (tweets f.items).count i ≤ (r₀.selected.map idOf).count i := R.count
  obtain ⟨ws, final, order, hs, settled, chose, answered, ids⟩ := holds c n (through_is c ran rfl)
  have ids : (c.rules.result c.outer.fm hs).map Late.id = r₀.selected.map idOf := ids
  have once : (r₀.selected.map idOf).Nodup := by rw [← ids]; exact answered.ids
  refine ⟨⟨⟨t₀, ran⟩, ws, final, order, hs, settled, chose, answered, ids⟩, List.nodup_iff_count.2 fun i => Nat.le_trans (count i) (List.nodup_iff_count.1 once i), fun i m => ?_, R.fewer⟩
  exact List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 m) (count i))

/-! ## For You -/

/-- The clients of For You: one prompt, no ads, and a pushed post that the service does not know. -/
def around : OuterComposition.Example.Case := { look := .missing, ads := [] }

/-- **The server**: that of `OuterComposition.Example`, with `P` as its Phoenix. -/
def server (P : Stage Z) : Live Z :=
  OuterComposition.assembled (fun _ => OuterComposition.Example.world around) (fun _ _ => OuterComposition.Example.clients around) 1000 (wire P (OuterComposition.Example.base around))

/-- **It meets every assumption of `request_from_run`**, for any `P`. -/
theorem met (P : Stage Z) : Links U (server P) ∧ Sound P (server P) ∧ OuterComposition.FromTexts forms (fun _ => OuterComposition.Example.world around) (server P) := by
  have d := (OuterComposition.Example.base_sound around).1
  have w : Sound P (wire P (OuterComposition.Example.base around)) := wire_sound d.outer d.outerSorts
  exact ⟨rfl, assembled_keep w, OuterComposition.assembled_texts fun _ => OuterComposition.on_texts (OuterComposition.Example.agrees around)⟩

/-- `get_for_you_feed` from its text, with `P` as Phoenix. `id` is the pushed post, and 0 is none. -/
def answer (P : Stage Z) (id : Nat) :=
  OuterComposition.ends U .plain [] (ServerProof.run ((server P).server.world 6) Method.plain.text
    [(server P).server.server, ServerProof.requestV caller (some (message id)) (Method.plain.given [])] [])

/-- The ids of the ordinary posts in its response. -/
def posts (P : Stage Z) (id : Nat) : Option (List Nat) := match answer P id with | .ok (v, _) _ => postsIn v | _ => none

/-- **If the response has the posts `ids`, and there are any, then they are from one run**, for any Phoenix on full posts. Nothing here is about a second computation: `FromRun` speaks of the run that
this very request waited for. -/
theorem shown {Q C : Type} (c : Full Q C Thing) {id : Nat} {ids : List Nat} (some_ : ids ≠ []) (e : posts c.stages id = some ids) :
    ∃ v outs t f, answer c.stages id = .ok (v, outs) t ∧ v = .ok (ServerProof.respondV (Method.plain.header (server c.stages).server caller) (ServerProof.feedMessage f)) ∧
      tweets f.items = ids ∧ ∃ h t₁ q r₀, FromRun U c (server c.stages) h t₁ f q r₀ := by
  unfold posts at e
  split at e
  · next v outs t done =>
    obtain ⟨link, d, T⟩ := met c.stages
    rcases request_from_run U c link d T .plain 0 caller (some (message id)) [] done with ⟨err, rfl, -⟩ | ⟨p', q₀, f, t₀, t₁, t₂, got, from_⟩
    · cases e
    · have shows : v = .ok (ServerProof.respondV (Method.plain.header (server c.stages).server caller) (ServerProof.feedMessage f)) := got.shows_.1
      have e : postsIn v = some ids := e
      rw [shows, posts_in] at e
      have e := Option.some.inj e
      rcases from_ with none_ | ⟨q, r₀, R⟩
      · exact absurd (e.symm.trans none_) some_
      · exact ⟨v, outs, t, f, done, shows, e, _, t₁, q, r₀, R⟩
  · cases e

/-- The same for a case of `PhoenixSelection`, with what is proved of its run. -/
theorem shown_from_run (c : Case) (n : c.rows.length < 999) {id : Nat} {ids : List Nat} (some_ : ids ≠ []) (e : posts (full c).stages id = some ids) :
    ∃ v outs t f, answer (full c).stages id = .ok (v, outs) t ∧ v = .ok (ServerProof.respondV (Method.plain.header (server (full c).stages).server caller) (ServerProof.feedMessage f)) ∧
      tweets f.items = ids ∧ ∃ h t₁ q r₀, FromRun U (full c) (server (full c).stages) h t₁ f q r₀ ∧ Traced c r₀ ∧ ids.Nodup ∧ ∀ i ∈ ids, i ∈ r₀.selected.map idOf := by
  obtain ⟨v, outs, t, f, done, shows, e, h, t₁, q, r₀, R⟩ := shown (full c) some_ e
  obtain ⟨traced, once, mem, -⟩ := feed_traced c n R
  exact ⟨v, outs, t, f, done, shows, e, h, t₁, q, r₀, R, traced, e ▸ once, e ▸ mem⟩

/-! ## Altered servers, for the negative controls -/

/-- A server that hands on what the filters removed, in place of what was selected. It is not X's. -/
def removed (P : Stage Z) : Stage Z := fun q h => match P q h with
  | .ok f t => .ok { f with selected := f.filtered } t
  | o => o

end FullPostFeed.Example
