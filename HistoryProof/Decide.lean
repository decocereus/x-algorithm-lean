import HistoryProof.Write
import FieldProof.Served

/-!
From the raw history to the decision of the filter.

`FieldProof.served_decides` has the two helpers as inputs. `textHelpers` puts the runs of their texts there. `history_decides` then speaks of the history as
the storage returned it.
-/
namespace HistoryProof
open Bridge hiding asU64
open FieldProof (Helpers Says lookedUp servedAnswer servedFilter)
open ServerProof (V)
variable {F X : Type}

/-! ## The models that existed before -/

/-- The same in the form of `FieldProof.recentIds` and `FieldProof.eligible`, the models by hand. -/
def Response.batch (r : Response) : FieldProof.Batch :=
  ⟨r.time, r.entries.map fun e => (e.kind, (e.ids.getD []).map fun i => (i.tweet, i.source))⟩

/-- **`recentIds` of `FieldProof/Served.lean`, written by hand, is what the text computes.** -/
theorem recent_model (h : List Response) (now : Int) (minutes max : Nat) :
    recentList h now minutes max = FieldProof.recentIds (h.map Response.batch) now minutes max := by
  have f : (h.map Response.batch).filter (fun b => b.time.any fun t => decide (now - minutes * 60000 ≤ t)) = (h.filter (inWindow now minutes)).map Response.batch := by
    rw [List.filter_map]; rfl
  have s : ((h.filter (inWindow now minutes)).map Response.batch).mergeSort (fun a b => decide (b.time.getD 0 ≤ a.time.getD 0)) =
      ((h.filter (inWindow now minutes)).mergeSort newer).map Response.batch := by
    refine (List.map_mergeSort fun a ha b hb => ?_).symm
    have wa := (List.mem_filter.1 ha).2
    have wb := (List.mem_filter.1 hb).2
    obtain ⟨ta, ea⟩ := a
    obtain ⟨tb, eb⟩ := b
    cases ta <;> cases tb <;> first | (simp [inWindow] at wa; done) | (simp [inWindow] at wb; done) | rfl
  have l : ∀ r : Response, r.list = ((r.batch.entries.filter (·.1 != "EntityIdType::VIDEO_CAROUSEL_MODULE")).flatMap fun e => e.2.flatMap fun p => (p.1.toList ++ p.2.toList).map asU64) := by
    intro r
    simp only [Response.list, Response.batch, List.filter_map, List.flatMap_map, Function.comp_def]
    rfl
  rw [FieldProof.recentIds, f, s, List.flatMap_map, recentList]
  exact congrArg (fun g => List.take max (List.flatMap g _)) (funext l)

/-- **So is `eligible`**, as long as the time that has passed is an `i64`. -/
theorem eligible_model (h : List Response) (kind : String) (gap now : Int) :
    FieldProof.eligible (h.map Response.batch) kind gap now = match lastTime h kind with
      | .none => true
      | .some t => decide (gap ≤ now - t) := by
  have : (((h.map Response.batch).filter (·.entries.any (·.1 == kind))).filterMap (·.time)).max? = lastTime h kind := by
    rw [lastTime, List.filter_map, List.filterMap_map]
    simp only [Function.comp_def, Response.batch, List.any_map]
  rw [FieldProof.eligible, this]
  cases lastTime h kind <;> rfl

/-! ## The runs as helpers -/

def optT : Option Int → V X
  | .none => .none
  | .some t => .some (.int t)
def Ids.v (i : Ids) : V X := .tup [optT i.tweet, optT i.source]
def Entry.v (e : Entry) : V X := .tup [.str e.kind, match e.ids with | .none => .none | .some is => .some (.list (is.map Ids.v))]
/-- A response of the history as a value of `ServerProof`, which only hands it on. -/
def Response.v (r : Response) : V X := .tup [optT r.time, .list (r.entries.map Entry.v)]

def ofT : V X → Option Int
  | .some (.int t) => .some t
  | _ => .none
def idsOf : V X → Ids
  | .tup [a, b] => ⟨ofT a, ofT b⟩
  | _ => ⟨.none, .none⟩
def entryOf : V X → Entry
  | .tup [.str k, .some (.list is)] => ⟨k, .some (is.map idsOf)⟩
  | .tup [.str k, _] => ⟨k, .none⟩
  | _ => ⟨"", .none⟩
def responseOf : V X → Response
  | .tup [t, .list es] => ⟨ofT t, es.map entryOf⟩
  | _ => ⟨.none, []⟩

theorem ofT_optT (t : Option Int) : ofT (optT t : V X) = t := by cases t <;> rfl
theorem ids_back (i : Ids) : idsOf (i.v : V X) = i := by simp only [Ids.v, idsOf, ofT_optT]
theorem entry_back (e : Entry) : entryOf (e.v : V X) = e := by
  obtain ⟨k, is⟩ := e
  cases is with
  | none => rfl
  | some is => simp only [Entry.v, entryOf, List.map_map]; rw [show (idsOf ∘ (Ids.v : Ids → V X)) = id from funext ids_back, List.map_id]
theorem response_back (r : Response) : responseOf (r.v : V X) = r := by
  simp only [Response.v, responseOf, ofT_optT, List.map_map]
  rw [show (entryOf ∘ (Entry.v : Entry → V X)) = id from funext entry_back, List.map_id]
theorem history_back (h : List Response) : (h.map (Response.v (X := X))).map responseOf = h := by
  rw [List.map_map, show (responseOf ∘ (Response.v : Response → V X)) = id from funext response_back, List.map_id]

def numbers : Res F (Val F) → List Nat
  | .ok (.list vs) _ => (vs.mapM asU64V).getD []
  | _ => []
def yes : Res F (Val F) → Bool
  | .ok (.bool b) _ => b
  | _ => false

/-- What the switches of the lookup say. -/
structure Settings where
  minutes : Nat := 10
  max : Nat := 100
  cross : Bool := false
  followHours : Nat := 30
  surveyMinutes : Nat := 1440
  carouselMinutes : Nat := 60

/-- `Helpers` with **the runs of the two published texts**. A run that panics gives the empty list here: `history_decides` excludes that by the range of the time. -/
def textHelpers (fm : FloatModel F) (platform : Int → V X) (timeline : V X → V X) (S : Settings) : Helpers X where
  platform := platform
  timeline := timeline
  recent vs now minutes max := numbers (recentOutcome fm Src.recentlyServedIds (vs.map responseOf) now minutes max)
  eligible vs kind gap now := yes (eligibleOutcome fm Src.isModuleEligible (vs.map responseOf) kind gap now)
  duration := S.minutes
  number := S.max
  followHours := S.followHours
  surveyMinutes := S.surveyMinutes
  carouselMinutes := S.carouselMinutes

/-- The start of the window is an `i64`. It is for every real time: `minutes` is a `u32`. -/
def InRange (now : Int) (minutes : Nat) : Prop := -2 ^ 63 ≤ now - minutes * 60000 ∧ now - minutes * 60000 < 2 ^ 63

theorem recent_helper (fm : FloatModel F) (platform : Int → V X) (timeline : V X → V X) (S : Settings) (h : List Response) (now : Int) (u : S.minutes < 2 ^ 32)
    (fit : InRange now S.minutes) : (textHelpers fm platform timeline S).recent (h.map Response.v) now S.minutes S.max = recentList h now S.minutes S.max := by
  have o := (recent_outcome fm h now S.minutes S.max u).1 fit
  have n : ∀ l : List Nat, numbers (.ok (listV (u64 (F := F)) l) []) = l := by
    intro l
    simp only [numbers, listV, mapM_nat, Option.getD_some]
  simp only [textHelpers]
  rw [history_back, o, n]

/-- The history of the other platforms that counts: none with the switch at `false`. `other_outcome` says that the third text gives this. -/
def elsewhere (cross : Bool) (platform : Int → Int) (scan : Int → Scan) (own : Int) : List Response := if cross then otherList platform scan own else []

theorem elsewhere_text (fm : FloatModel F) (platform : Int → Int) (scan : Nat → String → Int → Int → Scan) (receiver cross : Bool) (user : Nat) (now : Int) (timeline : String) (own : Int)
    (minutes : Nat) (u : minutes < 2 ^ 32) (fit : InRange now minutes) :
    otherOutcome fm platform scan receiver cross Src.otherPlatformRecent user now timeline own minutes =
      .ok (listV Response.enc (elsewhere cross platform (fun p => scan user timeline p (now - minutes * 60000)) own)) [] := by
  have o := other_outcome fm platform scan receiver user now timeline own minutes u
  cases cross
  · exact o.1
  · exact o.2.1 fit

/-- The post, its original or its direct parent is in the list. -/
def blocked (ids : List Nat) (c : Cand F) : Bool := (related c).any ids.contains

open NetworkProof WiringProof in
/-- **From the raw history to keep or drop.** `es` is what the storage returned for this platform, `scan` what it returned for the others.
The three helpers, `hydrate` and the filter are the published text. -/
theorem history_decides {C D : Type} {W : Works (ServerProof.Query X) C} {O : Works (ServerProof.Query X) D} {o : Wiring} (mo : o = forYou ∨ o = rankedFollowing)
    (fo : Follows O o) (f : Follows W phoenix) (switches : O.AtDefaults ∧ W.AtDefaults) {k g : Built} (hk : k ∈ o.query) (type : k.type = "ServedHistoryQueryHydrator")
    (hg : g ∈ phoenix.filters) (gate : g.type = "PreviouslyServedPostsFilter") {d q : ServerProof.Query X} (fm : FloatModel F) {place : Int → V X} {line : V X → V X}
    {S : Settings} (u : S.minutes < 2 ^ 32) (fit : InRange q.requestTimeMs S.minutes) {own : ServerProof.Remote (V X)} {ms' : Nat} {late' : Bool}
    {platform : Int → Int} {scan : Int → Scan} {here : Int}
    (text : Says (lookedUp d (textHelpers fm place line S) own (.returns ms' late' (.list ((elsewhere S.cross platform scan here).map Response.v))) q) ((O.query k).hydrate q))
    (b : Bridge.Query F) (cs : List (Cand F)) :
    let read := (W.pipeline phoenix).query ((O.pipeline o).query q)
    b.served_ids = read.servedIds → W.on g read = true ∧
      (∀ ms late e, own = .returns ms late (.err (.str e)) → servedFilter fm b cs = some (keeps (fun c => !blocked q.servedIds c) cs)) ∧
      ∀ ms late es, own = .returns ms late (.ok (.list (es.map Response.v))) → servedFilter fm b cs =
        some (keeps (fun c => !blocked (recentList (es ++ elsewhere S.cross platform scan here) q.requestTimeMs S.minutes S.max) c) cs) := by
  intro read same
  obtain ⟨on, bad, good⟩ := FieldProof.served_decides mo fo f switches hk type hg gate text fm b cs same
  refine ⟨on, bad, fun ms late es is => ?_⟩
  have g := good ms late _ is
  rw [← List.map_append] at g
  rw [show (textHelpers fm place line S).duration = S.minutes from rfl, show (textHelpers fm place line S).number = S.max from rfl, recent_helper fm place line S _ _ u fit] at g
  exact g

end HistoryProof
