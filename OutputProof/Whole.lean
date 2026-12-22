import OutputProof.Timeline

/-! The rest of `make_urt_timeline`: sort indexes, cursors and the response. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64 enc)
open ForYou

variable {X : Type}

/-- `Entry.place` for rows. -/
def placeRows (init : Int) : List (Row X) → List (Row X)
  | [] => []
  | w :: ws => { w with sort := init } :: placeRows (init - 1) ws

theorem placeRows_length (rows : List (Row X)) : ∀ init, (placeRows init rows).length = rows.length := by
  induction rows with
  | nil => exact fun _ => rfl
  | cons w ws ih => exact fun init => by simp [placeRows, ih]

theorem ends (rows : List (Row X)) (init : Int) : Outside.Ends init ((placeRows init rows).map Row.v) := by
  cases rows with
  | nil => exact .inl rfl
  | cons w ws =>
    refine .inr ⟨w.id, w.content, ?_⟩
    have last (ws : List (Row X)) : ∀ (w : Row X) (init : Int), ∃ j d, ((placeRows init (w :: ws)).map Row.v).getLast? = some (entryV j (init - ws.length) d) := by
      induction ws with
      | nil => exact fun w init => ⟨w.id, w.content, by simp [placeRows, Row.v]⟩
      | cons u us ih =>
        intro w init
        obtain ⟨j, d, h⟩ := ih u (init - 1)
        refine ⟨j, d, ?_⟩
        rw [placeRows, List.map_cons, placeRows, List.map_cons, List.getLast?_cons_cons]
        rw [placeRows, List.map_cons] at h
        rw [h]
        simp only [List.length_cons]
        congr 2
        omega
    obtain ⟨j, d, h⟩ := last ws w init
    refine ⟨j, d, rfl, ?_⟩
    rw [h, List.length_map, placeRows_length]
    simp only [List.length_cons]
    congr 2
    omega

namespace Outside
variable (O : Outside X)

def sortText : Rs := front 1 (back 7 timelineBody)
def sortBody : Rs := match sortText with | .cons (.forE _ _ b) _ => b | _ => .nil
theorem sort_text : sortText = .cons (.forE (.tup (.cons (.var "i") (.cons (.var "entry") .nil)))
    (.mcall (.mcall (.var "entries") "iter_mut" .nil .nil) "enumerate" .nil .nil) sortBody) .nil := rfl

variable (deep : Rs → Env X → Res X (V X)) (r : Asked) (items : List (Placed X))

theorem wrap_small (n : Nat) (h : n < 2 ^ 63) : wrap64 n = n := by rw [wrap_i64 n (by omega), Entry.i64, ite_eq_left h]
theorem plus_nats (c : Bool) (a b : Nat) : plus (X := X) c (.nat a) (.nat b) = .ok (.nat (a + b)) := rfl
theorem minus_int (c : Bool) (a b : Int) : minus (X := X) c (.int a) (.int b) = OutputProof.i64 c (a - b) := rfl

/-- One round of the loop that numbers the entries. -/
theorem sort_round (w : Row X) (init : Int) (env : Env X) (h : lookup "initial_sort_index" env = .some (.int init)) (k : Nat) (short : k < 2 ^ 63)
    (f : fits (init - k) = true) : eval O.timelineFile deep sortBody (("entry", w.v) :: ("i", .nat k) :: env) =
      .ok .unit (("entry", ({ w with sort := init - k } : Row X).v) :: ("i", .nat k) :: env) := by
  simp only [sortBody, sortText, timelineBody, Src.makeUrtTimeline, front, back]
  goes [Row.v, entryV, h, wrap_small k short, minus_int, i64_fits, f]

theorem sorts_run (rows : List (Row X)) (init : Int) (env : Env X) (h : lookup "initial_sort_index" env = .some (.int init)) :
    ∀ k : Nat, k + rows.length < 2 ^ 63 → (∀ j, k ≤ j → j < k + rows.length → fits (init - j) = true) →
    rounds "i" "entry" (eval O.timelineFile deep sortBody) k (rows.map Row.v) env = .ok ((placeRows (init - k) rows).map Row.v) env := by
  induction rows with
  | nil => exact fun _ _ _ => rfl
  | cons w ws ih =>
    intro k short all
    rw [List.length_cons] at short all
    have step := ih (k + 1) (by omega) fun j a b => all j (by omega) (by omega)
    rw [show init - (k + 1 : Nat) = init - k - 1 by omega] at step
    simp only [List.map_cons, rounds, placeRows, O.sort_round deep w init env h k (by omega) (all k (Nat.le_refl k) (by omega)), ok_bind, leave,
      List.length_cons, show env.length + 1 + 1 - (env.length + 2) = 0 by omega, show env.length + 1 + 1 - env.length = 2 by omega, List.drop_zero,
      List.drop_succ_cons, lookup, ite_true, orStuck_some, step]

/-- The statement with the loop. -/
theorem sort_run (rows : List (Row X)) (acts ins : List (V X)) (last : Option String) (short : rows.length < 2 ^ 63)
    (all : ∀ j, j < rows.length → fits (Entry.initialSortIndex O.now r.cursor - (j : Nat)) = true) :
    seq O.timelineFile deep sortText (("entries", .list (rows.map Row.v)) :: O.readEnv r items acts ins last) =
      .ok .unit (("entries", .list ((placeRows (Entry.initialSortIndex O.now r.cursor) rows).map Row.v)) :: O.readEnv r items acts ins last) := by
  have ran := O.sorts_run deep rows (Entry.initialSortIndex O.now r.cursor) (("entries", .list (rows.map Row.v)) :: O.readEnv r items acts ins last)
    rfl 0 (by omega) fun j _ h => all j (by omega)
  rw [show Entry.initialSortIndex O.now r.cursor - (0 : Nat) = Entry.initialSortIndex O.now r.cursor by omega] at ran
  rw [sort_text]
  generalize sortBody = b at ran
  goes [ran]

def responseV (page : String) (orders entries acts : List (V X)) : V X := .struct "TimelineResponse"
  [("state", .tag "TimelineState::OK"), ("timeline", .struct "Timeline"
    [("id", .str page), ("instructions", .list (orders ++ [.con "TimelineInstruction::AddEntries" (.struct "AddEntries" [("entries", .list entries)])])),
     ("response_objects", if acts.isEmpty then .none else .some (.struct "ResponseObjects"
       [("feedback_actions", .some (.con "map" (.list acts))), ("immediate_reactions", .none)])),
     ("metadata", .some (.struct "TimelineMetadata" [("title", .none), ("scribe_config", .some (.struct "TimelineScribeConfig"
       [("page", .some (.str page)), ("section", .none), ("entity_token", .none)])), ("reader_mode_config", .none), ("display_type_config", .none)]))])]

/-- From the cursors to the response. -/
theorem finish_run (wide : ∀ x ∈ items, x.kind.Wide) (vs acts ins : List (V X)) (last : Option String) (c d : V X)
    (cursors : run O.cursorsFile Src.buildCursors [.list vs, .int (Entry.initialSortIndex O.now r.cursor),
      optV .int (Entry.postIds (items.map fun x => O.item x.kind)).head?, optV .int (Entry.postIds (items.map fun x => O.item x.kind)).getLast?] =
        .ok (.tup [c, d])) :
    ∃ env, seq O.timelineFile deep (back 8 timelineBody) (("entries", .list vs) :: O.readEnv r items acts ins last) =
      .ok (responseV (pageOf r.type) ins (c :: vs ++ [d]) acts) env := by
  simp only [timelineBody, Src.makeUrtTimeline, back]
  goes [readEnv, Asked.env, timeline_call, timelineFns, timeline_const, O.ids_run items wide, cursors, plus_nats]
  refine ⟨_, congrArg (fun v => Res.ok v _) ?_⟩
  simp only [responseV]

/-! ## The whole function -/

/-- An entry of a timeline. -/
structure Line where
  id : String
  sort : Int
  shows_ : Shown
  deriving Repr, DecidableEq

def line : V X → Option Line
  | .struct _ [(_, .str id), (_, .int sort), (_, content), _] => some ⟨id, sort, showing content⟩
  | _ => none

/-- What an entry of `Entry.lean` says, with cursors encoded. -/
def lineOf (e : Entry.Entry) : Line := ⟨e.id, e.sortIndex, O.shown e⟩

theorem line_row (w : Row X) : line w.v = some ⟨w.id, w.sort, showing w.content⟩ := rfl

theorem placed_lines (rows : List (Row X)) (es : List Entry.Entry) (h : rows.map Row.sees = es.map O.sees) : ∀ init,
    ((placeRows init rows).map Row.v).map line = (Entry.place init es).map fun e => some (O.lineOf e) := by
  induction rows generalizing es with
  | nil =>
    intro init
    cases es with
    | nil => rfl
    | cons => simp at h
  | cons w ws ih =>
    intro init
    cases es with
    | nil => simp at h
    | cons e es =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [placeRows, Entry.place, List.map_cons, ih es h.2, List.cons.injEq, and_true]
      have := h.1
      simp only [Row.sees, sees, Prod.mk.injEq] at this
      rw [line_row]
      simp only [lineOf, this.1, this.2]
      rfl

end Outside

/-- The program can number `n` entries and both cursors, and encode the cursors. -/
structure Outside.Works (O : Outside X) (r : Asked) (items : List (Placed X)) : Prop where
  /-- Post IDs are `u64`. -/
  wide : ∀ x ∈ items, x.kind.Wide
  short : items.length < 2 ^ 63
  room : Outside.Room (Entry.initialSortIndex O.now r.cursor)
    (Entry.renderAll .home (Entry.initialSortIndex O.now r.cursor) r.nonce none (items.map fun x => O.item x.kind)).length
  encodesTop : (O.cursorText (Outside.cursorV (Outside.topOf (Entry.initialSortIndex O.now r.cursor)
    (Entry.postIds (items.map fun x => O.item x.kind)).head?))).isSome
  encodesBottom : (O.cursorText (Outside.cursorV (Outside.bottomOf (Entry.initialSortIndex O.now r.cursor)
    (Entry.renderAll .home (Entry.initialSortIndex O.now r.cursor) r.nonce none (items.map fun x => O.item x.kind)).length
    (Entry.postIds (items.map fun x => O.item x.kind)).getLast?))).isSome

namespace Outside
variable (O : Outside X) (r : Asked) (items : List (Placed X))

theorem place_heads (es : List Entry.Entry) (init : Int) :
    (((Entry.place init es).head?.map (·.sortIndex + 1)).getD (init + 1) = init + 1) ∧
    (((Entry.place init es).getLast?.map (·.sortIndex - 1)).getD init = init - es.length) := by
  have key := Entry.place_sorts es init
  constructor
  · cases es <;> simp [Entry.place]
  · have h : (Entry.place init es).getLast?.map (·.sortIndex) = ((List.range es.length).map fun i : Nat => init - i).getLast? := by
      rw [← key, List.getLast?_map]
    cases es with
    | nil => simp [Entry.place]
    | cons e es =>
      rw [List.length_cons, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, hs⟩ := h
      simp only [ha, Option.map_some, Option.getD_some, hs, List.length_cons]
      omega

theorem renderAll_short (init : Int) (nonce : Option Nat) (is : List Entry.Item) : ∀ last, (Entry.renderAll .home init nonce last is).length ≤ is.length := by
  induction is with
  | nil => exact fun _ => Nat.le_refl _
  | cons i is ih =>
    intro last
    rw [Entry.renderAll]
    split
    · simpa using ih _
    · exact Nat.le_succ_of_le (ih _)

/-- The body of the function in its four parts. -/
theorem parts (deep : Rs → Env X → Res X (V X)) (ins : List (V X)) (acts ins' : List (V X)) (last : Option String) (vs ws : List (V X)) (v : V X) (env : Env X)
    (h1 : seq O.timelineFile deep (front 6 timelineBody) (r.env items) = .ok .unit (O.readEnv r items [] ins none))
    (h2 : seq O.timelineFile deep loopText (O.readEnv r items [] ins none) = .ok .unit (("entries", .list vs) :: O.readEnv r items acts ins' last))
    (h3 : seq O.timelineFile deep sortText (("entries", .list vs) :: O.readEnv r items acts ins' last) =
      .ok .unit (("entries", .list ws) :: O.readEnv r items acts ins' last))
    (h4 : seq O.timelineFile deep (back 8 timelineBody) (("entries", .list ws) :: O.readEnv r items acts ins' last) = .ok v env) :
    seq O.timelineFile deep timelineBody (r.env items) = .ok v env := by
  rw [seq_split _ _ 6 _ _ (by decide) (by decide) (by decide), h1, ok_bind, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide)]
  rw [show front 1 (back 6 timelineBody) = loopText from rfl, h2, ok_bind, show back 1 (back 6 timelineBody) = back 7 timelineBody from rfl,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), show front 1 (back 7 timelineBody) = sortText from rfl, h3, ok_bind]
  exact h4

theorem params_run : params timelineParams (r.args items) = some (r.env items) := rfl

theorem run_whole {v : V X} {env : Env X} (h : seq O.timelineFile (evalN O.timelineFile 2) timelineBody (r.env items) = .ok v env) :
    run O.timelineFile Src.makeUrtTimeline (r.args items) = .ok v := by
  have text : ∃ m t, Src.makeUrtTimeline = .fn m timelineParams t (.blk timelineBody) := ⟨_, _, rfl⟩
  obtain ⟨_, _, text⟩ := text
  rw [text, run_fn, params_run]
  simp only [show evalN O.timelineFile 3 = eval O.timelineFile (evalN O.timelineFile 2) from rfl, eval, h, ok_drop, ok_close]

/-- **`make_urt_timeline`**, from its text. -/
theorem timeline_run (works : O.Works r items) (client : Entry.Client) (context : Entry.Context) :
    ∃ (covers entries acts : List (V X)),
      run O.timelineFile Src.makeUrtTimeline (r.args items) =
        .ok (responseV (pageOf r.type) ((O.orders r items).map Order.v ++ covers.map coverV) entries acts) ∧
      entries.map line = (Entry.timeline client O.now .home (r.input context) (items.map O.feedItem)).entries.map (fun e => some (O.lineOf e)) ∧
      covers.length = (Entry.covers (items.map fun x => O.item x.kind)).length := by
  obtain ⟨wide, short, room, top, bottom⟩ := works
  obtain ⟨rows, acts, new, last, ran, s, n⟩ := O.loop_run (evalN O.timelineFile 2) r items wide ((O.orders r items).map Order.v)
  generalize e : Entry.renderAll .home (Entry.initialSortIndex O.now r.cursor) r.nonce none (items.map fun x => O.item x.kind) = es at *
  have long : rows.length = es.length := by simpa using congrArg List.length s
  have few : es.length < 2 ^ 63 := by
    have := renderAll_short (Entry.initialSortIndex O.now r.cursor) r.nonce (items.map fun x => O.item x.kind) none
    rw [e, List.length_map] at this
    omega
  have whole := room
  obtain ⟨low, high⟩ := whole
  have sorted := O.sort_run (evalN O.timelineFile 2) r items rows acts ((O.orders r items).map Order.v ++ new.map coverV) last (by omega)
    fun j h => fits_of (by omega)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 top
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 bottom
  have size : ((placeRows (Entry.initialSortIndex O.now r.cursor) rows).map Row.v).length = es.length := by rw [List.length_map, placeRows_length, long]
  obtain ⟨c, d, made, sc, sd⟩ := O.cursors_make ((placeRows (Entry.initialSortIndex O.now r.cursor) rows).map Row.v) (Entry.initialSortIndex O.now r.cursor)
    (ends rows _) (by rw [size]; exact room) _ _ a b ha (by rw [size]; exact hb)
  obtain ⟨env, done⟩ := O.finish_run (evalN O.timelineFile 2) r items wide _ acts ((O.orders r items).map Order.v ++ new.map coverV) last _ _ made
  have all := O.parts r items _ _ _ _ _ _ _ _ _ (O.start (evalN O.timelineFile 2) r items) ran sorted done
  have gives := O.run_whole r items all
  refine ⟨new, _, acts, gives, ?_, n⟩
  obtain ⟨first, final⟩ := place_heads es (Entry.initialSortIndex O.now r.cursor)
  have items_ : (items.map O.feedItem).map (·.item) = items.map fun x => O.item x.kind := by rw [List.map_map]; rfl
  simp only [Entry.timeline, items_, show (r.input context).cursor = r.cursor from rfl, show (r.input context).nonce = r.nonce from rfl, e, first, final]
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons, O.placed_lines rows es s, size]
  have topLine : lineOf O (Entry.topCursor .home (Entry.initialSortIndex O.now r.cursor + 1) r.cursor (items.map fun x => O.item x.kind)) =
      ⟨s!"cursor-top-{Entry.initialSortIndex O.now r.cursor + 1}", Entry.initialSortIndex O.now r.cursor + 1, { cursor := some a }⟩ := by
    rw [← ha]; rfl
  have bottomLine : lineOf O (Entry.bottomCursor .home (Entry.initialSortIndex O.now r.cursor - es.length) r.cursor (r.input context).pagination
      (items.map fun x => O.item x.kind)) =
      ⟨s!"cursor-bottom-{Entry.initialSortIndex O.now r.cursor - es.length}", Entry.initialSortIndex O.now r.cursor - es.length, { cursor := some b }⟩ := by
    rw [← hb]; rfl
  simp only [List.map_cons, List.map_nil, topLine, bottomLine, ← sc, ← sd]
  rfl

end Outside
end OutputProof
