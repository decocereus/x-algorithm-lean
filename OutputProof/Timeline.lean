import OutputProof.Items

/-! `make_urt_timeline`, from its text. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64 enc)
open ForYou

variable {X : Type}

def timelineBody : Rs := match Src.makeUrtTimeline with | .fn _ _ _ (.blk b) => b | _ => .nil
def timelineParams : Rs := match Src.makeUrtTimeline with | .fn _ ps _ _ => ps | _ => .nil

def Asked.env (r : Asked) (items : List (Placed X)) : Env X :=
  [("items", .list (items.map Placed.v)), ("cursor", enc r.cursor), ("request_context", .str r.context), ("client_app_id", .int r.app),
   ("viewer_id", .nat r.viewer), ("language_code", .str r.language), ("country_code", optV .str r.country), ("entry_id_nonce", optV .nat r.nonce),
   ("request_type", enc r.type), ("request_id", .nat r.id), ("video_carousel_header_icon", .bool r.icon), ("video_carousel_see_less_often", .bool r.seeLess)]

theorem optV_none {α : Type} (f : α → V X) : optV f none = .none := rfl
theorem optV_some {α : Type} (f : α → V X) (a : α) : optV f (some a) = .some (f a) := rfl
theorem order_push (vs : List (V X)) (o : Order X) : change "extend" (.list vs) [.some o.v] = .some (.list (vs ++ [o.v]), .unit) := rfl
theorem order_skip (vs : List (V X)) : change "extend" (.list vs) [.none] = .some (.list vs, .unit) := rfl

/-- The entries that the closure makes, one row for each: ID, position and content. -/
structure Row (X : Type) where
  id : String
  sort : Int
  content : V X
def Row.v (w : Row X) : V X := entryV w.id w.sort w.content

/-- The name of an entry and what it shows. -/
def Row.sees (w : Row X) : String × Shown := (w.id, showing w.content)

namespace Outside
variable (O : Outside X)

/-- The variables while the items are read: actions, instructions and the ID of the last post entry. -/
def readEnv (r : Asked) (items : List (Placed X)) (acts ins : List (V X)) (last : Option String) : Env X :=
  ("post_entry_id", optV .str last) :: ("instructions", .list ins) :: ("all_feedback_actions", .con "map" (.list acts)) ::
  ("initial_sort_index", .int (Entry.initialSortIndex O.now r.cursor)) :: ("page", .str (pageOf r.type)) :: r.env items

/-- The instructions before the items are read. -/
def orders (r : Asked) (items : List (Placed X)) : List (Order X) :=
  O.navigation [.str r.context, .int r.app, .list (items.map Placed.v)] ++
    (O.pill [.str r.context, .list (items.map Placed.v), .nat r.viewer, enc r.cursor, .str r.language, optV .str r.country, .bool true]).toList

variable (deep : Rs → Env X → Res X (V X)) (r : Asked) (items : List (Placed X))

theorem start : seq O.timelineFile deep (front 6 timelineBody) (r.env items) =
    .ok .unit (O.readEnv r items [] ((O.orders r items).map Order.v) none) := by
  cases h : O.pill [.str r.context, .list (items.map Placed.v), .nat r.viewer, enc r.cursor, .str r.language, optV .str r.country, .bool true] <;>
    simp only [timelineBody, Src.makeUrtTimeline, front] <;>
    goes [h, optV_none, optV_some, Asked.env, timeline_call, timeline_const, timeline_checks, timelineFns, page_run, initial_run]
  all_goals simp [readEnv, orders, h, Asked.env, optV_none]

def loopText : Rs := front 1 (back 6 timelineBody)
def loopBody : Rs := match loopText with
  | .cons (.letS _ _ (.mcall (.mcall _ _ _ (.cons (.clos _ b) _)) _ _ _) _) _ => b
  | _ => .nil

theorem collect (W : World X) (x y : String) (t ps b : Rs) (vs : List (V X)) (env : Env X) (h : lookup y env = .some (.list vs)) :
    seq W deep (.cons (.letS (.bindMut x) t (.mcall (.mcall (.mcall (.var y) "iter" .nil .nil) "filter_map" .nil (.cons (.clos ps b) .nil))
      "collect" .nil .nil) .nil) .nil) env =
    (eachSome (fun w env => match bindParams ps [w] with
      | .some bs => (eval W deep b (bs ++ env)).close env.length
      | .none => .stuck) vs env).bind fun ws env => .ok .unit ((x, .list ws) :: env) := by
  steps [h]
  generalize eachSome _ vs env = z
  cases z <;> rfl

theorem loop_text : ∃ t, loopText = .cons (.letS (.bindMut "entries") t (.mcall (.mcall (.mcall (.var "items") "iter" .nil .nil) "filter_map" .nil
    (.cons (.clos (.cons (.var "feed_item") .nil) loopBody) .nil)) "collect" .nil .nil) .nil) .nil := ⟨_, rfl⟩

/-- One round of the closure. -/
def turn (x : Placed X) (env : Env X) : Res X (V X) := (eval O.timelineFile deep loopBody (("feed_item", x.v) :: env)).close env.length

/-- The name of an entry of `Entry.lean` and what it shows. -/
def sees (e : Entry.Entry) : String × Shown := (e.id, O.shown e)
def coverV (v : V X) : V X := .con "TimelineInstruction::ShowCover" v

/-- The round of `x` does what `Entry.renderAll` does for it. -/
def Turned (x : Placed X) (acts ins : List (V X)) (last : Option String) : Prop :=
  ∃ (o : Option (Row X)) (acts' new : List (V X)),
    let e := Entry.renderItem .home (Entry.initialSortIndex O.now r.cursor) r.nonce last (O.item x.kind)
    O.turn deep x (O.readEnv r items acts ins last) = .ok (optV Row.v o)
      (O.readEnv r items acts' (ins ++ new.map coverV) (match e with
        | some e => if (O.item x.kind).isPost then some e.id else last
        | none => last)) ∧
    o.map Row.sees = e.map O.sees ∧ new.length = (Entry.covers [O.item x.kind]).length

/-- `goes` for one round. -/
macro "turns" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (simp only [turn, loopBody, loopText, timelineBody, Src.makeUrtTimeline, front, back]
   goes [Placed.v, Kind.v, readEnv, Asked.env, timeline_call, timelineFns, timeline_const, List.length_cons, List.length_nil, $ls,*]))

theorem turn_unset (p : Int) (acts ins : List (V X)) (last : Option String) : O.Turned deep r items ⟨p, .unset⟩ acts ins last := by
  refine ⟨none, acts, [], ?_, rfl, rfl⟩
  turns []
  simp [optV, item, Entry.renderItem]

theorem turn_ad (a : Ad X) (p : Int) (acts ins : List (V X)) (last : Option String) : O.Turned deep r items ⟨p, .ad a⟩ acts ins last := by
  obtain ⟨c, e, s⟩ := O.ad_makes a p (enc r.type)
  refine ⟨some ⟨a.entryId, p, c⟩, acts, [], ?_, by simp [Row.sees, sees, item, Entry.renderItem, shown, s], rfl⟩
  turns [e]
  simp [optV, item, Entry.renderItem, Entry.Item.isPost, Row.v]

theorem turn_survey (x : V X) (p : Int) (acts ins : List (V X)) (last : Option String) : O.Turned deep r items ⟨p, .survey x⟩ acts ins last := by
  obtain ⟨c, e, s⟩ := O.survey_makes p r.language r.id
  refine ⟨some ⟨_, p, c⟩, acts, [], ?_, by simp [Row.sees, sees, item, Entry.renderItem, shown, s]; rfl, rfl⟩
  turns [e]
  simp [optV, item, Entry.renderItem, Entry.Item.isPost, Row.v]

theorem turn_persons (x : Option (Persons X)) (p : Int) (acts ins : List (V X)) (last : Option String) :
    O.Turned deep r items ⟨p, .persons x⟩ acts ins last := by
  cases x with
  | none =>
    refine ⟨none, acts, [], ?_, rfl, rfl⟩
    turns [optV_none, people_none]
    simp [item, Entry.renderItem]
  | some x =>
    obtain ⟨c, e, s⟩ := O.people_makes x p (Entry.initialSortIndex O.now r.cursor) r.app
    refine ⟨some ⟨_, p, c⟩, acts, [], ?_, by simp [Row.sees, sees, item, Entry.renderItem, shown, s]; rfl, rfl⟩
    turns [optV_some, e]
    simp [item, Entry.renderItem, Entry.Item.isPost, Row.v]

theorem turn_prompt (b : V X) (p : Int) (acts ins : List (V X)) (last : Option String) :
    O.Turned deep r items ⟨p, .prompt b⟩ acts ins last := by
  cases h : O.injection b with
  | error w =>
    refine ⟨none, acts, [], ?_, by simp [item, h, Entry.renderItem], by simp [item, h, Entry.covers]⟩
    turns [O.prompt_none b w p h]
    simp [optV, item, h, Entry.renderItem]
  | ok i =>
    obtain ⟨v, e, made⟩ := O.prompt_makes b i p h
    unfold Prompted at made
    cases n : i.entryId with
    | some id =>
      simp only [n] at made
      obtain ⟨c, rfl, s⟩ := made
      refine ⟨some ⟨id, p, c⟩, acts, [], ?_, by simp [Row.sees, sees, item, h, n, Entry.renderItem, shown, s], by simp [item, h, n, Entry.covers]⟩
      turns [e]
      simp [optV, item, h, n, Entry.renderItem, Entry.Item.isPost, Row.v]
    | none =>
      simp only [n] at made
      obtain ⟨c, rfl⟩ := made
      refine ⟨none, acts, [c], ?_, by simp [item, h, n, Entry.renderItem], by simp [item, h, n, Entry.covers]⟩
      turns [e]
      simp [optV, item, h, n, Entry.renderItem, coverV]

/-- `Entry.renderPush` compares the numbers before the cast and the text after it. For `u64` this is the same. -/
theorem push_known (f : Nat → Int) (t i c : Nat) (ic : f i = f c ↔ i = c) (tc : f t = f c ↔ t = c) (ti : f t = f i ↔ t = i) :
    (let known := (Entry.nonZero c).toList
     let known := if i ≠ 0 ∧ ¬ known.contains i then known ++ [i] else known
     (if known.contains t then known else known ++ [t]).map f) =
    (let ids := if c = 0 then [] else [f c]
     let ids := if i ≠ 0 ∧ f i ∉ ids then ids ++ [f i] else ids
     if f t ∈ ids then ids else ids ++ [f t]) := by
  by_cases c0 : c = 0 <;> by_cases i0 : i = 0 <;> by_cases h : i = c <;> by_cases h' : t = c <;> by_cases h'' : t = i <;>
    simp_all [Entry.nonZero]

theorem push_ids (x : Push) (wide : (Kind.push x : Kind X).Wide) :
    (Entry.renderPush ⟨x.tweetId, x.inReplyToTweetId, x.conversationId⟩).conversation = allIds x := by
  obtain ⟨t, i, c⟩ := wide
  have same {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : Entry.i64 a = Entry.i64 b ↔ a = b := ⟨Entry.i64_injective ha hb, congrArg _⟩
  unfold allIds
  rw [wrap_i64 _ t, wrap_i64 _ i, wrap_i64 _ c]
  exact push_known _ _ _ _ (same i c) (same t c) (same t i)

theorem turn_push (x : Push) (p : Int) (acts ins : List (V X)) (last : Option String) (wide : (Kind.push x : Kind X).Wide) :
    O.Turned deep r items ⟨p, .push x⟩ acts ins last := by
  obtain ⟨c, e, s⟩ := O.push_makes x p
  refine ⟨some ⟨s!"push-to-home-{x.tweetId}", p, c⟩, acts, [], ?_, ?_, rfl⟩
  · turns [e]
    simp [optV, item, Entry.renderItem, Entry.Item.isPost, Row.v]
  · show some (_, showing c) = some (_, _)
    have w := wide
    obtain ⟨t, -, c'⟩ := w
    rw [s, shown, push_ids x wide, wrap_i64 _ t, wrap_i64 _ c']
    by_cases h : x.conversationId = 0 <;> by_cases h' : x.conversationId = x.tweetId <;> simp [Entry.renderPush, h, h'] <;> rfl

/-- Feedback actions after `extend`. -/
def merged (ps qs : List (V X)) : List (V X) := qs.foldr (fun p ps => match p with | .tup [k, v] => insertKey k v ps | _ => ps) ps

theorem turn_carousel (vs : List Entry.Post) (p : Int) (acts ins : List (V X)) (last : Option String) (wide : (Kind.carousel vs : Kind X).Wide) :
    O.Turned deep r items ⟨p, .carousel vs⟩ acts ins last := by
  cases vs with
  | nil =>
    refine ⟨none, acts, [], ?_, rfl, rfl⟩
    cases h : r.seeLess <;> cases h' : O.feedback [.str r.language, optV .str r.country] <;>
      turns [List.map_nil, carousel_none, h, h', optV_none, optV_some, Feedback.v] <;> simp [item, Entry.renderItem]
  | cons v vs =>
    have made (fi : V X) := O.carousel_makes (v :: vs) p (Entry.initialSortIndex O.now r.cursor) (.str r.language) (optV .str r.country) (.bool r.icon) fi
      (List.cons_ne_nil v vs)
    have same : (v :: vs).map (fun p => wrap64 (Entry.sourceTweetId p)) = (v :: vs).map fun p => Entry.i64 (Entry.sourceTweetId p) :=
      List.map_congr_left fun p mem => wrap_i64 _ (by
        have := wide p mem
        unfold Entry.sourceTweetId Entry.cardTweetId
        split <;> omega)
    have sees_ (c : V X) (s : showing c = { tweets := (v :: vs).map fun p => wrap64 (Entry.sourceTweetId p) }) :
        some (Row.sees (⟨s!"video-carousel-{Entry.initialSortIndex O.now r.cursor}", p, c⟩ : Row X)) =
        (Entry.renderItem .home (Entry.initialSortIndex O.now r.cursor) r.nonce last (O.item (.carousel (v :: vs)))).map O.sees := by
      rw [same] at s
      simp [Row.sees, s, sees, item, Entry.renderItem, shown]
    cases h : r.seeLess with
    | false =>
      obtain ⟨c, e, s⟩ := made .none
      refine ⟨some ⟨_, p, c⟩, acts, [], ?_, sees_ c s, rfl⟩
      turns [h, e]
      simp [optV, item, Entry.renderItem, Entry.Item.isPost, Row.v]
    | true =>
      cases h' : O.feedback [.str r.language, optV .str r.country] with
      | none =>
        obtain ⟨c, e, s⟩ := made .none
        refine ⟨some ⟨_, p, c⟩, acts, [], ?_, sees_ c s, rfl⟩
        turns [h, h', optV_none, e]
        simp [optV, item, Entry.renderItem, Entry.Item.isPost, Row.v]
      | some f =>
        obtain ⟨c, e, s⟩ := made (.some f.info)
        refine ⟨some ⟨_, p, c⟩, merged acts f.actions, [], ?_, sees_ c s, rfl⟩
        turns [h, h', optV_some, Feedback.v, e]
        simp [optV, item, Entry.renderItem, Entry.Item.isPost, Row.v]
        rfl

theorem frame_route (f : Entry.Frame) : fieldOf (X := X) "route" (ServerProof.frameV f) = some (.str f.route) := rfl
theorem same_str (a b : String) : same (X := X) (.str a) (.str b) = some (a == b) := rfl

theorem filter_none (k : Fn X) (env : Env X) : withFn "filter" .none k env = .ok .none env := rfl
theorem filter_some (v : V X) (k : Fn X) (env : Env X) : withFn "filter" (.some v) k env = (k [v] env).bind fun u env =>
    match u with | .bool b => .ok (if b then .some v else .none) env | _ => .stuck := rfl

theorem turn_frame (f : Entry.Frame) (p : Int) (acts ins : List (V X)) (last : Option String) :
    O.Turned deep r items ⟨p, .frame f⟩ acts ins last := by
  have named (o : Option String) : (match o.filter fun _ => f.route == Entry.headsRoute with
      | some q => s!"frame-{Entry.slug f.route}-{q}"
      | none => s!"frame-{Entry.slug f.route}-{Entry.initialSortIndex O.now r.cursor}-{f.occurrence}") =
      Entry.frameId (Entry.initialSortIndex O.now r.cursor) o f := by
    unfold Entry.frameId
    by_cases h : f.route = Entry.headsRoute <;> cases o <;> simp [h, Option.filter]
  obtain ⟨c, e, s⟩ := O.frame_makes f p (Entry.initialSortIndex O.now r.cursor) (last.filter fun _ => f.route == Entry.headsRoute)
  replace e := e.trans (congrArg (fun i => Ans.ok (entryV i p c)) (named last))
  refine ⟨some ⟨Entry.frameId (Entry.initialSortIndex O.now r.cursor) last f, p, c⟩, acts, [], ?_, ?_, rfl⟩
  · cases last with
    | none =>
      rw [Option.filter_none, optV_none] at e
      turns [optV_none, filter_none, e]
      simp [optV, item, Entry.renderItem, Entry.Item.isPost, Row.v]
    | some l =>
      cases h : f.route == Entry.headsRoute <;> simp only [h, Option.filter_some, ite_true, ite_false, Bool.false_eq_true, optV_some, optV_none] at e <;>
        turns [optV_some, filter_some, frame_route, same_str, h, e] <;>
        simp [optV, item, Entry.renderItem, Entry.Item.isPost, Row.v]
  · simp [Row.sees, s, sees, item, Entry.renderItem, shown]

theorem nonce_name (id : String) (n : Nat) : id ++ ("-" ++ (toString n ++ "")) = Entry.withNonce (some n) id := by
  show _ = s!"{id}-{n}"
  glue

set_option maxHeartbeats 400000 in
/-- The round of a post, up to what its marshaller gives. -/
theorem post_round (x : Entry.Post) (p : Int) (acts ins : List (V X)) (last : Option String) (id : String) (c : V X)
    (e : (if Entry.isModule .home x then run O.convoFile Src.marshalConversation else run O.postFile Src.marshalPost)
      [.post x, .int p, optV _root_.id ((O.feedback [.post x, .nat r.viewer, .str r.language, optV .str r.country]).map (·.info))] = .ok (entryV id p c)) :
    ∃ acts', O.turn deep ⟨p, .post x⟩ (O.readEnv r items acts ins last) =
      .ok (.some (entryV (Entry.withNonce r.nonce id) p c)) (O.readEnv r items acts' ins (some (Entry.withNonce r.nonce id))) := by
  refine ⟨match O.feedback [.post x, .nat r.viewer, .str r.language, optV .str r.country] with | some f => merged acts f.actions | none => acts, ?_⟩
  have m : Entry.isModule .home x = (!x.ancestors.isEmpty || !x.followingRepliedUserIds.isEmpty) := rfl
  cases a : x.ancestors.isEmpty <;> cases b : x.followingRepliedUserIds.isEmpty <;>
    simp only [m, a, b, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] at e <;>
    cases fb : O.feedback [.post x, .nat r.viewer, .str r.language, optV .str r.country] <;>
    simp only [fb, Option.map_none, Option.map_some, optV_none, optV_some, id_eq] at e <;>
    cases n : r.nonce <;>
    turns [fieldOf_post, postV, fb, optV_none, optV_some, List.isEmpty_map, a, b, e, n, entryV, Feedback.v, nonce_name] <;> rfl

theorem turn_post (x : Entry.Post) (p : Int) (acts ins : List (V X)) (last : Option String) (wide : (Kind.post x : Kind X).Wide) :
    O.Turned deep r items ⟨p, .post x⟩ acts ins last := by
  obtain ⟨t, as⟩ := wide
  have round := O.post_round deep r items x p acts ins last
  generalize O.feedback _ = fb at round
  cases m : Entry.isModule .home x with
  | true =>
    simp only [m, ite_true] at round
    obtain ⟨c, e, s⟩ := O.convo_makes x p (fb.map (·.info))
    obtain ⟨acts', e'⟩ := round _ c e
    refine ⟨some ⟨Entry.withNonce r.nonce s!"home-conversation-{x.tweetId}", p, c⟩, acts', [], ?_, ?_, rfl⟩
    · rw [e']
      simp [optV, item, Entry.renderItem, Entry.renderPost, m, Entry.Item.isPost, Row.v]
    · have ids : (Entry.moduleIds x).map wrap64 = (Entry.moduleIds x).map Entry.i64 := List.map_congr_left fun a mem => wrap_i64 _ (by
        rcases Entry.mem_moduleIds mem with rfl | ⟨h, -⟩
        · exact t
        · exact as _ h)
      have all : ((x.ancestors ++ [x.tweetId]).mergeSort (· ≤ ·)).map wrap64 = ((x.ancestors ++ [x.tweetId]).mergeSort (· ≤ ·)).map Entry.i64 :=
        List.map_congr_left fun a mem => wrap_i64 _ (by
          rcases List.mem_append.1 ((List.mergeSort_perm _ _).mem_iff.1 mem) with h | h
          · exact as _ h
          · rw [List.mem_singleton.1 h]; exact t)
      rw [ids, all] at s
      simp [Row.sees, s, sees, item, Entry.renderItem, Entry.renderPost, m, shown]
  | false =>
    simp only [m, Bool.false_eq_true, ite_false] at round
    obtain ⟨c, e, s⟩ := O.post_makes x p (optV id (fb.map (·.info)))
    obtain ⟨acts', e'⟩ := round _ c e
    refine ⟨some ⟨Entry.withNonce r.nonce s!"tweet-{x.tweetId}", p, c⟩, acts', [], ?_, ?_, rfl⟩
    · rw [e']
      simp [optV, item, Entry.renderItem, Entry.renderPost, m, Entry.Item.isPost, Row.v]
    · rw [wrap_i64 _ t] at s
      simp [Row.sees, s, sees, item, Entry.renderItem, Entry.renderPost, m, shown]

theorem turned (x : Placed X) (acts ins : List (V X)) (last : Option String) (wide : x.kind.Wide) : O.Turned deep r items x acts ins last := by
  obtain ⟨p, kind⟩ := x
  cases kind with
  | post x => exact O.turn_post deep r items x p acts ins last wide
  | push x => exact O.turn_push deep r items x p acts ins last wide
  | ad a => exact O.turn_ad deep r items a p acts ins last
  | persons x => exact O.turn_persons deep r items x p acts ins last
  | prompt b => exact O.turn_prompt deep r items b p acts ins last
  | frame f => exact O.turn_frame deep r items f p acts ins last
  | survey x => exact O.turn_survey deep r items x p acts ins last
  | carousel vs => exact O.turn_carousel deep r items vs p acts ins last wide
  | unset => exact O.turn_unset deep r items p acts ins last

/-- **The loop.** The entries are those of `Entry.renderAll`, in the same order. -/
theorem rounds_run (f : V X → Env X → Res X (V X)) (same : ∀ x env, f (Placed.v x) env = O.turn deep x env) (xs : List (Placed X)) :
    ∀ (acts ins : List (V X)) (last : Option String), (∀ x ∈ xs, x.kind.Wide) →
    ∃ (rows : List (Row X)) (acts' new : List (V X)) (last' : Option String),
      eachSome f (xs.map Placed.v) (O.readEnv r items acts ins last) = .ok (rows.map Row.v) (O.readEnv r items acts' (ins ++ new.map coverV) last') ∧
      rows.map Row.sees = (Entry.renderAll .home (Entry.initialSortIndex O.now r.cursor) r.nonce last (xs.map fun x => O.item x.kind)).map O.sees ∧
      new.length = (Entry.covers (xs.map fun x => O.item x.kind)).length := by
  induction xs with
  | nil => exact fun acts ins last _ => ⟨[], acts, [], last, by simp [eachSome], rfl, rfl⟩
  | cons x xs ih =>
    intro acts ins last wide
    obtain ⟨o, acts1, new1, ran, s1, n1⟩ := O.turned deep r items x acts ins last (wide x (List.mem_cons_self ..))
    have covers (i : Entry.Item) (is : List Entry.Item) : (Entry.covers (i :: is)).length = (Entry.covers [i]).length + (Entry.covers is).length := by
      simp only [Entry.covers, List.filterMap_cons, List.filterMap_nil]
      split <;> simp; omega
    simp only [List.map_cons, eachSome, same, ran, ok_bind, Entry.renderAll]
    cases e : Entry.renderItem .home (Entry.initialSortIndex O.now r.cursor) r.nonce last (O.item x.kind) with
    | none =>
      obtain ⟨rows, acts2, new2, last2, ran2, s2, n2⟩ := ih acts1 (ins ++ new1.map coverV) last fun y h => wide y (List.mem_cons_of_mem _ h)
      rw [e] at s1
      cases o with
      | some => simp at s1
      | none =>
        refine ⟨rows, acts2, new1 ++ new2, last2, ?_, s2, ?_⟩
        · simp only [ran2, ok_bind, optV_none, elim_none, List.map_append, List.append_assoc]
        · rw [covers, List.length_append, n1, n2]
    | some w =>
      obtain ⟨rows, acts2, new2, last2, ran2, s2, n2⟩ := ih acts1 (ins ++ new1.map coverV) (if (O.item x.kind).isPost then some w.id else last)
        fun y h => wide y (List.mem_cons_of_mem _ h)
      rw [e] at s1
      cases o with
      | none => simp at s1
      | some u =>
        refine ⟨u :: rows, acts2, new1 ++ new2, last2, ?_, ?_, ?_⟩
        · simp only [ran2, ok_bind, optV_some, elim_some, List.map_append, List.append_assoc, List.map_cons]
        · simp only [List.map_cons, s2, List.cons.injEq, and_true]
          simpa using s1
        · rw [covers, List.length_append, n1, n2]

/-- The statement with the closure. -/
theorem loop_run (wide : ∀ x ∈ items, x.kind.Wide) (ins : List (V X)) :
    ∃ (rows : List (Row X)) (acts new : List (V X)) (last : Option String),
      seq O.timelineFile deep loopText (O.readEnv r items [] ins none) =
        .ok .unit (("entries", .list (rows.map Row.v)) :: O.readEnv r items acts (ins ++ new.map coverV) last) ∧
      rows.map Row.sees = (Entry.renderAll .home (Entry.initialSortIndex O.now r.cursor) r.nonce none (items.map fun x => O.item x.kind)).map O.sees ∧
      new.length = (Entry.covers (items.map fun x => O.item x.kind)).length := by
  obtain ⟨t, text⟩ := loop_text
  obtain ⟨rows, acts, new, last, ran, s, n⟩ := O.rounds_run deep r items
    (fun w env => match bindParams (.cons (.var "feed_item") .nil) [w] with
      | .some bs => (eval O.timelineFile deep loopBody (bs ++ env)).close env.length
      | .none => .stuck) (fun _ _ => rfl) items [] ins none wide
  refine ⟨rows, acts, new, last, ?_, s, n⟩
  rw [text, collect _ _ _ _ _ _ _ (items.map Placed.v) _ rfl, ran]
  rfl

end Outside
end OutputProof
