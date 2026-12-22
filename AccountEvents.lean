import AccountRules

/-!
Events that turn post labels into account labels, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122: the processor and the forwarder in
`safety-label-user-agg/`. `AccountRules.lean` covers the rules they call.
Upstream text: Apache-2.0. See THIRD_PARTY.md for notices.

Both files are embedded whole. The kernel parses them (`processor.parses`,
`forwarder.parses`). `ev` gives the processor a meaning with effects: every
fetch, the write, the counter, the log line and each clock reading, in order,
where any outside call may fail. `executeOp_source` says the source's operation
equals `handle` for every event and every answer from outside.

`ev` is a reading of Strato, which has no public runtime. It is trusted, not
proved. notes/AccountEvents.md lists what else is assumed.
-/
namespace AccountEvents
open AccountRules

/-! ## Syntax -/

/-- Expressions, patterns, types and declarations. Sequences are `nil` and `cons`. -/
inductive E
  | nil | cons (h t : E)
  | int (n : Nat) | str (s : String) | bool (b : Bool)
  /-- `#<path>`, `#User<path>` or `#User`, as written. -/
  | col (s : String)
  | var (x : String) | wild
  | field (e : E) (f : String) | targ (e t : E)
  | mcall (r : E) (m : String) (args : E) | app (f args : E)
  /-- `r.m { p => b }` and any other `f { p => b }`. -/
  | hof (r : E) (m : String) (p b : E) | appl (f p b : E)
  | and (a b : E) | or (a b : E) | not (a : E) | bin (op : String) (a b : E)
  | ite (c t e : E) | letE (p e b : E) | seq (a b : E)
  | matchE (e cases : E) | case (p guard b rest : E)
  /-- `()` is the empty tuple. -/
  | tup (es : E)
  | fnil | fcons (f : String) (e rest : E)
  | ty (n : String) | imp (s : String) | typ (n : String) (t : E) | vald (n : String) (e : E) | top (e : E)
  deriving Repr, Lean.ToExpr

/-- As `AccountRules.lex`, with `->`, `+` and `#Name`. -/
def lex : Nat → Bool → List Char → Option (List (Bool × Tok))
  | 0, _, _ => none
  | _+1, _, [] => some []
  | n+1, nl, c :: cs =>
    if c == '\n' then lex n true cs
    else if c == ' ' then lex n nl cs
    else if c.isDigit then
      let (ds, r) := spanC Char.isDigit [] (c :: cs)
      let k := ds.foldl (fun n d => 10 * n + (d.toNat - 48)) 0
      match r with
      | 'L' :: r => (lex n false r).map ((nl, .int k) :: ·)
      | r => (lex n false r).map ((nl, .int k) :: ·)
    else if isId c then
      let (w, r) := spanC isId [] (c :: cs)
      let w := String.ofList w
      if w = "import" then
        let (p, r) := spanC (· != '\n') [] r
        (lex n false r).map ((nl, .imp (String.ofList p)) :: ·)
      else (lex n false r).map ((nl, .id w) :: ·)
    else match c, cs with
      | '"', '"' :: '"' :: r => match raw [] r with
        | some (w, r) => (lex n false r).map ((nl, .str (String.ofList w)) :: ·)
        | none => none
      | '"', cs =>
        let (w, r) := spanC (fun c => c != '"' && c != '\\' && c != '\n') [] cs
        match r with
        | '"' :: r => (lex n false r).map ((nl, .str (String.ofList w)) :: ·)
        | _ => none
      | '#', cs =>
        let (h, r) := spanC isId ['#'] cs
        match r with
        | '<' :: r =>
          let (w, r) := spanC (fun c => c != '>' && c != '\n') [] r
          match r with
          | '>' :: r => (lex n false r).map ((nl, .col (String.ofList (h ++ '<' :: w ++ ['>']))) :: ·)
          | _ => none
        | r => if h.length = 1 then none else (lex n false r).map ((nl, .col (String.ofList h)) :: ·)
      | c, d :: r =>
        if two c d || (c == '-' && d == '>') then (lex n false r).map ((nl, .p c d) :: ·)
        else if "(){}[]<>=!+.,".toList.contains c then (lex n false (d :: r)).map ((nl, .p c ' ') :: ·)
        else none
      | c, [] => if "(){}[]".toList.contains c then some [(nl, .p c ' ')] else none

inductive Mode
  | expr (prec : Nat) | binr (l : E) (prec : Nat) | unary | post (e : E)
  | exprs | recf | body | cases | pat | pats | patr | ty | tys

def binOp : Tok → Option (String × Nat)
  | .p '|' '|' => some ("||", 1)
  | .p '&' '&' => some ("&&", 2)
  | .p '=' '=' => some ("==", 3)
  | .p '>' ' ' => some (">", 4)
  | .p '+' ' ' => some ("+", 5)
  | .p '-' '>' => some ("->", 5)
  | _ => none

def mkBin (op : String) (prec : Nat) (a b : E) : E :=
  match prec with
  | 1 => .or a b
  | 2 => .and a b
  | _ => .bin op a b
def mkCall : E → E → E
  | .field r m, as => .mcall r m as
  | f, as => .app f as
def mkLam : E → E → E → E
  | .field r m, p, b => .hof r m p b
  | f, p, b => .appl f p b

/-- A statement ends at `}`, at the next `case` or at a line break. -/
def closes : Toks → Bool
  | (_, .p '}' ' ') :: _ | (_, .id "case") :: _ => true
  | _ => false
def newline : P Unit
  | (true, t) :: r => .ok ((), (true, t) :: r)
  | ts => .error ts

/-- One layer of the grammar. An operator, `(`, `{`, `[` or `match` continues an
expression only on the same line. A leading `.` always continues it. -/
def step (self : Mode → P E) : Mode → P E
  | .expr p => do let l ← self .unary; self (.binr l p)
  | .binr l p => fun ts => match ts with
    | (false, t) :: r => match binOp t with
      | some (op, q) =>
        if p ≤ q then (do let b ← self (.expr (q+1)); self (.binr (mkBin op q l b) p)) r else .ok (l, ts)
      | none => .ok (l, ts)
    | ts => .ok (l, ts)
  | .unary => fun ts => match ts with
    | (_, .p '!' ' ') :: r => (do return E.not (← self .unary)) r
    | (_, .id "if") :: r => (do
        eat (.p '(' ' '); let c ← self (.expr 1); eat (.p ')' ' ')
        let t ← self (.expr 1)
        if ← opt (.id "else") then return E.ite c t (← self (.expr 1))
        return E.ite c t (.tup .nil)) r
    | (_, .id "true") :: r => .ok (.bool true, r)
    | (_, .id "false") :: r => .ok (.bool false, r)
    | (_, .id "case") :: _ | (_, .id "val") :: _ | (_, .id "else") :: _ | (_, .id "match") :: _ => .error ts
    | (_, .id x) :: r => self (.post (.var x)) r
    | (_, .int n) :: r => self (.post (.int n)) r
    | (_, .str s) :: r => self (.post (.str s)) r
    | (_, .col s) :: r => self (.post (.col s)) r
    | (_, .p '(' ' ') :: r => (do
        match ← self .exprs with
        | .cons a .nil => self (.post a)
        | es => self (.post (.tup es))) r
    | (_, .p '{' ' ') :: (b, .id f) :: (c, .p '=' ' ') :: r =>
        (do self (.post (← self .recf))) ((b, .id f) :: (c, .p '=' ' ') :: r)
    | (_, .p '{' ' ') :: r => (do let e ← self .body; eat (.p '}' ' '); self (.post e)) r
    | ts => .error ts
  | .post e => fun ts => match ts with
    | (_, .p '.' ' ') :: (_, .id m) :: r => self (.post (.field e m)) r
    | (false, .p '(' ' ') :: r => (do self (.post (mkCall e (← self .exprs)))) r
    | (false, .p '[' ' ') :: r => (do self (.post (.targ e (← self .tys)))) r
    | (false, .id "match") :: (false, .p '{' ' ') :: r => (do self (.post (.matchE e (← self .cases)))) r
    | (false, .p '{' ' ') :: r => (do
        let p ← self .pat; eat (.p '=' '>'); let b ← self .body; eat (.p '}' ' ')
        self (.post (mkLam e p b))) r
    | ts => .ok (e, ts)
  -- Up to and including `)`.
  | .exprs => fun ts => match ts with
    | (_, .p ')' ' ') :: r => .ok (.nil, r)
    | ts => (do
        let e ← self (.expr 1)
        if ← opt (.p ',' ' ') then return E.cons e (← self .exprs)
        eat (.p ')' ' '); return E.cons e .nil) ts
  | .recf => fun ts => match ts with
    | (_, .p '}' ' ') :: r => .ok (.fnil, r)
    | ts => (do
        let f ← ident; eat (.p '=' ' '); let e ← self (.expr 1)
        if ← opt (.p ',' ' ') then return E.fcons f e (← self .recf)
        eat (.p '}' ' '); return E.fcons f e .fnil) ts
  -- Statements up to `}` or `case`, which stays.
  | .body => fun ts => match ts with
    | (_, .id "val") :: r => (do
        let p ← self .pat; eat (.p '=' ' '); let e ← self (.expr 1); newline
        return E.letE p e (← self .body)) r
    | ts => (do
        let e ← self (.expr 1)
        if closes (← fun ts => .ok (ts, ts)) then return e
        newline; return E.seq e (← self .body)) ts
  -- The cases of a `match` and its `}`.
  | .cases => fun ts => match ts with
    | (_, .p '}' ' ') :: r => .ok (.nil, r)
    | ts => (do
        eat (.id "case"); let p ← self .pat
        let g ← if ← opt (.id "if") then self (.expr 1) else pure (.bool true)
        eat (.p '=' '>'); let b ← self .body; return E.case p g b (← self .cases)) ts
  | .pat => fun ts => match ts with
    | (_, .id x) :: r => .ok (if x = "_" then .wild else .var x, r)
    | (_, .p '(' ' ') :: r => (do return E.tup (← self .pats)) r
    | (_, .p '{' ' ') :: r => self .patr r
    | ts => .error ts
  | .pats => do
    let p ← self .pat
    if ← opt (.p ',' ' ') then return E.cons p (← self .pats)
    eat (.p ')' ' '); return E.cons p .nil
  | .patr => fun ts => match ts with
    | (_, .p '}' ' ') :: r => .ok (.fnil, r)
    | ts => (do
        let f ← ident; eat (.p '=' ' '); let p ← self .pat
        if ← opt (.p ',' ' ') then return E.fcons f p (← self .patr)
        eat (.p '}' ' '); return E.fcons f p .fnil) ts
  | .ty => do
    let a ← ident
    if ← opt (.p '.' ' ') then
      match ← self .ty with
      | .ty b => return E.ty (a ++ "." ++ b)
      | _ => fail
    return E.ty a
  | .tys => do
    let t ← self .ty
    if ← opt (.p ',' ' ') then return E.cons t (← self .tys)
    eat (.p ']' ' '); return E.cons t .nil

def parse : Nat → Mode → P E
  | 0 => fun _ => fail
  | n+1 => step (parse n)

/-- A top-level declaration. It must start a line. -/
def item (self : Mode → P E) : P E
  | (true, .imp s) :: r => .ok (.imp s, r)
  | (true, .id "type") :: (_, .id n) :: (_, .p '=' ' ') :: r => (do return E.typ n (← self .ty)) r
  | (true, .id "val") :: (_, .id n) :: (_, .p '=' ' ') :: r => (do return E.vald n (← self (.expr 1))) r
  | (true, .id f) :: r => (do return E.top (← self (.expr 1))) ((true, .id f) :: r)
  | ts => .error ts
def items (self : Mode → P E) : Nat → P E
  | 0 => fail
  | n+1 => fun ts => match ts with
    | [] => .ok (.nil, [])
    | ts => (do let i ← item self; return E.cons i (← items self n)) ts

/-- The declarations of a file, or `none` if any of it is outside the fragment. -/
def parseFile (s : String) : Option E :=
  match lex 100000 true s.toList with
  | none => none
  | some ts => match items (parse 20000) 1000 ts with
    | .ok (r, []) => some r
    | _ => none

open Lean Elab Command Meta in
/-- `strato_events f "…"` adds `f.src`, its syntax tree `f`, and `f.parses`, which the
kernel checks by running `parseFile`. -/
elab "strato_events " n:ident s:str : command => do
  let some r := parseFile s.getString | do
    match lex 100000 true s.getString.toList with
    | none => throwError "lexer"
    | some ts => match items (parse 20000) 1000 ts with
      | .ok _ => throwError "trailing"
      | .error e => throwError "outside the fragment at {repr (e.take 12)}"
  let n := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    addAndCompile <| .defnDecl {
      name := n ++ `src, levelParams := [], type := mkConst ``String
      value := mkStrLit s.getString, hints := .abbrev, safety := .safe }
    addAndCompile <| .defnDecl {
      name := n, levelParams := [], type := mkConst ``E
      value := toExpr r, hints := .abbrev, safety := .safe }
    enableRealizationsForConst n
    let rhs := mkApp2 (mkConst ``Option.some [0]) (mkConst ``E) (mkConst n)
    let ty := mkApp (mkConst ``Option [0]) (mkConst ``E)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) ty (mkApp (mkConst ``parseFile) (mkConst (n ++ `src))) rhs
      value := mkApp2 (mkConst ``Eq.refl [1]) ty rhs }

-- safety-label-user-agg/safetyLabelToUserLevelAggregationV2Processor.strato, the whole file, unchanged.
set_option maxRecDepth 100000 in
strato_events processor r##"import <content_understanding/tweetUtil>
import <safety_understanding/postToUserLabelRules>
import <safety_understanding/utils>

val content_understanding_log_index = "content_understanding_strato"

type Tweet = com.twitter.tweetypie.Tweet
type Event = com.twitter.spam.rtf.TweetSafetyLabelEvent

val gizmoduckSetUserLabelsColumn = #<hmli/gizmoduckSetUserLabels>

val executeOp = Op.execute({ idempotent = true })[Event, Unit] { ctx =>
  val stats = ctx.statsReceiver
  ctx.arg match {
    case {
      actionType = actionType,
      labelType = labelType,
      tweetId = tweetId,
    } if actionType == Applied =>
      val config = postToUserLabelRules.parseConfig(postToUserLabelRules.configuredRulesJson())
      val validRules = postToUserLabelRules.validRules(config.rules)
      if (validRules.isEmpty) {
        stats.counter("invalid_post_to_user_label_rules").incr(1)
      }
      val eventLabel = Thrift.labelOfEnum(labelType)
      val triggeredRules = postToUserLabelRules.triggeredRules(validRules, eventLabel, tweetId)

      if (triggeredRules.nonEmpty) {
        val _ = #Tweet<tweetypie/federated/pureCoreData>.fetch(tweetId, ()).v.map { coreData => coreData.user }.map {
          userId =>
            val (userOpt, isHighPageRank, isGreyBadge) = (
              #User<gizmoduck/composite>.fetch(userId, ({ includeProtected = true }, Set(Safety, Labels))).v,
              #User<platform-manipulation/isHighPageRankV2>
                .fetch(userId, ())
                .v
                .map { info => info.isHighPageRankUser }
                .getOrElse(false),
              #User<platform-manipulation/isGreyBadge>.fetch(userId, ()).v.getOrElse(false),
            )

            val userContext = {
              nsfwUser = userOpt.map { user =>
                user.safety.map { safety => safety.nsfwUser }.getOrElse(false)
              }.getOrElse(false),
              nsfwAdmin = userOpt.map { user =>
                user.safety.map { safety => safety.nsfwAdmin }.getOrElse(false)
              }.getOrElse(false),
              highPageRankOrGreyBadge = isHighPageRank || isGreyBadge,
              userLabels = userOpt.map { user =>
                user.labels.map { labels =>
                  labels.labels.map { label => Thrift.labelOfEnum(label.labelValue) }.toSet
                }.getOrElse(Set.empty)
              }.getOrElse(Set.empty)
            }

            val eligibleRules = triggeredRules.filter { rule =>
              !postToUserLabelRules.isExcluded(rule, userContext)
            }
            val fetchPostCount = postToUserLabelRules.maxScanSize(eligibleRules)
            val checkMedia = postToUserLabelRules.needsMediaLookup(eligibleRules)
            val postLabelData = if (fetchPostCount > 0) {
              #<profile/timelines/userTimeline/edgeBySource>.paginate(Begin({
                source = #User(userId),
                limit = fetchPostCount,
                startAt = None,
                direction = Descending
              })).data.map { edge => edge.to }.map { postId =>
                val originalPostId = tweetUtil.originalTweetForRetweet(postId)
                val labels = #<visibility/baseTweetSafetyLabelMap>
                  .fetch(originalPostId, ())
                  .v
                  .map { value => value.labels.getOrElse(Map.empty).keys.toSet }
                  .getOrElse(Set.empty)
                val hasMedia = if (checkMedia) {
                  utils.postOrQuotedPostHasMedia(originalPostId)
                } else {
                  false
                }
                {
                  tweetId = postId,
                  labels = labels,
                  hasMedia = hasMedia
                }
              }
            } else {
              Seq.empty
            }

            val outputs = postToUserLabelRules.matchingOutputs(eligibleRules, postLabelData)
            if (outputs.nonEmpty) {
              val currentTime = Time.now.inMillis
              val labels = outputs.map { output =>
                {
                  id = 0L,
                  labelValue = output.labelValue,
                  createdAtMsec = currentTime,
                  expiresAtMsec = if (output.ttlDays > 0) {
                    Some(currentTime + output.ttlDays.days.inMillis)
                  } else {
                    None
                  },
                  byUser = "Grox",
                  source = Some("Grox")
                }
              }
              gizmoduckSetUserLabelsColumn.put(userId, labels)
              LogIndex.info(
                content_understanding_log_index,
                "Config-driven safety label user aggregation" +
                  " User: " + userId.toString +
                  " Post: " + tweetId.toString +
                  " Labels: " + labels.map { label => Thrift.labelOfEnum(label.labelValue) }.mkString(",")
              )
            }
            ()
        }
        ()
      }
      Ok
    case _ => Ok
  }
}

val accessPolicy = AnyOf(Seq(
  Has(FromStreamForwarder("safety/safetyLabelToUserLevelAggregationV2Forwarder")),
))

Managed({
  source = QueryColumn({ ops = Map(Execute -> executeOp) }),
  lifecycle = Production,
  description = PlainText(
    """
    Applies config-driven user labels from post safety label aggregation rules.
    """
  ),
  accessPolicy = accessPolicy
})
"##

-- safety-label-user-agg/safetyLabelToUserLevelAggregationV2Forwarder.strato, the whole file, unchanged.
set_option maxRecDepth 100000 in
strato_events forwarder r##"import <content_understanding/sharedConfig>

StreamForwarder({
  source = KafkaTopic({
    topic = "vf_tweet_safety_labels_event_prod",
    dest = "/s/kafka/main-2:kafka-tls",
    consumerGroupId = "safety-label-user-level-aggregation-v2",
    develConsumerGroupId = None,
    mapping = ValueOnly({
      value = Type(com.twitter.spam.rtf.TweetSafetyLabelEvent),
      encoding = ThriftEncoding
    })
  }),
  forwardToOp = Execute,
  forwardEventsFrom = LocalZoneOnly,
  forwardToColumn = #<safety_understanding/safetyLabelToUserLevelAggregationV2Processor>,
  contactInfo = Some(sharedConfig.contactInfo),
  delay = 10.minutes,
  slo = { maxLag = 20.minutes },
  lifecycle = Production
})
"##

/-! ## The outside world -/

/-- What came back from a column: an error, no value or a value. -/
inductive Reply (α : Type)
  | failed | missing | got (a : α)

/-- What the processor reads of a user record. `safety` is `nsfwUser` and `nsfwAdmin`. -/
structure Account where
  safety : Option (Bool × Bool)
  labels : Option (List String)

/-- One entry of the list put to `gizmoduckSetUserLabels`. Times are in milliseconds. -/
structure Grant where
  id : Int
  label : String
  created : Int
  expires : Option Int
  byUser : String
  source : String
  deriving DecidableEq, Repr

/-- A call that leaves the processor. -/
inductive Act
  | count (name : String) | author (post : Int) | account (user : Int) | highRank (user : Int) | grey (user : Int)
  | page (user limit : Int) | original (post : Int) | labels (post : Int) | media (post : Int)
  | put (user : Int) (grants : List Grant) | log (text : String)
  deriving DecidableEq, Repr

/-- Every answer from outside during one run of the processor. Nothing is assumed about them. -/
structure Site where
  /-- Names of each Thrift enum, lower-casing and post creation times, as in `AccountRules.World`. -/
  arms : String → List String
  lower : String → String
  created : Int → Option Int
  /-- The JSON parser at `RuleConfig`. `none` means it threw. -/
  parse : String → Option (List Rule)
  /-- The `n`-th reading of the clock, in nanoseconds. -/
  clock : Nat → Int
  /-- `configuredRulesJson()`. `none` means it threw. -/
  config : Option String
  author : Int → Reply Int
  account : Int → Reply Account
  highRank : Int → Reply Bool
  grey : Int → Reply Bool
  /-- The post IDs returned for a user and a limit, newest first. -/
  page : Int → Int → Option (List Int)
  /-- `tweetUtil.originalTweetForRetweet` -/
  original : Int → Option Int
  /-- The names in a post's label map. The inner `none` is a record without a map. -/
  labels : Int → Reply (Option (List String))
  /-- `utils.postOrQuotedPostHasMedia` -/
  media : Int → Option Bool
  /-- Whether the write and the log call return normally. -/
  put : Int → List Grant → Bool
  log : String → Bool

/-- `TweetSafetyLabelEvent`, as far as the processor reads it. -/
structure Event where
  action : String
  label : String
  post : Int

def Site.world (S : Site) (t : Int) : World where
  arms := S.arms
  now := t
  created := S.created
  json ty s := if ty = "RuleConfig" then (S.parse s).map encConfig else none
  lower := S.lower

/-! ## Effects -/

structure St where
  ticks : Nat := 0
  trace : List Act := []
  deriving DecidableEq, Repr

/-- A computation that logs what it does, reads the clock and may stop with an error.
Nothing in the processor catches one. -/
def M (α : Type) := St → Except Err α × St

instance : Monad M where
  pure a := fun s => (.ok a, s)
  bind m f := fun s => match m s with
    | (.ok a, s) => f a s
    | (.error e, s) => (.error e, s)

def lift (r : Except Err α) : M α := fun s => (r, s)
def halt : M α := lift stuck
/-- Make an outside call. It is logged whether or not it succeeds. -/
def act (a : Act) (r : Except Err α) : M α := fun s => (r, { s with trace := s.trace ++ [a] })
def tick (S : Site) : M Int := fun s => (.ok (S.clock s.ticks), { s with ticks := s.ticks + 1 })
def orRaise : Option α → Except Err α
  | some a => .ok a
  | none => .error .raised
def Reply.res : Reply α → Except Err (Option α)
  | .failed => .error .raised
  | .missing => .ok none
  | .got a => .ok (some a)
def done (ok : Bool) : Except Err Unit := if ok then .ok () else .error .raised

/-! ## Evaluation -/

/-- `{ v = … }`, what `.fetch` returns. -/
def result (e : α → V) (r : Except Err (Option α)) : Res := r.map fun o => .rcd [("v", encOpt e o)]
def encAccount (a : Account) : V := .rcd [
  ("safety", encOpt (fun s => .rcd [("nsfwUser", .bool s.1), ("nsfwAdmin", .bool s.2)]) a.safety),
  ("labels", encOpt (fun ls => .rcd [("labels", .list (ls.map fun l => .rcd [("labelValue", userLabel l)]))]) a.labels)]
/-- A map, as its keys. The processor never looks at the values. -/
def keyMap (ks : List V) : V := .tup (.obj "Map") (.list ks)
def encGrant (g : Grant) : V := .rcd [("id", .int g.id), ("labelValue", userLabel g.label),
  ("createdAtMsec", .int g.created), ("expiresAtMsec", encOpt .int g.expires), ("byUser", .str g.byUser),
  ("source", .some (.str g.source))]
def decGrant : V → Option Grant
  | .rcd [("id", .int i), ("labelValue", .enum "UserLabelValue" l), ("createdAtMsec", .int c), ("expiresAtMsec", x),
      ("byUser", .str b), ("source", .some (.str s))] =>
    match x with
    | .none => some ⟨i, l, c, none, b, s⟩
    | .some (.int e) => some ⟨i, l, c, some e, b, s⟩
    | _ => none
  | _ => none
def decAll (dec : V → Option α) : List V → Option (List α)
  | [] => some []
  | v :: vs => match dec v, decAll dec vs with
    | some a, some as => some (a :: as)
    | _, _ => none

def unit : V := .rcd []

/-- Calls on columns and on libraries whose source is not published, by exact name and arguments. -/
def perform (S : Site) (c m : String) (args : List V) : M V :=
  match args with
  | [.int k, a] =>
    if c = "#Tweet<tweetypie/federated/pureCoreData>" ∧ m = "fetch" then match a with
      | .rcd [] => act (.author k) (result (fun u => .rcd [("user", .int u)]) (S.author k).res)
      | _ => halt
    else if c = "#User<gizmoduck/composite>" ∧ m = "fetch" then match a with
      | .tup (.rcd [("includeProtected", .bool true)]) (.set [.enum "" "Safety", .enum "" "Labels"]) =>
        act (.account k) (result encAccount (S.account k).res)
      | _ => halt
    else if c = "#User<platform-manipulation/isHighPageRankV2>" ∧ m = "fetch" then match a with
      | .rcd [] => act (.highRank k) (result (fun b => .rcd [("isHighPageRankUser", .bool b)]) (S.highRank k).res)
      | _ => halt
    else if c = "#User<platform-manipulation/isGreyBadge>" ∧ m = "fetch" then match a with
      | .rcd [] => act (.grey k) (result .bool (S.grey k).res)
      | _ => halt
    else if c = "#<visibility/baseTweetSafetyLabelMap>" ∧ m = "fetch" then match a with
      | .rcd [] => act (.labels k)
          (result (fun m => .rcd [("labels", encOpt (fun ls => keyMap (ls.map postLabel)) m)]) (S.labels k).res)
      | _ => halt
    else if c = "#<hmli/gizmoduckSetUserLabels>" ∧ m = "put" then match a with
      | .list vs => match decAll decGrant vs with
        | some gs => act (.put k gs) ((done (S.put k gs)).map fun _ => unit)
        | none => halt
      | _ => halt
    else halt
  | [.tup (.obj "Begin") (.rcd [("source", .tup (.obj "#User") (.int u)), ("limit", .int n), ("startAt", .none),
      ("direction", .enum "" "Descending")])] =>
    if c = "#<profile/timelines/userTimeline/edgeBySource>" ∧ m = "paginate" then
      act (.page u n) ((orRaise (S.page u n)).map fun ids => .rcd [("data", .list (ids.map fun i => .rcd [("to", .int i)]))])
    else halt
  | [.int k] =>
    if c = "tweetUtil" ∧ m = "originalTweetForRetweet" then act (.original k) ((orRaise (S.original k)).map .int)
    else if c = "utils" ∧ m = "postOrQuotedPostHasMedia" then act (.media k) ((orRaise (S.media k)).map .bool)
    else halt
  | [.str i, .str s] =>
    if c = "LogIndex" ∧ m = "info" ∧ i = "content_understanding_strato" then
      act (.log s) ((done (S.log s)).map fun _ => unit)
    else halt
  | _ => halt

/-- Names the rule library exports as itself, read from its own syntax tree. -/
def exported (f : String) : Bool := match AccountRules.look "export" prog with
  | some (_, r) => go r
  | none => false
where go : S → Bool
  | .fcons g (.var x) r => if f = g then f = x else go r
  | .fcons _ _ r => go r
  | _ => false

/-- A call into `postToUserLabelRules.strato`, run from its source by `AccountRules.run`. The two
functions that depend on the time get one clock reading per call. `clock_free` shows that the
time given to the others does not matter. -/
def rules (S : Site) (f : String) (args : List V) : M V :=
  if exported f = false then halt
  else if f = "configuredRulesJson" ∧ args.isEmpty then lift ((orRaise S.config).map .str)
  else if f = "triggeredRules" ∨ f = "matchingOutputs" then do lift (run (S.world (← tick S)) 20 f args)
  else lift (run (S.world 0) 20 f args)

/-- `r.f` without arguments. What `AccountRules.prop` covers is taken from there. -/
def propE (S : Site) : V → String → M V
  | .obj o, f =>
    if o = "Time" ∧ f = "now" then do return .time (← tick S)
    else if o = "Set" ∧ f = "empty" then return .set []
    else if o = "Map" ∧ f = "empty" then return keyMap []
    else if o = "Seq" ∧ f = "empty" then return .list []
    else halt
  | .time t, f => if f = "inMillis" then return .int (t / 1000000) else halt
  | .dur t, f => if f = "inMillis" then return .int (t / 1000000) else halt
  | .tup (.obj o) (.list ks), f => if o = "Map" ∧ f = "keys" then return .list ks else halt
  | .int n, f => if f = "toString" then return .str (toString n) else lift (prop (S.world 0) (.int n) f)
  | v, f => lift (prop (S.world 0) v f)

/-- `r.m(args)` -/
def methE (S : Site) : V → String → List V → M V
  | .obj o, m, args =>
    if o = "postToUserLabelRules" then rules S m args
    else if o = "Thrift" then lift (meth (S.world 0) (.obj o) m args)
    else if o = "stats" ∧ m = "counter" then match args with
      | [.str n] => return .tup (.obj "counter") (.str n)
      | _ => halt
    else perform S o m args
  | .tup (.obj o) (.str n), m, [.int k] => if o = "counter" ∧ m = "incr" ∧ k = 1 then act (.count n) (.ok unit) else halt
  | .list vs, m, [.str sep] => if m = "mkString" then
      (match decAll (fun v => match v with | .str s => some s | _ => none) vs with
        | some ss => return .str (sep.intercalate ss)
        | none => halt) else halt
  | v, m, args => if m = "getOrElse" then lift (meth (S.world 0) v m args) else halt

/-- Names the processor uses but does not define. -/
def outer (x : String) : M V :=
  if x = "None" then return .none
  else if x ∈ ["Applied", "Safety", "Labels", "Descending", "Ok"] then return .enum "" x
  else if x ∈ ["Time", "Thrift", "Set", "Map", "Seq", "LogIndex", "postToUserLabelRules", "tweetUtil", "utils"] then
    return .obj x
  else halt
def applyTo : V → List V → M V
  | .obj c, [v] => if c = "#User" then return .tup (.obj c) v else halt
  | _, _ => halt
def ctor (f : String) (args : List V) : Option (M V) :=
  if f = "Set" then some (lift ((AccountRules.distinct args).map .set))
  else if f = "Some" then some (match args with | [v] => return .some v | _ => halt)
  else if f = "Begin" then some (match args with | [v] => return .tup (.obj "Begin") v | _ => halt)
  else none

def eachM (f : α → M β) : List α → M (List β)
  | [] => return []
  | a :: as => do let b ← f a; let bs ← eachM f as; return b :: bs
def filterE (f : V → M V) : List V → M (List V)
  | [] => return []
  | v :: vs => do match ← f v with
    | .bool b => let r ← filterE f vs; return if b then v :: r else r
    | _ => halt
def highE (m : String) (f : V → M V) : V → M V
  | .list vs =>
    if m = "map" then do return .list (← eachM f vs)
    else if m = "filter" then do return .list (← filterE f vs)
    else halt
  | .none => if m = "map" then return .none else halt
  | .some v => if m = "map" then do return .some (← f v) else halt
  | _ => halt

def arithE : String → V → V → M V
  | op, .int a, .int b => if op = "+" then return .int (a + b) else lift (arith op (.int a) (.int b))
  | op, .str a, .str b => if op = "+" then return .str (a ++ b) else lift (arith op (.str a) (.str b))
  | op, a, b => lift (arith op a b)

/-- Tuples are right-nested pairs, `()` is the empty record. -/
def bindE : E → V → Env → Option Env
  | .wild, _, ρ => some ρ
  | .var x, v, ρ => some ((x, v) :: ρ)
  | .tup ps, v, ρ => bindE ps v ρ
  | .cons p .nil, v, ρ => bindE p v ρ
  | .cons p ps, .tup v w, ρ => (bindE p v ρ).bind (bindE ps w)
  | .fnil, .rcd _, ρ => some ρ
  | .fcons f p r, .rcd fs, ρ => (get f fs).bind fun v => (bindE p v ρ).bind (bindE r (.rcd fs))
  | _, _, _ => none
def tuple : List V → V
  | [] => unit
  | [v] => v
  | v :: vs => .tup v (tuple vs)

/-- The meaning of an expression, left to right. `G` answers names that are not bound locally.
Every call on a column is an effect. -/
def ev (S : Site) (G : String → M V) : E → Env → M V
  | .nil, _ => return .list []
  | .cons h t, ρ => do
    let v ← ev S G h ρ
    match ← ev S G t ρ with | .list vs => return .list (v :: vs) | _ => halt
  | .fnil, _ => return .rcd []
  | .fcons f e t, ρ => do
    let v ← ev S G e ρ
    match ← ev S G t ρ with | .rcd vs => return .rcd ((f, v) :: vs) | _ => halt
  | .tup es, ρ => do match ← ev S G es ρ with | .list vs => return tuple vs | _ => halt
  | .int n, _ => return .int n
  | .str s, _ => return .str s
  | .bool b, _ => return .bool b
  | .col c, _ => return .obj c
  | .var x, ρ => match get x ρ with | some v => return v | none => G x
  | .field e f, ρ => do propE S (← ev S G e ρ) f
  | .mcall r m as, ρ => do
    let v ← ev S G r ρ
    match ← ev S G as ρ with | .list vs => methE S v m vs | _ => halt
  | .app f as, ρ => do match ← ev S G as ρ with
    | .list vs => match f with
      | .var x => (ctor x vs).getD halt
      | f => do applyTo (← ev S G f ρ) vs
    | _ => halt
  | .hof r m p b, ρ => do
    let v ← ev S G r ρ
    highE m (fun u => match bindE p u ρ with | some ρ' => ev S G b ρ' | none => halt) v
  | .and a b, ρ => do match ← ev S G a ρ with
    | .bool x => if x then ev S G b ρ else return .bool false
    | _ => halt
  | .or a b, ρ => do match ← ev S G a ρ with
    | .bool x => if x then return .bool true else ev S G b ρ
    | _ => halt
  | .not a, ρ => do match ← ev S G a ρ with | .bool x => return .bool !x | _ => halt
  | .bin op a b, ρ => do
    let u ← ev S G a ρ
    arithE op u (← ev S G b ρ)
  | .ite c t e, ρ => do match ← ev S G c ρ with
    | .bool x => if x then ev S G t ρ else ev S G e ρ
    | _ => halt
  | .letE p e b, ρ => do
    let v ← ev S G e ρ
    match bindE p v ρ with | some ρ' => ev S G b ρ' | none => halt
  | .seq a b, ρ => do let _ ← ev S G a ρ; ev S G b ρ
  -- The value being matched is kept under the empty name, which no program can write.
  | .matchE e cs, ρ => do let v ← ev S G e ρ; ev S G cs (("", v) :: ρ)
  | .case p g b rest, ρ => match get "" ρ with
    | some v => match bindE p v ρ with
      | some ρ' => do match ← ev S G g ρ' with
        | .bool x => if x then ev S G b ρ' else ev S G rest ρ
        | _ => halt
      | none => ev S G rest ρ
    | none => halt
  | _, _ => halt

/-- The right side of a top-level `val`. -/
def look (x : String) : E → Option E
  | .cons (.vald n e) r => if x = n then some e else look x r
  | .cons _ r => look x r
  | _ => none
/-- A top-level name of the processor, or a library name. -/
def global (S : Site) (x : String) : M V := match look x processor with
  | some e => ev S outer e []
  | none => outer x

def encEvent (e : Event) : V :=
  .rcd [("actionType", .enum "" e.action), ("labelType", postLabel e.label), ("tweetId", .int e.post)]
/-- Run the block of `val executeOp = Op.execute(…)[Event, Unit] { ctx => … }`. -/
def executeOp (S : Site) (e : Event) : M V := match look "executeOp" processor with
  | some (.appl (.targ (.mcall (.var "Op") "execute" _) _) p b) =>
    match bindE p (.rcd [("statsReceiver", .obj "stats"), ("arg", encEvent e)]) [] with
    | some ρ => ev S (global S) b ρ
    | none => halt
  | _ => halt

/-! ## What the operation does -/

/-- The exclusions' view of an account. Whatever is missing counts as `false` or empty. -/
def context (a : Option Account) (highRank grey : Option Bool) : User where
  nsfwUser := ((a.bind Account.safety).map Prod.fst).getD false
  nsfwAdmin := ((a.bind Account.safety).map Prod.snd).getD false
  credible := highRank.getD false || grey.getD false
  labels := uniq ((a.bind Account.labels).getD [])

/-- A post's own ID with the labels and media of the post it reposts. -/
def lookup (S : Site) (checkMedia : Bool) (id : Int) : M Post := do
  let orig ← act (.original id) (orRaise (S.original id))
  let ls ← act (.labels orig) (S.labels orig).res
  let media ← if checkMedia then act (.media orig) (orRaise (S.media orig)) else pure false
  return ⟨id, uniq (ls.join.getD []), media⟩

def grant (now : Int) (o : String × Int) : Grant :=
  ⟨0, o.1, now, if 0 < o.2 then some (now + o.2 * 86400000) else none, "Grox", "Grox"⟩
def message (user post : Int) (labels : List String) : String :=
  "Config-driven safety label user aggregation" ++ " User: " ++ toString user ++ " Post: " ++ toString post ++
    " Labels: " ++ ",".intercalate labels

/-- The rules in force. Text the parser rejects gives none. -/
def inForce (S : Site) (raw : String) : List Rule := validRules (S.world 0) ((S.parse raw).getD [])

/-- The posts to judge. Nothing is fetched when no rule is left. -/
def postsFor (S : Site) (el : List Rule) (user : Int) : M (List Post) :=
  if 0 < maxScan el then do
    let ids ← act (.page user (maxScan el)) (orRaise (S.page user (maxScan el)))
    eachM (lookup S ((conds el).any mediaOnly)) ids
  else pure []
/-- Write the labels in one call, then log. -/
def write (S : Site) (e : Event) (user : Int) (out : List (String × Int)) : M Unit :=
  if out.isEmpty then pure () else do
    let now ← tick S
    act (.put user (out.map (grant (now / 1000000)))) (done (S.put user (out.map (grant (now / 1000000)))))
    act (.log (message user e.post (out.map Prod.fst))) (done (S.log (message user e.post (out.map Prod.fst))))
def forAuthor (S : Site) (e : Event) (triggered : List Rule) (user : Int) : M Unit := do
  let a ← act (.account user) (S.account user).res
  let h ← act (.highRank user) (S.highRank user).res
  let g ← act (.grey user) (S.grey user).res
  let el := triggered.filter fun r => !excluded (S.world 0) r (context a h g)
  let posts ← postsFor S el user
  let t ← tick S
  write S e user (outputs (S.world t) el posts)

/-- With the rules in force. -/
def withRules (S : Site) (e : Event) (rs : List Rule) : M Unit := do
  let tr := triggered (S.world (← tick S)) rs e.label e.post
  if tr.isEmpty then return ()
  match ← act (.author e.post) (S.author e.post).res with
  | some user => forAuthor S e tr user
  | none => return ()

def warn (rs : List Rule) : M Unit :=
  if rs.isEmpty then act (.count "invalid_post_to_user_label_rules") (.ok ()) else pure ()

/-- One run of the processor on one event. -/
def handle (S : Site) (e : Event) : M Unit := do
  if e.action = "Applied" then
    let raw ← lift (orRaise S.config)
    warn (inForce S raw)
    withRules S e (inForce S raw)

/-! ## Lemmas about effects -/

theorem M_pure_bind (a : α) (f : α → M β) : (pure a >>= f) = f a := rfl
theorem M_bind_pure (m : M α) : (m >>= pure) = m := by
  funext s; simp only [bind, pure]; rcases m s with ⟨_ | _, _⟩ <;> rfl
theorem M_bind_assoc (m : M α) (f : α → M β) (g : β → M γ) : (m >>= f >>= g) = (m >>= fun a => f a >>= g) := by
  funext s; simp only [bind]; rcases m s with ⟨_ | _, _⟩ <;> rfl
theorem lift_ok (a : α) : (lift (.ok a) : M α) = pure a := rfl
theorem lift_map (r : Except Err α) (f : α → β) : lift (r.map f) = lift r >>= fun a => pure (f a) := by
  funext s; cases r <;> rfl
theorem act_map (a : Act) (r : Except Err α) (f : α → β) : act a (r.map f) = act a r >>= fun x => pure (f x) := by
  funext s; cases r <;> rfl
theorem M_ite_bind (c : Prop) [Decidable c] (a b : M α) (f : α → M β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by split <;> rfl

theorem eachM_map {f : V → M V} (e : α → V) (g : α → M β) (d : β → V) (xs : List α)
    (h : ∀ x, f (e x) = (g x >>= fun y => pure (d y))) :
    eachM f (xs.map e) = eachM g xs >>= fun ys => pure (ys.map d) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, eachM, h, ih, M_bind_assoc, M_pure_bind]
theorem eachM_pure (g : α → β) (xs : List α) : eachM (fun x => (pure (g x) : M β)) xs = pure (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [eachM, ih, M_pure_bind, List.map_cons]
theorem eachM_val {f : V → M V} (e : α → V) (g : α → V) (xs : List α)
    (h : ∀ x, f (e x) = pure (g x)) : eachM f (xs.map e) = pure (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, eachM, h, ih, M_pure_bind]
theorem filterE_map {f : V → M V} (e : α → V) (p : α → Bool) (xs : List α)
    (h : ∀ x, f (e x) = pure (.bool (p x))) : filterE f (xs.map e) = pure ((xs.filter p).map e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, filterE, h, ih, M_pure_bind, List.filter_cons]
    cases p x <;> rfl

theorem decGrant_enc (g : Grant) : decGrant (encGrant g) = some g := by
  obtain ⟨_, _, _, _ | _, _, _⟩ := g <;> rfl
theorem decAll_map (dec : V → Option α) (e : α → V) (h : ∀ a, dec (e a) = some a) (xs : List α) :
    decAll dec (xs.map e) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, decAll, h, ih]

/-! ## The rule library at one instant -/

section
variable (S : Site) (t : Int)

theorem validRules_any (t' : Int) (rs : List Rule) :
    AccountRules.validRules (S.world t) rs = AccountRules.validRules (S.world t') rs := rfl
theorem excluded_any (t' : Int) : excluded (S.world t) = excluded (S.world t') := rfl
theorem inForce_valid {raw : String} {r : Rule} (h : r ∈ inForce S raw) : validRule (S.world t) r = true :=
  (mem_validRules (S.world t) h).2

theorem lib_parse (raw : String) : run (S.world t) 20 "parseConfig" [.str raw] =
    .ok (encConfig ((S.parse raw).getD [])) := parseConfig_source _ 17 raw (S.parse raw) rfl
theorem lib_valid (rs : List Rule) : run (S.world t) 20 "validRules" [encRules rs] =
    .ok (encRules (AccountRules.validRules (S.world 0) rs)) := validRules_source _ 12 rs
theorem lib_triggered (rs : List Rule) (l : String) (p : Int) :
    run (S.world t) 20 "triggeredRules" [encRules rs, .str l, .int p] =
      .ok (encRules (triggered (S.world t) rs l p)) := triggeredRules_source _ 17 rs l p
theorem lib_excluded (r : Rule) (u : User) : run (S.world t) 20 "isExcluded" [encRule r, encUser u] =
    .ok (.bool (excluded (S.world 0) r u)) := isExcluded_source _ 17 r u
theorem lib_scan (rs : List Rule) (h : ∀ r ∈ rs, validRule (S.world 0) r = true) :
    run (S.world t) 20 "maxScanSize" [encRules rs] = .ok (.int (maxScan rs)) := maxScanSize_valid _ 17 rs h
theorem lib_media (rs : List Rule) : run (S.world t) 20 "needsMediaLookup" [encRules rs] =
    .ok (.bool ((conds rs).any mediaOnly)) := needsMediaLookup_source _ 17 rs
theorem lib_outputs (rs : List Rule) (ps : List Post) (h : ∀ r ∈ rs, validRule (S.world 0) r = true) :
    run (S.world t) 20 "matchingOutputs" [encRules rs, encPosts ps] =
      .ok (.list ((outputs (S.world t) rs ps).map encOutput)) :=
  matchingOutputs_source _ 12 rs ps fun r hr => by have := validRule_parts _ (h r hr); omega

/-- The library calls that `rules` does not give a clock reading return the same at any time. -/
theorem clock_free (raw : String) (rs : List Rule) (r : Rule) (u : User)
    (h : ∀ r ∈ rs, validRule (S.world 0) r = true) :
    run (S.world t) 20 "parseConfig" [.str raw] = run (S.world 0) 20 "parseConfig" [.str raw] ∧
    run (S.world t) 20 "validRules" [encRules rs] = run (S.world 0) 20 "validRules" [encRules rs] ∧
    run (S.world t) 20 "isExcluded" [encRule r, encUser u] = run (S.world 0) 20 "isExcluded" [encRule r, encUser u] ∧
    run (S.world t) 20 "maxScanSize" [encRules rs] = run (S.world 0) 20 "maxScanSize" [encRules rs] ∧
    run (S.world t) 20 "needsMediaLookup" [encRules rs] = run (S.world 0) 20 "needsMediaLookup" [encRules rs] := by
  simp only [lib_parse, lib_valid, lib_excluded, lib_scan _ _ rs h, lib_media, and_self]
end

theorem exported_ok : exported "configuredRulesJson" = true ∧ exported "parseConfig" = true ∧
    exported "validRules" = true ∧ exported "triggeredRules" = true ∧ exported "isExcluded" = true ∧
    exported "maxScanSize" = true ∧ exported "needsMediaLookup" = true ∧ exported "matchingOutputs" = true := by
  decide +kernel

/-! ## The processor's source equals `handle` -/

section
variable (S : Site)

theorem M_congr {m : M α} {f g : α → M β} (h : ∀ a, f a = g a) : (m >>= f) = (m >>= g) := by
  rw [show f = g from funext h]

theorem bind_via {m : M α} {m' : M β} {k : α → M γ} {r : M γ} (g : β → α) (h : m = m' >>= fun b => pure (g b))
    (h' : (m' >>= fun b => k (g b)) = r) : (m >>= k) = r := by rw [h, M_bind_assoc]; exact h'

theorem names :
    global S "Applied" = pure (.enum "" "Applied") ∧ global S "Safety" = pure (.enum "" "Safety") ∧
    global S "Labels" = pure (.enum "" "Labels") ∧ global S "Descending" = pure (.enum "" "Descending") ∧
    global S "Ok" = pure (.enum "" "Ok") ∧ global S "None" = pure .none ∧ global S "Time" = pure (.obj "Time") ∧
    global S "Thrift" = pure (.obj "Thrift") ∧ global S "Set" = pure (.obj "Set") ∧
    global S "Map" = pure (.obj "Map") ∧ global S "Seq" = pure (.obj "Seq") ∧
    global S "LogIndex" = pure (.obj "LogIndex") ∧
    global S "postToUserLabelRules" = pure (.obj "postToUserLabelRules") ∧
    global S "tweetUtil" = pure (.obj "tweetUtil") ∧ global S "utils" = pure (.obj "utils") ∧
    global S "gizmoduckSetUserLabelsColumn" = pure (.obj "#<hmli/gizmoduckSetUserLabels>") ∧
    global S "content_understanding_log_index" = pure (.str "content_understanding_strato") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> krfl

theorem propE_ok :
    (∀ fs f, propE S (.rcd fs) f = match AccountRules.get f fs with | some v => pure v | none => halt) ∧
    (∀ rs, propE S (encConfig rs) "rules" = pure (encRules rs)) ∧
    (∀ o, propE S (encOutput o) "labelValue" = pure (userLabel o.1)) ∧
    (∀ o, propE S (encOutput o) "ttlDays" = pure (.int o.2)) ∧
    (∀ g, propE S (encGrant g) "labelValue" = pure (userLabel g.label)) ∧
    (∀ vs, propE S (.list vs) "isEmpty" = pure (.bool vs.isEmpty)) ∧
    (∀ vs, propE S (.list vs) "nonEmpty" = pure (.bool !vs.isEmpty)) ∧
    propE S (.obj "Time") "now" = (tick S >>= fun t => pure (.time t)) ∧
    propE S (.obj "Set") "empty" = pure (.set []) ∧ propE S (.obj "Map") "empty" = pure (keyMap []) ∧
    propE S (.obj "Seq") "empty" = pure (.list []) ∧
    (∀ t, propE S (.time t) "inMillis" = pure (.int (t / 1000000))) ∧
    (∀ d : Int, propE S (.dur (d * day)) "inMillis" = pure (.int (d * 86400000))) ∧
    (∀ d, propE S (.int d) "days" = pure (.dur (d * day))) ∧
    (∀ d, propE S (.int d) "toString" = pure (.str (toString d))) ∧
    (∀ ks, propE S (keyMap ks) "keys" = pure (.list ks)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> try rfl
  · rename_i fs f; show lift (prop _ (.rcd fs) f) = _; simp only [prop]; cases AccountRules.get f fs <;> rfl
  · rename_i d; show (pure (V.int (d * day / 1000000)) : M V) = _
    rw [show d * day / 1000000 = d * 86400000 by simp only [day, second]; omega]
theorem toSet_ok (t : String) (ls : List String) :
    propE S (.list (ls.map (.enum t))) "toSet" = pure (.set ((uniq ls).map (.enum t))) := by
  show lift ((distinct _).map V.set) = _; rw [distinct_enum]; rfl
theorem toSet_str (ls : List String) :
    propE S (.list (ls.map .str)) "toSet" = pure (.set ((uniq ls).map .str)) := by
  show lift ((distinct _).map V.set) = _; rw [distinct_str]; rfl

/-- `.map` on an optional value whose function only computes. -/
theorem opt_map {f : V → M V} (e g : α → V) (o : Option α) (h : ∀ a, f (e a) = pure (g a)) :
    highE "map" f (encOpt e o) = pure (encOpt g o) := by
  cases o with
  | none => rfl
  | some a => show (f (e a) >>= fun v => pure (V.some v)) = _; rw [h]; rfl
theorem opt_getD (e : α → V) (o : Option α) (d : α) :
    methE S (encOpt e o) "getOrElse" [e d] = pure (e (o.getD d)) := by cases o <;> rfl
theorem some_map (f : V → M V) (v : V) : highE "map" f (.some v) = f v >>= fun u => pure (.some u) := rfl
theorem list_map (f : V → M V) (vs : List V) :
    highE "map" f (.list vs) = eachM f vs >>= fun us => pure (.list us) := rfl
theorem list_filter (f : V → M V) (vs : List V) :
    highE "filter" f (.list vs) = filterE f vs >>= fun us => pure (.list us) := rfl

theorem rules_ok :
    methE S (.obj "postToUserLabelRules") "configuredRulesJson" [] = (lift (orRaise S.config) >>= fun s => pure (.str s)) ∧
    (∀ raw, methE S (.obj "postToUserLabelRules") "parseConfig" [.str raw] =
      pure (encConfig ((S.parse raw).getD []))) ∧
    (∀ rs, methE S (.obj "postToUserLabelRules") "validRules" [encRules rs] =
      pure (encRules (AccountRules.validRules (S.world 0) rs))) ∧
    (∀ rs l p, methE S (.obj "postToUserLabelRules") "triggeredRules" [encRules rs, .str l, .int p] =
      (tick S >>= fun t => pure (encRules (triggered (S.world t) rs l p)))) ∧
    (∀ r u, methE S (.obj "postToUserLabelRules") "isExcluded" [encRule r, encUser u] =
      pure (.bool (excluded (S.world 0) r u))) ∧
    (∀ rs, methE S (.obj "postToUserLabelRules") "needsMediaLookup" [encRules rs] =
      pure (.bool ((conds rs).any mediaOnly))) := by
  have go : ∀ f args, methE S (.obj "postToUserLabelRules") f args = rules S f args := fun _ _ => rfl
  obtain ⟨a, b, c, d, e, _, g, _⟩ := exported_ok
  refine ⟨?_, fun raw => ?_, fun rs => ?_, fun rs l p => ?_, fun r u => ?_, fun rs => ?_⟩ <;>
  simp only [go, rules, a, b, c, d, e, g, lib_parse, lib_valid, lib_triggered, lib_excluded, lib_media, lift_ok,
    String.reduceEq, reduceIte, Bool.true_eq_false, false_and, or_false, or_self, List.isEmpty_nil, and_self, lift_map]
theorem rules_valid (rs : List Rule) (h : ∀ r ∈ rs, validRule (S.world 0) r = true) :
    methE S (.obj "postToUserLabelRules") "maxScanSize" [encRules rs] = pure (.int (maxScan rs)) ∧
    ∀ ps, methE S (.obj "postToUserLabelRules") "matchingOutputs" [encRules rs, encPosts ps] =
      (tick S >>= fun t => pure (.list ((outputs (S.world t) rs ps).map encOutput))) := by
  have go : ∀ f args, methE S (.obj "postToUserLabelRules") f args = rules S f args := fun _ _ => rfl
  obtain ⟨_, _, _, _, _, a, _, b⟩ := exported_ok
  refine ⟨?_, fun ps => ?_⟩ <;>
  simp only [go, rules, a, b, lib_scan _ _ rs h, lib_outputs _ _ rs _ h, lift_ok,
    String.reduceEq, reduceIte, Bool.true_eq_false, false_and, or_true, or_self]

theorem calls_ok :
    (∀ k, methE S (.obj "#Tweet<tweetypie/federated/pureCoreData>") "fetch" [.int k, unit] =
      (act (.author k) (S.author k).res >>= fun o => pure (.rcd [("v", encOpt (fun u => .rcd [("user", .int u)]) o)]))) ∧
    (∀ k, methE S (.obj "#User<gizmoduck/composite>") "fetch" [.int k, .tup (.rcd [("includeProtected", .bool true)])
        (.set [.enum "" "Safety", .enum "" "Labels"])] =
      (act (.account k) (S.account k).res >>= fun o => pure (.rcd [("v", encOpt encAccount o)]))) ∧
    (∀ k, methE S (.obj "#User<platform-manipulation/isHighPageRankV2>") "fetch" [.int k, unit] =
      (act (.highRank k) (S.highRank k).res >>= fun o =>
        pure (.rcd [("v", encOpt (fun b => .rcd [("isHighPageRankUser", .bool b)]) o)]))) ∧
    (∀ k, methE S (.obj "#User<platform-manipulation/isGreyBadge>") "fetch" [.int k, unit] =
      (act (.grey k) (S.grey k).res >>= fun o => pure (.rcd [("v", encOpt .bool o)]))) ∧
    (∀ k, methE S (.obj "#<visibility/baseTweetSafetyLabelMap>") "fetch" [.int k, unit] =
      (act (.labels k) (S.labels k).res >>= fun o =>
        pure (.rcd [("v", encOpt (fun m => .rcd [("labels", encOpt (fun ls => keyMap (ls.map postLabel)) m)]) o)]))) ∧
    (∀ k, methE S (.obj "tweetUtil") "originalTweetForRetweet" [.int k] =
      (act (.original k) (orRaise (S.original k)) >>= fun i => pure (.int i))) ∧
    (∀ k, methE S (.obj "utils") "postOrQuotedPostHasMedia" [.int k] =
      (act (.media k) (orRaise (S.media k)) >>= fun b => pure (.bool b))) ∧
    (∀ s, methE S (.obj "LogIndex") "info" [.str "content_understanding_strato", .str s] =
      (act (.log s) (done (S.log s)) >>= fun _ => pure unit)) := by
  simp only [← act_map]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
theorem page_ok (u n : Int) :
    methE S (.obj "#<profile/timelines/userTimeline/edgeBySource>") "paginate"
      [.tup (.obj "Begin") (.rcd [("source", .tup (.obj "#User") (.int u)), ("limit", .int n), ("startAt", .none),
        ("direction", .enum "" "Descending")])] =
    (act (.page u n) (orRaise (S.page u n)) >>= fun ids =>
      pure (.rcd [("data", .list (ids.map fun i => .rcd [("to", .int i)]))])) := by
  rw [← act_map]; rfl
theorem put_ok (u : Int) (gs : List Grant) :
    methE S (.obj "#<hmli/gizmoduckSetUserLabels>") "put" [.int u, .list (gs.map encGrant)] =
      (act (.put u gs) (done (S.put u gs)) >>= fun _ => pure unit) := by
  rw [← act_map]
  show (match decAll decGrant (gs.map encGrant) with
    | some gs => act (.put u gs) ((done (S.put u gs)).map fun _ => unit) | none => halt) = _
  rw [decAll_map _ _ decGrant_enc]
theorem mkString_ok (ss : List String) (sep : String) :
    methE S (.list (ss.map V.str)) "mkString" [.str sep] = pure (.str (sep.intercalate ss)) := by
  show (match decAll _ (ss.map V.str) with | some ss => pure (V.str (sep.intercalate ss)) | none => halt) = _
  rw [decAll_map _ (V.str ·) fun _ => rfl]
theorem small_ok :
    (∀ n, methE S (.obj "stats") "counter" [.str n] = pure (.tup (.obj "counter") (.str n))) ∧
    (∀ n, methE S (.tup (.obj "counter") (.str n)) "incr" [.int 1] = act (.count n) (.ok unit)) ∧
    (∀ t l, methE S (.obj "Thrift") "labelOfEnum" [.enum t l] = pure (.str l)) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
omit S in
theorem arithE_ok :
    (∀ s t, arithE "+" (.str s) (.str t) = pure (.str (s ++ t))) ∧
    (∀ a b, arithE "+" (.int a) (.int b) = pure (.int (a + b))) ∧
    (∀ a b, arithE ">" (.int a) (.int b) = pure (.bool (decide (b < a)))) ∧
    (∀ s t, arithE "==" (.enum "" s) (.enum "" t) = pure (.bool (s == t))) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun s t => ?_⟩
  simp [arithE, arith, eqR, sameV, map_ok, lift_ok]
omit S in
theorem ctor_ok :
    (∀ v, (ctor "Some" [v]).getD halt = pure (.some v)) ∧
    (∀ v, (ctor "Begin" [v]).getD halt = pure (.tup (.obj "Begin") v)) ∧
    (ctor "Set" [.enum "" "Safety", .enum "" "Labels"]).getD halt = pure (.set [.enum "" "Safety", .enum "" "Labels"]) ∧
    (∀ v, applyTo (.obj "#User") [v] = pure (.tup (.obj "#User") v)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, fun _ => rfl⟩; krfl

/-! The optional parts of what a fetch returns. -/

theorem getD_bool (o : Option Bool) (b : Bool) :
    methE S (encOpt .bool o) "getOrElse" [.bool b] = pure (.bool (o.getD b)) := opt_getD S .bool o b
theorem getD_set (e : String → V) (o : Option (List String)) :
    methE S (encOpt (fun ls => .set (ls.map e)) o) "getOrElse" [.set []] = pure (.set ((o.getD []).map e)) :=
  opt_getD S (fun ls : List String => .set (ls.map e)) o []
theorem getD_map (o : Option (List String)) :
    methE S (encOpt (fun ls => keyMap (ls.map postLabel)) o) "getOrElse" [keyMap []] =
      pure (keyMap ((o.getD []).map postLabel)) := opt_getD S (fun ls : List String => keyMap (ls.map postLabel)) o []
theorem opt_user (o : Option Int) : highE "map" (fun v => propE S v "user")
    (encOpt (fun u : Int => .rcd [("user", .int u)]) o) = pure (encOpt .int o) := opt_map _ _ o fun _ => rfl
theorem opt_rank (o : Option Bool) : highE "map" (fun v => propE S v "isHighPageRankUser")
    (encOpt (fun b : Bool => .rcd [("isHighPageRankUser", .bool b)]) o) = pure (encOpt .bool o) := opt_map _ _ o fun _ => rfl
theorem opt_nsfwUser (o : Option Account) : highE "map" (fun u => propE S u "safety" >>= fun a =>
      highE "map" (fun v => propE S v "nsfwUser") a >>= fun v => methE S v "getOrElse" [.bool false]) (encOpt encAccount o) =
    pure (encOpt .bool (o.map fun a => (a.safety.map Prod.fst).getD false)) := by
  rcases o with _ | ⟨_ | _, _⟩ <;> rfl
theorem opt_nsfwAdmin (o : Option Account) : highE "map" (fun u => propE S u "safety" >>= fun a =>
      highE "map" (fun v => propE S v "nsfwAdmin") a >>= fun v => methE S v "getOrElse" [.bool false]) (encOpt encAccount o) =
    pure (encOpt .bool (o.map fun a => (a.safety.map Prod.snd).getD false)) := by
  rcases o with _ | ⟨_ | _, _⟩ <;> rfl
theorem names_of (t : String) (ls : List α) (e : α → V) (n : α → String)
    (h : ∀ a, propE S (e a) "labelValue" = pure (.enum t (n a))) :
    highE "map" (fun u => propE S u "labelValue" >>= fun a => methE S (.obj "Thrift") "labelOfEnum" [a])
      (.list (ls.map e)) = pure (.list ((ls.map n).map .str)) := by
  rw [list_map, eachM_val _ (fun a => .str (n a))]
  · simp only [M_pure_bind, List.map_map, Function.comp_def]
  · intro a; rw [h]; rfl
theorem opt_labels (o : Option Account) : highE "map" (fun u => propE S u "labels" >>= fun a =>
      highE "map" (fun u => propE S u "labels" >>= fun a =>
        highE "map" (fun u => propE S u "labelValue" >>= fun a => methE S (.obj "Thrift") "labelOfEnum" [a]) a >>= fun v =>
          propE S v "toSet") a >>= fun v => methE S v "getOrElse" [.set []]) (encOpt encAccount o) =
    pure (encOpt (fun ls => .set (ls.map .str)) (o.map fun a => uniq (a.labels.getD []))) := by
  refine (opt_map _ (fun a : Account => .set ((uniq (a.labels.getD [])).map .str)) o fun a => ?_).trans (by cases o <;> rfl)
  show (highE "map" _ (encOpt (fun ls : List String => V.rcd [("labels",
    .list (ls.map fun l => .rcd [("labelValue", userLabel l)]))]) a.labels) >>= _) = _
  rw [opt_map _ (fun ls : List String => .set ((uniq ls).map .str)) a.labels]
  · cases a.labels <;> rfl
  · intro ls
    show (highE "map" _ (.list (ls.map fun l => .rcd [("labelValue", userLabel l)])) >>= _) = _
    rw [names_of S _ ls _ id fun _ => rfl, M_pure_bind, toSet_str, List.map_id]
theorem opt_postLabels (o : Option (Option (List String))) : highE "map" (fun u => propE S u "labels" >>= fun a =>
      methE S a "getOrElse" [keyMap []] >>= fun v => propE S v "keys" >>= fun v => propE S v "toSet")
      (encOpt (fun m => .rcd [("labels", encOpt (fun ls : List String => keyMap (ls.map postLabel)) m)]) o) =
    pure (encOpt (fun ls => .set (ls.map postLabel)) (o.map fun m => uniq (m.getD []))) := by
  refine (opt_map _ (fun m : Option (List String) => .set ((uniq (m.getD [])).map postLabel)) o fun m => ?_).trans
    (by cases o <;> rfl)
  show (methE S (encOpt (fun ls : List String => keyMap (ls.map postLabel)) m) "getOrElse" [keyMap []] >>= _) = _
  rw [getD_map]; exact toSet_ok S _ _
end

theorem pure_or (x y : Bool) : (if x = true then pure (V.bool true) else pure (V.bool y) : M V) = pure (.bool (x || y)) := by
  cases x <;> rfl

/-- Evaluate concrete syntax. -/
macro "go" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [
  ev, bindE, tuple, AccountRules.get, M_pure_bind, M_bind_assoc, pure_or, names, propE_ok, rules_ok, calls_ok,
  page_ok, put_ok, small_ok, arithE_ok, ctor_ok, list_map, list_filter, Option.bind_some, Option.bind_none,
  getD_bool, getD_set, opt_user, opt_rank, opt_nsfwUser, opt_nsfwAdmin, opt_labels, opt_postLabels, as_user, as_post,
  String.reduceEq, reduceIte, Bool.false_eq_true, Int.cast_ofNat_Int, Int.natCast_zero, Int.natCast_one, List.isEmpty_map, $xs,*])

theorem context_eq (a : Option Account) (h g : Option Bool) :
    (⟨(a.map fun a => (a.safety.map Prod.fst).getD false).getD false,
      (a.map fun a => (a.safety.map Prod.snd).getD false).getD false, h.getD false || g.getD false,
      (a.map fun a => uniq (a.labels.getD [])).getD []⟩ : User) = context a h g := by
  rcases a with _ | ⟨_ | _, _ | _⟩ <;> rfl

theorem edges_to (S : Site) (ids : List Int) : eachM (fun v => propE S v "to")
    (ids.map fun i => .rcd [("to", .int i)]) = pure (ids.map V.int) :=
  eachM_val (fun i : Int => .rcd [("to", .int i)]) V.int ids fun _ => rfl
theorem grant_names (S : Site) (gs : List Grant) :
    eachM (fun u => propE S u "labelValue" >>= fun a => methE S (.obj "Thrift") "labelOfEnum" [a]) (gs.map encGrant) =
      pure ((gs.map Grant.label).map V.str) := by
  rw [eachM_val encGrant (fun g => .str g.label) gs fun _ => rfl, List.map_map]; rfl

/-- Every event, every answer from outside and every clock: the source's block does what
`handle` does, in the same order, and returns `Ok` when `handle` returns. -/
theorem executeOp_source (S : Site) (e : Event) :
    executeOp S e = handle S e >>= fun _ => pure (.enum "" "Ok") := by
  simp only [executeOp, look, processor, String.reduceEq, reduceIte, bindE]
  go [encEvent]
  simp only [handle, beq_iff_eq]
  by_cases ha : e.action = "Applied"
  case neg => simp only [ha, reduceIte, M_pure_bind]
  simp only [ha, reduceIte, M_bind_assoc]
  refine M_congr fun raw => ?_
  rw [show AccountRules.validRules (S.world 0) ((S.parse raw).getD []) = inForce S raw from rfl]
  have hv : ∀ t, ∀ r ∈ triggered (S.world t) (inForce S raw) e.label e.post, validRule (S.world 0) r = true :=
    fun t r hr => inForce_valid S 0 (List.mem_filter.mp hr).1
  generalize inForce S raw = rs at hv ⊢
  have count : ∀ (f : M V), ((if rs.isEmpty = true then act (.count "invalid_post_to_user_label_rules") (.ok unit)
      else pure unit) >>= fun _ => f) = (warn rs >>= fun _ => f) := by
    intro f; unfold warn; cases rs.isEmpty <;> rfl
  rw [count]
  refine M_congr fun _ => ?_
  simp only [withRules, M_bind_assoc]
  refine M_congr fun t => ?_
  specialize hv t
  generalize triggered (S.world t) rs e.label e.post = tr at hv ⊢
  cases tr.isEmpty
  case true => rfl
  simp only [Bool.not_false, Bool.false_eq_true, reduceIte, M_bind_assoc]
  refine M_congr fun author => ?_
  cases author with
  | none => rfl
  | some user =>
    rw [show encOpt V.int (some user) = .some (.int user) from rfl, some_map]
    simp only [forAuthor, M_bind_assoc]
    go []
    refine M_congr fun a => M_congr fun h => M_congr fun g => ?_
    rw [context_eq]
    have hel : ∀ r ∈ tr.filter fun r => !excluded (S.world 0) r (context a h g), validRule (S.world 0) r = true :=
      fun r hr => hv r (List.mem_filter.mp hr).1
    rw [filterE_map encRule fun r => !excluded (S.world 0) r (context a h g)]
    case h => intro r; go []
    generalize (tr.filter fun r => !excluded (S.world 0) r (context a h g)) = el at hel ⊢
    obtain ⟨hs, ho⟩ := rules_valid S el hel
    go [hs]
    refine bind_via encPosts (m' := postsFor S el user) ?_ (M_congr fun ps => ?_)
    · simp only [postsFor, decide_eq_true_eq]
      by_cases h0 : 0 < maxScan el
      case neg => simp only [h0, reduceIte]; rfl
      simp only [h0, reduceIte, M_bind_assoc]
      refine M_congr fun ids => ?_
      rw [edges_to, M_pure_bind,
        eachM_map V.int (lookup S ((conds el).any mediaOnly)) encPost ids, M_bind_assoc]
      · rfl
      intro i
      simp only [lookup, M_bind_assoc]
      go []
      refine M_congr fun o => M_congr fun ls => ?_
      cases (conds el).any mediaOnly <;> cases ls <;> simp only [reduceIte, Bool.false_eq_true] <;> go [] <;> rfl
    · go [ho, M_bind_assoc]
      refine M_congr fun t => ?_
      generalize outputs (S.world t) el ps = out
      unfold write
      cases out.isEmpty
      case true => rfl
      simp only [Bool.not_false, Bool.false_eq_true, reduceIte, M_bind_assoc]
      refine M_congr fun now => ?_
      rw [eachM_val _ (fun o => encGrant (grant (now / 1000000) o)) out]
      · rw [show (out.map fun o => encGrant (grant (now / 1000000) o)) = (out.map (grant (now / 1000000))).map encGrant by
          simp]
        go [grant_names, mkString_ok]
        rw [show (out.map (grant (now / 1000000))).map Grant.label = out.map Prod.fst by simp [grant]]
        rfl
      intro o; go []
      by_cases h : 0 < o.2 <;> simp only [h, decide_true, decide_false, reduceIte, Bool.false_eq_true] <;> go [] <;>
        simp only [encGrant, grant, h, reduceIte] <;> rfl

/-! ## What a run writes, and whether it is acknowledged -/

def puts (tr : List Act) : List (Int × List Grant) :=
  tr.filterMap fun a => match a with | .put u gs => some (u, gs) | _ => none
/-- The calls to `gizmoduckSetUserLabels` in one run, successful or not. -/
def writes (S : Site) (e : Event) : List (Int × List Grant) := puts (handle S e {}).2.trace
/-- The operation returned `Ok`. Otherwise it stopped with an error. -/
def acked (S : Site) (e : Event) : Bool := match (handle S e {}).1 with | .ok _ => true | .error _ => false

/-- `none` if the call failed. -/
def Reply.val : Reply α → Option (Option α)
  | .failed => none
  | .missing => some none
  | .got a => some (some a)
def postOf (S : Site) (checkMedia : Bool) (id : Int) : Option Post :=
  (S.original id).bind fun o => (S.labels o).val.bind fun ls =>
    (if checkMedia then S.media o else some false).bind fun m => some ⟨id, uniq (ls.join.getD []), m⟩
def postsOf (S : Site) (checkMedia : Bool) : List Int → Option (List Post)
  | [] => some []
  | i :: is => (postOf S checkMedia i).bind fun p => (postsOf S checkMedia is).bind fun ps => some (p :: ps)
/-- The posts judged for these rules, or `none` if a call failed. -/
def judged (S : Site) (el : List Rule) (user : Int) : Option (List Post) :=
  if 0 < maxScan el then (S.page user (maxScan el)).bind (postsOf S ((conds el).any mediaOnly)) else some []

/-- The rules left for an account, from the event and the first clock reading. -/
def rulesFor (S : Site) (e : Event) (raw : String) (u : User) : List Rule :=
  (triggered (S.world (S.clock 0)) (inForce S raw) e.label e.post).filter fun r => !excluded (S.world 0) r u
/-- What the operation decides: `none` if a needed call fails first, `some none` if it returns
without writing, or the account and the labels it tries to write. -/
def plan (S : Site) (e : Event) : Option (Option (Int × List Grant)) :=
  if e.action = "Applied" then S.config.bind fun raw =>
    if (triggered (S.world (S.clock 0)) (inForce S raw) e.label e.post).isEmpty then some none else
    (S.author e.post).val.bind fun author => match author with
    | none => some none
    | some user => (S.account user).val.bind fun a => (S.highRank user).val.bind fun h => (S.grey user).val.bind fun g =>
      (judged S (rulesFor S e raw (context a h g)) user).bind fun ps =>
        let out := outputs (S.world (S.clock 1)) (rulesFor S e raw (context a h g)) ps
        if out.isEmpty then some none else some (some (user, out.map (grant (S.clock 2 / 1000000))))
  else some none

/-- `m` returns `r`, reads no clock and writes nothing. -/
def Does (m : M α) (r : Option α) : Prop :=
  ∀ s, ∃ tr, puts tr = [] ∧ m s = (orRaise r, { s with trace := s.trace ++ tr })

theorem puts_append (a b : List Act) : puts (a ++ b) = puts a ++ puts b := List.filterMap_append
theorem does_pure (a : α) : Does (pure a) (some a) := fun s => ⟨[], rfl, by simp [pure, orRaise]⟩
theorem does_act {a : Act} (h : puts [a] = []) (r : Option α) : Does (act a (orRaise r)) r := fun _ => ⟨[a], h, rfl⟩
theorem res_val (r : Reply α) : r.res = orRaise r.val := by cases r <;> rfl
theorem does_reply {a : Act} (h : puts [a] = []) (r : Reply α) : Does (act a r.res) r.val := by
  rw [res_val]; exact does_act h _
theorem does_bind {m : M α} {r : Option α} {f : α → M β} {g : α → Option β} (h : Does m r) (h' : ∀ a, Does (f a) (g a)) :
    Does (m >>= f) (r.bind g) := by
  intro s; obtain ⟨tr, hp, he⟩ := h s
  cases r with
  | none => exact ⟨tr, hp, by simp only [bind, he, orRaise, Option.bind_none]⟩
  | some a =>
    obtain ⟨tr', hp', he'⟩ := h' a { s with trace := s.trace ++ tr }
    exact ⟨tr ++ tr', by rw [puts_append, hp, hp']; rfl, by
      simp only [bind, he, orRaise, he', Option.bind_some, List.append_assoc]⟩
theorem does_lookup (S : Site) (c : Bool) (i : Int) : Does (lookup S c i) (postOf S c i) := by
  refine does_bind (does_act (a := .original i) rfl _) fun o => does_bind (does_reply (a := .labels o) rfl _) fun ls => ?_
  cases c
  · exact does_pure _
  · exact does_bind (does_act (a := .media o) rfl _) fun m => does_pure _
theorem does_posts (S : Site) (c : Bool) (is : List Int) : Does (eachM (lookup S c) is) (postsOf S c is) := by
  induction is with
  | nil => exact does_pure _
  | cons i is ih => exact does_bind (does_lookup S c i) fun p => does_bind ih fun ps => does_pure _
theorem does_postsFor (S : Site) (el : List Rule) (u : Int) : Does (postsFor S el u) (judged S el u) := by
  unfold postsFor judged; split
  · exact does_bind (does_act (a := .page u (maxScan el)) rfl _) fun _ => does_posts S _ _
  · exact does_pure _

/-- The end of a run, given the plan. -/
def Follows (S : Site) (e : Event) (p : Option (Option (Int × List Grant))) (r : Except Err Unit × St) : Prop :=
  match p with
  | none => r.1 = .error .raised ∧ puts r.2.trace = []
  | some none => r.1 = .ok () ∧ puts r.2.trace = []
  | some (some (u, gs)) => r.1 = done (S.put u gs && S.log (message u e.post (gs.map Grant.label))) ∧
      puts r.2.trace = [(u, gs)]

theorem follows_bind {S : Site} {e : Event} {m : M α} {r : Option α} {f : α → M Unit}
    {g : α → Option (Option (Int × List Grant))} (h : Does m r) (s : St) (hp : puts s.trace = [])
    (h' : ∀ a s', s'.ticks = s.ticks → puts s'.trace = [] → Follows S e (g a) (f a s')) :
    Follows S e (r.bind g) ((m >>= f) s) := by
  obtain ⟨tr, ht, he⟩ := h s
  have hq : puts (s.trace ++ tr) = [] := by rw [puts_append, hp, ht]; rfl
  cases r with
  | none => simp only [bind, he, orRaise]; exact ⟨rfl, hq⟩
  | some a => simp only [bind, he, orRaise]; exact h' a _ rfl hq

theorem follows_write (S : Site) (e : Event) (u : Int) (out : List (String × Int)) (s : St) (ht : s.ticks = 2)
    (hp : puts s.trace = []) : Follows S e
      (if out.isEmpty then some none else some (some (u, out.map (grant (S.clock 2 / 1000000))))) (write S e u out s) := by
  unfold write; cases out.isEmpty
  case true => exact ⟨rfl, hp⟩
  simp only [Bool.false_eq_true, reduceIte, bind, tick, act, ht]
  have hl : (out.map (grant (S.clock 2 / 1000000))).map Grant.label = out.map Prod.fst := by simp [grant]
  refine ⟨?_, ?_⟩ <;> rw [show ∀ b, done b = if b = true then .ok () else .error .raised from fun _ => rfl]
  · rw [hl]; cases S.put u _ <;> cases S.log _ <;> rfl
  · cases S.put u _ <;> simp [puts_append, hp] <;> rfl

/-- One run ends exactly as planned. -/
theorem handle_follows (S : Site) (e : Event) : Follows S e (plan S e) (handle S e {}) := by
  unfold handle plan; split
  case isFalse => exact ⟨rfl, rfl⟩
  have cfg : Does (lift (orRaise S.config)) S.config := fun s => ⟨[], rfl, by simp [lift]⟩
  refine follows_bind cfg _ rfl fun raw s ht hp => ?_
  have hw : ∃ s', s'.ticks = 0 ∧ puts s'.trace = [] ∧
      ∀ f : M Unit, (warn (inForce S raw) >>= fun _ => f) s = f s' := by
    unfold warn; cases (inForce S raw).isEmpty
    · exact ⟨s, ht, hp, fun _ => rfl⟩
    · exact ⟨{ s with trace := s.trace ++ [.count "invalid_post_to_user_label_rules"] }, ht,
        by rw [puts_append, hp]; rfl, fun _ => rfl⟩
  obtain ⟨s, ht, hp, hs⟩ := hw
  rw [hs]; unfold withRules
  simp only [bind, tick, ht]
  cases (triggered (S.world (S.clock 0)) (inForce S raw) e.label e.post).isEmpty
  case true => exact ⟨rfl, hp⟩
  simp only [Bool.false_eq_true, reduceIte]
  refine follows_bind (does_reply rfl _) _ hp fun author s1 h1 hp => ?_
  cases author with
  | none => exact ⟨rfl, hp⟩
  | some u =>
    refine follows_bind (does_reply rfl _) _ hp fun a s2 h2 hp => ?_
    refine follows_bind (does_reply rfl _) _ hp fun h s3 h3 hp => ?_
    refine follows_bind (does_reply rfl _) _ hp fun g s4 h4 hp => ?_
    refine follows_bind (does_postsFor S _ u) _ hp fun ps s5 h5 hp => ?_
    have t : s5.ticks = 1 := by rw [h5, h4, h3, h2, h1]
    show Follows S e _ (write S e u (outputs (S.world (S.clock s5.ticks)) _ ps) { s5 with ticks := s5.ticks + 1 })
    rw [t]; exact follows_write S e u _ _ rfl hp

/-- A run makes at most one write, exactly the planned one. -/
theorem writes_eq (S : Site) (e : Event) : writes S e = match plan S e with | some (some w) => [w] | _ => [] := by
  have := handle_follows S e; unfold writes
  rcases h : plan S e with _ | _ | ⟨u, gs⟩ <;> rw [h] at this <;> exact this.2
/-- It returns `Ok` exactly when no needed call failed, including the write and the log line. -/
theorem acked_eq (S : Site) (e : Event) : acked S e = match plan S e with
    | none => false
    | some none => true
    | some (some (u, gs)) => S.put u gs && S.log (message u e.post (gs.map Grant.label)) := by
  have := handle_follows S e; unfold acked
  rcases h : plan S e with _ | _ | ⟨u, gs⟩ <;> rw [h] at this <;> rw [this.1]
  simp only [done]; cases (S.put u gs && S.log _) <;> rfl
theorem mem_writes (S : Site) (e : Event) (w : Int × List Grant) : w ∈ writes S e ↔ plan S e = some (some w) := by
  rw [writes_eq]; rcases plan S e with _ | _ | w' <;> simp [eq_comm]

theorem mem_rulesFor (S : Site) (e : Event) (raw : String) (u : User) (r : Rule) :
    r ∈ rulesFor S e raw u ↔ r ∈ inForce S raw ∧ r.enabled = true ∧ (∃ l ∈ r.triggers, same (S.world 0) l e.label = true) ∧
      recent (S.world (S.clock 0)) e.post r.triggerAge = true ∧ excluded (S.world 0) r u = false := by
  simp only [rulesFor, triggered, List.mem_filter, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨a, ⟨b, c⟩, d⟩, e⟩; exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨a, ⟨b, c⟩, d⟩, e⟩

/-- Everything needed for a write, and what it says. All conditions are necessary and together
they are sufficient. The three clock readings are the trigger, the judgement and the write. -/
theorem plan_write_iff (S : Site) (e : Event) (u : Int) (gs : List Grant) : plan S e = some (some (u, gs)) ↔
    e.action = "Applied" ∧ ∃ raw a h g ps, S.config = some raw ∧ S.author e.post = .got u ∧
      (S.account u).val = some a ∧ (S.highRank u).val = some h ∧ (S.grey u).val = some g ∧
      judged S (rulesFor S e raw (context a h g)) u = some ps ∧
      gs = (outputs (S.world (S.clock 1)) (rulesFor S e raw (context a h g)) ps).map (grant (S.clock 2 / 1000000)) ∧
      gs ≠ [] := by
  have val : ∀ {α} (r : Reply α) (a : α), r.val = some (some a) ↔ r = .got a := by
    intro α r a; cases r <;> simp [Reply.val]
  unfold plan; constructor
  · intro H; split at H
    case isFalse => simp at H
    rename_i ha
    obtain ⟨raw, hr, H⟩ := Option.bind_eq_some_iff.mp H
    split at H
    · simp at H
    obtain ⟨author, hu, H⟩ := Option.bind_eq_some_iff.mp H
    cases author with
    | none => simp at H
    | some v =>
      obtain ⟨a, h1, H⟩ := Option.bind_eq_some_iff.mp H
      obtain ⟨h, h2, H⟩ := Option.bind_eq_some_iff.mp H
      obtain ⟨g, h3, H⟩ := Option.bind_eq_some_iff.mp H
      obtain ⟨ps, h4, H⟩ := Option.bind_eq_some_iff.mp H
      simp only at H; split at H
      · simp at H
      · rename_i hn
        simp only [Option.some.injEq, Prod.mk.injEq] at H; obtain ⟨rfl, rfl⟩ := H
        exact ⟨ha, raw, a, h, g, ps, hr, (val _ _).mp hu, h1, h2, h3, h4, rfl, by simpa using hn⟩
  · rintro ⟨ha, raw, a, h, g, ps, hr, hu, h1, h2, h3, h4, rfl, hn⟩
    have hn' : (outputs (S.world (S.clock 1)) (rulesFor S e raw (context a h g)) ps).isEmpty = false := by
      simpa using hn
    have ht : (triggered (S.world (S.clock 0)) (inForce S raw) e.label e.post).isEmpty = false := by
      cases hc : triggered (S.world (S.clock 0)) (inForce S raw) e.label e.post with
      | nil => simp [rulesFor, hc, outputs, hits, uniq, uniqBy] at hn'
      | cons => rfl
    simp only [ha, reduceIte, hr, Option.bind_some, ht, Bool.false_eq_true, (val _ _).mpr hu, h1, h2, h3, h4, hn']

/-- A label is part of the write exactly when some rule in force is enabled, triggered, not
excluded and fires on the posts that came back. -/
theorem label_written_iff (S : Site) (e : Event) (u : Int) (l : String) :
    (∃ gs, (u, gs) ∈ writes S e ∧ l ∈ gs.map Grant.label) ↔
      e.action = "Applied" ∧ ∃ raw a h g ps, S.config = some raw ∧ S.author e.post = .got u ∧
        (S.account u).val = some a ∧ (S.highRank u).val = some h ∧ (S.grey u).val = some g ∧
        judged S (rulesFor S e raw (context a h g)) u = some ps ∧
        ∃ r ∈ rulesFor S e raw (context a h g), applyArm (S.world 0) r.label = some l ∧
          ruleFires (S.world (S.clock 1)) r ps = true := by
  have key : ∀ el ps, l ∈ ((outputs (S.world (S.clock 1)) el ps).map (grant (S.clock 2 / 1000000))).map Grant.label ↔
      ∃ r ∈ el, applyArm (S.world 0) r.label = some l ∧ ruleFires (S.world (S.clock 1)) r ps = true := by
    intro el ps
    rw [List.map_map, show Grant.label ∘ grant (S.clock 2 / 1000000) = Prod.fst from rfl]
    simp only [outputs, List.map_map, Function.comp_def, List.map_id', mem_uniq]
    constructor
    · intro h; obtain ⟨⟨a, t⟩, ho, rfl⟩ := List.mem_map.mp h
      obtain ⟨r, hr, hf, hl, _⟩ := (mem_hits _ _ _ _ _).mp ho; exact ⟨r, hr, hl, hf⟩
    · rintro ⟨r, hr, hl, hf⟩
      exact List.mem_map.mpr ⟨(l, r.ttl), (mem_hits _ _ _ _ _).mpr ⟨r, hr, hf, hl, rfl⟩, rfl⟩
  constructor
  · rintro ⟨gs, hw, hl⟩
    obtain ⟨ha, raw, a, h, g, ps, h1, h2, h3, h4, h5, h6, rfl, _⟩ := (plan_write_iff S e u gs).mp ((mem_writes ..).mp hw)
    exact ⟨ha, raw, a, h, g, ps, h1, h2, h3, h4, h5, h6, (key _ _).mp hl⟩
  · rintro ⟨ha, raw, a, h, g, ps, h1, h2, h3, h4, h5, h6, hr⟩
    have hl := (key _ _).mpr hr
    exact ⟨_, (mem_writes ..).mpr ((plan_write_iff S e u _).mpr
      ⟨ha, raw, a, h, g, ps, h1, h2, h3, h4, h5, h6, rfl, by rintro hn; rw [hn] at hl; simp at hl⟩), hl⟩

/-- Every label in a write starts at the write's clock reading and ends one to seven whole days later. -/
theorem grants_expire (S : Site) (e : Event) (u : Int) (gs : List Grant) (h : (u, gs) ∈ writes S e) :
    (gs.map Grant.label).Nodup ∧ ∀ g ∈ gs, g.id = 0 ∧ g.byUser = "Grox" ∧ g.source = "Grox" ∧
      g.created = S.clock 2 / 1000000 ∧ ∃ d : Int, 1 ≤ d ∧ d ≤ 7 ∧ g.expires = some (g.created + d * 86400000) := by
  obtain ⟨_, raw, a, h, g, ps, _, _, _, _, _, _, rfl, _⟩ := (plan_write_iff S e u gs).mp ((mem_writes ..).mp h)
  refine ⟨?_, fun x hx => ?_⟩
  · rw [List.map_map, show Grant.label ∘ grant (S.clock 2 / 1000000) = Prod.fst from rfl]; exact outputs_nodup _ _ _
  obtain ⟨⟨l, t⟩, ho, rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨r, hr, _, _, rfl⟩, _⟩ := (outputs_iff _ _ _ _ _).mp ho
  have := validRule_parts _ (inForce_valid S 0 ((mem_rulesFor ..).mp hr).1)
  exact ⟨rfl, rfl, rfl, rfl, r.ttl, by omega, by omega, by simp [grant, this.2.2.1]⟩

/-! ## When a run does nothing, and when it fails -/

section
variable (S : Site) (e : Event)

/-- Any action but `Applied` is acknowledged without a single outside call. Removing a post label
never removes an account label here. -/
theorem other_actions_ignored (h : e.action ≠ "Applied") : handle S e {} = (.ok (), {}) := by
  simp [handle, h]; rfl
/-- With no rules in force the event is counted and acknowledged. It is not kept for later. -/
theorem no_rules_acknowledged (raw : String) (h : S.config = some raw) (hr : inForce S raw = [])
    (ha : e.action = "Applied") : acked S e = true ∧ writes S e = [] ∧
      (handle S e {}).2.trace = [.count "invalid_post_to_user_label_rules"] := by
  have : handle S e {} = (.ok (), ⟨1, [.count "invalid_post_to_user_label_rules"]⟩) := by
    simp [handle, ha, h, hr, orRaise, lift, warn, withRules, act, bind, tick, triggered, pure]
  simp [acked, writes, this, puts]
/-- Text the parser rejects is such a case. -/
theorem rejected_text_acknowledged (raw : String) (h : S.config = some raw) (hr : S.parse raw = none)
    (ha : e.action = "Applied") : acked S e = true ∧ writes S e = [] :=
  have : inForce S raw = [] := by simp [inForce, hr, AccountRules.validRules]
  ⟨(no_rules_acknowledged S e raw h this ha).1, (no_rules_acknowledged S e raw h this ha).2.1⟩
/-- A failing switch lookup is different: the run fails before doing anything. -/
theorem failed_switch_raises (h : S.config = none) (ha : e.action = "Applied") :
    handle S e {} = (.error .raised, {}) := by
  simp [handle, ha, h, orRaise, lift, bind]
/-- If the post's author cannot be found, the event is acknowledged and dropped. -/
theorem missing_author_acknowledged (raw : String) (h : S.config = some raw) (hu : S.author e.post = .missing) :
    acked S e = true ∧ writes S e = [] := by
  have : plan S e = some none := by
    unfold plan; split
    · simp only [h, Option.bind_some, hu, Reply.val]; split <;> rfl
    · rfl
  simp [acked_eq, writes_eq, this]
/-- A failed lookup of the account, its rank or its badge fails the run, and nothing is written. -/
theorem failed_lookup_raises (raw : String) (u : Int) (h : S.config = some raw) (ha : e.action = "Applied")
    (ht : triggered (S.world (S.clock 0)) (inForce S raw) e.label e.post ≠ []) (hu : S.author e.post = .got u)
    (hf : S.account u = .failed ∨ S.highRank u = .failed ∨ S.grey u = .failed) :
    acked S e = false ∧ writes S e = [] := by
  have : plan S e = none := by
    unfold plan
    simp only [ha, reduceIte, h, Option.bind_some, List.isEmpty_iff, ht, hu, Reply.val]
    rcases hf with hf | hf | hf <;> rw [hf] <;> cases S.account u <;> cases S.highRank u <;> rfl
  simp [acked_eq, writes_eq, this]

/-- A record that is missing, not failed, excludes nobody except through the other two lookups. -/
theorem missing_account_excludes_nobody (W : World) (r : Rule) (h g : Option Bool) :
    excluded W r (context none h g) = (r.excl.credible.getD false && (h.getD false || g.getD false)) := by
  simp [excluded, context, uniq, uniqBy]
end

/-! ## The hand-written model in `AccountRules.lean` -/

/-- `AccountRules.written` was transcribed by hand. It is what the parsed source writes when all
clock readings agree and every lookup returns the state of one fixed timeline. -/
theorem written_is_source (S : Site) (e : Event) (raw : String) (rs : List Rule) (t u : Int) (a : Option Account)
    (h g : Option Bool) (timeline : List Post) (ha : e.action = "Applied") (hc : S.config = some raw)
    (hr : S.parse raw = some rs) (ht : ∀ n, S.clock n = t) (hu : S.author e.post = .got u)
    (h1 : (S.account u).val = some a) (h2 : (S.highRank u).val = some h) (h3 : (S.grey u).val = some g)
    (hp : ∀ n, S.page u n = some ((timeline.take n.toNat).map Post.id))
    (hq : ∀ c, ∀ p ∈ timeline, postOf S c p.id = some { p with media := c && p.media }) :
    ((writes S e).flatMap Prod.snd).map (fun x => (x.label, x.expires)) =
      written (S.world t) rs e.label e.post (context a h g) timeline := by
  have posts : ∀ c (ps : List Post), (∀ p ∈ ps, p ∈ timeline) →
      postsOf S c (ps.map Post.id) = some (ps.map fun p => { p with media := c && p.media }) := by
    intro c ps; induction ps with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hm; simp only [List.map_cons, postsOf, hq c p (hm p (by simp)), ih fun q hq => hm q (by simp [hq]),
        Option.bind_some]
  have el : rulesFor S e raw (context a h g) = eligible (S.world t) rs e.label e.post (context a h g) := by
    simp only [rulesFor, inForce, hr, ht]; rfl
  have hj : ∀ el, judged S el u = some (fetched el timeline) := by
    intro el; unfold judged; split
    · rw [hp, Option.bind_some, posts _ _ fun p h => List.mem_of_mem_take h]; rfl
    · rename_i h; rw [fetched, show (maxScan el).toNat = 0 by omega]; rfl
  have hw : writes S e = if (outputs (S.world t) (eligible (S.world t) rs e.label e.post (context a h g))
      (fetched (eligible (S.world t) rs e.label e.post (context a h g)) timeline)).isEmpty then [] else
      [(u, (outputs (S.world t) (eligible (S.world t) rs e.label e.post (context a h g))
      (fetched (eligible (S.world t) rs e.label e.post (context a h g)) timeline)).map (grant (t / 1000000)))] := by
    split
    · rename_i hn
      refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨v, gs⟩ hm => ?_
      obtain ⟨_, raw', a', h', g', ps, c1, c2, c3, c4, c5, c6, c7, c8⟩ := (plan_write_iff S e v gs).mp ((mem_writes ..).mp hm)
      rw [hc] at c1; cases c1; rw [hu] at c2; cases c2
      rw [h1] at c3; cases c3; rw [h2] at c4; cases c4; rw [h3] at c5; cases c5
      rw [el, hj] at c6; cases c6; rw [ht, ht, el, List.isEmpty_iff.mp hn] at c7; exact c8 c7
    · rename_i hn
      rw [writes_eq, (plan_write_iff S e u _).mpr ⟨ha, raw, a, h, g, _, hc, hu, h1, h2, h3, by rw [el, hj], rfl, ?_⟩]
      · simp only [ht, el]
      · simpa [ht, el] using hn
  rw [hw]; unfold written
  split
  · rename_i hn; simp only [List.isEmpty_iff.mp hn]; rfl
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]; rfl

/-! ## Time -/

/-- Waiting never makes a post recent again. The forwarder's delay can only lose matches. -/
theorem recent_later (S : Site) (id age : Int) {t t' : Int} (h : t ≤ t') (hr : recent (S.world t') id age = true) :
    recent (S.world t) id age = true := by
  simp only [recent, Site.world, Bool.and_eq_true] at hr ⊢
  have ha := of_decide_eq_true hr.1
  refine ⟨hr.1, decide_eq_true ?_⟩
  have hr := of_decide_eq_true hr.2; revert hr
  cases S.created id with
  | some x => exact fun hr => Int.le_trans (Int.ediv_le_ediv (by decide) (by omega)) hr
  | none =>
    intro _
    have : 0 ≤ age * day := Int.mul_nonneg (by omega) (by decide)
    exact Int.ediv_le_ediv (by decide) (by simp only [Option.getD_none]; omega)

/-- A condition whose age checks each read the clock for themselves. -/
def firesRead (S : Site) (c : Cond) (ps : List (Post × Int)) : Bool :=
  decide (0 < c.window) && decide (0 < c.minimum) && decide (c.minimum ≤ ((((if mediaOnly c then
    ps.filter (·.1.media) else ps).take c.window.toNat).filter fun p =>
      recent (S.world p.2) p.1.id c.age && selects (S.world 0) c.labels p.1.labels).length : Int))
/-- `rules` gives one reading to a whole call to `matchingOutputs`. The source reads the clock for
every post. If those readings lie between `lo` and `hi`, the result lies between the results at
`hi` and at `lo`, so it is the same unless some post passes its age limit in between. -/
theorem fires_between (S : Site) (c : Cond) (ps : List (Post × Int)) (lo hi : Int) (h : ∀ p ∈ ps, lo ≤ p.2 ∧ p.2 ≤ hi) :
    (fires (S.world hi) c (ps.map Prod.fst) = true → firesRead S c ps = true) ∧
    (firesRead S c ps = true → fires (S.world lo) c (ps.map Prod.fst) = true) := by
  have hs : seen c (ps.map Prod.fst) =
      ((if mediaOnly c then ps.filter (·.1.media) else ps).take c.window.toNat).map Prod.fst := by
    unfold seen; split <;> simp [List.filter_map, List.map_take, Function.comp_def]
  have hm : ∀ p ∈ (if mediaOnly c then ps.filter (·.1.media) else ps).take c.window.toNat, p ∈ ps := by
    intro p hp; have := List.mem_of_mem_take hp; split at this
    · exact (List.mem_filter.mp this).1
    · exact this
  generalize hq : (if mediaOnly c then ps.filter (·.1.media) else ps).take c.window.toNat = qs at hs hm
  have le : ∀ (f g : Post × Int → Bool), (∀ p ∈ qs, f p = true → g p = true) →
      (qs.filter f).length ≤ (qs.filter g).length := by
    intro f g hfg
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]; exact List.countP_mono_left hfg
  have sel : ∀ t (ls : List String), selects (S.world t) c.labels ls = selects (S.world 0) c.labels ls := fun _ _ => rfl
  have cnt : ∀ t, (counted (S.world t) c (ps.map Prod.fst)).length =
      (qs.filter fun p => recent (S.world t) p.1.id c.age && selects (S.world 0) c.labels p.1.labels).length := by
    intro t; rw [counted, hs, List.filter_map, List.length_map]; rfl
  simp only [fires, firesRead, cnt, hq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b⟩; refine ⟨a, Int.le_trans b (Int.ofNat_le.mpr (le _ _ fun p hp hr => ?_))⟩
    simp only [Bool.and_eq_true] at hr ⊢
    exact ⟨recent_later S _ _ (h p (hm p hp)).2 hr.1, hr.2⟩
  · rintro ⟨a, b⟩; refine ⟨a, Int.le_trans b (Int.ofNat_le.mpr (le _ _ fun p hp hr => ?_))⟩
    simp only [Bool.and_eq_true] at hr ⊢
    exact ⟨recent_later S _ _ (h p (hm p hp)).1 hr.1, hr.2⟩

/-! ## Repeated delivery

The release does not say when the forwarder retries. `deliver` assumes the usual rule: an event is
delivered again after a failed run and never after an acknowledged one. Each attempt has its own
answers, so they may change or be stale in between. -/

/-- All writes for one event, and whether some attempt was acknowledged. -/
def deliver (e : Event) : List Site → List (Int × List Grant) × Bool
  | [] => ([], false)
  | S :: rest => if acked S e then (writes S e, true) else (writes S e ++ (deliver e rest).1, (deliver e rest).2)

/-- An acknowledged attempt is the last. What a later one would have written is lost. -/
theorem deliver_acked (e : Event) (S : Site) (rest : List Site) (h : acked S e = true) :
    deliver e (S :: rest) = (writes S e, true) := by simp [deliver, h]
/-- An attempt that failed before its write leaves no mark. -/
theorem deliver_failed_early (e : Event) (S : Site) (rest : List Site) (h : plan S e = none) :
    deliver e (S :: rest) = deliver e rest := by simp [deliver, acked_eq, writes_eq, h]
theorem deliver_length (e : Event) (ss : List Site) : (deliver e ss).1.length ≤ ss.length := by
  induction ss with
  | nil => simp [deliver]
  | cons S ss ih =>
    have : (writes S e).length ≤ 1 := by rw [writes_eq]; split <;> simp
    unfold deliver; split <;> simp <;> omega
/-- If the write succeeds and only the log line fails, the write stands and the event comes back. -/
theorem failed_log_repeats (e : Event) (S : Site) (rest : List Site) (u : Int) (gs : List Grant)
    (h : plan S e = some (some (u, gs))) (hl : S.log (message u e.post (gs.map Grant.label)) = false) :
    deliver e (S :: rest) = ((u, gs) :: (deliver e rest).1, (deliver e rest).2) := by
  simp [deliver, acked_eq, writes_eq, h, hl]
/-- The operation is declared idempotent, but two writes in different milliseconds always differ. -/
theorem write_not_idempotent (S S' : Site) (e : Event) (hw : writes S e ≠ [])
    (ht : S'.clock 2 / 1000000 ≠ S.clock 2 / 1000000) : writes S' e ≠ writes S e := by
  intro he
  obtain ⟨⟨u, gs⟩, hm⟩ := List.exists_mem_of_ne_nil _ hw
  have hn : gs ≠ [] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := (plan_write_iff S e u gs).mp ((mem_writes ..).mp hm); exact h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hn
  have a := ((grants_expire S e u gs hm).2 x hx).2.2.2.1
  have b := ((grants_expire S' e u gs (he ▸ hm)).2 x hx).2.2.2.1
  exact ht (b.symm.trans a)

/-! ## The published defaults -/

section
variable {S : Site} {post soft user possibly : String}

theorem known_any (k : Known (S.world 0) post soft user possibly) (t : Int) : Known (S.world t) post soft user possibly :=
  ⟨k.post, k.soft, k.user, k.possibly⟩

/-- With the published rules, the clock readings kept apart. One label or none, for seven days. -/
theorem default_plan (k : Known (S.world 0) post soft user possibly) (e : Event) (raw : String) (u : User)
    (ps : List Post) (hr : S.parse raw = some defaultRules) :
    outputs (S.world (S.clock 1)) (rulesFor S e raw u) ps =
      if same (S.world 0) "NSFW_HIGH_PRECISION" e.label = true ∧ recent (S.world (S.clock 0)) e.post 60 = true ∧
          u.nsfwAdmin = false ∧ (∀ l ∈ u.labels, same (S.world 0) "NSFW_HIGH_PRECISION" l = false) ∧
          3 ≤ ((ps.take 5).filter fun p => recent (S.world (S.clock 1)) p.id 60 && p.labels.contains post).length
      then [(user, 7)] else [] := by
  have a : applyArm (S.world (S.clock 1)) "NSFW_HIGH_PRECISION" = some user := by
    have := (known_any k (S.clock 1)).user; simp [applyArm, allowed, same, this]
  have hf : inForce S raw = defaultRules := by rw [inForce, hr]; exact default_valid k
  have e1 : (highPrecision.enabled && highPrecision.triggers.any (same (S.world (S.clock 0)) · e.label) &&
      recent (S.world (S.clock 0)) e.post highPrecision.triggerAge) =
      (same (S.world 0) "NSFW_HIGH_PRECISION" e.label && recent (S.world (S.clock 0)) e.post 60) := by
    simp [highPrecision]; rfl
  have e2 : excluded (S.world 0) highPrecision u =
      (u.nsfwAdmin || u.labels.any (same (S.world 0) "NSFW_HIGH_PRECISION" ·)) := by simp [excluded, highPrecision]
  have e3 : (applyArm (S.world (S.clock 1)) highPrecision.label).map (·, highPrecision.ttl) = some (user, 7) := by
    simp [highPrecision, a]
  have hx : hits (S.world (S.clock 1)) (rulesFor S e raw u) ps =
      if (same (S.world 0) "NSFW_HIGH_PRECISION" e.label && recent (S.world (S.clock 0)) e.post 60 &&
        !(u.nsfwAdmin || u.labels.any (same (S.world 0) "NSFW_HIGH_PRECISION" ·)) &&
        ruleFires (S.world (S.clock 1)) highPrecision ps) = true then [(user, 7)] else [] := by
    simp only [hits, rulesFor, triggered, hf, List.filter_filter]
    simp only [defaultRules, List.filter_cons, possiblyNsfw_never, Bool.false_and, Bool.false_eq_true, reduceIte,
      List.filter_nil, e1, e2]
    cases same (S.world 0) "NSFW_HIGH_PRECISION" e.label <;> cases recent (S.world (S.clock 0)) e.post 60 <;>
      cases u.nsfwAdmin <;> cases u.labels.any (same (S.world 0) "NSFW_HIGH_PRECISION" ·) <;>
      cases ruleFires (S.world (S.clock 1)) highPrecision ps <;> simp [e3]
  simp only [outputs, hx, highPrecision_fires (known_any k (S.clock 1))]
  have cond : ((same (S.world 0) "NSFW_HIGH_PRECISION" e.label && recent (S.world (S.clock 0)) e.post 60 &&
        !(u.nsfwAdmin || u.labels.any (same (S.world 0) "NSFW_HIGH_PRECISION" ·)) &&
        decide (3 ≤ ((ps.take 5).filter fun p =>
          recent (S.world (S.clock 1)) p.id 60 && p.labels.contains post).length)) = true) ↔
      (same (S.world 0) "NSFW_HIGH_PRECISION" e.label = true ∧ recent (S.world (S.clock 0)) e.post 60 = true ∧
        u.nsfwAdmin = false ∧ (∀ l ∈ u.labels, same (S.world 0) "NSFW_HIGH_PRECISION" l = false) ∧
        3 ≤ ((ps.take 5).filter fun p => recent (S.world (S.clock 1)) p.id 60 && p.labels.contains post).length) := by
    simp [and_assoc]
  simp only [cond]; split
  · simp [uniq, uniqBy, top, sortBy, insertBy]
  · simp [uniq, uniqBy]

/-- With the published rules, a run that sees the label on the account writes nothing. So a repeat
is harmless once the first write can be read back, and only then. -/
theorem default_label_stops (k : Known (S.world 0) post soft user possibly) (e : Event) (raw : String)
    (hc : S.config = some raw) (hr : S.parse raw = some defaultRules) (u : Int) (hu : S.author e.post = .got u)
    (a : Account) (ls : List String) (ha : S.account u = .got a) (hl : a.labels = some ls)
    (l : String) (hm : l ∈ ls) (hs : same (S.world 0) "NSFW_HIGH_PRECISION" l = true) : writes S e = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨v, gs⟩ hw => ?_
  obtain ⟨_, raw', a', h', g', ps, c1, c2, c3, c4, c5, c6, c7, c8⟩ := (plan_write_iff S e v gs).mp ((mem_writes ..).mp hw)
  rw [hc] at c1; cases c1; rw [hu] at c2; cases c2; rw [ha] at c3; cases c3
  rw [default_plan k e raw _ ps hr, ite_eq_right] at c7
  · exact c8 c7
  · rintro ⟨_, _, _, h, _⟩
    have := h l (by simpa [context, hl, mem_uniq] using hm)
    rw [hs] at this; cases this
end

/-! ## The forwarder -/

/-- The argument of a file's `f({ … })` declaration. -/
def config (f : String) : E → Option E
  | .cons (.top (.app (.var g) (.cons r .nil))) rest => if f = g then some r else config f rest
  | .cons _ rest => config f rest
  | _ => none
def fields : E → List String
  | .fcons f _ r => f :: fields r
  | _ => []
def field (f : String) : E → Option E
  | .fcons g e r => if f = g then some e else field f r
  | _ => none
def setting (path : List String) (e : E) : Option E := path.foldl (fun e f => e.bind (field f)) (some e)

/-- Every setting of the forwarder. None of them is about retries, ordering, batching or a dead-letter topic. -/
theorem forwarder_settings : (config "StreamForwarder" forwarder).map fields = some ["source", "forwardToOp",
      "forwardEventsFrom", "forwardToColumn", "contactInfo", "delay", "slo", "lifecycle"] ∧
    (config "StreamForwarder" forwarder).bind (setting ["forwardToOp"]) = some (.var "Execute") ∧
    (config "StreamForwarder" forwarder).bind (setting ["forwardEventsFrom"]) = some (.var "LocalZoneOnly") ∧
    (config "StreamForwarder" forwarder).bind (setting ["forwardToColumn"]) =
      some (.col "#<safety_understanding/safetyLabelToUserLevelAggregationV2Processor>") ∧
    (config "StreamForwarder" forwarder).bind (setting ["delay"]) = some (.field (.int 10) "minutes") ∧
    (config "StreamForwarder" forwarder).bind (setting ["slo", "maxLag"]) = some (.field (.int 20) "minutes") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> krfl
/-- The one argument of a call, and what a block is applied to. -/
def arg : E → Option E
  | .app _ (.cons a .nil) => some a
  | _ => none
def head : E → Option E
  | .appl f _ _ => some f
  | _ => none
/-- The topic, with every setting of the consumer. -/
theorem forwarder_source :
    let topic := ((config "StreamForwarder" forwarder).bind (field "source")).bind arg
    topic.map fields = some ["topic", "dest", "consumerGroupId", "develConsumerGroupId", "mapping"] ∧
    topic.bind (field "topic") = some (.str "vf_tweet_safety_labels_event_prod") ∧
    ((topic.bind (field "mapping")).bind arg).bind (field "encoding") = some (.var "ThriftEncoding") := by
  refine ⟨?_, ?_, ?_⟩ <;> krfl
/-- The processor offers one operation, `executeOp`, declared idempotent, to one caller. -/
theorem processor_interface :
    (((config "Managed" processor).bind (field "source")).bind arg).bind (field "ops") =
      some (.app (.var "Map") (.cons (.bin "->" (.var "Execute") (.var "executeOp")) .nil)) ∧
    (config "Managed" processor).bind (field "accessPolicy") = some (.var "accessPolicy") ∧
    look "accessPolicy" processor = some (.app (.var "AnyOf") (.cons (.app (.var "Seq") (.cons (.app (.var "Has")
      (.cons (.app (.var "FromStreamForwarder")
        (.cons (.str "safety/safetyLabelToUserLevelAggregationV2Forwarder") .nil)) .nil)) .nil)) .nil)) ∧
    (look "executeOp" processor).bind head = some (.targ (.mcall (.var "Op") "execute"
      (.cons (.fcons "idempotent" (.bool true) .fnil) .nil)) (.cons (.ty "Event") (.cons (.ty "Unit") .nil))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> krfl

/-! ## Worked cases

Day 1000 with the published rules. A post's ID is the day it was made. Account 7 has posts 999 to
995, and 999, 998 and 997 carry the label. Each clock reading is a second after the last. -/

def site : Site where
  arms := toy.arms
  lower := toy.lower
  created := toy.created
  parse text := if text = "defaults" then some defaultRules else none
  clock n := 1000 * day + n * second
  config := some "defaults"
  author _ := .got 7
  account _ := .got ⟨some (false, false), some []⟩
  highRank _ := .missing
  grey _ := .missing
  page _ n := some ([999, 998, 997, 996, 995].take n.toNat)
  original i := some i
  labels i := if 997 ≤ i then .got (some ["NSFW_HIGH_PRECISION"]) else .missing
  media _ := some false
  put _ _ := true
  log _ := true
def applied (post : Int) : Event := ⟨"Applied", "NSFW_HIGH_PRECISION", post⟩
def label (ms : Int) : Grant := ⟨0, "NSFW_HIGH_PRECISION", ms, some (ms + 604800000), "Grox", "Grox"⟩
def later (S : Site) (seconds : Int) : Site := { S with clock := fun n => S.clock n + seconds * second }

set_option maxRecDepth 100000 in
/-- A whole run of the source itself, in the kernel: every call in order, and the write. -/
theorem source_run : executeOp site (applied 999) {} = (.ok (.enum "" "Ok"), ⟨3, [.author 999, .account 7, .highRank 7,
    .grey 7, .page 7 10, .original 999, .labels 999, .original 998, .labels 998, .original 997, .labels 997, .original 996,
    .labels 996, .original 995, .labels 995, .put 7 [label 86400002000],
    .log "Config-driven safety label user aggregation User: 7 Post: 999 Labels: NSFW_HIGH_PRECISION"]⟩) := by krfl

/-- A removal is acknowledged and changes nothing. -/
theorem removal_ignored : writes site ⟨"Removed", "NSFW_HIGH_PRECISION", 999⟩ = [] ∧
    acked site ⟨"Removed", "NSFW_HIGH_PRECISION", 999⟩ = true := by decide +kernel

/-- An `nsfwAdmin` account is excluded. If its record comes back missing, it is labelled. -/
theorem missing_record_labels_admin :
    writes { site with account := fun _ => .got ⟨some (false, true), some []⟩ } (applied 999) = [] ∧
    writes { site with account := fun _ => .missing } (applied 999) = [(7, [label 86400002000])] ∧
    writes { site with account := fun _ => .failed } (applied 999) = [] ∧
    acked { site with account := fun _ => .failed } (applied 999) = false := by decide +kernel

/-- Reposts count with the labels of the original, whoever wrote it and however old it is. Here all
three matches are reposts of posts from days 1 to 3. -/
theorem reposts_count : writes { site with
      original := fun i => some (i - 996), labels := fun i => if i ≤ 3 ∧ 1 ≤ i then .got (some ["NSFW_HIGH_PRECISION"]) else .missing }
    (applied 999) = [(7, [label 86400002000])] := by decide +kernel
/-- One labelled post counts twice when its author reposts it. Two labelled posts are enough for "three". -/
theorem own_repost_counts_twice :
    let S := { site with original := fun i => some (if i = 999 then 998 else i) }
    writes S (applied 998) = [(7, [label 86400002000])] ∧
    (judged S [highPrecision] 7).map (fun ps => (ps.map Post.id, ps.map Post.labels)) =
      some ([999, 998, 997, 996, 995], [["NSFW_HIGH_PRECISION"], ["NSFW_HIGH_PRECISION"], ["NSFW_HIGH_PRECISION"], [], []]) := by
  decide +kernel

/-- The event's own post need not carry the label any more, nor be among those fetched. -/
theorem trigger_not_rechecked : writes site (applied 960) = [(7, [label 86400002000])] ∧
    site.labels 960 = .missing := ⟨by decide +kernel, rfl⟩

/-- A short page is not noticed. The run is acknowledged without a label. -/
theorem short_page_acknowledged : writes { site with page := fun _ _ => some [999, 998] } (applied 999) = [] ∧
    acked { site with page := fun _ _ => some [999, 998] } (applied 999) = true := by decide +kernel
/-- So is a missing label map, which counts as no labels. -/
theorem missing_labels_acknowledged : writes { site with labels := fun _ => .missing } (applied 999) = [] ∧
    acked { site with labels := fun _ => .missing } (applied 999) = true := by decide +kernel

/-- An author who cannot be found yet costs the label for good: no later attempt is made. -/
theorem missing_author_lost : deliver (applied 999) [{ site with author := fun _ => .missing }, site] = ([], true) ∧
    deliver (applied 999) [{ site with author := fun _ => .failed }, site] = ([(7, [label 86400002000])], true) := by
  decide +kernel

/-- The write lands, the log line fails and the event comes back a minute later. If the account
still reads as unlabelled, a second write moves the expiry. If the label is visible, none does. -/
theorem repeated_write :
    deliver (applied 999) [{ site with log := fun _ => false }, later site 60] =
      ([(7, [label 86400002000]), (7, [label 86400062000])], true) ∧
    deliver (applied 999) [{ site with log := fun _ => false },
        { later site 60 with account := fun _ => .got ⟨some (false, false), some ["NSFW_HIGH_PRECISION"]⟩ }] =
      ([(7, [label 86400002000])], true) := by decide +kernel
/-- Two events about one account that run before either write is visible both write. -/
theorem racing_events : writes site (applied 999) = [(7, [label 86400002000])] ∧
    writes (later site 1) (applied 998) = [(7, [label 86400003000])] := by decide +kernel

/-- The ten-minute delay can cost a label: a trigger that is exactly 60 days old when the event is
made is too old when it arrives. -/
theorem delay_can_expire_trigger :
    writes { site with clock := fun _ => 1000 * day } (applied 940) = [(7, [label 86400000000])] ∧
    writes { site with clock := fun _ => 1000 * day + 600 * second } (applied 940) = [] := by decide +kernel

end AccountEvents
