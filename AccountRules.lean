import Lean

/-!
Post-label to account-label rules at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122,
`safety-label-user-agg/postToUserLabelRules.strato`.
Upstream text: Apache-2.0. See THIRD_PARTY.md for notices.

The whole file is embedded as a string. A parser written in Lean turns it into a
syntax tree, and the kernel runs that parser (`prog.parses`). `eval` gives the
tree a meaning. The `*_source` theorems then say, for every input, what each
source function returns under that meaning. The rest of the file proves the
thresholds, the published defaults and the fetch limit about those results.

`eval` is this file's reading of Strato. No Strato runtime is public, so it is
trusted, not proved. notes/AccountRules.md lists what else is assumed.
-/
namespace AccountRules

/-! ## Syntax -/

inductive Tok
  | id (s : String)
  | int (n : Nat)
  | str (s : String)
  /-- `#<path>` -/
  | col (s : String)
  | imp (s : String)
  /-- One-character symbols pad with a space. -/
  | p (a b : Char)
  deriving DecidableEq, Repr

/-- One type for expressions, patterns, types and declarations, so there is no
nested induction. Sequences are `nil` and `cons`. -/
inductive S
  | nil | cons (h t : S)
  | int (n : Nat) | str (s : String) | bool (b : Bool) | col (s : String)
  | var (x : String)
  | field (e : S) (f : String)
  | targ (e t : S)
  /-- `f(args)`, `r.m(args)` and any other application. -/
  | call (f : String) (args : S) | mcall (r : S) (m : String) (args : S) | app (f args : S)
  /-- `r.m { p => b }` and `r.m(i) { (p, q) => b }` -/
  | hof (r : S) (m : String) (p b : S) | fold (r : S) (m : String) (i : S) (p q : String) (b : S)
  | and (a b : S) | or (a b : S) | not (a : S) | neg (a : S) | bin (op : String) (a b : S)
  | ite (c t e : S) | letE (x : String) (e b : S) | tryC (e h : S)
  | tup (a b : S)
  | fnil | fcons (f : String) (e rest : S)
  | lam (p b : S) | lam2 (p q : String) (b : S)
  | pv (x : String) | wild | ptup (a b : S)
  | ty (n : String) (args : S) | tyrec (fs : S) | tytup (ts : S) | fld (x : String) (t : S)
  | imp (s : String) | typ (n : String) (t : S) | vald (n : String) (e : S)
  | defd (n : String) (ps ret b : S)
  deriving Repr, Lean.ToExpr

def isId (c : Char) : Bool := c.isAlphanum || c == '_'

def spanC (f : Char → Bool) : List Char → List Char → List Char × List Char
  | acc, [] => (acc.reverse, [])
  | acc, c :: cs => if f c then spanC f (c :: acc) cs else (acc.reverse, c :: cs)

/-- Text up to a closing triple quote. -/
def raw : List Char → List Char → Option (List Char × List Char)
  | acc, '"' :: '"' :: '"' :: r => some (acc.reverse, r)
  | acc, c :: r => raw (c :: acc) r
  | _, [] => none

def two (c d : Char) : Bool :=
  match c, d with
  | '=', '>' | '=', '=' | '>', '=' | '<', '=' | '!', '=' | '&', '&' | '|', '|' | '+', '+' => true
  | _, _ => false

/-- Tokens, each with whether a line break came before it. `none` on anything else. -/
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
      | '#', '<' :: r =>
        let (w, r) := spanC (fun c => c != '>' && c != '\n') [] r
        match r with
        | '>' :: r => (lex n false r).map ((nl, .col (String.ofList w)) :: ·)
        | _ => none
      | c, d :: r =>
        if two c d then (lex n false r).map ((nl, .p c d) :: ·)
        else if "(){}[]<>=!-*.,:".toList.contains c then (lex n false (d :: r)).map ((nl, .p c ' ') :: ·)
        else none
      | c, [] => if "(){}[]".toList.contains c then some [(nl, .p c ' ')] else none

abbrev Toks := List (Bool × Tok)
abbrev P (α : Type) := Toks → Except Toks (α × Toks)
instance : Monad P where
  pure a := fun ts => .ok (a, ts)
  bind p f := fun ts => match p ts with
    | .ok (a, r) => f a r
    | .error e => .error e

def fail {α} : P α := .error
def eat (t : Tok) : P Unit
  | (b, u) :: r => if u = t then .ok ((), r) else .error ((b, u) :: r)
  | [] => .error []
def ident : P String
  | (_, .id s) :: r => .ok (s, r)
  | ts => .error ts
def opt (t : Tok) : P Bool
  | (b, u) :: r => if u = t then .ok (true, r) else .ok (false, (b, u) :: r)
  | [] => .ok (false, [])

inductive Mode
  | expr (prec : Nat) | binr (l : S) (prec : Nat) | unary | post (e : S)
  | exprs | lam | recf | stmts | ty | tys (close : Char) | flds (close : Char)

def binOp : Tok → Option (String × Nat)
  | .p '|' '|' => some ("||", 1)
  | .p '&' '&' => some ("&&", 2)
  | .p '=' '=' => some ("==", 3)
  | .p '<' ' ' => some ("<", 4)
  | .p '>' ' ' => some (">", 4)
  | .p '<' '=' => some ("<=", 4)
  | .p '>' '=' => some (">=", 4)
  | .p '+' '+' => some ("++", 5)
  | .p '*' ' ' => some ("*", 6)
  | _ => none

def mkBin (op : String) (prec : Nat) (a b : S) : S :=
  match prec with
  | 1 => .or a b
  | 2 => .and a b
  | _ => .bin op a b

def mkCall : S → S → S
  | .field r m, as => .mcall r m as
  | .var x, as => .call x as
  | f, as => .app f as

def mkHof : S → S → P S
  | .field r m, .lam p b => pure (.hof r m p b)
  | .mcall r m (.cons i .nil), .lam2 p q b => pure (.fold r m i p q b)
  | _, _ => fail

def patAtom : P S := do
  let x ← ident
  return if x = "_" then .wild else .pv x

/-- One layer of the grammar. `self` parses the parts. An operator, `(`, `{` or `[`
continues an expression only on the same line. A leading `.` always continues it. -/
def step (self : Mode → P S) : Mode → P S
  | .expr p => do let l ← self .unary; self (.binr l p)
  | .binr l p => fun ts => match ts with
    | (false, t) :: r => match binOp t with
      | some (op, q) =>
        if p ≤ q then (do let b ← self (.expr (q+1)); self (.binr (mkBin op q l b) p)) r else .ok (l, ts)
      | none => .ok (l, ts)
    | ts => .ok (l, ts)
  | .unary => fun ts => match ts with
    | (_, .p '!' ' ') :: r => (do return S.not (← self .unary)) r
    | (_, .p '-' ' ') :: r => (do return S.neg (← self .unary)) r
    | (_, .id "if") :: r => (do
        eat (.p '(' ' '); let c ← self (.expr 1); eat (.p ')' ' ')
        let t ← self (.expr 1); eat (.id "else"); return S.ite c t (← self (.expr 1))) r
    | (_, .id "try") :: r => (do
        let e ← self .unary; eat (.id "catch"); eat (.p '{' ' '); eat (.id "case"); eat (.id "_")
        eat (.p '=' '>'); return S.tryC e (← self .stmts)) r
    | (_, .id "true") :: r => .ok (.bool true, r)
    | (_, .id "false") :: r => .ok (.bool false, r)
    | (_, .id x) :: r => self (.post (.var x)) r
    | (_, .int n) :: r => self (.post (.int n)) r
    | (_, .str s) :: r => self (.post (.str s)) r
    | (_, .col s) :: r => self (.post (.col s)) r
    | (_, .p '(' ' ') :: r => (do
        match ← self .exprs with
        | .cons a .nil => self (.post a)
        | .cons a (.cons b .nil) => self (.post (.tup a b))
        | _ => fail) r
    | (_, .p '{' ' ') :: (b, .id f) :: (c, .p '=' ' ') :: r =>
        (do self (.post (← self .recf))) ((b, .id f) :: (c, .p '=' ' ') :: r)
    | (_, .p '{' ' ') :: (b, .id "case") :: r => self .lam ((b, .id "case") :: r)
    | (_, .p '{' ' ') :: r => (do self (.post (← self .stmts))) r
    | ts => .error ts
  | .post e => fun ts => match ts with
    | (_, .p '.' ' ') :: (_, .id m) :: r => self (.post (.field e m)) r
    | (false, .p '(' ' ') :: r => (do self (.post (mkCall e (← self .exprs)))) r
    | (false, .p '[' ' ') :: r => (do self (.post (.targ e (← self (.tys ']'))))) r
    | (false, .p '{' ' ') :: r => (do self (.post (← mkHof e (← self .lam)))) r
    | ts => .ok (e, ts)
  -- Up to and including `)`.
  | .exprs => fun ts => match ts with
    | (_, .p ')' ' ') :: r => .ok (.nil, r)
    | ts => (do
        let e ← self (.expr 1)
        if ← opt (.p ',' ' ') then return S.cons e (← self .exprs)
        eat (.p ')' ' '); return S.cons e .nil) ts
  -- The rest of `{ p => body }`.
  | .lam => fun ts => match ts with
    | (_, .id "case") :: (_, .p '(' ' ') :: r => (do
        let a ← patAtom; eat (.p ',' ' '); let b ← patAtom; eat (.p ')' ' '); eat (.p '=' '>')
        return S.lam (.ptup a b) (← self .stmts)) r
    | (_, .p '(' ' ') :: r => (do
        let a ← ident; eat (.p ',' ' '); let b ← ident; eat (.p ')' ' '); eat (.p '=' '>')
        return S.lam2 a b (← self .stmts)) r
    | ts => (do let a ← patAtom; eat (.p '=' '>'); return S.lam a (← self .stmts)) ts
  | .recf => fun ts => match ts with
    | (_, .p '}' ' ') :: r => .ok (.fnil, r)
    | ts => (do
        let f ← ident; eat (.p '=' ' '); let e ← self (.expr 1)
        if ← opt (.p ',' ' ') then return S.fcons f e (← self .recf)
        eat (.p '}' ' '); return S.fcons f e .fnil) ts
  -- `val` bindings, one result and `}`.
  | .stmts => fun ts => match ts with
    | (_, .id "val") :: (_, .id x) :: (_, .p '=' ' ') :: r =>
        (do let e ← self (.expr 1); return S.letE x e (← self .stmts)) r
    | ts => (do let e ← self (.expr 1); eat (.p '}' ' '); return e) ts
  | .ty => fun ts => match ts with
    | (_, .p '{' ' ') :: r => (do return S.tyrec (← self (.flds '}'))) r
    | (_, .p '(' ' ') :: r => (do return S.tytup (← self (.tys ')'))) r
    | (_, .id a) :: (_, .p '.' ' ') :: r => (do
        match ← self .ty with
        | .ty b as => return S.ty (a ++ "." ++ b) as
        | _ => fail) r
    | (_, .id a) :: (false, .p '[' ' ') :: r => (do return S.ty a (← self (.tys ']'))) r
    | (_, .id a) :: r => .ok (.ty a .nil, r)
    | ts => .error ts
  | .tys c => do
    let t ← self .ty
    if ← opt (.p ',' ' ') then return S.cons t (← self (.tys c))
    eat (.p c ' '); return S.cons t .nil
  | .flds c => do
    let x ← ident; eat (.p ':' ' '); let t ← self .ty
    if ← opt (.p ',' ' ') then return S.cons (.fld x t) (← self (.flds c))
    eat (.p c ' '); return S.cons (.fld x t) .nil

def parse : Nat → Mode → P S
  | 0 => fun _ => fail
  | n+1 => step (parse n)

/-- A top-level declaration. It must start a line. -/
def item (self : Mode → P S) : P S
  | (true, .imp s) :: r => .ok (.imp s, r)
  | (true, .id "type") :: (_, .id n) :: (_, .p '=' ' ') :: r => (do return S.typ n (← self .ty)) r
  | (true, .id "val") :: (_, .id n) :: (_, .p '=' ' ') :: r => (do return S.vald n (← self (.expr 1))) r
  | (true, .id "def") :: (_, .id n) :: (_, .p '(' ' ') :: r => (do
      let ps ← self (.flds ')'); eat (.p ':' ' '); let t ← self .ty; eat (.p '=' ' ')
      return S.defd n ps t (← self (.expr 1))) r
  | (true, .id f) :: r => self (.expr 1) ((true, .id f) :: r)
  | ts => .error ts

def items (self : Mode → P S) : Nat → P S
  | 0 => fail
  | n+1 => fun ts => match ts with
    | [] => .ok (.nil, [])
    | ts => (do let i ← item self; return S.cons i (← items self n)) ts

/-- The declarations of a Strato file, or `none` if any of it is outside the fragment. -/
def parseFile (s : String) : Option S :=
  match lex 100000 true s.toList with
  | none => none
  | some ts => match items (parse 20000) 1000 ts with
    | .ok (r, []) => some r
    | _ => none

open Lean Elab Command Meta in
/-- `strato_file f "…"` adds `f.src`, its syntax tree `f`, and `f.parses`, which the
kernel checks by running `parseFile`. -/
elab "strato_file " n:ident s:str : command => do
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
      name := n, levelParams := [], type := mkConst ``S
      value := toExpr r, hints := .abbrev, safety := .safe }
    let rhs := mkApp2 (mkConst ``Option.some [0]) (mkConst ``S) (mkConst n)
    let ty := mkApp (mkConst ``Option [0]) (mkConst ``S)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) ty (mkApp (mkConst ``parseFile) (mkConst (n ++ `src))) rhs
      value := mkApp2 (mkConst ``Eq.refl [1]) ty rhs }

open Lean Elab Tactic in
/-- `rfl`, checked by the kernel alone. -/
elab "krfl" : tactic => liftMetaTactic fun g => do
  let some (_, _, b) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← Lean.Meta.mkEqRefl b); return []

-- safety-label-user-agg/postToUserLabelRules.strato, the whole file, unchanged.
set_option maxRecDepth 100000 in
strato_file prog r##"import <strato/featureswitches>

type SafetyLabelType = com.twitter.spam.rtf.SafetyLabelType
type UserLabelValue = com.twitter.gizmoduck.LabelValue

type PostLabelSelector = {
  anyOf: Seq[String],
  allOf: Seq[String]
}

type PostLabelCountCondition = {
  windowSize: Int,
  minimumMatchingPosts: Int,
  maxPostAgeDays: Int,
  mediaOnly: Option[Boolean],
  postLabels: PostLabelSelector
}

type AllOfPostLabelConditions = {
  allOf: Seq[PostLabelCountCondition]
}

type RuleCondition = {
  anyOf: Seq[AllOfPostLabelConditions]
}

type UserExclusions = {
  nsfwUser: Boolean,
  nsfwAdmin: Boolean,
  highPageRankOrGreyBadge: Option[Boolean],
  userLabels: Seq[String]
}

type UserLabelRule = {
  id: String,
  enabled: Boolean,
  triggerPostLabels: Seq[String],
  maxTriggerPostAgeDays: Int,
  condition: RuleCondition,
  applyUserLabel: String,
  userLabelTtlDays: Int,
  exclusions: UserExclusions
}

type RuleConfig = {
  rules: Seq[UserLabelRule]
}

type UserContext = {
  nsfwUser: Boolean,
  nsfwAdmin: Boolean,
  highPageRankOrGreyBadge: Boolean,
  userLabels: Set[String]
}

type PostLabelData = {
  tweetId: Long,
  labels: Set[SafetyLabelType],
  hasMedia: Boolean
}

type UserLabelOutput = {
  labelValue: UserLabelValue,
  ttlDays: Int
}

val ruleConfigParser = Json.parser[RuleConfig]()

def parseConfig(rawConfig: String): RuleConfig = {
  try {
    ruleConfigParser.parse(rawConfig)
  } catch {
    case _ => { rules = Seq.empty }
  }
}

def isRecentPost(tweetId: Long, maxAgeDays: Int): Boolean = {
  maxAgeDays > 0 &&
    Snowflake.getTime(tweetId).getOrElse(Time.now).inSeconds >= Time.now.minus(maxAgeDays.days).inSeconds
}

def normalizeLabel(label: String): String = {
  label.replaceAll("_", "").toLowerCase
}

def labelsEqual(left: String, right: String): Boolean = {
  normalizeLabel(left) == normalizeLabel(right)
}

def safetyLabelFromConfig(label: String): Option[SafetyLabelType] = {
  Thrift.enumArms[SafetyLabelType].find { value =>
    labelsEqual(Thrift.labelOfEnum(value), label)
  }
}

val allowedApplyUserLabels = Set(
  "POSSIBLY_NSFW_ACCOUNT",
  "NSFW_HIGH_PRECISION"
)
val maxConfiguredRules = 10
val maxConditionGroups = 10
val maxConditionsPerGroup = 10
val maxConfiguredWindowSize = 10
val maxConfiguredMinimumMatchingPosts = 11
val maxConfiguredPostAgeDays = 60
val maxConfiguredUserLabelTtlDays = 7
val mediaOnlyScanMultiplier = 4

def userLabelFromConfig(label: String): Option[UserLabelValue] = {
  if (allowedApplyUserLabels.exists { allowed => labelsEqual(allowed, label) }) {
    Thrift.enumArms[UserLabelValue].find { value =>
      labelsEqual(Thrift.labelOfEnum(value), label)
    }
  } else {
    None
  }
}

def triggeredRules(
  rules: Seq[UserLabelRule],
  eventLabel: String,
  eventTweetId: Long
): Seq[UserLabelRule] = {
  rules.filter { rule =>
    rule.enabled &&
      rule.triggerPostLabels.exists { label => labelsEqual(label, eventLabel) } &&
      isRecentPost(eventTweetId, rule.maxTriggerPostAgeDays)
  }
}

def isExcluded(rule: UserLabelRule, user: UserContext): Boolean = {
  (rule.exclusions.nsfwUser && user.nsfwUser) ||
    (rule.exclusions.nsfwAdmin && user.nsfwAdmin) ||
    (rule.exclusions.highPageRankOrGreyBadge.getOrElse(false) && user.highPageRankOrGreyBadge) ||
    rule.exclusions.userLabels.exists { excludedLabel =>
      user.userLabels.exists { userLabel => labelsEqual(excludedLabel, userLabel) }
    }
}

def isMediaOnly(condition: PostLabelCountCondition): Boolean = {
  condition.mediaOnly.getOrElse(false)
}

def allConditions(rules: Seq[UserLabelRule]): Seq[PostLabelCountCondition] = {
  rules.foldLeft(Seq.empty[PostLabelCountCondition]) { (ruleConditions, rule) =>
    rule.condition.anyOf.foldLeft(ruleConditions) { (anyOfConditions, anyOf) =>
      anyOfConditions ++ anyOf.allOf
    }
  }
}

def maxWindowSize(rules: Seq[UserLabelRule]): Int = {
  allConditions(rules)
    .map { condition => condition.windowSize }
    .filter { windowSize => windowSize > 0 }
    .sortBy { windowSize => -windowSize }
    .headOption
    .getOrElse(0)
}

def maxScanSize(rules: Seq[UserLabelRule]): Int = {
  allConditions(rules)
    .map { condition =>
      if (isMediaOnly(condition)) {
        condition.windowSize * mediaOnlyScanMultiplier
      } else {
        condition.windowSize
      }
    }
    .filter { scanSize => scanSize > 0 }
    .sortBy { scanSize => -scanSize }
    .headOption
    .getOrElse(0)
}

def needsMediaLookup(rules: Seq[UserLabelRule]): Boolean = {
  allConditions(rules).exists { condition => isMediaOnly(condition) }
}

def parseSafetyLabels(labels: Seq[String]): Seq[SafetyLabelType] = {
  labels.flatMap { label => safetyLabelFromConfig(label) }
}

def isKnownUserLabel(label: String): Boolean = {
  Thrift.enumArms[UserLabelValue].exists { value =>
    labelsEqual(Thrift.labelOfEnum(value), label)
  }
}

def isValidPostLabelSelector(selector: PostLabelSelector): Boolean = {
  val configuredLabels = selector.anyOf ++ selector.allOf
  configuredLabels.nonEmpty &&
    selector.anyOf.distinct.size == selector.anyOf.size &&
    selector.allOf.distinct.size == selector.allOf.size &&
    parseSafetyLabels(configuredLabels).size == configuredLabels.size
}

def isValidPostLabelCount(condition: PostLabelCountCondition): Boolean = {
  condition.windowSize > 0 &&
    condition.windowSize <= maxConfiguredWindowSize &&
    condition.minimumMatchingPosts > 0 &&
    condition.minimumMatchingPosts <= maxConfiguredMinimumMatchingPosts &&
    condition.maxPostAgeDays > 0 &&
    condition.maxPostAgeDays <= maxConfiguredPostAgeDays &&
    isValidPostLabelSelector(condition.postLabels)
}

def isValidRule(rule: UserLabelRule): Boolean = {
  val triggerLabelsAreValid =
    rule.triggerPostLabels.nonEmpty &&
      rule.triggerPostLabels.distinct.size == rule.triggerPostLabels.size &&
      parseSafetyLabels(rule.triggerPostLabels).size == rule.triggerPostLabels.size
  val conditionGroupsAreValid =
    rule.condition.anyOf.nonEmpty &&
      rule.condition.anyOf.size <= maxConditionGroups &&
      rule.condition.anyOf.filter { group =>
        group.allOf.nonEmpty &&
          group.allOf.size <= maxConditionsPerGroup &&
          group.allOf.filter { condition => isValidPostLabelCount(condition) }.size == group.allOf.size
      }.size == rule.condition.anyOf.size
  val exclusionsAreValid =
    rule.exclusions.highPageRankOrGreyBadge.nonEmpty &&
      rule.exclusions.userLabels.distinct.size == rule.exclusions.userLabels.size &&
      rule.exclusions.userLabels.filter { label => isKnownUserLabel(label) }.size == rule.exclusions.userLabels.size

  rule.id.nonEmpty &&
    triggerLabelsAreValid &&
    rule.maxTriggerPostAgeDays > 0 &&
    rule.maxTriggerPostAgeDays <= maxConfiguredPostAgeDays &&
    conditionGroupsAreValid &&
    userLabelFromConfig(rule.applyUserLabel).nonEmpty &&
    rule.userLabelTtlDays > 0 &&
    rule.userLabelTtlDays <= maxConfiguredUserLabelTtlDays &&
    exclusionsAreValid
}

def validRules(rules: Seq[UserLabelRule]): Seq[UserLabelRule] = {
  val valid = rules.filter { rule => isValidRule(rule) }
  if (
    rules.nonEmpty &&
    rules.size <= maxConfiguredRules &&
    rules.map { rule => rule.id }.distinct.size == rules.size &&
    valid.size == rules.size
  ) {
    valid
  } else {
    Seq.empty
  }
}

def matchesPostLabelSelector(
  postLabels: Set[SafetyLabelType],
  selector: PostLabelSelector
): Boolean = {
  val anyOfLabels = parseSafetyLabels(selector.anyOf)
  val allOfLabels = parseSafetyLabels(selector.allOf)
  val validAnyOf = anyOfLabels.size == selector.anyOf.size
  val validAllOf = allOfLabels.size == selector.allOf.size
  val hasConfiguredLabels = selector.anyOf.nonEmpty || selector.allOf.nonEmpty
  val matchesAnyOf = selector.anyOf.isEmpty || postLabels.intersect(anyOfLabels.toSet).nonEmpty
  val matchesAllOf = allOfLabels.filter { label => postLabels.contains(label) }.size == allOfLabels.size

  hasConfiguredLabels && validAnyOf && validAllOf && matchesAnyOf && matchesAllOf
}

def matchesPostLabelCount(
  condition: PostLabelCountCondition,
  posts: Seq[PostLabelData]
): Boolean = {
  val windowPosts = if (isMediaOnly(condition)) {
    posts.filter { post => post.hasMedia }
  } else {
    posts
  }
  condition.windowSize > 0 &&
    condition.minimumMatchingPosts > 0 &&
    windowPosts
      .take(condition.windowSize)
      .filter { post =>
        isRecentPost(post.tweetId, condition.maxPostAgeDays) &&
          matchesPostLabelSelector(post.labels, condition.postLabels)
      }
      .size >= condition.minimumMatchingPosts
}

def matchesRule(rule: UserLabelRule, posts: Seq[PostLabelData]): Boolean = {
  rule.condition.anyOf.nonEmpty &&
    rule.condition.anyOf.exists { anyOf =>
      anyOf.allOf.nonEmpty &&
        anyOf.allOf.filter { condition => matchesPostLabelCount(condition, posts) }.size == anyOf.allOf.size
    }
}

def matchingOutputs(
  rules: Seq[UserLabelRule],
  posts: Seq[PostLabelData]
): Seq[UserLabelOutput] = {
  val matchingRules = rules.filter { rule => matchesRule(rule, posts) }
  val resolvedOutputs = matchingRules.flatMap { rule =>
    userLabelFromConfig(rule.applyUserLabel).map { labelValue =>
      (labelValue, rule.userLabelTtlDays)
    }
  }
  resolvedOutputs
    .map { case (labelValue, _) => labelValue }
    .distinct
    .map { labelValue =>
      val ttlDays = resolvedOutputs
        .filter { case (outputLabel, _) => outputLabel == labelValue }
        .map { case (_, days) => days }
        .sortBy { days => -days }
        .headOption
        .getOrElse(0)
      {
        labelValue = labelValue,
        ttlDays = ttlDays
      }
    }
}

def evaluateForTest(
  rawConfig: String,
  eventLabel: String,
  nsfwUser: Boolean,
  nsfwAdmin: Boolean,
  highPageRankOrGreyBadge: Boolean,
  userLabels: Set[String],
  postLabels: Seq[(Set[String], Boolean)]
): Seq[String] = {
  val config = parseConfig(rawConfig)
  val rules = triggeredRules(validRules(config.rules), eventLabel, 0L)
  val user = {
    nsfwUser = nsfwUser,
    nsfwAdmin = nsfwAdmin,
    highPageRankOrGreyBadge = highPageRankOrGreyBadge,
    userLabels = userLabels
  }
  val eligibleRules = rules.filter { rule => !isExcluded(rule, user) }
  val posts = postLabels.map { case (labels, hasMedia) =>
    {
      tweetId = 0L,
      labels = parseSafetyLabels(labels.toSeq).toSet,
      hasMedia = hasMedia
    }
  }
  matchingOutputs(eligibleRules, posts).map { output => Thrift.labelOfEnum(output.labelValue) }
}

def maxScanSizeForTest(rawConfig: String): Int = {
  maxScanSize(validRules(parseConfig(rawConfig).rules))
}

val safetyUnderstandingFSColumn = #<safety_understanding/featureswitches/featureSwitches>
val fs = featureswitches.build({
  getParamValue = { case (paramName, recipient) =>
    safetyUnderstandingFSColumn.fetch(paramName, recipient).v
  }
})

val defaultRulesJson =
  """{
    "rules": [
      {
        "id": "possibly_nsfw_account",
        "enabled": true,
        "triggerPostLabels": ["NSFW_HIGH_PRECISION", "SOFT_NSFW"],
        "maxTriggerPostAgeDays": 60,
        "condition": {
          "anyOf": [
            {
              "allOf": [
                {
                  "windowSize": 10,
                  "minimumMatchingPosts": 11,
                  "maxPostAgeDays": 60,
                  "mediaOnly": false,
                  "postLabels": {
                    "anyOf": ["NSFW_HIGH_PRECISION", "SOFT_NSFW"],
                    "allOf": []
                  }
                }
              ]
            }
          ]
        },
        "applyUserLabel": "POSSIBLY_NSFW_ACCOUNT",
        "userLabelTtlDays": 7,
        "exclusions": {
          "nsfwUser": true,
          "nsfwAdmin": true,
          "highPageRankOrGreyBadge": true,
          "userLabels": ["NSFW_HIGH_PRECISION", "POSSIBLY_NSFW_ACCOUNT"]
        }
      },
      {
        "id": "nsfw_high_precision",
        "enabled": true,
        "triggerPostLabels": ["NSFW_HIGH_PRECISION"],
        "maxTriggerPostAgeDays": 60,
        "condition": {
          "anyOf": [
            {
              "allOf": [
                {
                  "windowSize": 5,
                  "minimumMatchingPosts": 3,
                  "maxPostAgeDays": 60,
                  "mediaOnly": false,
                  "postLabels": {
                    "anyOf": ["NSFW_HIGH_PRECISION"],
                    "allOf": []
                  }
                }
              ]
            }
          ]
        },
        "applyUserLabel": "NSFW_HIGH_PRECISION",
        "userLabelTtlDays": 7,
        "exclusions": {
          "nsfwUser": false,
          "nsfwAdmin": true,
          "highPageRankOrGreyBadge": false,
          "userLabels": ["NSFW_HIGH_PRECISION"]
        }
      }
    ]
  }"""

val configuredRulesJson = fs.stringParam(
  "safety_understanding_post_to_user_label_rules",
  defaultRulesJson)

val export = {
  parseConfig = parseConfig,
  triggeredRules = triggeredRules,
  isExcluded = isExcluded,
  maxWindowSize = maxWindowSize,
  maxScanSize = maxScanSize,
  needsMediaLookup = needsMediaLookup,
  matchingOutputs = matchingOutputs,
  validRules = validRules,
  evaluateForTest = evaluateForTest,
  maxScanSizeForTest = maxScanSizeForTest,
  defaultRulesJson = defaultRulesJson,
  configuredRulesJson = configuredRulesJson,
}

val contactInfo = {
  contactEmail = "core-product@twitter.com",
  ldapGroup = "recos-platform-team",
}

Library({
  export = export,
  description = PlainText("Evaluates config-driven post label conditions for user label aggregation"),
  contactInfo = contactInfo,
  lifecycle = Production
})
"##
/-! ## Values and evaluation -/

inductive V
  | int (n : Int) | bool (b : Bool) | str (s : String)
  /-- A Thrift enum value, by type and declared name. -/
  | enum (t n : String)
  /-- Nanoseconds. -/
  | time (t : Int) | dur (t : Int)
  | none | some (v : V)
  | list (vs : List V) | set (vs : List V)
  | tup (a b : V)
  | rcd (fs : List (String × V))
  /-- A library object. -/
  | obj (s : String)

/-- `raised` is an exception a `catch` can handle. `stuck` means the source uses
something `eval` gives no meaning to, or a 32-bit result would overflow. -/
inductive Err | raised | stuck

abbrev Res := Except Err V

def stuck {α} : Except Err α := .error .stuck

/-- What the file takes from outside itself. -/
structure World where
  /-- Declared names of each Thrift enum, in order. -/
  arms : String → List String
  /-- `Time.now`, one reading for the whole evaluation. -/
  now : Int
  /-- `Snowflake.getTime`. -/
  created : Int → Option Int
  /-- The parser for a type. `none` means it threw. -/
  json : String → String → Option V
  /-- `String.toLowerCase`. -/
  lower : String → String

def second : Int := 1000000000
def day : Int := 86400 * second

def sameV : V → V → Option Bool
  | .int a, .int b => some (a == b)
  | .str a, .str b => some (a == b)
  | .enum t a, .enum u b => some (t == u && a == b)
  | _, _ => Option.none

def scalar : V → Bool
  | .int _ | .str _ | .enum _ _ => true
  | _ => false

def eqR (a b : V) : Except Err Bool := match sameV a b with | some b => .ok b | Option.none => stuck

/-- Keeps the first of each group of equal values. -/
def uniqBy (same : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => x :: (uniqBy same xs).filter fun y => !same x y

def distinct (vs : List V) : Except Err (List V) :=
  if vs.all scalar then .ok (uniqBy (fun a b => sameV a b == some true) vs) else stuck

def has (vs : List V) (v : V) : Bool := vs.any fun u => sameV u v == some true

def get (k : String) : List (String × V) → Option V
  | [] => Option.none
  | (k', v) :: r => if k = k' then some v else get k r

def int32 (n : Int) : Res := if -2147483648 ≤ n ∧ n ≤ 2147483647 then .ok (.int n) else stuck

/-- `r.f` without arguments: a record field, or a library method. -/
def prop (W : World) : V → String → Res
  | .rcd fs, f => match get f fs with | some v => .ok v | Option.none => stuck
  | .list vs, f =>
    if f = "size" then .ok (.int vs.length)
    else if f = "nonEmpty" then .ok (.bool !vs.isEmpty)
    else if f = "isEmpty" then .ok (.bool vs.isEmpty)
    else if f = "headOption" then .ok (match vs with | [] => .none | v :: _ => .some v)
    else if f = "distinct" then (distinct vs).map .list
    else if f = "toSet" then (distinct vs).map .set
    else stuck
  | .set vs, f =>
    if f = "nonEmpty" then .ok (.bool !vs.isEmpty)
    else if f = "toSeq" then .ok (.list vs)
    else stuck
  | .none, f => if f = "nonEmpty" then .ok (.bool false) else stuck
  | .some _, f => if f = "nonEmpty" then .ok (.bool true) else stuck
  | .int n, f => if f = "days" then .ok (.dur (n * day)) else stuck
  | .time t, f => if f = "inSeconds" then .ok (.int (t / second)) else stuck
  | .str s, f =>
    if f = "toLowerCase" then .ok (.str (W.lower s))
    else if f = "nonEmpty" then .ok (.bool (s != "")) else stuck
  | .obj o, f =>
    if o = "Time" ∧ f = "now" then .ok (.time W.now)
    else if o = "Seq" ∧ f = "empty" then .ok (.list [])
    else if o = "Thrift" ∧ f = "enumArms" then .ok (.obj "enumArms")
    else if o = "Json" ∧ f = "parser" then .ok (.obj "parser")
    else stuck
  | _, _ => stuck

/-- `v[T]` -/
def inst (W : World) : V → S → Res
  | .list [], _ => .ok (.list [])
  | .obj o, .cons (.ty t .nil) .nil =>
    if o = "enumArms" then .ok (.list ((W.arms t).map (.enum t)))
    else if o = "parser" then .ok (.tup (.obj "parser") (.str t))
    else stuck
  | _, _ => stuck

/-- Text without underscores: `replaceAll("_", "")`. -/
def strip (s : String) : String := String.ofList (s.toList.filter (· != '_'))

/-- `r.m(args)` -/
def meth (W : World) : V → String → List V → Res
  | .list vs, m, [.int n] => if m = "take" then .ok (.list (vs.take n.toNat)) else stuck
  | .set vs, m, [.set us] => if m = "intersect" then .ok (.set (vs.filter (has us))) else stuck
  | .set vs, m, [v] => if m = "contains" ∧ scalar v = true then .ok (.bool (has vs v)) else stuck
  | .none, m, [v] => if m = "getOrElse" then .ok v else stuck
  | .some u, m, [_] => if m = "getOrElse" then .ok u else stuck
  | .time t, m, [.dur d] => if m = "minus" then .ok (.time (t - d)) else stuck
  | .str s, m, [.str a, .str b] => if m = "replaceAll" ∧ a = "_" ∧ b = "" then .ok (.str (strip s)) else stuck
  | .obj o, m, [.enum _ n] => if o = "Thrift" ∧ m = "labelOfEnum" then .ok (.str n) else stuck
  | .obj o, m, [.int i] =>
    if o = "Snowflake" ∧ m = "getTime" then
      .ok (match W.created i with | some t => .some (.time t) | Option.none => .none)
    else stuck
  | .tup (.obj o) (.str t), m, [.str s] =>
    if o = "parser" ∧ m = "parse" then
      (match W.json t s with | some v => .ok v | Option.none => .error .raised)
    else stuck
  | _, _, _ => stuck

/-- `f(args)` for a name the file does not define. -/
def builtin (f : String) (vs : List V) : Res :=
  if f = "Set" then (distinct vs).map .set
  else if f = "None" ∧ vs.isEmpty then .ok .none
  else if vs.isEmpty ∧ f ∈ ["Seq", "Time", "Thrift", "Snowflake", "Json"] then .ok (.obj f)
  else stuck

def arith : String → V → V → Res
  | op, .int a, .int b =>
    if op = "<" then .ok (.bool (decide (a < b)))
    else if op = "<=" then .ok (.bool (decide (a ≤ b)))
    else if op = ">" then .ok (.bool (decide (b < a)))
    else if op = ">=" then .ok (.bool (decide (b ≤ a)))
    else if op = "==" then .ok (.bool (a == b))
    else if op = "*" then int32 (a * b)
    else stuck
  | op, .list a, .list b => if op = "++" then .ok (.list (a ++ b)) else stuck
  | op, a, b => if op = "==" then (eqR a b).map .bool else stuck

/-! Collection methods that take a function. -/

def filterR (f : V → Res) : List V → Except Err (List V)
  | [] => .ok []
  | v :: vs => do match ← f v with
    | .bool b => let r ← filterR f vs; return if b then v :: r else r
    | _ => stuck
def existsR (f : V → Res) : List V → Except Err Bool
  | [] => .ok false
  | v :: vs => do match ← f v with
    | .bool b => if b then return true else existsR f vs
    | _ => stuck
def findR (f : V → Res) : List V → Res
  | [] => .ok .none
  | v :: vs => do match ← f v with
    | .bool b => if b then return .some v else findR f vs
    | _ => stuck
def mapR (f : V → Res) : List V → Except Err (List V)
  | [] => .ok []
  | v :: vs => do let u ← f v; let r ← mapR f vs; return u :: r
def flatR (f : V → Res) : List V → Except Err (List V)
  | [] => .ok []
  | v :: vs => do
    let u ← match ← f v with
      | .none => pure [] | .some u => pure [u] | .list us => pure us | _ => stuck
    let r ← flatR f vs; return u ++ r
def foldR (f : V → V → Res) : V → List V → Res
  | a, [] => .ok a
  | a, v :: vs => do foldR f (← f a v) vs

/-- Stable insertion by key. -/
def insertBy (key : α → Int) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys
def sortBy (key : α → Int) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (sortBy key xs)
def keysR (f : V → Res) : List V → Except Err (List (Int × V))
  | [] => .ok []
  | v :: vs => do match ← f v with
    | .int k => let r ← keysR f vs; return (k, v) :: r
    | _ => stuck

def high (m : String) (f : V → Res) : V → Res
  | .list vs =>
    if m = "filter" then (filterR f vs).map .list
    else if m = "exists" then (existsR f vs).map .bool
    else if m = "find" then findR f vs
    else if m = "map" then (mapR f vs).map .list
    else if m = "flatMap" then (flatR f vs).map .list
    else if m = "sortBy" then (keysR f vs).map fun ks => .list ((sortBy Prod.fst ks).map Prod.snd)
    else stuck
  | .set vs => if m = "exists" then (existsR f vs).map .bool else stuck
  | .none => if m = "map" then .ok .none else stuck
  | .some v => if m = "map" then (f v).map .some else stuck
  | _ => stuck

/-- `&&` and `||` look at the right side only when the left side does not decide. -/
def andR (a b : Res) : Res := do match ← a with
  | .bool x => if !x then return .bool false else
      match ← b with | .bool y => return .bool y | _ => stuck
  | _ => stuck
def orR (a b : Res) : Res := do match ← a with
  | .bool x => if x then return .bool true else
      match ← b with | .bool y => return .bool y | _ => stuck
  | _ => stuck

abbrev Env := List (String × V)

def bindP : S → V → Env → Option Env
  | .wild, _, ρ => some ρ
  | .pv x, v, ρ => some ((x, v) :: ρ)
  | .ptup a b, .tup u v, ρ => (bindP a u ρ).bind (bindP b v)
  | _, _, _ => Option.none

/-- The value of an expression. `G` answers calls to other declarations. A
sequence evaluates to a list and a record body to a record. -/
def eval (W : World) (G : String → List V → Res) : S → Env → Res
  | .nil, _ => .ok (.list [])
  | .cons h t, ρ => do
    let v ← eval W G h ρ
    match ← eval W G t ρ with | .list vs => return .list (v :: vs) | _ => stuck
  | .fnil, _ => .ok (.rcd [])
  | .fcons f e t, ρ => do
    let v ← eval W G e ρ
    match ← eval W G t ρ with | .rcd vs => return .rcd ((f, v) :: vs) | _ => stuck
  | .int n, _ => .ok (.int n)
  | .str s, _ => .ok (.str s)
  | .bool b, _ => .ok (.bool b)
  | .var x, ρ => match get x ρ with | some v => .ok v | Option.none => G x []
  | .field e f, ρ => do prop W (← eval W G e ρ) f
  | .targ e t, ρ => do inst W (← eval W G e ρ) t
  | .call f as, ρ => do match ← eval W G as ρ with | .list vs => G f vs | _ => stuck
  | .mcall r m as, ρ => do
    let v ← eval W G r ρ
    match ← eval W G as ρ with | .list vs => meth W v m vs | _ => stuck
  -- `Json.parser[T]()`
  | .app f .nil, ρ => eval W G f ρ
  | .hof r m p b, ρ => do
    let v ← eval W G r ρ
    high m (fun u => match bindP p u ρ with | some ρ' => eval W G b ρ' | Option.none => stuck) v
  | .fold r m i p q b, ρ => do
    let v ← eval W G r ρ
    let a ← eval W G i ρ
    match v with
    | .list vs => if m = "foldLeft" then foldR (fun a u => eval W G b ((q, u) :: (p, a) :: ρ)) a vs else stuck
    | _ => stuck
  | .and a b, ρ => andR (eval W G a ρ) (eval W G b ρ)
  | .or a b, ρ => orR (eval W G a ρ) (eval W G b ρ)
  | .not a, ρ => do match ← eval W G a ρ with | .bool x => return .bool !x | _ => stuck
  | .neg a, ρ => do match ← eval W G a ρ with | .int n => int32 (-n) | _ => stuck
  | .bin op a b, ρ => do
    let u ← eval W G a ρ
    arith op u (← eval W G b ρ)
  | .ite c t e, ρ => do match ← eval W G c ρ with
    | .bool x => if x then eval W G t ρ else eval W G e ρ
    | _ => stuck
  | .letE x e b, ρ => do let v ← eval W G e ρ; eval W G b ((x, v) :: ρ)
  | .tryC e h, ρ => match eval W G e ρ with
    | .error .raised => eval W G h ρ
    | r => r
  | .tup a b, ρ => do
    let u ← eval W G a ρ
    return .tup u (← eval W G b ρ)
  | _, _ => stuck

/-- Parameters and body of a top-level `def`, or no parameters and the right side of a `val`. -/
def look (x : String) : S → Option (S × S)
  | .cons (.defd n ps _ b) r => if x = n then some (ps, b) else look x r
  | .cons (.vald n e) r => if x = n then some (.nil, e) else look x r
  | .cons _ r => look x r
  | _ => Option.none

def bindPs : S → List V → Option Env
  | .nil, [] => some []
  | .cons (.fld x _) ps, v :: vs => (bindPs ps vs).map ((x, v) :: ·)
  | _, _ => Option.none

/-- Call a declaration of the file. The number bounds the call depth. -/
def run (W : World) : Nat → String → List V → Res
  | 0, _, _ => stuck
  | n+1, f, vs => match look f prog with
    | some (ps, b) => match bindPs ps vs with
      | some ρ => eval W (run W n) b ρ
      | Option.none => stuck
    | Option.none => builtin f vs

open Lean Elab Command Meta in
/-- `strato_look f` adds `f.look : look "f" prog = some (parameters, body)`. -/
elab "strato_look " ns:ident+ : command => do
  for n in ns do
    let s := toString n.getId
    let some (ps, b) := look s prog | throwError "no declaration {s}"
    let S := mkConst ``S
    let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) S S (toExpr ps) (toExpr b)
    let ty := mkApp2 (mkConst ``Prod [0, 0]) S S
    let rhs := mkApp2 (mkConst ``Option.some [0]) ty pair
    let opt := mkApp (mkConst ``Option [0]) ty
    liftTermElabM <| addDecl <| .thmDecl {
      name := (← getCurrNamespace) ++ n.getId ++ `look, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt (mkApp2 (mkConst ``look) (mkStrLit s) (mkConst ``prog)) rhs
      value := mkApp2 (mkConst ``Eq.refl [1]) opt rhs }

strato_look parseConfig isRecentPost normalizeLabel labelsEqual safetyLabelFromConfig
  allowedApplyUserLabels maxConfiguredRules maxConditionGroups maxConditionsPerGroup
  maxConfiguredWindowSize maxConfiguredMinimumMatchingPosts maxConfiguredPostAgeDays
  maxConfiguredUserLabelTtlDays mediaOnlyScanMultiplier userLabelFromConfig triggeredRules
  isExcluded isMediaOnly allConditions maxWindowSize maxScanSize needsMediaLookup
  parseSafetyLabels isKnownUserLabel isValidPostLabelSelector isValidPostLabelCount isValidRule
  validRules matchesPostLabelSelector matchesPostLabelCount matchesRule matchingOutputs
  evaluateForTest maxScanSizeForTest defaultRulesJson ruleConfigParser

/-! ## Reading the default configuration -/

def typeDef (x : String) : S → Option S
  | .cons (.typ n t) r => if x = n then some t else typeDef x r
  | .cons _ r => typeDef x r
  | _ => Option.none

def jElems (dec : Toks → Option (V × Toks)) : Nat → Toks → Option (List V × Toks)
  | 0, _ => Option.none
  | n+1, ts => do
    let (v, r) ← dec ts
    match r with
    | (_, .p ',' ' ') :: r => do let (vs, r) ← jElems dec n r; return (v :: vs, r)
    | (_, .p ']' ' ') :: r => return ([v], r)
    | _ => Option.none

/-- The members of an object. The type picks how to read each value. An unknown name is refused. -/
def jMembers (dec : S → Toks → Option (V × Toks)) (fs : S) : Nat → Toks → Option (List (String × V) × Toks)
  | 0, _ => Option.none
  | n+1, ts => match ts with
    | (_, .str k) :: (_, .p ':' ' ') :: r => do
      let (v, r) ← dec (← fieldTy k fs) r
      match r with
      | (_, .p ',' ' ') :: r => do let (vs, r) ← jMembers dec fs n r; return ((k, v) :: vs, r)
      | (_, .p '}' ' ') :: r => return ([(k, v)], r)
      | _ => Option.none
    | _ => Option.none
where
  fieldTy (k : String) : S → Option S
    | .cons (.fld x t) r => if k = x then some t else fieldTy k r
    | _ => Option.none

/-- Members in the order the type declares. A missing `Option` is empty. Others are required. -/
def jRecord (ms : List (String × V)) : S → Option (List (String × V))
  | .nil => some []
  | .cons (.fld x t) r => do
    let v ← match get x ms, t with
      | some v, _ => some v
      | Option.none, .ty o _ => if o = "Option" then some .none else Option.none
      | _, _ => Option.none
    return (x, v) :: (← jRecord ms r)
  | _ => Option.none

/-- Read a value of a type declared in the file. -/
def jRead : Nat → S → Toks → Option (V × Toks)
  | 0, _, _ => Option.none
  | n+1, .tyrec fs, ts => match ts with
    | (_, .p '{' ' ') :: r => do
      let (ms, r) ← jMembers (jRead n) fs 100 r
      return (.rcd (← jRecord ms fs), r)
    | _ => Option.none
  | n+1, .ty t as, ts => match as, ts with
    | .nil, (b, k) :: r =>
      if t = "String" then match k with | .str s => some (.str s, r) | _ => Option.none
      else if t = "Int" then match k with | .int i => some (.int i, r) | _ => Option.none
      else if t = "Boolean" then
        if k = .id "true" then some (.bool true, r)
        else if k = .id "false" then some (.bool false, r) else Option.none
      else do jRead n (← typeDef t prog) ((b, k) :: r)
    | .cons a .nil, ts =>
      if t = "Option" then (jRead n a ts).map fun (v, r) => (.some v, r)
      else if t = "Seq" then match ts with
        | (_, .p '[' ' ') :: (_, .p ']' ' ') :: r => some (.list [], r)
        | (_, .p '[' ' ') :: r => (jElems (jRead n a) 100 r).map fun (vs, r) => (.list vs, r)
        | _ => Option.none
      else Option.none
    | _, _ => Option.none
  | _, _, _ => Option.none

/-- A strict reader for plain JSON of a type declared in the file. -/
def readJson (t s : String) : Option V :=
  match lex 100000 false s.toList with
  | some ts => match jRead 30 (.ty t .nil) ts with
    | some (v, []) => some v
    | _ => Option.none
  | Option.none => Option.none

/-- The text of `defaultRulesJson`. -/
def defaultText : String := match look "defaultRulesJson" prog with | some (_, .str s) => s | _ => ""
/-! ## Typed inputs and what each function should return -/

structure Selector where
  anyOf : List String
  allOf : List String

structure Cond where
  window : Int
  minimum : Int
  age : Int
  media : Option Bool
  labels : Selector

structure Excl where
  nsfwUser : Bool
  nsfwAdmin : Bool
  credible : Option Bool
  labels : List String

structure Rule where
  id : String
  enabled : Bool
  triggers : List String
  triggerAge : Int
  groups : List (List Cond)
  label : String
  ttl : Int
  excl : Excl

structure User where
  nsfwUser : Bool
  nsfwAdmin : Bool
  credible : Bool
  labels : List String

/-- `labels` holds declared names of `SafetyLabelType`. -/
structure Post where
  id : Int
  labels : List String
  media : Bool

abbrev encStrs (xs : List String) : V := .list (xs.map .str)
def encOpt (e : α → V) : Option α → V
  | none => .none
  | some x => .some (e x)
def encSel (s : Selector) : V := .rcd [("anyOf", encStrs s.anyOf), ("allOf", encStrs s.allOf)]
def encCond (c : Cond) : V := .rcd [("windowSize", .int c.window), ("minimumMatchingPosts", .int c.minimum),
  ("maxPostAgeDays", .int c.age), ("mediaOnly", encOpt .bool c.media), ("postLabels", encSel c.labels)]
def encGroup (g : List Cond) : V := .rcd [("allOf", .list (g.map encCond))]
def encExcl (e : Excl) : V := .rcd [("nsfwUser", .bool e.nsfwUser), ("nsfwAdmin", .bool e.nsfwAdmin),
  ("highPageRankOrGreyBadge", encOpt .bool e.credible), ("userLabels", encStrs e.labels)]
def encRule (r : Rule) : V := .rcd [("id", .str r.id), ("enabled", .bool r.enabled),
  ("triggerPostLabels", encStrs r.triggers), ("maxTriggerPostAgeDays", .int r.triggerAge),
  ("condition", .rcd [("anyOf", .list (r.groups.map encGroup))]), ("applyUserLabel", .str r.label),
  ("userLabelTtlDays", .int r.ttl), ("exclusions", encExcl r.excl)]
abbrev encRules (rs : List Rule) : V := .list (rs.map encRule)
def encConfig (rs : List Rule) : V := .rcd [("rules", encRules rs)]
def encUser (u : User) : V := .rcd [("nsfwUser", .bool u.nsfwUser), ("nsfwAdmin", .bool u.nsfwAdmin),
  ("highPageRankOrGreyBadge", .bool u.credible), ("userLabels", .set (u.labels.map .str))]
abbrev postLabel (l : String) : V := .enum "SafetyLabelType" l
abbrev userLabel (l : String) : V := .enum "UserLabelValue" l
def encPost (p : Post) : V :=
  .rcd [("tweetId", .int p.id), ("labels", .set (p.labels.map postLabel)), ("hasMedia", .bool p.media)]
abbrev encPosts (ps : List Post) : V := .list (ps.map encPost)
def encOutput (o : String × Int) : V := .rcd [("labelValue", userLabel o.1), ("ttlDays", .int o.2)]

def uniq [BEq α] (xs : List α) : List α := uniqBy (· == ·) xs
/-- The largest value, or 0 for none. -/
def top (xs : List Int) : Int := (sortBy (fun x => -x) xs).head?.getD 0

section
variable (W : World)

def norm (s : String) : String := W.lower (strip s)
def same (a b : String) : Bool := norm W a == norm W b
def recent (id age : Int) : Bool :=
  decide (0 < age) && decide ((W.now - age * day) / second ≤ ((W.created id).getD W.now) / second)
/-- The first enum value whose name matches, ignoring case and underscores. -/
def postArm (l : String) : Option String := (W.arms "SafetyLabelType").find? (same W · l)
def userArm (l : String) : Option String := (W.arms "UserLabelValue").find? (same W · l)
def allowed (l : String) : Bool := same W "POSSIBLY_NSFW_ACCOUNT" l || same W "NSFW_HIGH_PRECISION" l
def applyArm (l : String) : Option String := if allowed W l then userArm W l else none

def triggered (rs : List Rule) (event : String) (id : Int) : List Rule :=
  rs.filter fun r => r.enabled && r.triggers.any (same W · event) && recent W id r.triggerAge
def excluded (r : Rule) (u : User) : Bool :=
  r.excl.nsfwUser && u.nsfwUser || r.excl.nsfwAdmin && u.nsfwAdmin ||
  r.excl.credible.getD false && u.credible || r.excl.labels.any fun l => u.labels.any (same W l ·)

def mediaOnly (c : Cond) : Bool := c.media.getD false
def conds (rs : List Rule) : List Cond := rs.flatMap fun r => r.groups.flatten
def scan (c : Cond) : Int := if mediaOnly c then c.window * 4 else c.window
def maxWindow (rs : List Rule) : Int := top (((conds rs).map Cond.window).filter (0 < ·))
def maxScan (rs : List Rule) : Int := top (((conds rs).map scan).filter (0 < ·))

def validSelector (s : Selector) : Bool :=
  !(s.anyOf ++ s.allOf).isEmpty && decide s.anyOf.Nodup && decide s.allOf.Nodup &&
  (s.anyOf ++ s.allOf).all fun l => (postArm W l).isSome
def validCond (c : Cond) : Bool :=
  decide (0 < c.window) && decide (c.window ≤ 10) && decide (0 < c.minimum) && decide (c.minimum ≤ 11) &&
  decide (0 < c.age) && decide (c.age ≤ 60) && validSelector W c.labels
def validGroup (g : List Cond) : Bool := !g.isEmpty && decide ((g.length : Int) ≤ 10) && g.all (validCond W)
def validRule (r : Rule) : Bool :=
  r.id != "" &&
  (!r.triggers.isEmpty && decide r.triggers.Nodup && r.triggers.all fun l => (postArm W l).isSome) &&
  decide (0 < r.triggerAge) && decide (r.triggerAge ≤ 60) &&
  (!r.groups.isEmpty && decide ((r.groups.length : Int) ≤ 10) && r.groups.all (validGroup W)) &&
  (applyArm W r.label).isSome && decide (0 < r.ttl) && decide (r.ttl ≤ 7) &&
  (r.excl.credible.isSome && decide r.excl.labels.Nodup && r.excl.labels.all fun l => (userArm W l).isSome)
def validRules (rs : List Rule) : List Rule :=
  if !rs.isEmpty && decide ((rs.length : Int) ≤ 10) && decide (rs.map Rule.id).Nodup && rs.all (validRule W)
  then rs else []

def selects (s : Selector) (labels : List String) : Bool :=
  (!s.anyOf.isEmpty || !s.allOf.isEmpty) && s.anyOf.all (fun l => (postArm W l).isSome) &&
  s.allOf.all (fun l => (postArm W l).isSome) &&
  (s.anyOf.isEmpty || labels.any (s.anyOf.filterMap (postArm W)).contains) &&
  (s.allOf.filterMap (postArm W)).all labels.contains
/-- The posts a condition looks at. -/
def seen (c : Cond) (ps : List Post) : List Post :=
  (if mediaOnly c then ps.filter Post.media else ps).take c.window.toNat
/-- The posts it counts. -/
def counted (c : Cond) (ps : List Post) : List Post :=
  (seen c ps).filter fun p => recent W p.id c.age && selects W c.labels p.labels
def fires (c : Cond) (ps : List Post) : Bool :=
  decide (0 < c.window) && decide (0 < c.minimum) && decide (c.minimum ≤ ((counted W c ps).length : Int))
def ruleFires (r : Rule) (ps : List Post) : Bool :=
  !r.groups.isEmpty && r.groups.any fun g => !g.isEmpty && g.all fun c => fires W c ps
def hits (rs : List Rule) (ps : List Post) : List (String × Int) :=
  (rs.filter (ruleFires W · ps)).filterMap fun r => (applyArm W r.label).map (·, r.ttl)
def outputs (rs : List Rule) (ps : List Post) : List (String × Int) :=
  (uniq ((hits W rs ps).map Prod.fst)).map fun l =>
    (l, top (((hits W rs ps).filter (·.1 == l)).map Prod.snd))

end

/-! ## Lemmas about the evaluator -/

theorem ok_bind (a : α) (f : α → Except Err β) : (Except.ok a >>= f) = f a := rfl
theorem map_ok (a : α) (f : α → β) : Except.map (ε := Err) f (.ok a) = .ok (f a) := rfl
theorem pure_ok (a : α) : (pure a : Except Err α) = .ok a := rfl
theorem andR_ok (x y : Bool) : andR (.ok (.bool x)) (.ok (.bool y)) = .ok (.bool (x && y)) := by cases x <;> rfl
theorem orR_ok (x y : Bool) : orR (.ok (.bool x)) (.ok (.bool y)) = .ok (.bool (x || y)) := by cases x <;> rfl

theorem filterR_map {f : V → Res} (e : α → V) (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, f (e x) = .ok (.bool (p x))) : filterR f (xs.map e) = .ok ((xs.filter p).map e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, filterR, h x (by simp), ih fun y hy => h y (by simp [hy]), ok_bind, pure_ok, List.filter_cons]
    cases p x <;> simp
theorem existsR_map {f : V → Res} (e : α → V) (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, f (e x) = .ok (.bool (p x))) : existsR f (xs.map e) = .ok (xs.any p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, existsR, h x (by simp), ih fun y hy => h y (by simp [hy]), ok_bind, pure_ok, List.any_cons]
    cases p x <;> simp
theorem findR_map {f : V → Res} (e : α → V) (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, f (e x) = .ok (.bool (p x))) :
    findR f (xs.map e) = .ok (encOpt e (xs.find? p)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, findR, h x (by simp), ih fun y hy => h y (by simp [hy]), ok_bind, pure_ok, List.find?_cons]
    cases p x <;> simp [encOpt]
theorem mapR_map {f : V → Res} (e : α → V) (g : α → V) (xs : List α)
    (h : ∀ x ∈ xs, f (e x) = .ok (g x)) : mapR f (xs.map e) = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, mapR, h x (by simp), ih fun y hy => h y (by simp [hy]), ok_bind, pure_ok]
theorem flatR_map {f : V → Res} (e : α → V) (g : α → Option β) (d : β → V) (xs : List α)
    (h : ∀ x ∈ xs, f (e x) = .ok (encOpt d (g x))) :
    flatR f (xs.map e) = .ok ((xs.filterMap g).map d) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, flatR, h x (by simp), ih fun y hy => h y (by simp [hy]), ok_bind, pure_ok, List.filterMap_cons]
    cases g x <;> simp [encOpt]
theorem keysR_map {f : V → Res} (e : α → V) (k : α → Int) (xs : List α)
    (h : ∀ x ∈ xs, f (e x) = .ok (.int (k x))) : keysR f (xs.map e) = .ok (xs.map fun x => (k x, e x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, keysR, h x (by simp), ih fun y hy => h y (by simp [hy]), ok_bind, pure_ok]
theorem foldR_map {f : V → V → Res} (d : β → V) (e : α → V) (g : β → α → β) (xs : List α) (b : β)
    (h : ∀ b, ∀ x ∈ xs, f (d b) (e x) = .ok (d (g b x))) : foldR f (d b) (xs.map e) = .ok (d (xs.foldl g b)) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, foldR, h b x (by simp), ok_bind, List.foldl_cons]
    exact ih _ fun b y hy => h b y (by simp [hy])

theorem insertBy_map (k : α → Int) (e : α → V) (x : α) (xs : List α) :
    insertBy Prod.fst (k x, e x) (xs.map fun x => (k x, e x)) = (insertBy k x xs).map fun x => (k x, e x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, insertBy]; split <;> simp [ih]
theorem sortBy_map (k : α → Int) (e : α → V) (xs : List α) :
    (sortBy Prod.fst (xs.map fun x => (k x, e x))).map Prod.snd = (sortBy k xs).map e := by
  have : sortBy Prod.fst (xs.map fun x => (k x, e x)) = (sortBy k xs).map fun x => (k x, e x) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, sortBy, ih, insertBy_map]
  simp [this, Function.comp_def]

theorem uniqBy_map (e : α → β) (s : α → α → Bool) (t : β → β → Bool) (h : ∀ a b, t (e a) (e b) = s a b)
    (xs : List α) : uniqBy t (xs.map e) = (uniqBy s xs).map e := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [uniqBy, ih, List.filter_map, Function.comp_def, h]
theorem distinct_str (xs : List String) : distinct (xs.map .str) = .ok ((uniq xs).map .str) := by
  rw [distinct, ite_eq_left (by simp [scalar]), uniqBy_map _ (· == ·)]; · rfl
  · intro a b; simp [sameV]
theorem distinct_enum (t : String) (xs : List String) : distinct (xs.map (.enum t)) = .ok ((uniq xs).map (.enum t)) := by
  rw [distinct, ite_eq_left (by simp [scalar]), uniqBy_map _ (· == ·)]; · rfl
  · intro a b; simp [sameV]
theorem has_enum (t : String) (xs : List String) (x : String) : has (xs.map (.enum t)) (.enum t x) = xs.contains x := by
  rw [Bool.eq_iff_iff]; simp [has, sameV]

theorem mem_uniq (xs : List String) (x : String) : x ∈ uniq xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniq, uniqBy]
  | cons y ys ih =>
    simp only [uniq] at ih
    simp only [uniq, uniqBy, List.mem_cons, List.mem_filter, ih]
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
theorem uniq_nodup (xs : List String) : (uniq xs).Nodup := by
  induction xs with
  | nil => simp [uniq, uniqBy]
  | cons y ys ih =>
    simp only [uniq, uniqBy, List.nodup_cons]
    exact ⟨by simp, List.Nodup.sublist List.filter_sublist ih⟩
theorem uniqBy_length_le (xs : List String) : (uniqBy (· == ·) xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [uniqBy]
  | cons y ys ih => simp only [uniqBy, List.length_cons]; have := List.length_filter_le (fun z => !y == z) (uniqBy (· == ·) ys); omega

/-- `xs.distinct.size == xs.size` -/
theorem distinct_size (xs : List String) : (((uniq xs).length : Int) == (xs.length : Int)) = decide xs.Nodup := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Int.natCast_inj, decide_eq_true_eq]
  constructor
  · induction xs with
    | nil => simp
    | cons y ys ih =>
      intro h
      simp only [uniq, uniqBy, List.length_cons] at h
      have h1 := List.length_filter_le (fun z => !y == z) (uniqBy (· == ·) ys)
      have h2 := uniqBy_length_le ys
      have h3 : (uniqBy (· == ·) ys).length = ys.length := by omega
      have h4 : (List.filter (fun z => !y == z) (uniqBy (· == ·) ys)).length = (uniqBy (· == ·) ys).length := by omega
      rw [List.length_filter_eq_length_iff] at h4
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h3⟩
      simpa using h4 y ((mem_uniq ys y).mpr hm)
  · induction xs with
    | nil => simp [uniq, uniqBy]
    | cons y ys ih =>
      intro h
      obtain ⟨hy, hn⟩ := List.nodup_cons.mp h
      have := ih hn
      simp only [uniq] at this
      simp only [uniq, uniqBy, List.length_cons]
      rw [List.filter_eq_self.mpr, this]
      intro z hz
      have : z ∈ ys := (mem_uniq ys z).mp hz
      simp; rintro rfl; exact hy this
/-- `xs.filter(p).size == xs.size` -/
theorem filter_size (p : α → Bool) (xs : List α) : (((xs.filter p).length : Int) == (xs.length : Int)) = xs.all p := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Int.natCast_inj, List.length_filter_eq_length_iff, List.all_eq_true]
/-- `xs.flatMap(f).size == xs.size` for a function to `Option` -/
theorem flatMap_size (f : α → Option β) (xs : List α) :
    (((xs.filterMap f).length : Int) == (xs.length : Int)) = xs.all fun x => (f x).isSome := by
  have le : ∀ ys : List α, (ys.filterMap f).length ≤ ys.length := fun ys => List.length_filterMap_le f ys
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Bool.eq_iff_iff] at ih ⊢
    have := le xs
    simp only [beq_iff_eq, Int.natCast_inj, List.filterMap_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
    cases h : f x with
    | none => simp; omega
    | some y => simp [ih]
theorem find_isSome (p : α → Bool) (xs : List α) : (xs.find? p).isSome = xs.any p := by
  rw [Bool.eq_iff_iff]; simp
/-! ## What each source function returns

`run W (n+k) f args` is the source function `f` on `args`, for any `n`. -/

section
variable (W : World) (n : Nat)

theorem run_def {f : String} {ps b : S} (h : look f prog = some (ps, b)) (vs : List V) :
    run W (n+1) f vs = match bindPs ps vs with | some ρ => eval W (run W n) b ρ | none => stuck := by
  simp only [run, h]
theorem run_lib (f : String) (h : look f prog = none) (vs : List V) : run W (n+1) f vs = builtin f vs := by
  simp only [run, h]
theorem lib_Seq : run W (n+1) "Seq" [] = .ok (.obj "Seq") := by rw [run_lib W n _ (by krfl)]; rfl
theorem lib_Time : run W (n+1) "Time" [] = .ok (.obj "Time") := by rw [run_lib W n _ (by krfl)]; rfl
theorem lib_Thrift : run W (n+1) "Thrift" [] = .ok (.obj "Thrift") := by rw [run_lib W n _ (by krfl)]; rfl
theorem lib_Snowflake : run W (n+1) "Snowflake" [] = .ok (.obj "Snowflake") := by rw [run_lib W n _ (by krfl)]; rfl
theorem lib_Json : run W (n+1) "Json" [] = .ok (.obj "Json") := by rw [run_lib W n _ (by krfl)]; rfl
theorem lib_Set (vs : List V) : run W (n+1) "Set" vs = (distinct vs).map .set := by
  rw [run_lib W n _ (by krfl)]; rfl

theorem lib_None : run W (n+1) "None" [] = .ok .none := by rw [run_lib W n _ (by krfl)]; rfl

theorem prop_ok :
    (∀ (vs : List V), prop W (.list vs) "size" = .ok (.int vs.length)) ∧
    (∀ (vs : List V), prop W (.list vs) "nonEmpty" = .ok (.bool !vs.isEmpty)) ∧
    (∀ (vs : List V), prop W (.list vs) "isEmpty" = .ok (.bool vs.isEmpty)) ∧
    (∀ (vs : List V), prop W (.list vs) "distinct" = (distinct vs).map .list) ∧
    (∀ (vs : List V), prop W (.list vs) "toSet" = (distinct vs).map .set) ∧
    (∀ (vs : List V), prop W (.set vs) "nonEmpty" = .ok (.bool !vs.isEmpty)) ∧
    (∀ (vs : List V), prop W (.set vs) "toSeq" = .ok (.list vs)) ∧
    (∀ (i : Int), prop W (.int i) "days" = .ok (.dur (i * day))) ∧
    (∀ (i : Int), prop W (.time i) "inSeconds" = .ok (.int (i / second))) ∧
    (∀ (s : String), prop W (.str s) "toLowerCase" = .ok (.str (W.lower s))) ∧
    (∀ (s : String), prop W (.str s) "nonEmpty" = .ok (.bool (s != ""))) ∧
    prop W (.obj "Time") "now" = .ok (.time W.now) ∧
    prop W (.obj "Seq") "empty" = .ok (.list []) ∧
    prop W (.obj "Thrift") "enumArms" = .ok (.obj "enumArms") ∧
    prop W (.obj "Json") "parser" = .ok (.obj "parser") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
theorem prop_opt (e : α → V) (o : Option α) : prop W (encOpt e o) "nonEmpty" = .ok (.bool o.isSome) := by cases o <;> rfl
theorem prop_head (e : α → V) (xs : List α) : prop W (.list (xs.map e)) "headOption" = .ok (encOpt e xs.head?) := by
  cases xs <;> rfl
theorem prop_sel (s : Selector) : prop W (encSel s) "anyOf" = .ok (encStrs s.anyOf) ∧
    prop W (encSel s) "allOf" = .ok (encStrs s.allOf) := ⟨rfl, rfl⟩
theorem prop_cond (c : Cond) : prop W (encCond c) "windowSize" = .ok (.int c.window) ∧
    prop W (encCond c) "minimumMatchingPosts" = .ok (.int c.minimum) ∧
    prop W (encCond c) "maxPostAgeDays" = .ok (.int c.age) ∧ prop W (encCond c) "mediaOnly" = .ok (encOpt .bool c.media) ∧
    prop W (encCond c) "postLabels" = .ok (encSel c.labels) := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem prop_group (g : List Cond) : prop W (encGroup g) "allOf" = .ok (.list (g.map encCond)) := rfl
theorem prop_excl (e : Excl) : prop W (encExcl e) "nsfwUser" = .ok (.bool e.nsfwUser) ∧
    prop W (encExcl e) "nsfwAdmin" = .ok (.bool e.nsfwAdmin) ∧
    prop W (encExcl e) "highPageRankOrGreyBadge" = .ok (encOpt .bool e.credible) ∧
    prop W (encExcl e) "userLabels" = .ok (encStrs e.labels) := ⟨rfl, rfl, rfl, rfl⟩
theorem prop_rule (r : Rule) : prop W (encRule r) "id" = .ok (.str r.id) ∧
    prop W (encRule r) "enabled" = .ok (.bool r.enabled) ∧ prop W (encRule r) "triggerPostLabels" = .ok (encStrs r.triggers) ∧
    prop W (encRule r) "maxTriggerPostAgeDays" = .ok (.int r.triggerAge) ∧
    prop W (encRule r) "condition" = .ok (.rcd [("anyOf", .list (r.groups.map encGroup))]) ∧
    prop W (encRule r) "applyUserLabel" = .ok (.str r.label) ∧ prop W (encRule r) "userLabelTtlDays" = .ok (.int r.ttl) ∧
    prop W (encRule r) "exclusions" = .ok (encExcl r.excl) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem prop_groups (gs : List (List Cond)) :
    prop W (.rcd [("anyOf", .list (gs.map encGroup))]) "anyOf" = .ok (.list (gs.map encGroup)) := rfl
theorem prop_config (rs : List Rule) : prop W (encConfig rs) "rules" = .ok (encRules rs) := rfl
theorem prop_user (u : User) : prop W (encUser u) "nsfwUser" = .ok (.bool u.nsfwUser) ∧
    prop W (encUser u) "nsfwAdmin" = .ok (.bool u.nsfwAdmin) ∧
    prop W (encUser u) "highPageRankOrGreyBadge" = .ok (.bool u.credible) ∧
    prop W (encUser u) "userLabels" = .ok (.set (u.labels.map .str)) := ⟨rfl, rfl, rfl, rfl⟩
theorem prop_post (p : Post) : prop W (encPost p) "tweetId" = .ok (.int p.id) ∧
    prop W (encPost p) "labels" = .ok (.set (p.labels.map postLabel)) ∧
    prop W (encPost p) "hasMedia" = .ok (.bool p.media) := ⟨rfl, rfl, rfl⟩
theorem prop_output (o : String × Int) : prop W (encOutput o) "labelValue" = .ok (userLabel o.1) := rfl

theorem inst_ok :
    (∀ (T : S), inst W (.list []) T = .ok (.list [])) ∧
    (∀ (t : String), inst W (.obj "enumArms") (.cons (.ty t .nil) .nil) = .ok (.list ((W.arms t).map (.enum t)))) ∧
    (∀ (t : String), inst W (.obj "parser") (.cons (.ty t .nil) .nil) = .ok (.tup (.obj "parser") (.str t))) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> rfl
theorem meth_ok :
    (∀ (vs : List V) (i : Int), meth W (.list vs) "take" [.int i] = .ok (.list (vs.take i.toNat))) ∧
    (∀ (us : List V) (vs : List V), meth W (.set vs) "intersect" [.set us] = .ok (.set (vs.filter (has us)))) ∧
    (∀ (vs : List V) (t : String) (l : String), meth W (.set vs) "contains" [.enum t l] = .ok (.bool (has vs (.enum t l)))) ∧
    (∀ (i : Int) (d : Int), meth W (.time i) "minus" [.dur d] = .ok (.time (i - d))) ∧
    (∀ (s : String), meth W (.str s) "replaceAll" [.str "_", .str ""] = .ok (.str (strip s))) ∧
    (∀ (t : String) (l : String), meth W (.obj "Thrift") "labelOfEnum" [.enum t l] = .ok (.str l)) ∧
    (∀ (i : Int), meth W (.obj "Snowflake") "getTime" [.int i] = .ok (encOpt .time (W.created i))) ∧
    (∀ (s : String) (t : String), meth W (.tup (.obj "parser") (.str t)) "parse" [.str s] =
      (match W.json t s with | some v => .ok v | none => .error .raised)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> try rfl
  rename_i i; show Except.ok _ = _; cases W.created i <;> rfl
theorem meth_getOrElse (e : α → V) (o : Option α) (x : α) :
    meth W (encOpt e o) "getOrElse" [e x] = .ok (e (o.getD x)) := by cases o <;> rfl
theorem getOrElse_bool (o : Option Bool) (b : Bool) :
    meth W (encOpt .bool o) "getOrElse" [.bool b] = .ok (.bool (o.getD b)) := meth_getOrElse W .bool o b
theorem getOrElse_int (o : Option Int) (b : Int) :
    meth W (encOpt .int o) "getOrElse" [.int b] = .ok (.int (o.getD b)) := meth_getOrElse W .int o b
theorem getOrElse_time (o : Option Int) (b : Int) :
    meth W (encOpt .time o) "getOrElse" [.time b] = .ok (.time (o.getD b)) := meth_getOrElse W .time o b

omit W n in
theorem arith_ok :
    (∀ (a : Int) (b : Int), arith "<" (.int a) (.int b) = .ok (.bool (decide (a < b)))) ∧
    (∀ (a : Int) (b : Int), arith "<=" (.int a) (.int b) = .ok (.bool (decide (a ≤ b)))) ∧
    (∀ (a : Int) (b : Int), arith ">" (.int a) (.int b) = .ok (.bool (decide (b < a)))) ∧
    (∀ (a : Int) (b : Int), arith ">=" (.int a) (.int b) = .ok (.bool (decide (b ≤ a)))) ∧
    (∀ (a : Int) (b : Int), arith "==" (.int a) (.int b) = .ok (.bool (a == b))) ∧
    (∀ (a : Int) (b : Int), arith "*" (.int a) (.int b) = int32 (a * b)) ∧
    (∀ (us : List V) (vs : List V), arith "++" (.list us) (.list vs) = .ok (.list (us ++ vs))) ∧
    (∀ (s : String) (t : String), arith "==" (.str s) (.str t) = .ok (.bool (s == t))) ∧
    (∀ (s : String) (t : String) (u : String), arith "==" (.enum u s) (.enum u t) = .ok (.bool (s == t))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> try rfl
  simp [arith, eqR, sameV, map_ok]
omit W n in
theorem high_ok (f : V → Res) (vs : List V) :
    high "filter" f (.list vs) = (filterR f vs).map .list ∧ high "exists" f (.list vs) = (existsR f vs).map .bool ∧
    high "exists" f (.set vs) = (existsR f vs).map .bool ∧ high "find" f (.list vs) = findR f vs ∧
    high "map" f (.list vs) = (mapR f vs).map .list ∧ high "flatMap" f (.list vs) = (flatR f vs).map .list ∧
    high "sortBy" f (.list vs) = (keysR f vs).map fun ks => .list ((sortBy Prod.fst ks).map Prod.snd) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Evaluate concrete syntax. -/
macro "ev" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [
  eval, bindP, bindPs, get, ok_bind, map_ok, pure_ok, andR_ok, orR_ok, prop_ok, prop_opt, prop_sel, prop_cond,
  prop_group, prop_excl, prop_rule, prop_groups, prop_config, prop_user, prop_post, prop_output, inst_ok, meth_ok,
  getOrElse_bool, getOrElse_int, getOrElse_time, arith_ok, high_ok,
  Int.cast_ofNat_Int, Int.natCast_zero, Int.natCast_one, Option.map_some, Option.map_none, Option.bind_some, Option.bind_none,
  lib_Seq, lib_Time, lib_Thrift, lib_Snowflake, lib_Json, lib_Set, lib_None,
  List.length_map, List.isEmpty_map, String.reduceEq, reduceIte, $xs,*])

theorem normalizeLabel_source (s : String) : run W (n+1) "normalizeLabel" [.str s] = .ok (.str (norm W s)) := by
  rw [run_def W n normalizeLabel.look]; ev []; rfl
theorem labelsEqual_source (a b : String) :
    run W (n+2) "labelsEqual" [.str a, .str b] = .ok (.bool (same W a b)) := by
  rw [run_def W _ labelsEqual.look]; ev [normalizeLabel_source]; rfl
theorem isRecentPost_source (id age : Int) :
    run W (n+2) "isRecentPost" [.int id, .int age] = .ok (.bool (recent W id age)) := by
  rw [run_def W _ isRecentPost.look]
  ev []; rfl
theorem safetyLabelFromConfig_source (l : String) : run W (n+3) "safetyLabelFromConfig" [.str l] =
    .ok (encOpt postLabel (postArm W l)) := by
  rw [run_def W _ safetyLabelFromConfig.look]; ev []
  rw [findR_map _ (same W · l)]; · rfl
  intro a _; ev [labelsEqual_source]
theorem allowedApplyUserLabels_source : run W (n+2) "allowedApplyUserLabels" [] =
    .ok (.set (["POSSIBLY_NSFW_ACCOUNT", "NSFW_HIGH_PRECISION"].map .str)) := by
  rw [run_def W _ allowedApplyUserLabels.look]; ev []; rfl
theorem userLabelFromConfig_source (l : String) : run W (n+3) "userLabelFromConfig" [.str l] =
    .ok (encOpt userLabel (applyArm W l)) := by
  rw [run_def W _ userLabelFromConfig.look]; ev [allowedApplyUserLabels_source]
  rw [existsR_map _ (same W · l), findR_map _ (same W · l)]
  · simp only [map_ok, ok_bind, applyArm, allowed, List.any_cons, List.any_nil, Bool.or_false]
    by_cases h : (same W "POSSIBLY_NSFW_ACCOUNT" l || same W "NSFW_HIGH_PRECISION" l) = true
    · simp only [h, reduceIte]; rfl
    · simp only [h, Bool.false_eq_true, reduceIte]; rfl
  all_goals intro a _; ev [labelsEqual_source]
theorem isKnownUserLabel_source (l : String) :
    run W (n+3) "isKnownUserLabel" [.str l] = .ok (.bool (userArm W l).isSome) := by
  rw [run_def W _ isKnownUserLabel.look]; ev []
  rw [existsR_map _ (same W · l)]
  · rw [map_ok, userArm, find_isSome]
  · intro a _; ev [labelsEqual_source]
theorem parseSafetyLabels_source (ls : List String) : run W (n+4) "parseSafetyLabels" [encStrs ls] =
    .ok (.list ((ls.filterMap (postArm W)).map postLabel)) := by
  rw [run_def W _ parseSafetyLabels.look]; ev []
  rw [flatR_map _ (postArm W) postLabel]; · rfl
  intro a _; ev [safetyLabelFromConfig_source]

theorem triggeredRules_source (rs : List Rule) (event : String) (id : Int) :
    run W (n+3) "triggeredRules" [encRules rs, .str event, .int id] = .ok (encRules (triggered W rs event id)) := by
  rw [run_def W _ triggeredRules.look]; ev []
  rw [filterR_map encRule fun r => r.enabled && r.triggers.any (same W · event) && recent W id r.triggerAge]; · rfl
  intro r _; ev [isRecentPost_source]
  rw [existsR_map _ (same W · event)]; · ev []
  intro a _; ev [labelsEqual_source]
theorem isExcluded_source (r : Rule) (u : User) :
    run W (n+3) "isExcluded" [encRule r, encUser u] = .ok (.bool (excluded W r u)) := by
  rw [run_def W _ isExcluded.look]; ev []
  rw [existsR_map _ fun l => u.labels.any (same W l ·)]
  · ev []; rfl
  intro a _; rw [existsR_map _ (same W a ·)]; · rfl
  intro b _; ev [labelsEqual_source]

theorem isMediaOnly_source (c : Cond) : run W (n+1) "isMediaOnly" [encCond c] = .ok (.bool (mediaOnly c)) := by
  rw [run_def W _ isMediaOnly.look]; ev []; rfl
theorem allConditions_source (rs : List Rule) :
    run W (n+2) "allConditions" [encRules rs] = .ok (.list ((conds rs).map encCond)) := by
  have inner : ∀ (gs : List (List Cond)) (a : List Cond), gs.foldl (· ++ ·) a = a ++ gs.flatten := by
    intro gs; induction gs with
    | nil => simp
    | cons g gs ih => simp [ih]
  have outer : ∀ (rs : List Rule) (a : List Cond),
      rs.foldl (fun a r => r.groups.foldl (· ++ ·) a) a = a ++ conds rs := by
    intro rs; induction rs with
    | nil => simp [conds]
    | cons r rs ih => intro a; rw [List.foldl_cons, ih, inner]; simp [conds]
  rw [run_def W _ allConditions.look]; ev []
  rw [show V.list [] = (fun cs : List Cond => V.list (cs.map encCond)) [] from rfl,
    foldR_map (fun cs : List Cond => V.list (cs.map encCond)) encRule fun a r => r.groups.foldl (· ++ ·) a]
  · rw [outer]; rfl
  intro a r _; ev []
  rw [foldR_map (fun cs : List Cond => V.list (cs.map encCond)) encGroup (· ++ ·)]
  intro b g _; ev []; simp

/-- Window sizes whose negation and fourfold fit in 32 bits. Every valid rule has these. -/
def Small (rs : List Rule) : Prop := ∀ c ∈ conds rs, c.window < 536870912

theorem maxWindowSize_source (rs : List Rule) (h : Small rs) :
    run W (n+3) "maxWindowSize" [encRules rs] = .ok (.int (maxWindow rs)) := by
  rw [run_def W _ maxWindowSize.look]; ev [allConditions_source]
  rw [mapR_map encCond (fun c => .int c.window)]
  · rw [show (conds rs).map (fun c => V.int c.window) = ((conds rs).map Cond.window).map V.int by simp]
    ev []; rw [filterR_map _ (0 < ·)]
    · ev []; rw [keysR_map _ (fun x => -x)]
      · ev []; rw [sortBy_map]; ev [prop_head]; rfl
      · intro x hx; ev []
        simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at hx
        obtain ⟨⟨c, hc, rfl⟩, hp⟩ := hx; have := h c hc
        rw [int32, ite_eq_left (by omega)]
    · intro x _; ev []
  · intro c _; ev []
theorem mediaOnlyScanMultiplier_source : run W (n+1) "mediaOnlyScanMultiplier" [] = .ok (.int 4) := by
  rw [run_def W _ mediaOnlyScanMultiplier.look]; rfl
theorem maxScanSize_source (rs : List Rule) (h : Small rs) (h0 : ∀ c ∈ conds rs, 0 < c.window) :
    run W (n+3) "maxScanSize" [encRules rs] = .ok (.int (maxScan rs)) := by
  rw [run_def W _ maxScanSize.look]; ev [allConditions_source]
  rw [mapR_map encCond (fun c => .int (scan c))]
  · rw [show (conds rs).map (fun c => V.int (scan c)) = ((conds rs).map scan).map V.int by simp]
    ev []; rw [filterR_map _ (0 < ·)]
    · ev []; rw [keysR_map _ (fun x => -x)]
      · ev []; rw [sortBy_map]; ev [prop_head]; rfl
      · intro x hx; ev []
        simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at hx
        obtain ⟨⟨c, hc, rfl⟩, hp⟩ := hx; have := h c hc
        have : scan c = c.window ∨ scan c = c.window * 4 := by unfold scan; split <;> simp
        rw [int32, ite_eq_left (by omega)]
    · intro x _; ev []
  · intro c hc
    have := h c hc; have := h0 c hc
    ev [isMediaOnly_source, mediaOnlyScanMultiplier_source]
    cases hm : mediaOnly c <;> simp only [scan, hm, reduceIte, Bool.false_eq_true]
    rw [int32, ite_eq_left (by omega)]
theorem needsMediaLookup_source (rs : List Rule) :
    run W (n+3) "needsMediaLookup" [encRules rs] = .ok (.bool ((conds rs).any mediaOnly)) := by
  rw [run_def W _ needsMediaLookup.look]; ev [allConditions_source]
  rw [existsR_map encCond mediaOnly]; · rfl
  intro c _; ev [isMediaOnly_source]

theorem isValidPostLabelSelector_source (s : Selector) :
    run W (n+5) "isValidPostLabelSelector" [encSel s] = .ok (.bool (validSelector W s)) := by
  rw [run_def W _ isValidPostLabelSelector.look]; ev [distinct_str]
  rw [← List.map_append]
  ev [parseSafetyLabels_source, distinct_size, flatMap_size]
  rfl
theorem limits_source : run W (n+1) "maxConfiguredRules" [] = .ok (.int 10) ∧
    run W (n+1) "maxConditionGroups" [] = .ok (.int 10) ∧ run W (n+1) "maxConditionsPerGroup" [] = .ok (.int 10) ∧
    run W (n+1) "maxConfiguredWindowSize" [] = .ok (.int 10) ∧
    run W (n+1) "maxConfiguredMinimumMatchingPosts" [] = .ok (.int 11) ∧
    run W (n+1) "maxConfiguredPostAgeDays" [] = .ok (.int 60) ∧
    run W (n+1) "maxConfiguredUserLabelTtlDays" [] = .ok (.int 7) := by
  rw [run_def W _ maxConfiguredRules.look, run_def W _ maxConditionGroups.look, run_def W _ maxConditionsPerGroup.look,
    run_def W _ maxConfiguredWindowSize.look, run_def W _ maxConfiguredMinimumMatchingPosts.look,
    run_def W _ maxConfiguredPostAgeDays.look, run_def W _ maxConfiguredUserLabelTtlDays.look]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem isValidPostLabelCount_source (c : Cond) :
    run W (n+6) "isValidPostLabelCount" [encCond c] = .ok (.bool (validCond W c)) := by
  rw [run_def W _ isValidPostLabelCount.look]; ev [limits_source, isValidPostLabelSelector_source]; rfl
theorem isValidRule_source (r : Rule) : run W (n+7) "isValidRule" [encRule r] = .ok (.bool (validRule W r)) := by
  rw [run_def W _ isValidRule.look]
  ev [limits_source, distinct_str, distinct_size, parseSafetyLabels_source, flatMap_size, userLabelFromConfig_source]
  rw [filterR_map encGroup (validGroup W), filterR_map _ (fun l => (userArm W l).isSome)]
  · ev [distinct_size, filter_size]; rfl
  · intro l _; ev [isKnownUserLabel_source]
  · intro g _; ev [limits_source]; rw [filterR_map encCond (validCond W)]
    · ev [filter_size]; rfl
    · intro c _; ev [isValidPostLabelCount_source]
theorem validRules_source (rs : List Rule) :
    run W (n+8) "validRules" [encRules rs] = .ok (encRules (validRules W rs)) := by
  rw [run_def W _ validRules.look]; ev []
  rw [filterR_map encRule (validRule W), mapR_map encRule (fun r => .str r.id)]
  · rw [show rs.map (fun r => V.str r.id) = (rs.map Rule.id).map V.str by simp]
    ev [limits_source, distinct_str]
    rw [← List.length_map (f := Rule.id), distinct_size, List.length_map, filter_size]
    unfold validRules; split
    · rename_i h; simp only [Bool.and_eq_true] at h
      rw [List.filter_eq_self.mpr (List.all_eq_true.mp h.2)]
    · rfl
  · intro r _; ev []
  · intro r _; ev [isValidRule_source]

theorem matchesPostLabelSelector_source (labels : List String) (s : Selector) :
    run W (n+5) "matchesPostLabelSelector" [.set (labels.map postLabel), encSel s] =
      .ok (.bool (selects W s labels)) := by
  rw [run_def W _ matchesPostLabelSelector.look]
  ev [parseSafetyLabels_source, flatMap_size, distinct_enum]
  rw [filterR_map _ labels.contains]
  · ev [filter_size]
    rw [selects]; congr 3
    · congr 2
      rw [Bool.eq_iff_iff]; simp [has_enum, mem_uniq, List.filter_map]
  · intro l _; ev [has_enum]
theorem matchesPostLabelCount_source (c : Cond) (ps : List Post) :
    run W (n+6) "matchesPostLabelCount" [encCond c, encPosts ps] = .ok (.bool (fires W c ps)) := by
  rw [run_def W _ matchesPostLabelCount.look]; ev [isMediaOnly_source]
  rw [filterR_map encPost Post.media]
  · cases h : mediaOnly c <;> ev [Bool.false_eq_true] <;> rw [← List.map_take, filterR_map encPost
      fun p => recent W p.id c.age && selects W c.labels p.labels]
    · ev []; simp only [fires, counted, seen, h, reduceIte, Bool.false_eq_true]
    · intro p _; ev [isRecentPost_source, matchesPostLabelSelector_source]
    · ev []; simp only [fires, counted, seen, h, reduceIte]
    · intro p _; ev [isRecentPost_source, matchesPostLabelSelector_source]
  · intro p _; ev []
theorem matchesRule_source (r : Rule) (ps : List Post) :
    run W (n+7) "matchesRule" [encRule r, encPosts ps] = .ok (.bool (ruleFires W r ps)) := by
  rw [run_def W _ matchesRule.look]; ev []
  rw [existsR_map encGroup fun g => !g.isEmpty && g.all fun c => fires W c ps]; · ev []; rfl
  intro g _; ev []; rw [filterR_map encCond (fires W · ps)]
  · ev [filter_size]
  · intro c _; ev [matchesPostLabelCount_source]

theorem matchingOutputs_source (rs : List Rule) (ps : List Post)
    (h : ∀ r ∈ rs, -2147483648 < r.ttl ∧ r.ttl ≤ 2147483647) :
    run W (n+8) "matchingOutputs" [encRules rs, encPosts ps] = .ok (.list ((outputs W rs ps).map encOutput)) := by
  let pair : String × Int → V := fun o => .tup (userLabel o.1) (.int o.2)
  rw [run_def W _ matchingOutputs.look]; ev []
  rw [filterR_map encRule (ruleFires W · ps)]
  · ev []
    rw [flatR_map encRule (fun r => (applyArm W r.label).map (·, r.ttl)) pair]
    · ev []
      rw [show (rs.filter (ruleFires W · ps)).filterMap _ = hits W rs ps from rfl,
        mapR_map pair (fun o => userLabel o.1)]
      · rw [show (hits W rs ps).map (fun o => userLabel o.1) = ((hits W rs ps).map Prod.fst).map userLabel by simp]
        ev [distinct_enum]
        rw [mapR_map _ fun l => encOutput (l, top (((hits W rs ps).filter (·.1 == l)).map Prod.snd))]
        · ev []; simp [outputs, Function.comp_def]
        · intro l _; rw [filterR_map pair (·.1 == l)]
          · ev []; rw [mapR_map pair (fun o => .int o.2)]
            · rw [show ((hits W rs ps).filter (·.1 == l)).map (fun o => V.int o.2) =
                (((hits W rs ps).filter (·.1 == l)).map Prod.snd).map V.int by simp]
              ev []; rw [keysR_map _ (fun x => -x)]
              · ev []; rw [sortBy_map]; ev [prop_head]; rfl
              · intro d hd; ev []
                simp only [hits, List.mem_map, List.mem_filter, List.mem_filterMap, Option.map_eq_some_iff] at hd
                obtain ⟨_, ⟨⟨r, ⟨hr, _⟩, _, _, rfl⟩, _⟩, rfl⟩ := hd
                have := h r hr; rw [int32, ite_eq_left (by simp only; omega)]
            · intro o _; ev [pair]
          · intro o _; ev [pair]
      · intro o _; ev [pair]
    · intro r _; ev [userLabelFromConfig_source]; cases applyArm W r.label <;> rfl
  · intro r _; ev [matchesRule_source]
end
/-! ## Validation -/

section
variable (W : World)

theorem validCond_bounds {c : Cond} (h : validCond W c = true) :
    0 < c.window ∧ c.window ≤ 10 ∧ 0 < c.minimum ∧ c.minimum ≤ 11 ∧ 0 < c.age ∧ c.age ≤ 60 ∧
      validSelector W c.labels = true := by
  simp only [validCond, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h; exact ⟨a, b, c, d, e, f, g⟩
theorem validRule_parts {r : Rule} (h : validRule W r = true) :
    0 < r.triggerAge ∧ r.triggerAge ≤ 60 ∧ 0 < r.ttl ∧ r.ttl ≤ 7 ∧ (applyArm W r.label).isSome = true ∧
      ∀ g ∈ r.groups, g ≠ [] ∧ ∀ c ∈ g, validCond W c = true := by
  simp only [validRule, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, a⟩, b⟩, g⟩, l⟩, t⟩, t'⟩, _⟩ := h
  refine ⟨a, b, t, t', l, fun x hx => ?_⟩
  have := List.all_eq_true.mp g.2 x hx
  simp only [validGroup, Bool.and_eq_true, List.all_eq_true] at this
  exact ⟨by rintro rfl; simp at this, this.2⟩

/-- The whole list is used or none of it is. -/
theorem validRules_eq (rs : List Rule) : validRules W rs = rs ∨ validRules W rs = [] := by
  unfold validRules; split <;> simp
theorem mem_validRules {rs : List Rule} {r : Rule} (h : r ∈ validRules W rs) :
    r ∈ rs ∧ validRule W r = true := by
  unfold validRules at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, List.all_eq_true] at hc; exact ⟨h, hc.2 r h⟩
  · simp at h
/-- One invalid rule turns every rule off, even if the invalid one is disabled. -/
theorem invalid_rule_disables_all (rs : List Rule) (r : Rule) (hr : r ∈ rs) (h : validRule W r = false) :
    validRules W rs = [] ∧ validRule W { r with enabled := false } = false := by
  refine ⟨?_, h⟩
  have : rs.all (validRule W) = false := List.all_eq_false.mpr ⟨r, hr, by simp [h]⟩
  simp [validRules, this]
theorem mem_conds {rs : List Rule} {c : Cond} : c ∈ conds rs ↔ ∃ r ∈ rs, ∃ g ∈ r.groups, c ∈ g := by
  simp [conds]
theorem conds_valid {rs : List Rule} (h : ∀ r ∈ rs, validRule W r = true) : ∀ c ∈ conds rs, validCond W c = true := by
  intro c hc; obtain ⟨r, hr, g, hg, hc⟩ := mem_conds.mp hc
  exact ((validRule_parts W (h r hr)).2.2.2.2.2 g hg).2 c hc

/-! ## Selectors and age -/

/-- A valid selector matches when the post has one of `anyOf` (if there are any) and all of `allOf`. -/
theorem selects_iff (s : Selector) (labels : List String) (h : validSelector W s = true) :
    selects W s labels = true ↔
      (s.anyOf = [] ∨ ∃ l ∈ s.anyOf, ∃ a ∈ labels, postArm W l = some a) ∧
      ∀ l ∈ s.allOf, ∃ a ∈ labels, postArm W l = some a := by
  simp only [validSelector, Bool.and_eq_true, List.all_append, List.all_eq_true] at h
  obtain ⟨⟨⟨hn, _⟩, _⟩, h1, h2⟩ := h
  have hn : (!s.anyOf.isEmpty || !s.allOf.isEmpty) = true := by
    revert hn; cases s.anyOf <;> cases s.allOf <;> simp
  simp only [selects, hn, List.all_eq_true.mpr h1, List.all_eq_true.mpr h2, Bool.true_and, Bool.and_eq_true,
    Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, List.contains_iff_mem, List.mem_filterMap, List.all_eq_true]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨a.imp id fun ⟨x, hx, l, hl, e⟩ => ⟨l, hl, x, hx, e⟩, fun l hl => ?_⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h2 l hl)
    exact ⟨x, b x ⟨l, hl, hx⟩, hx⟩
  · rintro ⟨a, b⟩
    refine ⟨a.imp id fun ⟨l, hl, x, hx, e⟩ => ⟨x, hx, l, hl, e⟩, ?_⟩
    rintro x ⟨l, hl, e⟩; obtain ⟨y, hy, e'⟩ := b l hl
    rw [e] at e'; cases e'; exact hy

/-- The age limit is inclusive and compares whole seconds. -/
theorem recent_iff (id age t : Int) (h : W.created id = some t) :
    recent W id age = true ↔ 0 < age ∧ W.now / second - age * 86400 ≤ t / second := by
  have : (W.now - age * day) / second = W.now / second - age * 86400 := by
    simp only [day, second]; omega
  simp [recent, h, this]
/-- An ID with no creation time counts as new. -/
theorem recent_unknown (id age : Int) (h : W.created id = none) (ha : 0 < age) :
    recent W id age = true := by
  have : 0 ≤ age * day := Int.mul_nonneg (by omega) (by decide)
  simp only [recent, h, ha, Option.getD_none, decide_true, Bool.true_and, decide_eq_true_eq]
  exact Int.ediv_le_ediv (by decide) (by omega)

/-! ## Thresholds -/

/-- A condition fires exactly when enough posts in its window count. -/
theorem fires_iff (c : Cond) (ps : List Post) :
    fires W c ps = true ↔ 0 < c.window ∧ 0 < c.minimum ∧ c.minimum ≤ ((counted W c ps).length : Int) := by
  simp [fires, and_assoc]
theorem counted_le (c : Cond) (ps : List Post) : (counted W c ps).length ≤ c.window.toNat :=
  Nat.le_trans (List.length_filter_le ..) (by simp only [seen, List.length_take]; omega)
theorem minimum_le_window (c : Cond) (ps : List Post) (h : fires W c ps = true) : c.minimum ≤ c.window := by
  have := (fires_iff W c ps).mp h; have := counted_le W c ps; omega

/-- With `k` matching posts and nothing else, the condition fires from `minimum` on, and only
the first `window` posts count. -/
theorem fires_replicate (c : Cond) (p : Post) (k : Nat) (hw : 0 < c.window) (hm : 0 < c.minimum)
    (hp : p.media = true) (hr : recent W p.id c.age = true) (hs : selects W c.labels p.labels = true) :
    fires W c (List.replicate k p) = true ↔ c.minimum ≤ k ∧ c.minimum ≤ c.window := by
  have : seen c (List.replicate k p) = List.replicate (min c.window.toNat k) p := by
    simp only [seen]; split <;> simp [hp]
  rw [fires_iff, counted, this, List.filter_replicate]
  simp only [hr, hs, Bool.and_self, reduceIte, List.length_replicate]; omega

/-- A post that carries every label a valid selector names matches it. -/
theorem selects_all (s : Selector) (h : validSelector W s = true) :
    selects W s ((s.anyOf ++ s.allOf).filterMap (postArm W)) = true := by
  have hs := h
  simp only [validSelector, Bool.and_eq_true, List.all_append, List.all_eq_true] at h
  obtain ⟨_, h1, h2⟩ := h
  have key : ∀ l ∈ s.anyOf ++ s.allOf, ∃ a ∈ (s.anyOf ++ s.allOf).filterMap (postArm W), postArm W l = some a := by
    intro l hl
    have : (postArm W l).isSome = true := by
      rcases List.mem_append.mp hl with h | h
      · exact h1 l h
      · exact h2 l h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp this
    exact ⟨a, List.mem_filterMap.mpr ⟨l, hl, ha⟩, ha⟩
  refine (selects_iff W s _ hs).mpr ⟨?_, fun l hl => key l (by simp [hl])⟩
  cases ha : s.anyOf with
  | nil => exact .inl rfl
  | cons l r => exact .inr ⟨l, by simp, by have := key l (by simp [ha]); rwa [ha] at this⟩

/-- The validator accepts a condition that can never fire. It can fire exactly when its
minimum is at most its window. -/
theorem can_fire_iff (c : Cond) (h : validCond W c = true) (hid : ∃ id, recent W id c.age = true) :
    (∃ ps, fires W c ps = true) ↔ c.minimum ≤ c.window := by
  constructor
  · rintro ⟨ps, hp⟩; exact minimum_le_window W c ps hp
  · intro hle; obtain ⟨id, hid⟩ := hid
    obtain ⟨hw, _, hm, _, _, _, hs⟩ := validCond_bounds W h
    refine ⟨List.replicate c.minimum.toNat ⟨id, (c.labels.anyOf ++ c.labels.allOf).filterMap (postArm W), true⟩, ?_⟩
    exact (fires_replicate W c _ _ hw hm rfl hid (selects_all W _ hs)).mpr ⟨by omega, hle⟩
/-- The largest minimum the validator accepts is above the largest window it accepts. -/
theorem minimum_eleven_never_fires (c : Cond) (h : validCond W c = true) (h11 : c.minimum = 11) (ps : List Post) :
    fires W c ps = false := by
  have := validCond_bounds W h
  exact Bool.eq_false_iff.mpr fun hf => by have := minimum_le_window W c ps hf; omega

/-- Groups are alternatives. Every condition in a group must fire. -/
theorem ruleFires_iff (r : Rule) (ps : List Post) :
    ruleFires W r ps = true ↔ ∃ g ∈ r.groups, g ≠ [] ∧ ∀ c ∈ g, fires W c ps = true := by
  simp only [ruleFires, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨g, hg, h⟩; exact ⟨List.ne_nil_of_mem hg, g, hg, h⟩
theorem rule_needs_reachable_group (r : Rule) (ps : List Post) (h : ruleFires W r ps = true) :
    ∃ g ∈ r.groups, ∀ c ∈ g, c.minimum ≤ c.window := by
  obtain ⟨g, hg, _, hc⟩ := (ruleFires_iff W r ps).mp h
  exact ⟨g, hg, fun c h => minimum_le_window W c ps (hc c h)⟩

/-! ## Combining rules -/

omit W in
theorem mem_insertBy (k : α → Int) (x y : α) (xs : List α) : y ∈ insertBy k x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertBy]
  | cons z zs ih => simp only [insertBy]; split <;> simp [ih]; grind
omit W in
theorem mem_sortBy (k : α → Int) (y : α) (xs : List α) : y ∈ sortBy k xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortBy]
  | cons z zs ih => simp [sortBy, mem_insertBy, ih]
omit W in
theorem insertBy_sorted (k : α → Int) (x : α) (xs : List α) (h : xs.Pairwise (k · ≤ k ·)) :
    (insertBy k x xs).Pairwise (k · ≤ k ·) := by
  induction xs with
  | nil => simp [insertBy]
  | cons z zs ih =>
    have hz := List.pairwise_cons.mp h
    simp only [insertBy]; split
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, h⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · assumption
      · have := hz.1 y hy; omega
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hz.2⟩
      rcases (mem_insertBy k x y zs).mp hy with rfl | hy
      · omega
      · exact hz.1 y hy
omit W in
theorem sortBy_sorted (k : α → Int) (xs : List α) : (sortBy k xs).Pairwise (k · ≤ k ·) := by
  induction xs with
  | nil => simp [sortBy]
  | cons z zs ih => exact insertBy_sorted k z _ ih
omit W in
/-- `sortBy { x => -x }.headOption` is the maximum. -/
theorem top_spec (xs : List Int) (h : xs ≠ []) : top xs ∈ xs ∧ ∀ x ∈ xs, x ≤ top xs := by
  have hs := sortBy_sorted (fun x : Int => -x) xs
  have hm := fun y => mem_sortBy (fun x : Int => -x) y xs
  cases hl : sortBy (fun x : Int => -x) xs with
  | nil => obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h; have := (hm x).mpr hx; simp [hl] at this
  | cons y ys =>
    rw [hl] at hs hm; have ht : top xs = y := by simp [top, hl]
    rw [ht]; refine ⟨(hm y).mp (by simp), fun x hx => ?_⟩
    rcases List.mem_cons.mp ((hm x).mpr hx) with rfl | hx
    · exact Int.le_refl _
    · have := (List.pairwise_cons.mp hs).1 x hx; omega

theorem mem_hits (rs : List Rule) (ps : List Post) (l : String) (t : Int) :
    (l, t) ∈ hits W rs ps ↔ ∃ r ∈ rs, ruleFires W r ps = true ∧ applyArm W r.label = some l ∧ r.ttl = t := by
  simp only [hits, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨r, ⟨a, b⟩, _, c, rfl, d⟩; exact ⟨r, a, b, c, d⟩
  · rintro ⟨r, a, b, c, d⟩; exact ⟨r, ⟨a, b⟩, l, c, rfl, d⟩
/-- Each label is written at most once. -/
theorem outputs_nodup (rs : List Rule) (ps : List Post) : ((outputs W rs ps).map Prod.fst).Nodup := by
  simp only [outputs, List.map_map, Function.comp_def, List.map_id']; exact uniq_nodup _
/-- A label is written exactly when some rule for it fires, for the longest of those rules' lifetimes. -/
theorem outputs_iff (rs : List Rule) (ps : List Post) (l : String) (t : Int) :
    (l, t) ∈ outputs W rs ps ↔
      (∃ r ∈ rs, ruleFires W r ps = true ∧ applyArm W r.label = some l ∧ r.ttl = t) ∧
      ∀ r ∈ rs, ruleFires W r ps = true → applyArm W r.label = some l → r.ttl ≤ t := by
  have hmem : ∀ x, x ∈ ((hits W rs ps).filter (·.1 == l)).map Prod.snd ↔ (l, x) ∈ hits W rs ps := by
    intro x; simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩; exact h
    · intro h; exact ⟨(l, x), ⟨h, rfl⟩, rfl⟩
  simp only [outputs, List.mem_map, mem_uniq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, ho, rfl⟩, rfl, rfl⟩
    have := top_spec _ (List.ne_nil_of_mem ((hmem b).mpr ho))
    refine ⟨(mem_hits W rs ps _ _).mp ((hmem _).mp this.1), fun r hr hf hl => ?_⟩
    exact this.2 _ ((hmem _).mpr ((mem_hits W rs ps _ _).mpr ⟨r, hr, hf, hl, rfl⟩))
  · rintro ⟨hr, hmax⟩
    have hin := (mem_hits W rs ps l t).mpr hr
    have := top_spec _ (List.ne_nil_of_mem ((hmem t).mpr hin))
    refine ⟨l, ⟨(l, t), hin, rfl⟩, rfl, ?_⟩
    obtain ⟨r, h1, h2, h3, h4⟩ := (mem_hits W rs ps _ _).mp ((hmem _).mp this.1)
    have a := hmax r h1 h2 h3; have b := this.2 t ((hmem t).mpr hin); omega
end
/-! ## Whole configurations -/

section
variable (W : World) (n : Nat)

/-- Text the parser rejects gives no rules. It does not fall back to the published defaults. -/
theorem parseConfig_source (raw : String) (cfg : Option (List Rule))
    (h : W.json "RuleConfig" raw = cfg.map encConfig) :
    run W (n+3) "parseConfig" [.str raw] = .ok (encConfig (cfg.getD [])) := by
  have parser : run W (n+2) "ruleConfigParser" [] = .ok (.tup (.obj "parser") (.str "RuleConfig")) := by
    rw [run_def W _ ruleConfigParser.look]; ev []
  rw [run_def W _ parseConfig.look]
  cases cfg <;> ev [parser, h, Option.getD_none, Option.getD_some] <;> rfl

/-- The rules considered for one event about one account. -/
def eligible (rs : List Rule) (event : String) (id : Int) (u : User) : List Rule :=
  (triggered W (validRules W rs) event id).filter fun r => !excluded W r u

theorem mem_eligible (rs : List Rule) (event : String) (id : Int) (u : User) (r : Rule) :
    r ∈ eligible W rs event id u ↔ r ∈ validRules W rs ∧ r.enabled = true ∧
      (∃ l ∈ r.triggers, same W l event = true) ∧ recent W id r.triggerAge = true ∧ excluded W r u = false := by
  simp only [eligible, triggered, List.mem_filter, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨a, ⟨b, c⟩, d⟩, e⟩; exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨a, ⟨b, c⟩, d⟩, e⟩
theorem eligible_valid (rs : List Rule) (event : String) (id : Int) (u : User) :
    ∀ r ∈ eligible W rs event id u, validRule W r = true := fun r hr =>
  (mem_validRules W ((mem_eligible W rs event id u r).mp hr).1).2

/-- Posts as `evaluateForTest` builds them: label names, whether there is media, ID 0. -/
def testPosts (xs : List (List String × Bool)) : List Post :=
  xs.map fun x => ⟨0, uniq (x.1.filterMap (postArm W)), x.2⟩

omit n in
theorem as_user (a b c : Bool) (ls : List String) : V.rcd [("nsfwUser", .bool a), ("nsfwAdmin", .bool b),
    ("highPageRankOrGreyBadge", .bool c), ("userLabels", .set (ls.map .str))] = encUser ⟨a, b, c, ls⟩ := rfl
omit n in
theorem as_post (i : Int) (ls : List String) (m : Bool) : V.rcd [("tweetId", .int i),
    ("labels", .set (ls.map postLabel)), ("hasMedia", .bool m)] = encPost ⟨i, ls, m⟩ := rfl

/-- The source's own end-to-end entry point, from configuration text to label names, for every
configuration, event, account and post list. -/
theorem evaluateForTest_source (raw event : String) (u : User) (xs : List (List String × Bool))
    (cfg : Option (List Rule)) (h : W.json "RuleConfig" raw = cfg.map encConfig) :
    run W (n+9) "evaluateForTest" [.str raw, .str event, .bool u.nsfwUser, .bool u.nsfwAdmin, .bool u.credible,
        .set (u.labels.map .str), .list (xs.map fun x => .tup (.set (x.1.map .str)) (.bool x.2))] =
      .ok (encStrs ((outputs W (eligible W (cfg.getD []) event 0 u) (testPosts W xs)).map Prod.fst)) := by
  rw [run_def W _ evaluateForTest.look]
  ev [parseConfig_source W _ raw cfg h, validRules_source, triggeredRules_source, as_user]
  rw [filterR_map encRule (fun r => !excluded W r u)]
  · ev []; rw [mapR_map _ (fun x : List String × Bool => encPost ⟨0, uniq (x.1.filterMap (postArm W)), x.2⟩)]
    rotate_left
    · intro x _; ev [parseSafetyLabels_source, distinct_enum, as_post]
    rw [show xs.map (fun x => encPost ⟨0, uniq (x.1.filterMap (postArm W)), x.2⟩) = (testPosts W xs).map encPost by
      simp [testPosts]]
    ev []
    rw [show ((triggered W (validRules W (cfg.getD [])) event 0).filter fun r => !excluded W r u) =
      eligible W (cfg.getD []) event 0 u from rfl, matchingOutputs_source]
    · ev []; rw [mapR_map encOutput (fun o => .str o.1)]
      · ev []; simp
      · intro o _; ev []
    · intro r hr; have := validRule_parts W (eligible_valid W _ _ _ _ r hr); omega
  · intro r _; ev [isExcluded_source]

/-! ## The fetch limit

`safetyLabelToUserLevelAggregationV2Processor.strato` fetches `maxScanSize` posts for the eligible
rules and evaluates those. It is transcribed here by hand, not parsed. -/

/-- What the processor passes on: at most `maxScan` posts, with media looked up only if some rule needs it. -/
def fetched (rs : List Rule) (timeline : List Post) : List Post :=
  (timeline.take (maxScan rs).toNat).map fun p => { p with media := (conds rs).any mediaOnly && p.media }

/-- The labels written for one `Applied` event, each with its expiry in milliseconds. -/
def written (rs : List Rule) (event : String) (id : Int) (u : User) (timeline : List Post) :
    List (String × Option Int) :=
  let el := eligible W rs event id u
  (outputs W el (fetched el timeline)).map fun o =>
    (o.1, if 0 < o.2 then some (W.now / 1000000 + o.2 * 86400000) else none)

omit W n in
theorem top_filter_ge {xs : List Int} {x : Int} (h : x ∈ xs) (h0 : 0 < x) : x ≤ top (xs.filter (0 < ·)) :=
  have hx := List.mem_filter.mpr ⟨h, by simpa using h0⟩
  (top_spec _ (List.ne_nil_of_mem hx)).2 x hx
omit W n in
theorem scan_le_max {rs : List Rule} {c : Cond} (hc : c ∈ conds rs) (h : 0 < c.window) :
    scan c ≤ maxScan rs ∧ c.window ≤ maxScan rs := by
  have hs : scan c = c.window ∨ scan c = c.window * 4 := by unfold scan; split <;> simp
  have := top_filter_ge (List.mem_map_of_mem (f := scan) hc) (by omega)
  unfold maxScan; omega
/-- Valid rules read at most 40 posts. -/
theorem maxScan_le (rs : List Rule) (h : ∀ r ∈ rs, validRule W r = true) : maxScan rs ≤ 40 := by
  by_cases hn : ((conds rs).map scan).filter (0 < ·) = []
  · simp [maxScan, hn, top, sortBy]
  · have := (top_spec _ hn).1
    obtain ⟨c, hc, he⟩ := List.mem_map.mp (List.mem_filter.mp this).1
    have hv := validCond_bounds W (conds_valid W h c hc)
    have hs : scan c = c.window ∨ scan c = c.window * 4 := by unfold scan; split <;> simp
    unfold maxScan; omega

/-- The fetch size the source computes. Nothing overflows for valid rules. -/
theorem maxScanSize_valid (rs : List Rule) (h : ∀ r ∈ rs, validRule W r = true) :
    run W (n+3) "maxScanSize" [encRules rs] = .ok (.int (maxScan rs)) :=
  maxScanSize_source W n rs (fun c hc => by have := validCond_bounds W (conds_valid W h c hc); omega)
    fun c hc => (validCond_bounds W (conds_valid W h c hc)).1
theorem maxScanSizeForTest_source (raw : String) (cfg : Option (List Rule))
    (h : W.json "RuleConfig" raw = cfg.map encConfig) :
    run W (n+9) "maxScanSizeForTest" [.str raw] = .ok (.int (maxScan (validRules W (cfg.getD [])))) := by
  rw [run_def W _ maxScanSizeForTest.look]
  ev [parseConfig_source W _ raw cfg h, validRules_source,
    maxScanSize_valid W _ _ fun r hr => (mem_validRules W hr).2]

/-- For a condition that counts every post, the fetch limit and the media lookup change nothing. -/
theorem fires_fetched (rs : List Rule) (c : Cond) (hc : c ∈ conds rs) (hm : mediaOnly c = false)
    (timeline : List Post) : fires W c (fetched rs timeline) = fires W c timeline := by
  by_cases hw : 0 < c.window
  · have hk := (scan_le_max hc hw).2
    have : (counted W c (fetched rs timeline)).length = (counted W c timeline).length := by
      simp only [counted, seen, hm, Bool.false_eq_true, reduceIte, fetched, ← List.map_take, List.take_take,
        List.filter_map, List.length_map, Function.comp_def]
      rw [Nat.min_eq_left (by omega)]
    simp [fires, this]
  · simp [fires, hw]
theorem outputs_congr (rs : List Rule) (ps qs : List Post) (h : ∀ c ∈ conds rs, fires W c ps = fires W c qs) :
    outputs W rs ps = outputs W rs qs := by
  have : hits W rs ps = hits W rs qs := by
    simp only [hits]; congr 1
    refine List.filter_congr fun r hr => ?_
    have (g : List Cond) (hg : g ∈ r.groups) : (g.all fun c => fires W c ps) = g.all fun c => fires W c qs := by
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
      constructor <;> intro H c hc
      · rw [← h c (mem_conds.mpr ⟨r, hr, g, hg, hc⟩)]; exact H c hc
      · rw [h c (mem_conds.mpr ⟨r, hr, g, hg, hc⟩)]; exact H c hc
    rw [Bool.eq_iff_iff, ruleFires_iff, ruleFires_iff]
    constructor <;> rintro ⟨g, hg, hn, H⟩ <;> refine ⟨g, hg, hn, ?_⟩ <;> have e := this g hg <;>
      rw [Bool.eq_iff_iff] at e <;> simp only [List.all_eq_true] at e
    · exact e.mp H
    · exact e.mpr H
  simp [outputs, this]

/-- An account label is written exactly when the whole configuration is valid and some enabled,
triggered, non-excluded rule for that label fires on the fetched posts. -/
theorem written_iff (rs : List Rule) (event : String) (id : Int) (u : User) (timeline : List Post) (l : String) :
    l ∈ (written W rs event id u timeline).map Prod.fst ↔
      ∃ r ∈ validRules W rs, r.enabled = true ∧ (∃ t ∈ r.triggers, same W t event = true) ∧
        recent W id r.triggerAge = true ∧ excluded W r u = false ∧ applyArm W r.label = some l ∧
        ruleFires W r (fetched (eligible W rs event id u) timeline) = true := by
  simp only [written, List.map_map, Function.comp_def]
  rw [show (fun o : String × Int => o.1) = Prod.fst from rfl]
  simp only [outputs, List.map_map, Function.comp_def, List.map_id', mem_uniq]
  constructor
  · intro h; obtain ⟨⟨a, t⟩, ho, rfl⟩ := List.mem_map.mp h
    obtain ⟨r, hr, hf, hl, _⟩ := (mem_hits W _ _ _ _).mp ho
    obtain ⟨a, b, c, d, e⟩ := (mem_eligible W rs event id u r).mp hr
    exact ⟨r, a, b, c, d, e, hl, hf⟩
  · rintro ⟨r, a, b, c, d, e, hl, hf⟩
    exact List.mem_map.mpr ⟨(l, r.ttl),
      (mem_hits W _ _ _ _).mpr ⟨r, (mem_eligible W rs event id u r).mpr ⟨a, b, c, d, e⟩, hf, hl, rfl⟩, rfl⟩
/-- Every written label expires, one to seven days later. -/
theorem written_expires (rs : List Rule) (event : String) (id : Int) (u : User) (timeline : List Post) :
    ∀ o ∈ written W rs event id u timeline, ∃ d : Int, 1 ≤ d ∧ d ≤ 7 ∧ o.2 = some (W.now / 1000000 + d * 86400000) := by
  intro o ho; simp only [written, List.mem_map] at ho
  obtain ⟨⟨l, t⟩, ho, rfl⟩ := ho
  obtain ⟨⟨r, hr, _, _, rfl⟩, _⟩ := (outputs_iff W _ _ _ _).mp ho
  have := validRule_parts W (eligible_valid W _ _ _ _ r hr)
  exact ⟨r.ttl, by omega, by omega, by simp [this.2.2.1]⟩
/-- Without a valid configuration nothing is written. -/
theorem no_config_no_labels (event : String) (id : Int) (u : User) (timeline : List Post) :
    written W [] event id u timeline = [] := by
  simp [written, eligible, triggered, validRules, outputs, hits, uniq, uniqBy]
end

/-! ## The published defaults -/

def possiblyNsfw : Rule where
  id := "possibly_nsfw_account"
  enabled := true
  triggers := ["NSFW_HIGH_PRECISION", "SOFT_NSFW"]
  triggerAge := 60
  groups := [[{ window := 10, minimum := 11, age := 60, media := some false,
                labels := ⟨["NSFW_HIGH_PRECISION", "SOFT_NSFW"], []⟩ }]]
  label := "POSSIBLY_NSFW_ACCOUNT"
  ttl := 7
  excl := ⟨true, true, some true, ["NSFW_HIGH_PRECISION", "POSSIBLY_NSFW_ACCOUNT"]⟩
def threeOfFive : Cond :=
  { window := 5, minimum := 3, age := 60, media := some false, labels := ⟨["NSFW_HIGH_PRECISION"], []⟩ }
def highPrecision : Rule where
  id := "nsfw_high_precision"
  enabled := true
  triggers := ["NSFW_HIGH_PRECISION"]
  triggerAge := 60
  groups := [[threeOfFive]]
  label := "NSFW_HIGH_PRECISION"
  ttl := 7
  excl := ⟨false, true, some false, ["NSFW_HIGH_PRECISION"]⟩
def defaultRules : List Rule := [possiblyNsfw, highPrecision]

theorem defaultRulesJson_source (W : World) (n : Nat) :
    run W (n+1) "defaultRulesJson" [] = .ok (.str defaultText) := by
  rw [run_def W _ defaultRulesJson.look]; rfl
set_option maxRecDepth 100000 in
/-- The published text, read with the types the source declares, is `defaultRules`. -/
theorem default_text : readJson "RuleConfig" defaultText = some (encConfig defaultRules) := by krfl

section
variable (W : World)

/-- The enum names the defaults rely on. Neither enum is in the release. -/
structure Known (post soft user possibly : String) : Prop where
  post : postArm W "NSFW_HIGH_PRECISION" = some post
  soft : postArm W "SOFT_NSFW" = some soft
  user : userArm W "NSFW_HIGH_PRECISION" = some user
  possibly : userArm W "POSSIBLY_NSFW_ACCOUNT" = some possibly

variable {W} {post soft user possibly : String}

theorem default_valid (k : Known W post soft user possibly) : validRules W defaultRules = defaultRules := by
  have a : applyArm W "NSFW_HIGH_PRECISION" = some user := by simp [applyArm, allowed, same, k.user]
  have b : applyArm W "POSSIBLY_NSFW_ACCOUNT" = some possibly := by simp [applyArm, allowed, same, k.possibly]
  simp [validRules, defaultRules, validRule, possiblyNsfw, highPrecision, threeOfFive, validGroup, validCond,
    validSelector, k.post, k.soft, k.user, k.possibly, a, b]

/-- The `possibly_nsfw_account` default never fires: it needs 11 matches among 10 posts. -/
theorem possiblyNsfw_never (W : World) (ps : List Post) : ruleFires W possiblyNsfw ps = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨g, hg, hc⟩ := rule_needs_reachable_group W _ ps h
  simp only [possiblyNsfw, List.mem_singleton] at hg; subst hg
  have := hc _ (List.mem_singleton.mpr rfl); simp at this
/-- The `nsfw_high_precision` default fires at three matching posts among the first five. -/
theorem highPrecision_fires (k : Known W post soft user possibly) (ps : List Post) :
    ruleFires W highPrecision ps =
      decide (3 ≤ ((ps.take 5).filter fun p => recent W p.id 60 && p.labels.contains post).length) := by
  have hs : ∀ ls : List String, selects W threeOfFive.labels ls = ls.contains post := by
    intro ls; rw [Bool.eq_iff_iff]; simp [selects, threeOfFive, k.post]
  simp only [ruleFires, highPrecision, List.isEmpty_cons, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
    Bool.or_false, Bool.and_true, Bool.not_false, Bool.true_and, fires, counted, hs, seen]
  rw [Bool.eq_iff_iff]
  simp [threeOfFive, mediaOnly]; omega

/-- The published configuration, for every event, account and timeline. It writes one label or none. -/
theorem default_decision (k : Known W post soft user possibly) (event : String) (id : Int) (u : User)
    (timeline : List Post) :
    written W defaultRules event id u timeline =
      if same W "NSFW_HIGH_PRECISION" event = true ∧ recent W id 60 = true ∧ u.nsfwAdmin = false ∧
          (∀ l ∈ u.labels, same W "NSFW_HIGH_PRECISION" l = false) ∧
          3 ≤ ((timeline.take 5).filter fun p => recent W p.id 60 && p.labels.contains post).length
      then [(user, some (W.now / 1000000 + 604800000))] else [] := by
  have a : applyArm W "NSFW_HIGH_PRECISION" = some user := by simp [applyArm, allowed, same, k.user]
  have hc : ∀ c ∈ conds (eligible W defaultRules event id u), mediaOnly c = false := by
    intro c hc; obtain ⟨r, hr, g, hg, hc⟩ := mem_conds.mp hc
    have := (mem_validRules W ((mem_eligible W _ _ _ _ r).mp hr).1).1
    simp only [defaultRules, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> simp only [possiblyNsfw, highPrecision, List.mem_singleton] at hg <;> subst hg <;>
      simp only [List.mem_singleton] at hc <;> subst hc <;> rfl
  have he : outputs W (eligible W defaultRules event id u) (fetched (eligible W defaultRules event id u) timeline) =
      outputs W (eligible W defaultRules event id u) timeline :=
    outputs_congr W _ _ _ fun c h => fires_fetched W _ c h (hc c h) timeline
  have hx : hits W (eligible W defaultRules event id u) timeline =
      if (same W "NSFW_HIGH_PRECISION" event && recent W id 60 && !(u.nsfwAdmin ||
        u.labels.any (same W "NSFW_HIGH_PRECISION" ·)) && ruleFires W highPrecision timeline) = true
      then [(user, 7)] else [] := by
    have e1 : (highPrecision.enabled && highPrecision.triggers.any (same W · event) &&
        recent W id highPrecision.triggerAge) = (same W "NSFW_HIGH_PRECISION" event && recent W id 60) := by
      simp [highPrecision]
    have e2 : excluded W highPrecision u = (u.nsfwAdmin || u.labels.any (same W "NSFW_HIGH_PRECISION" ·)) := by
      simp [excluded, highPrecision]
    have e3 : (applyArm W highPrecision.label).map (·, highPrecision.ttl) = some (user, 7) := by
      simp [highPrecision, a]
    simp only [hits, eligible, triggered, default_valid k, List.filter_filter]
    simp only [defaultRules, List.filter_cons, possiblyNsfw_never, Bool.false_and, Bool.false_eq_true, reduceIte,
      List.filter_nil, e1, e2]
    cases same W "NSFW_HIGH_PRECISION" event <;> cases recent W id 60 <;> cases u.nsfwAdmin <;>
      cases u.labels.any (same W "NSFW_HIGH_PRECISION" ·) <;> cases ruleFires W highPrecision timeline <;> simp [e3]
  simp only [written, he]; simp only [outputs, hx, highPrecision_fires k]
  have cond : ((same W "NSFW_HIGH_PRECISION" event && recent W id 60 && !(u.nsfwAdmin ||
        u.labels.any (same W "NSFW_HIGH_PRECISION" ·)) &&
        decide (3 ≤ ((timeline.take 5).filter fun p => recent W p.id 60 && p.labels.contains post).length)) = true) ↔
      (same W "NSFW_HIGH_PRECISION" event = true ∧ recent W id 60 = true ∧ u.nsfwAdmin = false ∧
          (∀ l ∈ u.labels, same W "NSFW_HIGH_PRECISION" l = false) ∧
          3 ≤ ((timeline.take 5).filter fun p => recent W p.id 60 && p.labels.contains post).length) := by
    simp [and_assoc]
  simp only [cond]; split
  · simp [uniq, uniqBy, top, sortBy, insertBy]
  · simp [uniq, uniqBy]
end

/-! ## Worked cases -/

/-- Day 1000. A post's ID is the day it was made, and ID 0 has no creation time. -/
def toy : World where
  arms t := if t = "SafetyLabelType" then ["NSFW_HIGH_PRECISION", "SOFT_NSFW"]
    else ["POSSIBLY_NSFW_ACCOUNT", "NSFW_HIGH_PRECISION"]
  now := 1000 * day
  created id := if id = 0 then none else some (id * day)
  json := readJson
  lower s := String.ofList (s.toList.map Char.toLower)

theorem toy_known : Known toy "NSFW_HIGH_PRECISION" "SOFT_NSFW" "NSFW_HIGH_PRECISION" "POSSIBLY_NSFW_ACCOUNT" := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
/-- The source itself, run by the kernel on its published text. Case and
underscores in label names do not matter. -/
theorem default_run : run toy 20 "evaluateForTest" [.str defaultText, .str "NSFW_HIGH_PRECISION", .bool false,
      .bool false, .bool false, .set [], .list ([["nsfw_high_precision"], ["NsfwHighPrecision"], [], ["SOFT_NSFW"],
        ["NSFW_HIGH_PRECISION"]].map fun ls => .tup (.set (ls.map .str)) (.bool false))] =
    .ok (.list [.str "NSFW_HIGH_PRECISION"]) := by krfl

def nobody : User := ⟨false, false, false, []⟩
/-- One media-only condition: any one of the latest media posts. -/
def mediaRule : Rule := { highPrecision with
  id := "media", groups := [[{ window := 1, minimum := 1, age := 60, media := some true, labels := threeOfFive.labels }]] }

/-- A media-only rule looks through as many posts as the largest eligible rule asks for, so
another rule that does not fire can decide whether it does. -/
theorem other_rule_widens_media_scan :
    let post (m : Bool) : Post := ⟨999, if m then ["NSFW_HIGH_PRECISION"] else [], m⟩
    let timeline := List.replicate 4 (post false) ++ [post true]
    written toy [mediaRule] "NSFW_HIGH_PRECISION" 999 nobody timeline = [] ∧
    (written toy [mediaRule, highPrecision] "NSFW_HIGH_PRECISION" 999 nobody timeline).map Prod.fst =
      ["NSFW_HIGH_PRECISION"] ∧
    ruleFires toy highPrecision timeline = false := by decide +kernel

/-- One post can be recent for one condition and too old for another. -/
theorem age_is_per_condition : recent toy 990 60 = true ∧ recent toy 990 1 = false := by decide +kernel
/-- Exactly 60 days old still counts, 61 does not. -/
theorem sixty_days : recent toy 940 60 = true ∧ recent toy 939 60 = false := by decide +kernel

end AccountRules
