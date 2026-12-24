import FilterMissingProof.SourceMuted
import FilterMissingProof.Common

/-!
# `ViewerMutedKeywordFilter` and `FollowingViewerMutedKeywordFilter`

Both remove a post whose text matches one of the viewer's muted keywords. The first reads the text of the post. The second also reads the quoted text and the texts of the
ancestors, and skips empty ones.

**Missing data.** Without muted keywords both keep everything. The second keeps a post with an empty text, no quoted text and no ancestor texts. A quoted or ancestor text that
is missing is not looked at, so the post passes even if that text would have matched. The first filter does not skip an empty text. What it does with one depends on the matcher.

`xai_post_text` is not published. `Matcher` says what is assumed: tokenizing, building the matcher and asking it are functions that write nothing and do not panic. Nothing is
assumed about their values, not even that an empty text does not match. `block_in_place` runs its closure.
-/
namespace FilterMissing
open Bridge
variable {F : Type}

/-- The unpublished parts. `tokens` is what the tokenizer makes of a text. The other three see the tokens of the muted keywords. -/
structure Matcher (F : Type) where
  tokens : String → Val F
  prefilter : List (Val F) → Bool
  may : List (Val F) → String → Bool
  hits : List (Val F) → Val F → Bool

def mutesV (ts : List (Val F)) : Val F := .struct "UserMutes" [("0", .list ts)]
def groupV (ts : List (Val F)) : Val F := .struct "MatchTweetGroup" [("0", mutesV ts)]

def onGroup (g : List (Val F) → List (Val F) → Option (Val F)) : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | .val (.struct "MatchTweetGroup" [("0", .struct "UserMutes" [("0", .list ts)])]) :: as => need ((vArgs as).bind (g ts)) s "matcher"
  | _ => .stuck "matcher"

namespace Matcher
variable (M : Matcher F)
def tokenize : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [_, .val (.str t)] => .ok (M.tokens t) s
  | _ => .stuck "tokenize"
def canReject : List (Arg F) → Env F → Res F (Val F) := onGroup fun ts _ => .some (.bool (M.prefilter ts))
def mayMatch : List (Arg F) → Env F → Res F (Val F) := onGroup fun ts as => match as with
  | [.str t] => .some (.bool (M.may ts t))
  | _ => .none
def hitsFn : List (Arg F) → Env F → Res F (Val F) := onGroup fun ts as => match as with
  | [v] => .some (.bool (M.hits ts v))
  | _ => .none

/-- The text matches a muted keyword, given by their tokens. -/
def matched (ts : List (Val F)) (t : String) : Bool := !(M.prefilter ts && !M.may ts t) && M.hits ts (M.tokens t)

theorem tokenize_eq (a : Arg F) (t : String) (s : Env F) : M.tokenize [a, .val (.str t)] s = .ok (M.tokens t) s := rfl
theorem canReject_eq (ts : List (Val F)) (s : Env F) : M.canReject [.val (groupV ts)] s = .ok (.bool (M.prefilter ts)) s := by
  simp [canReject, onGroup, groupV, mutesV, vArgs, need]
theorem mayMatch_eq (ts : List (Val F)) (t : String) (s : Env F) : M.mayMatch [.val (groupV ts), .val (.str t)] s = .ok (.bool (M.may ts t)) s := by
  simp [mayMatch, onGroup, groupV, mutesV, vArgs, need]
theorem hits_eq (ts : List (Val F)) (v : Val F) (s : Env F) : M.hitsFn [.val (groupV ts), .val v] s = .ok (.bool (M.hits ts v)) s := by
  simp [hitsFn, onGroup, groupV, mutesV, vArgs, need]
end Matcher

@[rust] theorem rd_group (fm : FloatModel F) (s : Env F) (ts : List (Val F)) : rd fm s (groupV ts) = .some (groupV ts) := rfl
@[rust] theorem isRef_group (ts : List (Val F)) : isRef (groupV ts) = false := rfl
@[rust] theorem coerce_group (t : Rs) (ts : List (Val F)) : coerce t (groupV ts) = groupV ts := by
  induction t with
  | addr t ih => exact ih
  | _ => rfl

/-! ## What the texts are linked to -/

def tokenizerV : Val F := .struct "TweetTokenizer" []
def selfTok (n : String) : Val F := .struct n [("tokenizer", tokenizerV)]

def cloneArc : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val v] => .ok v s
  | _ => .stuck "Arc::clone"
def runHere : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.fn _ f] => f [] s
  | _ => .stuck "block_in_place"
def newMutes : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val (.list ts)] => .ok (mutesV ts) s
  | _ => .stuck "UserMutes::new"
def newGroup : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val v] => .ok (.struct "MatchTweetGroup" [("0", v)]) s
  | _ => .stuck "MatchTweetGroup::new"
theorem newMutes_eq (ts : List (Val F)) (s : Env F) : newMutes [.val (.list ts)] s = .ok (mutesV ts) s := rfl
theorem newGroup_eq (ts : List (Val F)) (s : Env F) : newGroup [.val (mutesV ts)] s = .ok (groupV ts) s := rfl
/-- `String::as_str`. -/
def asStr : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val (.str t)] => .ok (.str t) s
  | _ => .stuck "as_str"
/-- `Option<String>::as_deref`. -/
def asDeref : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val .none] => .ok .none s
  | [.val (.some (.str t))] => .ok (.some (.str t)) s
  | _ => .stuck "as_deref"
/-- `str::is_empty`. -/
def emptyStr : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val (.str t)] => .ok (.bool (t == "")) s
  | _ => .stuck "is_empty"
/-- `HashMap::values`, for a map given with its entries in the order in which the iterator visits them. -/
def valuesFn : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val (.map es)] => .ok (.list (es.map (·.2))) s
  | _ => .stuck "values"

def mutedMeths (M : Matcher F) : List (String × Bool × (List (Arg F) → Env F → Res F (Val F))) :=
  [("tokenize", false, M.tokenize), ("ascii_prefilter_can_reject", false, M.canReject), ("may_match_ascii_text", false, M.mayMatch), ("matches", false, M.hitsFn),
   ("as_str", false, asStr)]
def mutedFns : List (String × (List (Arg F) → Env F → Res F (Val F))) :=
  [("Arc::clone", cloneArc), ("task::block_in_place", runHere), ("UserMutes::new", newMutes), ("MatchTweetGroup::new", newGroup)]

/-- A query with the muted keywords `ks`. `us` and `os` are its other fields. -/
def mutedQuery (ks : List String) (us os : List (String × Val F)) : Val F :=
  .struct "ScoredPostsQuery" (("user_features", .struct "UserFeatures" (("muted_keywords", .list (ks.map .str)) :: us)) :: os)
@[rust] theorem rd_mutedQuery (fm : FloatModel F) (s : Env F) (ks : List String) (us os : List (String × Val F)) :
    rd fm s (mutedQuery ks us os) = .some (mutedQuery ks us os) := rfl
@[rust] theorem isRef_mutedQuery (ks : List String) (us os : List (String × Val F)) : isRef (mutedQuery ks us os) = false := rfl
@[rust] theorem coerce_mutedQuery (t : Rs) (ks : List String) (us os : List (String × Val F)) : coerce t (mutedQuery ks us os) = mutedQuery ks us os := by
  induction t with
  | addr t ih => exact ih
  | _ => rfl
@[rust] theorem field_mutedQuery (ks : List String) (us os : List (String × Val F)) :
    fieldV "user_features" (mutedQuery ks us os) = .some (.struct "UserFeatures" (("muted_keywords", .list (ks.map .str)) :: us)) := rfl

/-! ## `ViewerMutedKeywordFilter` -/

/-- A post that the filter keeps. Without keywords this is every post. -/
def mutedKept (M : Matcher F) (ks : List String) (texts : Cand F → List String) (c : Cand F) : Bool :=
  ks.isEmpty || !(texts c).any (M.matched (ks.map M.tokens))

def viewerCtx (fm : FloatModel F) (M : Matcher F) : Ctx F := { pctx fm mutedFns with meths := mutedMeths M }

theorem kept_all (cs : List (Cand F)) : (cs.filter fun _ => true) = cs := List.filter_eq_self.mpr fun _ _ => rfl

/-- Without keywords the text returns before it looks at the posts. -/
theorem viewerMuted_none (fm : FloatModel F) (M : Matcher F) (us os : List (String × Val F)) (cs : List (Cand F)) :
    run (viewerCtx fm M) Src.viewerMutedFilter [selfTok "ViewerMutedKeywordFilter", mutedQuery [] us os, .list (cs.map Cand.enc)] = .some (keeps (fun _ => true) cs) := by
  simp [viewerCtx, mutedMeths, mutedFns, rust, Src.viewerMutedFilter, selfTok, tokenizerV, keeps]
  rw [kept_all]

/-- **`ViewerMutedKeywordFilter::filter`**, for all posts, keywords and matchers. `text` gives the field `tweet_text`. -/
theorem viewerMuted_source (fm : FloatModel F) (M : Matcher F) (ks : List String) (us os : List (String × Val F)) (cs : List (Cand F)) (text : Cand F → String)
    (ht : ∀ c ∈ cs, assoc "tweet_text" c.rest = .some (.str (text c))) :
    run (viewerCtx fm M) Src.viewerMutedFilter [selfTok "ViewerMutedKeywordFilter", mutedQuery ks us os, .list (cs.map Cand.enc)] =
      .some (keeps (mutedKept M ks fun c => [text c]) cs) := by
  cases ks with
  | nil =>
    rw [viewerMuted_none]
    exact congrArg _ (keeps_congr fun c _ => by simp [mutedKept])
  | cons k ks =>
    have ne : (k :: ks).isEmpty = false := rfl
    generalize (k :: ks) = ws at ne ⊢
    simp [viewerCtx, mutedMeths, mutedFns, rust, Src.viewerMutedFilter, selfTok, tokenizerV, cloneArc, runHere, isEmpty_map fm Val.str ws, ne]
    rw [mapF_eq _ Val.str M.tokens id]
    · simp only [List.map_id, Res.lazy, bind_ok]
      simp [rust, newMutes_eq, newGroup_eq, M.canReject_eq]
      rw [partition_eq fm cs (mutedKept M ws fun c => [text c])]
      · simp [rust]
      · intro c hc
        have t := ht c hc
        cases a : M.prefilter (ws.map M.tokens) <;> cases b : M.may (ws.map M.tokens) (text c) <;>
          simp [rust, t, asStr, M.mayMatch_eq, M.tokenize_eq, M.hits_eq, mutedKept, ne, Matcher.matched, a, b]
    · intro w _
      simp [rust, M.tokenize_eq]

/-! ## `FollowingViewerMutedKeywordFilter` -/

/-- The texts of a post, in the order in which the filter looks at them. -/
structure Texts (F : Type) where
  own : Cand F → String
  quoted : Cand F → Option String
  /-- `ancestor_texts`: post ID and text. -/
  ancestors : Cand F → List (Nat × String)
/-- The texts that count. Empty ones do not. -/
def Texts.all (T : Texts F) (c : Cand F) : List String := (T.own c :: ((T.quoted c).toList ++ (T.ancestors c).map (·.2))).filter fun t => !(t == "")
/-- The fields of the post hold these texts. -/
structure Texts.Of (T : Texts F) (c : Cand F) : Prop where
  own : assoc "tweet_text" c.rest = .some (.str (T.own c))
  quoted : assoc "quoted_tweet_text" c.rest = .some (optV .str (T.quoted c))
  ancestors : assoc "ancestor_texts" c.rest = .some (.map ((T.ancestors c).map fun e => (u64 e.1, .str e.2)))

def matchesCtx (fm : FloatModel F) (M : Matcher F) : Ctx F :=
  { fm, fns := [("String::as_str", asStr)], meths := mutedMeths M ++ [("as_deref", false, asDeref), ("values", false, valuesFn), ("is_empty", false, emptyStr)] }
def matchesFn (fm : FloatModel F) (M : Matcher F) := callFn (matchesCtx fm M) "Self" Src.candidateMatches

theorem deref_eq (x : Option String) (s : Env F) : asDeref [.val (optV .str x)] s = .ok (optV .str x) s := by cases x <;> rfl

/-- **`candidate_matches`**: one of the texts that are there and not empty matches. -/
theorem matches_eq (fm : FloatModel F) (M : Matcher F) (T : Texts F) (c : Cand F) (h : T.Of c) (ts : List (Val F)) (s : Env F) :
    matchesFn fm M [.val c.enc, .val tokenizerV, .val (groupV ts), .val (.bool (M.prefilter ts))] s = .ok (.bool ((T.all c).any (M.matched ts))) s := by
  have values : ((T.ancestors c).map fun e => (u64 e.1, .str e.2)).map (fun e : Val F × Val F => e.2) = ((T.ancestors c).map (·.2)).map .str := by
    rw [List.map_map, List.map_map]; rfl
  simp [matchesFn, matchesCtx, mutedMeths, rust, Src.candidateMatches, tokenizerV, h.own, h.quoted, h.ancestors, asStr, deref_eq, valuesFn, -List.map_map]
  rw [values, mapF_eq _ Val.str id Val.str]
  · simp only [List.map_id, Res.lazy, bind_ok]
    simp [rust, -List.map_map]
    rw [show (.str (T.own c) :: ((T.quoted c).toList.map .str ++ ((T.ancestors c).map (·.2)).map .str) : List (Val F)) =
      (T.own c :: ((T.quoted c).toList ++ (T.ancestors c).map (·.2))).map .str from by rw [List.map_cons, List.map_append],
      splitF_eq _ Val.str fun t => !(t == "")]
    · simp only [Res.lazy, bind_ok]
      rw [show ((T.own c :: ((T.quoted c).toList ++ (T.ancestors c).map (·.2))).filter fun t => !(t == "")) = T.all c from rfl]
      simp [rust]
      rw [anyF_eq _ Val.str (M.matched ts)]
      · simp [rust]
      · intro t _
        cases a : M.prefilter ts <;> cases b : M.may ts t <;> simp [rust, M.mayMatch_eq, M.tokenize_eq, M.hits_eq, Matcher.matched, a, b]
    · intro t _
      simp [rust, emptyStr]
  · intro t _
    simp [rust]

def followingMutedCtx (fm : FloatModel F) (M : Matcher F) : Ctx F := { pctx fm (("candidate_matches", matchesFn fm M) :: mutedFns) with meths := mutedMeths M }

theorem followingMuted_none (fm : FloatModel F) (M : Matcher F) (us os : List (String × Val F)) (cs : List (Cand F)) :
    run (followingMutedCtx fm M) Src.followingMutedFilter [selfTok "FollowingViewerMutedKeywordFilter", mutedQuery [] us os, .list (cs.map Cand.enc)] =
      .some (keeps (fun _ => true) cs) := by
  simp [followingMutedCtx, mutedMeths, mutedFns, rust, Src.followingMutedFilter, selfTok, tokenizerV, keeps]
  rw [kept_all]

/-- **`FollowingViewerMutedKeywordFilter::filter`**, for all posts, keywords and matchers. -/
theorem followingMuted_source (fm : FloatModel F) (M : Matcher F) (ks : List String) (us os : List (String × Val F)) (cs : List (Cand F)) (T : Texts F)
    (ht : ∀ c ∈ cs, T.Of c) :
    run (followingMutedCtx fm M) Src.followingMutedFilter [selfTok "FollowingViewerMutedKeywordFilter", mutedQuery ks us os, .list (cs.map Cand.enc)] =
      .some (keeps (mutedKept M ks T.all) cs) := by
  cases ks with
  | nil =>
    rw [followingMuted_none]
    exact congrArg _ (keeps_congr fun c _ => by simp [mutedKept])
  | cons k ks =>
    have ne : (k :: ks).isEmpty = false := rfl
    generalize (k :: ks) = ws at ne ⊢
    simp [followingMutedCtx, mutedMeths, mutedFns, rust, Src.followingMutedFilter, selfTok, cloneArc, runHere, isEmpty_map fm Val.str ws, ne]
    rw [mapF_eq _ Val.str M.tokens id]
    · simp only [List.map_id, Res.lazy, bind_ok]
      simp [rust, newMutes_eq, newGroup_eq, M.canReject_eq]
      rw [partition_eq fm cs (mutedKept M ws T.all)]
      · simp [rust]
      · intro c hc
        have m := fun s => matches_eq fm M T c (ht c hc) (ws.map M.tokens) s
        simp [rust, m, mutedKept, ne]
    · intro w _
      simp [rust, tokenizerV, M.tokenize_eq]

/-! ## Missing data -/

/-- **No muted keywords, or none loaded: every post is kept.** Both filters are the case `ks = []` of the theorems above. -/
theorem no_keywords_kept (M : Matcher F) (texts : Cand F → List String) (c : Cand F) : mutedKept M [] texts c = true := rfl

/-- **Following keeps a post without any text**, whatever the matcher does. -/
theorem no_text_kept (M : Matcher F) (ks : List String) (T : Texts F) (c : Cand F) (h : T.own c = "") (h' : T.quoted c = .none) (h'' : T.ancestors c = []) :
    mutedKept M ks T.all c = true := by
  simp [mutedKept, Texts.all, h, h', h'']

/-- **A missing quoted or ancestor text is not looked at.** If the post's own text matches nothing, the post is kept, though the missing text might have matched. -/
theorem missing_texts_ignored (M : Matcher F) (ks : List String) (T : Texts F) (c : Cand F) (h' : T.quoted c = .none) (h'' : T.ancestors c = [])
    (own : M.matched (ks.map M.tokens) (T.own c) = false) : mutedKept M ks T.all c = true := by
  by_cases e : T.own c = ""
  · exact no_text_kept M ks T c e h' h''
  · simp [mutedKept, Texts.all, h', h'', e, own]

/-- **Phoenix does look at an empty text.** With a matcher that matches it, the post goes. So nothing general holds here for a post whose text is missing. -/
theorem empty_text_may_go : ∃ (M : Matcher F) (ks : List String) (c : Cand F), mutedKept M ks (fun _ => [""]) c = false :=
  ⟨⟨fun _ => .none, fun _ => false, fun _ _ => false, fun _ _ => true⟩, ["a"], { tweet_id := 1, author_id := 1 }, rfl⟩

end FilterMissing
