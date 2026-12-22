import ServerPath

/-!
The four For You methods, for any candidate pipeline.

`ServerPath.OnText` fixes what a component is. Here nothing is said about the pipeline: a method that comes back either
refused the request, or shows what `ForYouFeedServer::get_for_you_feed` gave for the admitted query.
-/
namespace PathProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type}

/-- The gRPC methods of `ForYouFeedServer`'s service that answer with a For You feed. -/
inductive Method
  | plain | debug | urt | urtDebug
  deriving DecidableEq, Repr

namespace Method

/-- Its text in `home-mixer/server.rs`. -/
def text : Method → Rs
  | .plain => ServerProof.Src.forYouHandler
  | .debug => ServerProof.Src.debugForYouHandler
  | .urt => ServerProof.Src.forYouUrtHandler
  | .urtDebug => ServerProof.Src.debugForYouUrtHandler

/-- Only the debug messages have switch overrides. -/
def given (m : Method) (os : List (String × String)) : Option (List (String × String)) :=
  match m with | .plain | .urt => none | .debug | .urtDebug => some os

/-- What the method changes in the query that `build` made. -/
def adapt (m : Method) (S : Services X K) (meta_ : X) (p : Entry.ProtoQuery) (q : Query X) : Query X :=
  match m with
  | .plain => q
  | .debug => { q with returnBackboneScores := true }
  | .urt => S.adjustUrt (S.stratoOf meta_) p q
  | .urtDebug => S.adjustUrt (S.stratoOf meta_) p { q with returnBackboneScores := true }

def header (m : Method) (S : Services X K) (meta_ : X) : X :=
  match m with
  | .plain | .urt => S.traceHeader (S.traceInfo meta_)
  | .debug | .urtDebug => S.traceHeader (S.forceSample (S.traceInfo meta_))

/-- How the response `v` shows the feed `f`, and the calls for that. The URT methods hand it to an unpublished function. -/
def Shows (m : Method) (S : Services X K) (meta_ : X) (q : Query X) (f : Feed X) (h : History X K) (v : V X) (t : History X K) : Prop :=
  match m with
  | .plain | .debug => v = .ok (respondV (m.header S meta_) (feedMessage f)) ∧ t = []
  | .urt | .urtDebug => Rendered S (m.header S meta_) q f h v ∧ t = [.call (Services.timelineCall (S.timelineArgs q f))]

end Method

/-- **A request that got a feed.** `build` admitted it with the query `q`, and `f` is the feed of the changed query. -/
structure Got (S : Services X K) (m : Method) (meta_ : X) (p : Option Entry.ProtoQuery) (os : List (String × String))
    (h t : History X K) (v : V X) (p' : Entry.ProtoQuery) (q : Query X) (f : Feed X) (t₀ t₁ t₂ : History X K) : Prop where
  message : p = some p'
  admitted : S.Admitted p' ((m.given os).getD []) .forYou h q t₀
  feed : S.feed (m.adapt S meta_ p' q) (h ++ t₀) = .ok f t₁
  shows_ : m.Shows S meta_ (m.adapt S meta_ p' q) f (h ++ t₀ ++ t₁) v t₂
  calls : t = t₀ ++ t₁ ++ t₂

theorem urt_shown (S : Services X K) {q : Query X} {h t : History X K} {r : Except Entry.Status X} (header : X)
    (done : S.feedUrt q h = .ok r t) : ∃ f t₁, S.feed q h = .ok f t₁ ∧
      t = t₁ ++ [.call (Services.timelineCall (S.timelineArgs q f))] ∧ Rendered S header q f (h ++ t₁) (replyOf header urtMessage r) := by
  obtain ⟨f, t1, t2, fed, rest, rfl⟩ := ok_bind.mp done
  obtain ⟨a, t3, t4, line, rest, rfl⟩ := ok_bind.mp rest
  obtain ⟨rfl, rfl⟩ := ok_observed.mp line
  obtain ⟨rfl, rfl⟩ := ok_pure.mp rest
  refine ⟨f, t1, fed, by simp, ?_⟩
  simp only [Rendered, id]
  split <;> rename_i e <;> simp only [e, replyOf]

/-- **All four methods, from their text.** -/
theorem method_answers (S : Services X K) (m : Method) (n : Nat) (meta_ : X) (p : Option Entry.ProtoQuery) (os : List (String × String))
    {h t : History X K} {v : V X} {outs : List (V X)}
    (done : run (S.world (n + 6)) m.text [S.server, requestV meta_ p (m.given os)] h = .ok (v, outs) t) :
    (∃ e, v = .err (statusV e) ∧ Refused p e t) ∨ ∃ p' q f t₀ t₁ t₂, Got S m meta_ p os h t v p' q f t₀ t₁ t₂ := by
  cases m <;> simp only [Method.text, Method.given] at done
  case plain =>
    rw [Services.serve_source S (n + 1)] at done
    obtain ⟨r, t1, t2, ran, e, rfl⟩ := ok_bind.mp done
    obtain ⟨pair, rfl⟩ := ok_pure.mp e
    injection pair with e1 e2
    rw [List.append_nil]
    obtain ⟨a, t3, t4, admitted, rest, rfl⟩ := ok_bind.mp ran
    rcases admitted_cases admitted with ⟨err, rfl, refused⟩ | ⟨p', q, rfl, rfl, ok⟩
    · obtain ⟨rfl, rfl⟩ := ok_pure.mp rest
      exact .inl ⟨err, e1.symm, by simpa using refused⟩
    · obtain ⟨f, t5, t6, fed, last, rfl⟩ := ok_bind.mp rest
      obtain ⟨rfl, rfl⟩ := ok_pure.mp last
      exact .inr ⟨p', q, f, t3, t5, [], rfl, ok, fed, ⟨e1.symm, rfl⟩, by simp⟩
  case debug =>
    rw [Services.serve_debug_source S (n + 1)] at done
    obtain ⟨r, t1, t2, ran, e, rfl⟩ := ok_bind.mp done
    obtain ⟨pair, rfl⟩ := ok_pure.mp e
    injection pair with e1 e2
    rw [List.append_nil]
    obtain ⟨a, t3, t4, admitted, rest, rfl⟩ := ok_bind.mp ran
    rcases admitted_cases admitted with ⟨err, rfl, refused⟩ | ⟨p', q, rfl, rfl, ok⟩
    · obtain ⟨rfl, rfl⟩ := ok_pure.mp rest
      exact .inl ⟨err, e1.symm, by simpa using refused⟩
    · obtain ⟨f, t5, t6, fed, last, rfl⟩ := ok_bind.mp rest
      obtain ⟨rfl, rfl⟩ := ok_pure.mp last
      exact .inr ⟨p', q, f, t3, t5, [], rfl, ok, fed, ⟨e1.symm, rfl⟩, by simp⟩
  case urt =>
    rw [Services.serve_urt_source] at done
    obtain ⟨r, t1, t2, ran, e, rfl⟩ := ok_bind.mp done
    obtain ⟨pair, rfl⟩ := ok_pure.mp e
    injection pair with e1 e2
    rw [List.append_nil]
    obtain ⟨a, t3, t4, admitted, rest, rfl⟩ := ok_bind.mp ran
    rcases admitted_cases admitted with ⟨err, rfl, refused⟩ | ⟨p', q, rfl, rfl, ok⟩
    · obtain ⟨rfl, rfl⟩ := ok_pure.mp rest
      exact .inl ⟨err, e1.symm, by simpa using refused⟩
    · obtain ⟨f, t5, fed, rfl, shown⟩ := urt_shown S (S.traceHeader (S.traceInfo meta_)) rest
      exact .inr ⟨p', q, f, t3, t5, _, rfl, ok, fed, ⟨e1 ▸ shown, rfl⟩, (List.append_assoc ..).symm⟩
  case urtDebug =>
    rw [Services.serve_urt_debug_source] at done
    obtain ⟨r, t1, t2, ran, e, rfl⟩ := ok_bind.mp done
    obtain ⟨pair, rfl⟩ := ok_pure.mp e
    injection pair with e1 e2
    rw [List.append_nil]
    obtain ⟨a, t3, t4, admitted, rest, rfl⟩ := ok_bind.mp ran
    rcases admitted_cases admitted with ⟨err, rfl, refused⟩ | ⟨p', q, rfl, rfl, ok⟩
    · obtain ⟨rfl, rfl⟩ := ok_pure.mp rest
      exact .inl ⟨err, e1.symm, by simpa using refused⟩
    · obtain ⟨f, t5, fed, rfl, shown⟩ := urt_shown S (S.traceHeader (S.forceSample (S.traceInfo meta_))) rest
      exact .inr ⟨p', q, f, t3, t5, _, rfl, ok, fed, ⟨e1 ▸ shown, rfl⟩, (List.append_assoc ..).symm⟩

end PathProof
