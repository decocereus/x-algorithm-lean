import ViewerToFeedProof.Carried
import ViewerToFeedProof.Phoenix

/-!
Requests of different viewers to one server.

The server is that of `FullPostFeed.Example`, with the Phoenix of `Phoenix.lean`. The messages differ in `viewer_id` and in nothing else. The posts are the seven of `PhoenixSelectionProof.Examples.copies`,
and the social graph is one table for all viewers. The posts, the table and all other clients are made up.
-/
namespace ViewerToFeed
open ServerProof (tweets)
open PathProof
open SharedTimeline (Links)
open LateSelectionProof.Examples (idOf)
open PhoenixSelectionProof.Examples (Case copies)
open OuterComposition.Example (Z Thing U forms message caller postsIn posts_in)
open FullPostFeed (Full Stage Sound FromRun)
open FullPostFeed.Example (server met around)

/-! ## What is written down -/

/-- **The table.** 5 muted the account 7, and 9 muted the account 1. For 10 the service fails. All others muted nobody. -/
def table : Graph where
  muted n := if n = 5 then .ok [7] else if n = 9 then .ok [1] else if n = 10 then .error "down" else .ok []

/-- `copies` without its own list of muted authors, so that no mute is in the case. The author of post 6 is 7, and that of all others is 1. -/
def silent : Case := { copies with muted := [] }

/-- The message of the viewer `v`, without a pushed post. -/
def asks (v : Nat) : ForYou.Entry.ProtoQuery := { message 0 with viewerId := v }

/-! ## The server -/

/-- No query hydrator of For You writes anything on this server. -/
theorem server_keeps (P : Stage Z) : Keeps (server P) where
  user _ _ _ _ _ _ := rfl
  muted _ _ _ _ _ _ := rfl

/-- **It meets every assumption of `request_carried`**, for any `P`. -/
theorem all_met (P : Stage Z) :
    Links U (server P) ∧ Sound P (server P) ∧ OuterComposition.FromTexts forms (fun _ => OuterComposition.Example.world around) (server P) ∧ Keeps (server P) :=
  ⟨(met P).1, (met P).2.1, (met P).2.2, server_keeps P⟩

/-- `get_for_you_feed` from its text, for the viewer `v`, with `P` as Phoenix. -/
def answer (P : Stage Z) (v : Nat) :=
  OuterComposition.ends U .plain [] (ServerProof.run ((server P).server.world 6) Method.plain.text
    [(server P).server.server, ServerProof.requestV caller (some (asks v)) (Method.plain.given [])] [])

/-- The ids of the ordinary posts in its response. -/
def feedOf (P : Stage Z) (v : Nat) : Option (List Nat) := match answer P v with | .ok (r, _) _ => postsIn r | _ => none

/-- **If the response has the posts `ids`, and there are any, then they are from a run on a query for the viewer of the message.** -/
theorem carried_shown {Q C : Type} (c : Full Q C Thing) {v : Nat} {ids : List Nat} (some_ : ids ≠ []) (e : feedOf c.stages v = some ids) :
    ∃ w outs t f, answer c.stages v = .ok (w, outs) t ∧ w = .ok (ServerProof.respondV (Method.plain.header (server c.stages).server caller) (ServerProof.feedMessage f)) ∧
      tweets f.items = ids ∧ ∃ h t₁ q r₀, FromRun U c (server c.stages) h t₁ f q r₀ ∧ Fresh v q := by
  unfold feedOf at e
  split at e
  · next w outs t done =>
    obtain ⟨link, d, T, keep⟩ := all_met c.stages
    rcases request_carried U c link d T keep .plain 0 caller (some (asks v)) [] done with ⟨err, rfl, -⟩ | ⟨p', q₀, f, t₀, t₁, t₂, got, from_⟩
    · cases e
    · have shows : w = .ok (ServerProof.respondV (Method.plain.header (server c.stages).server caller) (ServerProof.feedMessage f)) := got.shows_.1
      have e : postsIn w = some ids := e
      rw [shows, posts_in] at e
      have e := Option.some.inj e
      have same : p' = asks v := (Option.some.inj got.message).symm
      rcases from_ with none_ | ⟨q, r₀, R, new⟩
      · exact absurd (e.symm.trans none_) some_
      · have new : Fresh v q := by rw [same] at new; exact new
        exact ⟨w, outs, t, f, done, shows, e, _, t₁, q, r₀, R, new⟩
  · cases e

/-! ## A request with its run -/

/-- **One request, from the `viewer_id` of the message to the response.** `get_for_you_feed` comes back with the ordinary posts `ids`. They are from one finished run of Phoenix, on a query `q` of For You
for the viewer `v` without muted accounts. That run selected `ids` and removed `removed`, and the query of its response is for `v` and has the muted accounts `muted`. -/
def Shown (g : Graph) (c : Case) (v : Nat) (ids removed : List Nat) (muted : List Int) : Prop :=
  ∃ w outs t f, answer (viewed g c).stages v = .ok (w, outs) t ∧
    w = .ok (ServerProof.respondV (Method.plain.header (server (viewed g c).stages).server caller) (ServerProof.feedMessage f)) ∧ tweets f.items = ids ∧
    ∃ h t₁ q r₀, FromRun U (viewed g c) (server (viewed g c).stages) h t₁ f q r₀ ∧ q.userId = v ∧ q.userFeatures.mutedUserIds = .list [] ∧
      r₀.selected.map idOf = ids ∧ r₀.filtered.map idOf = removed ∧ viewerOf r₀.query = v ∧ mutedOf r₀.query = muted

/-- Two computations give it: the feed of the request, and the run on the query that `enter` makes for this viewer. That this is the run behind the feed is not computed. It is from `carried_shown`. -/
theorem shown_by {g : Graph} {c : Case} {v : Nat} {ids removed : List Nat} {muted : List Int} (some_ : ids ≠ []) (feed : feedOf (viewed g c).stages v = some ids)
    (run : report (runOn g c (entered c v [])) = some (ids, removed, v, muted)) : Shown g c v ids removed muted := by
  obtain ⟨w, outs, t, f, done, shows, e, h, t₁, q, r₀, R, new⟩ := carried_shown (viewed g c) some_ feed
  obtain ⟨u, t₀, ran⟩ := R.ran
  rw [same_run, new.user, new.muted] at ran
  have ran : runOn g c (entered c v []) = .ok (StageProof.ResponseV r₀, []) t₀ := ran
  have all := Option.some.inj ((report_is ran).symm.trans run)
  injection all with a rest
  injection rest with b rest
  injection rest with d m
  exact ⟨w, outs, t, f, done, shows, e, h, t₁, q, r₀, R, new.user, new.muted, a, b, d, m⟩

end ViewerToFeed
