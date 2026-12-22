import ForYouPath
import OutputProof.Posts
import OutputProof.Panics

/-!
The two conversions inside the For You path.

`ForYouPath` leaves two functions of its servers without a meaning: `candidates_to_scored_posts` and `make_urt_timeline`.
`Reads` says how to read their values, and `Reads.Faithful` that each gives what its published text gives, where the text gives
something. Then the theorems about the texts hold for the servers. `OutputProof.Linked` builds servers from the texts and proves
`Faithful` for them, so it is a step here and no assumption of the results. The Thrift encoder stays unpublished.
-/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V enc wrap64 Query FeedItem Feed Item Services queryV itemV itemsV innerV History respondV statusV tweets Rendered requestV)
open HandlerProof WiringProof PathProof PathProof.Site
open ForYou

variable {X : Type} {s : Site X}

/-- How to read the values that the servers pass on unread. -/
structure Reads (X : Type) where
  /-- A `PostCandidate`. -/
  candidate : X → Entry.Candidate
  /-- `safety_label_to_proto` -/
  label : Int → Option Int
  /-- `Item::Ad` and the other kinds that the server only passes on. -/
  kind : X → Kind X
  /-- What `make_urt_timeline` calls at this moment of the request. -/
  outside : History X Built → Outside X
  /-- `TimelineResponse` -/
  timeline : X → V X

/-- The query as `Entry.toPost` takes it. That function reads the fields that are named here and no other. -/
def entryQuery (S : Services X Built) (q : Query X) : Entry.Query where
  userId := q.userId
  requestType := q.requestType
  switches := S.switches q
  isUnderTheHoodRequest := q.isUnderTheHoodRequest
  underTheHoodSettingEnabled := q.underTheHoodSettingEnabled
  clientAppId := 0
  countryCode := ""
  languageCode := ""
  seenIds := []
  servedIds := []
  inNetworkOnly := false
  isBottomRequest := false
  mutedKeywords := []
  followerCount := none
  userRoles := []
  requestId := 0
  predictionId := 0
  requestTimeMs := 0
  topicIds := []
  excludedTopicIds := []
  excludeVideos := false
  ipAddress := ""
  userAgent := ""
  timeZone := 0
  timeZoneName := ""
  networkType := 0
  clientVersion := ""
  deviceId := ""
  mobileDeviceId := ""
  mobileDeviceAdId := ""
  deviceState := {}
  dspClientContext := none
  ageInYears := none
  createdAtMsec := none
  resurrectionTimeMs := none
  switchInputs := ServerProof.noInputs
  subscriptionLevel := none
  isShadowTraffic := false
  isPreview := false
  pushToHomePostId := none

theorem entry_shows (S : Services X Built) (q : Query X) : Entry.headsShown (entryQuery S q) = S.showsCards q := by
  simp only [Entry.headsShown, Entry.headsEligible, Services.showsCards, Services.eligible, entryQuery]

/-- What `candidates_to_scored_posts` asks of a query. -/
def needsOf (S : Services X Built) (label : Int → Option Int) (q : Query X) : PostNeeds where
  label
  shown := q.isUnderTheHoodRequest || S.showsCards q
  model := if (S.switches q).ranking then "vm_ranker" else "weighted"

namespace Reads
variable (R : Reads X)

def placed (i : FeedItem X) : Placed X := ⟨i.position, match i.item with
  | .post p => .post p | .frame f => .frame f | .other x => R.kind x | .unset => .unset⟩

/-- What is not `other` is the same value for both evaluators. -/
theorem placed_v (i : FeedItem X) (known : ∀ x, i.item ≠ .other x) : (R.placed i).v = itemV i := by
  obtain ⟨p, i⟩ := i
  cases i <;> first | rfl | exact absurd rfl (known _)

end Reads

/-- The arguments of `make_urt_timeline` that `get_for_you_feed_urt` reads from the query. -/
def askedOf (S : Services X Built) (q : Query X) : Asked where
  cursor := q.cursor
  context := q.requestContext
  app := q.clientAppId
  viewer := q.userId
  language := q.languageCode
  country := if q.countryCode = "" then none else some q.countryCode
  nonce := if (S.switches q).entryIdRandomHash then some q.requestId else none
  type := q.requestType
  id := q.requestId
  icon := (S.flags q.params.x).carouselIcon
  seeLess := (S.flags q.params.x).carouselSeeLess

/-- **The call in `get_for_you_feed_urt` passes these arguments.** Only the values that the server does not read are opened. -/
theorem args_of (S : Services X Built) (R : Reads X) (q : Query X) (f : Feed X) :
    S.timelineArgs q f = itemsV f.items :: ((askedOf S q).args (f.items.map R.placed)).tail ∧
    ((∀ i ∈ f.items, ∀ x, i.item ≠ .other x) → S.timelineArgs q f = (askedOf S q).args (f.items.map R.placed)) := by
  have first : S.timelineArgs q f = itemsV f.items :: ((askedOf S q).args (f.items.map R.placed)).tail := by
    simp only [Services.timelineArgs, askedOf, Asked.args, List.tail_cons, Services.countryV, Services.nonceV]
    split <;> split <;> rfl
  refine ⟨first, fun known => ?_⟩
  rw [first]
  simp only [Asked.args, List.tail_cons, List.map_map, itemsV]
  congr 2
  exact List.map_congr_left fun i mem => (R.placed_v i (known i mem)).symm

/-- **The servers use the published conversions.** Each part starts from a run of the text. If the text panics, nothing is
assumed about the server. -/
structure Reads.Faithful (R : Reads X) (s : Site X) : Prop where
  posts : ∀ (q : Query X) (xs : List X) (ps : List Entry.Post),
    run (needsOf s.servers.base R.label q).full Src.candidatesToScoredPosts [queryV q, .list ((xs.map R.candidate).map candV)] =
      .ok (.list (ps.map postV)) → (s.servers.posts q xs).map s.post = ps
  /-- `VideoCarouselModule { videos }` -/
  carousel : ∀ xs, R.kind (s.carousel xs) = .carousel (xs.map s.post)
  /-- The server reads a post itself. It never comes as another kind. -/
  plain : ∀ x p, R.kind x ≠ .post p
  timeline : ∀ (q : Query X) (f : Feed X) (h : History X Built) (v : V X),
    run (R.outside h).timelineFile Src.makeUrtTimeline ((askedOf s.servers.base q).args (f.items.map R.placed)) = .ok v →
      R.timeline (s.servers.base.timeline (s.servers.base.timelineArgs q f) h) = v

namespace Reads.Faithful
variable {R : Reads X}

/-- The condition is only about the servers, not about the components of the pipelines. -/
theorem running (F : R.Faithful s) : R.Faithful s.running := ⟨F.posts, F.carousel, F.plain, F.timeline⟩

/-! ## Posts -/

/-- **The posts of the server are those of the text**: one for each candidate, in the same order, each made of its candidate alone. -/
theorem posts_are (F : R.Faithful s) (q : Query X) (xs : List X) :
    (s.servers.posts q xs).map s.post = xs.map fun x => Entry.toPost (entryQuery s.servers.base q) R.label (R.candidate x) := by
  rw [F.posts q xs _ (post_run (needsOf s.servers.base R.label q) (queryV q) (xs.map R.candidate) (entryQuery s.servers.base q)
    (by rw [entry_shows]; rfl) rfl)]
  exact List.map_map

/-- A post in the feed. -/
def item (R : Reads X) (s : Site X) (q : Query X) (x : X) : Entry.Post := Entry.toPost (entryQuery s.servers.base q) R.label (R.candidate x)

/-- **What Phoenix hands to For You**, opened: a post for each selected candidate, in the order of Phoenix, and then the
carousel with its videos in their order, if the cell holds one that is not empty. -/
theorem phoenix_items (F : R.Faithful s) (c : Cells X) (r : Delivery.Result (Query X) X) :
    (s.items c r).map R.placed = r.selected.map (fun x => ⟨0, .post (item R s (Site.found c r).whole x)⟩) ++
      ((c.carousel.filter (!·.isEmpty)).map fun vs => ⟨0, .carousel (vs.map (item R s (Site.found c r).whole))⟩).toList := by
  have opened (q : Query X) (xs : List X) : (s.servers.posts q xs).map s.post = xs.map (item R s q) := F.posts_are q xs
  simp only [Site.items, List.map_append, List.map_map]
  congr 1
  · have : (R.placed ∘ fun x => (⟨0, .post (s.post x)⟩ : FeedItem X)) = (fun p => (⟨0, .post p⟩ : Placed X)) ∘ s.post := rfl
    rw [this, ← List.map_map, opened, List.map_map]
    rfl
  · cases c.carousel.filter (!·.isEmpty) with
    | none => rfl
    | some vs => simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, Reads.placed, F.carousel, opened]

theorem phoenix_tweets (F : R.Faithful s) (c : Cells X) (r : Delivery.Result (Query X) X) :
    tweets (s.items c r) = r.selected.map fun x => (R.candidate x).tweetId := by
  have own (is : List (FeedItem X)) : tweets is = is.filterMap fun i => match i.item with | .post p => some p.tweetId | _ => none := rfl
  have posts : ∀ xs : List X, tweets (xs.map fun x => (⟨0, .post (s.post x)⟩ : FeedItem X)) = (xs.map s.post).map (·.tweetId) := by
    intro xs
    rw [own, List.filterMap_map, List.map_map, ← List.filterMap_eq_map]
    rfl
  have rest : tweets ((c.carousel.filter (!·.isEmpty)).map fun vs => (⟨0, .other (s.carousel (s.servers.posts (Site.found c r).whole vs))⟩ : FeedItem X)).toList = [] := by
    cases c.carousel.filter (!·.isEmpty) <;> rfl
  rw [Site.items]
  have split (a b : List (FeedItem X)) : tweets (a ++ b) = tweets a ++ tweets b := List.filterMap_append
  simp only [split, posts, rest, List.append_nil, F.posts_are, List.map_map]
  rfl

/-! ## The timeline -/

theorem shown_posts (O : Outside X) (is : List (FeedItem X)) (plain : ∀ x p, R.kind x ≠ .post p) :
    Entry.shownPosts (((is.map R.placed).map O.feedItem).map (·.item)) = (tweets is).map Entry.i64 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨n, i⟩ := i
    simp only [List.map_cons, Entry.shownPosts, tweets, List.filterMap_cons] at ih ⊢
    cases i with
    | other x =>
      simp only [Reads.placed, Outside.feedItem]
      cases e : R.kind x with
      | post p => exact absurd e (plain x p)
      | _ => simpa only [Outside.item] using ih
    | post p => simp only [Reads.placed, Outside.feedItem, Outside.item, List.map_cons]; rw [ih]
    | _ => simpa only [Reads.placed, Outside.feedItem, Outside.item] using ih

/-- **The timeline that the server gets for the feed `f`.** Its entries are, line by line, those of the model: the top cursor,
an entry for each item that gives one, in the order of the feed, and the bottom cursor. The posts that they stand for are those
of the feed, all of them and in that order. The sort indexes fall by one from entry to entry. -/
theorem timeline_is (F : R.Faithful s) (q : Query X) (f : Feed X) (h : History X Built)
    (works : (R.outside h).Works (askedOf s.server q) (f.items.map R.placed)) (client : Entry.Client) (context : Entry.Context) :
    let model := Entry.timeline client (R.outside h).now .home ((askedOf s.server q).input context) ((f.items.map R.placed).map (R.outside h).feedItem)
    ∃ orders entries acts, R.timeline (s.servers.base.timeline (s.server.timelineArgs q f) h) = Outside.responseV (pageOf q.requestType) orders entries acts ∧
      entries.map Outside.line = model.entries.map (fun e => some ((R.outside h).lineOf e)) ∧
      model.entries.filterMap Entry.Entry.focal = (tweets f.items).map Entry.i64 ∧
      (entries.filterMap Outside.line).Pairwise (fun a b => b.sort < a.sort) := by
  intro model
  obtain ⟨covers, entries, acts, ran, lines, -⟩ := (R.outside h).timeline_run _ _ works client context
  refine ⟨_, entries, acts, F.timeline q f h _ ran, lines, ?_, ?_⟩
  · rw [Entry.timeline_posts, shown_posts _ _ F.plain]
  · have flat : entries.filterMap Outside.line = model.entries.map (R.outside h).lineOf := by
      have := congrArg (List.filterMap _root_.id) lines
      rw [List.filterMap_map, List.filterMap_map] at this
      rw [← List.filterMap_eq_map]
      exact this
    rw [flat, List.pairwise_map]
    exact Entry.timeline_strictly_descends ..

/-! ## The whole path -/

/-- **The URT methods, from the request to the timeline before it is encoded.** A method that comes back refused the request,
or it answers with the encoded timeline `T` of a feed `f`. The posts of `f` are those that For You selected, in that order. Where
the text of `make_urt_timeline` can run (`Works`), `T` is the timeline of `f`: each of these posts has one entry, in
that order. -/
theorem urt_path (F : R.Faithful s) (d : s.Sound) (e : Method) (urt : e = .urt ∨ e = .urtDebug) (n : Nat) (meta_ : X)
    (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History X Built} {v : V X} {outs : List (V X)}
    (done : ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ q f h₁ h₂ t₁,
      let T := s.servers.base.timeline (s.server.timelineArgs q f) h₂
      s.server.feed q h₁ = .ok f t₁ ∧
      v = (match s.servers.base.serialize T with
        | some b => .ok (respondV (e.header s.server meta_) (ServerProof.urtMessage b))
        | none => .err (statusV .internal)) ∧
      ((q.userId ∈ Entry.testUsers ∧ f.items = []) ∨
        q.userId ∉ Entry.testUsers ∧ ∃ m, Happened s h₁ q m ∧ tweets f.items = tweets ((whole s h₁ m q).execute q).selected) ∧
      ((R.outside h₂).Works (askedOf s.server q) (f.items.map R.placed) → ∀ (client : Entry.Client) (context : Entry.Context),
        let model := Entry.timeline client (R.outside h₂).now .home ((askedOf s.server q).input context) ((f.items.map R.placed).map (R.outside h₂).feedItem)
        ∃ orders entries acts, R.timeline T = Outside.responseV (pageOf q.requestType) orders entries acts ∧
          entries.map Outside.line = model.entries.map (fun e => some ((R.outside h₂).lineOf e)) ∧
          model.entries.filterMap Entry.Entry.focal = (tweets f.items).map Entry.i64 ∧
          (entries.filterMap Outside.line).Pairwise (fun a b => b.sort < a.sort)) := by
  rcases ForYouPath.posts d e n meta_ p os done with a | ⟨q, f, h', t₁, t₂, fed, shows, sel⟩
  · exact .inl a
  · let h₂ := (h' ++ t₁) ++ [.call (Services.timelineCall (s.server.timelineArgs q f))]
    refine .inr ⟨q, f, h', h₂, t₁, fed, ?_, sel, fun works client context => F.timeline_is q f h₂ works client context⟩
    rcases urt with rfl | rfl <;>
    · have r := shows.1
      simp only [Rendered] at r
      change (match s.servers.base.serialize (s.servers.base.timeline (s.server.timelineArgs q f) h₂) with
        | some b => _ | none => _) at r
      cases x : s.servers.base.serialize (s.servers.base.timeline (s.server.timelineArgs q f) h₂) <;> simp only [x] at r ⊢ <;> exact r

end Reads.Faithful

end OutputProof
