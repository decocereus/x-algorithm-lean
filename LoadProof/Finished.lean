import LoadProof.Example
import OuterCompositionProof.Finished

/-!
**The count is true of real requests.** For every published `Setup` and every For You method, `request_count` holds of `Example.server` with nothing left to assume (`counted`). Then the kernel runs some whole requests.
-/
namespace LoadProof.Example
open ServerProof (Query FeedItem History V requestV statusV)
open HandlerProof WiringProof PathProof
open StageProof (Trace sourceCall)
open OuterComposition
open OuterComposition.Example (Z Case thing forms clients U noReplies caller message itemsIn)
open BlenderProof (Selected postsOf)
open OuterFilter (early)
open SharedTimeline (liveLinked)
open ForYou

/-! ## No more items than the clients gave -/

theorem serialized_length {C : OuterSource.Clients} : ∀ {l : List OuterSource.Val} {r : List OuterSource.Made}, OuterSource.serialized C l = .ok r → r.length = l.length
  | [], _, e => by injection e with e; rw [← e]; rfl
  | v :: l, r, e => by
    unfold OuterSource.serialized at e
    split at e
    · cases e
    · split at e
      · next h => injection e with e; rw [← e, List.length_cons, serialized_length h, List.length_cons]
      · cases e

theorem pushed_few {C : OuterSource.Clients} {a : OuterSource.Asked} {l : List OuterSource.Made} (e : OuterSource.pushed C a = .gave (.ok l)) : l.length ≤ 1 := by
  have one {α : Type} {c : OuterSource.Call α} {f : α → OuterSource.Reply} (h : c.then f = .gave (.ok l)) : ∃ v, f v = .gave (.ok l) := by
    cases c with
    | gave v => exact ⟨v, h⟩
    | _ => cases h
  unfold OuterSource.pushed at e
  split at e
  · injection e with e; injection e with e; rw [← e]; simp
  · obtain ⟨m, e⟩ := one e
    split at e
    · obtain ⟨fs, e⟩ := one e; injection e with e; injection e with e; rw [← e]; simp
    all_goals cases e <;> simp

theorem reply_few (c : Case) (d : OuterSource.Kind) (a : OuterSource.Asked) {l : List OuterSource.Made} (e : d.reply (clients c) a = .gave (.ok l)) : l.length ≤ c.ads.length + c.prompts + 1 := by
  cases d with
  | ads => injection e with e; injection e with e; rw [← e, List.length_map, List.length_map]; omega
  | who => injection e with e; injection e with e; rw [← e]; simp
  | prompts => injection e with e; have := serialized_length e; rw [List.length_replicate] at this; omega
  | push => have := pushed_few e; omega
  | strato => injection e with e; injection e with e; rw [← e]; simp
  | direct => injection e with e; injection e with e; rw [← e]; simp
  | survey => injection e with e; injection e with e; rw [← e]; simp

/-- Phoenix's items are its posts, and at most one carousel. -/
theorem items_length {X : Type} (s : Site X) (c : Cells X) (r : Delivery.Result (Query X) X) : (s.items c r).length ≤ (postsOf (s.items c r)).length + 1 := by
  unfold Site.items
  rw [posts_append, List.length_append, List.length_append]
  have a : ∀ l : List X, (postsOf (l.map fun x => (⟨0, .post (s.post x)⟩ : FeedItem X))).length = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [posts_are] at *; rw [List.map_cons, List.length_cons, ← ih]; rfl
  have b : ∀ o : Option (FeedItem X), o.toList.length ≤ 1 := fun o => by cases o <;> simp
  rw [a, List.length_map]
  have := b ((c.carousel.filter (!·.isEmpty)).map fun vs => ⟨0, .other (s.carousel (s.servers.posts (Site.found c r).whole vs))⟩)
  omega

theorem merged_length {X : Type} {b : Nat} : ∀ {rs : List (Option (List (FeedItem X)))}, (∀ o ∈ rs, (o.getD []).length ≤ b) → (merged rs).length ≤ rs.length * b
  | [], _ => Nat.zero_le _
  | o :: rs, h => by
    have a := h o (by simp); have r := merged_length (rs := rs) fun o m => h o (by simp [m])
    show (o.getD [] ++ merged rs).length ≤ _
    rw [List.length_append, List.length_cons, Nat.succ_mul]; omega

variable {S : Setup}

theorem flow_few {h : History Z Built} {u : Trace (Query Z) (FeedItem Z) Built} {r : Delivery.Result (Query Z) (FeedItem Z)} {rs : List (Option (List (FeedItem Z)))} {out : Selected Z}
    (F : Flow (world S) (liveLinked U (server S)) h u r rs out) : (merged rs).length ≤ 8 * (S.c.ads.length + S.c.prompts + 36) := by
  obtain ⟨len, each⟩ := F.each
  have eight : rs.length ≤ 8 := by rw [len]; exact Nat.le_trans (List.length_filter_le ..) (by decide +kernel)
  refine Nat.le_trans (merged_length (b := S.c.ads.length + S.c.prompts + 36) fun o m => ?_) (Nat.mul_le_mul_right _ eight)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
  have li : i < (OuterComposition.asked (liveLinked U (server S)) h r.query).length := len ▸ (List.getElem?_eq_some_iff.1 hi).1
  have hk := List.getElem?_eq_getElem li
  have wired := (List.mem_filter.1 (List.mem_of_getElem? hk)).1
  have a := each i _ o hk hi
  generalize (OuterComposition.asked (liveLinked U (server S)) h r.query)[i] = k at a hk wired
  obtain ⟨_, _, _, _, ran⟩ := F.joined
  have from_ := (OuterSource.texts_from (T := OuterSource.Kind.text) (D := forms) (C := fun _ _ => clients S.c) (b := false) (s := withFilters (fun _ => world S) (liveLinked U (OuterComposition.Example.base S.c))) h _ _ _ _ ran).2 i _ o
    (by rw [List.getElem?_map, hk]; rfl) hi r.query k
  cases a with
  | phoenix g =>
    rcases g with ⟨-, rfl⟩ | ⟨-, v, t', r', did, rfl⟩
    · exact Nat.zero_le _
    · have few := phoenix_size did
      have posts := congrArg List.length (items_posts U (server S) ((liveLinked U (server S)).cells (Site.asked (h ++ v) r.query) r.query t') r')
      rw [List.length_map] at posts
      show ((liveLinked U (server S)).items _ (returned r')).length ≤ _
      have all := items_length ((liveLinked U (server S)).toSite) ((liveLinked U (server S)).cells (Site.asked (h ++ v) r.query) r.query t') (returned r')
      omega
  | gave known _ =>
    obtain ⟨h', t, e⟩ := from_ _ rfl known
    rw [OuterSource.runOf_text] at e
    rcases OuterSource.answer_ok _ e with ⟨l, gave, e⟩ | ⟨_, -, e⟩
    · have := reply_few _ _ _ gave
      injection e with e; rw [e]; show (List.map _ l).length ≤ _; rw [List.length_map]; omega
    · cases e
  | failed => exact Nat.zero_le _

/-! ## The theorem for this server -/

/-- **Every finished request to this server has the count**, for each published setup, all four methods and any history. The one condition is that the clients of the setup give fewer than 2^50 ads and prompts. -/
theorem counted (P : S.Plain) (few : S.c.ads.length + S.c.prompts < 2 ^ 50) (e : Method) (n : Nat) (meta_ : Z) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History Z Built} {v : V Z} {outs : List (V Z)}
    (done : ends U e h (ServerProof.run ((liveLinked U (server S)).server.world (n + 6)) e.text [(liveLinked U (server S)).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ q f h', Response U (server S) e meta_ q f (h ++ t) v ∧ ((q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨
      ∃ u r rs out, let phoenix := phoenixItems (liveLinked U (server S)) h' r.query rs
        (liveLinked U (server S)).ForYouDid h' q u r ∧ Flow (world S) (liveLinked U (server S)) h' u r rs out ∧ (postsOf phoenix).length ≤ 35 ∧
        Account (world S).blender (world S).filters r.query phoenix (merged rs) out.items f.items) := by
  obtain ⟨d, T, J, z⟩ := met S P.sets
  refine request_count U (fun _ => noReplies) (server S) d T J z e (fun _ _ => rfl) (fun h q u r rs out _ F => ⟨⟨[], published P r.query⟩, linked P r.query, _, _, _, page _ ?_⟩) n meta_ p os done
  have a := (OuterFilter.early_sublist (world S).filters r.query (merged rs)).length_le
  have b := flow_few F
  omega

/-! ## Whole requests, run by the kernel -/

def busy (posts prompts : Nat) (ads := twelve) : Setup := { c := { posts, ads, prompts } }

/-- `get_for_you_feed` on this server, for a viewer whose request names no pushed post. -/
def answer (S : Setup) := ends U .plain [] (ServerProof.run ((liveLinked U (server S)).server.world 6) Method.plain.text [(liveLinked U (server S)).server.server, requestV caller (some (message 0)) (Method.plain.given [])] [])
def response (S : Setup) : Option (List (String × Int)) := match answer S with | .ok (v, _) _ => itemsIn v | _ => none

/-- How many posts, ads and other items there are. -/
def tally (l : List (String × Int)) : Nat × Nat × Nat := (l.countP (·.1 = "Item::Post"), l.countP (·.1 = "Item::Ad"), l.countP fun i => i.1 ≠ "Item::Post" ∧ i.1 ≠ "Item::Ad")

theorem items_in (header : Z) (f : ServerProof.Feed Z) : itemsIn (.ok (ServerProof.respondV header (ServerProof.feedMessage f))) = some (f.items.map OuterComposition.Example.shown) := by
  show some (((ServerProof.asItems (ServerProof.itemsV f.items)).getD []).map _) = _
  rw [ServerProof.asItems_enc]; rfl

/-- **A whole call of `get_for_you_feed`, with the published switches and the load from its text.** Phoenix has 35 posts, the ad server twelve ads and the prompt service 14 prompts. The response has 25 posts, 9 ads
and 14 prompts. -/
theorem busiest : (response (busy 35 14)).map tally = some (25, 9, 14) := by decide +kernel

/-- **And the count is true of it.** So `counted` speaks of a request that finished, was not refused, and has ads and lost posts. Ten posts are lost here and nine ads are shown. -/
theorem finished : ∃ v outs t, answer (busy 35 14) = .ok (v, outs) t ∧ ∃ q f h' u r rs out, let s := liveLinked U (server (busy 35 14)); let W := world (busy 35 14)
    v = .ok (ServerProof.respondV (Method.plain.header s.server caller) (ServerProof.feedMessage f)) ∧ tally (f.items.map OuterComposition.Example.shown) = (25, 9, 14) ∧
    s.ForYouDid h' q u r ∧ Flow W s h' u r rs out ∧ Account W.blender W.filters r.query (phoenixItems s h' r.query rs) (merged rs) out.items f.items := by
  have e := busiest
  unfold response at e
  split at e
  · next v outs t done =>
    refine ⟨v, outs, t, done, ?_⟩
    rcases counted (S := busy 35 14) ⟨rfl, fun _ h => by cases h⟩ (by decide +kernel) .plain 0 caller (some (message 0)) [] done with ⟨err, rfl, -⟩ | ⟨q, f, h', shows, who⟩
    · cases e
    · have shows' : v = _ := shows
      rw [shows', items_in] at e
      have e := Option.some.inj e
      rcases who with ⟨-, rfl⟩ | ⟨u, r, rs, out, did, F, -, A⟩
      · cases e
      · exact ⟨q, f, h', u, r, rs, out, shows, e, did, F, A⟩
  · cases e

end LoadProof.Example
