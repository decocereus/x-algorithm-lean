import CacheProof.Example
import CacheProof.Back

/-!
The server of `CacheProof.Example` meets every assumption of `Survive` and `Network`, whatever its cases say.
-/
namespace CacheProof.Example
open StageProof (Trace sourceCall)
open PathProof ServerProof HandlerProof WiringProof RouteProof
open ForYou
open ReplyProof.Example (Post)
open ReplyProof (Pair)
open NetworkProof (KeyOf cachedPosts)

variable (c : Case) (e : Bytes)

theorem faithful (h : History X Built) : (pair c h).Faithful where
  made q p := ReplyProof.Example.faithful.made q p
  hydrated ids u := ReplyProof.Example.faithful.hydrated ids u
  held _ _ h := by cases h
  update a b v h := ReplyProof.Example.faithful.update a.post b.post v h
  small _ := ⟨show (1 : Int) < ReplyProof.two64 by decide, show (2 : Int) < ReplyProof.two64 by decide⟩

theorem text_thunder (f a w m : Bool) : (((RouteProof.components.find? (·.name == "ThunderSource")).bind ((store f a w).enabled fun _ => .ofBool m)).getD false) = !a := by
  cases f <;> cases a <;> cases w <;> cases m <;> decide +kernel

theorem text_reader (f a w m : Bool) :
    (((RouteProof.components.find? (·.name == "FollowingRepliedUsersHydrator")).bind ((store f a w).enabled fun _ => .ofBool m)).getD false) = (m && w) := by
  cases f <;> cases a <;> cases w <;> cases m <;> decide +kernel

theorem text_first (f a w : Bool) (n : Option Int) : (text f a w n scoredPosts).getD false = true := by
  have : ∀ m : Bool, ((condition scoredPosts).bind ((store f a w).enabled fun _ => .ofBool m)).getD false = true := by
    cases f <;> cases a <;> cases w <;> decide +kernel
  exact this _

theorem idle (k : Built) : ∀ (h : History X Built) (q : Query X) (cs : List X) (o), k.type ≠ "InNetworkCandidateHydrator" →
    (((inner c e h).hydrator k).comp.apply q cs o) = cs := by
  intro h q cs o n
  show (withEnable _ (if k.type = _ then _ else _)).comp.apply q cs o = cs
  rw [ite_eq_right n]
  exact ReplyProof.Example.idle_applies _ (fun _ _ => rfl) q cs o

theorem net_keeps {I : Type} (φ : X → I) (keep : ∀ (i : X) b, φ { i with net := b } = φ i) (k : Built) (h : History X Built) (q : Query X) (cs : List X) (o) :
    (((inner c e h).hydrator k).comp.apply q cs o).map φ = cs.map φ := by
  by_cases n : k.type = "InNetworkCandidateHydrator"
  · show ((withEnable _ (if k.type = _ then _ else _)).comp.apply q cs o).map φ = _
    rw [ite_eq_left n]
    have go : ∀ (cs : List X) rs, (Delivery.updateAll (fun a (b : X) => { a with net := b.net }) cs rs).map φ = cs.map φ := by
      intro cs
      induction cs with
      | nil => intro rs; cases rs <;> rfl
      | cons c cs ih => intro rs; cases rs with
        | nil => rfl
        | cons r rs => cases r <;> simp only [Delivery.updateAll, List.map_cons, ih, keep]
    unfold withEnable Hydration.Part.comp HydrationProof.Hyd.comp
    dsimp only
    split
    · split
      · unfold HydrationProof.settle; exact go _ _
      · rfl
    · rfl
  · rw [idle c e k h q cs o n]

theorem sound : (server c e).Sound ∧ Pair.InPhoenix (pair c) (server c e) := by
  refine Pair.living_sound (P := pair c) (faithful c) (fun h q => text_first q.inNetworkOnly (isCached q) c.faces (if h.isEmpty then c.followers else c.later)) (fun h k q t => ?_) (fun h k q t => ?_) (fun h k m t q cs o => ?_) fun _ _ _ _ _ _ h => h
  · show (text _ _ _ _ k).getD false = _
    unfold text condition
    rw [t]
    exact text_thunder _ _ _ _
  · show (text _ _ _ _ k).getD false = _
    unfold text condition more
    rw [t, text_reader, ite_eq_left rfl]
    unfold Pair.reads pair
    rfl
  · have n : ∀ k ∈ phoenix.post, k.type ≠ "InNetworkCandidateHydrator" := by decide +kernel
    exact congrArg _ (idle c e k h q cs o (n k m))

theorem replies_kept (type : String) (q r : Query X) : (NetworkProof.effect type q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies := by
  unfold NetworkProof.effect; split <;> rfl

theorem fresh : Pair.Fresh (pair c) (server c e) := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => replies_kept _ _ _, fun _ _ _ _ _ => replies_kept _ _ _⟩

theorem reads {C : Type} (h : History X Built) (W : Works (Query X) C) (s : W.store = (works c C h).store) : NetworkProof.Reads W where
  flag q := by rw [s]; rfl
  cached q b hb := by rw [s]; show Activation.V.ofBool (isCached q) = _; rw [isCached, hb]

theorem known : ∀ w ∈ [forYou, phoenix], ∀ k ∈ w.query ++ w.dependent, k.type ∈ NetworkProof.Src.updates.map (·.1) := by decide +kernel

theorem cached : Cached (cache e) (server c e) where
  faithful := ⟨fun h _ k m q r => NetworkProof.update_text k.type (known forYou (by simp) k m) q r, fun h _ k m q r => NetworkProof.update_text k.type (known phoenix (by simp) k m) q r,
    fun h => reads c h _ rfl⟩
  key _ := rfl
  field f := by
    refine ⟨rfl, ?_⟩
    show cellsOf (.list ((f.posts.map Val.cand).filterMap _)) = f.posts
    unfold cellsOf
    generalize f.posts = ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, List.filterMap_cons]; exact congrArg _ ih
  blank := rfl
  hydrate h past k q t := by
    show (if k.type = _ then _ else _) = _
    rw [ite_eq_left t]; rfl
  source h q past rs t x := by
    have ty : cachedPosts.type = "CachedPostsSource" := by decide +kernel
    change StageRunner.inTurn ((pair c h).ask (inner c e h)) false [sourceCall q cachedPosts] past = _ at x
    rw [StageRunner.inTurn, ite_eq_right (by simp)] at x
    obtain ⟨r, t1, _, x1, y1, e1⟩ := ReplyProof.split x
    obtain ⟨rest, t2, _, x2, y2, e2⟩ := ReplyProof.split y1
    obtain ⟨rfl, -⟩ := ReplyProof.made y2
    obtain ⟨rfl, -⟩ := ReplyProof.made x2
    obtain ⟨u, z, -⟩ := ReplyProof.called (show StageProof.call _ (if cachedPosts.type = "ThunderSource" then _ else pure ((inner c e h).source cachedPosts q)) past = _ from x1)
    rw [ite_eq_right (by rw [ty]; decide)] at z
    obtain ⟨rfl, -⟩ := ReplyProof.made z
    show [some (if cachedPosts.type = _ then _ else _)] = _
    rw [ite_eq_left ty]; rfl

/-! ## The two runs -/

theorem ended {c : Case} {e : Bytes} {h : History X Built} {x : Run X} (is : runOf c e h = some x) : x.Ended (server c e) := by
  unfold runOf at is
  split at is
  · next r pre p =>
    injection is with is
    subst is
    exact ⟨rfl, rfl, pre, [], p, rfl⟩
  · cases is

theorem typed {c : Case} {e : Bytes} {x : Run X} (n : x.Ended (server c e)) : ∃ b, x.r.query.hidden.hasCachedPosts = .bool b := by
  obtain ⟨before, ran, mid, rs, picked, rest, all, past, lost, _, _, _, _, T, _⟩ := handed ((sound c e).2 x.h).still ((sound c e).1.inner x.h) phoenix _ n.dispatched
  obtain ⟨q₁, _, _, _, _, _, _, _, _, ⟨m, _, e1⟩, ⟨_, _, e2⟩, _⟩ := T
  have e2 : x.r.query = q₁ := by
    rw [e2]
    show Delivery.hydrateQuery ((phoenix.dependent.filter _).map _) q₁ = q₁
    rw [places.1]; rfl
  rw [e2, e1]
  refine NetworkProof.hydrate_keeps (P := fun q : Query X => ∃ b, q.hidden.hasCachedPosts = .bool b) (fun y hy r er acc a => ?_) ⟨false, n.new⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
  show ∃ b, (NetworkProof.effect k.type acc r).hidden.hasCachedPosts = .bool b
  rw [NetworkProof.effect_cached]
  split
  · next t =>
    change ((if k.type = _ then _ else _ : Option (Except String (Query X)))).bind Except.toOption = some r at er
    rw [ite_eq_left t, Cache.answer_eq] at er
    split at er
    · cases er
    · injection er with er; subst er; exact ⟨false, rfl⟩
    · next f _ => injection er with er; subst er; exact ⟨f.use, rfl⟩
  · exact a

/-- The components keep every property that has nothing to do with the score. -/
theorem keeps {I : Type} (φ : X → I) (keep : ∀ (i : X) s, φ { i with score := s } = φ i) (h : History X Built) (q : Query X) :
    Keeps ((server c e).inner h).on phoenix ((server c e).innerRun h).leaves φ q where
  filters k _ _ cs st h' r t x c m := by
    injection x with x _; subst x; exact m
  scorers k _ _ cs rs h' r t x := by
    injection x with x _
    subst x
    show (Delivery.updateAll _ _ _).map φ = _
    have go : ∀ (cs : List X) rs, (Delivery.updateAll (fun a (b : X) => { a with score := b.score }) cs rs).map φ = cs.map φ := by
      intro cs
      induction cs with
      | nil => intro rs; cases rs <;> rfl
      | cons c cs ih => intro rs; cases rs with
        | nil => rfl
        | cons r rs => cases r <;> simp only [Delivery.updateAll, List.map_cons, ih, keep]
    exact go _ _
  selector _ cs h' r t x p m := by
    injection x with x _
    subst x
    change p ∈ (if h.isEmpty = true then _ else _ : List X × List X).1 ++ (if h.isEmpty = true then _ else _ : List X × List X).2 at m
    split at m
    · rcases List.mem_append.mp m with m | m <;> exact (List.mem_filter.mp m).1
    · rcases List.mem_append.mp m with m | m <;> exact (List.mem_filter.mp m).1

theorem early_ {I : Type} (φ : X → I) (keep : ∀ (i : X) b, φ { i with net := b } = φ i) (h : History X Built) (q : Query X) :
    Early ((server c e).inner h).on phoenix ((server c e).innerPart h) φ q := fun past k m _ cs o => by
  have n : ∀ k ∈ phoenix.hydrators, k.type ≠ "FollowingRepliedUsersHydrator" := by decide +kernel
  show (((if k.type = _ then _ else _ : Hydration.Part (Query X) X)).comp.apply q cs o).map φ = _
  rw [ite_eq_right (n k m)]
  exact net_keeps c e φ keep k h q cs o

/-! ## The entry -/

/-- What comes back of a post: all but its score. -/
def strip (i : X) : X := { i with score := none }

theorem unpack_pack (i : X) (n : Nat) (rest : Bytes) : unpackAll (n + 1) (pack i ++ rest) = (unpackAll n rest).map (strip i :: ·) := by
  obtain ⟨⟨t, a, r, fs⟩, s, o, w⟩ := i
  have l : (fs.map UInt64.toNat).length = fs.length := List.length_map ..
  have m : (fs.map UInt64.toNat).map UInt64.ofNat = fs := by
    rw [List.map_map]; exact (List.map_congr_left fun x _ => UInt64.ofNat_toNat).trans (List.map_id' fs)
  show unpackAll (n + 1) (_ :: _ :: _ :: _ :: _ :: _ :: (fs.map UInt64.toNat ++ rest)) = _
  rw [unpackAll, List.drop_left' l, List.take_left' l]
  refine congrArg (fun x => (unpackAll n rest).map (x :: ·)) ?_
  unfold unpackOne strip
  rw [m]
  cases r <;> cases o <;> rcases w with _ | _ | _ <;> simp

theorem unpack_all : ∀ (cs : List X) (n : Nat), cs.length ≤ n → unpackAll n (cs.flatMap pack) = some (cs.map strip)
  | [], n, _ => by cases n <;> rfl
  | c :: cs, n + 1, h => by
    rw [List.flatMap_cons, unpack_pack, unpack_all cs n (by simpa using h)]; rfl

theorem pack_long (cs : List X) : cs.length ≤ (cs.flatMap pack).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have one : 0 < (pack c).length := by simp [pack]
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem carries {I : Type} (φ : X → I) (keep : ∀ i : X, φ (strip i) = φ i) (a b : Bytes) : Carries φ (outside a) (outside b) := by
  intro cs bytes json ds w u d
  have w : cs.flatMap pack = bytes := by injection w
  have u : bytes = json := by injection u
  subst u w
  have long := pack_long cs
  change (match unpackAll _ _ with | some cs => Except.ok cs | none => .error "json") = _ at d
  rw [unpack_all cs _ long] at d
  injection d with d
  subst d
  rw [List.map_map]; exact List.map_congr_left fun i _ => keep i

/-! ## What is left -/

theorem thunder_plain (h : History X Built) (q : ReplyProof.Asked) (p : ReplyProof.Light) : (pair c h).shown ((pair c h).read (ReplyProof.candidateV q p)) = [] := rfl

/-- No source but the cache gives user ids, if Thunder's posts have none and the others give none. -/
theorem sources_plain {Q C : Type} (P : Pair Q C) (W : Works Q C) (q : Q) (made : ∀ q p, P.shown (P.read (ReplyProof.candidateV q p)) = [])
    (others : ∀ k ∈ phoenix.sources, k ≠ cachedPosts → ∀ i ∈ (W.source k q).getD [], P.shown i = []) : ∀ (ks : List Built) (past rs t), (∀ k ∈ ks, k ∈ phoenix.sources) →
    cachedPosts ∉ ks → StageProof.each (P.ask W) (ks.map (sourceCall q)) past = .ok rs t → ∀ i ∈ rs.flatMap (·.getD []), P.shown i = []
  | [], past, rs, t, _, _, x => by obtain ⟨rfl, -⟩ := ReplyProof.made x; intro i m; cases m
  | k :: ks, past, rs, t, sub, no, x => by
    obtain ⟨r, t1, _, x1, y1, e1⟩ := ReplyProof.split x
    obtain ⟨rest, t2, _, x2, y2, e2⟩ := ReplyProof.split y1
    obtain ⟨rfl, -⟩ := ReplyProof.made y2
    have later := sources_plain P W q made others ks _ _ _ (fun k m => sub k (by simp [m])) (fun m => no (by simp [m])) x2
    obtain ⟨u, z, -⟩ := ReplyProof.called (show StageProof.call _ (if k.type = "ThunderSource" then _ else pure (W.source k q)) past = _ from x1)
    have first : ∀ i ∈ r.getD [], P.shown i = [] := by
      split at z
      · have y : P.reply (P.source (past ++ [⟨.comp .source k, "run", [.query q, .tag "PipelineStage::Source"]⟩]) q none) = some r := by
          unfold Pair.fetching at z
          split at z
          · next w => injection z with z; rw [w, ← z]; rfl
          · next w => injection z with z; rw [w, ← z]; rfl
          all_goals cases z
        rw [(P.source_did _ _ none y).1]
        intro i m
        cases g : P.got (past ++ [⟨.comp .source k, "run", [.query q, .tag "PipelineStage::Source"]⟩]) q with
        | none => rw [g] at m; cases m
        | some ps =>
          rw [g] at m
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp m
          exact made _ p
      · obtain ⟨rfl, -⟩ := ReplyProof.made z
        exact others k (sub k (by simp)) fun t => no (by rw [t]; simp)
    intro i m
    rcases List.mem_append.mp (show i ∈ r.getD [] ++ rest.flatMap (·.getD []) from m) with m | m
    · exact first i m
    · exact later i m

theorem plain (y : Run X) : Plain (server c e) (pair c) y where
  sources ks past rs t sub no x := by
    change StageRunner.inTurn ((pair c y.h).ask (inner c e y.h)) false (ks.map (sourceCall y.r.query)) past = _ at x
    rw [StageRunner.inTurn, ite_eq_right (by simp)] at x
    refine sources_plain (pair c y.h) (inner c e y.h) y.r.query (thunder_plain c y.h) (fun k m n i mi => ?_) ks past rs t sub no x
    have u : ∀ k ∈ phoenix.sources, k.type = "CachedPostsSource" → k = cachedPosts := by decide +kernel
    change i ∈ (some (if k.type = "CachedPostsSource" then _ else if k.type = "PopularPostsSource" then rest c else [])).getD [] at mi
    rw [ite_eq_right fun t => n (u k m t)] at mi
    split at mi
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mi
      rfl
    · cases mi
  early := early_ c e _ (fun _ _ => rfl) y.h y.r.query
  keep := keeps c e _ (fun _ _ => rfl) y.h y.r.query

/-- The two properties that `mark_from` follows. -/
def idNet (i : X) : UInt64 × Option Bool := (i.post.tweet, i.net)

theorem late_net (h : History X Built) (q : Query X) : Late ((server c e).inner h).on phoenix ((server c e).innerRun h).leaves ((server c e).innerPart h) idNet q where
  filters k m q cs st h' r t x i mi := by injection x with x _; subst x; exact mi
  hydrators past k m _ cs o := by
    show (((if k.type = _ then _ else _ : Hydration.Part (Query X) X)).comp.apply q cs o).map idNet = _
    split
    · have go : ∀ (cs : List X) rs, (Delivery.updateAll (pair c h).update cs rs).map idNet = cs.map idNet := by
        intro cs
        induction cs with
        | nil => intro rs; cases rs <;> rfl
        | cons c cs ih => intro rs; cases rs with
          | nil => rfl
          | cons r rs => cases r <;> simp only [Delivery.updateAll, List.map_cons, ih] <;> rfl
      unfold Hydration.Part.comp HydrationProof.Hyd.comp
      dsimp only
      split
      · split
        · unfold HydrationProof.settle; exact go _ _
        · rfl
      · rfl
    · have n : ∀ k ∈ phoenix.post, k.type ≠ "InNetworkCandidateHydrator" := by decide +kernel
      exact congrArg _ (idle c e k h q cs o (n k m))

theorem others_net (k : Built) (n : k.type ≠ "InNetworkCandidateHydrator") (h : History X Built) (q : Query X) (cs : List X) (o) :
    (((inner c e h).hydrator k).comp.apply q cs o).map Item.net = cs.map Item.net := by rw [idle c e k h q cs o n]

theorem net_texts (h : HydrationProof.Hyd (Query X) X) (q : Query X) (a : Asked) (cs acc : List X) (l : acc.length = cs.length)
    (out : h.hydrate q cs = some (cs.map fun i => .ok (view.mark i (follows view a i)))) (up : ∀ c d, h.update c d = { c with net := d.net }) :
    h.comp.toDelivery.apply q acc (h.comp.toDelivery.fetch q cs) = (acc.zip cs).map fun z => view.mark z.1 (follows view a z.2) := by
  obtain ⟨o, ho⟩ : ∃ o, h.comp.fetch q cs = some o := by
    show ∃ o, h.out q cs = some o
    unfold HydrationProof.Hyd.out
    rw [out]; exact ⟨_, rfl⟩
  have e : h.comp.toDelivery.apply q acc (h.comp.toDelivery.fetch q cs) = h.comp.apply q acc o := by simp only [HydrationProof.Comp.toDelivery, ho]
  rw [e]
  refine List.ext_getElem? fun i => ?_
  rw [Hydration.one_apply h q cs acc o ho l i, List.getElem?_map]
  by_cases hi : i < cs.length
  · have hj : i < acc.length := l ▸ hi
    have z : ∀ xs : List X, xs.length = cs.length → (h' : i < xs.length) → (xs.zip cs)[i]? = some (xs[i], cs[i]) := fun xs lx h' => by
      rw [List.getElem?_eq_getElem (by rw [List.length_zip]; omega), List.getElem_zip]
    rw [z acc l hj, List.getElem?_eq_getElem hj]
    simp only [Option.map_some, Hydration.slot, out, List.length_map, ite_true, List.getElem?_map, List.getElem?_eq_getElem hi, up]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_zip]; omega)]; rfl

theorem marks (y : Run X) : Marks (cache e) (server c e) Item.net (fun i => i.post.tweet) y where
  mark _ _ := rfl
  texts past k m t cs acc l := by
    have n : ∀ k ∈ phoenix.hydrators, k.type ≠ "FollowingRepliedUsersHydrator" := by decide +kernel
    show (((if k.type = _ then _ else _ : Hydration.Part (Query X) X)).comp.toDelivery.apply y.r.query acc (((if k.type = _ then _ else _ : Hydration.Part (Query X) X)).comp.toDelivery.fetch y.r.query cs)) = _
    rw [ite_eq_right (n k m)]
    show ((withEnable _ (if k.type = _ then _ else _)).comp.toDelivery.apply y.r.query acc ((withEnable _ (if k.type = _ then _ else _)).comp.toDelivery.fetch y.r.query cs)) = _
    rw [ite_eq_left t, marked_eq _ _ _ _ _ l]
    exact net_texts _ _ _ cs acc l rfl fun _ _ => rfl
  others past k m on n cs o := by
    have f : ∀ k ∈ phoenix.hydrators, k.type ≠ "FollowingRepliedUsersHydrator" := by decide +kernel
    show (((if k.type = _ then _ else _ : Hydration.Part (Query X) X)).comp.apply y.r.query cs o).map _ = _
    rw [ite_eq_right (f k m)]
    exact others_net c e k n y.h y.r.query cs o
  early := early_ c e _ (fun _ _ => rfl) y.h y.r.query
  keep := keeps c e idNet (fun _ _ => rfl) y.h y.r.query
  late := late_net c e y.h y.r.query

end CacheProof.Example
