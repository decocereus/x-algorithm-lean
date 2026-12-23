import AttachProof.PhoenixPost

/-! The rest of the parsed `PhoenixScorer::score` after a good answer. -/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc setAssoc)
open OutcomeProof (M Fn Past Event Reply Env Flow Out go next within need stuck call metric optV u64 usz okV errV fieldOf setField mapF client result respV after)
set_option linter.unusedSimpArgs false
attribute [local irreducible] serveTime Bridge.wrap
variable {F α β : Type} {A : Services F} {q : Query F} {k : Dials F} {ps : List (Post F)} {now : Option Nat} {a : Val F} {s : Env F}

abbrev resultsV (A : Services F) (q : Query F) (k : Dials F) (ps : List (Post F)) (now : Option Nat) (a : Val F) (vm : Option (Attach F)) : Val F :=
  .list (ps.map fun p => okV (fromMarks A (marksOf A q k now (A.read a) vm p)).enc)

theorem posts_run (r : Reads q.req.base.params k) (n : Known q ps now a s) (vm : Option (Attach F))
    (h1 : assoc "decode_slots" s = some (.map (slotsOf (A.read a).picks))) (h2 : assoc "ranker_vm_rank" s = some (optV Attach.enc vm)) :
    seq (rest% Src.phoenixScore "home_excursion_scores") (base A (phoenixParts A)) s =
      go (resultsV A q k ps now a vm) (("continuous_indices", .list (k.indices.map u64)) :: ("home_excursion_scores", .bool k.excursion) :: s) := by
  have one := fun p => post_run (s := ("continuous_indices", .list (k.indices.map u64)) :: ("home_excursion_scores", .bool k.excursion) :: s)
    (k := k) ⟨n.query, n.posts, n.now, n.answer⟩ vm p h1 h2 rfl rfl r
  runs [n.query, n.posts, OutcomeProof.param, r.excursion, r.indices]
  refine Eq.trans (OutcomeProof.lazy_bind _ (OutcomeProof.mapF_pure _ _ _ _ fun p _ => quiet_pure _ _ (one p))) ?_
  runs []
  refine Eq.trans (OutcomeProof.lazy_bind _ (OutcomeProof.mapF_pure _ (fun p => (fromMarks A (marksOf A q k now (A.read a) vm p)).enc)
    (fun p => okV (fromMarks A (marksOf A q k now (A.read a) vm p)).enc) ps ?_)) ?_
  · intro p _; exact quiet_pure _ _ rfl
  · runs [resultsV]

theorem mapped_run (r : Reads q.req.base.params k) (n : Known q ps now a s)
    (h : assoc "page_decode_picks" s = some (.list ((A.read a).picks.map Pick.enc))) :
    seq (rest% Src.phoenixScore "decode_slots") (base A (phoenixParts A)) s = (do
      let vm ← attachM A k (A.read a)
      go (resultsV A q k ps now a vm) (("continuous_indices", .list (k.indices.map u64)) :: ("home_excursion_scores", .bool k.excursion) ::
        ("ranker_vm_rank", optV Attach.enc vm) :: ("decode_slots", .map (slotsOf (A.read a).picks)) :: s)) := by
  -- the environment is written as the evaluator leaves it
  have post := fun vm => posts_run (s := [("ranker_vm_rank", optV Attach.enc vm)] ++ ("decode_slots", .map (slotsOf (A.read a).picks)) :: s) r
    ⟨n.query, n.posts, n.now, n.answer⟩ vm rfl rfl
  unfold phoenixParts at post ⊢
  runs [n.query, n.answer, h]
  rw [OutcomeProof.mapF_pure (g := fun x : Nat × Pick F => .tup [u64 x.2.id, .tup [slotV (x.1 % 4294967296), .flt x.2.prob]])]
  · runs [shaped, slots_map, OutcomeProof.param, r.vmRank, n.query]
    cases m : k.vmRank with
    | false =>
      have p0 := post none
      rw [OutcomeProof.optV_none] at p0
      runs [OutcomeProof.param, r.vmRank, ↓p0, attachM, m, n.query, slots_map]
    | true =>
      runs [OutcomeProof.param, r.vmRank, ↓post, m, ranked_run A a k m, n.query, n.answer, slots_map]
      refine after _ fun vm => ?_
      runs [↓post]
  · intro x _
    exact quiet_pure _ _ (by runs [])

theorem answered_run (r : Reads q.req.base.params k) (n : Known q ps now a s) :
    seq (rest% Src.phoenixScore "page_decode_picks") (base A (phoenixParts A)) s = (do
      if k.decode then metric "record_decode_picks_returned" [usz (A.read a).picks.length]
      let vm ← attachM A k (A.read a)
      go (resultsV A q k ps now a vm) (("continuous_indices", .list (k.indices.map u64)) :: ("home_excursion_scores", .bool k.excursion) ::
        ("ranker_vm_rank", optV Attach.enc vm) :: ("decode_slots", .map (slotsOf (A.read a).picks)) ::
        ("page_decode_picks", .list ((A.read a).picks.map Pick.enc)) :: s)) := by
  have rest := mapped_run (s := ("page_decode_picks", .list ((A.read a).picks.map Pick.enc)) :: s) r ⟨n.query, n.posts, n.now, n.answer⟩ rfl
  unfold phoenixParts at rest ⊢
  cases d : k.decode
  · runs [OutcomeProof.param, r.decode, n.query, n.answer, d, ↓rest]
  · runs [OutcomeProof.param, r.decode, n.query, n.answer, d]
    refine after _ fun _ => ?_
    runs [↓rest]
end AttachProof
