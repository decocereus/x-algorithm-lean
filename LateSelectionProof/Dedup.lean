import LateSelectionProof.Filters

/-! What `DedupConversationFilter` keeps: one post per conversation, which one, and where. -/
namespace LateSelectionProof
open Bridge
variable {F : Type}

/-! ## The exact answer, for any numbers -/

/-- The conversations of a list, each at the place of its first post. -/
def convos (cs : List (Late F)) : List Nat := cs.foldl (fun ks c => if c.convo ∈ ks then ks else ks ++ [c.convo]) []
def better (fm : FloatModel F) (old c : Late F) : Late F := if fm.lt (old.scoreIn fm) (c.scoreIn fm) then c else old
/-- The post that a conversation is left with: go through its posts in order, and change to one only if its score is strictly higher. -/
def best (fm : FloatModel F) (k : Nat) (cs : List (Late F)) : Option (Late F) :=
  (cs.filter (·.convo == k)).foldl (fun o c => some (match o with | none => c | some old => better fm old c)) none

theorem better_convo {fm : FloatModel F} {a b : Late F} (h : a.convo = b.convo) : (better fm a b).convo = b.convo := by
  unfold better; split <;> simp_all

theorem convos_snoc (cs : List (Late F)) (c : Late F) : convos (cs ++ [c]) = if c.convo ∈ convos cs then convos cs else convos cs ++ [c.convo] := by
  unfold convos; rw [List.foldl_append]; rfl
theorem best_snoc (fm : FloatModel F) (k : Nat) (cs : List (Late F)) (c : Late F) : best fm k (cs ++ [c]) =
    if c.convo = k then some (match best fm k cs with | none => c | some old => better fm old c) else best fm k cs := by
  unfold best
  by_cases h : c.convo = k <;> simp [List.filter_append, List.foldl_append, h]

theorem reverse_ind {α : Type} {P : List α → Prop} (nil : P []) (snoc : ∀ l a, P l → P (l ++ [a])) (l : List α) : P l := by
  have : ∀ l : List α, P l.reverse := by
    intro l
    induction l with
    | nil => exact nil
    | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using this l.reverse

theorem mem_convos {cs : List (Late F)} {k : Nat} : k ∈ convos cs ↔ ∃ c ∈ cs, c.convo = k := by
  induction cs using reverse_ind with
  | nil => simp [convos]
  | snoc cs c ih =>
    rw [convos_snoc]
    split
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨x, m, e⟩; exact ⟨x, by simp [m], e⟩
      · rintro ⟨x, m, e⟩
        rcases List.mem_append.mp m with m | m
        · exact ⟨x, m, e⟩
        · rw [List.mem_singleton.mp m] at e; exact ih.mp (e ▸ h)
    · rw [List.mem_append, ih]
      constructor
      · rintro (⟨x, m, e⟩ | m)
        · exact ⟨x, by simp [m], e⟩
        · exact ⟨c, by simp, (List.mem_singleton.mp m).symm⟩
      · rintro ⟨x, m, e⟩
        rcases List.mem_append.mp m with m | m
        · exact .inl ⟨x, m, e⟩
        · rw [List.mem_singleton.mp m] at e; exact .inr (by simp [e])
theorem convos_nodup (cs : List (Late F)) : (convos cs).Nodup := by
  induction cs using reverse_ind with
  | nil => simp [convos]
  | snoc cs c ih =>
    rw [convos_snoc]
    split
    · exact ih
    · rename_i h
      rw [List.nodup_append]
      exact ⟨ih, by simp, fun a m b n e => h (by rw [← List.mem_singleton.mp n, ← e]; exact m)⟩

theorem best_convo {fm : FloatModel F} {k : Nat} {cs : List (Late F)} {p : Late F} (h : best fm k cs = some p) : p.convo = k ∧ p ∈ cs := by
  induction cs using reverse_ind generalizing p with
  | nil => cases h
  | snoc cs c ih =>
    rw [best_snoc] at h
    split at h
    · rename_i e
      injection h with h
      cases hb : best fm k cs with
      | none => rw [hb] at h; subst h; exact ⟨e, by simp⟩
      | some old =>
        rw [hb] at h
        obtain ⟨a, b⟩ := ih hb
        subst h
        simp only [better]
        split
        · exact ⟨e, by simp⟩
        · exact ⟨a, by simp [b]⟩
    · obtain ⟨a, b⟩ := ih h; exact ⟨a, by simp [b]⟩
theorem best_some {fm : FloatModel F} {k : Nat} {cs : List (Late F)} (h : k ∈ convos cs) : ∃ p, best fm k cs = some p := by
  induction cs using reverse_ind with
  | nil => simp [convos] at h
  | snoc cs c ih =>
    rw [best_snoc]
    split
    · exact ⟨_, rfl⟩
    · rename_i n
      rw [mem_convos] at h
      obtain ⟨x, m, e⟩ := h
      rcases List.mem_append.mp m with m | m
      · exact ih (mem_convos.mpr ⟨x, m, e⟩)
      · rw [List.mem_singleton.mp m] at e; exact absurd e n

/-- **The kept posts, for any posts and any numbers, NaN included.** There is one for each conversation, at the place of the first post of that
conversation. It is the post that `best` picks. -/
theorem dedup_kept (fm : FloatModel F) (cs : List (Late F)) : (dedup fm cs).1.map some = (convos cs).map fun k => best fm k cs := by
  induction cs using reverse_ind with
  | nil => rfl
  | snoc cs c ih =>
    have step : dedup fm (cs ++ [c]) = dedupStep fm (dedup fm cs) c := by simp [dedup, List.foldl_append]
    rw [step, convos_snoc]
    generalize dedup fm cs = t at ih
    have len : t.1.length = (convos cs).length := by simpa using congrArg List.length ih
    have look : ∀ (i : Nat) (p : Late F), t.1[i]? = some p → ∃ k, (convos cs)[i]? = some k ∧ best fm k cs = some p ∧ p.convo = k := by
      intro i p h
      have := congrArg (·[i]?) ih
      simp only [List.getElem?_map, h, Option.map_some] at this
      obtain ⟨k, a, b⟩ := Option.map_eq_some_iff.mp this.symm
      exact ⟨k, a, b, (best_convo b).1⟩
    have keys : t.1.map (·.convo) = convos cs := by
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_map]
      cases h : t.1[i]? with
      | none => rw [List.getElem?_eq_none_iff] at h; rw [List.getElem?_eq_none (by omega)]; rfl
      | some p => obtain ⟨k, a, -, e⟩ := look i p h; rw [a, ← e]; rfl
    have others : ∀ k, k ≠ c.convo → best fm k (cs ++ [c]) = best fm k cs := fun k h => by rw [best_snoc, ite_eq_right h.symm]
    simp only [dedupStep]
    cases h : t.1.findIdx? (·.convo == c.convo) with
    | none =>
      have n : c.convo ∉ convos cs := by
        rw [← keys, List.mem_map]
        rintro ⟨p, m, e⟩
        have := List.findIdx?_eq_none_iff.mp h p m
        simp [e] at this
      rw [ite_eq_right n, List.map_append, List.map_append, ih]
      congr 1
      · exact List.map_congr_left fun k m => (others k fun e => n (e ▸ m)).symm
      · have : best fm c.convo cs = none := by
          cases hb : best fm c.convo cs with
          | none => rfl
          | some p => exact absurd (mem_convos.mpr ⟨p, (best_convo hb).2, (best_convo hb).1⟩) n
        simp [best_snoc, this]
    | some i =>
      obtain ⟨hi, he, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
      simp only [beq_iff_eq] at he
      have ho := List.getElem?_eq_getElem hi
      obtain ⟨k, a, b, e⟩ := look i _ ho
      have ek : k = c.convo := e.symm.trans he
      subst ek
      have m : c.convo ∈ convos cs := List.mem_of_getElem? a
      rw [ite_eq_left m]
      simp only [ho]
      have new : best fm c.convo (cs ++ [c]) = some (better fm t.1[i] c) := by rw [best_snoc, ite_eq_left rfl, b]
      have at_ : ∀ j k, (convos cs)[j]? = some k → (k = c.convo ↔ j = i) := by
        intro j k hj
        constructor
        · intro e
          have nd := convos_nodup cs
          have hj' := (List.getElem?_eq_some_iff.mp hj).1
          have hi' := (List.getElem?_eq_some_iff.mp a).1
          have same : (convos cs)[j] = (convos cs)[i] := by
            rw [(List.getElem?_eq_some_iff.mp hj).2, (List.getElem?_eq_some_iff.mp a).2, e]
          have p := List.pairwise_iff_getElem.mp nd
          rcases Nat.lt_trichotomy j i with l | l | l
          · exact absurd same (p j i hj' hi' l)
          · exact l
          · exact absurd same.symm (p i j hi' hj' l)
        · intro e; subst e; rw [a] at hj; exact (Option.some.inj hj).symm
      have goal : ∀ l : List (Late F), l.length = t.1.length → (∀ j, j ≠ i → l[j]? = t.1[j]?) → l[i]? = some (better fm t.1[i] c) →
          l.map some = (convos cs).map fun k => best fm k (cs ++ [c]) := by
        intro l hl same here
        refine List.ext_getElem? fun j => ?_
        rw [List.getElem?_map, List.getElem?_map]
        by_cases hj : j = i
        · subst hj; rw [here, a]; simp [new]
        · rw [same j hj]
          cases hk : (convos cs)[j]? with
          | none => rw [List.getElem?_eq_none_iff] at hk; rw [List.getElem?_eq_none (by omega)]; rfl
          | some k =>
            rw [Option.map_some, others k fun e => hj ((at_ j k hk).mp e)]
            have := congrArg (·[j]?) ih
            simpa [List.getElem?_map, hk] using this
      by_cases hc : fm.lt (t.1[i].scoreIn fm) (c.scoreIn fm) = true
      · simp only [hc, ite_true]
        exact goal _ (by simp) (fun j hj => by rw [List.getElem?_set_ne (Ne.symm hj)]) (by simp [hi, better, hc])
      · rw [ite_eq_right hc]
        exact goal _ rfl (fun _ _ => rfl) (by rw [ho]; simp [better, hc])

theorem mem_dedup {fm : FloatModel F} {cs : List (Late F)} {p : Late F} : p ∈ (dedup fm cs).1 ↔ best fm p.convo cs = some p := by
  have e : p ∈ (dedup fm cs).1 ↔ some p ∈ (dedup fm cs).1.map some := by simp
  rw [e, dedup_kept, List.mem_map]
  constructor
  · rintro ⟨k, -, h⟩; rw [(best_convo h).1]; exact h
  · intro h; exact ⟨p.convo, mem_convos.mpr ⟨p, (best_convo h).2, rfl⟩, h⟩

/-- One post for each conversation. -/
theorem dedup_convos (fm : FloatModel F) (cs : List (Late F)) : (dedup fm cs).1.map (·.convo) = convos cs := by
  have h := congrArg (List.map (Option.map Late.convo)) (dedup_kept fm cs)
  rw [List.map_map, List.map_map] at h
  have r : (convos cs).map (Option.map Late.convo ∘ fun k => best fm k cs) = (convos cs).map some := by
    refine List.map_congr_left fun k m => ?_
    obtain ⟨p, e⟩ := best_some (fm := fm) m
    simp [e, (best_convo e).1]
  rw [r] at h
  have : ((dedup fm cs).1.map (·.convo)).map some = (convos cs).map some := by rw [List.map_map]; exact h
  exact (List.map_inj_right fun _ _ e => Option.some.inj e).mp this

/-- No post is lost or made up. -/
theorem dedup_perm (fm : FloatModel F) (cs : List (Late F)) : ((dedup fm cs).1 ++ (dedup fm cs).2).Perm cs := by
  induction cs using reverse_ind with
  | nil => exact .refl _
  | snoc cs c ih =>
    have step : dedup fm (cs ++ [c]) = dedupStep fm (dedup fm cs) c := by simp [dedup, List.foldl_append]
    rw [step]
    generalize dedup fm cs = t at ih
    refine .trans ?_ (ih.append_right [c])
    simp only [dedupStep]
    split
    · rw [List.append_assoc, List.append_assoc]; exact List.perm_append_comm.append_left _
    · rename_i i h
      have hi := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
      rw [List.getElem?_eq_getElem hi]
      dsimp only
      split
      · rw [List.append_assoc]
        have e1 : t.1.set i c = t.1.take i ++ c :: t.1.drop (i + 1) := by rw [List.set_eq_take_append_cons_drop, ite_eq_left hi]
        have e2 : t.1 = t.1.take i ++ t.1[i] :: t.1.drop (i + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
        rw [e1]
        conv => rhs; rw [e2]
        rw [List.append_assoc, List.append_assoc]
        refine List.Perm.append_left _ ?_
        rw [List.cons_append, List.cons_append]
        have a : (c :: (t.1.drop (i + 1) ++ (t.2 ++ [t.1[i]]))).Perm (c :: t.1[i] :: (t.1.drop (i + 1) ++ t.2)) := by
          refine .cons _ ?_
          rw [← List.append_assoc]; exact List.perm_append_comm
        refine a.trans ((List.Perm.swap _ _ _).trans (.cons _ ?_))
        rw [← List.append_assoc]; exact List.perm_append_comm (l₁ := [c])
      · rw [List.append_assoc]

/-! ## When the scores do not rise -/

/-- No later post has a strictly higher score, as this filter reads scores. -/
def Falling (fm : FloatModel F) (cs : List (Late F)) : Prop := cs.Pairwise fun a c => fm.lt (a.scoreIn fm) (c.scoreIn fm) = false

theorem dedup_falling {fm : FloatModel F} {cs : List (Late F)} (h : Falling fm cs) : (dedup fm cs).1.Sublist cs ∧
    ∀ k, best fm k cs = (cs.find? (·.convo == k)) := by
  induction cs using reverse_ind with
  | nil => exact ⟨.slnil, fun _ => rfl⟩
  | snoc cs c ih =>
    obtain ⟨h1, -, h2⟩ := List.pairwise_append.mp h
    obtain ⟨s, b⟩ := ih h1
    have low : ∀ a ∈ cs, fm.lt (a.scoreIn fm) (c.scoreIn fm) = false := fun a m => h2 a m c (by simp)
    have step : dedup fm (cs ++ [c]) = dedupStep fm (dedup fm cs) c := by simp [dedup, List.foldl_append]
    constructor
    · rw [step]
      simp only [dedupStep]
      split
      · exact s.append (.refl _)
      · split
        · exact s.trans (List.sublist_append_left ..)
        · rename_i old ho
          rw [low old (s.subset (List.mem_of_getElem? ho))]
          exact s.trans (List.sublist_append_left ..)
    · intro k
      rw [best_snoc, List.find?_append, b k]
      by_cases e : c.convo = k
      · rw [ite_eq_left e]
        cases f : cs.find? (·.convo == k) with
        | none => simp [e]
        | some old =>
          have := low old (List.mem_of_find?_eq_some f)
          simp [better, this]
      · rw [ite_eq_right e]
        cases cs.find? (·.convo == k) <;> simp [e]

/-- **Posts after `A` that beat none of what is kept of `A` change nothing there.** They may take the place of each other. -/
theorem extras_after {fm : FloatModel F} (isExtra : Late F → Bool) (E : List (Late F)) (hE : ∀ e ∈ E, isExtra e = true) (t : List (Late F) × List (Late F))
    (h : ∀ a ∈ t.1, isExtra a = false → ∀ e ∈ E, fm.lt (a.scoreIn fm) (e.scoreIn fm) = false) :
    (E.foldl (dedupStep fm) t).1.filter (fun c => !isExtra c) = t.1.filter fun c => !isExtra c := by
  induction E generalizing t with
  | nil => rfl
  | cons e E ih =>
    have he := hE e (by simp)
    rw [List.foldl_cons]
    have one : (dedupStep fm t e).1.filter (fun c => !isExtra c) = t.1.filter (fun c => !isExtra c) ∧
        ∀ a ∈ (dedupStep fm t e).1, isExtra a = false → a ∈ t.1 := by
      simp only [dedupStep]
      split
      · refine ⟨by simp [List.filter_append, he], fun a m x => ?_⟩
        rcases List.mem_append.mp m with m | m
        · exact m
        · rw [List.mem_singleton.mp m, he] at x; cases x
      · split
        · exact ⟨rfl, fun a m _ => m⟩
        · rename_i i _ _ old ho
          split
          · rename_i hl
            have hi := (List.getElem?_eq_some_iff.mp ho).1
            have ex : isExtra old = true := by
              cases x : isExtra old with
              | true => rfl
              | false => rw [h old (List.mem_of_getElem? ho) x e (by simp)] at hl; cases hl
            have e1 : t.1.set i e = t.1.take i ++ e :: t.1.drop (i + 1) := by rw [List.set_eq_take_append_cons_drop, ite_eq_left hi]
            have e2 : t.1 = t.1.take i ++ old :: t.1.drop (i + 1) := by
              rw [← (List.getElem?_eq_some_iff.mp ho).2, List.getElem_cons_drop, List.take_append_drop]
            refine ⟨?_, fun a m x => ?_⟩
            · dsimp only
              rw [e1]
              conv => rhs; rw [e2]
              simp [List.filter_append, he, ex]
            · rcases List.mem_or_eq_of_mem_set m with m | m
              · exact m
              · rw [m, he] at x; cases x
          · exact ⟨rfl, fun a m _ => m⟩
    rw [ih (fun x m => hE x (by simp [m])) _ fun a m x y my => h a (one.2 a m x) x y (by simp [my])]
    exact one.1
end LateSelectionProof
