import SlotProof.Slots

/-!
**The search for a post that may stand next to an ad.** `nearest` and `pick`, from their texts. What matters later: the answer is a position in the page that is not used and not excluded, and its post may stand next to the ad.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type} (R : Reads X)

/-- A closure `c` at the place `r`, that is asked for positions below `len`. It keeps `J`, and a yes for `i` gives `P i`. -/
structure Asks (r : Ref) (c : Val X) (J : St X → Prop) (P : Nat → Prop) (len : Nat) : Prop where
  look : ∀ s, J s → inStack r (fun v => Except.ok (v.borrow, v)) s = .ok (c, s)
  far : ∀ s, J s → (s.length = r.level) = False
  call : ∀ s, J s → ∀ i < len, ∀ (g : Frame X) (m : Nat), ∃ b s', J s' ∧ (b = true → P i) ∧ applyTo published R (eval published R (m+80)) c [.int i false] (g :: s) = .ok (.bool b) (g :: s')

theorem nearest_runs {r : Ref} {c : Val X} {J : St X → Prop} {P : Nat → Prop} {len : Nat} (A : Asks R r c J P len) (hl : len < 2 ^ 62) {i : Nat} (hi : i < len) {s : St X} (j : J s) (n : Nat) :
    ∃ (o : Option Nat) (s' : St X), J s' ∧ (∀ k, o = some k → k < len ∧ P k) ∧ runText (eval published R (n+110)) "" "slot_spread" Src.nearest [nat i, nat len, .ref r] s = .ok (opt (o.map nat)) s' := by
  simp only [Src.nearest]
  obtain ⟨b, s1, j1, p1, e1⟩ := A.call s j i hi ⟨[("index", nat i), ("len", nat len), ("usable", .ref r)], "", "slot_spread"⟩ (n + 27)
  cases b with
  | true => exact ⟨some i, s1, j1, fun k h => by cases h; exact ⟨hi, p1 rfl⟩, by sums [A.look s j, A.far s j, e1]⟩
  | false =>
    sums [A.look s j, A.far s j, e1, ↓run_range, items_upTo]
    generalize hL : loop _ _ _ = L
    have k : (∃ t, L = .ok .unit t ∧ ∃ s2, J s2 ∧ t = ⟨[("index", nat i), ("len", nat len), ("usable", .ref r)], "", "slot_spread"⟩ :: s2) ∨
        ∃ v t, L = .ret v t ∧ ∃ s2 k, J s2 ∧ k < len ∧ P k ∧ v = .some (nat k) ∧ t = ⟨[("index", nat i), ("len", nat len), ("usable", .ref r)], "", "slot_spread"⟩ :: s2 := by
      rw [← hL]
      refine loop_left (fun _ t => ∃ s2, J s2 ∧ t = ⟨[("index", nat i), ("len", nat len), ("usable", .ref r)], "", "slot_spread"⟩ :: s2)
        (fun v t => ∃ s2 k, J s2 ∧ k < len ∧ P k ∧ v = .some (nat k) ∧ t = ⟨[("index", nat i), ("len", nat len), ("usable", .ref r)], "", "slot_spread"⟩ :: s2) ?_ ⟨s1, j1, rfl⟩
      rintro z v hv t ⟨s2, j2, rfl⟩
      obtain ⟨d, hd, rfl⟩ : ∃ d : Nat, d < len ∧ v = nat d := by
        obtain ⟨d, m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hv); rw [List.mem_range'_1] at m; exact ⟨d, by omega, rfl⟩
      have b1 : (small ((i : Int) + (d : Int)) false : Res (Val X)) = .ok (nat (i + d)) := small_is (by omega) (by omega)
      by_cases c1 : i < d
      · have c1' : (i : Int) < (d : Int) := by omega
        by_cases c2 : len ≤ i + d
        · have c2' : (len : Int) ≤ ((i + d : Nat) : Int) := by omega
          sums [b1, c1', c2', Left]
          exact ⟨s2, j2, rfl⟩
        · have c2' : ¬ (len : Int) ≤ ((i + d : Nat) : Int) := by omega
          have c3' : ((i + d : Nat) : Int) < (len : Int) := by omega
          obtain ⟨b, s3, j3, p3, e3⟩ := A.call s2 j2 (i + d) (by omega) ⟨[("upper", nat (i + d)), ("lower", .none), ("distance", nat d), ("index", nat i), ("len", nat len), ("usable", .ref r)], "", "slot_spread"⟩ (n + 24)
          cases b with
          | true => sums [b1, c1', c2', c3', A.look s2 j2, A.far s2 j2, e3, Left]; exact ⟨s3, _, j3, by omega, p3 rfl, rfl, rfl⟩
          | false => sums [b1, c1', c2', c3', A.look s2 j2, A.far s2 j2, e3, Left]; exact ⟨s3, j3, rfl⟩
      · have c1' : ¬ (i : Int) < (d : Int) := by omega
        have l1 : (i : Int) - (d : Int) = ((i - d : Nat) : Int) := by omega
        obtain ⟨b, s3, j3, p3, e3⟩ := A.call s2 j2 (i - d) (by omega) ⟨[("position", nat (i - d)), ("upper", nat (i + d)), ("lower", .some (nat (i - d))), ("distance", nat d), ("index", nat i), ("len", nat len), ("usable", .ref r)], "", "slot_spread"⟩ (n + 23)
        cases b with
        | true => sums [b1, c1', l1, A.look s2 j2, A.far s2 j2, e3, Left]; exact ⟨s3, _, j3, by omega, p3 rfl, rfl, rfl⟩
        | false =>
          by_cases c2 : i + d < len
          · have c2' : ((i + d : Nat) : Int) < (len : Int) := by omega
            obtain ⟨b, s4, j4, p4, e4⟩ := A.call s3 j3 (i + d) (by omega) ⟨[("upper", nat (i + d)), ("lower", .some (nat (i - d))), ("distance", nat d), ("index", nat i), ("len", nat len), ("usable", .ref r)], "", "slot_spread"⟩ (n + 24)
            cases b with
            | true => sums [b1, c1', l1, c2', A.look s2 j2, A.far s2 j2, e3, A.look s3 j3, A.far s3 j3, e4, Left]; exact ⟨s4, _, j4, by omega, p4 rfl, rfl, rfl⟩
            | false => sums [b1, c1', l1, c2', A.look s2 j2, A.far s2 j2, e3, A.look s3 j3, A.far s3 j3, e4, Left]; exact ⟨s4, j4, rfl⟩
          · have c2' : ¬ ((i + d : Nat) : Int) < (len : Int) := by omega
            sums [b1, c1', l1, c2', A.look s2 j2, A.far s2 j2, e3, Left]; exact ⟨s3, j3, rfl⟩
    rcases k with ⟨t, rfl, s2, j2, rfl⟩ | ⟨v, t, rfl, s2, k, j2, hk, pk, rfl, rfl⟩
    · exact ⟨none, s2, j2, by simp, by sums [ite_true]⟩
    · exact ⟨some k, s2, j2, by rintro _ ⟨⟩; exact ⟨hk, pk⟩, by sums [ite_true]⟩

/-! ## `pick` -/

/-- The test that `pick` gives to `nearest`. -/
def usableText : Rs := match Src.pick with
  | .fn _ _ _ (.blk (.cons _ (.cons (.mcall _ _ _ (.cons (.clos _ (.blk (.cons (.letS _ _ (.clos _ b) _) _))) _)) _))) => b
  | _ => .nil
theorem call_class (ev : Rs → M X (Val X)) (e as : Rs) (v : Val X) (s : St X) : callText ev e as v "neighbours" Src.classOf s =
    (do let vs ← args ev as; runText ev (typeOf v) "neighbours" Src.classOf (v :: vs) : M X (Val X)) s := rfl
theorem call_compatible (ev : Rs → M X (Val X)) (e as : Rs) (v : Val X) (s : St X) : callText ev e as v "neighbours" Src.compatible s =
    (do let r ← place ev e; let vs ← args ev as; runText ev (typeOf v) "neighbours" Src.compatible (.ref r :: vs) : M X (Val X)) s := by
  show ((do let r ← place ev e; pure (.ref r) : M X (Val X)) >>= fun s => (do let vs ← args ev as; runText ev (typeOf v) "neighbours" Src.compatible (s :: vs) : M X (Val X))) s = _
  simp only [run_bind]; cases place ev e s <;> rfl

/-- The post at place `k` may stand next to the ad. -/
def Suits (ps : List Entry.Post) (x : X) (a b : Bool) (org : List Nat) (k : Nat) : Prop := ∃ o p, org[k]? = some o ∧ ps[o]? = some p ∧ Fine R x a b p

/-- The variables of `pick`. -/
def pickEnv (rc : Ref) (x : X) (a b : Bool) (ix : Nat) (org : List Nat) (used : List Bool) (ex : List Nat) (low : Bool) : List (String × Val X) :=
  [("checker", .ref rc), ("rule", ruleV x a b), ("index", nat ix), ("organic", .list (org.map nat)), ("used", .list (used.map .bool)), ("exclude", .list (ex.map nat)), ("prefer_low", .bool low)]

variable {R} {place_ : X → Int} (W : Typed R place_)
include W

theorem usable_runs {rc : Ref} {m : Nat} {K : Val X → St X} (H : Hole rc m K) {ps : List Entry.Post} {ts : List (Val X)} (Q : Tokens R ps ts) (x : X) (a b : Bool) (ix : Nat) {org : List Nat} {used : List Bool} (ex : List Nat) (low lo : Bool)
    (pv : Val X) (ho : ∀ k ∈ org, k < ps.length) (hu : used.length = org.length) {i : Nat} (hi : i < org.length) (n : Nat) :
    ∃ v ts', Tokens R ps ts' ∧ (v = true → used[i]? = some false ∧ i ∉ ex ∧ Suits R ps x a b org i) ∧
      eval published R (n+80) usableText (⟨("position", nat i) :: ("low_only", .bool lo) :: ("passes", pv) :: pickEnv rc x a b ix org used ex low, "", "slot_spread"⟩ :: K (checkerV ps ts)) =
        .ok (.bool v) (⟨("position", nat i) :: ("low_only", .bool lo) :: ("passes", pv) :: pickEnv rc x a b ix org used ex low, "", "slot_spread"⟩ :: K (checkerV ps ts')) := by
  simp only [usableText, Src.pick, pickEnv]
  obtain ⟨u, hu'⟩ : ∃ u, used[i]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨o, ho'⟩ : ∃ o, org[i]? = some o := ⟨_, List.getElem?_eq_getElem hi⟩
  have hn := ho o (List.mem_of_getElem? ho')
  obtain ⟨p, hp⟩ : ∃ p, ps[o]? = some p := ⟨_, List.getElem?_eq_getElem hn⟩
  cases u with
  | true => exact ⟨false, ts, Q, by simp, by sums [hu']⟩
  | false =>
  have ce : (ex.map nat : List (Val X)).any (same (.int i false)) = ex.contains i := by
    rw [List.any_map, List.contains_eq_any_beq]; congr 1; funext k; show ((i : Int) == (k : Int)) = (i == k); rw [Bool.eq_iff_iff]; simp; omega
  cases hc : ex.contains i with
  | true => exact ⟨false, ts, Q, by simp, by sums [hu', ce, hc]⟩
  | false =>
  have good : i ∉ ex := by simpa using hc
  have back : borrowFields [("posts", .list (ps.map .seen)), ("tokens", .list ts)] = [("posts", .list (ps.map .seen)), ("tokens", .list ts)] := by simp [borrowFields, Val.borrow, borrow_seen, Q.look]
  by_cases hl : lo = true ∧ classOf R p ≠ "PostClass::Low"
  · obtain ⟨rfl, hl⟩ := hl
    have hl' : (classOf R p == "PostClass::Low") = false := by simpa using hl
    exact ⟨false, ts, Q, by simp, by sums [hu', ce, hc, ho', hp, H.hits, H.len, inStack, H.far, ↓call_class, class_runs W Q hp, Q.look, binary, same, hl']⟩
  obtain ⟨v, ts', Q', ok, e⟩ := compatible_runs W (H.up ⟨[("position", nat i), ("low_only", .bool lo), ("passes", pv), ("checker", .ref rc), ("rule", ruleV x a b), ("index", nat ix), ("organic", .list (org.map nat)), ("used", .list (used.map .bool)), ("exclude", .list (ex.map nat)), ("prefer_low", .bool low)], "", "slot_spread"⟩) Q x a b hp (n + 12)
  refine ⟨v, ts', Q', fun h => ⟨hu', good, o, p, ho', hp, ok h⟩, ?_⟩
  cases lo with
  | false => sums [hu', ce, hc, ho', H.hits, H.len, inStack, H.far, leave_rule, Q.look, ↓call_compatible, e]
  | true =>
    have hl' : (classOf R p == "PostClass::Low") = true := by simpa using hl
    sums [hu', ce, hc, ho', hp, H.hits, H.len, inStack, H.far, leave_rule, ↓call_class, class_runs W Q hp, Q.look, binary, same, hl', ↓call_compatible, e]


omit W in
theorem findMap_pass {f : Fun X} {v : Val X} {vs : List (Val X)} {o : Option Nat} {s s' : St X} (h : f [v] s = .ok (opt (o.map nat)) s') :
    findMap f (v :: vs) s = match o with | some k => .ok (.some (nat k)) s' | none => findMap f vs s' := by
  show (do match ← f [v] with | .none => findMap f vs | .some w => pure (.some w) | _ => stuck : M X (Val X)) s = _
  have go : ∀ g : M X (Val X), g s = .ok (opt (o.map nat)) s' → (do match ← g with | .none => findMap f vs | .some w => pure (.some w) | _ => stuck : M X (Val X)) s = match o with | some k => .ok (.some (nat k)) s' | none => findMap f vs s' := by
    intro g h; rw [run_bind, h]; cases o <;> rfl
  exact go _ h

/-- The body of the closure over `passes`. -/
def passText : Rs := match Src.pick with
  | .fn _ _ _ (.blk (.cons _ (.cons (.mcall _ _ _ (.cons (.clos _ b) _)) _))) => b
  | _ => .nil

theorem pass_runs {rc : Ref} {m : Nat} {K : Val X → St X} (H : Hole rc m K) {ps : List Entry.Post} {ts : List (Val X)} (Q : Tokens R ps ts) (x : X) (a b : Bool) {ix : Nat} {org : List Nat} {used : List Bool} (ex : List Nat) (low lo : Bool)
    (pv : Val X) (hp : ps.length < 2 ^ 62) (ho : ∀ k ∈ org, k < ps.length) (hl : org.length = ps.length) (hu : used.length = org.length) (hi : ix < org.length) (n : Nat) :
    ∃ (o : Option Nat) (ts' : List (Val X)), Tokens R ps ts' ∧ (∀ k, o = some k → k < org.length ∧ used[k]? = some false ∧ k ∉ ex ∧ Suits R ps x a b org k) ∧
      applyTo published R (eval published R (n+120)) (.clo m 8 (.cons (.var "low_only") .nil) passText) [.bool lo] (⟨("passes", pv) :: pickEnv rc x a b ix org used ex low, "", "slot_spread"⟩ :: K (checkerV ps ts)) =
        .ok (opt (o.map nat)) (⟨("passes", pv) :: pickEnv rc x a b ix org used ex low, "", "slot_spread"⟩ :: K (checkerV ps ts')) := by
  let E : List (String × Val X) := ("low_only", .bool lo) :: ("passes", pv) :: pickEnv rc x a b ix org used ex low
  let c : Val X := .clo m 9 (.cons (.var "position") .nil) usableText
  have A : Asks R ⟨m, 9, []⟩ c (fun s => ∃ ts', Tokens R ps ts' ∧ s = ⟨("usable", c) :: E, "", "slot_spread"⟩ :: K (checkerV ps ts')) (fun k => used[k]? = some false ∧ k ∉ ex ∧ Suits R ps x a b org k) org.length := {
    look := by rintro _ ⟨ts', -, rfl⟩; simp [inStack, H.len, inEnv, E, pickEnv, walk, Except.map, c, Val.borrow]
    far := by rintro _ ⟨ts', -, rfl⟩; simp [H.len]
    call := by
      rintro _ ⟨ts1, Q1, rfl⟩ i hi g k
      obtain ⟨v, ts2, Q2, good, e⟩ := usable_runs W H Q1 x a b ix ex low lo pv ho hu hi k
      refine ⟨v, _, ⟨ts2, Q2, rfl⟩, good, ?_⟩
      refine (run_closure_below published R (eval published R (k+80)) m 9 (.cons (.var "position") .nil) usableText [nat i] g [("usable", c)] E "" "slot_spread" (K (checkerV ps ts1)) (H.len _) rfl).trans ?_
      rw [show bindPats (.cons (.var "position") .nil) [nat i] = (.ok (.some [("position", nat i)]) : Res (Option (List (String × Val X)))) from rfl]
      dsimp only [List.cons_append, List.nil_append]
      rw [e]; rfl }
  obtain ⟨o, _, ⟨ts', Q', rfl⟩, good, e⟩ := nearest_runs R A (by omega) hi ⟨ts, Q, rfl⟩ (n + 8)
  refine ⟨o, ts', Q', good, ?_⟩
  rw [run_closure_at _ _ _ m 8 _ _ _ _ _ (H.len _) rfl]
  simp only [c, E, usableText, Src.pick, pickEnv] at e
  simp only [passText, Src.pick, pickEnv]
  sums [H.len, List.length_map, e]


/-- **`pick` gives a position of the page that is not used and not excluded, with a post that may stand next to the ad**, or none. -/
theorem pick_runs {rc : Ref} {m : Nat} {K : Val X → St X} (H : Hole rc m K) {ps : List Entry.Post} {ts : List (Val X)} (Q : Tokens R ps ts) (x : X) (a b : Bool) {ix : Nat} {org : List Nat} {used : List Bool} (ex : List Nat) (low : Bool)
    (hp : ps.length < 2 ^ 62) (ho : ∀ k ∈ org, k < ps.length) (hl : org.length = ps.length) (hu : used.length = org.length) (hi : ix < org.length) (n : Nat) :
    ∃ (o : Option Nat) (ts' : List (Val X)), Tokens R ps ts' ∧ (∀ k, o = some k → k < org.length ∧ used[k]? = some false ∧ k ∉ ex ∧ Suits R ps x a b org k) ∧
      runText (eval published R (n+130)) "" "slot_spread" Src.pick [.ref rc, ruleV x a b, nat ix, .list (org.map nat), .list (used.map .bool), .list (ex.map nat), .bool low] (K (checkerV ps ts)) = .ok (opt (o.map nat)) (K (checkerV ps ts')) := by
  cases low with
  | false =>
    obtain ⟨o, ts1, Q1, good, e⟩ := pass_runs W H Q x a b ex false false (.list [.bool false]) hp ho hl hu hi (n + 8)
    refine ⟨o, ts1, Q1, good, ?_⟩
    simp only [passText, Src.pick, pickEnv] at e
    simp only [Src.pick]
    sums [H.len, List.length_map]
    rw [findMap_pass e]
    cases o <;> sums [findMap]
  | true =>
    obtain ⟨o, ts1, Q1, good, e⟩ := pass_runs W H Q x a b ex true true (.list [.bool true, .bool false]) hp ho hl hu hi (n + 8)
    obtain ⟨o2, ts2, Q2, good2, e2⟩ := pass_runs W H Q1 x a b ex true false (.list [.bool true, .bool false]) hp ho hl hu hi (n + 8)
    simp only [passText, Src.pick, pickEnv] at e e2
    cases o with
    | some o =>
      refine ⟨some o, ts1, Q1, good, ?_⟩
      simp only [Src.pick]
      sums [H.len, List.length_map]
      rw [findMap_pass e]
      sums [ite_true]
    | none =>
      refine ⟨o2, ts2, Q2, good2, ?_⟩
      simp only [Src.pick]
      sums [H.len, List.length_map]
      rw [findMap_pass e]; dsimp only
      rw [findMap_pass e2]
      cases o2 <;> sums [findMap]

end SlotProof
