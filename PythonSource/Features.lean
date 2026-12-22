import PythonSource.Arrays
import PythonSource.Text
import MediaModels

/-! `pnsfwmedia/model_experimental.py`: the combined feature row, from its own text. -/
namespace PythonBridge.Features
open MediaModels (Account finalFeatures filled missing)
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false

/-- `self._clip_model` is a trained network. It stands for any function of the media embedding. -/
def ctx (L : Lib) (net : Val → Option Val) : Ctx :=
  { mod := Src.nsfwImports.toList ++ Src.nsfwFeatures.toList, lib := L,
    extern := fun p xs => match p, xs with
      | ["_clip_model"], [x] => net x
      | _, _ => none }
def self_ : Val := .obj "Model" [("_clip_model", .lib ["_clip_model"])]

/-- The input dictionary for `B` rows. -/
def features (media : Val) (B : Nat) (a : Nat → Account) : Val := .dict [
  ("media.mediaunderstanding.media_embeddings.twitter_clip_as_tensor", media),
  ("source_user.hss.user_health_scores.agatha_calibrated_nsfw_score", col1 B fun i => .q (filled (a i).agatha)),
  ("source_user.hss.user_health_scores.nsfw_text_user_score", col1 B fun i => .q (filled (a i).text)),
  ("source_user.hss.user_health_scores.nsfw_consumer_follower_score", col1 B fun i => .q (filled (a i).consumer)),
  ("source_user.core.socialgraph_counts.followed_by_count", col1 B fun i => .q ((a i).followers : Rat))]

variable (L : Lib) (net : Val → Option Val) (n : Nat)
theorem d_final : fnOf (ctx L net) "_get_final_feature_tensor" =
    some (reduced% ((fnOf (ctx default fun _ => none) "_get_final_feature_tensor").getD default)) := rfl
theorem g_tf : look (ctx L net) n "tf" none = .ok (.lib ["tensorflow"]) := look_val _ _ rfl
theorem p_net (x : Val) : apply (ctx L net) (n+1) (.lib ["_clip_model"]) [x] [] =
    match net x with | some v => .ok v | none => stuck := rfl

/-- `_get_final_feature_tensor`: every row is the row of the model. -/
theorem final_features (B d : Nat) (media : Val) (f : Nat → Nat → Rat) (a : Nat → Account)
    (hn : net media = some (mat B d fun i j => .q (f i j))) :
    apply (ctx L net) (n+60) (.glob "_get_final_feature_tensor") [self_, features media B a] [] =
    .ok (mat B (d+7) fun i j => .q ((finalFeatures L.log ((List.range d).map (f i)) (a i)).getD j 0)) := by
  have lk (n x) (k v r) : look (ctx L net) n x (some (.dict ((k, v) :: r))) = .ok (.dict ((k, v) :: r)) := rfl
  have ix (kv k) : index (.dict kv) (.str k) = match get k kv with | some v => .ok v | none => exc "KeyError" := rfl
  have sd (kv) : storable (.dict kv) = true := rfl
  have so (k kv) : storable (.obj k kv) = true := rfl
  have ao (k fs f) : attrV (ctx L net) (.obj k fs) f = match get f fs with
    | some v => .ok v
    | .none => if (methodOf (ctx L net) k f).isSome || k == "IsotonicRegression" && methods.contains f then
        .ok (.bound (.obj k fs) f) else stuck := rfl
  rw [apply_def _ _ (d_final L net)]
  py_run [self_, features, ix, sd, so, ao, g_tf, p_net, hn, col1_par]
  have pc (n xs) : apply (ctx L net) (n+1) (.lib ["concat 1"]) [.list xs] [] = match concat xs with
    | some (n, d, f) => .ok (.arr [n, d] fun ix => f (ix.getD 0 0) (ix.getD 1 0))
    | .none => stuck := rfl
  have pk (n) : apply (ctx L net) (n+1) (.lib ["Concatenate", "layers", "keras", "tensorflow"]) []
    [("axis", .e (.q ((1 : Nat) : Rat)))] = .ok (.lib ["concat 1"]) := rfl
  obtain ⟨h, e, k⟩ := concat_mat B d (fun i j => .q (f i j)) [fun i => .q (filled (a i).agatha), fun i => .q (filled (a i).text),
    fun i => .q (L.log ((a i).followers + 10)), fun i => .q (filled (a i).consumer), fun i => .q (missing (filled (a i).agatha)),
    fun i => .q (missing (filled (a i).text)), fun i => .q (missing (filled (a i).consumer))] (by simp)
  have minus : (-(((10 : Nat) : Rat) / ((10 ^ 1 : Nat) : Rat))) = -1 := by decide +kernel
  have ten : ((100 : Nat) : Rat) / ((10 ^ 1 : Nat) : Rat) = 10 := by decide +kernel
  have flag (g : Nat → Rat) : par B (.map1 E.num (.map2 E.eq (.col fun i => .q (g i)) (.of (.q (-1))))) =
      col1 B fun i => .q (missing (g i)) := by
    show col1 B _ = _
    congr 1; funext i
    simp only [missing, eq_q, Par.map1, Par.map2, Par.col, Par.of]; by_cases h : g i = -1 <;> simp [h, E.num]
  have logs : par B (.map1 (E.fn (fun r => decide (0 < r)) (ctx L net).lib.log)
      (.map2 E.add (.map1 E.num (.col fun i => .q ((a i).followers : Rat))) (.of (.q 10)))) =
      col1 B fun i => .q (L.log ((a i).followers + 10)) := by
    show col1 B _ = _
    congr 1; funext i
    have := Rat.natCast_nonneg (a := (a i).followers)
    simp only [Par.map1, Par.map2, Par.col, Par.of, num_q, add_q, fn_q, show (0 : Rat) < (a i).followers + 10 by grind, decide_true, ite_true]; rfl
  have back (g : Nat → E) : par B (.col g) = col1 B g := rfl
  simp only [List.map_cons, List.map_nil] at e
  py_run [pk, pc, minus, ten, flag, logs, back, e]
  refine congrArg Except.ok (arr_ext (in_two fun i j hi hj => ?_))
  show h i j = _
  rw [k i j hi hj]
  simp only [finalFeatures, List.getD_cons_zero, List.getD_cons_succ]
  rw [List.getD_eq_getElem?_getD (l := _ ++ _)]
  by_cases hd : j < d
  · rw [List.getElem?_append_left (by simpa using hd)]; simp [hd]
  · obtain ⟨m, rfl⟩ : ∃ m, j = d + m := ⟨j - d, by omega⟩
    rw [List.getElem?_append_right (by simp)]
    simp only [hd, ite_false, List.length_map, List.length_range, Nat.add_sub_cancel_left]
    match m, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    | m + 7, hj => simp only [List.length_cons, List.length_nil] at hj; omega
end PythonBridge.Features
