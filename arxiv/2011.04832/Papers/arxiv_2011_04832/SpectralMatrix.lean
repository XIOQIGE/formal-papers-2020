module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govinda M. Kamath, Tavor Z. Baharav, Ilan
   Shomorony, "Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment",
   arXiv:2011.04832 (v1), https://arxiv.org/abs/2011.04832. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04832.Defs
public import PaperLib.Probability.Concentration.MatrixBernstein.RectangularExt
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Matrix Concentration and Rank-One Perturbation (`arXiv:2011.04832v1`)

Matrix concentration (Lemma 4, Eqs. (29)–(30)) and rank-one singular vector perturbation (Lemma 2)
from `analysis.tex` and `app_spectral.tex` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_04832

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Binary Snapping, `{0, 1}`-Valued Measurability, and Row-Split Independence -/

/-- Snap every matrix entry to `1` if it equals `1`, and `0` otherwise. -/
def snap01 {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) : Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun i j ↦ if A i j = 1 then 1 else 0
lemma snap01_def {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    snap01 A = Matrix.of fun i j ↦ if A i j = 1 then 1 else 0 := by unfold snap01; rfl
@[simp] lemma snap01_apply {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    snap01 A i j = if A i j = 1 then 1 else 0 := by rw [snap01_def]; rfl
lemma snap01_nonneg {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    0 ≤ snap01 A i j := by rw [snap01_apply]; split_ifs <;> norm_num
lemma snap01_le_one {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    snap01 A i j ≤ 1 := by rw [snap01_apply]; split_ifs <;> norm_num
lemma snap01_zero_or_one {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    snap01 A i j = 0 ∨ snap01 A i j = 1 := by rw [snap01_apply]; split_ifs <;> simp
lemma snap01_eq_self {r c : ℕ} {A : Matrix (Fin r) (Fin c) ℝ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) : snap01 A = A := by
  ext i j; rw [snap01_apply]; rcases hA i j with h | h <;> simp [h]

private lemma measurable_snap01_entry {r m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Matrix (Fin r) (Fin m) ℝ} (hf : ∀ i j, Measurable (fun ω ↦ f ω i j))
    (i : Fin r) (j : Fin m) : Measurable (fun ω ↦ snap01 (f ω) i j) := by
  simp only [snap01_apply]
  exact Measurable.ite ((hf i j) (measurableSet_singleton 1)) measurable_const measurable_const

lemma measurable_comp_of_zero_one {r m : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {f : Ω → Matrix (Fin r) (Fin m) ℝ}
    (hf_meas : ∀ a b, Measurable (fun ω ↦ f ω a b))
    (hf_bin : ∀ ω a b, f ω a b = 0 ∨ f ω a b = 1)
    (g : Matrix (Fin r) (Fin m) ℝ → α) : Measurable (fun ω ↦ g (f ω)) := by
  let Bmat (B : Fin r × Fin m → Bool) := Matrix.of fun a b ↦ if B (a, b) then (1 : ℝ) else 0
  let snap (ω : Ω) : Fin r × Fin m → Bool := fun p ↦ if f ω p.1 p.2 = 1 then true else false
  rw [show (fun ω ↦ g (f ω)) = fun ω ↦ g (Bmat (snap ω)) from funext fun ω ↦ congrArg g
    (Matrix.ext fun a b ↦ by rcases hf_bin ω a b with h | h <;> simp [Bmat, snap, h]).symm]
  exact (measurable_of_countable (fun B ↦ g (Bmat B))).comp (measurable_pi_iff.mpr fun p ↦
    .ite ((hf_meas p.1 p.2) (measurableSet_singleton 1)) measurable_const measurable_const)

section ModelProps
variable {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c C : ℝ}
  {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}

lemma IsRankOneBernoulliModel.ae_entry_zero_or_one (hX : IsRankOneBernoulliModel n m μ u v X)
    (i : Fin n) (j : Fin m) : ∀ᵐ ω ∂μ, X ω i j = 0 ∨ X ω i j = 1 := by
  obtain ⟨huv, hlaw⟩ := hX.hasLaw_entry i j
  have hs : MeasurableSet ({0, 1} : Set ℝ)ᶜ := by measurability
  have h0 := (hlaw.measure_eq hs).trans
    (bernoulliMeasure_apply_of_notMem_of_notMem ⟨u i * v j, huv⟩ hs (by simp) (by simp))
  rwa [ae_iff, show {ω | ¬(X ω i j = 0 ∨ X ω i j = 1)} = {ω | X ω i j ∉ ({0, 1} : Set ℝ)} by
    ext ω; simp [not_or]]
lemma IsRankOneBernoulliModel.ae_zero_or_one (hX : IsRankOneBernoulliModel n m μ u v X) :
    ∀ᵐ ω ∂μ, ∀ i j, X ω i j = 0 ∨ X ω i j = 1 :=
  ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hX.ae_entry_zero_or_one i j
lemma ae_eq_snap01 (hX : IsRankOneBernoulliModel n m μ u v X) : ∀ᵐ ω ∂μ, X ω = snap01 (X ω) :=
  hX.ae_zero_or_one.mono fun _ hω ↦ (snap01_eq_self hω).symm
lemma IsRankOneBernoulliModel.ae_nonneg (hX : IsRankOneBernoulliModel n m μ u v X) :
    ∀ᵐ ω ∂μ, ∀ i j, 0 ≤ X ω i j := (ae_eq_snap01 hX).mono fun _ hω i j ↦ hω ▸ snap01_nonneg _ i j
lemma IsRankOneBernoulliModel.ae_le_one (hX : IsRankOneBernoulliModel n m μ u v X) :
    ∀ᵐ ω ∂μ, ∀ i j, X ω i j ≤ 1 := (ae_eq_snap01 hX).mono fun _ hω i j ↦ hω ▸ snap01_le_one _ i j

private lemma IsRankOneBernoulliModel.integral_comp_entry
    (hX : IsRankOneBernoulliModel n m μ u v X) (i : Fin n) (j : Fin m) {f : ℝ → ℝ}
    (hf : Continuous f) : ∫ ω, f (X ω i j) ∂μ = (u i * v j) * f 1 + (1 - u i * v j) * f 0 := by
  obtain ⟨huv, hlaw⟩ := hX.hasLaw_entry i j; have hc := hlaw.integral_comp hf.aestronglyMeasurable
  change ∫ ω, f (X ω i j) ∂μ = ∫ z, f z ∂bernoulliMeasure (1 : ℝ) 0 ⟨u i * v j, huv⟩ at hc
  rw [hc, integral_bernoulliMeasure]; simp [smul_eq_mul]
lemma IsRankOneBernoulliModel.integral_entry (hX : IsRankOneBernoulliModel n m μ u v X)
    (i : Fin n) (j : Fin m) : ∫ ω, X ω i j ∂μ = u i * v j := by
  simpa using hX.integral_comp_entry i j (f := fun z ↦ z) continuous_id
lemma IsRankOneBernoulliModel.integral_sub_mean (hX : IsRankOneBernoulliModel n m μ u v X)
    (i : Fin n) (j : Fin m) : ∫ ω, (X ω i j - u i * v j) ∂μ = 0 := by
  rw [hX.integral_comp_entry i j (f := fun z ↦ z - u i * v j) (by fun_prop)]; ring
lemma IsRankOneBernoulliModel.integral_sub_mean_sq (hX : IsRankOneBernoulliModel n m μ u v X)
    (i : Fin n) (j : Fin m) :
    ∫ ω, (X ω i j - u i * v j) ^ 2 ∂μ = (u i * v j) * (1 - u i * v j) := by
  rw [hX.integral_comp_entry i j (f := fun z ↦ (z - u i * v j) ^ 2) (by fun_prop)]; ring

lemma measurable_leadingRightSV_rowSplitA_snap01 (hX : IsRankOneBernoulliModel n m μ u v X) :
    Measurable (fun ω ↦ leadingRightSV (rowSplitA n m (snap01 (X ω)))) :=
  measurable_comp_of_zero_one (f := fun ω ↦ rowSplitA n m (snap01 (X ω)))
    (fun _ _ ↦ by
      simp_rw [rowSplitA_apply]; exact measurable_snap01_entry hX.measurable_entry _ _)
    (fun ω _ _ ↦ by rw [rowSplitA_apply]; exact snap01_zero_or_one (X ω) _ _) leadingRightSV
lemma measurable_leadingRightSV_rowSplitB_snap01 (hX : IsRankOneBernoulliModel n m μ u v X) :
    Measurable (fun ω ↦ leadingRightSV (rowSplitB n m (snap01 (X ω)))) :=
  measurable_comp_of_zero_one (f := fun ω ↦ rowSplitB n m (snap01 (X ω)))
    (fun _ _ ↦ by
      simp_rw [rowSplitB_apply]; exact measurable_snap01_entry hX.measurable_entry _ _)
    (fun ω _ _ ↦ by rw [rowSplitB_apply]; exact snap01_zero_or_one (X ω) _ _) leadingRightSV
lemma aemeasurable_leadingRightSV_rowSplitA (hX : IsRankOneBernoulliModel n m μ u v X) :
    AEMeasurable (fun ω ↦ leadingRightSV (rowSplitA n m (X ω))) μ :=
  (measurable_leadingRightSV_rowSplitA_snap01 hX).aemeasurable.congr
    ((ae_eq_snap01 hX).mono fun _ hω ↦ by dsimp only; rw [← hω])
lemma aemeasurable_leadingRightSV_rowSplitB (hX : IsRankOneBernoulliModel n m μ u v X) :
    AEMeasurable (fun ω ↦ leadingRightSV (rowSplitB n m (X ω))) μ :=
  (measurable_leadingRightSV_rowSplitB_snap01 hX).aemeasurable.congr
    ((ae_eq_snap01 hX).mono fun _ hω ↦ by dsimp only; rw [← hω])

private lemma indepFun_row_leadingRightSV_split_aux {r : ℕ}
    (hX : IsRankOneBernoulliModel n m μ u v X) {i : Fin n} (p_pred : Fin n → Prop)
    (hp_i : ¬p_pred i) (row : Fin r → Fin n) (hrow_p : ∀ k, p_pred (row k))
    (split : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin r) (Fin m) ℝ)
    (hsp : ∀ M k j, split M k j = M (row k) j) :
    IndepFun (fun ω j ↦ snap01 (X ω) i j)
      (fun ω ↦ leadingRightSV (split (snap01 (X ω)))) μ := by
  classical
  let S := Finset.univ.image fun j : Fin m ↦ (i, j)
  let T := Finset.univ.filter fun p : Fin n × Fin m ↦ p_pred p.1
  have hST := (hX.iIndepFun.comp (fun _ (x : ℝ) ↦ if x = 1 then (1 : ℝ) else 0) fun _ ↦
    .ite (measurableSet_singleton 1) measurable_const measurable_const).indepFun_finset
      S T (Finset.disjoint_left.mpr fun _ hS hT ↦ by
        rcases Finset.mem_image.mp hS with ⟨_, _, rfl⟩; exact hp_i (Finset.mem_filter.mp hT).2)
      fun p ↦ measurable_snap01_entry hX.measurable_entry p.1 p.2
  have hψ : Measurable (fun f : T → ℝ ↦ leadingRightSV (snap01 (Matrix.of fun k j ↦
      f ⟨(row k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow_p k⟩⟩))) :=
    measurable_comp_of_zero_one (measurable_snap01_entry fun _ _ ↦ measurable_pi_apply _)
      (fun _ _ _ ↦ snap01_zero_or_one _ _ _) leadingRightSV
  exact (hST.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply
    (⟨(i, j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : S)) hψ).congr
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦
      congrArg leadingRightSV (Matrix.ext fun k j ↦ by simp [hsp, snap01_apply]))

lemma indepFun_row_leadingRightSV_rowSplitB_snap01 (hX : IsRankOneBernoulliModel n m μ u v X)
    {i : Fin n} (hi : i.1 < n / 2) :
    IndepFun (fun ω j ↦ snap01 (X ω) i j)
      (fun ω ↦ leadingRightSV (rowSplitB n m (snap01 (X ω)))) μ :=
  indepFun_row_leadingRightSV_split_aux hX (fun k ↦ n / 2 ≤ k.1) (by omega)
    (fun k ↦ ⟨n / 2 + k.1, by omega⟩) (fun k ↦ by dsimp; omega) (rowSplitB n m)
    (rowSplitB_apply n m)
lemma indepFun_row_leadingRightSV_rowSplitA_snap01 (hX : IsRankOneBernoulliModel n m μ u v X)
    {i : Fin n} (hi : n / 2 ≤ i.1) :
    IndepFun (fun ω j ↦ snap01 (X ω) i j)
      (fun ω ↦ leadingRightSV (rowSplitA n m (snap01 (X ω)))) μ :=
  indepFun_row_leadingRightSV_split_aux hX (fun k ↦ k.1 < n / 2) (by omega)
    (Fin.castLE (Nat.div_le_self n 2)) (fun k ↦ k.2) (rowSplitA n m) (rowSplitA_apply n m)
lemma indepFun_row_leadingRightSV_rowSplitB (hX : IsRankOneBernoulliModel n m μ u v X)
    {i : Fin n} (hi : i.1 < n / 2) :
    IndepFun (fun ω j ↦ X ω i j) (fun ω ↦ leadingRightSV (rowSplitB n m (X ω))) μ :=
  (indepFun_row_leadingRightSV_rowSplitB_snap01 hX hi).congr
    ((ae_eq_snap01 hX).mono fun _ hω ↦ funext fun _ ↦ by dsimp only; rw [← hω])
    ((ae_eq_snap01 hX).mono fun _ hω ↦ by dsimp only; rw [← hω])
lemma indepFun_row_leadingRightSV_rowSplitA (hX : IsRankOneBernoulliModel n m μ u v X)
    {i : Fin n} (hi : n / 2 ≤ i.1) :
    IndepFun (fun ω j ↦ X ω i j) (fun ω ↦ leadingRightSV (rowSplitA n m (X ω))) μ :=
  (indepFun_row_leadingRightSV_rowSplitA_snap01 hX hi).congr
    ((ae_eq_snap01 hX).mono fun _ hω ↦ funext fun _ ↦ by dsimp only; rw [← hω])
    ((ae_eq_snap01 hX).mono fun _ hω ↦ by dsimp only; rw [← hω])

private lemma rowSub_isBoundedRankOneModel {r : ℕ} (hX : IsBoundedRankOneModel n m μ c C u v X)
    (row : Fin r → Fin n) (hrow : Function.Injective row)
    (split : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin r) (Fin m) ℝ)
    (hsp : ∀ M i j, split M i j = M (row i) j) :
    IsBoundedRankOneModel r m μ c C (fun i ↦ u (row i)) v (fun ω ↦ split (X ω)) := by
  rw [isBoundedRankOneModel_def, isRankOneBernoulliModel_def]; have h1 := hX.isRankOne
  refine ⟨hX.c_pos, hX.c_lt_C, hX.C_lt_one, fun _ ↦ hX.u_mem _, hX.v_mem, h1.isProbabilityMeasure,
    fun _ j ↦ by simpa only [hsp] using h1.measurable_entry _ j, ?_,
    fun _ j ↦ by simpa only [hsp] using h1.hasLaw_entry _ j⟩
  simp_rw [hsp]; exact h1.iIndepFun.precomp (g := fun p : Fin r × Fin m ↦ (row p.1, p.2))
    fun p q h ↦ Prod.ext (hrow (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
lemma rowSplitA_isBoundedRankOneModel (hX : IsBoundedRankOneModel n m μ c C u v X) :
    IsBoundedRankOneModel (n / 2) m μ c C
      (fun i ↦ u (Fin.castLE (Nat.div_le_self n 2) i)) v (fun ω ↦ rowSplitA n m (X ω)) :=
  rowSub_isBoundedRankOneModel hX _ (Fin.castLE_injective _) _ (rowSplitA_apply n m)
lemma rowSplitB_isBoundedRankOneModel (hX : IsBoundedRankOneModel n m μ c C u v X) :
    IsBoundedRankOneModel (n - n / 2) m μ c C
      (fun i ↦ u ⟨n / 2 + i.1, by omega⟩) v (fun ω ↦ rowSplitB n m (X ω)) :=
  rowSub_isBoundedRankOneModel hX _ (fun _ _ h ↦ Fin.ext (by
    simpa using Nat.add_left_cancel (congrArg Fin.val h))) _ (rowSplitB_apply n m)

end ModelProps

/-! ### 2. Noise Matrix Variance and `lem:Wop2` (`eq:Woplem1`, `eq:Woplem2`) -/

/-- Rank-one mean matrix `u vᵀ` with `(i, j)`-entry `u i * v j`. -/
def meanMatrix {r m : ℕ} (u : Fin r → ℝ) (v : Fin m → ℝ) : Matrix (Fin r) (Fin m) ℝ :=
  Matrix.of fun i j ↦ u i * v j
lemma meanMatrix_def {r m : ℕ} (u : Fin r → ℝ) (v : Fin m → ℝ) :
    meanMatrix u v = Matrix.of fun i j ↦ u i * v j := by unfold meanMatrix; rfl
@[simp] lemma meanMatrix_apply {r m : ℕ} (u : Fin r → ℝ) (v : Fin m → ℝ) (i : Fin r) (j : Fin m) :
    meanMatrix u v i j = u i * v j := by rw [meanMatrix_def]; rfl

private lemma l2_opNorm_single_le_one {r m : ℕ} (a : Fin r) (b : Fin m) :
    ‖Matrix.single a b (1 : ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hmul : (Matrix.single a b (1 : ℝ)).toEuclideanLin x =
      WithLp.toLp 2 (Function.update (0 : Fin r → ℝ) a (x.ofLp b)) := by
    ext i; change ((Matrix.single a b (1 : ℝ)).mulVec x.ofLp) i = _; simp [Matrix.single_mulVec]
  change ‖(Matrix.single a b (1 : ℝ)).toEuclideanLin x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hmul]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_eq_single a (fun _ _ hi ↦ by simp [hi]) (by simp)]
  simpa using Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.ofLp j)) (Finset.mem_univ b)

private lemma l2_opNorm_diag_quarter_le {a b : ℕ} :
    ‖(Matrix.diagonal (fun _ : Fin a ↦ (b : ℝ) / 4) : Matrix (Fin a) (Fin a) ℝ)‖ ≤
      (1 / 4 : ℝ) * max (b : ℝ) a := by
  rw [Matrix.l2_opNorm_diagonal]; refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]; nlinarith [le_max_left (b : ℝ) a]
private lemma l2_opNorm_diag_quarter_max_le (r m : ℕ) :
    max ‖(Matrix.diagonal (fun _ : Fin r ↦ (m : ℝ) / 4) : Matrix (Fin r) (Fin r) ℝ)‖
      ‖(Matrix.diagonal (fun _ : Fin m ↦ (r : ℝ) / 4) : Matrix (Fin m) (Fin m) ℝ)‖ ≤
      (1 / 4 : ℝ) * max (m : ℝ) r :=
  max_le l2_opNorm_diag_quarter_le (l2_opNorm_diag_quarter_le.trans_eq (by rw [max_comm]))
private def entryNoise {r m : ℕ} {Ω : Type*} (u : Fin r → ℝ) (v : Fin m → ℝ)
    (X : Ω → Matrix (Fin r) (Fin m) ℝ) (p : Fin r × Fin m) (ω : Ω) : Matrix (Fin r) (Fin m) ℝ :=
  (X ω p.1 p.2 - u p.1 * v p.2) • Matrix.single p.1 p.2 (1 : ℝ)
private lemma sum_entryNoise_eq {r m : ℕ} {Ω : Type*} (u : Fin r → ℝ) (v : Fin m → ℝ)
    (X : Ω → Matrix (Fin r) (Fin m) ℝ) (ω : Ω) :
    ∑ p : Fin r × Fin m, entryNoise u v X p ω = X ω - meanMatrix u v := by
  rw [Fintype.sum_prod_type]; simp_rw [entryNoise, Matrix.smul_single, smul_eq_mul, mul_one]
  exact (Matrix.matrix_eq_sum_single (X ω - meanMatrix u v)).symm

section NoiseModel
variable {r m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {u : Fin r → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin r) (Fin m) ℝ}

private lemma entryNoise_measurable (hX : IsRankOneBernoulliModel r m μ u v X)
    (p : Fin r × Fin m) : Measurable (entryNoise u v X p) :=
  ((hX.measurable_entry p.1 p.2).sub_const _).smul_const _
private lemma entryNoise_indep (hX : IsRankOneBernoulliModel r m μ u v X) :
    iIndepFun (entryNoise u v X) μ :=
  hX.iIndepFun.comp (fun p (x : ℝ) ↦ (x - u p.1 * v p.2) • Matrix.single p.1 p.2 (1 : ℝ))
    fun _ ↦ (measurable_id.sub_const _).smul_const _
private lemma entryNoise_mean (hX : IsRankOneBernoulliModel r m μ u v X) (p : Fin r × Fin m) :
    ∫ ω, entryNoise u v X p ω ∂μ = 0 := by
  simp_rw [entryNoise]; rw [integral_smul_const, hX.integral_sub_mean p.1 p.2, zero_smul]
private lemma entryNoise_ae_norm_le (hX : IsRankOneBernoulliModel r m μ u v X)
    (p : Fin r × Fin m) : ∀ᵐ ω ∂μ, ‖entryNoise u v X p ω‖ ≤ 1 := by
  obtain ⟨huv, _⟩ := hX.hasLaw_entry p.1 p.2
  filter_upwards [hX.ae_nonneg, hX.ae_le_one] with ω h0 h1
  rw [entryNoise, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (abs_le.mpr ⟨by linarith [h0 p.1 p.2, huv.2],
    by linarith [h1 p.1 p.2, huv.1]⟩) (l2_opNorm_single_le_one p.1 p.2)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
private lemma sum_single_diag_le {a b : ℕ} (w : Fin a → Fin b → ℝ) (hw : ∀ i j, w i j ≤ 1 / 4) :
    (∑ i : Fin a, ∑ j : Fin b, Matrix.single i i (w i j)) ≤
      Matrix.diagonal (fun _ : Fin a ↦ (b : ℝ) / 4) := by
  have hs (i : Fin a) : ∑ j : Fin b, Matrix.single i i (w i j) =
      Matrix.single i i (∑ j : Fin b, w i j) := (map_sum (Matrix.singleLinearMap ℝ i i) _ _).symm
  simp_rw [hs, Matrix.sum_single_eq_diagonal, Matrix.le_iff]
  rw [show Matrix.diagonal (fun _ : Fin a ↦ (b : ℝ) / 4) -
      Matrix.diagonal (fun i ↦ ∑ j : Fin b, w i j) =
    Matrix.diagonal (fun i ↦ (b : ℝ) / 4 - ∑ j : Fin b, w i j) from by
      ext i j; by_cases h : i = j <;> simp [h]]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr
    ((Finset.sum_le_sum fun j _ ↦ hw i j).trans_eq (by simp [div_eq_mul_inv]))
private lemma entryNoise_row_variance_le (hX : IsRankOneBernoulliModel r m μ u v X) :
    ∑ p : Fin r × Fin m, ∫ ω, entryNoise u v X p ω * (entryNoise u v X p ω)ᵀ ∂μ ≤
      Matrix.diagonal (fun _ : Fin r ↦ (m : ℝ) / 4) := by
  simp_rw [Fintype.sum_prod_type, entryNoise, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.transpose_single, Matrix.single_mul_single_same, one_mul, smul_smul,
    ← sq, integral_smul_const, hX.integral_sub_mean_sq, Matrix.smul_single, smul_eq_mul, mul_one]
  exact sum_single_diag_le _ fun i j ↦ by nlinarith [sq_nonneg (u i * v j - 1 / 2)]
private lemma entryNoise_col_variance_le (hX : IsRankOneBernoulliModel r m μ u v X) :
    ∑ p : Fin r × Fin m, ∫ ω, (entryNoise u v X p ω)ᵀ * entryNoise u v X p ω ∂μ ≤
      Matrix.diagonal (fun _ : Fin m ↦ (r : ℝ) / 4) := by
  simp_rw [Fintype.sum_prod_type, entryNoise, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.transpose_single, Matrix.single_mul_single_same, one_mul, smul_smul,
    ← sq, integral_smul_const, hX.integral_sub_mean_sq, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [Finset.sum_comm]
  exact sum_single_diag_le _ fun j i ↦ by nlinarith [sq_nonneg (u i * v j - 1 / 2)]

lemma noiseMatrix_tail_le (hX : IsRankOneBernoulliModel r m μ u v X) (hr : 0 < r) (_hm : 0 < m)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖X ω - meanMatrix u v‖} ≤ ((m + r : ℕ) : ℝ) *
      Real.exp (-(t ^ 2 / 2) / ((1 / 4 : ℝ) * max (m : ℝ) r + t / 3)) := by
  have _ := hX.isProbabilityMeasure; have _ : Nonempty (Fin r ⊕ Fin m) := ⟨Sum.inl ⟨0, hr⟩⟩
  have htail := Matrix.matrix_bernstein_rectangular_norm (Z := entryNoise u v X)
    (entryNoise_indep hX) (fun p ↦ (entryNoise_measurable hX p).aemeasurable)
    (s := Finset.univ) zero_le_one (fun p _ ↦ entryNoise_mean hX p)
    (fun p _ ↦ entryNoise_ae_norm_le hX p) (entryNoise_row_variance_le hX)
    (entryNoise_col_variance_le hX) ht
  simp_rw [sum_entryNoise_eq, Fintype.card_fin] at htail
  rw [show (r : ℝ) + m = ((m + r : ℕ) : ℝ) by push_cast; ring] at htail
  refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  · rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [l2_opNorm_diag_quarter_max_le r m])
lemma noiseMatrix_expectation_sharp_le (hX : IsRankOneBernoulliModel r m μ u v X) (_hr : 0 < r)
    (_hm : 0 < m) :
    ∫ ω, ‖X ω - meanMatrix u v‖ ∂μ ≤
      Real.sqrt ((1 / 2 : ℝ) * max (m : ℝ) r * Real.log ((m + r : ℕ) : ℝ)) +
        (1 / 3 : ℝ) * Real.log ((m + r : ℕ) : ℝ) := by
  have _ := hX.isProbabilityMeasure
  have hbound := Matrix.integral_l2_opNorm_sum_rectangular_le_of_norm_le (Z := entryNoise u v X)
    (entryNoise_indep hX) (fun p ↦ (entryNoise_measurable hX p).aemeasurable)
    (s := Finset.univ) zero_le_one (fun p _ ↦ entryNoise_mean hX p)
    (fun p _ ↦ entryNoise_ae_norm_le hX p) (entryNoise_row_variance_le hX)
    (entryNoise_col_variance_le hX) (v := (1 / 4 : ℝ) * max (m : ℝ) r)
    l2_opNorm_diag_quarter_le (l2_opNorm_diag_quarter_le.trans_eq (by rw [max_comm]))
  simp_rw [sum_entryNoise_eq, Fintype.card_fin] at hbound
  exact hbound.trans_eq
    (by rw [show (r : ℝ) + m = ((m + r : ℕ) : ℝ) by push_cast; ring]; ring_nf)
private lemma noiseMatrix_expectation_four_thirds_le (hX : IsRankOneBernoulliModel r m μ u v X)
    (hr : 0 < r) (hm : 0 < m) :
    ∫ ω, ‖X ω - meanMatrix u v‖ ∂μ ≤
      (4 / 3 : ℝ) * Real.sqrt (((m + r : ℕ) : ℝ) * Real.log ((m + r : ℕ) : ℝ)) := by
  set K : ℝ := ((m + r : ℕ) : ℝ)
  have hK2 : (2 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast (by omega : 2 ≤ m + r)
  have hL : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have h1 := Real.sqrt_le_sqrt (by
    nlinarith [max_le (Nat.cast_le.mpr (by omega) : (m : ℝ) ≤ K)
      (Nat.cast_le.mpr (by omega) : (r : ℝ) ≤ K)] :
    (1 / 2 : ℝ) * max (m : ℝ) r * Real.log K ≤ K * Real.log K)
  have hL_sq : Real.log K ≤ Real.sqrt (K * Real.log K) := (sq_le_sq₀ hL (by positivity)).mp (by
    rw [Real.sq_sqrt (by positivity), sq]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)) hL)
  linarith [noiseMatrix_expectation_sharp_le hX hr hm]
/-- Lemma `lem:Wop2` (`eq:Woplem1`, `app_spectral.tex:179`):
`E[‖W‖] ≤ 2 √((m + r) log(m + r))` for `W = X - u vᵀ`. -/
lemma noiseMatrix_expectation_le (hX : IsRankOneBernoulliModel r m μ u v X) (hr : 0 < r)
    (hm : 0 < m) :
    ∫ ω, ‖X ω - meanMatrix u v‖ ∂μ ≤
      2 * Real.sqrt (((m + r : ℕ) : ℝ) * Real.log ((m + r : ℕ) : ℝ)) :=
  (noiseMatrix_expectation_four_thirds_le hX hr hm).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
/-- Lemma `lem:Wop2` (`eq:Woplem2`, `app_spectral.tex:180-182`):
`E[‖W‖²] ≤ 120 (m + r) log(m + r)` for `W = X - u vᵀ`. -/
lemma noiseMatrix_sq_expectation_le (hX : IsRankOneBernoulliModel r m μ u v X) (hr : 0 < r)
    (hm : 0 < m) :
    ∫ ω, ‖X ω - meanMatrix u v‖ ^ 2 ∂μ ≤
      120 * ((m + r : ℕ) : ℝ) * Real.log ((m + r : ℕ) : ℝ) := by
  have _ := hX.isProbabilityMeasure
  have hbound := Matrix.integral_l2_opNorm_sq_sum_rectangular_le (Z := entryNoise u v X)
    (entryNoise_indep hX) (fun p ↦ (entryNoise_measurable hX p).aemeasurable)
    (s := Finset.univ) zero_le_one (fun p _ ↦ entryNoise_mean hX p)
    (fun p _ ↦ entryNoise_ae_norm_le hX p) (entryNoise_row_variance_le hX)
    (entryNoise_col_variance_le hX) (by simp only [Fintype.card_fin]; omega)
  simp_rw [sum_entryNoise_eq, Fintype.card_fin] at hbound
  set K : ℝ := ((m + r : ℕ) : ℝ); set L : ℝ := Real.log K
  have hK2 : (2 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast (by omega : 2 ≤ m + r)
  have hL_half : (1 / 2 : ℝ) < L := by
    linarith [Real.log_two_gt_d9, Real.log_le_log zero_lt_two hK2]
  have hL_le : L ≤ K := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hvmax := (l2_opNorm_diag_quarter_max_le r m).trans (by
    linarith [max_le (Nat.cast_le.mpr (by omega) : (m : ℝ) ≤ K)
      (Nat.cast_le.mpr (by omega) : (r : ℝ) ≤ K)] : _ ≤ K)
  rw [show (r : ℝ) + m = K by push_cast [K]; ring] at hbound
  nlinarith [mul_le_mul hvmax (by linarith : L + 1 ≤ 3 * L) (by linarith) (by linarith),
    mul_le_mul_of_nonneg_right hL_le (by linarith : 0 ≤ L),
    mul_le_mul_of_nonneg_right hK2 (by linarith : 0 ≤ L)]

end NoiseModel

/-! ### 3. Deterministic Rank-One Sign-Consistent Perturbation (`eq:davis-kahan`) -/

private lemma meanMatrix_toEuclideanLin {r m : ℕ} (u : Fin r → ℝ) (v : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (meanMatrix u v).toEuclideanLin x = ⟪WithLp.toLp 2 v, x⟫_ℝ • WithLp.toLp 2 u := by
  ext i; change ((meanMatrix u v).mulVec x.ofLp) i = _
  simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : 0 < ‖x‖) : ‖(‖x‖)⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']
private lemma norm_toLp_pos {r : ℕ} (hr : 0 < r) {u : Fin r → ℝ} (hu : ∀ i, 0 < u i) :
    0 < ‖WithLp.toLp 2 u‖ := norm_pos_iff.mpr fun h0 ↦
  (hu ⟨0, hr⟩).ne' (congrArg (fun w : EuclideanSpace ℝ (Fin r) ↦ w.ofLp ⟨0, hr⟩) h0)
private lemma norm_toEuclideanLin_le_opNorm {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  Matrix.spectralNorm_eq_l2OpNorm A ▸ Matrix.norm_toEuclideanLin_le_spectralNorm A x
private lemma inner_toEuclideanLin_transpose_eq {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin r)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [show Aᵀ = Aᴴ by ext; rfl, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]
private lemma inner_toLp_nonneg {k : ℕ} {x y : EuclideanSpace ℝ (Fin k)}
    (hx : ∀ i, 0 ≤ x.ofLp i) (hy : ∀ i, 0 ≤ y.ofLp i) : 0 ≤ ⟪x, y⟫_ℝ :=
  Finset.sum_nonneg fun i _ ↦ by simpa using mul_nonneg (hy i) (hx i)

private lemma l2_opNorm_meanMatrix {r m : ℕ} (hm : 0 < m) (u : Fin r → ℝ) (v : Fin m → ℝ)
    (hv : ∀ j, 0 < v j) : ‖meanMatrix u v‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  let uV := WithLp.toLp 2 u; let vV := WithLp.toLp 2 v; have hv_pos := norm_toLp_pos hm hv
  refine le_antisymm ?_ (by
    have hle := norm_toEuclideanLin_le_opNorm (meanMatrix u v) ((‖vV‖)⁻¹ • vV)
    rwa [norm_inv_smul_eq_one hv_pos, mul_one, meanMatrix_toEuclideanLin, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by positivity), sq,
      ← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul, mul_comm] at hle)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖(meanMatrix u v).toEuclideanLin x‖ ≤ ‖uV‖ * ‖vV‖ * ‖x‖
  rw [meanMatrix_toEuclideanLin, norm_smul, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm vV x, norm_nonneg uV]

lemma leadingRightSV_sub_unit_le_two {r m : ℕ} (hm : 0 < m) (Ahat : Matrix (Fin r) (Fin m) ℝ)
    {v₀ : EuclideanSpace ℝ (Fin m)} (hv₀ : ‖v₀‖ = 1) : ‖leadingRightSV Ahat - v₀‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by rw [leadingRightSV_norm hm Ahat, hv₀]; norm_num)

section RankOnePerturb
variable {r m : ℕ} {u : Fin r → ℝ} {v : Fin m → ℝ} {Ahat : Matrix (Fin r) (Fin m) ℝ}

/-- **Deterministic rank-one sign-consistent perturbation bound** (`eq:davis-kahan`): for positive
`u`, `v` and entrywise nonnegative `Ahat`, if `2 * ‖Ahat - meanMatrix u v‖ < ‖u‖ * ‖v‖`, then
`‖leadingRightSV Ahat - v₀‖ ≤ √2 * ‖W‖ / (‖u‖ * ‖v‖ - 2 * ‖W‖)`. -/
theorem rankOne_leadingRightSV_sub_le (hr : 0 < r) (hm : 0 < m) (hu : ∀ i, 0 < u i)
    (hv : ∀ j, 0 < v j) (hAnn : ∀ i j, 0 ≤ Ahat i j)
    (hW : 2 * ‖Ahat - meanMatrix u v‖ < ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) :
    ‖leadingRightSV Ahat - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ≤
      Real.sqrt 2 * ‖Ahat - meanMatrix u v‖ /
        (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ - 2 * ‖Ahat - meanMatrix u v‖) := by
  let uV := WithLp.toLp 2 u; let vV := WithLp.toLp 2 v
  have hu_pos : 0 < ‖uV‖ := norm_toLp_pos hr hu; have hv_pos : 0 < ‖vV‖ := norm_toLp_pos hm hv
  let u₀ := (‖uV‖)⁻¹ • uV; let v₀ := (‖vV‖)⁻¹ • vV
  have hv₀ : ‖v₀‖ = 1 := norm_inv_smul_eq_one hv_pos
  let A := meanMatrix u v; let W := Ahat - A; let σ₀ := ‖uV‖ * ‖vV‖; let σhat := ‖Ahat‖
  let vhat := leadingRightSV Ahat; have hvhat : ‖vhat‖ = 1 := leadingRightSV_norm hm Ahat
  have hvhat_nn := leadingRightSV_nonneg Ahat
  have hσhat_ge : σ₀ - ‖W‖ ≤ σhat := by
    have : ‖A‖ ≤ σhat + ‖W‖ := (by simp [W] : ‖A‖ = ‖Ahat - W‖) ▸ norm_sub_le _ _
    linarith [l2_opNorm_meanMatrix hm u v hv]
  have hσhat_pos : 0 < σhat := by linarith [norm_nonneg W]
  let uhat : EuclideanSpace ℝ (Fin r) := σhat⁻¹ • Ahat.toEuclideanLin vhat
  have huhat : ‖uhat‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), leadingRightSV_spectralNorm hm hAnn,
      Matrix.spectralNorm_eq_l2OpNorm, inv_mul_cancel₀ hσhat_pos.ne']
  have huhat_nn (i : Fin r) : 0 ≤ uhat.ofLp i := by
    change 0 ≤ σhat⁻¹ * ∑ j : Fin m, Ahat i j * vhat.ofLp j
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hAnn i j) (hvhat_nn j))
  have hAhat_vhat : Ahat.toEuclideanLin vhat = σhat • uhat := by
    simp [uhat, smul_smul, mul_inv_cancel₀ hσhat_pos.ne']
  have hAhatT_uhat : Ahatᵀ.toEuclideanLin uhat = σhat • vhat := by
    have hle : ‖Ahatᵀ.toEuclideanLin uhat‖ ≤ σhat := (norm_toEuclideanLin_le_opNorm Ahatᵀ uhat
      ).trans_eq (by rw [show Ahatᵀ = Ahatᴴ by ext; rfl, Matrix.l2_opNorm_conjTranspose, huhat,
        mul_one])
    have hsq : ‖Ahatᵀ.toEuclideanLin uhat - σhat • vhat‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
        ← inner_toEuclideanLin_transpose_eq, hAhat_vhat, real_inner_smul_left,
        real_inner_self_eq_norm_sq, huhat, norm_smul, Real.norm_of_nonneg hσhat_pos.le, hvhat]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  let α : ℝ := ⟪v₀, vhat⟫_ℝ
  have hα_nn : 0 ≤ α := inner_toLp_nonneg (fun j ↦ mul_nonneg (by positivity) (hv j).le) hvhat_nn
  have hα_le : α ≤ 1 := (le_abs_self α).trans
    ((abs_real_inner_le_norm v₀ vhat).trans_eq (by rw [hv₀, hvhat, mul_one]))
  let z : EuclideanSpace ℝ (Fin m) := v₀ - α • vhat
  have hz_norm_sq : ‖z‖ ^ 2 = 1 - α ^ 2 := by
    rw [norm_sub_sq_real, hv₀, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα_nn,
      hvhat, mul_one]; change 1 ^ 2 - 2 * (α * α) + α ^ 2 = 1 - α ^ 2; ring
  have hA_act (x : EuclideanSpace ℝ (Fin m)) : A.toEuclideanLin x = (σ₀ * ⟪v₀, x⟫_ℝ) • u₀ := by
    rw [meanMatrix_toEuclideanLin]; change ⟪vV, x⟫_ℝ • uV = _
    rw [show vV = ‖vV‖ • v₀ by simp [v₀, smul_smul, hv_pos.ne'], show uV = ‖uV‖ • u₀ by
      simp [u₀, smul_smul, hu_pos.ne'], real_inner_smul_left, smul_smul]; congr 1; ring
  have huhat_u0_nn : 0 ≤ ⟪uhat, u₀⟫_ℝ :=
    inner_toLp_nonneg huhat_nn fun i ↦ mul_nonneg (by positivity) (hu i).le
  have hperp : σ₀ * (1 - α ^ 2) * ⟪uhat, u₀⟫_ℝ ≤ ‖W‖ * Real.sqrt (1 - α ^ 2) := by
    have h0 : ⟪Ahatᵀ.toEuclideanLin uhat, z⟫_ℝ = 0 := by simp [hAhatT_uhat, real_inner_smul_left,
      z, inner_sub_right, inner_smul_right, hvhat, real_inner_comm v₀ vhat, α]; ring
    have hz_v0 : ⟪v₀, z⟫_ℝ = 1 - α ^ 2 := by
      simp [z, inner_sub_right, inner_smul_right, hv₀, α]; ring
    rw [real_inner_comm, ← inner_toEuclideanLin_transpose_eq, show Ahat = A + W by simp [W],
      map_add Matrix.toEuclideanLin A W, LinearMap.add_apply, inner_add_left, hA_act z,
      real_inner_smul_left, hz_v0, real_inner_comm uhat u₀,
      real_inner_comm uhat (W.toEuclideanLin z)] at h0
    have h1 := (neg_le_abs ⟪uhat, W.toEuclideanLin z⟫_ℝ).trans (abs_real_inner_le_norm _ _)
    have h2 := norm_toEuclideanLin_le_opNorm W z
    rw [huhat, one_mul] at h1; rw [← Real.sqrt_sq (norm_nonneg z), hz_norm_sq] at h2; linarith
  have hcos : σ₀ - 2 * ‖W‖ ≤ σ₀ * ⟪uhat, u₀⟫_ℝ := by
    have h1 : σhat = ⟪uhat, Ahat.toEuclideanLin vhat⟫_ℝ := by
      rw [hAhat_vhat, real_inner_smul_right, real_inner_self_eq_norm_sq, huhat]; ring
    rw [show Ahat = A + W by simp [W], map_add Matrix.toEuclideanLin A W, LinearMap.add_apply,
      inner_add_right, hA_act vhat, real_inner_smul_right] at h1
    have h2 := (le_abs_self _).trans ((abs_real_inner_le_norm uhat (W.toEuclideanLin vhat)
      ).trans_eq (by rw [huhat, one_mul]))
    have h3 := (norm_toEuclideanLin_le_opNorm W vhat).trans_eq (by rw [hvhat, mul_one])
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show ⟪v₀, vhat⟫_ℝ ≤ 1 from hα_le) (by positivity : 0 ≤ σ₀)) huhat_u0_nn]
  have hdiff : ‖vhat - v₀‖ ≤ Real.sqrt 2 * Real.sqrt (1 - α ^ 2) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by nlinarith), norm_sub_sq_real,
        hvhat, hv₀, real_inner_comm v₀ vhat]
      change 1 ^ 2 - 2 * α + 1 ^ 2 ≤ 2 * (1 - α ^ 2); nlinarith)
  have hsin : Real.sqrt (1 - α ^ 2) ≤ ‖W‖ / (σ₀ - 2 * ‖W‖) := by
    by_cases hα1 : α = 1
    · rw [hα1]; simp only [one_pow, sub_self, Real.sqrt_zero]; positivity
    · have hs_pos : 0 < Real.sqrt (1 - α ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [lt_of_le_of_ne hα_le hα1])
      rw [le_div_iff₀ (by linarith : 0 < σ₀ - 2 * ‖W‖), mul_comm]
      exact (mul_le_mul_of_nonneg_right hcos hs_pos.le).trans (le_of_mul_le_mul_right (by
        rwa [mul_assoc _ (Real.sqrt _), Real.mul_self_sqrt (by nlinarith), mul_right_comm])
        hs_pos)
  exact (hdiff.trans (mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg _))).trans_eq (by ring)

private lemma rankOne_leadingRightSV_sub_le_of_k_mul (hr : 0 < r) (hm : 0 < m) (hu : ∀ i, 0 < u i)
    (hv : ∀ j, 0 < v j) (hAnn : ∀ i j, 0 ≤ Ahat i j) {k : ℝ} (hk : 2 < k)
    (hW : k * ‖Ahat - meanMatrix u v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) :
    ‖leadingRightSV Ahat - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ≤
      (k / (k - 2)) * Real.sqrt 2 * ‖Ahat - meanMatrix u v‖ /
        (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by
  set σ₀ := ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖
  have huv_pos : 0 < σ₀ := mul_pos (norm_toLp_pos hr hu) (norm_toLp_pos hm hv)
  have hden : ((k - 2) / k) * σ₀ ≤ σ₀ - 2 * ‖Ahat - meanMatrix u v‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  exact (rankOne_leadingRightSV_sub_le hr hm hu hv hAnn
    (by nlinarith [norm_nonneg (Ahat - meanMatrix u v)])).trans ((div_le_div_of_nonneg_left
    (by positivity) (mul_pos (div_pos (by linarith) (by linarith : 0 < k)) huv_pos) hden).trans_eq
    (by field_simp [ne_of_gt (by linarith : 0 < k - 2), (by linarith : k ≠ 0), huv_pos.ne']))
theorem rankOne_leadingRightSV_sub_le_of_four_mul (hr : 0 < r) (hm : 0 < m) (hu : ∀ i, 0 < u i)
    (hv : ∀ j, 0 < v j) (hAnn : ∀ i j, 0 ≤ Ahat i j)
    (hW : 4 * ‖Ahat - meanMatrix u v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) :
    ‖leadingRightSV Ahat - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ≤
      Real.sqrt 8 * ‖Ahat - meanMatrix u v‖ / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) :=
  (rankOne_leadingRightSV_sub_le_of_k_mul hr hm hu hv hAnn (k := 4) (by norm_num) hW).trans_eq
    (by rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]; ring)
theorem rankOne_leadingRightSV_sub_le_quadratic (hr : 0 < r) (hm : 0 < m) (hu : ∀ i, 0 < u i)
    (hv : ∀ j, 0 < v j) (hAnn : ∀ i j, 0 ≤ Ahat i j)
    (hW : 4 * ‖Ahat - meanMatrix u v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) :
    ‖leadingRightSV Ahat - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ≤
      Real.sqrt 8 * ‖Ahat - meanMatrix u v‖ / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) +
        Real.sqrt 2 * ‖Ahat - meanMatrix u v‖ ^ 2 /
          (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) :=
  (rankOne_leadingRightSV_sub_le_of_four_mul hr hm hu hv hAnn hW).trans
    (le_add_of_nonneg_right (by positivity))
theorem rankOne_leadingRightSV_sub_le_of_ten_mul (hr : 0 < r) (hm : 0 < m) (hu : ∀ i, 0 < u i)
    (hv : ∀ j, 0 < v j) (hAnn : ∀ i j, 0 ≤ Ahat i j)
    (hW : 10 * ‖Ahat - meanMatrix u v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) :
    ‖leadingRightSV Ahat - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ≤
      (5 / 4 : ℝ) * Real.sqrt 2 * ‖Ahat - meanMatrix u v‖ /
        (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) :=
  (rankOne_leadingRightSV_sub_le_of_k_mul hr hm hu hv hAnn (k := 10) (by norm_num) hW).trans_eq
    (by norm_num)

end RankOnePerturb

/-! ### 4. Lemma `lem:daviskahan` and Algorithm 1 Row-Split Bounds -/

private lemma sigma0_lower_bound {r m : ℕ} {c C : ℝ} (hc : 0 < c) {u : Fin r → ℝ}
    {v : Fin m → ℝ} (hu : ∀ i, u i ∈ Set.Icc c C) (hv : ∀ j, v j ∈ Set.Icc c C) :
    c ^ 2 * Real.sqrt ((r : ℝ) * m) ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hge {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, w i ∈ Set.Icc c C) :
      c * Real.sqrt k ≤ ‖WithLp.toLp 2 w‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), EuclideanSpace.norm_sq_eq]
    exact (by simp [mul_comm] : c ^ 2 * (k : ℝ) = ∑ _ : Fin k, c ^ 2).trans_le
      (Finset.sum_le_sum fun i _ ↦ by simpa [sq_abs] using pow_le_pow_left₀ hc.le (hw i).1 2))
  rw [Real.sqrt_mul (Nat.cast_nonneg r)]
  exact (mul_le_mul (hge hu) (hge hv) (by positivity) (norm_nonneg _)).trans_eq' (by ring)
private lemma min_mul_le_three_mul_div {r m n₀ : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hn₀_ge : n₀ ≤ 3 * r) : min (m : ℝ) n₀ ≤ 3 * ((r : ℝ) * m / max (m : ℝ) r) := by
  rcases le_total (m : ℝ) r with h | h
  · rw [max_eq_right h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hr.ne')]
    exact (min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · rw [max_eq_left h, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
    exact (min_le_right _ _).trans (by exact_mod_cast hn₀_ge)
private lemma sqrt_mul_le_max (r m : ℕ) : Real.sqrt ((r : ℝ) * m) ≤ max (m : ℝ) r :=
  Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [le_max_left (m : ℝ) r, le_max_right (m : ℝ) r]⟩
private lemma integrable_leadingRightSV_sub {r m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin r → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin r) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel r m μ u v X) (hm : 0 < m)
    (v₀ : EuclideanSpace ℝ (Fin m)) (hv₀ : ‖v₀‖ = 1) :
    Integrable (fun ω ↦ ‖leadingRightSV (X ω) - v₀‖) μ := by
  have _ := hX.isProbabilityMeasure
  have hm1 := measurable_comp_of_zero_one (measurable_snap01_entry hX.measurable_entry)
    (fun ω a b ↦ snap01_zero_or_one (X ω) a b) leadingRightSV
  exact Integrable.of_bound ((hm1.aemeasurable.congr ((ae_eq_snap01 hX).mono fun _ hω ↦ by
    dsimp only; rw [← hω])).sub_const v₀).norm.aestronglyMeasurable 2
    (.of_forall fun ω ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le
      (leadingRightSV_sub_unit_le_two hm (X ω) hv₀))
private lemma measurable_noiseMatrix {r m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin r → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin r) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel r m μ u v X) : Measurable (fun ω ↦ X ω - meanMatrix u v) :=
  (show (fun ω ↦ X ω - meanMatrix u v) = fun ω ↦ ∑ p : Fin r × Fin m, entryNoise u v X p ω from
    funext fun ω ↦ (sum_entryNoise_eq u v X ω).symm) ▸
      Finset.measurable_fun_sum Finset.univ fun p _ ↦ entryNoise_measurable hX p
private lemma integrable_noiseMatrix_norm {r m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin r → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin r) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel r m μ u v X) :
    Integrable (fun ω ↦ ‖X ω - meanMatrix u v‖) μ := by
  have _ := hX.isProbabilityMeasure
  refine Integrable.of_bound (measurable_noiseMatrix hX).norm.aestronglyMeasurable (r * m : ℕ) ?_
  filter_upwards [ae_all_iff.mpr fun p : Fin r × Fin m ↦ entryNoise_ae_norm_le hX p] with ω hω
  rw [Real.norm_of_nonneg (norm_nonneg _), ← sum_entryNoise_eq]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦ hω p).trans_eq (by simp))

section GeneralModel
variable {r m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c C : ℝ}
  {u : Fin r → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin r) (Fin m) ℝ}

private lemma davisKahan_tail_aux {n₀ : ℕ} (hX : IsBoundedRankOneModel r m μ c C u v X)
    (hr : 0 < r) (hm : 0 < m) (hn₀_ge : n₀ ≤ 3 * r) (hn₀_le : r ≤ n₀) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    μ.real {ω | ε ≤ ‖leadingRightSV (X ω) - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖} ≤
      ((m + n₀ : ℕ) : ℝ) * Real.exp (-constC2 c * ε ^ 2 * min (m : ℝ) n₀) := by
  let _ := hX.isRankOne.isProbabilityMeasure; have hc_pos := hX.c_pos
  have hσ_lb := sigma0_lower_bound hc_pos hX.u_mem hX.v_mem
  have hσ0_pos : 0 < c ^ 2 * Real.sqrt ((r : ℝ) * m) := by positivity
  let t : ℝ := (ε / 4 * c ^ 2) * Real.sqrt ((r : ℝ) * m)
  have hmeas_le : μ.real {ω | ε ≤ ‖leadingRightSV (X ω) - (‖WithLp.toLp 2 v‖)⁻¹ •
      WithLp.toLp 2 v‖} ≤ μ.real {ω | t ≤ ‖X ω - meanMatrix u v‖} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hX.isRankOne.ae_nonneg] with ω hnn hω
    by_cases h4 : 4 * ‖X ω - meanMatrix u v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖
    · have h1 := (mul_le_mul_of_nonneg_left hσ_lb hε0.le).trans ((le_div_iff₀
        (hσ0_pos.trans_le hσ_lb)).mp (hω.trans (rankOne_leadingRightSV_sub_le_of_four_mul hr hm
          (fun i ↦ hc_pos.trans_le (hX.u_mem i).1) (fun j ↦ hc_pos.trans_le (hX.v_mem j).1)
          hnn h4)))
      have : Real.sqrt 8 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      dsimp [t]; nlinarith [norm_nonneg (X ω - meanMatrix u v)]
    · push Not at h4; dsimp [t]
      linarith [mul_le_mul_of_nonneg_right (by linarith : ε / 4 ≤ 1 / 4) hσ0_pos.le]
  have hc_sq : c ^ 2 ≤ 1 := pow_le_one₀ hc_pos.le hX.c_lt_one.le
  have ht_le : t ≤ (1 / 4 : ℝ) * max (m : ℝ) r := mul_le_mul
    (by nlinarith [sq_nonneg c]) (sqrt_mul_le_max r m) (Real.sqrt_nonneg _) (by norm_num)
  have hexp_le : -(t ^ 2 / 2) / ((1 / 4 : ℝ) * max (m : ℝ) r + t / 3) ≤
      -constC2 c * ε ^ 2 * min (m : ℝ) n₀ := by
    rw [constC2_def, neg_div, neg_mul, neg_mul, neg_le_neg_iff]
    have hmin := mul_le_mul_of_nonneg_left (min_mul_le_three_mul_div hr hm hn₀_ge)
      (by positivity : 0 ≤ (1 / 48 : ℝ) * c ^ 4 * ε ^ 2)
    have hp : 0 ≤ c ^ 4 * ε ^ 2 * ((r : ℝ) * m / max (m : ℝ) r) := by positivity
    refine (by linarith : c ^ 4 / 48 * ε ^ 2 * min (m : ℝ) n₀ ≤
      3 / 32 * c ^ 4 * ε ^ 2 * ((r : ℝ) * m / max (m : ℝ) r)).trans
      ((le_of_eq ?_).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith : (1 / 4 : ℝ) * max (m : ℝ) r + t / 3 ≤ (1 / 3 : ℝ) * max (m : ℝ) r)))
    dsimp [t]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [(by positivity : 0 < max (m : ℝ) r).ne']; ring
  exact (hmeas_le.trans (noiseMatrix_tail_le hX.isRankOne hr hm (by positivity))).trans
    (mul_le_mul (by exact_mod_cast Nat.add_le_add_left hn₀_le m) (Real.exp_le_exp.mpr hexp_le)
      (Real.exp_pos _).le (Nat.cast_nonneg _))

/-- Lemma `lem:daviskahan`(a) (`analysis.tex:118-119`): tail bound for `r × m` rank-1 model. -/
theorem davisKahan_tail (hX : IsBoundedRankOneModel r m μ c C u v X) (hr : 0 < r) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real {ω | ε ≤ ‖leadingRightSV (X ω) - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖} ≤
      ((m + r : ℕ) : ℝ) * Real.exp (-constC2 c * ε ^ 2 * min (m : ℝ) r) :=
  davisKahan_tail_aux hX hr hm (by omega) le_rfl hε0 hε1.le

private lemma davisKahan_expectation_aux {n₀ : ℕ} (hX : IsBoundedRankOneModel r m μ c C u v X)
    (hr : 0 < r) (hm : 0 < m) (hn₀_ge : n₀ ≤ 3 * r) (hn₀_le : r ≤ n₀) :
    ∫ ω, ‖leadingRightSV (X ω) - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ∂μ ≤
      constC3 c * Real.sqrt (Real.log ((m + n₀ : ℕ) : ℝ) / min (m : ℝ) n₀) := by
  let _ := hX.isRankOne.isProbabilityMeasure; have hc_pos := hX.c_pos
  let v₀ := (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v
  have hv₀ := norm_inv_smul_eq_one (norm_toLp_pos hm fun j ↦ hc_pos.trans_le (hX.v_mem j).1)
  have hm_pos : (0 : ℝ) < m := (by positivity); have hr_pos : (0 : ℝ) < r := by positivity
  have hσ_lb := sigma0_lower_bound hc_pos hX.u_mem hX.v_mem
  have hσ_pos : 0 < c ^ 2 * Real.sqrt ((r : ℝ) * m) := by positivity
  have hmono : ∫ ω, ‖leadingRightSV (X ω) - v₀‖ ∂μ ≤
      (8 / (c ^ 2 * Real.sqrt ((r : ℝ) * m))) * ∫ ω, ‖X ω - meanMatrix u v‖ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_leadingRightSV_sub hX.isRankOne hm v₀ hv₀)
      ((integrable_noiseMatrix_norm hX.isRankOne).const_mul _)
      (hX.isRankOne.ae_nonneg.mono fun ω hnn ↦ ?_)
    dsimp only; rw [div_mul_eq_mul_div]
    by_cases hcond : 4 * ‖X ω - meanMatrix u v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖
    · exact (rankOne_leadingRightSV_sub_le_of_four_mul hr hm
        (fun i ↦ hc_pos.trans_le (hX.u_mem i).1) (fun j ↦ hc_pos.trans_le (hX.v_mem j).1)
        hnn hcond).trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.sqrt 8 ≤ 8) (norm_nonneg _))
          hσ_pos hσ_lb)
    · push Not at hcond; rw [le_div_iff₀ hσ_pos]
      nlinarith [hσ_pos, hσ_lb, leadingRightSV_sub_unit_le_two hm (X ω) hv₀]
  have hratio : ((m + r : ℕ) : ℝ) / ((r : ℝ) * m) ≤ 4 / min (m : ℝ) n₀ := by
    rw [div_le_div_iff₀ (mul_pos hr_pos hm_pos)
      (lt_min hm_pos (hr_pos.trans_le (by exact_mod_cast hn₀_le)))]
    have := mul_le_mul_of_nonneg_left ((min_le_right (m : ℝ) n₀).trans
      (by exact_mod_cast hn₀_ge : (n₀ : ℝ) ≤ 3 * r)) hm_pos.le
    push_cast; linarith [mul_le_mul_of_nonneg_left (min_le_left (m : ℝ) n₀) hr_pos.le]
  have hsqrt_le : Real.sqrt (((m + r : ℕ) : ℝ) / ((r : ℝ) * m) * Real.log ((m + r : ℕ) : ℝ)) ≤
      2 * Real.sqrt (Real.log ((m + n₀ : ℕ) : ℝ) / min (m : ℝ) n₀) := by
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt ((mul_le_mul hratio (Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast (by omega : m + r ≤ m + n₀) : ((m + r : ℕ) : ℝ) ≤ (m + n₀ : ℕ)))
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + r))) (by positivity)).trans_eq
      (by ring))
  have hconst_le : ((32 / 3 : ℝ) / c ^ 2) * 2 ≤ constC3 c := by
    rw [constC3_def]
    have h256 : (256 / 9 : ℝ) ≤ 30 * Real.sqrt 2 :=
      (sq_le_sq₀ (by norm_num) (by positivity)).mp (by nlinarith [Real.sq_sqrt zero_le_two])
    linarith [sq_nonneg (2 / c ^ 2 - 16 / 3 : ℝ), show 4 / c ^ 4 + 256 / 9 -
      ((32 / 3 : ℝ) / c ^ 2) * 2 = (2 / c ^ 2 - 16 / 3) ^ 2 by field_simp [hc_pos.ne']; ring]
  refine ((hmono.trans (mul_le_mul_of_nonneg_left (noiseMatrix_expectation_four_thirds_le
    hX.isRankOne hr hm) (by positivity))).trans_eq (by rw [show 8 / (c ^ 2 * Real.sqrt
      ((r : ℝ) * m)) * ((4 / 3 : ℝ) * Real.sqrt (((m + r : ℕ) : ℝ) *
        Real.log ((m + r : ℕ) : ℝ))) = (32 / 3 / c ^ 2) * (Real.sqrt (((m + r : ℕ) : ℝ) *
        Real.log ((m + r : ℕ) : ℝ)) / Real.sqrt ((r : ℝ) * m)) by ring,
      ← Real.sqrt_div (by positivity), mul_div_right_comm])).trans ((mul_le_mul_of_nonneg_left
      hsqrt_le (by positivity)).trans ((mul_le_mul_of_nonneg_right hconst_le
        (Real.sqrt_nonneg _)).trans_eq' (by ring)))

/-- Lemma `lem:daviskahan`(b) (`analysis.tex:120-121`): expectation bound for `r × m` model. -/
theorem davisKahan_expectation (hX : IsBoundedRankOneModel r m μ c C u v X) (hr : 0 < r)
    (hm : 0 < m) :
    ∫ ω, ‖leadingRightSV (X ω) - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ∂μ ≤
      constC3 c * Real.sqrt (Real.log ((m + r : ℕ) : ℝ) / min (m : ℝ) r) :=
  davisKahan_expectation_aux hX hr hm (by omega) le_rfl

private lemma davisKahan_expectation_sharp_aux {n₀ : ℕ} {ε : ℝ}
    (hX : IsBoundedRankOneModel r m μ c C u v X) (hr : 0 < r) (hm : 0 < m) (hn0 : 2 ≤ n₀)
    (hn₀_ge : n₀ ≤ 3 * r) (hn₀_le : r ≤ n₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcond : Real.log ((m + n₀ : ℕ) + 2 : ℝ) < constC4 c * min (m : ℝ) n₀ * ε ^ 2) :
    (2 / c) * ∫ ω, ‖leadingRightSV (X ω) - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ∂μ <
      ε / 3 := by
  let _ := hX.isRankOne.isProbabilityMeasure; have hc_pos := hX.c_pos
  have hc_lt1 := hX.c_lt_one; rw [constC4_eq_of_le_one hc_pos.le hc_lt1.le] at hcond
  set M : ℝ := max (m : ℝ) r; set N : ℝ := min (m : ℝ) n₀
  set L : ℝ := Real.log ((m + r : ℕ) : ℝ); set L2 : ℝ := Real.log ((m + n₀ : ℕ) + 2 : ℝ)
  have hN_pos : 0 < N := lt_min (by positivity) (by positivity)
  have hcond' : 432 * L2 < c ^ 6 * N * ε ^ 2 := by linarith
  have hpow1 (a b : ℕ) : c ^ a * ε ^ b ≤ 1 := (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ hc_pos.le hc_lt1.le)).trans (pow_le_one₀ hε0.le hε1.le)
  have hN_gt : 432 * L2 < N :=
    hcond'.trans_le ((mul_le_of_le_one_left hN_pos.le (hpow1 6 2)).trans_eq' (by ring))
  have hL2_gt : (27 / 4 : ℝ) < L2 := by
    have h4 : (2 : ℝ) * Real.log 2 ≤ L2 := by
      simpa [L2, Real.log_pow] using Real.log_le_log (by norm_num)
        (by exact_mod_cast (by omega : 4 ≤ m + n₀ + 2) : (2 : ℝ) ^ (2 : ℕ) ≤ _)
    have h10 : (10 : ℝ) * Real.log 2 ≤ L2 := by
      simpa [L2, Real.log_pow] using Real.log_le_log (by norm_num) (by
        linarith [Real.log_two_gt_d9, min_le_left (m : ℝ) n₀, min_le_right (m : ℝ) n₀] :
        (2 : ℝ) ^ (10 : ℕ) ≤ _)
    linarith [Real.log_two_gt_d9]
  have hL_le_L2 : L ≤ L2 := Real.log_le_log (Nat.cast_pos.mpr (by omega))
    (by exact_mod_cast (by omega : m + r ≤ m + n₀ + 2))
  let v₀ := (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v
  have hv₀ := norm_inv_smul_eq_one (norm_toLp_pos hm fun j ↦ hc_pos.trans_le (hX.v_mem j).1)
  have hσ_lb := sigma0_lower_bound hc_pos hX.u_mem hX.v_mem
  let σ₀ : ℝ := c ^ 2 * Real.sqrt ((r : ℝ) * m); have hσ₀_pos : 0 < σ₀ := by positivity
  let S_tail : Set Ω := {ω | σ₀ / 10 ≤ ‖X ω - meanMatrix u v‖}
  have hS_m : MeasurableSet S_tail := (measurable_noiseMatrix hX.isRankOne).norm measurableSet_Ici
  have hW := integrable_noiseMatrix_norm hX.isRankOne
  have hint_mono : ∫ ω, ‖leadingRightSV (X ω) - v₀‖ ∂μ ≤
      ((5 / 4 : ℝ) * Real.sqrt 2 / σ₀) * ∫ ω, ‖X ω - meanMatrix u v‖ ∂μ + 2 * μ.real S_tail := by
    let hI : Integrable (S_tail.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hS_m
    rw [← integral_indicator_one hS_m, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hW.const_mul _) (hI.const_mul 2)]
    refine integral_mono_ae (integrable_leadingRightSV_sub hX.isRankOne hm v₀ hv₀)
      ((hW.const_mul _).add (hI.const_mul 2)) (hX.isRankOne.ae_nonneg.mono fun ω hnn ↦ ?_)
    dsimp only; by_cases ht : ω ∈ S_tail
    · rw [Set.indicator_of_mem ht, Pi.one_apply]
      linarith [leadingRightSV_sub_unit_le_two hm (X ω) hv₀,
        show 0 ≤ ((5 / 4 : ℝ) * Real.sqrt 2 / σ₀) * ‖X ω - meanMatrix u v‖ by positivity]
    · rw [Set.indicator_of_notMem ht, mul_zero, add_zero]
      exact ((rankOne_leadingRightSV_sub_le_of_ten_mul hr hm (fun i ↦ hc_pos.trans_le
        (hX.u_mem i).1) (fun j ↦ hc_pos.trans_le (hX.v_mem j).1) hnn (by
          linarith [show ‖X ω - meanMatrix u v‖ < σ₀ / 10 by simpa [S_tail, not_le] using ht])
        ).trans (div_le_div_of_nonneg_left (by positivity) hσ₀_pos hσ_lb)).trans_eq (by ring)
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + r))
  have hW_comb : ∫ ω, ‖X ω - meanMatrix u v‖ ∂μ ≤
      (37 / 36 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * M * L) := by
    have hL_le_M : L ≤ M / 288 := by linarith [min_le_left (m : ℝ) n₀, le_max_left (m : ℝ) r]
    have hL_sq : L ≤ (1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * M * L) :=
      (sq_le_sq₀ hL0 (by positivity)).mp (by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq]
        exact (mul_le_mul_of_nonneg_right hL_le_M hL0).trans_eq (by ring))
    linarith [noiseMatrix_expectation_sharp_le hX.isRankOne hr hm]
  have hterm1 : (2 / c) * (((5 / 4 : ℝ) * Real.sqrt 2 / σ₀) *
      ((37 / 36 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * M * L))) < (185 / 864 : ℝ) * ε := by
    have hinv : M / ((r : ℝ) * m) ≤ 3 / N := (div_le_div_iff₀ (by positivity) hN_pos).mpr
      ((mul_le_mul_of_nonneg_left (min_mul_le_three_mul_div hr hm hn₀_ge)
        (by positivity)).trans_eq (by dsimp [M, N]; field_simp [(by positivity : 0 < M).ne']))
    have hsqrt_lt : Real.sqrt 2 * Real.sqrt ((1 / 2 : ℝ) * M * L) / Real.sqrt ((r : ℝ) * m) <
        c ^ 3 * ε / 12 := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_div (by positivity),
        Real.sqrt_lt' (by positivity)]
      have hle := mul_le_mul hinv hL_le_L2 hL0 (by positivity)
      have hlt : L2 / N < c ^ 6 * ε ^ 2 / 432 := (div_lt_iff₀ hN_pos).mpr (by linarith)
      linarith [show 2 * ((1 / 2 : ℝ) * M * L) / ((r : ℝ) * m) = M / ((r : ℝ) * m) * L by ring,
        show 3 / N * L2 = 3 * (L2 / N) by ring]
    refine ((mul_lt_mul_of_pos_left hsqrt_lt (by positivity : 0 < 185 / (72 * c ^ 3))).trans_eq
      (by field_simp [hc_pos.ne']; ring)).trans_eq' (by simp only [σ₀]; ring)
  have hterm3 : (2 / c) * (2 * μ.real S_tail) < (32 / 289 : ℝ) * ε := by
    have hσ_le : σ₀ ≤ M := (mul_le_mul (pow_le_one₀ hc_pos.le hc_lt1.le)
      (sqrt_mul_le_max r m) (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
    set x : ℝ := (1 / 170 : ℝ) * c ^ 4 * N
    have hexp_split : -((σ₀ / 10) ^ 2 / 2) / ((1 / 4 : ℝ) * M + (σ₀ / 10) / 3) ≤ -x := by
      rw [neg_div, neg_le_neg_iff]
      refine ((mul_le_mul_of_nonneg_left (min_mul_le_three_mul_div hr hm hn₀_ge) (by
        positivity : 0 ≤ (1 / 170 : ℝ) * c ^ 4)).trans_eq (by
          dsimp [M, σ₀]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [(by positivity : 0 < M).ne']; ring)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith :
          (1 / 4 : ℝ) * M + (σ₀ / 10) / 3 ≤ (17 / 60 : ℝ) * M))
    have hy_17 : (17 / 2 : ℝ) / (c ^ 2 * ε ^ 2) < x - L := (div_lt_iff₀ (by positivity)).mpr (by
      have hL_c : L * (c ^ 2 * ε ^ 2) ≤ L2 :=
        (mul_le_of_le_one_right hL0 (hpow1 2 2)).trans hL_le_L2
      nlinarith [show (x - L) * (c ^ 2 * ε ^ 2) =
        (1 / 170 : ℝ) * (c ^ 6 * N * ε ^ 2) - L * (c ^ 2 * ε ^ 2) by dsimp [x]; ring])
    have hy_pos : 0 < x - L := lt_trans (by positivity) hy_17
    have hexp_lt : Real.exp (-(x - L)) < (8 / 289 : ℝ) * c ^ 4 * ε ^ 4 := by
      have hsum := Real.sum_le_exp_of_nonneg hy_pos.le 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have hrec : Real.exp (-(x - L)) ≤ 2 / (x - L) ^ 2 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        linarith
      exact (hrec.trans_lt (div_lt_div_of_pos_left (by norm_num) (by positivity)
        (pow_lt_pow_left₀ hy_17 (by positivity) (by norm_num)))).trans_eq
        (by field_simp [hc_pos.ne', hε0.ne']; ring)
    have htail_lt : μ.real S_tail < (8 / 289 : ℝ) * c ^ 4 * ε ^ 4 := by
      have hm_r : (0 : ℝ) < ((m + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb := (noiseMatrix_tail_le hX.isRankOne hr hm (t := σ₀ / 10) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_split) hm_r.le)
      rw [show ((m + r : ℕ) : ℝ) = Real.exp L from (Real.exp_log hm_r).symm, ← Real.exp_add,
        show L + -x = -(x - L) by ring] at hb
      exact hb.trans_lt hexp_lt
    have hc3 : c ^ 3 * ε ^ 4 ≤ ε :=
      (mul_le_of_le_one_left hε0.le (hpow1 3 3)).trans_eq' (by ring)
    exact ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left htail_lt zero_lt_two)
      (by positivity)).trans_eq (by field_simp [hc_pos.ne']; ring)).trans_le
      (mul_le_mul_of_nonneg_left hc3 (by norm_num))
  linarith [(mul_le_mul_of_nonneg_left (hint_mono.trans (add_le_add
    (mul_le_mul_of_nonneg_left hW_comb (by positivity)) le_rfl))
    (by positivity : 0 ≤ 2 / c)).trans_eq (mul_add _ _ _)]

end GeneralModel

section RowSplits
variable {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c C : ℝ}
  {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}

/-- Lemma `lem:daviskahan`(a) specialized to `rowSplitA` (`n / 2` rows, `n ≥ 2`). -/
theorem davisKahan_tail_rowSplitA (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n)
    (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real {ω | ε ≤ ‖leadingRightSV (rowSplitA n m (X ω)) - (‖WithLp.toLp 2 v‖)⁻¹ •
      WithLp.toLp 2 v‖} ≤ ((m + n : ℕ) : ℝ) * Real.exp (-constC2 c * ε ^ 2 * min (m : ℝ) n) :=
  davisKahan_tail_aux (rowSplitA_isBoundedRankOneModel hX) (by omega) hm (by omega)
    (Nat.div_le_self n 2) hε0 hε1.le
/-- Lemma `lem:daviskahan`(a) specialized to `rowSplitB` (`n - n / 2` rows, `n ≥ 2`). -/
theorem davisKahan_tail_rowSplitB (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n)
    (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real {ω | ε ≤ ‖leadingRightSV (rowSplitB n m (X ω)) - (‖WithLp.toLp 2 v‖)⁻¹ •
      WithLp.toLp 2 v‖} ≤ ((m + n : ℕ) : ℝ) * Real.exp (-constC2 c * ε ^ 2 * min (m : ℝ) n) :=
  davisKahan_tail_aux (rowSplitB_isBoundedRankOneModel hX) (by omega) hm (by omega)
    (Nat.sub_le n (n / 2)) hε0 hε1.le
/-- Lemma `lem:daviskahan`(b) specialized to `rowSplitA` (`n / 2` rows, `n ≥ 2`). -/
theorem davisKahan_expectation_rowSplitA (hX : IsBoundedRankOneModel n m μ c C u v X)
    (hn : 2 ≤ n) (hm : 0 < m) :
    ∫ ω, ‖leadingRightSV (rowSplitA n m (X ω)) - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ∂μ ≤
      constC3 c * Real.sqrt (Real.log ((m + n : ℕ) : ℝ) / min (m : ℝ) n) :=
  davisKahan_expectation_aux (rowSplitA_isBoundedRankOneModel hX) (by omega) hm (by omega)
    (Nat.div_le_self n 2)
/-- Lemma `lem:daviskahan`(b) specialized to `rowSplitB` (`n - n / 2` rows, `n ≥ 2`). -/
theorem davisKahan_expectation_rowSplitB (hX : IsBoundedRankOneModel n m μ c C u v X)
    (hn : 2 ≤ n) (hm : 0 < m) :
    ∫ ω, ‖leadingRightSV (rowSplitB n m (X ω)) - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ∂μ ≤
      constC3 c * Real.sqrt (Real.log ((m + n : ℕ) : ℝ) / min (m : ℝ) n) :=
  davisKahan_expectation_aux (rowSplitB_isBoundedRankOneModel hX) (by omega) hm (by omega)
    (Nat.sub_le n (n / 2))
/-- Sharp expectation bound for `rowSplitA` (`thm:final_confidence`, `analysis.tex`). -/
theorem davisKahan_expectation_sharp_rowSplitA (hX : IsBoundedRankOneModel n m μ c C u v X)
    (hn : 2 ≤ n) (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcond : Real.log ((m + n : ℕ) + 2 : ℝ) < constC4 c * min (m : ℝ) n * ε ^ 2) :
    (2 / c) * ∫ ω, ‖leadingRightSV (rowSplitA n m (X ω)) - (‖WithLp.toLp 2 v‖)⁻¹ •
      WithLp.toLp 2 v‖ ∂μ < ε / 3 :=
  davisKahan_expectation_sharp_aux (rowSplitA_isBoundedRankOneModel hX) (by omega) hm hn
    (by omega) (Nat.div_le_self n 2) hε0 hε1 hcond
/-- Sharp expectation bound for `rowSplitB` (`thm:final_confidence`, `analysis.tex`). -/
theorem davisKahan_expectation_sharp_rowSplitB (hX : IsBoundedRankOneModel n m μ c C u v X)
    (hn : 2 ≤ n) (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcond : Real.log ((m + n : ℕ) + 2 : ℝ) < constC4 c * min (m : ℝ) n * ε ^ 2) :
    (2 / c) * ∫ ω, ‖leadingRightSV (rowSplitB n m (X ω)) - (‖WithLp.toLp 2 v‖)⁻¹ •
      WithLp.toLp 2 v‖ ∂μ < ε / 3 :=
  davisKahan_expectation_sharp_aux (rowSplitB_isBoundedRankOneModel hX) (by omega) hm hn
    (by omega) (Nat.sub_le n (n / 2)) hε0 hε1 hcond

end RowSplits

end Papers.arxiv_2011_04832
