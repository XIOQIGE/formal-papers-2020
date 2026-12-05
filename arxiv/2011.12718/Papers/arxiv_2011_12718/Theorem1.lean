module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.LayerEnergy
public import Papers.arxiv_2011_12718.LayerError
public import Papers.arxiv_2011_12718.ModifiedInterpolant

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parameter-Uniform Interpolation Estimate (`arXiv:2011.12718v1`, §4, Theorem 1)

Formalizes **Theorem 1** (`\label{eq:interpolation-u-uI}`, Section 4) of Zhang and Lv
(`arXiv:2011.12718v1`): for `τ ≥ k + 1` on the Bakhvalov-type mesh `\mathcal{T}` and any
solution decomposition `d` satisfying Assumption 1, there exists `C > 0` independent of
`N, ε₁, ε₂, d, u` such that:
1. `∑_{i ∈ {11, 32, 33}} ‖πᵢ Eᵢ - Eᵢ‖_{L²} ≤ C N^{-(k+1)}`, and
2. `‖u - u^I‖_E + ‖u - Π u‖_E ≤ C ((ε₁^{1/2} + ε₂)^{1/2} N^{-k} + N^{-(k+1)})`.

Also provides shared congruence, regularity, piecewise-`C^1`, and perturbation-scaling helpers
used downstream in Section 5 error splitting and convergence analysis.

## Main declarations
- `Papers.«arxiv-2011.12718».theorem1_interp_error`: Section 4 Theorem 1
  (`\label{eq:interpolation-u-uI}`).
- Shared congruence, regularity, and scaling helpers: `contDiff_one_of_succ`,
  `contDiff_two_of_succ`, `contDiff_total_of_smoothComponents`,
  `partialDerivX_eqOn_open_of_closed`, `partialDerivY_eqOn_open_of_closed`,
  `energyNorm_congr_unitSquareClosed`, `continuousOn_fst_unitSquareClosed`,
  `integrableOn_open_of_continuousOn`, `isPiecewiseC1_of_eqOn_closed`,
  `zhangLvInterp_isPiecewiseC1`, `lagrangeInterp_sub_eqOn_closed`,
  `zhangLvInterp_sub_eqOn_closed`, `rpow_neg_le_of_le_nat`,
  `rpow_half_le_sum_rpow_half`, `eps2_le_beta_div_eight_maxB`,
  `eps2_le_sqrt_mul_sum_rpow_half`.

## Source correspondence
- `V6-11-20.tex`: §4, Theorem 1 (`\label{eq:interpolation-u-uI}`,
  lines 1741–1755).
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### 1. Shared Congruence, Regularity, and Parameter-Scaling Helpers -/

section SharedHelpers

/-- Downcasts `C^{k+1}` regularity (`1 ≤ k`) to `C^1`. -/
theorem contDiff_one_of_succ {k : ℕ} (hk : 1 ≤ k) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) : ContDiff ℝ 1 v :=
  hv.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))

/-- Downcasts `C^{k+1}` regularity (`1 ≤ k`) to `C^2`. -/
theorem contDiff_two_of_succ {k : ℕ} (hk : 1 ≤ k) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) : ContDiff ℝ 2 v :=
  hv.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1))

/-- Total sum `d.total` of `k`-smooth components is `C^2` on `ℝ²`. -/
theorem contDiff_total_of_smoothComponents {k : ℕ} (hk : 1 ≤ k) {d : NineTermDecomp}
    (hsm : d.SmoothComponents k) : ContDiff ℝ 2 d.total := by
  rcases hsm with ⟨hsS, hs10, hs11, hs20, hs21, hs31, hs32, hs33, hs34⟩
  have h2 := fun {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) ↦
    contDiff_two_of_succ hk hv
  change ContDiff ℝ 2 (fun p ↦ d.S p + d.E10 p + d.E11 p + d.E20 p + d.E21 p +
    d.E31 p + d.E32 p + d.E33 p + d.E34 p)
  exact ((((((((h2 hsS).add (h2 hs10)).add (h2 hs11)).add (h2 hs20)).add (h2 hs21)).add
    (h2 hs31)).add (h2 hs32)).add (h2 hs33)).add (h2 hs34)

/-- Partial `x`-derivatives of functions agreeing on `[0, 1]²` agree on `(0, 1)²`. -/
theorem partialDerivX_eqOn_open_of_closed {u v : ℝ × ℝ → ℝ}
    (h : Set.EqOn u v unitSquareClosed) :
    Set.EqOn (partialDerivX u) (partialDerivX v) unitSquareOpen := fun _ hp ↦
  partialDerivX_eq_of_hasC1ExtensionOn (rectSet_zero_one.symm ▸ h)
    (mem_openRectSet_iff.mpr (mem_unitSquareOpen_iff.mp hp))

/-- Partial `y`-derivatives of functions agreeing on `[0, 1]²` agree on `(0, 1)²`. -/
theorem partialDerivY_eqOn_open_of_closed {u v : ℝ × ℝ → ℝ}
    (h : Set.EqOn u v unitSquareClosed) :
    Set.EqOn (partialDerivY u) (partialDerivY v) unitSquareOpen := fun _ hp ↦
  partialDerivY_eq_of_hasC1ExtensionOn (rectSet_zero_one.symm ▸ h)
    (mem_openRectSet_iff.mpr (mem_unitSquareOpen_iff.mp hp))

/-- Energy norm congruence for functions agreeing on `[0, 1]²`. -/
theorem energyNorm_congr_unitSquareClosed (ε : ℝ) {u v : ℝ × ℝ → ℝ}
    (h : Set.EqOn u v unitSquareClosed) : energyNorm ε u = energyNorm ε v := by
  rw [energyNorm_def, energyNormOn_def, energyNormSqOn_def, h1SeminormSqOn_def,
    l2NormSqOn_congr measurableSet_unitSquareOpen (partialDerivX_eqOn_open_of_closed h),
    l2NormSqOn_congr measurableSet_unitSquareOpen (partialDerivY_eqOn_open_of_closed h),
    l2NormSqOn_congr measurableSet_unitSquareOpen (h.mono unitSquareOpen_subset_unitSquareClosed),
    ← h1SeminormSqOn_def, ← energyNormSqOn_def, ← energyNormOn_def, ← energyNorm_def]

/-- Continuity on `[0, 1]²` of `p ↦ g p.1` when `g` is continuous on `[0, 1]`. -/
theorem continuousOn_fst_unitSquareClosed {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.1) unitSquareClosed :=
  hg.comp continuous_fst.continuousOn fun _ hp ↦
    ⟨(mem_unitSquareClosed_iff.mp hp).1, (mem_unitSquareClosed_iff.mp hp).2.1⟩

/-- Integrability on `(0, 1)²` of functions continuous on `[0, 1]²`. -/
theorem integrableOn_open_of_continuousOn {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f unitSquareClosed) : IntegrableOn f unitSquareOpen volume :=
  (hf.integrableOn_compact isCompact_unitSquareClosed).mono_set
    unitSquareOpen_subset_unitSquareClosed

/-- Transfers `T.IsPiecewiseC1` across equality on `[0, 1]²`. -/
theorem isPiecewiseC1_of_eqOn_closed {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (huv : Set.EqOn u v unitSquareClosed) (hv : T.IsPiecewiseC1 v) :
    T.IsPiecewiseC1 u :=
  ⟨hv.1.congr (fun _ hp ↦ huv hp), fun m hm n hn ↦
    let ⟨g, hg, hEq⟩ := hv.2 m hm n hn
    ⟨g, hg, fun _ hp ↦ (huv (hT.rect_subset_unitSquareClosed hm hn hp)).trans (hEq hp)⟩⟩

/-- Piecewise `C^1` regularity of the modified interpolant `zhangLvInterp T k d`. -/
theorem zhangLvInterp_isPiecewiseC1 {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) (d : NineTermDecomp) : T.IsPiecewiseC1 (zhangLvInterp T k d) := by
  have hL : ∀ v, T.IsPiecewiseC1 (T.lagrangeInterp k v) :=
    fun v ↦ (hT.lagrangeInterp_isPiecewiseQk hk v).isPiecewiseC1
  have hP : ∀ v, T.IsPiecewiseC1 (piMod T k v) := fun v ↦ piMod_isPiecewiseC1 hT hk v
  have heq : zhangLvInterp T k d =
      T.lagrangeInterp k d.S + T.lagrangeInterp k d.E10 + piMod T k d.E11 +
        T.lagrangeInterp k d.E20 + T.lagrangeInterp k d.E21 + T.lagrangeInterp k d.E31 +
        piMod T k d.E32 + piMod T k d.E33 + T.lagrangeInterp k d.E34 := by
    ext p; exact zhangLvInterp_def T k d p
  rw [heq]
  exact (((((((((hL d.S).add (hL d.E10)).add (hP d.E11)).add (hL d.E20)).add
    (hL d.E21)).add (hL d.E31)).add (hP d.E32)).add (hP d.E33)).add (hL d.E34))

/-- Componentwise linearity of `u - u^I` on `[0, 1]²` for a nine-term decomposition. -/
theorem lagrangeInterp_sub_eqOn_closed {T : TensorMesh} (hT : T.IsRegular) (k : ℕ)
    {d : NineTermDecomp} {u : ℝ × ℝ → ℝ} (hd : d.DecomposesOnClosed u) :
    Set.EqOn (fun p ↦ u p - T.lagrangeInterp k u p)
      (fun p ↦ (d.S p - T.lagrangeInterp k d.S p) + (d.E10 p - T.lagrangeInterp k d.E10 p) +
        (d.E11 p - T.lagrangeInterp k d.E11 p) + (d.E20 p - T.lagrangeInterp k d.E20 p) +
        (d.E21 p - T.lagrangeInterp k d.E21 p) + (d.E31 p - T.lagrangeInterp k d.E31 p) +
        (d.E32 p - T.lagrangeInterp k d.E32 p) + (d.E33 p - T.lagrangeInterp k d.E33 p) +
        (d.E34 p - T.lagrangeInterp k d.E34 p))
      unitSquareClosed := fun p hp ↦ by
  have hu_eq := hd p hp
  have hz1 := zhangLvInterp_eq_lagrangeInterp_sub hT k hd p
  have hz2 := zhangLvInterp_eq_lagrangeInterp_sub hT k
    (fun _ _ ↦ rfl : d.DecomposesOnClosed d.total) p
  have hadd : ∀ a b : ℝ × ℝ → ℝ,
      T.lagrangeInterp k (fun q ↦ a q + b q) p =
        T.lagrangeInterp k a p + T.lagrangeInterp k b p := fun _ _ ↦ by
    simp only [TensorMesh.lagrangeInterp_def, add_mul, Finset.sum_add_distrib]
  have htot : T.lagrangeInterp k d.total p =
      T.lagrangeInterp k d.S p + T.lagrangeInterp k d.E10 p + T.lagrangeInterp k d.E11 p +
        T.lagrangeInterp k d.E20 p + T.lagrangeInterp k d.E21 p + T.lagrangeInterp k d.E31 p +
        T.lagrangeInterp k d.E32 p + T.lagrangeInterp k d.E33 p +
        T.lagrangeInterp k d.E34 p := by
    change T.lagrangeInterp k (fun q ↦ d.S q + d.E10 q + d.E11 q + d.E20 q + d.E21 q +
      d.E31 q + d.E32 q + d.E33 q + d.E34 q) p = _
    simp only [hadd]
  rw [NineTermDecomp.total_def] at hu_eq
  linarith

/-- Componentwise splitting of `Π u - u` on `[0, 1]²` into standard and modified interpolants. -/
theorem zhangLvInterp_sub_eqOn_closed {T : TensorMesh} (hT : T.IsRegular) (k : ℕ)
    {d : NineTermDecomp} {u : ℝ × ℝ → ℝ} (hd : d.DecomposesOnClosed u) :
    Set.EqOn (zhangLvInterp T k d - u)
      ((T.lagrangeInterp k d.S - d.S) + (T.lagrangeInterp k d.E10 - d.E10) +
        (piMod T k d.E11 - d.E11) + (T.lagrangeInterp k d.E20 - d.E20) +
        (T.lagrangeInterp k d.E21 - d.E21) + (T.lagrangeInterp k d.E31 - d.E31) +
        (piMod T k d.E32 - d.E32) + (piMod T k d.E33 - d.E33) +
        (T.lagrangeInterp k d.E34 - d.E34))
      unitSquareClosed := fun p hp ↦ by
  have h := lagrangeInterp_sub_eqOn_closed hT k hd hp
  have hz := zhangLvInterp_eq_lagrangeInterp_sub hT k hd p
  simp only [Pi.add_apply, Pi.sub_apply, piMod_def] at h ⊢
  linarith

/-- Monotonicity `(N : ℝ) ^ (-b) ≤ (N : ℝ) ^ (-a)` when `8 ≤ N` and `a ≤ b`. -/
theorem rpow_neg_le_of_le_nat {N : ℕ} (hN : 8 ≤ N) {a b : ℝ} (hab : a ≤ b) :
    (N : ℝ) ^ (-b) ≤ (N : ℝ) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (neg_le_neg hab)

/-- Elementary bound `ε₂^{1/2} ≤ (ε₁^{1/2} + ε₂)^{1/2}` for `0 ≤ ε₁, ε₂`. -/
theorem rpow_half_le_sum_rpow_half {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    ε₂ ^ (1 / 2 : ℝ) ≤ (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) :=
  Real.rpow_le_rpow hε₂ (le_add_of_nonneg_left (Real.rpow_nonneg hε₁ _)) (by norm_num)

/-- Uniform upper bound `ε₂ ≤ β / (8 b_*)` from `μ₀⁻¹ ≤ N⁻¹` and `8 ≤ N`. -/
theorem eps2_le_beta_div_eight_maxB {M : TwoParamCoeffs} {N k : ℕ}
    {tau p delta lam beta ε₁ ε₂ : ℝ} (hlam : 0 < lam) (hlb : lam ≤ M.maxB) (hbeta : 0 < beta)
    (hε₂ : 0 < ε₂)
    (hmesh : IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂)
      (mu1 lam beta ε₁ ε₂) ε₁) :
    ε₂ ≤ beta / (8 * M.maxB) := by
  have hMmax : 0 < M.maxB := hlam.trans_le hlb
  have hbound := (eps1_and_eps2_le_of_inv_mu0_le hMmax hbeta hmesh.eps1_pos hε₂ hmesh.N_pos
    hmesh.inv_mu0_le_inv_N).2
  have hNinv : (N : ℝ) ^ (-1 : ℤ) ≤ 1 / 8 := by
    rw [zpow_neg_one]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 8) (by exact_mod_cast hmesh.N_ge_eight)).trans_eq
      (by norm_num)
  calc ε₂ ≤ (beta / M.maxB) * (N : ℝ) ^ (-1 : ℤ) := hbound
    _ ≤ (beta / M.maxB) * (1 / 8) := mul_le_mul_of_nonneg_left hNinv (by positivity)
    _ = beta / (8 * M.maxB) := by ring

/-- Absorbs `ε₂` into `(ε₁^{1/2} + ε₂)^{1/2}` via `ε₂ ≤ √K · (ε₁^{1/2} + ε₂)^{1/2}`. -/
theorem eps2_le_sqrt_mul_sum_rpow_half {K ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hK : ε₂ ≤ K) :
    ε₂ ≤ Real.sqrt K * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) := by
  have h1 : ε₂ ^ (1 / 2 : ℝ) ≤ Real.sqrt K := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hK
  have h2 := rpow_half_le_sum_rpow_half hε₁ hε₂
  calc ε₂ = ε₂ ^ (1 / 2 : ℝ) * ε₂ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hε₂]
    _ ≤ Real.sqrt K * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hε₂ _) (Real.sqrt_nonneg _)

end SharedHelpers

/-! ### 2. Theorem 1 (`\label{eq:interpolation-u-uI}`): Interpolation in $L^2$ and Energy Norm -/

section Theorem1

private lemma l2Norm_piMod_sub_le {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2Norm (piMod T k v - v) ≤
      l2Norm (fun q ↦ v q - T.lagrangeInterp k v q) +
        l2Norm (projP T k v) + l2Norm (projTheta T k v) := by
  have hv_c1 : T.IsPiecewiseC1 v := .of_contDiff (contDiff_one_of_succ hk hv)
  have hL_c1 : T.IsPiecewiseC1 (T.lagrangeInterp k v) :=
    (hT.lagrangeInterp_isPiecewiseQk hk v).isPiecewiseC1
  have hP_c1 : T.IsPiecewiseC1 (projP T k v) := projP_isPiecewiseC1 hT hk v
  have hTh_c1 : T.IsPiecewiseC1 (projTheta T k v) := projTheta_isPiecewiseC1 hT hk v
  have hsub : piMod T k v - v =
      ((T.lagrangeInterp k v - v) + (-projP T k v)) + projTheta T k v := by
    ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, piMod_def]; ring
  rw [hsub, l2Norm_def]
  have h1 := l2NormOn_add_le ((hL_c1.sub hv_c1).add hP_c1.neg).integrableOn_sq_unitSquareOpen
    hTh_c1.integrableOn_sq_unitSquareOpen
  have h2 := l2NormOn_add_le (hL_c1.sub hv_c1).integrableOn_sq_unitSquareOpen
    hP_c1.neg.integrableOn_sq_unitSquareOpen
  have hnegP : l2NormOn unitSquareOpen (-projP T k v) = l2Norm (projP T k v) := by
    rw [l2NormOn_neg, l2Norm_def]
  have hcomm : l2NormOn unitSquareOpen (T.lagrangeInterp k v - v) =
      l2Norm (fun q ↦ v q - T.lagrangeInterp k v q) := by
    rw [l2NormOn_sub_comm, l2Norm_def]; rfl
  have hth : l2NormOn unitSquareOpen (projTheta T k v) = l2Norm (projTheta T k v) :=
    (l2Norm_def _).symm
  linarith

private lemma energyNorm_add_nine_le {T : TensorMesh} (hT : T.IsRegular) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ℝ × ℝ → ℝ}
    (h₁ : T.IsPiecewiseC1 f₁) (h₂ : T.IsPiecewiseC1 f₂) (h₃ : T.IsPiecewiseC1 f₃)
    (h₄ : T.IsPiecewiseC1 f₄) (h₅ : T.IsPiecewiseC1 f₅) (h₆ : T.IsPiecewiseC1 f₆)
    (h₇ : T.IsPiecewiseC1 f₇) (h₈ : T.IsPiecewiseC1 f₈) (h₉ : T.IsPiecewiseC1 f₉) :
    energyNorm ε₁ (f₁ + f₂ + f₃ + f₄ + f₅ + f₆ + f₇ + f₈ + f₉) ≤
      energyNorm ε₁ f₁ + energyNorm ε₁ f₂ + energyNorm ε₁ f₃ + energyNorm ε₁ f₄ +
        energyNorm ε₁ f₅ + energyNorm ε₁ f₆ + energyNorm ε₁ f₇ + energyNorm ε₁ f₈ +
        energyNorm ε₁ f₉ := by
  have t8 := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁
    (((((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆).add h₇).add h₈) h₉
  have t7 := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁
    ((((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆).add h₇) h₈
  have t6 := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁
    (((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆) h₇
  have t5 := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁
    ((((h₁.add h₂).add h₃).add h₄).add h₅) h₆
  have t4 := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁ (((h₁.add h₂).add h₃).add h₄) h₅
  have t3 := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁ ((h₁.add h₂).add h₃) h₄
  have t2 := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁ (h₁.add h₂) h₃
  have t1 := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁ h₁ h₂
  linarith

private lemma proj_rates_le_inv_rpow {N k : ℕ} {tau ε₁ : ℝ}
    (hN : 8 ≤ N) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hε₁ : 0 < ε₁) (hs : Real.sqrt ε₁ ≤ 3 / 4) :
    (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
      ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) ≤ (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
  have hN0 := Real.rpow_nonneg (Nat.cast_nonneg N) (-tau)
  have hε1_le1 : ε₁ ≤ 1 := by
    nlinarith [Real.mul_self_sqrt hε₁.le, Real.sqrt_nonneg ε₁]
  have hε14 : ε₁ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε₁.le hε1_le1 (by norm_num)
  have h1 : (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
    rw [show -tau - (1 / 2 : ℝ) = -(tau + 1 / 2) by ring]
    exact rpow_neg_le_of_le_nat hN (by linarith)
  exact ⟨h1, (mul_le_of_le_one_left hN0 hε14).trans (rpow_neg_le_of_le_nat hN htau)⟩

/-- **Theorem 1** (`arXiv:2011.12718v1`, `\label{eq:interpolation-u-uI}`, lines 1741–1755):
for `τ ≥ k + 1` on the Bakhvalov-type mesh `\mathcal{T}` and any decomposition `d` satisfying
Assumption 1 derivative bounds, there exists `C > 0` independent of `N, ε₁, ε₂, d, u` such that:
1. `∑_{i ∈ {11, 32, 33}} ‖πᵢ Eᵢ - Eᵢ‖_{L²} ≤ C N^{-(k+1)}`, and
2. `‖u - u^I‖_E + ‖u - Π u‖_E ≤ C ((ε₁^{1/2} + ε₂)^{1/2} N^{-k} + N^{-(k+1)})`. -/
theorem theorem1_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hp1 : p < 1)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {d : NineTermDecomp} {u : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.DecomposesOnClosed u →
      d.SmoothComponents k →
      d.HasComponentBounds k p (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      (l2Norm (piMod T k d.E11 - d.E11) + l2Norm (piMod T k d.E32 - d.E32) +
          l2Norm (piMod T k d.E33 - d.E33) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ∧
        (energyNorm ε₁ (u - T.lagrangeInterp k u) + energyNorm ε₁ (u - zhangLvInterp T k d) ≤
          C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) := by
  obtain ⟨C6, hC6, hL6⟩ := lemma6_layer_l2_interp_error k tau p delta bStar lam beta C_u hk htau
    hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨Cp, hCp, hPr⟩ := lemma7_8_proj_bounds k tau p delta bStar lam beta C_u hk htau hp0 hp1
    hdelta hlam hlb hbeta hCu
  obtain ⟨CS, hCS, hES⟩ :=
    exists_regular_energy_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
  obtain ⟨C7, hC7, hL7⟩ := lemma7_boundary_layer_energy k tau p delta bStar lam beta C_u hk htau hp0
    hdelta hlam hlb hbeta hCu
  obtain ⟨C8, hC8, hL8⟩ := lemma8_corner_layer_energy k tau p delta bStar lam beta C_u hk htau hp0
    hdelta hlam hlb hbeta hCu
  let C_l2 : ℝ := 3 * C6 + 6 * Cp
  let C_I : ℝ := CS + 4 * C7 + 4 * C8
  let C_tot : ℝ := max C_l2 (2 * C_I + 6 * Cp) + 1
  refine ⟨C_tot, by positivity, fun {N ε₁ ε₂ d u} hε₂ hmesh hd hsm hbd ↦ ?_⟩
  let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
  have hT : T.IsRegular := isRegular_bakhvalovMesh hmesh
  have hε₁ := hmesh.eps1_pos
  have hN8 := hmesh.N_ge_eight
  rcases hsm with ⟨hsS, hs10, hs11, hs20, hs21, hs31, hs32, hs33, hs34⟩
  have hbd' := hbd
  rw [NineTermDecomp.hasComponentBounds_iff] at hbd'
  rcases hbd' with ⟨hbS, _, _, _, _, _, _, _, _⟩
  have h6 := hL6 hε₂ hmesh ⟨hsS, hs10, hs11, hs20, hs21, hs31, hs32, hs33, hs34⟩ hbd
  have hP := hPr hε₂ hmesh ⟨hsS, hs10, hs11, hs20, hs21, hs31, hs32, hs33, hs34⟩ hbd
  have hS := hES hε₂.le hmesh hsS hbS
  have h7 := hL7 hε₂ hmesh ⟨hsS, hs10, hs11, hs20, hs21, hs31, hs32, hs33, hs34⟩ hbd
  have h8 := hL8 hε₂ hmesh ⟨hsS, hs10, hs11, hs20, hs21, hs31, hs32, hs33, hs34⟩ hbd
  let R := (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))
  let W := (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) + R
  have hR_nn : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hW_nn : 0 ≤ W := by dsimp only [W, R]; positivity
  have hl2_sum : l2Norm (piMod T k d.E11 - d.E11) + l2Norm (piMod T k d.E32 - d.E32) +
      l2Norm (piMod T k d.E33 - d.E33) ≤ C_l2 * R := by
    have h11 := l2Norm_piMod_sub_le hT hk hs11
    have h32 := l2Norm_piMod_sub_le hT hk hs32
    have h33 := l2Norm_piMod_sub_le hT hk hs33
    dsimp only [C_l2, R]
    linarith [h6.2.1, h6.2.2.2.2.2.1, h6.2.2.2.2.2.2.1, hP.2.1, hP.2.2.1, hP.2.2.2.1,
      hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2]
  have hc1 : ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v →
      T.IsPiecewiseC1 (fun q ↦ v q - T.lagrangeInterp k v q) := fun hv ↦
    (TensorMesh.IsPiecewiseC1.of_contDiff (contDiff_one_of_succ hk hv)).sub
      (hT.lagrangeInterp_isPiecewiseQk hk _).isPiecewiseC1
  have huI_eq : energyNorm ε₁ (u - T.lagrangeInterp k u) =
      energyNorm ε₁ ((fun q ↦ d.S q - T.lagrangeInterp k d.S q) +
        (fun q ↦ d.E10 q - T.lagrangeInterp k d.E10 q) +
        (fun q ↦ d.E11 q - T.lagrangeInterp k d.E11 q) +
        (fun q ↦ d.E20 q - T.lagrangeInterp k d.E20 q) +
        (fun q ↦ d.E21 q - T.lagrangeInterp k d.E21 q) +
        (fun q ↦ d.E31 q - T.lagrangeInterp k d.E31 q) +
        (fun q ↦ d.E32 q - T.lagrangeInterp k d.E32 q) +
        (fun q ↦ d.E33 q - T.lagrangeInterp k d.E33 q) +
        (fun q ↦ d.E34 q - T.lagrangeInterp k d.E34 q)) :=
    energyNorm_congr_unitSquareClosed ε₁ (lagrangeInterp_sub_eqOn_closed hT k hd)
  have huI_le : energyNorm ε₁ (u - T.lagrangeInterp k u) ≤ C_I * W := by
    rw [huI_eq]
    have htri := energyNorm_add_nine_le hT hε₁.le (hc1 hsS) (hc1 hs10) (hc1 hs11) (hc1 hs20)
      (hc1 hs21) (hc1 hs31) (hc1 hs32) (hc1 hs33) (hc1 hs34)
    have hR_le : R ≤ W := le_add_of_nonneg_left (by positivity)
    have hC8_0 : 0 ≤ C8 := hC8.le
    dsimp only [C_I, W, R]
    linarith [hS, h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1,
      h8.1.trans (mul_le_mul_of_nonneg_left hR_le hC8_0),
      h8.2.1.trans (mul_le_mul_of_nonneg_left hR_le hC8_0),
      h8.2.2.1.trans (mul_le_mul_of_nonneg_left hR_le hC8_0),
      h8.2.2.2.1.trans (mul_le_mul_of_nonneg_left hR_le hC8_0)]
  have huPi_le : energyNorm ε₁ (u - zhangLvInterp T k d) ≤ (C_I + 6 * Cp) * W := by
    let eTot := (fun q ↦ d.S q - T.lagrangeInterp k d.S q) +
        (fun q ↦ d.E10 q - T.lagrangeInterp k d.E10 q) +
        (fun q ↦ d.E11 q - T.lagrangeInterp k d.E11 q) +
        (fun q ↦ d.E20 q - T.lagrangeInterp k d.E20 q) +
        (fun q ↦ d.E21 q - T.lagrangeInterp k d.E21 q) +
        (fun q ↦ d.E31 q - T.lagrangeInterp k d.E31 q) +
        (fun q ↦ d.E32 q - T.lagrangeInterp k d.E32 q) +
        (fun q ↦ d.E33 q - T.lagrangeInterp k d.E33 q) +
        (fun q ↦ d.E34 q - T.lagrangeInterp k d.E34 q)
    have heTot_c1 : T.IsPiecewiseC1 eTot :=
      ((((((((hc1 hsS).add (hc1 hs10)).add (hc1 hs11)).add (hc1 hs20)).add
        (hc1 hs21)).add (hc1 hs31)).add (hc1 hs32)).add (hc1 hs33)).add (hc1 hs34)
    have hP11_c1 := projP_isPiecewiseC1 hT hk d.E11
    have hP32_c1 := projP_isPiecewiseC1 hT hk d.E32
    have hP33_c1 := projP_isPiecewiseC1 hT hk d.E33
    have hT11_c1 := projTheta_isPiecewiseC1 hT hk d.E11
    have hT32_c1 := projTheta_isPiecewiseC1 hT hk d.E32
    have hT33_c1 := projTheta_isPiecewiseC1 hT hk d.E33
    have hEq_pi : Set.EqOn (u - zhangLvInterp T k d)
        (eTot + ((projP T k d.E11 - projTheta T k d.E11) +
          (projP T k d.E32 - projTheta T k d.E32) +
          (projP T k d.E33 - projTheta T k d.E33))) unitSquareClosed := fun p hp ↦ by
      have h1 := lagrangeInterp_sub_eqOn_closed hT k hd hp
      have hz := zhangLvInterp_eq_lagrangeInterp_sub hT k hd p
      simp only [Pi.sub_apply, Pi.add_apply, eTot] at h1 ⊢; linarith
    have htri := (energyNorm_congr_unitSquareClosed ε₁ hEq_pi).trans_le
      (TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁.le heTot_c1
        (((hP11_c1.sub hT11_c1).add (hP32_c1.sub hT32_c1)).add (hP33_c1.sub hT33_c1)))
    have hdiff_c1 : ∀ v : ℝ × ℝ → ℝ, energyNorm ε₁ (projP T k v - projTheta T k v) ≤
        energyNorm ε₁ (projP T k v) + energyNorm ε₁ (projTheta T k v) := fun v ↦ by
      rw [sub_eq_add_neg]
      have h2 := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁.le
        (projP_isPiecewiseC1 hT hk v) (projTheta_isPiecewiseC1 hT hk v).neg
      simpa only [energyNorm_def, energyNormOn_neg] using h2
    have h3_le := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁.le
      ((hP11_c1.sub hT11_c1).add (hP32_c1.sub hT32_c1)) (hP33_c1.sub hT33_c1)
    have h2_le := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁.le
      (hP11_c1.sub hT11_c1) (hP32_c1.sub hT32_c1)
    rcases proj_rates_le_inv_rpow hN8 htau hε₁ hmesh.sqrt_eps1_le with ⟨hPr_p, hPr_t⟩
    have hCp0 : 0 ≤ Cp := hCp.le
    have hR_le : R ≤ W := le_add_of_nonneg_left (by positivity)
    have hP11 : energyNorm ε₁ (projP T k d.E11) ≤ Cp * W :=
      hP.1.1.trans ((mul_le_mul_of_nonneg_left hPr_p hCp0).trans
        (mul_le_mul_of_nonneg_left hR_le hCp0))
    have hP32 : energyNorm ε₁ (projP T k d.E32) ≤ Cp * W :=
      hP.1.2.1.trans ((mul_le_mul_of_nonneg_left hPr_p hCp0).trans
        (mul_le_mul_of_nonneg_left hR_le hCp0))
    have hP33 : energyNorm ε₁ (projP T k d.E33) ≤ Cp * W :=
      hP.1.2.2.1.trans ((mul_le_mul_of_nonneg_left hPr_p hCp0).trans
        (mul_le_mul_of_nonneg_left hR_le hCp0))
    have hT11 : energyNorm ε₁ (projTheta T k d.E11) ≤ Cp * W :=
      hP.1.2.2.2.1.trans (((mul_assoc Cp _ _).le.trans
        (mul_le_mul_of_nonneg_left hPr_t hCp0)).trans (mul_le_mul_of_nonneg_left hR_le hCp0))
    have hT32 : energyNorm ε₁ (projTheta T k d.E32) ≤ Cp * W :=
      hP.1.2.2.2.2.1.trans (((mul_assoc Cp _ _).le.trans
        (mul_le_mul_of_nonneg_left hPr_t hCp0)).trans (mul_le_mul_of_nonneg_left hR_le hCp0))
    have hT33 : energyNorm ε₁ (projTheta T k d.E33) ≤ Cp * W :=
      hP.1.2.2.2.2.2.trans (((mul_assoc Cp _ _).le.trans
        (mul_le_mul_of_nonneg_left hPr_t hCp0)).trans (mul_le_mul_of_nonneg_left hR_le hCp0))
    rw [← huI_eq] at htri
    calc energyNorm ε₁ (u - zhangLvInterp T k d)
        ≤ energyNorm ε₁ (u - T.lagrangeInterp k u) +
            (energyNorm ε₁ (projP T k d.E11 - projTheta T k d.E11) +
             energyNorm ε₁ (projP T k d.E32 - projTheta T k d.E32) +
             energyNorm ε₁ (projP T k d.E33 - projTheta T k d.E33)) := by
          linarith [htri, h3_le, h2_le]
      _ ≤ C_I * W + ((energyNorm ε₁ (projP T k d.E11) + energyNorm ε₁ (projTheta T k d.E11)) +
            (energyNorm ε₁ (projP T k d.E32) + energyNorm ε₁ (projTheta T k d.E32)) +
            (energyNorm ε₁ (projP T k d.E33) + energyNorm ε₁ (projTheta T k d.E33))) := by
          gcongr
          exacts [hdiff_c1 d.E11, hdiff_c1 d.E32, hdiff_c1 d.E33]
      _ ≤ C_I * W + ((Cp * W + Cp * W) + (Cp * W + Cp * W) + (Cp * W + Cp * W)) := by gcongr
      _ = (C_I + 6 * Cp) * W := by ring
  have h1 : C_l2 ≤ C_tot := le_trans (le_max_left _ _) (by linarith)
  have h2 : 2 * C_I + 6 * Cp ≤ C_tot := le_trans (le_max_right _ _) (by linarith)
  refine ⟨hl2_sum.trans (mul_le_mul_of_nonneg_right h1 hR_nn), ?_⟩
  exact (add_le_add huI_le huPi_le).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h2 hW_nn))

end Theorem1

end Papers.arxiv_2011_12718
end
