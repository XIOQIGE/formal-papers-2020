module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.RightLayerChi

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Erratum 3 Counterexample for Lemma 10 (`arXiv:2011.12718v1`, §5)

Constructs a genuine classical-solution family on the Section 6 benchmark coefficients
`exampleCoeffs` (`k = 1`, `τ = 2`, `p = 1/2`, `k₀ = 1/4`, `δ = 1/4`, `λ = β = γ = 1`, `C_u = 2`,
`N = 8 * 2 ^ K`) demonstrating that the stronger bound
`|IV| ≤ C (ε₂ N⁻¹ + ε₂^(1/2) N⁻²) ‖χ‖_E` printed in Lemma 10 (`V6-11-20.tex`,
`\label{eq:convection item-IV}`, line 1812) fails for every constant `C : ℝ`.

## Main declarations
- `Papers.«arxiv-2011.12718».counterexample_lemma10_printed_bound`: genuine classical BVP
  counterexample satisfying every hypothesis of the paper (`InExampleParamRange`, coercivity,
  `IsAssumption1Regime`, `IsBakhvalovMeshParams`, `IsClassicalSolution`, `IsZeroAtCorners`,
  `IsAssumption1`, `IsExpRightBounded`, and `MemFiniteElementSpace`), yet violating the printed
  `N^{-(k+1)}` Lemma 10 bound for any constant `C`.

## Source correspondence
- `V6-11-20.tex`: §5, Lemma 10 (`\label{eq:convection item-IV}`,
  line 1812 vs proof line 2040).

## Formalization notes
- **Note 3**: Lemma 10's statement on line 1812 prints `N^{-(k+1)}` instead of `N^{-(k+1/2)}`
  (contrast proof line 2039 and the repaired theorem `lemma10_convection_e11` in
  `ConvectionError.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### 1. Cellwise Decomposition and Lower/Upper Convective Estimates -/

section CounterexampleProof

private lemma lagrangeInterp_add_apply (T : TensorMesh) (k : ℕ) (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    T.lagrangeInterp k (fun q ↦ f q + g q) p =
      T.lagrangeInterp k f p + T.lagrangeInterp k g p := by
  simp only [TensorMesh.lagrangeInterp_def, add_mul, Finset.sum_add_distrib]

private lemma integral_bumpQ0_affine {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, bumpQ0 ((x - a) / (b - a)) = (b - a) * (1 / 140) := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalIntegral.integral_comp_sub_right (fun t ↦ bumpQ0 (t / (b - a))) a, sub_self,
    intervalIntegral.integral_comp_div bumpQ0 hne, zero_div, div_self hne, smul_eq_mul,
    integral_bumpQ0]

private lemma sum_Ico_one_two_pow_le (K : ℕ) :
    ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), (r : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) ^ 2 := by
  have hle : ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), (r : ℝ) ≤
      ∑ _ ∈ Finset.Ico (1 : ℕ) (2 ^ K), ((2 ^ K : ℕ) : ℝ) :=
    Finset.sum_le_sum fun r hr ↦ by exact_mod_cast (Finset.mem_Ico.mp hr).2.le
  refine hle.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 ^ K) 1) (by positivity)

private lemma supNormUnit1D_exampleCoeffs_b_le : supNormUnit1D exampleCoeffs.b ≤ 2 := by
  refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [exampleCoeffs_b, exampleB_apply]
  rw [abs_of_nonneg (by linarith [hx.2])]
  linarith [hx.1]

private lemma e11Bump_zero_at_nodes {T : TensorMesh} (hT : T.IsRegular) {N : ℕ}
    (hTN : T.N = N) (μ₁ ε₁ : ℝ) {i j : ℕ} (hi : i ≤ T.N) (_hj : j ≤ T.N) :
    e11Bump T N μ₁ ε₁ (T.x i, T.y j) = 0 := by
  rw [e11Bump_def, xBump_eq_zero_at_node hT (by rw [hTN]) μ₁ hi, zero_mul]

private lemma piMod_e11_sub_eq_on_right_rect {T : TensorMesh} (hT : T.IsRegular) {N : ℕ}
    (hTN : T.N = N) (hN8 : 8 ≤ N) (μ₁ ε₁ ε₂ : ℝ) {m n : ℕ}
    (hm_lo : 3 * N / 4 + 2 ≤ m) (hm_hi : m < N) (hn : n < N) {q : ℝ × ℝ}
    (hq : q ∈ T.rect m n) :
    piMod T 1 (bumpDecomp T N μ₁ ε₁ ε₂).E11 q - (bumpDecomp T N μ₁ ε₁ ε₂).E11 q =
      (T.lagrangeInterp 1 (e11Ex ε₁ ε₂) q - e11Ex ε₁ ε₂ q) - e11Bump T N μ₁ ε₁ q := by
  have hm' : m < T.N := hTN ▸ hm_hi
  have hn' : n < T.N := hTN ▸ hn
  have hq_cl : q ∈ unitSquareClosed := hT.rect_subset_unitSquareClosed hm' hn' hq
  have hq1_ge : T.x (3 * T.N / 4 + 2) ≤ q.1 := by
    rw [T.rect_def, Set.mem_prod, Set.mem_Icc] at hq
    exact (hT.x_le_x (by rw [hTN]; exact hm_lo) hm'.le).trans hq.1.1
  have hpi := (piMod_eq_lagrangeInterp_of_ge_right hT (by omega : 8 ≤ T.N) le_rfl
    (bumpDecomp T N μ₁ ε₁ ε₂).E11 hq_cl hq1_ge).2.2
  have hpi_b := (piMod_eq_lagrangeInterp_of_ge_right hT (by omega : 8 ≤ T.N) le_rfl
    (e11Bump T N μ₁ ε₁) hq_cl hq1_ge).2.2
  have hb_zero : piMod T 1 (e11Bump T N μ₁ ε₁) q = 0 :=
    piMod_eq_zero_of_eq_zero_nodes (by omega : 4 ≤ T.N)
      (fun i hi j hj ↦ e11Bump_zero_at_nodes hT hTN μ₁ ε₁ hi hj) q
  have hlag_b : T.lagrangeInterp 1 (e11Bump T N μ₁ ε₁) q = 0 := by linarith
  have hE11_fun : (bumpDecomp T N μ₁ ε₁ ε₂).E11 =
      fun p ↦ e11Ex ε₁ ε₂ p + e11Bump T N μ₁ ε₁ p := by
    ext p; exact bumpDecomp_E11 T N μ₁ ε₁ ε₂ p
  rw [hpi, hE11_fun, lagrangeInterp_add_apply, hlag_b, add_zero]
  ring

private lemma errT_regular_and_N {K : ℕ} (hK : 4 ≤ K) :
    let N := errN K
    let ε₁ := errEps1 K
    let ε₂ := errEps2 K
    let μ₁ := mu1 1 1 ε₁ ε₂
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    T = bakhvalovMesh N 2 (1 / 2) (1 / 4) (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) μ₁ ε₁ ∧
      T.IsRegular ∧ T.N = N := by
  intro N ε₁ ε₂ μ₁ T
  have hT_eq : T = bakhvalovMesh N 2 (1 / 2) (1 / 4)
      (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) μ₁ ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def exampleCoeffs N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  have hmesh := (errParams_ok hK).2.2.2.1
  exact ⟨hT_eq, hT_eq ▸ isRegular_bakhvalovMesh hmesh, by rw [hT_eq, bakhvalovMesh_N]⟩

private lemma bump_odd_cell_integral_zero {K : ℕ} (hK : 4 ≤ K) {r : ℕ}
    (hr : r ∈ Finset.Ico (1 : ℕ) (2 ^ K)) {n : ℕ} :
    let N := errN K; let ε₁ := errEps1 K; let ε₂ := errEps2 K
    let μ₁ := mu1 1 1 ε₁ ε₂
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    let j := 3 * N / 8 + r
    ∫ q in T.rect (2 * j + 1) n,
      e11Bump T N μ₁ ε₁ q * exampleCoeffs.b q.1 * partialDerivX (chiTest T N) q = 0 := by
  intro N ε₁ ε₂ μ₁ T j
  rcases errT_regular_and_N hK with ⟨_, hT, hTN⟩
  have hr' := Finset.mem_Ico.mp hr
  have h2j1 : 2 * j + 1 < N := by dsimp [j, N]; rw [errN_def]; omega
  rw [setIntegral_congr_set (T.rect_ae_eq_openRect (2 * j + 1) n)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
  rw [T.openRect_def, Set.mem_prod, Set.mem_Ioo] at hq
  have hx_not : ∀ j' ∈ Finset.Ico (3 * N / 8 + 1) (N / 2),
      ¬ (T.x (2 * j') < q.1 ∧ q.1 < T.x (2 * j' + 1)) := fun j' hj' ⟨ha, hb⟩ ↦ by
    have hj'_m := Finset.mem_Ico.mp hj'
    rcases le_or_gt j' j with hle | hgt
    · have hle_x : T.x (2 * j' + 1) ≤ T.x (2 * j + 1) :=
        hT.x_le_x (by omega) (by rw [hTN]; exact h2j1.le)
      linarith
    · have hle_x : T.x (2 * j + 1 + 1) ≤ T.x (2 * j') :=
        hT.x_le_x (by omega) (by rw [hTN]; omega)
      linarith
  rw [e11Bump_def, xBump_eq_zero_of_not_in_cell hT (by rw [hTN]) μ₁ hx_not, zero_mul, zero_mul,
    zero_mul]

private lemma bump_even_cell_integral_nonneg {K : ℕ} (hK : 4 ≤ K) {r : ℕ}
    (hr : r ∈ Finset.Ico (1 : ℕ) (2 ^ K)) {n : ℕ} (hn : n < errN K) :
    let N := errN K; let ε₁ := errEps1 K; let ε₂ := errEps2 K
    let μ₁ := mu1 1 1 ε₁ ε₂
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    let j := 3 * N / 8 + r
    0 ≤ ∫ q in T.rect (2 * j) n,
      e11Bump T N μ₁ ε₁ q * exampleCoeffs.b q.1 * partialDerivX (chiTest T N) q := by
  intro N ε₁ ε₂ μ₁ T j
  rcases errT_regular_and_N hK with ⟨_, hT, hTN⟩
  have hN128 : 128 ≤ N := errN_ge hK
  have hN2 : 2 ∣ N := ⟨4 * 2 ^ K, by dsimp [N]; rw [errN_def]; ring⟩
  have hr' := Finset.mem_Ico.mp hr
  have hj : j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2) := Finset.mem_Ico.mpr
    ⟨by omega, by dsimp [j, N]; rw [errN_def]; omega⟩
  have h2j : 2 * j < N := by dsimp [j, N]; rw [errN_def]; omega
  rw [setIntegral_congr_set (T.rect_ae_eq_openRect (2 * j) n)]
  refine setIntegral_nonneg
    (by rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _)
    fun q hq ↦ ?_
  have hq_cl : q ∈ unitSquareClosed :=
    hT.rect_subset_unitSquareClosed (by rw [hTN]; exact h2j) (by rw [hTN]; exact hn)
    (by rw [T.openRect_eq_openRectSet] at hq; rw [T.rect_eq_rectSet]
        exact ⟨Set.Ioo_subset_Icc_self hq.1, Set.Ioo_subset_Icc_self hq.2⟩)
  have hxb_nn : 0 ≤ xBump T N μ₁ q.1 := by
    rw [xBump_def]
    exact Finset.sum_nonneg fun j' _ ↦ mul_nonneg (bumpCoeff_nonneg T μ₁ j') (bumpQ0_nonneg _)
  have hys_nn : 0 ≤ exampleYS ε₁ q.2 := by rw [exampleYS_apply]; positivity
  have hb_nn : 0 ≤ exampleCoeffs.b q.1 := by
    simp only [exampleCoeffs_b, exampleB_apply]; linarith [(mem_unitSquareClosed_iff.mp hq_cl).2.1]
  have hdx_nn : 0 ≤ partialDerivX (chiTest T N) q :=
    (chiTest_derivX_even_bounds hT hTN (by omega) hN2 hj hn hq).1.1
  rw [e11Bump_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg hxb_nn hys_nn) hb_nn) hdx_nn

private lemma bump_even_cell_integral_ge {K : ℕ} (hK : 4 ≤ K) {r : ℕ}
    (hr : r ∈ Finset.Ico (1 : ℕ) (2 ^ K)) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n + 1 < errN K) :
    let N := errN K; let ε₁ := errEps1 K; let ε₂ := errEps2 K
    let μ₁ := mu1 1 1 ε₁ ε₂
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    let j := 3 * N / 8 + r
    (1 / 140 : ℝ) * bumpCoeff T μ₁ j * T.hx (2 * j) * T.hy n ≤
      ∫ q in T.rect (2 * j) n,
        e11Bump T N μ₁ ε₁ q * exampleCoeffs.b q.1 * partialDerivX (chiTest T N) q := by
  intro N ε₁ ε₂ μ₁ T j
  rcases errT_regular_and_N hK with ⟨_, hT, hTN⟩
  have hN128 : 128 ≤ N := errN_ge hK
  have hN2 : 2 ∣ N := ⟨4 * 2 ^ K, by dsimp [N]; rw [errN_def]; ring⟩
  have hr' := Finset.mem_Ico.mp hr
  have hj : j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2) := Finset.mem_Ico.mpr
    ⟨by omega, by dsimp [j, N]; rw [errN_def]; omega⟩
  have h2j : 2 * j < N := by dsimp [j, N]; rw [errN_def]; omega
  have hn : n < N := by omega
  let g : ℝ × ℝ → ℝ := fun q ↦ bumpCoeff T μ₁ j * bumpQ0 ((q.1 - T.x (2 * j)) / T.hx (2 * j))
  have hg_cont : Continuous g :=
    continuous_const.mul (contDiff_bumpQ0.continuous.comp
      ((continuous_fst.sub continuous_const).div_const _))
  have hg_int_rect : IntegrableOn g (T.rect (2 * j) n) :=
    hg_cont.continuousOn.integrableOn_compact (T.isCompact_rect (2 * j) n)
  have hopen_sub : T.openRect (2 * j) n ⊆ T.rect (2 * j) n := by
    rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
    exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hg_int_open : IntegrableOn g (T.openRect (2 * j) n) := hg_int_rect.mono_set hopen_sub
  have he11b_cont : Continuous (e11Bump T N μ₁ ε₁) :=
    ((contDiff_xBump T N μ₁).continuous.comp continuous_fst).mul continuous_const
  have hχ_c1 := (chiTest_memFiniteElementSpace hT hTN (by omega)).isPiecewiseC1
  have hrhs_int_open : IntegrableOn
      (fun q ↦ e11Bump T N μ₁ ε₁ q * exampleCoeffs.b q.1 * partialDerivX (chiTest T N) q)
      (T.openRect (2 * j) n) :=
    (integrableOn_conv_cell hT continuous_exampleB.continuousOn he11b_cont.continuousOn hχ_c1
      (by rw [hTN]; exact h2j) (by rw [hTN]; exact hn)).mono_set hopen_sub
  have hmono : ∀ q ∈ T.openRect (2 * j) n,
      g q ≤ e11Bump T N μ₁ ε₁ q * exampleCoeffs.b q.1 * partialDerivX (chiTest T N) q := by
    intro q hq
    have hq_open := hq
    rw [T.openRect_def, Set.mem_prod, Set.mem_Ioo] at hq
    have hxb_eq : xBump T N μ₁ q.1 = g q := by
      rw [xBump_def]
      refine Finset.sum_eq_single j (fun j' hj' hne ↦ ?_) (fun h ↦ absurd hj h)
      have hj'_m := Finset.mem_Ico.mp hj'
      have h2j'_lt : 2 * j' < T.N := by rw [hTN]; omega
      have hhx_pos : 0 < T.hx (2 * j') := hT.hx_pos h2j'_lt
      have hnot : ¬ (0 < (q.1 - T.x (2 * j')) / T.hx (2 * j') ∧
          (q.1 - T.x (2 * j')) / T.hx (2 * j') < 1) := by
        rintro ⟨h0, h1⟩
        rw [lt_div_iff₀ hhx_pos, zero_mul, sub_pos] at h0
        rw [div_lt_one hhx_pos, sub_lt_iff_lt_add] at h1
        have : T.x (2 * j') + T.hx (2 * j') = T.x (2 * j' + 1) := by
          linarith [TensorMesh.hx_def T (2 * j')]
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hle : T.x (2 * j' + 1) ≤ T.x (2 * j) := hT.x_le_x (by omega) (by rw [hTN]; omega)
          linarith
        · have hle : T.x (2 * j + 1) ≤ T.x (2 * j') := hT.x_le_x (by omega) (by rw [hTN]; omega)
          linarith
      rw [bumpQ0_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
    have hg_nn : 0 ≤ g q := mul_nonneg (bumpCoeff_nonneg T μ₁ j) (bumpQ0_nonneg _)
    have hys_ge : 1 ≤ exampleYS ε₁ q.2 := by
      rw [exampleYS_apply]; linarith [Real.exp_pos (-1 / Real.sqrt ε₁)]
    have hq_cl : q ∈ unitSquareClosed :=
      hT.rect_subset_unitSquareClosed (by rw [hTN]; exact h2j) (by rw [hTN]; exact hn)
        (hopen_sub hq_open)
    have hb_ge : 1 ≤ exampleCoeffs.b q.1 := by
      simp only [exampleCoeffs_b, exampleB_apply]
      linarith [(mem_unitSquareClosed_iff.mp hq_cl).2.1]
    have hdx_eq : partialDerivX (chiTest T N) q = 1 :=
      (chiTest_derivX_even_bounds hT hTN (by omega) hN2 hj hn hq_open).2 hn1 hn2
    rw [e11Bump_def, hxb_eq, hdx_eq, mul_one]
    have hprod : 1 ≤ exampleYS ε₁ q.2 * exampleCoeffs.b q.1 := by nlinarith
    calc g q = g q * 1 := (mul_one _).symm
      _ ≤ g q * (exampleYS ε₁ q.2 * exampleCoeffs.b q.1) :=
          mul_le_mul_of_nonneg_left hprod hg_nn
      _ = g q * exampleYS ε₁ q.2 * exampleCoeffs.b q.1 := by ring
  have hg_eval : ∫ q in T.rect (2 * j) n, g q = (1 / 140 : ℝ) * bumpCoeff T μ₁ j * T.hx (2 * j) *
      T.hy n := by
    rw [T.rect_eq_rectSet] at hg_int_rect ⊢
    rw [setIntegral_rectSet_eq_iterated
      (hT.x_lt_x (lt_add_one (2 * j)) (by rw [hTN]; exact h2j)).le
      (hT.y_lt_y (lt_add_one n) (by rw [hTN]; exact hn)).le hg_int_rect]
    have hinner : ∀ x : ℝ, ∫ y in T.y n..T.y (n + 1), g (x, y) =
        T.hy n * (bumpCoeff T μ₁ j * bumpQ0 ((x - T.x (2 * j)) / T.hx (2 * j))) := fun x ↦ by
      dsimp [g]; rw [intervalIntegral.integral_const, smul_eq_mul, ← TensorMesh.hy_def]
    rw [intervalIntegral.integral_congr fun x _ ↦ hinner x,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      TensorMesh.hx_def,
      integral_bumpQ0_affine (hT.x_lt_x (lt_add_one (2 * j)) (by rw [hTN]; exact h2j)),
      ← TensorMesh.hx_def]
    ring
  rw [setIntegral_congr_set (T.rect_ae_eq_openRect (2 * j) n), ← hg_eval,
    setIntegral_congr_set (T.rect_ae_eq_openRect (2 * j) n)]
  exact setIntegral_mono_on hg_int_open hrhs_int_open
    (by rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _) hmono

private lemma errEx_single_cell_le {K : ℕ} (hK : 4 ≤ K) {r : ℕ}
    (hr : r ∈ Finset.Ico (1 : ℕ) (2 ^ K)) {m n : ℕ} (hm : m < errN K) (hn : n < errN K)
    (hm_ub : m ≤ 2 * (3 * errN K / 8 + r) + 1)
    (hm_hx : (exampleCoeffs.bakhvalovMesh (errN K) 2 (1 / 2) (1 / 4) 1 1
        (errEps1 K) (errEps2 K)).hx m ≤
      (16 / (7 * (r : ℝ))) * (mu1 1 1 (errEps1 K) (errEps2 K))⁻¹)
    (hchi : l2NormOn
      ((exampleCoeffs.bakhvalovMesh (errN K) 2 (1 / 2) (1 / 4) 1 1
        (errEps1 K) (errEps2 K)).rect m n)
      (partialDerivX (chiTest (exampleCoeffs.bakhvalovMesh (errN K) 2 (1 / 2) (1 / 4) 1 1
        (errEps1 K) (errEps2 K)) (errN K))) ≤
      4 * Real.sqrt ((exampleCoeffs.bakhvalovMesh (errN K) 2 (1 / 2) (1 / 4) 1 1
        (errEps1 K) (errEps2 K)).hx m) *
        Real.sqrt ((exampleCoeffs.bakhvalovMesh (errN K) 2 (1 / 2) (1 / 4) 1 1
          (errEps1 K) (errEps2 K)).hy n)) :
    let N := errN K
    let ε₁ := errEps1 K
    let ε₂ := errEps2 K
    let μ₁ := mu1 1 1 ε₁ ε₂
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    |∫ q in T.rect m n,
        (T.lagrangeInterp 1 (e11Ex ε₁ ε₂) q - e11Ex ε₁ ε₂ q) *
          exampleCoeffs.b q.1 * partialDerivX (chiTest T N) q| ≤
      2 * Real.sqrt (apelL2Const 1) * 4 * 160000 * (16 / 7 : ℝ) ^ 3 *
        (r : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 4 * T.hy n := by
  intro N ε₁ ε₂ μ₁ T
  rcases errParams_ok hK with ⟨hR, _, _, hmesh, _, _, _, _, hμ₁_N, hμ₁_8, _, _, _⟩
  have hε₁ := hR.eps1_pos
  have hε₂ := hR.eps2_pos
  have hμ₁ : 0 < μ₁ := hmesh.mu1_pos
  have hN128 : 128 ≤ N := errN_ge hK
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN4 : 4 ∣ N := errN_dvd4 K
  have hN8 : 8 ∣ N := errN_dvd8 K
  rcases errT_regular_and_N hK with ⟨hT_eq, hT, hTN⟩
  have hm' : m < T.N := hTN ▸ hm
  have hn' : n < T.N := hTN ▸ hn
  have hr' := Finset.mem_Ico.mp hr
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsm_ex : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (e11Ex ε₁ ε₂) := by
    rw [e11Ex_eq_exampleDecomp_E11]; exact (smoothComponents_exampleDecomp 1 ε₁ ε₂).2.2.1
  have hw_cont : ContinuousOn (fun q ↦ T.lagrangeInterp 1 (e11Ex ε₁ ε₂) q - e11Ex ε₁ ε₂ q)
      unitSquareClosed :=
    ((hT.lagrangeInterp_isPiecewiseQk le_rfl (e11Ex ε₁ ε₂)).isPiecewiseC1.1).sub
      (hsm_ex.continuous.continuousOn)
  have hχ_c1 := (chiTest_memFiniteElementSpace hT hTN (by omega)).isPiecewiseC1
  have hb_cont : ContinuousOn exampleCoeffs.b (Set.Icc (0 : ℝ) 1) :=
    continuous_exampleB.continuousOn
  have hcs := abs_setIntegral_conv_rect_le hT hb_cont hw_cont hχ_c1 hm' hn'
  have hl2_symm :
      l2NormOn (T.rect m n) (fun q ↦ T.lagrangeInterp 1 (e11Ex ε₁ ε₂) q - e11Ex ε₁ ε₂ q) =
      l2NormOn (T.rect m n) (fun q ↦ e11Ex ε₁ ε₂ q - T.lagrangeInterp 1 (e11Ex ε₁ ε₂) q) := by
    simp only [l2NormOn_def, l2NormSqOn_def]
    congr 1; refine setIntegral_congr_fun (T.measurableSet_rect m n) fun q _ ↦ ?_; ring
  rw [hl2_symm] at hcs
  have hap := l2NormOn_sub_lagrangeInterp_rect_le hT le_rfl hm' hn' hsm_ex
  have h11_zero : l2NormOn (T.rect m n) (iteratedPartialDeriv 1 1 (e11Ex ε₁ ε₂)) = 0 := by
    have hsq11 : l2NormSqOn (T.rect m n) (iteratedPartialDeriv 1 1 (e11Ex ε₁ ε₂)) =
        l2NormSqOn (T.rect m n) 0 :=
      l2NormSqOn_congr (T.measurableSet_rect m n) fun q hq ↦
        (abs_iteratedPartialDeriv_e11Ex_le hε₁ hε₂.le
          (hT.rect_subset_unitSquareClosed hm' hn' hq)).2.1
    rw [l2NormOn_def, hsq11, l2NormSqOn_zero, Real.sqrt_zero]
  have h02_zero : l2NormOn (T.rect m n) (iteratedPartialDeriv 0 2 (e11Ex ε₁ ε₂)) = 0 := by
    have hsq02 : l2NormSqOn (T.rect m n) (iteratedPartialDeriv 0 2 (e11Ex ε₁ ε₂)) =
        l2NormSqOn (T.rect m n) 0 :=
      l2NormSqOn_congr (T.measurableSet_rect m n) fun q hq ↦
        (abs_iteratedPartialDeriv_e11Ex_le hε₁ hε₂.le
          (hT.rect_subset_unitSquareClosed hm' hn' hq)).2.2
    rw [l2NormOn_def, hsq02, l2NormSqOn_zero, Real.sqrt_zero]
  have hsum3 : (∑ s ∈ Finset.range (1 + 2), (T.hx m) ^ (1 + 1 - s) * (T.hy n) ^ s *
        l2NormOn (T.rect m n) (iteratedPartialDeriv (1 + 1 - s) s (e11Ex ε₁ ε₂))) =
      (T.hx m) ^ 2 * l2NormOn (T.rect m n) (iteratedPartialDeriv 2 0 (e11Ex ε₁ ε₂)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, pow_zero, mul_one, show 1 + 1 - 1 = 1 by rfl, Nat.sub_self,
      show 1 + 1 = 2 by rfl, h11_zero, h02_zero, mul_zero, add_zero]
  rw [hsum3] at hap
  have hN_eq : N = 8 * 2 ^ K := errN_def K
  have htop_le : 3 * N / 4 + (2 * r + 2) ≤ N := by rw [hN_eq]; omega
  have htop_ge : 3 * N / 4 ≤ 3 * N / 4 + (2 * r + 2) := by omega
  have hm1_le : m + 1 ≤ 3 * N / 4 + (2 * r + 2) := by
    have : 2 * (3 * N / 8) = 3 * N / 4 := by rcases hN8 with ⟨q, hq⟩; rw [hq]; omega
    omega
  have hexp_top : Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (3 * N / 4 + (2 * r + 2)))) ≤
      (20 * (r : ℝ) * (N : ℝ)⁻¹) ^ 2 := by
    rw [congrFun (congrArg TensorMesh.x hT_eq) _,
      exp_half_right_node_eq hN4 (by omega) hμ₁ hμ₁_8 htop_ge htop_le]
    have hbd := (rightDenom_bounds hμ₁ hN4 (by omega) hμ₁_N hμ₁_8
      (s := 2 * r + 2) (by omega)).2
    have hdn_nn : 0 ≤ rightDenom μ₁ N (3 * N / 4 + (2 * r + 2)) :=
      le_trans (by positivity) (rightDenom_bounds hμ₁ hN4 (by omega) hμ₁_N hμ₁_8
        (s := 2 * r + 2) (by omega)).1
    have h2r2 : 5 * (((2 * r + 2 : ℕ) : ℝ) / (N : ℝ)) ≤ 20 * (r : ℝ) * (N : ℝ)⁻¹ := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr'.1
      have : ((2 * r + 2 : ℕ) : ℝ) ≤ 4 * (r : ℝ) := by push_cast; linarith
      rw [div_eq_mul_inv]; nlinarith [inv_nonneg.mpr hNpos.le]
    exact pow_le_pow_left₀ hdn_nn (hbd.trans h2r2) 2
  have h20_pt : ∀ q ∈ T.rect m n, |iteratedPartialDeriv 2 0 (e11Ex ε₁ ε₂) q| ≤
      160000 * μ₁ ^ 2 * (r : ℝ) ^ 4 * ((N : ℝ)⁻¹) ^ 4 := fun q hq ↦ by
    have hq_cl : q ∈ unitSquareClosed := hT.rect_subset_unitSquareClosed hm' hn' hq
    have hq1_le : q.1 ≤ T.x (3 * N / 4 + (2 * r + 2)) := by
      rw [T.rect_def, Set.mem_prod, Set.mem_Icc] at hq
      exact hq.1.2.trans (hT.x_le_x hm1_le (by rw [hTN]; exact htop_le))
    have hexp_le : Real.exp (-μ₁ * (1 - q.1)) ≤
        Real.exp (-μ₁ * (1 - T.x (3 * N / 4 + (2 * r + 2)))) :=
      Real.exp_le_exp.mpr (by nlinarith [hμ₁.le])
    have hexp_sq : Real.exp (-μ₁ * (1 - T.x (3 * N / 4 + (2 * r + 2)))) =
        (Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (3 * N / 4 + (2 * r + 2))))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexp4 : Real.exp (-μ₁ * (1 - q.1)) ≤ 160000 * (r : ℝ) ^ 4 * ((N : ℝ)⁻¹) ^ 4 := by
      calc Real.exp (-μ₁ * (1 - q.1))
          ≤ (Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (3 * N / 4 + (2 * r + 2))))) ^ 2 :=
            hexp_le.trans_eq hexp_sq
        _ ≤ ((20 * (r : ℝ) * (N : ℝ)⁻¹) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hexp_top 2
        _ = 160000 * (r : ℝ) ^ 4 * ((N : ℝ)⁻¹) ^ 4 := by ring
    have h20 := (abs_iteratedPartialDeriv_e11Ex_le hε₁ hε₂.le hq_cl).1
    calc |iteratedPartialDeriv 2 0 (e11Ex ε₁ ε₂) q|
        ≤ μ₁ ^ 2 * Real.exp (-μ₁ * (1 - q.1)) := h20
      _ ≤ μ₁ ^ 2 * (160000 * (r : ℝ) ^ 4 * ((N : ℝ)⁻¹) ^ 4) :=
          mul_le_mul_of_nonneg_left hexp4 (sq_nonneg μ₁)
      _ = 160000 * μ₁ ^ 2 * (r : ℝ) ^ 4 * ((N : ℝ)⁻¹) ^ 4 := by ring
  have hl2_20 : l2NormOn (T.rect m n) (iteratedPartialDeriv 2 0 (e11Ex ε₁ ε₂)) ≤
      Real.sqrt (T.hx m) * Real.sqrt (T.hy n) *
        (160000 * μ₁ ^ 2 * (r : ℝ) ^ 4 * ((N : ℝ)⁻¹) ^ 4) :=
    l2NormOn_rect_le_of_abs_le hT hm' hn' (by positivity) h20_pt
  have hx_nn : 0 ≤ T.hx m := (hT.hx_pos hm').le
  have hy_nn : 0 ≤ T.hy n := (hT.hy_pos hn').le
  have hap' : l2NormOn (T.rect m n) (fun p ↦ e11Ex ε₁ ε₂ p - T.lagrangeInterp 1 (e11Ex ε₁ ε₂) p) ≤
      Real.sqrt (apelL2Const 1) * (T.hx m) ^ 2 * Real.sqrt (T.hx m) * Real.sqrt (T.hy n) *
        (160000 * μ₁ ^ 2 * (r : ℝ) ^ 4 * ((N : ℝ)⁻¹) ^ 4) := by
    refine hap.trans ?_
    have hm1 := mul_le_mul_of_nonneg_left hl2_20 (sq_nonneg (T.hx m))
    have hm2 := mul_le_mul_of_nonneg_left hm1 (Real.sqrt_nonneg (apelL2Const 1))
    exact hm2.trans_eq (by ring)
  have hprod : l2NormOn (T.rect m n) (fun p ↦ e11Ex ε₁ ε₂ p - T.lagrangeInterp 1 (e11Ex ε₁ ε₂) p) *
        l2NormOn (T.rect m n) (partialDerivX (chiTest T N)) ≤
      Real.sqrt (apelL2Const 1) * 4 * 160000 * (T.hx m) ^ 3 * μ₁ ^ 2 * (r : ℝ) ^ 4 *
        ((N : ℝ)⁻¹) ^ 4 * T.hy n := by
    have hm := mul_le_mul hap' hchi (l2NormOn_nonneg _ _) (by positivity)
    refine hm.trans_eq ?_
    calc (Real.sqrt (apelL2Const 1) * (T.hx m) ^ 2 * Real.sqrt (T.hx m) * Real.sqrt (T.hy n) *
            (160000 * μ₁ ^ 2 * (r : ℝ) ^ 4 * ((N : ℝ)⁻¹) ^ 4)) *
            (4 * Real.sqrt (T.hx m) * Real.sqrt (T.hy n))
        = Real.sqrt (apelL2Const 1) * 4 * 160000 * (T.hx m) ^ 2 *
            (Real.sqrt (T.hx m) * Real.sqrt (T.hx m)) *
            (Real.sqrt (T.hy n) * Real.sqrt (T.hy n)) * μ₁ ^ 2 * (r : ℝ) ^ 4 *
            ((N : ℝ)⁻¹) ^ 4 := by ring
      _ = Real.sqrt (apelL2Const 1) * 4 * 160000 * (T.hx m) ^ 3 * μ₁ ^ 2 * (r : ℝ) ^ 4 *
            ((N : ℝ)⁻¹) ^ 4 * T.hy n := by
          rw [Real.mul_self_sqrt hx_nn, Real.mul_self_sqrt hy_nn]; ring
  have hhx3 : (T.hx m) ^ 3 ≤ ((16 / (7 * (r : ℝ))) * μ₁⁻¹) ^ 3 :=
    pow_le_pow_left₀ hx_nn hm_hx 3
  have hB0 : 0 ≤ supNormUnit1D exampleCoeffs.b :=
    (abs_nonneg _).trans (abs_le_supNormUnit1D hb_cont ⟨le_rfl, zero_le_one⟩)
  calc |∫ q in T.rect m n,
        (T.lagrangeInterp 1 (e11Ex ε₁ ε₂) q - e11Ex ε₁ ε₂ q) *
          exampleCoeffs.b q.1 * partialDerivX (chiTest T N) q|
      ≤ supNormUnit1D exampleCoeffs.b *
          (l2NormOn (T.rect m n) (fun p ↦ e11Ex ε₁ ε₂ p - T.lagrangeInterp 1 (e11Ex ε₁ ε₂) p) *
            l2NormOn (T.rect m n) (partialDerivX (chiTest T N))) := by
        simpa only [mul_assoc] using hcs
    _ ≤ 2 * (Real.sqrt (apelL2Const 1) * 4 * 160000 * (T.hx m) ^ 3 * μ₁ ^ 2 * (r : ℝ) ^ 4 *
          ((N : ℝ)⁻¹) ^ 4 * T.hy n) :=
        mul_le_mul supNormUnit1D_exampleCoeffs_b_le hprod
          (mul_nonneg (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _)) (by norm_num)
    _ ≤ 2 * (Real.sqrt (apelL2Const 1) * 4 * 160000 * ((16 / (7 * (r : ℝ))) * μ₁⁻¹) ^ 3 *
          μ₁ ^ 2 * (r : ℝ) ^ 4 * ((N : ℝ)⁻¹) ^ 4 * T.hy n) := by
        gcongr
    _ = 2 * Real.sqrt (apelL2Const 1) * 4 * 160000 * (16 / 7 : ℝ) ^ 3 *
          (r : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 4 * T.hy n := by
        field_simp [hr_pos.ne', hμ₁.ne']

private lemma errEx_pair_sum_le {K : ℕ} (hK : 4 ≤ K) {r : ℕ}
    (hr : r ∈ Finset.Ico (1 : ℕ) (2 ^ K)) {n : ℕ} (hn : n < errN K) :
    let N := errN K; let ε₁ := errEps1 K; let ε₂ := errEps2 K
    let μ₁ := mu1 1 1 ε₁ ε₂
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    let j := 3 * N / 8 + r
    |∫ q in T.rect (2 * j) n,
        (T.lagrangeInterp 1 (e11Ex ε₁ ε₂) q - e11Ex ε₁ ε₂ q) *
          exampleCoeffs.b q.1 * partialDerivX (chiTest T N) q| +
      |∫ q in T.rect (2 * j + 1) n,
        (T.lagrangeInterp 1 (e11Ex ε₁ ε₂) q - e11Ex ε₁ ε₂ q) *
          exampleCoeffs.b q.1 * partialDerivX (chiTest T N) q| ≤
      2 * (2 * Real.sqrt (apelL2Const 1) * 4 * 160000 * (16 / 7 : ℝ) ^ 3) *
        (r : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 4 * T.hy n := by
  intro N ε₁ ε₂ μ₁ T j
  have hr' := Finset.mem_Ico.mp hr
  have h2j : 2 * j < N := by dsimp [j, N]; rw [errN_def]; omega
  have h2j1 : 2 * j + 1 < N := by dsimp [j, N]; rw [errN_def]; omega
  have hxb := hx_right_cell_bounds hK hr
  have hchi := chiTest_derivX_l2_cell_le hK hr hn
  rcases errT_regular_and_N hK with ⟨_, hT, hTN⟩
  have hchi0 : l2NormOn (T.rect (2 * j) n) (partialDerivX (chiTest T N)) ≤
      4 * Real.sqrt (T.hx (2 * j)) * Real.sqrt (T.hy n) := by
    refine hchi.1.trans ?_
    have hnn : 0 ≤ Real.sqrt (T.hx (2 * j)) * Real.sqrt (T.hy n) := by positivity
    nlinarith
  have h1 := errEx_single_cell_le hK hr h2j hn (by omega) hxb.2.1 hchi0
  have h2 := errEx_single_cell_le hK hr h2j1 hn le_rfl hxb.2.2.2.2.1 hchi.2
  linarith

private lemma err3_global_conv_integral_ge {K : ℕ} (hK : 4 ≤ K) :
    let N := errN K
    let ε₁ := errEps1 K
    let ε₂ := errEps2 K
    let μ₁ := mu1 1 1 ε₁ ε₂
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    let d := bumpDecomp T N μ₁ ε₁ ε₂
    let χ := chiTest T N
    let C_ex : ℝ := (4 * Real.sqrt (apelL2Const 1) * 4 * 160000 * (16 / 7 : ℝ) ^ 3) / 64
    ((1 / 60 : ℝ) * (K : ℝ) - C_ex) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 ≤
      |∫ q in unitSquareOpen,
        (piMod T 1 d.E11 q - d.E11 q) * exampleCoeffs.b q.1 * partialDerivX χ q| := by
  intro N ε₁ ε₂ μ₁ T d χ C_ex
  rcases errParams_ok hK with ⟨hR, _, _, hmesh, _, _, _, _, hμ₁_N, hμ₁_8, _, _, _⟩
  have hε₁ := hR.eps1_pos
  have hε₂ := hR.eps2_pos
  have hμ₁ : 0 < μ₁ := hmesh.mu1_pos
  have hN128 : 128 ≤ N := errN_ge hK
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN4 : 4 ∣ N := errN_dvd4 K
  have hN8 : 8 ∣ N := errN_dvd8 K
  rcases errT_regular_and_N hK with ⟨hT_eq, hT, hTN⟩
  have hχ_c1 := (chiTest_memFiniteElementSpace hT hTN (by omega)).isPiecewiseC1
  have hsm_ex : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (e11Ex ε₁ ε₂) := by
    rw [e11Ex_eq_exampleDecomp_E11]; exact (smoothComponents_exampleDecomp 1 ε₁ ε₂).2.2.1
  have hsm_b : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (e11Bump T N μ₁ ε₁) :=
    ((contDiff_xBump T N μ₁).comp contDiff_fst).mul (contDiff_const.comp contDiff_snd)
  have hE11_cont : ContinuousOn d.E11 unitSquareClosed := by
    have : d.E11 = fun q ↦ e11Ex ε₁ ε₂ q + e11Bump T N μ₁ ε₁ q := by
      ext q; exact bumpDecomp_E11 T N μ₁ ε₁ ε₂ q
    rw [this]; exact (hsm_ex.continuous.add hsm_b.continuous).continuousOn
  have hw_tot : ContinuousOn (fun q ↦ piMod T 1 d.E11 q - d.E11 q) unitSquareClosed :=
    ((piMod_isPiecewiseC1 hT le_rfl d.E11).1).sub hE11_cont
  have hw_ex : ContinuousOn (fun q ↦ T.lagrangeInterp 1 (e11Ex ε₁ ε₂) q - e11Ex ε₁ ε₂ q)
      unitSquareClosed :=
    ((hT.lagrangeInterp_isPiecewiseQk le_rfl (e11Ex ε₁ ε₂)).isPiecewiseC1.1).sub
      hsm_ex.continuous.continuousOn
  have hw_b : ContinuousOn (e11Bump T N μ₁ ε₁) unitSquareClosed := hsm_b.continuous.continuousOn
  let F : ℝ × ℝ → ℝ := fun q ↦
    (piMod T 1 d.E11 q - d.E11 q) * exampleCoeffs.b q.1 * partialDerivX χ q
  let F_ex : ℝ × ℝ → ℝ := fun q ↦
    (T.lagrangeInterp 1 (e11Ex ε₁ ε₂) q - e11Ex ε₁ ε₂ q) * exampleCoeffs.b q.1 * partialDerivX χ q
  let F_bump : ℝ × ℝ → ℝ := fun q ↦
    e11Bump T N μ₁ ε₁ q * exampleCoeffs.b q.1 * partialDerivX χ q
  set S := Finset.Ico (3 * N / 8 + 1) (N / 2)
  have hS_inj : ∀ j ∈ S, 2 * j < N ∧ 2 * j + 1 < N := fun j hj ↦ by
    have := Finset.mem_Ico.mp hj; omega
  have hb_cont : ContinuousOn exampleCoeffs.b (Set.Icc (0 : ℝ) 1) :=
    continuous_exampleB.continuousOn
  have hsum_cells : ∫ q in unitSquareOpen, F q =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ∫ q in T.rect m n, F q := by
    rw [hT.setIntegral_unitSquareOpen_eq_sum (f := F) fun m hm n hn ↦
        integrableOn_conv_cell hT hb_cont hw_tot hχ_c1 hm hn,
      hTN]
  have hzero_nonpair : ∀ m < N, (∀ j ∈ S, m ≠ 2 * j ∧ m ≠ 2 * j + 1) →
      (∑ n ∈ Finset.range N, ∫ q in T.rect m n, F q) = 0 := fun m hm hno ↦ by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [setIntegral_congr_set (T.rect_ae_eq_openRect m n)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
    dsimp [F]
    rw [chiTest_derivX_eq_zero_of_not_pair hT hTN (by omega) hm (Finset.mem_range.mp hn) hno hq,
      mul_zero]
  have hsum_pair : ∫ q in unitSquareOpen, F q =
      ∑ j ∈ S, ∑ n ∈ Finset.range N, ((∫ q in T.rect (2 * j) n, F q) +
        (∫ q in T.rect (2 * j + 1) n, F q)) := by
    let U : Finset ℕ := S.image (fun j ↦ 2 * j) ∪ S.image (fun j ↦ 2 * j + 1)
    have hU_sub : U ⊆ Finset.range N := Finset.union_subset
      (Finset.image_subset_iff.mpr fun j hj ↦ Finset.mem_range.mpr (hS_inj j hj).1)
      (Finset.image_subset_iff.mpr fun j hj ↦ Finset.mem_range.mpr (hS_inj j hj).2)
    rw [hsum_cells, ← Finset.sum_subset hU_sub fun m hm hnot ↦
      hzero_nonpair m (Finset.mem_range.mp hm) fun j hj ↦ ⟨
        fun h ↦ hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)),
        fun h ↦ hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, h.symm⟩))⟩]
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩; omega)]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega),
      Finset.sum_image (fun _ _ _ _ h ↦ by omega), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib.symm
  have hcell_split : ∀ {m n : ℕ} (hm_lo : 3 * N / 4 + 2 ≤ m) (hm_hi : m < N) (hn : n < N),
      ∫ q in T.rect m n, F q =
        (∫ q in T.rect m n, F_ex q) - (∫ q in T.rect m n, F_bump q) := fun {m n} hml hmh hn ↦ by
    have hcongr : Set.EqOn F (fun q ↦ F_ex q - F_bump q) (T.rect m n) := fun q hq ↦ by
      dsimp [F, F_ex, F_bump]
      rw [piMod_e11_sub_eq_on_right_rect hT hTN (by omega) μ₁ ε₁ ε₂ hml hmh hn hq]
      ring
    have hex_i : IntegrableOn F_ex (T.rect m n) :=
      integrableOn_conv_cell hT hb_cont hw_ex hχ_c1 (hTN ▸ hmh) (hTN ▸ hn)
    have hb_i : IntegrableOn F_bump (T.rect m n) :=
      integrableOn_conv_cell hT hb_cont hw_b hχ_c1 (hTN ▸ hmh) (hTN ▸ hn)
    rw [setIntegral_congr_fun (T.measurableSet_rect m n) hcongr, integral_sub hex_i hb_i]
  let I_ex : ℝ := ∑ j ∈ S, ∑ n ∈ Finset.range N,
    ((∫ q in T.rect (2 * j) n, F_ex q) + (∫ q in T.rect (2 * j + 1) n, F_ex q))
  let I_bump : ℝ := ∑ j ∈ S, ∑ n ∈ Finset.range N,
    ((∫ q in T.rect (2 * j) n, F_bump q) + (∫ q in T.rect (2 * j + 1) n, F_bump q))
  have hI_eq : ∫ q in unitSquareOpen, F q = I_ex - I_bump := by
    rw [hsum_pair]
    have hsplit_j : ∀ j ∈ S, ∑ n ∈ Finset.range N, ((∫ q in T.rect (2 * j) n, F q) +
          (∫ q in T.rect (2 * j + 1) n, F q)) =
        (∑ n ∈ Finset.range N, ((∫ q in T.rect (2 * j) n, F_ex q) +
          (∫ q in T.rect (2 * j + 1) n, F_ex q))) -
        (∑ n ∈ Finset.range N, ((∫ q in T.rect (2 * j) n, F_bump q) +
          (∫ q in T.rect (2 * j + 1) n, F_bump q))) := fun j hj ↦ by
      have hj' := Finset.mem_Ico.mp hj
      have h2j_lo : 3 * N / 4 + 2 ≤ 2 * j := by
        rcases hN8 with ⟨q₈, hq₈⟩
        have h38 : 3 * N / 8 = 3 * q₈ := by rw [hq₈]; omega
        have h34 : 3 * N / 4 = 6 * q₈ := by rw [hq₈]; omega
        omega
      have h2j_hi : 2 * j < N := (hS_inj j hj).1
      have h2j1_hi : 2 * j + 1 < N := (hS_inj j hj).2
      have hterm : ∀ n ∈ Finset.range N,
          ((∫ q in T.rect (2 * j) n, F q) + (∫ q in T.rect (2 * j + 1) n, F q)) =
            ((∫ q in T.rect (2 * j) n, F_ex q) + (∫ q in T.rect (2 * j + 1) n, F_ex q)) -
            ((∫ q in T.rect (2 * j) n, F_bump q) +
              (∫ q in T.rect (2 * j + 1) n, F_bump q)) :=
        fun n hn ↦ by
          have hn' := Finset.mem_range.mp hn
          rw [hcell_split h2j_lo h2j_hi hn', hcell_split (by omega) h2j1_hi hn']
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hsplit_j, Finset.sum_sub_distrib]
  have hN_eq : N = 8 * 2 ^ K := errN_def K
  have hbij : ∀ (g : ℕ → ℝ), (∑ j ∈ S, g j) =
      ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), g (3 * N / 8 + r) := fun g ↦ by
    refine Finset.sum_bij (fun j _ ↦ j - 3 * N / 8)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
        by have := (Finset.mem_Ico.mp hj).2; rw [hN_eq] at *; omega⟩)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have := (Finset.mem_Ico.mp hj₁).1; have := (Finset.mem_Ico.mp hj₂).1; omega)
      (fun r hr ↦ ⟨3 * N / 8 + r, Finset.mem_Ico.mpr
        ⟨by have := (Finset.mem_Ico.mp hr).1; omega,
         by have := (Finset.mem_Ico.mp hr).2; rw [hN_eq]; omega⟩, by omega⟩)
      (fun j hj ↦ by
        have := (Finset.mem_Ico.mp hj).1; rw [show 3 * N / 8 + (j - 3 * N / 8) = j by omega])
  have hy_zero_le : T.hy 0 ≤ 1 / 4 := by
    have h1 : 1 ≤ N / 4 := by rw [hN_eq]; omega
    have hle := hT.y_le_y h1 (by rw [hTN]; omega)
    have hy0 : T.y 0 = 0 := hT.2.2.2.2.2.1
    have hyq : T.y (N / 4) = sigmaY 2 (1 / 4) ε₁ := by
      rw [congrFun (congrArg TensorMesh.y hT_eq) _, bakhvalovMesh_y,
        bakhvalovY_quarter hN4 (by omega)]
    rw [TensorMesh.hy_def, zero_add, hy0, sub_zero]
    exact hle.trans (hyq ▸ hmesh.sigmaY_le)
  have hy_last_le : T.hy (N - 1) ≤ 1 / 4 := by
    have hsub := hy_bakhvalovMesh_sub hN4 (by omega) 2 (1 / 2) (1 / 4)
      (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) μ₁ ε₁ (j := 0) (by omega)
    rw [Nat.sub_zero] at hsub
    rw [congrFun (congrArg TensorMesh.hy hT_eq) _, hsub,
      ← congrFun (congrArg TensorMesh.hy hT_eq) _]
    exact hy_zero_le
  have hsum_hy_mid : (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Ico (1 : ℕ) (N - 1), T.hy n := by
    have htot : ∑ n ∈ Finset.range N, T.hy n = 1 := by
      rw [show N = T.N from hTN.symm]; exact hT.sum_hy_eq_one
    have hsub : insert (0 : ℕ) (insert (N - 1) (Finset.Ico (1 : ℕ) (N - 1))) = Finset.range N := by
      ext n; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
    rw [← hsub,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)] at htot
    linarith
  have hI_bump_ge : (1 / 60 : ℝ) * (K : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 ≤ I_bump := by
    have hrew : I_bump = ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), ∑ n ∈ Finset.range N,
        ((∫ q in T.rect (2 * (3 * N / 8 + r)) n, F_bump q) +
          (∫ q in T.rect (2 * (3 * N / 8 + r) + 1) n, F_bump q)) := by
      dsimp [I_bump]; exact hbij _
    rw [hrew]
    have hr_ge : ∀ r ∈ Finset.Ico (1 : ℕ) (2 ^ K),
        (1 / 30 : ℝ) * (r : ℝ)⁻¹ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 ≤
          ∑ n ∈ Finset.range N,
            ((∫ q in T.rect (2 * (3 * N / 8 + r)) n, F_bump q) +
              (∫ q in T.rect (2 * (3 * N / 8 + r) + 1) n, F_bump q)) := fun r hr ↦ by
      have hterm_ge : ∀ n ∈ Finset.range N,
          (if 1 ≤ n ∧ n + 1 < N then
              (1 / 140 : ℝ) * bumpCoeff T μ₁ (3 * N / 8 + r) *
                T.hx (2 * (3 * N / 8 + r)) * T.hy n else 0) ≤
            ((∫ q in T.rect (2 * (3 * N / 8 + r)) n, F_bump q) +
              (∫ q in T.rect (2 * (3 * N / 8 + r) + 1) n, F_bump q)) := fun n hn ↦ by
        have hn' := Finset.mem_range.mp hn
        have hodd0 := bump_odd_cell_integral_zero hK hr (n := n)
        change ∫ q in T.rect (2 * (3 * N / 8 + r) + 1) n, F_bump q = 0 at hodd0
        rw [hodd0, add_zero]
        split_ifs with hmid
        · exact bump_even_cell_integral_ge hK hr hmid.1 hmid.2
        · exact bump_even_cell_integral_nonneg hK hr hn'
      have hmid_sub : Finset.Ico (1 : ℕ) (N - 1) ⊆ Finset.range N := fun n hn ↦ by
        have := Finset.mem_Ico.mp hn; exact Finset.mem_range.mpr (by omega)
      have hsum_ite : ∑ n ∈ Finset.range N,
          (if 1 ≤ n ∧ n + 1 < N then
              (1 / 140 : ℝ) * bumpCoeff T μ₁ (3 * N / 8 + r) *
                T.hx (2 * (3 * N / 8 + r)) * T.hy n else 0) =
          (1 / 140 : ℝ) * bumpCoeff T μ₁ (3 * N / 8 + r) * T.hx (2 * (3 * N / 8 + r)) *
            ∑ n ∈ Finset.Ico (1 : ℕ) (N - 1), T.hy n := by
        rw [← Finset.sum_subset hmid_sub fun n hn hnot ↦ by
            rw [Finset.mem_Ico] at hnot
            exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, by omega⟩ hnot]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have := Finset.mem_Ico.mp hn
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨this.1, by omega⟩)
      have hsum_lo : (1 / 280 : ℝ) * bumpCoeff T μ₁ (3 * N / 8 + r) *
          T.hx (2 * (3 * N / 8 + r)) ≤
          ∑ n ∈ Finset.range N,
            ((∫ q in T.rect (2 * (3 * N / 8 + r)) n, F_bump q) +
              (∫ q in T.rect (2 * (3 * N / 8 + r) + 1) n, F_bump q)) := by
        refine le_trans ?_ (Finset.sum_le_sum hterm_ge)
        rw [hsum_ite]
        have h2j : 2 * (3 * N / 8 + r) < T.N := by
          have := Finset.mem_Ico.mp hr; rw [hTN, hN_eq]; omega
        have hcoeff_nn : 0 ≤ (1 / 140 : ℝ) * bumpCoeff T μ₁ (3 * N / 8 + r) *
            T.hx (2 * (3 * N / 8 + r)) :=
          mul_nonneg (mul_nonneg (by norm_num) (bumpCoeff_nonneg _ _ _)) (hT.hx_pos h2j).le
        exact (mul_le_mul_of_nonneg_left hsum_hy_mid hcoeff_nn).trans_eq' (by ring)
      have hxb := hx_right_cell_bounds hK hr
      have hr' := Finset.mem_Ico.mp hr
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hcoeff_bd : (1 / 30 : ℝ) * (r : ℝ)⁻¹ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 ≤
          (1 / 280 : ℝ) * bumpCoeff T μ₁ (3 * N / 8 + r) * T.hx (2 * (3 * N / 8 + r)) := by
        rw [bumpCoeff_def]
        have hhx_nn : (0 : ℝ) ≤ (14 / (15 * (r : ℝ))) * μ₁⁻¹ := by positivity
        have hhx_pos : 0 ≤ T.hx (2 * (3 * N / 8 + r)) :=
          (hT.hx_pos (by rw [hTN, hN_eq]; omega)).le
        have hhx3 : ((14 / (15 * (r : ℝ))) * μ₁⁻¹) ^ 3 ≤ (T.hx (2 * (3 * N / 8 + r))) ^ 3 :=
          pow_le_pow_left₀ hhx_nn hxb.1 3
        have hexp_lo := hxb.2.2.2.2.2.2
        have hconst : (1 / 30 : ℝ) ≤ (2401 / 67500 : ℝ) := by norm_num
        calc (1 / 30 : ℝ) * (r : ℝ)⁻¹ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2
            ≤ (2401 / 67500 : ℝ) * (r : ℝ)⁻¹ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 := by
              gcongr
          _ = (1 / 1120 : ℝ) * ((14 / (15 * (r : ℝ))) * μ₁⁻¹) ^ 3 * μ₁ ^ 2 *
                (49 * ((r : ℝ) / (N : ℝ)) ^ 2) := by
              field_simp [hr_pos.ne', hμ₁.ne', hNpos.ne']; ring
          _ ≤ (1 / 1120 : ℝ) * (T.hx (2 * (3 * N / 8 + r))) ^ 3 * μ₁ ^ 2 *
                Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (2 * (3 * N / 8 + r)))) := by
              gcongr
          _ = (1 / 280 : ℝ) * ((1 / 4 : ℝ) * (T.hx (2 * (3 * N / 8 + r))) ^ 2 * μ₁ ^ 2 *
                Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (2 * (3 * N / 8 + r))))) *
                T.hx (2 * (3 * N / 8 + r)) := by ring
      exact hcoeff_bd.trans hsum_lo
    refine le_trans ?_ (Finset.sum_le_sum hr_ge)
    have hfac_rew : ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K),
          (1 / 30 : ℝ) * (r : ℝ)⁻¹ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 =
        ((1 / 30 : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2) *
          ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), (r : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac_rew]
    calc (1 / 60 : ℝ) * (K : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2
        = ((1 / 30 : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2) * ((K : ℝ) / 2) := by ring
      _ ≤ ((1 / 30 : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2) *
            ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), (r : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (harmonic_dyadic_bounds K).1 (by positivity)
  have hI_ex_le : |I_ex| ≤ C_ex * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 := by
    have hrew : I_ex = ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), ∑ n ∈ Finset.range N,
        ((∫ q in T.rect (2 * (3 * N / 8 + r)) n, F_ex q) +
          (∫ q in T.rect (2 * (3 * N / 8 + r) + 1) n, F_ex q)) := by
      dsimp [I_ex]; exact hbij _
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hr_le : ∀ r ∈ Finset.Ico (1 : ℕ) (2 ^ K),
        |∑ n ∈ Finset.range N, ((∫ q in T.rect (2 * (3 * N / 8 + r)) n, F_ex q) +
            (∫ q in T.rect (2 * (3 * N / 8 + r) + 1) n, F_ex q))| ≤
          (4 * Real.sqrt (apelL2Const 1) * 4 * 160000 * (16 / 7 : ℝ) ^ 3) *
            (r : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 4 := fun r hr ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hn_le : ∀ n ∈ Finset.range N,
          |(∫ q in T.rect (2 * (3 * N / 8 + r)) n, F_ex q) +
              (∫ q in T.rect (2 * (3 * N / 8 + r) + 1) n, F_ex q)| ≤
            2 * (2 * Real.sqrt (apelL2Const 1) * 4 * 160000 * (16 / 7 : ℝ) ^ 3) *
              (r : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 4 * T.hy n := fun n hn ↦ by
        dsimp only [F_ex]
        exact (abs_add_le _ _).trans (errEx_pair_sum_le hK hr (Finset.mem_range.mp hn))
      have hsum_y : ∑ n ∈ Finset.range N, T.hy n = 1 := by
        rw [show N = T.N from hTN.symm]; exact hT.sum_hy_eq_one
      refine (Finset.sum_le_sum hn_le).trans ?_
      rw [← Finset.mul_sum, hsum_y, mul_one]
      exact le_of_eq (by ring)
    refine (Finset.sum_le_sum hr_le).trans ?_
    have hfac_rew : ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K),
          (4 * Real.sqrt (apelL2Const 1) * 4 * 160000 * (16 / 7 : ℝ) ^ 3) *
            (r : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 4 =
        ((4 * Real.sqrt (apelL2Const 1) * 4 * 160000 * (16 / 7 : ℝ) ^ 3) *
          μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 4) * ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), (r : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac_rew]
    have h2K_sq : ((2 ^ K : ℕ) : ℝ) ^ 2 = (1 / 64 : ℝ) * (N : ℝ) ^ 2 := by
      rw [hN_eq]; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_left ((sum_Ico_one_two_pow_le K).trans_eq h2K_sq)
      (by positivity : 0 ≤ (4 * Real.sqrt (apelL2Const 1) * 4 * 160000 * (16 / 7 : ℝ) ^ 3) *
        μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 4)
    refine hmul.trans_eq ?_
    dsimp [C_ex]; field_simp [hNpos.ne']
  rw [hI_eq]
  have hcomb : I_bump - |I_ex| ≤ |I_ex - I_bump| := by
    have h1 := le_abs_self (I_bump - I_ex)
    have h2 := le_abs_self I_ex
    rw [show I_bump - I_ex = -(I_ex - I_bump) by ring, abs_neg] at h1
    linarith
  calc ((1 / 60 : ℝ) * (K : ℝ) - C_ex) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2
      = (1 / 60 : ℝ) * (K : ℝ) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 -
          C_ex * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 := by ring
    _ ≤ I_bump - |I_ex| := sub_le_sub hI_bump_ge hI_ex_le
    _ ≤ |I_ex - I_bump| := hcomb

end CounterexampleProof

/-! ### 2. Main Erratum 3 Counterexample Theorem -/

section MainErratumTheorem

/-- **Erratum 3 Counterexample** (`arXiv:2011.12718v1`, §5, `\label{eq:convection item-IV}`,
line 1812): for every constant `C : ℝ`, there exist admissible Section 6 benchmark parameters
`N, ε₁, ε₂`, classical BVP data `(f, u)` with `f = 0` at corners and nine-term decomposition `d`
satisfying Assumption 1 (`C_u = 2`, `p = 1/2`, `k₀ = 1/4`, `δ = 1/4`) and `IsExpRightBounded`,
and a conforming piecewise-$Q_1$ test function `χ ∈ V^N` violating the printed `N^{-(k+1)}`
Lemma 10 bound `|IV| ≤ C (ε₂ N⁻¹ + ε₂^(1/2) N⁻²) ‖χ‖_E`. -/
theorem counterexample_lemma10_printed_bound (C : ℝ) :
    ∃ (N : ℕ) (ε₁ ε₂ : ℝ) (f u χ : ℝ × ℝ → ℝ) (d : NineTermDecomp),
      let k : ℕ := 1
      let tau : ℝ := 2
      let p : ℝ := 1 / 2
      let k0 : ℝ := 1 / 4
      let delta : ℝ := 1 / 4
      let lam : ℝ := 1
      let beta : ℝ := 1
      let gamma : ℝ := 1
      let C_u : ℝ := 2
      let T := exampleCoeffs.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      InExampleParamRange ε₁ ε₂ ∧
        exampleCoeffs.IsCoerciveCoeffs lam beta gamma ε₂ ∧
        IsAssumption1Regime exampleCoeffs p k0 beta delta ε₂ ∧
        IsBakhvalovMeshParams N k tau p delta
          (mu0 exampleCoeffs.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ ∧
        exampleCoeffs.IsClassicalSolution ε₁ ε₂ f u ∧
        IsZeroAtCorners f ∧
        d.IsAssumption1 exampleCoeffs u k p lam beta ε₁ ε₂ delta C_u ∧
        ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.E11 ∧
        IsExpRightBounded d.E11 k p (mu1 lam beta ε₁ ε₂) C_u ∧
        T.MemFiniteElementSpace k χ ∧
        C * (ε₂ * (N : ℝ) ^ (-(k : ℝ)) +
            ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) * energyNorm ε₁ χ <
          |ε₂ * ∫ q in unitSquareOpen,
            (piMod T k d.E11 q - d.E11 q) * exampleCoeffs.b q.1 * partialDerivX χ q| := by
  let C_ex : ℝ := (4 * Real.sqrt (apelL2Const 1) * 4 * 160000 * (16 / 7 : ℝ) ^ 3) / 64
  have hC_ex_nn : 0 ≤ C_ex := by positivity
  let M₀ : ℝ := 60 * (C_ex + 12 * max C 0 + 1)
  have hM₀_pos : 0 < M₀ := by positivity
  let K : ℕ := Nat.ceil (M₀ ^ 2) + 4
  have hK4 : 4 ≤ K := by omega
  let N := errN K
  let ε₁ := errEps1 K
  let ε₂ := errEps2 K
  let μ₁ := mu1 1 1 ε₁ ε₂
  let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  let d := bumpDecomp T N μ₁ ε₁ ε₂
  let u := d.total
  let f := exampleCoeffs.pdeOp ε₁ ε₂ u
  let χ := chiTest T N
  rcases errParams_ok hK4 with ⟨hR, hco, hreg, hmesh, _, _, _, _, _, _, _, _, hrate⟩
  rcases bumpDecomp_properties hK4 with ⟨hsol, hcorn, hassump, hsm11, hbd11⟩
  rcases errT_regular_and_N hK4 with ⟨_, hT, hTN⟩
  have hN128 : 128 ≤ N := errN_ge hK4
  have hχ_mem : T.MemFiniteElementSpace 1 χ := chiTest_memFiniteElementSpace hT hTN (by omega)
  have hE_le : energyNorm ε₁ χ ≤ 6 * Real.sqrt (K : ℝ) * ε₂ ^ (1 / 2 : ℝ) * μ₁⁻¹ :=
    energyNorm_chiTest_le hK4
  have hI_ge := err3_global_conv_integral_ge hK4
  have hε₂ := hR.eps2_pos
  have hμ₁ := hmesh.mu1_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrate_nn : 0 ≤ ε₂ * (N : ℝ) ^ (-((1 : ℕ) : ℝ)) +
      ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-((1 + 1 : ℕ) : ℝ)) := by positivity
  have hE_nn : 0 ≤ energyNorm ε₁ χ := energyNormOn_nonneg _ _ _
  have hrate' : ε₂ * (N : ℝ) ^ (-((1 : ℕ) : ℝ)) +
      ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-((1 + 1 : ℕ) : ℝ)) ≤
      2 * ε₂ ^ (1 / 2 : ℝ) * ((N : ℝ)⁻¹) ^ 2 := by
    have hpow1 : (N : ℝ) ^ (-((1 : ℕ) : ℝ)) = (N : ℝ)⁻¹ := by simp [Real.rpow_neg_one]
    have hpow2 : (N : ℝ) ^ (-(2 : ℝ)) = ((N : ℝ)⁻¹) ^ 2 := by
      rw [Real.rpow_neg hNpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_pow]
    rw [hpow1]; exact hrate.trans_eq (by rw [hpow2])
  have hrhs_le : C * (ε₂ * (N : ℝ) ^ (-((1 : ℕ) : ℝ)) +
        ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-((1 + 1 : ℕ) : ℝ))) * energyNorm ε₁ χ ≤
      12 * max C 0 * Real.sqrt (K : ℝ) * ε₂ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 := by
    have hC_le : C * (ε₂ * (N : ℝ) ^ (-((1 : ℕ) : ℝ)) +
          ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-((1 + 1 : ℕ) : ℝ))) * energyNorm ε₁ χ ≤
        max C 0 * (ε₂ * (N : ℝ) ^ (-((1 : ℕ) : ℝ)) +
          ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-((1 + 1 : ℕ) : ℝ))) * energyNorm ε₁ χ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) hrate_nn) hE_nn
    have hmul : max C 0 * (ε₂ * (N : ℝ) ^ (-((1 : ℕ) : ℝ)) +
          ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-((1 + 1 : ℕ) : ℝ))) * energyNorm ε₁ χ ≤
        max C 0 * (2 * ε₂ ^ (1 / 2 : ℝ) * ((N : ℝ)⁻¹) ^ 2) *
          (6 * Real.sqrt (K : ℝ) * ε₂ ^ (1 / 2 : ℝ) * μ₁⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrate' (le_max_right C 0)) hE_le hE_nn (by positivity)
    refine (hC_le.trans hmul).trans_eq ?_
    have hs2 : ε₂ ^ (1 / 2 : ℝ) * ε₂ ^ (1 / 2 : ℝ) = ε₂ := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hε₂.le]
    calc max C 0 * (2 * ε₂ ^ (1 / 2 : ℝ) * ((N : ℝ)⁻¹) ^ 2) *
          (6 * Real.sqrt (K : ℝ) * ε₂ ^ (1 / 2 : ℝ) * μ₁⁻¹)
        = 12 * max C 0 * Real.sqrt (K : ℝ) * (ε₂ ^ (1 / 2 : ℝ) * ε₂ ^ (1 / 2 : ℝ)) *
            μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 := by ring
      _ = 12 * max C 0 * Real.sqrt (K : ℝ) * ε₂ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 := by rw [hs2]
  have hK_sqrt_ge1 : 1 ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ K))
  have hM₀_le_sqrtK : M₀ ≤ Real.sqrt (K : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact (Nat.le_ceil (M₀ ^ 2)).trans (by exact_mod_cast Nat.le_add_right _ 4)
  have hK_strict : 12 * max C 0 * Real.sqrt (K : ℝ) < (1 / 60 : ℝ) * (K : ℝ) - C_ex := by
    have hsq_K : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg K)
    have hmul_M : M₀ * Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
      calc M₀ * Real.sqrt (K : ℝ) ≤ Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) :=
            mul_le_mul_of_nonneg_right hM₀_le_sqrtK (Real.sqrt_nonneg _)
        _ = (K : ℝ) := hsq_K
    have h1 : C_ex + 12 * max C 0 * Real.sqrt (K : ℝ) <
        (C_ex + 12 * max C 0 + 1) * Real.sqrt (K : ℝ) := by
      have hC_sqrt : C_ex ≤ C_ex * Real.sqrt (K : ℝ) := by
        nlinarith [hC_ex_nn, hK_sqrt_ge1]
      nlinarith [show (0 : ℝ) < Real.sqrt (K : ℝ) by linarith]
    have h2 : (C_ex + 12 * max C 0 + 1) * Real.sqrt (K : ℝ) ≤ (1 / 60 : ℝ) * (K : ℝ) := by
      have heq : (C_ex + 12 * max C 0 + 1) * Real.sqrt (K : ℝ) =
          (1 / 60 : ℝ) * (M₀ * Real.sqrt (K : ℝ)) := by dsimp [M₀]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hmul_M (by norm_num)
    linarith
  have hwt_pos : 0 < ε₂ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 := by positivity
  have hlhs_lt : 12 * max C 0 * Real.sqrt (K : ℝ) * ε₂ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 <
      ε₂ * (((1 / 60 : ℝ) * (K : ℝ) - C_ex) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2) := by
    have h1 := mul_lt_mul_of_pos_right hK_strict hwt_pos
    linarith [show (12 * max C 0 * Real.sqrt (K : ℝ)) * (ε₂ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2) =
        12 * max C 0 * Real.sqrt (K : ℝ) * ε₂ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2 by ring,
      show ((1 / 60 : ℝ) * (K : ℝ) - C_ex) * (ε₂ * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2) =
        ε₂ * (((1 / 60 : ℝ) * (K : ℝ) - C_ex) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2) by ring]
  have hI_eps : ε₂ * (((1 / 60 : ℝ) * (K : ℝ) - C_ex) * μ₁⁻¹ * ((N : ℝ)⁻¹) ^ 2) ≤
      |ε₂ * ∫ q in unitSquareOpen,
        (piMod T 1 d.E11 q - d.E11 q) * exampleCoeffs.b q.1 * partialDerivX χ q| := by
    rw [abs_mul, abs_of_pos hε₂]
    exact mul_le_mul_of_nonneg_left hI_ge hε₂.le
  refine ⟨N, ε₁, ε₂, f, u, χ, d,
    hR, hco, hreg, hmesh, hsol, hcorn, hassump, hsm11, hbd11, hχ_mem, ?_⟩
  exact (hrhs_le.trans_lt hlhs_lt).trans_le hI_eps

end MainErratumTheorem

end Papers.arxiv_2011_12718
end
