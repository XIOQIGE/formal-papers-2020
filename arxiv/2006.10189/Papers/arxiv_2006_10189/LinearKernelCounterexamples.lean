module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raaz Dwivedi, Chandan Singh, Bin Yu, Martin
   J. Wainwright, "Revisiting minimum description length complexity in overparameterized
   models", arXiv:2006.10189 (v4), https://arxiv.org/abs/2006.10189. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_10189.KernelSmooth
public import Papers.arxiv_2006_10189.LinearFixedDesignMSE
public import Papers.arxiv_2006_10189.MinimaxNoise

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.NumericalAnalysis.Approximation.Kernel
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear, Kernel, and Display-Discrepancy Counterexamples for `arXiv:2006.10189v4`

This module provides non-degenerate, genuine-carrier formal counterexamples and discrepancy
witnesses for the linear-model, kernel-method, and appendix proof-display discrepancies in Raaz
Dwivedi, Chandan Singh, Bin Yu, and Martin J. Wainwright, *Revisiting minimum description length
complexity in overparameterized models* (`arXiv:2006.10189v4`). Every theorem is proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_10189.optimalRedundancy_ne_linearRedundancyPerSample`:
  concrete `2 × 1` design witnessing the `1 / n` normalization discrepancy between Eq. `(22b)`
  and Theorem 1 Eq. `(28b)`.
- `Papers.arxiv_2006_10189.optimalRedundancy_not_attained_of_zero_coord`:
  non-attainment of `optimalRedundancy = 0` inside the positive-definite ridge family
  `\mathcal{M}_+(U)` when `w_0 = 0` and `\rho_0 > 0`.
- `Papers.arxiv_2006_10189.fixedDesignMSE_opt_gt_paper_ropt_bound`:
  counterexample showing the missing factor of `2` in Theorem 2 Eq. `(30b)`, strictly disproving
  `(\sigma^2 / n) \mathcal{R}_{\mathrm{opt}}` under both unnormalized and per-sample redundancy
  conventions.
- `Papers.arxiv_2006_10189.harmonic_partial_sum_gt_paper_bound`,
  `Papers.arxiv_2006_10189.exists_unitDiag_stretchedExp_counterexample_to_paper_bound`,
  `Papers.arxiv_2006_10189.exists_unitDiag_poly_counterexample_to_unit_prefactor`:
  explicit `Matrix.PosSemidef.rkhs` unit-diagonal kernel counterexamples for the smooth-kernel
  complexity bound (Corollary 1, Eq. `(32)`) and Appendix C.6.1: the missing `+ 1` in
  `c_\alpha \le 1 / (2\alpha - 1)`, the missing `(\log(n \mathrm{SNR}^2))^{d + 1}` exponent in
  the stretched-exponential branch (`d = 6`, `C_0 = 1`), and the missing universal/constant
  prefactor in `C_{\alpha, \mathrm{SNR}}`.
- `Papers.arxiv_2006_10189.kernelRidge_penalty_ne_euclidean_sq_norm`,
  `Papers.arxiv_2006_10189.expectedLinearCodeLength_ne_paper_C5_omitted_const`:
  witnesses for the Appendix C.3 norm typo and Appendix C.5 omitted additive Gaussian normalizing
  constant.
-/

public section

namespace Papers.arxiv_2006_10189

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Normalization Discrepancy, Non-Attainment, and Missing Factor of 2 in Theorem 2 -/

section LinearErrata

private lemma log_two_lt_one_real : Real.log 2 < 1 := by
  have hexp_ge : (2.5 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have h2_lt : (2 : ℝ) < Real.exp 1 := by linarith
  simpa only [Real.log_exp] using Real.log_lt_log zero_lt_two h2_lt

private lemma one_half_lt_log_two_real : (2 : ℝ)⁻¹ < Real.log 2 := by
  have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp_lt
  rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- Concrete `2 × 1` linear design witnessing that Eq. `(22b)` (unnormalized `optimalRedundancy`)
and Theorem 1 Eq. `(28b)` (per-sample `linearRedundancyPerSample`) differ by a factor of `n = 2`. -/
theorem optimalRedundancy_ne_linearRedundancyPerSample :
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let θstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    optimalRedundancy (linearTrueMeasure X θstar 1) (linearLNMLFamily X U 1) =
        2⁻¹ * Real.log 2 ∧
      linearRedundancyPerSample X U θstar 1 = 4⁻¹ * Real.log 2 ∧
      optimalRedundancy (linearTrueMeasure X θstar 1) (linearLNMLFamily X U 1) ≠
        linearRedundancyPerSample X U θstar 1 := by
  intro X U θstar
  have hU : U ∈ Matrix.orthogonalGroup (Fin 1) ℝ := Submonoid.one_mem _
  have hX : Xᵀ * X = diagConjMatrix U (fun _ ↦ (1 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, U, diagConjMatrix_def, Matrix.mul_apply]
  have hw : rotatedParam U θstar 0 = 1 := by
    simp [U, θstar, rotatedParam_apply]
  have hopt : optimalRedundancy (linearTrueMeasure X θstar 1) (linearLNMLFamily X U 1) =
      2⁻¹ * Real.log 2 := by
    rw [optimalRedundancy_linearLNMLFamily hU hX θstar zero_lt_one]
    simp
    norm_num
  have hper : linearRedundancyPerSample X U θstar 1 = 4⁻¹ * Real.log 2 := by
    rw [linearRedundancyPerSample_eq hU hX θstar zero_lt_one]
    simp
    norm_num
  refine ⟨hopt, hper, ?_⟩
  rw [hopt, hper]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- When a rotated parameter coordinate `w_0 = 0` on a nonzero design direction `\rho_0 = 1`,
`optimalRedundancy` equals `0` as an infimum over `\mathcal{M}_+(U)`, but no positive-definite
matrix `\Lambda \in \mathcal{M}_+(U)` attains `0`. -/
theorem optimalRedundancy_not_attained_of_zero_coord :
    let X : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    optimalRedundancy (linearTrueMeasure X θstar 1) (linearLNMLFamily X U 1) = 0 ∧
      ∀ Λ ∈ simDiagPosDefSet U,
        0 < (klDiv (linearTrueMeasure X θstar 1) (linearLNMLMeasure X Λ 1)).toReal := by
  intro X U θstar
  have hU : U ∈ Matrix.orthogonalGroup (Fin 1) ℝ := Submonoid.one_mem _
  have hX : Xᵀ * X = diagConjMatrix U (fun _ ↦ (1 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, U, diagConjMatrix_def, Matrix.mul_apply]
  have hopt0 : optimalRedundancy (linearTrueMeasure X θstar 1) (linearLNMLFamily X U 1) = 0 := by
    rw [optimalRedundancy_linearLNMLFamily hU hX θstar zero_lt_one]
    simp [θstar, rotatedParam_apply]
  refine ⟨hopt0, fun Λ hΛ ↦ ?_⟩
  rw [mem_simDiagPosDefSet_iff] at hΛ
  rcases hΛ with ⟨lam, hlam, rfl⟩
  rw [toReal_klDiv_linearTrue_linearLNML hU hX hlam θstar zero_lt_one]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, θstar, map_zero,
    rotatedParam_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, zero_add, one_mul]
  have hl : 0 < lam 0 := hlam 0
  have hx : 0 < lam 0 / (lam 0 + 1) := by positivity
  have hlt : lam 0 / (lam 0 + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlog : Real.log (lam 0 / (lam 0 + 1)) < lam 0 / (lam 0 + 1) - 1 := by
    have hne : lam 0 / (lam 0 + 1) ≠ 1 := hlt.ne
    exact Real.log_lt_sub_one_of_pos hx hne
  have hinv : Real.log ((1 + lam 0) / lam 0) = -Real.log (lam 0 / (lam 0 + 1)) := by
    rw [← Real.log_inv, inv_div, add_comm]
  linarith

/-- **Counterexample to Theorem 2 Eq. `(30b)`**:
on a `2 × 1` full-column-rank design `X = [[1], [0]]` with `\theta_\star = e_0` and
`\sigma^2 = 1`, the exact optimal fixed-design MSE is `1 / 4`, which strictly exceeds both
`(\sigma^2 / n) \mathcal{R}_{\mathrm{opt}} = (1 / 4) \log 2` (using unnormalized Eq. `(22b)`) and
`(\sigma^2 / n) \mathcal{R}_{\mathrm{opt}}^{\mathrm{per\text{-}sample}} = (1 / 8) \log 2`,
demonstrating the missing factor of `2` (see
`expectedRidgeFixedDesignMSE_opt_le_two_mul_optimalRedundancy`). -/
theorem fixedDesignMSE_opt_gt_paper_ropt_bound :
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let θstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let σSq : ℝ := 1
    expectedRidgeFixedDesignMSE X (linearOptLambdaMat U θstar σSq) θstar σSq = 4⁻¹ ∧
      (σSq / 2) * optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) <
        expectedRidgeFixedDesignMSE X (linearOptLambdaMat U θstar σSq) θstar σSq ∧
      (σSq / 2) * linearRedundancyPerSample X U θstar σSq <
        expectedRidgeFixedDesignMSE X (linearOptLambdaMat U θstar σSq) θstar σSq ∧
      expectedRidgeFixedDesignMSE X (linearOptLambdaMat U θstar σSq) θstar σSq <
        (2 * σSq / 2) *
          optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) := by
  intro X U θstar σSq
  have hU : U ∈ Matrix.orthogonalGroup (Fin 1) ℝ := Submonoid.one_mem _
  have hX : Xᵀ * X = diagConjMatrix U (fun _ ↦ (1 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, U, diagConjMatrix_def, Matrix.mul_apply]
  have hw : ∀ i : Fin 1, rotatedParam U θstar i ≠ 0 := by
    intro i; fin_cases i; simp [U, θstar, rotatedParam_apply]
  have hmse : expectedRidgeFixedDesignMSE X (linearOptLambdaMat U θstar σSq) θstar σSq = 4⁻¹ := by
    rw [expectedRidgeFixedDesignMSE_opt_eq hU hX zero_lt_one hw]
    simp [U, θstar, rotatedParam_apply]
    norm_num
  obtain ⟨hopt, hper, _⟩ := optimalRedundancy_ne_linearRedundancyPerSample
  have hlog_lt := log_two_lt_one_real
  have hlog_gt := one_half_lt_log_two_real
  refine ⟨hmse, ?_, ?_, ?_⟩
  · rw [hmse, hopt]
    dsimp only [σSq]
    linarith
  · rw [hmse, hper]
    dsimp only [σSq]
    linarith
  · rw [hmse, hopt]
    dsimp only [σSq]
    linarith

end LinearErrata

/-! ### 2. Unit-Diagonal RKHS Block-Kernel Counterexamples for Corollary 1 -/

section KernelErrata

/-- Counterexample to Appendix C.6.1 (`main.tex:2785`):
`c_\alpha := \sum_{j=1}^n j^{-2\alpha} \le 1 / (2\alpha - 1)` omits the leading `+ 1` (`j = 1`)
term; at `n = 1` and `\alpha = 2`, the sum equals `1 > 1 / 3 = 1 / (2\alpha - 1)`. -/
theorem harmonic_partial_sum_gt_paper_bound :
    let α : ℝ := 2
    (1 : ℝ) / (2 * α - 1) < ∑ j ∈ Finset.Icc (1 : ℕ) 1, ((j : ℝ) ^ (-2 * α)) := by
  intro α
  norm_num [α]

private noncomputable def blockKernel (m b : ℕ) (x y : Fin m × Fin b) : ℝ :=
  if x.1 = y.1 then 1 else 0

private lemma posSemidef_blockKernel (m b : ℕ) : Matrix.PosSemidef (blockKernel m b) := by
  let A : Matrix (Fin m) (Fin m × Fin b) ℝ := Matrix.of fun r x ↦ if x.1 = r then 1 else 0
  have hA : Aᴴ * A = blockKernel m b := by
    ext x y
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      blockKernel]
    rw [Finset.sum_eq_single x.1]
    · by_cases hxy : x.1 = y.1
      · simp [hxy]
      · simp [hxy, Ne.symm hxy]
    · intro r _ hr
      simp [hr.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  exact hA ▸ Matrix.posSemidef_conjTranspose_mul_self A

private lemma blockGram_sq_eq {m b : ℕ} :
    let K : Matrix (Fin (m * b)) (Fin (m * b)) ℝ :=
      Matrix.of fun i j ↦ blockKernel m b (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    K * K = (b : ℝ) • K := by
  intro K
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [K, Matrix.of_apply, blockKernel]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hr : ∀ r : Fin m,
      ∑ l : Fin b,
        (if (finProdFinEquiv.symm i).1 = r then (1 : ℝ) else 0) *
          (if r = (finProdFinEquiv.symm j).1 then (1 : ℝ) else 0) =
      (b : ℝ) *
        ((if (finProdFinEquiv.symm i).1 = r then (1 : ℝ) else 0) *
          (if r = (finProdFinEquiv.symm j).1 then (1 : ℝ) else 0)) := fun r ↦ by
    simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hr, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single (finProdFinEquiv.symm i).1]
  · simp
  · intro r _ hne
    simp only [hne.symm, ↓reduceIte, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma sum_eigenvalues_eq_sum_nthEigenvalue {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (hK.eigenvalues i) = ∑ i : Fin n, g (hK.nthEigenvalue i.val) := by
  have hroots₁ := hK.roots_charpoly_eq_eigenvalues
  have hroots₂ := hK.roots_charpoly_eq_eigenvalues₀
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots₁ hroots₂
  have hms :
      Multiset.map hK.eigenvalues Finset.univ.val =
        Multiset.map hK.eigenvalues₀ Finset.univ.val :=
    hroots₁.symm.trans hroots₂
  have hsum₀ :
      ∑ i : Fin n, g (hK.eigenvalues i) =
        ∑ j : Fin (Fintype.card (Fin n)), g (hK.eigenvalues₀ j) := by
    calc
      ∑ i : Fin n, g (hK.eigenvalues i)
        = (Multiset.map g (Multiset.map hK.eigenvalues Finset.univ.val)).sum := by
            rw [Multiset.map_map]; rfl
      _ = (Multiset.map g (Multiset.map hK.eigenvalues₀ Finset.univ.val)).sum := by rw [hms]
      _ = ∑ j : Fin (Fintype.card (Fin n)), g (hK.eigenvalues₀ j) := by
            rw [Multiset.map_map]; rfl
  rw [hsum₀]
  refine Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin n)).toEquiv _ _ fun j ↦ ?_
  have hj : j.val < Fintype.card (Fin n) := j.isLt
  simp [hK.nthEigenvalue_of_lt hj]

private lemma blockGram_nthEigenvalue_eq {m b : ℕ} (hb : 0 < b)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Fin m × Fin b) ℝ]
    (hker : ∀ x y, RKHS.kernel H x y 1 = blockKernel m b x y) :
    let pts : Fin (m * b) → Fin m × Fin b := finProdFinEquiv.symm
    let hK := RKHS.sampleGramMatrix_posSemidef H pts
    ∀ j : Fin (m * b),
      hK.isHermitian.nthEigenvalue j.val = if j.val < m then (b : ℝ) else 0 := by
  intro pts hK j
  set K := RKHS.sampleGramMatrix H pts
  have hK_eq : K = Matrix.of (fun i r ↦ blockKernel m b (pts i) (pts r)) := by
    ext i r
    change RKHS.sampleGramMatrix H pts i r = _
    rw [RKHS.sampleGramMatrix_apply, Matrix.of_apply, hker]
  have hK_sq : K * K = (b : ℝ) • K := by
    rw [hK_eq]
    exact blockGram_sq_eq
  have hspec : K = (hK.isHermitian.eigenvectorUnitary : Matrix (Fin (m * b)) (Fin (m * b)) ℝ) *
      Matrix.diagonal hK.isHermitian.eigenvalues *
      (hK.isHermitian.eigenvectorUnitary : Matrix (Fin (m * b)) (Fin (m * b)) ℝ)ᵀ := by
    have hs := hK.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] at hs
    change K = _ at hs
    exact hs
  set U := (hK.isHermitian.eigenvectorUnitary : Matrix (Fin (m * b)) (Fin (m * b)) ℝ)
  have hUU : U * Uᵀ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.coe_star] using Unitary.coe_mul_star_self hK.isHermitian.eigenvectorUnitary
  have hUU' : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.coe_star] using Unitary.coe_star_mul_self hK.isHermitian.eigenvectorUnitary
  have hdiag_sq : Matrix.diagonal (fun i ↦ hK.isHermitian.eigenvalues i ^ 2) =
      Matrix.diagonal (fun i ↦ (b : ℝ) * hK.isHermitian.eigenvalues i) := by
    have hmul : U * Matrix.diagonal (fun i ↦ hK.isHermitian.eigenvalues i ^ 2) * Uᵀ =
        U * Matrix.diagonal (fun i ↦ (b : ℝ) * hK.isHermitian.eigenvalues i) * Uᵀ := by
      have h1 : K * K = U * Matrix.diagonal (fun i ↦ hK.isHermitian.eigenvalues i ^ 2) * Uᵀ := by
        conv_lhs => rw [hspec]
        calc
          U * Matrix.diagonal hK.isHermitian.eigenvalues * Uᵀ *
              (U * Matrix.diagonal hK.isHermitian.eigenvalues * Uᵀ)
            = U * Matrix.diagonal hK.isHermitian.eigenvalues * (Uᵀ * U) *
                Matrix.diagonal hK.isHermitian.eigenvalues * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal hK.isHermitian.eigenvalues *
                Matrix.diagonal hK.isHermitian.eigenvalues) * Uᵀ := by
                rw [hUU', Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i ↦ hK.isHermitian.eigenvalues i ^ 2) * Uᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                simp_rw [← sq]
      have h2 : (b : ℝ) • K =
          U * Matrix.diagonal (fun i ↦ (b : ℝ) * hK.isHermitian.eigenvalues i) * Uᵀ := by
        conv_lhs => rw [hspec]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        rfl
      rw [← h1, ← h2, hK_sq]
    have hcon := congrArg (fun M ↦ Uᵀ * M * U) hmul
    simpa only [Matrix.mul_assoc, hUU', Matrix.mul_one, ← Matrix.mul_assoc (Uᵀ) U,
      Matrix.one_mul] using hcon
  have heig_dich : ∀ i : Fin (m * b),
      hK.isHermitian.eigenvalues i = 0 ∨ hK.isHermitian.eigenvalues i = (b : ℝ) := by
    intro i
    have hi := congrFun (congrFun hdiag_sq i) i
    simp only [Matrix.diagonal_apply_eq] at hi
    have hfac : hK.isHermitian.eigenvalues i * (hK.isHermitian.eigenvalues i - b) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | hb0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp hb0)
  have hms : Multiset.map hK.isHermitian.eigenvalues Finset.univ.val =
      Multiset.map hK.isHermitian.eigenvalues₀ Finset.univ.val := by
    have h1 := hK.isHermitian.roots_charpoly_eq_eigenvalues
    have h2 := hK.isHermitian.roots_charpoly_eq_eigenvalues₀
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h1 h2
    exact h1.symm.trans h2
  have heig0_dich : ∀ i : Fin (Fintype.card (Fin (m * b))),
      hK.isHermitian.eigenvalues₀ i = 0 ∨ hK.isHermitian.eigenvalues₀ i = (b : ℝ) := by
    intro i
    have hmem : hK.isHermitian.eigenvalues₀ i ∈
        Multiset.map hK.isHermitian.eigenvalues Finset.univ.val := by
      rw [hms]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp hmem
    rw [← hr]
    exact heig_dich r
  have htrace : K.trace = (m * b : ℝ) := by
    rw [Matrix.trace]
    simp [hK_eq, blockKernel, Fintype.card_fin]
  have hsum_eig : ∑ i : Fin (Fintype.card (Fin (m * b))), hK.isHermitian.eigenvalues₀ i =
      (m * b : ℝ) := by
    have hms_sum : (Multiset.map hK.isHermitian.eigenvalues₀ Finset.univ.val).sum =
        (Multiset.map hK.isHermitian.eigenvalues Finset.univ.val).sum := by rw [hms]
    have hsum1 : ∑ i : Fin (m * b), hK.isHermitian.eigenvalues i = K.trace := by
      conv_rhs => rw [hspec]
      rw [Matrix.trace_mul_cycle U (Matrix.diagonal hK.isHermitian.eigenvalues) Uᵀ, hUU',
        Matrix.one_mul, Matrix.trace_diagonal]
    change (Multiset.map hK.isHermitian.eigenvalues₀ Finset.univ.val).sum = (m * b : ℝ)
    rw [hms_sum]
    change ∑ i : Fin (m * b), hK.isHermitian.eigenvalues i = (m * b : ℝ)
    rw [hsum1, htrace]
  let S := Finset.univ.filter fun i : Fin (Fintype.card (Fin (m * b))) ↦
    hK.isHermitian.eigenvalues₀ i = (b : ℝ)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hS_card : S.card = m := by
    have hsum_S : ∑ i : Fin (Fintype.card (Fin (m * b))), hK.isHermitian.eigenvalues₀ i =
        (S.card : ℝ) * b := by
      calc
        ∑ i, hK.isHermitian.eigenvalues₀ i
          = ∑ i, if hK.isHermitian.eigenvalues₀ i = (b : ℝ) then (b : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rcases heig0_dich i with h0 | hb'
              · rw [h0]
                split_ifs with heq
                · exact heq
                · rfl
              · simp [hb']
        _ = ∑ _i ∈ S, (b : ℝ) := by
              rw [Finset.sum_filter]
        _ = (S.card : ℝ) * b := by simp [nsmul_eq_mul]
    have hnat : (S.card : ℝ) * b = (m : ℝ) * b := by linarith
    exact_mod_cast mul_right_cancel₀ hb_pos.ne' hnat
  have hj_lt : j.val < Fintype.card (Fin (m * b)) := by
    simpa only [Fintype.card_fin] using j.isLt
  rw [hK.isHermitian.nthEigenvalue_of_lt hj_lt]
  split_ifs with hjm
  · by_contra hne
    have h0 : hK.isHermitian.eigenvalues₀ ⟨j.val, hj_lt⟩ = 0 :=
      (heig0_dich ⟨j.val, hj_lt⟩).resolve_right hne
    have hS_sub : S ⊆ Finset.univ.filter fun i : Fin (Fintype.card (Fin (m * b))) ↦
        i.val < j.val := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hle : (⟨j.val, hj_lt⟩ : Fin (Fintype.card (Fin (m * b)))) ≤ i :=
        Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge)
      have hanti := hK.isHermitian.eigenvalues₀_antitone hle
      rw [h0, hi.2] at hanti
      linarith
    have hcard_lt : S.card ≤ j.val := by
      calc
        S.card ≤ (Finset.univ.filter
            fun i : Fin (Fintype.card (Fin (m * b))) ↦ i.val < j.val).card :=
          Finset.card_le_card hS_sub
        _ ≤ j.val := by
          let f : Fin (Fintype.card (Fin (m * b))) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
          have hsub_nat : (Finset.univ.filter fun i : Fin (Fintype.card (Fin (m * b))) ↦
              i.val < j.val).map f ⊆ Finset.range j.val := by
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          simpa using (Finset.card_le_card hsub_nat).trans_eq (Finset.card_range j.val)
    omega
  · by_contra hne
    have hb_val : hK.isHermitian.eigenvalues₀ ⟨j.val, hj_lt⟩ = (b : ℝ) :=
      (heig0_dich ⟨j.val, hj_lt⟩).resolve_left hne
    have hm_le : m ≤ j.val := Nat.le_of_not_lt hjm
    have hsub_S : Finset.univ.filter (fun i : Fin (Fintype.card (Fin (m * b))) ↦
        i.val ≤ j.val) ⊆ S := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hle : i ≤ (⟨j.val, hj_lt⟩ : Fin (Fintype.card (Fin (m * b)))) := Fin.mk_le_mk.mpr hi.2
      have hanti := hK.isHermitian.eigenvalues₀_antitone hle
      rw [hb_val] at hanti
      rcases heig0_dich i with h0 | hb'
      · rw [h0] at hanti; linarith
      · exact hb'
    have hcard_ge : j.val + 1 ≤ S.card := by
      have h1 : Finset.card (Finset.univ.filter fun i : Fin (Fintype.card (Fin (m * b))) ↦
          i.val ≤ j.val) = j.val + 1 := by
        let g : Fin (j.val + 1) ↪ Fin (Fintype.card (Fin (m * b))) :=
          ⟨fun x ↦ ⟨x.val, lt_of_lt_of_le x.isLt (Nat.succ_le_of_lt hj_lt)⟩,
            fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hrg : Finset.univ.map g = Finset.univ.filter
            (fun i : Fin (Fintype.card (Fin (m * b))) ↦ i.val ≤ j.val) := by
          ext i
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, g]
          constructor
          · rintro ⟨x, rfl⟩
            exact Nat.lt_succ_iff.mp x.isLt
          · intro hij
            exact ⟨⟨i.val, Nat.lt_succ_of_le hij⟩, Fin.ext rfl⟩
        rw [← hrg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      linarith [Finset.card_le_card hsub_S]
    omega

private lemma blockKernel_mdl_lower_bound {m b : ℕ} (hm : 0 < m) (hb : 0 < b) {snr : ℝ}
    (hsnr : 0 < snr) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Fin m × Fin b) ℝ]
    (hker : ∀ x y, RKHS.kernel H x y 1 = blockKernel m b x y) :
    let pts : Fin (m * b) → Fin m × Fin b := finProdFinEquiv.symm
    let c : ℝ := snr / Real.sqrt m
    let fstar : H := ∑ r : Fin m, c • RKHS.kerFun H (r, ⟨0, hb⟩) 1
    let n := m * b
    kernelSNR fstar 1 = snr ∧
      (m : ℝ) / (2 * (n : ℝ)) * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) ≤
        kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) 1 := by
  intro pts c fstar n
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hn_pos : (0 : ℝ) < n := by
    dsimp only [n]
    push_cast
    exact mul_pos hm_pos hb_pos
  have hf_norm_sq : ‖fstar‖ ^ 2 = snr ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [fstar]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hker_inner : ∀ r s : Fin m,
        ⟪RKHS.kerFun H (r, ⟨0, hb⟩) 1, RKHS.kerFun H (s, ⟨0, hb⟩) 1⟫ =
          if r = s then (1 : ℝ) else 0 := fun r s ↦ by
      rw [RKHS.kerFun_inner, RKHS.kerFun_apply, hker]
      simp [blockKernel]
    simp_rw [hker_inner]
    have hsum_inner : ∀ r : Fin m,
        c * ∑ s : Fin m, c * (if s = r then (1 : ℝ) else 0) = c ^ 2 := fun r ↦ by
      rw [Finset.sum_eq_single r]
      · simp [sq]
      · intro s _ hs; simp [hs]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hsum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [c, div_pow, Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne']
  have hsnr_eq : kernelSNR fstar 1 = snr := by
    rw [kernelSNR_apply, Real.sqrt_one, div_one, ← Real.sqrt_sq (norm_nonneg fstar),
      hf_norm_sq, Real.sqrt_sq hsnr.le]
  refine ⟨hsnr_eq, ?_⟩
  set K := RKHS.sampleGramMatrix H pts
  have hK : K.PosSemidef := RKHS.sampleGramMatrix_posSemidef H pts
  have hK_eq : K = Matrix.of (fun i j ↦ blockKernel m b (pts i) (pts j)) := by
    ext i j
    change RKHS.sampleGramMatrix H pts i j = _
    rw [RKHS.sampleGramMatrix_apply, Matrix.of_apply, hker]
  have hy_const : ∀ i : Fin n, (kernelSampleEval pts fstar).ofLp i = c := by
    intro i
    rw [kernelSampleEval_apply, ← RKHS.eval_apply]
    dsimp only [fstar]
    simp only [map_sum, map_smul, smul_eq_mul, RKHS.eval_apply, RKHS.kerFun_apply, hker,
      blockKernel]
    rw [Finset.sum_eq_single (pts i).1]
    · simp
    · intro r _ hne
      simp only [hne.symm, ↓reduceIte, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hKy : K.toEuclideanLin (kernelSampleEval pts fstar) =
      (b : ℝ) • kernelSampleEval pts fstar := by
    ext i
    change (K *ᵥ (kernelSampleEval pts fstar).ofLp) i = b * (kernelSampleEval pts fstar).ofLp i
    rw [Matrix.mulVec]
    simp only [dotProduct, hy_const, hK_eq, Matrix.of_apply, blockKernel]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [pts, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hr : ∀ r : Fin m,
        ∑ _l : Fin b, (if (finProdFinEquiv.symm i).1 = r then (1 : ℝ) else 0) * c =
          (b : ℝ) * ((if (finProdFinEquiv.symm i).1 = r then (1 : ℝ) else 0) * c) := fun r ↦ by
      simp [Finset.sum_const, nsmul_eq_mul]
    simp_rw [hr, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (finProdFinEquiv.symm i).1]
    · simp
    · intro r _ hne
      simp only [hne.symm, ↓reduceIte, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hy_norm_sq : ‖kernelSampleEval pts fstar‖ ^ 2 = (b : ℝ) * snr ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, hy_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn_eq : ((m * b : ℕ) : ℝ) = (m : ℝ) * b := by push_cast; ring
    change (n : ℝ) * (c * c) = (b : ℝ) * snr ^ 2
    dsimp only [n, c]
    rw [hn_eq, ← sq, div_pow, Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne']
  have hkl_ge : ∀ lam > 0,
      (m : ℝ) * 2⁻¹ * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) ≤
        (klDiv (kernelTrueMeasure pts fstar 1) (kernelLNMLMeasure K 1 lam)).toReal := by
    intro lam hlam
    have hKlam_pos : 0 < (b : ℝ) + lam := by linarith
    have hinv_y : (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
        (kernelSampleEval pts fstar) =
        ((b : ℝ) + lam)⁻¹ • kernelSampleEval pts fstar := by
      have hposdef : (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
        (Matrix.PosDef.one.smul hlam).posSemidef_add hK
      have hu : IsUnit (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
        isUnit_iff_ne_zero.mpr hposdef.det_pos.ne'
      have hinv_mul : (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
          ((K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin
            (((b : ℝ) + lam)⁻¹ • kernelSampleEval pts fstar)) =
          ((b : ℝ) + lam)⁻¹ • kernelSampleEval pts fstar := by
        rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hu, Matrix.toLpLin_one,
          LinearMap.id_apply]
      have happly : (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin
          (((b : ℝ) + lam)⁻¹ • kernelSampleEval pts fstar) =
          kernelSampleEval pts fstar := by
        rw [map_smul, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          Matrix.toLpLin_one, LinearMap.id_apply, hKy, ← add_smul, smul_smul,
          inv_mul_cancel₀ hKlam_pos.ne', one_smul]
      rwa [happly] at hinv_mul
    have hquad_eq : ⟪kernelSampleEval pts fstar,
        (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
          (kernelSampleEval pts fstar)⟫ =
        (b : ℝ) * snr ^ 2 / ((b : ℝ) + lam) := by
      rw [hinv_y, inner_smul_right, real_inner_self_eq_norm_sq, hy_norm_sq]
      ring
    have heig_nth := blockGram_nthEigenvalue_eq hb hker
    have hsum_eig_fun : ∀ g : ℝ → ℝ,
        ∑ i : Fin n, g (hK.isHermitian.eigenvalues i) =
          (m : ℝ) * g (b : ℝ) + ((n - m : ℕ) : ℝ) * g 0 := by
      intro g
      rw [sum_eigenvalues_eq_sum_nthEigenvalue hK.isHermitian g]
      have hconv : ∑ i : Fin n, g (hK.isHermitian.nthEigenvalue i.val) =
          ∑ i : Fin n, (if i.val < m then g (b : ℝ) else g 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [heig_nth i]
        split_ifs <;> rfl
      rw [hconv]
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i : Fin n ↦ i.val < m) (fun i ↦ if i.val < m then g (b : ℝ) else g 0)
      have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m),
          if i.val < m then g (b : ℝ) else g 0) = (m : ℝ) * g (b : ℝ) := by
        have hiff : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m),
            (if i.val < m then g (b : ℝ) else g 0) = g (b : ℝ) := fun i hi ↦ by
          simp [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hiff, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hm_le_n : m ≤ n := Nat.le_mul_of_pos_right m hb
        let e : Fin m ↪ Fin n :=
          ⟨fun k ↦ ⟨k.val, lt_of_lt_of_le k.isLt hm_le_n⟩,
            fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hmap : Finset.univ.map e = Finset.univ.filter (fun i : Fin n ↦ i.val < m) := by
          ext i
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e]
          constructor
          · rintro ⟨x, rfl⟩; exact x.isLt
          · intro him; exact ⟨⟨i.val, him⟩, Fin.ext rfl⟩
        rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i.val < m)),
          if i.val < m then g (b : ℝ) else g 0) = ((n - m : ℕ) : ℝ) * g 0 := by
        have hiff : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i.val < m)),
            (if i.val < m then g (b : ℝ) else g 0) = g 0 := fun i hi ↦ by
          simp [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hiff, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hm_le_n : m ≤ n := Nat.le_mul_of_pos_right m hb
        have hadd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n ↦ i.val < m)
        have hc1 : (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = m := by
          let e : Fin m ↪ Fin n :=
            ⟨fun k ↦ ⟨k.val, lt_of_lt_of_le k.isLt hm_le_n⟩,
              fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hmap : Finset.univ.map e = Finset.univ.filter (fun i : Fin n ↦ i.val < m) := by
            ext i
            simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e]
            constructor
            · rintro ⟨x, rfl⟩; exact x.isLt
            · intro him; exact ⟨⟨i.val, him⟩, Fin.ext rfl⟩
          rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        rw [hc1, Finset.card_univ, Fintype.card_fin] at hadd
        have hc2 : (Finset.univ.filter (fun i : Fin n ↦ ¬ (i.val < m))).card = n - m := by
          omega
        rw [hc2]
      rw [← hpart, h1, h2]
    have htr_sum : ∑ i : Fin n, lam / (lam + hK.isHermitian.eigenvalues i) =
        (m : ℝ) * (lam / (lam + b)) + ((n - m : ℕ) : ℝ) * 1 := by
      rw [hsum_eig_fun (fun r ↦ lam / (lam + r)), add_zero, div_self hlam.ne']
    have hlog_sum : ∑ i : Fin n, Real.log (hK.isHermitian.eigenvalues i / lam + 1) =
        (m : ℝ) * Real.log ((b : ℝ) / lam + 1) := by
      rw [hsum_eig_fun (fun r ↦ Real.log (r / lam + 1)), zero_div, zero_add, Real.log_one,
        mul_zero, add_zero]
    rw [kernelTrueMeasure_def, toReal_klDiv_kernelLNMLMeasure hK zero_lt_one hlam, hquad_eq,
      htr_sum, hlog_sum, div_one]
    have hm_le_n : m ≤ n := Nat.le_mul_of_pos_right m hb
    have hn_m_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hm_le_n
    rw [hn_m_cast]
    have hkl_eq :
        2⁻¹ * (lam * ((b : ℝ) * snr ^ 2 / ((b : ℝ) + lam)) +
            ((m : ℝ) * (lam / (lam + b)) + ((n : ℝ) - m) * 1) +
            (m : ℝ) * Real.log ((b : ℝ) / lam + 1) - (n : ℝ)) =
          (m : ℝ) * 2⁻¹ *
            ((((b : ℝ) * snr ^ 2 / (m : ℝ) + 1) * (lam / (lam + b))) - 1 +
              Real.log (((b : ℝ) + lam) / lam)) := by
      have hb_lam_eq : ((b : ℝ) / lam + 1) = ((b : ℝ) + lam) / lam := by
        field_simp [hlam.ne']
      rw [hb_lam_eq]
      field_simp [hm_pos.ne', hKlam_pos.ne', show lam + b ≠ 0 by linarith]
      ring
    rw [hkl_eq]
    have hu_nn : 0 ≤ (b : ℝ) * snr ^ 2 / (m : ℝ) := by positivity
    have hlog_uni :
        Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) ≤
          ((b : ℝ) * snr ^ 2 / (m : ℝ) + 1) * (lam / (lam + b)) - 1 +
            Real.log (((b : ℝ) + lam) / lam) := by
      set u := (b : ℝ) * snr ^ 2 / (m : ℝ)
      have hx : 0 < (u + 1) * (lam / (lam + b)) := by positivity
      have hlu := Real.log_le_sub_one_of_pos hx
      have hdiv : (u + 1) * (lam / (lam + b)) = (1 + u) / (((b : ℝ) + lam) / lam) := by
        field_simp [hlam.ne', hKlam_pos.ne', show lam + b ≠ 0 by linarith]
        ring
      rw [hdiv, Real.log_div (by linarith) (by positivity)] at hlu
      linarith
    exact mul_le_mul_of_nonneg_left hlog_uni (by positivity)
  rw [kernelMDLComp_def, optimalRedundancy_def]
  have hlow_nn : 0 ≤ (m : ℝ) * 2⁻¹ * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) := by
    have : 0 ≤ (b : ℝ) * snr ^ 2 / (m : ℝ) := by positivity
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hinf_ge : ENNReal.ofReal ((m : ℝ) * 2⁻¹ * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ))) ≤
      ⨅ Q ∈ kernelLNMLFamily K 1, klDiv (kernelTrueMeasure pts fstar 1) Q := by
    refine le_iInf₂ fun Q hQ ↦ ?_
    rw [mem_kernelLNMLFamily_iff] at hQ
    rcases hQ with ⟨lam, hlam, rfl⟩
    have hfin : klDiv (kernelTrueMeasure pts fstar 1) (kernelLNMLMeasure K 1 lam) ≠ ⊤ := by
      rw [kernelTrueMeasure_def, kernelLNMLMeasure_eq_multivariateGaussian hK zero_lt_one hlam]
      exact klDiv_multivariateGaussian_ne_top (Matrix.PosDef.one.smul zero_lt_one)
        (((Matrix.PosDef.one.smul hlam).posSemidef_add hK).smul (div_pos zero_lt_one hlam))
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hkl_ge lam hlam)
  have hinf_ne_top : (⨅ Q ∈ kernelLNMLFamily K 1, klDiv (kernelTrueMeasure pts fstar 1) Q) ≠ ⊤ := by
    have hQ1 : kernelLNMLMeasure K 1 1 ∈ kernelLNMLFamily K 1 :=
      (mem_kernelLNMLFamily_iff K 1 _).mpr ⟨1, zero_lt_one, rfl⟩
    have hfin1 : klDiv (kernelTrueMeasure pts fstar 1) (kernelLNMLMeasure K 1 1) ≠ ⊤ := by
      rw [kernelTrueMeasure_def,
        kernelLNMLMeasure_eq_multivariateGaussian hK zero_lt_one zero_lt_one]
      exact klDiv_multivariateGaussian_ne_top (Matrix.PosDef.one.smul zero_lt_one)
        (((Matrix.PosDef.one.smul zero_lt_one).posSemidef_add hK).smul
          (div_pos zero_lt_one zero_lt_one))
    exact ne_top_of_le_ne_top hfin1 (iInf₂_le _ hQ1)
  have hropt_ge : (m : ℝ) * 2⁻¹ * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) ≤
      (⨅ Q ∈ kernelLNMLFamily K 1, klDiv (kernelTrueMeasure pts fstar 1) Q).toReal := by
    have hto := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hinf_ne_top).mpr hinf_ge
    rwa [ENNReal.toReal_ofReal hlow_nn] at hto
  have hmul := mul_le_mul_of_nonneg_left hropt_ge (inv_nonneg.mpr hn_pos.le)
  have heq_lhs : (n : ℝ)⁻¹ * ((m : ℝ) * 2⁻¹ * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ))) =
      (m : ℝ) / (2 * (n : ℝ)) * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) := by ring
  linarith

private lemma stretchedExp_counterexample_of_rkhs {m b d : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hd : 1 ≤ d) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Fin m × Fin b) ℝ]
    (hker : ∀ x y, RKHS.kernel H x y 1 = blockKernel m b x y)
    (hm_val : m = 4 ^ 6) (hb_val : b = 2 ^ 18) (hd_val : d = 6) :
    let pts : Fin (m * b) → Fin m × Fin b := finProdFinEquiv.symm
    let snr : ℝ := 64
    let fstar : H := ∑ r : Fin m, (snr / Real.sqrt m) • RKHS.kerFun H (r, ⟨0, hb⟩) 1
    (∀ x : Fin m × Fin b, RKHS.kernel H x x 1 = 1) ∧
      Real.exp 1 < kernelSNR fstar 1 ∧
      (∀ i : Fin (m * b),
        (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
          ((m * b : ℕ) : ℝ) * Real.exp (-(((i : ℝ) + 1) ^ (1 / (d : ℝ))))) ∧
      (d : ℝ) * (Real.log (((m * b : ℕ) : ℝ) * (d : ℝ) * (kernelSNR fstar 1) ^ 2)) ^ 2 /
          ((m * b : ℕ) : ℝ) <
        kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) 1 := by
  intro pts snr fstar
  subst hm_val hb_val hd_val
  obtain ⟨hsnr_eq, hmdl_ge⟩ :=
    blockKernel_mdl_lower_bound hm hb (snr := snr) (by norm_num [snr]) hker
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_⟩
  · rw [hker x x]
    simp [blockKernel]
  · rw [hsnr_eq]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num [snr])
  · intro i
    rw [blockGram_nthEigenvalue_eq hb hker i]
    split_ifs with him
    · have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp4_lt : Real.exp 4 < 81 := by
        calc
          Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          _ < 3 ^ 4 := pow_lt_pow_left₀ hexp_lt3 (Real.exp_pos 1).le (by norm_num)
          _ = 81 := by norm_num
      have hpow_le : (((i : ℝ) + 1) ^ (1 / ((6 : ℕ) : ℝ))) ≤ 4 := by
        have him_real : ((i : ℝ) + 1) ≤ (4 : ℝ) ^ 6 := by
          have : (i.val : ℝ) + 1 ≤ ((4 ^ 6 : ℕ) : ℝ) := by exact_mod_cast him
          norm_num at this ⊢
          exact this
        have hrpow := Real.rpow_le_rpow (by positivity) him_real
          (by positivity : (0 : ℝ) ≤ 1 / ((6 : ℕ) : ℝ))
        have h46 : ((4 : ℝ) ^ 6) ^ (1 / ((6 : ℕ) : ℝ)) = 4 := by
          rw [← Real.rpow_natCast (4 : ℝ) 6, ← Real.rpow_mul (by norm_num)]
          norm_num
        rwa [h46] at hrpow
      have hexp_ge : Real.exp (-4) ≤ Real.exp (-(((i : ℝ) + 1) ^ (1 / ((6 : ℕ) : ℝ)))) :=
        Real.exp_le_exp.mpr (by linarith)
      have hn_pos : (0 : ℝ) < (((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ)) := by positivity
      have hinv_le : (((4 ^ 6 : ℕ) : ℝ))⁻¹ ≤ Real.exp (-4) := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos 4) (by norm_num at hexp4_lt ⊢; linarith)
      have hb_eq : ((2 ^ 18 : ℕ) : ℝ) = ((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) * (((4 ^ 6 : ℕ) : ℝ))⁻¹ := by
        norm_num
      rw [hb_eq]
      exact mul_le_mul_of_nonneg_left (hinv_le.trans hexp_ge) hn_pos.le
    · positivity
  · rw [hsnr_eq]
    have hn_pos : (0 : ℝ) < ((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) := by positivity
    have hlog_lb : (11 : ℝ) < Real.log (1 + ((2 ^ 18 : ℕ) : ℝ) * snr ^ 2 / ((4 ^ 6 : ℕ) : ℝ)) := by
      have hexp11_lt :
          Real.exp 11 < 1 + ((2 ^ 18 : ℕ) : ℝ) * snr ^ 2 / ((4 ^ 6 : ℕ) : ℝ) := by
        have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hpow : (Real.exp 1) ^ 11 < 3 ^ 11 :=
          pow_lt_pow_left₀ hexp_lt3 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul] at hpow
        norm_num [snr] at hpow ⊢
        linarith
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 11) hexp11_lt
    have hlog_ub : Real.log (((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) * snr ^ 2) < 45 := by
      have hge_25 : (2.5 : ℝ) ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hsum
        norm_num at hsum
        linarith
      have hlt_exp45 : ((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) * snr ^ 2 < Real.exp 45 := by
        have hpow : (2.5 : ℝ) ^ 45 ≤ (Real.exp 1) ^ 45 :=
          pow_le_pow_left₀ (by norm_num) hge_25 45
        rw [← Real.exp_nat_mul] at hpow
        norm_num [snr] at hpow ⊢
        linarith
      simpa only [Real.log_exp] using Real.log_lt_log (by positivity) hlt_exp45
    have hlhs_gt : ((4 ^ 6 : ℕ) : ℝ) / (2 * ((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ)) * (11 : ℝ) <
        ((4 ^ 6 : ℕ) : ℝ) / (2 * ((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ)) *
          Real.log (1 + ((2 ^ 18 : ℕ) : ℝ) * snr ^ 2 / ((4 ^ 6 : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_left hlog_lb (by positivity)
    have hrhs_lt : ((6 : ℕ) : ℝ) *
          (Real.log (((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) * snr ^ 2)) ^ 2 /
            ((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) <
        ((6 : ℕ) : ℝ) * 45 ^ 2 / ((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) * snr ^ 2) :=
        Real.log_nonneg (by norm_num [snr])
      have hsq : (Real.log (((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) * snr ^ 2)) ^ 2 < 45 ^ 2 :=
        sq_lt_sq' (by linarith) hlog_ub
      have hnum : ((6 : ℕ) : ℝ) *
          (Real.log (((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) * snr ^ 2)) ^ 2 <
          ((6 : ℕ) : ℝ) * 45 ^ 2 := mul_lt_mul_of_pos_left hsq (by norm_num)
      exact div_lt_div_of_pos_right hnum hn_pos
    have hnum_cmp : ((6 : ℕ) : ℝ) * 45 ^ 2 / ((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ) ≤
        ((4 ^ 6 : ℕ) : ℝ) / (2 * ((4 ^ 6 * 2 ^ 18 : ℕ) : ℝ)) * (11 : ℝ) := by
      norm_num
    dsimp only [pts, fstar] at hmdl_ge ⊢
    linarith

/-- **Counterexample to stretched-exponential branch of Corollary 1
(Eq. `(32)`, `main.tex:997-999`)**:
with `d = 6`, `m = 4^6 = 4096`, `b = 2^{18}`, `n = 2^{30}`, `\mathrm{SNR} = 64 > e`, `\sigma^2 = 1`,
and the unit-diagonal block-diagonal kernel `blockKernel m b` on `Fin m × Fin b`, we have
`K(x, x) = 1` and exact eigenvalue decay `\rho_i \le n \exp(-(i + 1)^{1/6})` (with constant
`C_0 = 1`), yet
`d \log^2(n d \mathrm{SNR}^2) / n < \mathrm{MDL\text{-}COMP}(\mathbb{P}_{f^\star},
\mathcal{Q}_{\mathrm{Ridge}}^K)`. -/
theorem exists_unitDiag_stretchedExp_counterexample_to_paper_bound :
    ∃ (X H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X ℝ) (n d : ℕ) (_ : 0 < n) (_ : 1 ≤ d) (pts : Fin n → X) (fstar : H)
      (σSq : ℝ), 0 < σSq ∧
        (∀ x : X, RKHS.kernel H x x 1 = 1) ∧
        Real.exp 1 < kernelSNR fstar σSq ∧
        (∀ i : Fin n,
          (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
            (n : ℝ) * Real.exp (-(((i : ℝ) + 1) ^ (1 / (d : ℝ))))) ∧
        (d : ℝ) * (Real.log ((n : ℝ) * (d : ℝ) * (kernelSNR fstar σSq) ^ 2)) ^ 2 / (n : ℝ) <
          kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq := by
  let m : ℕ := 4 ^ 6
  let b : ℕ := 2 ^ 18
  let d : ℕ := 6
  have hm : 0 < m := by norm_num [m]
  have hb : 0 < b := by norm_num [b]
  let hk := posSemidef_blockKernel m b
  obtain ⟨h1, h2, h3, h4⟩ := @stretchedExp_counterexample_of_rkhs m b d hm hb (by norm_num [d])
    hk.KolmogorovSpace _ _ _ hk.rkhs hk.rkhs_kernel_one rfl rfl rfl
  exact ⟨Fin m × Fin b, hk.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
    hk.rkhs, m * b, d, Nat.mul_pos hm hb, by norm_num [d], finProdFinEquiv.symm, _, 1,
    zero_lt_one, h1, h2, h3, h4⟩

private lemma poly_counterexample_of_rkhs {C : ℝ} {k m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Fin m × Fin b) ℝ]
    (hker : ∀ x y, RKHS.kernel H x y 1 = blockKernel m b x y)
    (hk_gt : (64 * (max C 3 + 1) ^ 2 + 1 : ℝ) < k)
    (hm_eq : m = Nat.ceil (Real.exp (k ^ 3)) + 2) (hb_eq : b = m ^ 2) :
    let snr : ℝ := max C 3 + 1
    let pts : Fin (m * b) → Fin m × Fin b := finProdFinEquiv.symm
    let fstar : H := ∑ r : Fin m, (snr / Real.sqrt m) • RKHS.kerFun H (r, ⟨0, hb⟩) 1
    (∀ x : Fin m × Fin b, RKHS.kernel H x x 1 = 1) ∧
      C < kernelSNR fstar 1 ∧ Real.exp 1 < kernelSNR fstar 1 ∧
      (∀ i : Fin (m * b),
        (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
          (m : ℝ) * ((m * b : ℕ) : ℝ) * ((i : ℝ) + 1) ^ (-2 * (1 : ℝ))) ∧
      kernelSmoothConst 1 (kernelSNR fstar 1) *
          (Real.log (((m * b : ℕ) : ℝ) * (kernelSNR fstar 1) ^ 2) / ((m * b : ℕ) : ℝ)) ^
            ((2 : ℝ) * 1 / (1 + 2 * 1)) <
        kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) 1 := by
  intro snr pts fstar
  let T : ℝ := 64 * snr ^ 2 + 1
  have hsnr_gt_C : C < snr := lt_of_le_of_lt (le_max_left C 3) (lt_add_one _)
  have hsnr_gt_e : Real.exp 1 < snr :=
    lt_trans Real.exp_one_lt_d9 (by linarith [le_max_right C 3])
  have hsnr_pos : 0 < snr := lt_trans (Real.exp_pos 1) hsnr_gt_e
  obtain ⟨hsnr_eq, hmdl_ge⟩ := blockKernel_mdl_lower_bound hm hb hsnr_pos hker
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [hker x x]; simp [blockKernel]
  · rwa [hsnr_eq]
  · rwa [hsnr_eq]
  · intro i
    rw [blockGram_nthEigenvalue_eq hb hker i]
    split_ifs with him
    · have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hi1_le : (i : ℝ) + 1 ≤ m := by exact_mod_cast him
      have hpow_le : ((i : ℝ) + 1) ^ (2 : ℝ) ≤ (m : ℝ) ^ 2 := by
        simpa only [Real.rpow_two] using pow_le_pow_left₀ hi1_pos.le hi1_le 2
      have hinv : ((m : ℝ) ^ 2)⁻¹ ≤ ((i : ℝ) + 1) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hi1_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hi1_pos 2) hpow_le
      have hn_cast : ((m * b : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) ^ 2 := by
        rw [hb_eq]; push_cast; ring
      have hb_cast : (b : ℝ) = (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ 2) * ((m : ℝ) ^ 2)⁻¹ := by
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        rw [hb_eq]; push_cast; field_simp [hm_ne]
      rw [show (-2 * (1 : ℝ)) = -(2 : ℝ) by ring, hn_cast]
      calc
        (b : ℝ) = (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ 2) * ((m : ℝ) ^ 2)⁻¹ := hb_cast
        _ ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ 2) * ((i : ℝ) + 1) ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
    · positivity
  · rw [hsnr_eq]
    have hm_ge_exp : Real.exp ((k : ℝ) ^ 3) ≤ m := by
      rw [hm_eq]
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_add_right _ 2)
    have hk_log : (k : ℝ) ^ 3 ≤ Real.log (m : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hm_ge_exp
      rwa [Real.log_exp] at this
    have hk_ge1 : (1 : ℝ) ≤ k := by
      have : (1 : ℝ) < T := by
        have : 0 < snr ^ 2 := sq_pos_of_pos hsnr_pos
        dsimp only [T]
        linarith
      linarith [hk_gt]
    have hTk : T < (k : ℝ) := by
      dsimp only [T, snr]
      exact hk_gt
    have hm_pos : (0 : ℝ) < m := by positivity
    have hn_cast : ((m * b : ℕ) : ℝ) = (m : ℝ) ^ 3 := by rw [hb_eq]; push_cast; ring
    have hL_ge : Real.log (m : ℝ) ≤ Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) := by
      apply Real.log_le_log hm_pos
      have hm_le_b : (m : ℝ) ≤ (b : ℝ) * snr ^ 2 / (m : ℝ) := by
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        have hb_div : (b : ℝ) * snr ^ 2 / (m : ℝ) = (m : ℝ) * snr ^ 2 := by
          rw [hb_eq]; push_cast; field_simp [hm_ne]
        rw [hb_div]
        have h1_le_snr : (1 : ℝ) ≤ snr ^ 2 := by
          have : 3 < snr := lt_of_le_of_lt (le_max_right C 3) (lt_add_one _)
          nlinarith
        nlinarith
      linarith
    have hL_rhs_le : Real.log (((m * b : ℕ) : ℝ) * snr ^ 2) ≤ 4 * Real.log (m : ℝ) := by
      rw [hn_cast, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hsnr_le_m : snr ^ 2 ≤ m := by
        have hk3_ge : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
          nlinarith [sq_nonneg ((k : ℝ) - 1)]
        have hle_exp : snr ^ 2 ≤ Real.exp ((k : ℝ) ^ 3) := by
          have h1 : snr ^ 2 ≤ T := by dsimp only [T]; linarith [sq_nonneg snr]
          have h2 : T < Real.exp ((k : ℝ) ^ 3) := by
            have := Real.add_one_lt_exp (show ((k : ℝ) ^ 3) ≠ 0 by positivity)
            linarith [hTk, hk3_ge]
          exact le_trans h1 h2.le
        exact le_trans hle_exp hm_ge_exp
      have hlog_snr : Real.log (snr ^ 2) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) hsnr_le_m
      push_cast
      linarith
    have hcmp_main : kernelSmoothConst 1 snr *
          (Real.log (((m * b : ℕ) : ℝ) * snr ^ 2) / ((m * b : ℕ) : ℝ)) ^
            ((2 * (1 : ℝ)) / (1 + 2 * 1)) <
        (m : ℝ) / (2 * ((m * b : ℕ) : ℝ)) * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hb_pos : (0 : ℝ) < b := by positivity
      have hn_pos : (0 : ℝ) < ((m * b : ℕ) : ℝ) := by positivity
      have hcoeff_m : (m : ℝ) / (2 * ((m * b : ℕ) : ℝ)) = 2⁻¹ / (m : ℝ) ^ 2 := by
        rw [hn_cast]; field_simp [hm_ne]
      have hsmooth : kernelSmoothConst 1 snr = snr ^ ((2 : ℝ) / 3) := by
        rw [kernelSmoothConst_apply]
        norm_num
      have hrhs_bound :
          kernelSmoothConst 1 snr *
              (Real.log (((m * b : ℕ) : ℝ) * snr ^ 2) / ((m * b : ℕ) : ℝ)) ^
                ((2 * (1 : ℝ)) / (1 + 2 * 1)) ≤
            snr ^ ((2 : ℝ) / 3) * (4 * Real.log (m : ℝ)) ^ ((2 : ℝ) / 3) / (m : ℝ) ^ 2 := by
        rw [hsmooth]
        have h1 : Real.log (((m * b : ℕ) : ℝ) * snr ^ 2) / ((m * b : ℕ) : ℝ) ≤
            4 * Real.log (m : ℝ) / (m : ℝ) ^ 3 := by
          calc
            Real.log (((m * b : ℕ) : ℝ) * snr ^ 2) / ((m * b : ℕ) : ℝ)
              ≤ 4 * Real.log (m : ℝ) / ((m * b : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right hL_rhs_le (by positivity)
            _ = 4 * Real.log (m : ℝ) / (m : ℝ) ^ 3 := by rw [hn_cast]
        have hlog_nn : 0 ≤ Real.log (((m * b : ℕ) : ℝ) * snr ^ 2) :=
          Real.log_nonneg (by
            have h1_le_m : (1 : ℝ) ≤ m := by exact_mod_cast hm
            have h1_le_snr : (1 : ℝ) ≤ snr := by linarith [le_max_right C 3]
            have : (1 : ℝ) ≤ ((m * b : ℕ) : ℝ) := by
              rw [hn_cast]; exact one_le_pow₀ h1_le_m
            nlinarith [sq_nonneg snr])
        have hrpow := Real.rpow_le_rpow (div_nonneg hlog_nn hn_pos.le) h1
          (by norm_num : (0 : ℝ) ≤ (2 * (1 : ℝ)) / (1 + 2 * 1))
        have hexp_eq : (2 * (1 : ℝ)) / (1 + 2 * 1) = (2 : ℝ) / 3 := by norm_num
        rw [hexp_eq] at hrpow ⊢
        have hm_rpow : ((m : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul hm_pos.le]
          norm_num
        have hlog_m_nn : 0 ≤ Real.log (m : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hm)
        have hrpow' :
            (Real.log (((m * b : ℕ) : ℝ) * snr ^ 2) / ((m * b : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) ≤
              (4 * Real.log (m : ℝ)) ^ ((2 : ℝ) / 3) / (m : ℝ) ^ 2 := by
          rw [← hm_rpow, ← Real.div_rpow (by positivity) (by positivity)]
          exact hrpow
        have hmul := mul_le_mul_of_nonneg_left hrpow'
          (Real.rpow_nonneg hsnr_pos.le ((2 : ℝ) / 3))
        linarith [show snr ^ ((2 : ℝ) / 3) *
            ((4 * Real.log (m : ℝ)) ^ ((2 : ℝ) / 3) / (m : ℝ) ^ 2) =
            snr ^ ((2 : ℝ) / 3) * (4 * Real.log (m : ℝ)) ^ ((2 : ℝ) / 3) / (m : ℝ) ^ 2 by ring]
      have hlog_cube :
          snr ^ ((2 : ℝ) / 3) * (4 * Real.log (m : ℝ)) ^ ((2 : ℝ) / 3) <
            2⁻¹ * Real.log (m : ℝ) := by
        have hlog_m_pos : 0 < Real.log (m : ℝ) := by
          have : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
          linarith
        have hk_cube :
            (snr ^ ((2 : ℝ) / 3) * (4 * Real.log (m : ℝ)) ^ ((2 : ℝ) / 3)) ^ 3 <
              (2⁻¹ * Real.log (m : ℝ)) ^ 3 := by
          have h4_nn : (0 : ℝ) ≤ 4 * Real.log (m : ℝ) := by positivity
          have hl : (snr ^ ((2 : ℝ) / 3) * (4 * Real.log (m : ℝ)) ^ ((2 : ℝ) / 3)) ^ 3 =
              16 * snr ^ 2 * (Real.log (m : ℝ)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (snr ^ ((2 : ℝ) / 3)) 3,
              ← Real.rpow_natCast ((4 * Real.log (m : ℝ)) ^ ((2 : ℝ) / 3)) 3,
              ← Real.rpow_mul hsnr_pos.le, ← Real.rpow_mul h4_nn]
            norm_num
            ring
          have hr : (2⁻¹ * Real.log (m : ℝ)) ^ 3 = 8⁻¹ * (Real.log (m : ℝ)) ^ 3 := by ring
          rw [hl, hr]
          have h128 : 128 * snr ^ 2 < Real.log (m : ℝ) := by
            have hk_lt3 : (128 * snr ^ 2 : ℝ) < (k : ℝ) ^ 3 := by
              have h2T : 128 * snr ^ 2 < 2 * T := by dsimp only [T]; linarith
              have hk2 : 2 * T < (k : ℝ) ^ 3 := by
                have hsnr3 : 3 < snr := lt_of_le_of_lt (le_max_right C 3) (lt_add_one _)
                have hk_ge2 : (2 : ℝ) ≤ k := by dsimp only [T] at hTk; nlinarith
                have h2_le_k2 : 2 ≤ (k : ℝ) ^ 2 := by nlinarith
                calc
                  2 * T < 2 * (k : ℝ) := by linarith [hTk]
                  _ ≤ (k : ℝ) ^ 2 * (k : ℝ) := mul_le_mul_of_nonneg_right h2_le_k2 (by positivity)
                  _ = (k : ℝ) ^ 3 := by ring
              linarith
            linarith
          nlinarith [sq_pos_of_pos hlog_m_pos]
        exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hk_cube
      have hdiv_lt :
          snr ^ ((2 : ℝ) / 3) * (4 * Real.log (m : ℝ)) ^ ((2 : ℝ) / 3) / (m : ℝ) ^ 2 <
            (2⁻¹ * Real.log (m : ℝ)) / (m : ℝ) ^ 2 :=
        div_lt_div_of_pos_right hlog_cube (by positivity)
      have hfinal_le :
          (2⁻¹ * Real.log (m : ℝ)) / (m : ℝ) ^ 2 ≤
            (m : ℝ) / (2 * ((m * b : ℕ) : ℝ)) * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) := by
        have hmul : 2⁻¹ * Real.log (m : ℝ) ≤ 2⁻¹ * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_ge (by positivity : (0 : ℝ) ≤ 2⁻¹)
        calc
          (2⁻¹ * Real.log (m : ℝ)) / (m : ℝ) ^ 2
            ≤ (2⁻¹ * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ))) / (m : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hmul (by positivity)
          _ = (m : ℝ) / (2 * ((m * b : ℕ) : ℝ)) * Real.log (1 + (b : ℝ) * snr ^ 2 / (m : ℝ)) := by
                rw [hcoeff_m]; ring
      linarith
    exact lt_of_lt_of_le hcmp_main hmdl_ge

/-- **Counterexample to polynomial branch of Corollary 1 with `C_0`-free
`C_{\alpha, \mathrm{SNR}}` (`main.tex:1000-1006,2841-2844`)**:
for any universal threshold `C : ℝ`, there exist a genuine unit-diagonal `RKHS`, `n > 0`, `f^\star`
with `\mathrm{SNR} > C`, `\alpha = 1` (`2\alpha > 1`), and `C_0 > 0` satisfying
`\rho_i \le C_0 n (i + 1)^{-2}`, for which the paper's `C_0`-free formula `C_{\alpha, \mathrm{SNR}}
(\log(n \mathrm{SNR}^2) / n)^{2\alpha/(1+2\alpha)}` strictly underestimates `kernelMDLComp`. -/
theorem exists_unitDiag_poly_counterexample_to_unit_prefactor (C : ℝ) :
    ∃ (X H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X ℝ) (n : ℕ) (_ : 0 < n) (pts : Fin n → X) (fstar : H)
      (σSq α C₀ : ℝ), 0 < σSq ∧ 1 < 2 * α ∧ 0 < C₀ ∧
        (∀ x : X, RKHS.kernel H x x 1 = 1) ∧
        C < kernelSNR fstar σSq ∧ Real.exp 1 < kernelSNR fstar σSq ∧
        (∀ i : Fin n,
          (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
            C₀ * (n : ℝ) * ((i : ℝ) + 1) ^ (-2 * α)) ∧
        kernelSmoothConst α (kernelSNR fstar σSq) *
            (Real.log ((n : ℝ) * (kernelSNR fstar σSq) ^ 2) / (n : ℝ)) ^ (2 * α / (1 + 2 * α)) <
          kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq := by
  let snr : ℝ := max C 3 + 1
  let T : ℝ := (64 * snr ^ 2) + 1
  obtain ⟨k, hk_gt⟩ := exists_nat_gt T
  let m : ℕ := Nat.ceil (Real.exp (k ^ 3)) + 2
  have hm_pos_nat : 0 < m := by omega
  let b : ℕ := m ^ 2
  have hb_pos_nat : 0 < b := pow_pos hm_pos_nat 2
  let hk := posSemidef_blockKernel m b
  obtain ⟨h1, h2, h3, h4, h5⟩ := @poly_counterexample_of_rkhs C k m b hm_pos_nat hb_pos_nat
    hk.KolmogorovSpace _ _ _ hk.rkhs hk.rkhs_kernel_one hk_gt rfl rfl
  exact ⟨Fin m × Fin b, hk.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
    hk.rkhs, m * b, Nat.mul_pos hm_pos_nat hb_pos_nat, finProdFinEquiv.symm, _, 1, 1, (m : ℝ),
    zero_lt_one, by norm_num, by positivity, h1, h2, h3, h4, h5⟩

end KernelErrata

/-! ### 3. Appendix C.3 and Appendix C.5 Minor Proof-Display Witnesses -/

section MinorErrata

/-- Counterexample to the Appendix C.3 proof display typo (`main.tex:2462,2468`), which wrote
`\lambda \Vert \widehat{\beta} \Vert^2` instead of `\lambda \widehat{\beta}^\top K
\widehat{\beta}`: at `n = 1`, `K = !![2]`, `\beta = [1]`,
`\langle \beta, K \beta \rangle = 2 \ne 1 = \Vert \beta \Vert^2`. -/
theorem kernelRidge_penalty_ne_euclidean_sq_norm :
    let K : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let β : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    ⟪β, K.toEuclideanLin β⟫ = 2 ∧ ‖β‖ ^ 2 = 1 ∧ ⟪β, K.toEuclideanLin β⟫ ≠ ‖β‖ ^ 2 := by
  intro K β
  have h1 : ⟪β, K.toEuclideanLin β⟫ = 2 := by
    rw [PiLp.inner_apply]
    simp [K, β, Matrix.toLpLin_apply]
  have h2 : ‖β‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [β]
  refine ⟨h1, h2, by linarith⟩

/-- Witness for the Appendix C.5 omitted normalization constant (`main.tex:2716,2755`):
under `\mathcal{N}(0, I_1)`, `\mathbb{E}[\log(1 / q_\Lambda(y))]` at `n = d = 1`, `X = !![1]`,
`\Lambda = !![1]`, `\theta_\star = 0`, `\sigma^2 = 1` equals
`\frac{1}{2}(1 + \log(2\pi)) + \frac{1}{2}(\frac{1}{2} - 1 + \log 2)`, differing from the
omitted-constant display `\frac{1}{4} + \frac{1}{2} \log 2` by `\frac{1}{2} \log(2\pi) > 0`. -/
theorem expectedLinearCodeLength_ne_paper_C5_omitted_const :
    let X : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    expectedLinearCodeLength X Λ θstar 1 P =
        (4⁻¹ + 2⁻¹ * Real.log 2) + 2⁻¹ * Real.log (2 * π) ∧
      0 < 2⁻¹ * Real.log (2 * π) ∧
      expectedLinearCodeLength X Λ θstar 1 P ≠ 4⁻¹ + 2⁻¹ * Real.log 2 := by
  intro X Λ θstar P
  have hU : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ :=
    Submonoid.one_mem _
  have hX : Xᵀ * X = diagConjMatrix 1 (fun _ ↦ (1 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [X, diagConjMatrix_def, Matrix.mul_apply]
  have hΛ : Λ = diagConjMatrix 1 (fun _ ↦ (1 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [Λ, diagConjMatrix_def]
  have hP : P = multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    simp [P]
  have heq : expectedLinearCodeLength X Λ θstar 1 P =
      (4⁻¹ + 2⁻¹ * Real.log 2) + 2⁻¹ * Real.log (2 * π) := by
    rw [hP, hΛ, expectedLinearCodeLength_gaussian_diagConj hU hX (fun _ ↦ zero_lt_one) θstar
      zero_lt_one]
    simp [θstar, rotatedParam_apply]
    norm_num
    ring
  have hpos : 0 < 2⁻¹ * Real.log (2 * π) := by
    have h2pi : 1 < 2 * π := by linarith [Real.two_le_pi]
    exact mul_pos (by norm_num) (Real.log_pos h2pi)
  exact ⟨heq, hpos, by linarith⟩

end MinorErrata

end Papers.arxiv_2006_10189
