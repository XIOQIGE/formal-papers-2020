module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Thorne, "$\sigma$-Stable Matrices",
   arXiv:2012.04601, https://arxiv.org/abs/2012.04601v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04601.StabilityThreshold

/-!
# Scaling Relation $\bar{M}_0 = -D^{-1} M + I$ and Source Discrepancy Witnesses

Formalization of the scaling relation between $M_\sigma$ and $\bar{M}_0 = -D^{-1} M + I$
(`arXiv:2012.04601`, lines 116–123, citing Neutel–Thorne [4]), together with concrete matrix
witnesses documenting subtle edge cases in the preprint's statements:

1. **Matrix factorization $D \cdot \mathrm{charmatrix}(\bar{M}_0) = M_X$**:
   `diagonal_mul_charmatrix_diagInvScale` establishes the exact polynomial-matrix identity
   linking $\bar{M}_0 = -D^{-1} M + I$ and $M_\sigma$ whenever all diagonal entries $M_{k,k}$
   are nonzero.
2. **Characteristic polynomial proportionality and root equivalence**:
   - `charpoly_diagInvScale_eq_smul_charpolyCoeffPoly_zero` proves
     `(diagInvScale M).charpoly = Polynomial.C ((-1) ^ n * (∏ k, M k k)⁻¹) * charpolyCoeffPoly M 0`.
   - `charpoly_diagInvScale_eq_charpolyCoeffPoly_zero_iff` proves that the two polynomials are
     literally equal if and only if `(-1) ^ n * ∏ k, M k k = 1`.
   - `charpoly_diagInvScale_isRoot_iff` proves that $\sigma \in \mathbb{R}$ is a root of the
     characteristic polynomial of $\bar{M}_0$ if and only if $p_0(\sigma) = 0$, if and only if
     $\det(M_\sigma) = 0$.
   - `zero_mem_spectrum_diagScale_of_isRoot_charpoly_diagInvScale` (line 122): whenever $\sigma$
     is a real eigenvalue of $\bar{M}_0$ (in particular $\sigma = \lambda_{\max}(\bar{M}_0)$ when
     $\bar{M}_0$ has a real leading eigenvalue), $p_0(\sigma) = 0$ and `0` is an eigenvalue of
     $M_\sigma$.
3. **Concrete errata witnesses (`README.md#formalization-notes`)**:
   - `errata_complex_sigma_not_hurwitz_witness`: `oscillatoryThreeByThreeWitness` is
     $\sigma$-stable with threshold $\sigma_0 = 1/2 > 0$, yet complex scaling at
     $\sigma = 1 + 100i$ ($\mathrm{Re}(\sigma) = 1 > 1/2$) is not complex Hurwitz stable
     (line 68).
   - `errata_zero_top_coeff_witness`: skew-symmetric $2 \times 2$ matrix whose $(n - i)$-th
     coefficient in $p_0$ and $p_1$ vanishes (line 82).
   - `errata_even_multiplicity_no_sign_change_witness`: genuinely $\sigma$-stable $3 \times 3$
     matrix where $p_1(\sigma) = \sigma^2$ has a double real root at $\sigma = 0$ without changing
     sign (Theorem 1, ).
   - `errata_non_diagonally_dominant_sigma_stable_witness`: `oscillatoryThreeByThreeWitness` is
     $\sigma$-stable with threshold $\sigma_0 = 1/2 > 0$, yet has zero diagonal entries
     $M_{0,0} = M_{1,1} = 0$ and is never diagonally dominant for any $\sigma$ (line 92).
   - `errata_scaling_charpoly_scalar_factor_witness`: $2 \times 2$ matrix $[[-2, 1], [1, -2]]$
     where $p_0(\sigma) = 4 \cdot (diagInvScale M).charpoly(\sigma)$ differs by the factor
     $(-1)^2 \det(D) = 4 \neq 1$ while sharing the exact same roots $\pm 1/2$ (line 122).

## Main declarations

* `Papers.arxiv_2012_04601.charpoly_diagInvScale_eq_smul_charpolyCoeffPoly_zero`
* `Papers.arxiv_2012_04601.charpoly_diagInvScale_eq_charpolyCoeffPoly_zero_iff`
* `Papers.arxiv_2012_04601.charpoly_diagInvScale_isRoot_iff`
* `Papers.arxiv_2012_04601.zero_mem_spectrum_diagScale_of_isRoot_charpoly_diagInvScale`
* `Papers.arxiv_2012_04601.errata_complex_sigma_not_hurwitz_witness`
* `Papers.arxiv_2012_04601.errata_zero_top_coeff_witness`
* `Papers.arxiv_2012_04601.errata_even_multiplicity_no_sign_change_witness`
* `Papers.arxiv_2012_04601.errata_non_diagonally_dominant_sigma_stable_witness`
* `Papers.arxiv_2012_04601.errata_scaling_charpoly_scalar_factor_witness`

## Source correspondence

* `main.tex` (lines 116–123):
  `charpoly_diagInvScale_eq_smul_charpolyCoeffPoly_zero`,
  `charpoly_diagInvScale_eq_charpolyCoeffPoly_zero_iff`,
  `charpoly_diagInvScale_isRoot_iff`,
  `zero_mem_spectrum_diagScale_of_isRoot_charpoly_diagInvScale`.

## Formalization Notes

* All five source statement notes are documented in `README.md#formalization-notes` and
  verified constructively by `errata_complex_sigma_not_hurwitz_witness`,
  `errata_zero_top_coeff_witness`,
  `errata_even_multiplicity_no_sign_change_witness`,
  `errata_non_diagonally_dominant_sigma_stable_witness`, and
  `errata_scaling_charpoly_scalar_factor_witness`.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2012_04601

/-! ### 1. Characteristic Polynomial and Eigenvalue Scaling Relation for $\bar{M}_0$ -/

section ScalingRelation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma diagonal_mul_charmatrix_diagInvScale {M : Matrix ι ι ℝ}
    (hdiag : ∀ k : ι, M k k ≠ 0) :
    Matrix.diagonal (fun k ↦ Polynomial.C (M k k)) * (diagInvScale M).charmatrix =
      diagScale (M.map Polynomial.C) Polynomial.X := by
  ext1 i
  intro j
  rw [Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.charmatrix_apply_eq, diagInvScale_apply_self M (hdiag i),
      diagScale_apply_self, Matrix.map_apply, map_zero, sub_zero, mul_comm]
  · rw [Matrix.charmatrix_apply_ne _ _ _ hij, diagInvScale_apply_of_ne M hij,
      diagScale_apply_of_ne _ _ hij, Matrix.map_apply, mul_neg, ← map_mul, ← map_neg]
    congr 1
    field_simp [hdiag i]

/-- **Characteristic polynomial proportionality between $\bar{M}_0 = -D^{-1}M + I$ and $p_0$**:
when every diagonal entry of `M` is nonzero, the characteristic polynomial of `diagInvScale M`
equals `(-1) ^ Fintype.card ι * (∏ k, M k k)⁻¹` times `charpolyCoeffPoly M 0`. -/
theorem charpoly_diagInvScale_eq_smul_charpolyCoeffPoly_zero {M : Matrix ι ι ℝ}
    (hdiag : ∀ k : ι, M k k ≠ 0) :
    (diagInvScale M).charpoly =
      Polynomial.C ((-1 : ℝ) ^ Fintype.card ι * (∏ k : ι, M k k)⁻¹) *
        charpolyCoeffPoly M 0 := by
  have hdet := congrArg Matrix.det (diagonal_mul_charmatrix_diagInvScale hdiag)
  rw [Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hdet_poly : (diagScale (M.map Polynomial.C) Polynomial.X).det =
      Polynomial.C ((-1 : ℝ) ^ Fintype.card ι) * charpolyCoeffPoly M 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, charpolyCoeffPoly_def]
    simp
  have hprod_ne : (∏ k : ι, M k k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hdiag k
  have hprod_C : (∏ k : ι, Polynomial.C (M k k)) = Polynomial.C (∏ k : ι, M k k) :=
    (map_prod Polynomial.C (fun k : ι ↦ M k k) Finset.univ).symm
  rw [hprod_C, hdet_poly] at hdet
  change Polynomial.C (∏ k : ι, M k k) * (diagInvScale M).charpoly =
    Polynomial.C ((-1 : ℝ) ^ Fintype.card ι) * charpolyCoeffPoly M 0 at hdet
  calc (diagInvScale M).charpoly
      = Polynomial.C ((∏ k : ι, M k k)⁻¹ * (∏ k : ι, M k k)) * (diagInvScale M).charpoly := by
        rw [inv_mul_cancel₀ hprod_ne, map_one, one_mul]
    _ = Polynomial.C ((∏ k : ι, M k k)⁻¹) *
          (Polynomial.C (∏ k : ι, M k k) * (diagInvScale M).charpoly) := by
        rw [map_mul, mul_assoc]
    _ = Polynomial.C ((∏ k : ι, M k k)⁻¹) *
          (Polynomial.C ((-1 : ℝ) ^ Fintype.card ι) * charpolyCoeffPoly M 0) := by
        rw [hdet]
    _ = Polynomial.C ((-1 : ℝ) ^ Fintype.card ι * (∏ k : ι, M k k)⁻¹) *
          charpolyCoeffPoly M 0 := by
        rw [← mul_assoc, ← map_mul, mul_comm ((∏ k : ι, M k k)⁻¹)]

/-- When all diagonal entries of `M` are nonzero, `(diagInvScale M).charpoly` equals
`charpolyCoeffPoly M 0` as polynomials if and only if
`(-1 : ℝ) ^ Fintype.card ι * ∏ k, M k k = 1`. -/
theorem charpoly_diagInvScale_eq_charpolyCoeffPoly_zero_iff {M : Matrix ι ι ℝ}
    (hdiag : ∀ k : ι, M k k ≠ 0) :
    (diagInvScale M).charpoly = charpolyCoeffPoly M 0 ↔
      (-1 : ℝ) ^ Fintype.card ι * ∏ k : ι, M k k = 1 := by
  have hprod_ne : (∏ k : ι, M k k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hdiag k
  have hsq : (-1 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ Fintype.card ι = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [charpoly_diagInvScale_eq_smul_charpolyCoeffPoly_zero hdiag]
  constructor
  · intro heq
    have hlead := congrArg (fun q : ℝ[X] ↦ q.coeff (Fintype.card ι)) heq
    have hmon : (diagInvScale M).charpoly.coeff (Fintype.card ι) = 1 := by
      rw [← Matrix.charpoly_natDegree_eq_dim (diagInvScale M), Polynomial.coeff_natDegree]
      exact (Matrix.charpoly_monic _).leadingCoeff
    rw [charpoly_diagInvScale_eq_smul_charpolyCoeffPoly_zero hdiag] at hmon
    rw [Polynomial.coeff_C_mul] at hlead hmon
    have hcoeff_ne : (charpolyCoeffPoly M 0).coeff (Fintype.card ι) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmon
      exact zero_ne_one hmon
    have hc1 : (-1 : ℝ) ^ Fintype.card ι * (∏ k : ι, M k k)⁻¹ = 1 := by
      have hsub : ((-1 : ℝ) ^ Fintype.card ι * (∏ k : ι, M k k)⁻¹ - 1) *
          (charpolyCoeffPoly M 0).coeff (Fintype.card ι) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h1 | h2
      · linarith
      · exact absurd h2 hcoeff_ne
    have hsp : (-1 : ℝ) ^ Fintype.card ι = ∏ k : ι, M k k := by
      calc (-1 : ℝ) ^ Fintype.card ι
          = ((-1 : ℝ) ^ Fintype.card ι * (∏ k : ι, M k k)⁻¹) * ∏ k : ι, M k k := by
            rw [mul_assoc, inv_mul_cancel₀ hprod_ne, mul_one]
        _ = ∏ k : ι, M k k := by rw [hc1, one_mul]
    rw [← hsp]
    exact hsq
  · intro h1
    have hsp : (-1 : ℝ) ^ Fintype.card ι = ∏ k : ι, M k k := by
      calc (-1 : ℝ) ^ Fintype.card ι
          = (-1 : ℝ) ^ Fintype.card ι * ((-1 : ℝ) ^ Fintype.card ι * ∏ k : ι, M k k) := by
            rw [h1, mul_one]
        _ = ∏ k : ι, M k k := by rw [← mul_assoc, hsq, one_mul]
    have hc1 : (-1 : ℝ) ^ Fintype.card ι * (∏ k : ι, M k k)⁻¹ = 1 := by
      rw [hsp, mul_inv_cancel₀ hprod_ne]
    rw [hc1, map_one, one_mul]

/-- **Root equivalence between $P_{\bar{M}_0}$ and $p_0$**: when every diagonal entry of `M` is
nonzero, a real number `σ` is a root of `(diagInvScale M).charpoly` if and only if
`(charpolyCoeffPoly M 0).IsRoot σ`, if and only if `(diagScale M σ).det = 0`. -/
theorem charpoly_diagInvScale_isRoot_iff {M : Matrix ι ι ℝ} (hdiag : ∀ k : ι, M k k ≠ 0)
    (σ : ℝ) :
    (diagInvScale M).charpoly.IsRoot σ ↔ (charpolyCoeffPoly M 0).IsRoot σ := by
  have hprod_ne : (∏ k : ι, M k k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hdiag k
  have hsign_ne : (-1 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  have hc_ne : (-1 : ℝ) ^ Fintype.card ι * (∏ k : ι, M k k)⁻¹ ≠ 0 :=
    mul_ne_zero hsign_ne (inv_ne_zero hprod_ne)
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    charpoly_diagInvScale_eq_smul_charpolyCoeffPoly_zero hdiag,
    Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero]
  exact or_iff_right_of_imp fun h0 ↦ absurd h0 hc_ne

/-- **Scaling theorem (line 122)**: when every diagonal entry of `M` is nonzero, if `σ : ℝ` is a
real root of the characteristic polynomial of $\bar{M}_0 = -D^{-1}M + I$ (in particular,
$\sigma = \lambda_{\max}(\bar{M}_0)$ when the leading eigenvalue of $\bar{M}_0$ is real), then
$p_0(\sigma) = 0$, $\det(M_\sigma) = 0$, and `0` is an eigenvalue of $M_\sigma$. -/
theorem zero_mem_spectrum_diagScale_of_isRoot_charpoly_diagInvScale {M : Matrix ι ι ℝ}
    (hdiag : ∀ k : ι, M k k ≠ 0) {σ : ℝ}
    (hroot : (diagInvScale M).charpoly.IsRoot σ) :
    (charpolyCoeffPoly M 0).eval σ = 0 ∧
      (diagScale M σ).det = 0 ∧
      (0 : ℂ) ∈ spectrum ℂ (diagScale M σ).toComplex := by
  have hp0 : (charpolyCoeffPoly M 0).eval σ = 0 :=
    (charpoly_diagInvScale_isRoot_iff hdiag σ).mp hroot
  have hdet0 : (diagScale M σ).det = 0 := by
    have hmul := eval_charpolyCoeffPoly_zero M σ
    rw [hp0] at hmul
    have hsign_ne : (-1 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hmul.symm).resolve_left hsign_ne
  refine ⟨hp0, hdet0, ?_⟩
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero]
  have hchar0 : (diagScale M σ).charpoly.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← eval_charpolyCoeffPoly]
    exact hp0
  have haeval : Polynomial.aeval (algebraMap ℝ ℂ 0) (diagScale M σ).charpoly = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id, hchar0, map_zero]
  simpa using haeval

end ScalingRelation

/-! ### 2. Concrete Errata Counterexamples (`README.md#formalization-notes`) -/

section ErrataWitnesses

/-- **Errata Witness 1 (line 68)**: `oscillatoryThreeByThreeWitness` is $\sigma$-stable
(`IsSigmaStable oscillatoryThreeByThreeWitness`) with threshold $\sigma_0 = 1/2 > 0$, yet
scaling by the complex scalar $\sigma = 1 + 100i$ (whose real part $1$ exceeds $1/2$) fails
complex Hurwitz stability. -/
theorem errata_complex_sigma_not_hurwitz_witness :
    IsSigmaStable oscillatoryThreeByThreeWitness ∧
      ¬ (diagScale oscillatoryThreeByThreeWitness.toComplex
          (1 + 100 * Complex.I)).IsComplexHurwitzStable := by
  refine ⟨isSigmaStable_oscillatoryThreeByThreeWitness, ?_⟩
  have hchar :
      (diagScale oscillatoryThreeByThreeWitness.toComplex (1 + 100 * Complex.I)).charpoly =
        Polynomial.X ^ 3 + Polynomial.C ((1 : ℂ) + Complex.I * (100 : ℂ)) * Polynomial.X ^ 2 +
          Polynomial.C ((2 : ℂ) + Complex.I * (0 : ℂ)) * Polynomial.X +
          Polynomial.C ((1 : ℂ) + Complex.I * (0 : ℂ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [oscillatoryThreeByThreeWitness_def, Matrix.toComplex_real]
    ring
  rw [Matrix.isComplexHurwitzStable_fin_three_iff_of_charpoly hchar]
  norm_num

/-- **Errata Witness 2 (line 82)**: for the $2 \times 2$ skew-symmetric matrix
`M = ![![0, 1], ![-1, 0]]`, the $(2 - i)$-th coefficient of $p_i(\sigma)$ vanishes (`0`) for
both $i = 0$ and $i = 1$, refuting the parenthetical claim that the $(n - i)$-th term is
"never" absent. -/
theorem errata_zero_top_coeff_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]
    (charpolyCoeffPoly M 0).coeff 2 = 0 ∧ (charpolyCoeffPoly M 1).coeff 1 = 0 := by
  intro M
  have h0 := charpolyCoeffPoly_coeff_top M (i := 0) (by norm_num)
  have h1 := charpolyCoeffPoly_coeff_top M (i := 1) (by norm_num)
  simp only [Fintype.card_fin, Nat.sub_zero] at h0 h1
  rw [h0, h1]
  constructor
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨k, hk⟩ : s.Nonempty := by
      rw [← Finset.card_pos]
      have hcard := (Finset.mem_powersetCard.mp hs).2
      omega
    exact Finset.prod_eq_zero hk (by fin_cases k <;> simp [M])
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨k, hk⟩ : s.Nonempty := by
      rw [← Finset.card_pos]
      have hcard := (Finset.mem_powersetCard.mp hs).2
      omega
    exact Finset.prod_eq_zero hk (by fin_cases k <;> simp [M])

/-- **Errata Witness 3 (Theorem 1, )**: for the genuinely $\sigma$-stable
$3 \times 3$ matrix `M = ![![0, 1, 0], ![0, -1, 1], ![-1, 0, -1]]` (threshold
$\sigma_0 = (1/2)^{1/3} > 0$, characteristic polynomial $x^3 + 2\sigma x^2 + \sigma^2 x + 1$),
the coefficient polynomial $p_1(\sigma) = \sigma^2$ has a real root at $\sigma = 0$ of even
multiplicity (`2`), and $p_1(\sigma) \ge 0$ for all $\sigma \in \mathbb{R}$ so no sign change
occurs across $\sigma = 0$. -/
theorem errata_even_multiplicity_no_sign_change_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(0 : ℝ), 1, 0], ![0, -1, 1], ![-1, 0, -1]]
    IsSigmaStable M ∧
      (charpolyCoeffPoly M 1).IsRoot 0 ∧
      Even (Polynomial.rootMultiplicity 0 (charpolyCoeffPoly M 1)) ∧
      ∀ σ : ℝ, 0 ≤ (charpolyCoeffPoly M 1).eval σ := by
  intro M
  have hchar : ∀ σ : ℝ, (diagScale M σ).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (2 * σ) * Polynomial.X ^ 2 +
        Polynomial.C (σ ^ 2) * Polynomial.X + Polynomial.C 1 := fun σ ↦ by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [M, Polynomial.C_mul, Polynomial.C_ofNat]
    ring
  have hp1 : charpolyCoeffPoly M 1 = Polynomial.X ^ 2 := by
    apply Polynomial.funext
    intro σ
    rw [eval_charpolyCoeffPoly, hchar σ]
    simp [-map_mul, -map_pow, Polynomial.coeff_one]
  have hsigma : IsSigmaStable M := by
    let σ₀ : ℝ := (1 / 2 : ℝ) ^ (1 / 3 : ℝ)
    have hσ₀_pos : 0 < σ₀ := Real.rpow_pos_of_pos (by norm_num) _
    have hσ₀_cube : σ₀ ^ 3 = 1 / 2 := by
      dsimp [σ₀]
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    refine ⟨σ₀, hσ₀_pos, ?_, ?_⟩
    · rw [Matrix.spectralAbscissa_real_eq_sSup_charpoly, hchar σ₀]
      have hcubeC : ((σ₀ : ℂ)) ^ 3 = (1 / 2 : ℂ) := by
        have h : ((σ₀ ^ 3 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := congrArg (algebraMap ℝ ℂ) hσ₀_cube
        simpa using h
      have hset :
          {z : ℂ | Polynomial.aeval z
            (Polynomial.X ^ 3 + Polynomial.C (2 * σ₀) * Polynomial.X ^ 2 +
              Polynomial.C (σ₀ ^ 2) * Polynomial.X + Polynomial.C 1) = 0} =
            {(-2 * σ₀ : ℂ), Complex.I * (σ₀ : ℂ), -Complex.I * (σ₀ : ℂ)} := by
        ext z
        simp only [Set.mem_ofPred_eq, map_add, map_pow, map_mul, map_one, Polynomial.aeval_X,
          Polynomial.aeval_C, Complex.coe_algebraMap, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hz
          have hfac : (z + 2 * (σ₀ : ℂ)) * (z - Complex.I * (σ₀ : ℂ)) *
              (z + Complex.I * (σ₀ : ℂ)) = 0 := by
            calc (z + 2 * (σ₀ : ℂ)) * (z - Complex.I * (σ₀ : ℂ)) * (z + Complex.I * (σ₀ : ℂ))
                = z ^ 3 + 2 * (σ₀ : ℂ) * z ^ 2 - Complex.I ^ 2 * (σ₀ : ℂ) ^ 2 * z -
                    2 * Complex.I ^ 2 * (σ₀ : ℂ) ^ 3 := by ring
              _ = z ^ 3 + 2 * (σ₀ : ℂ) * z ^ 2 + (σ₀ : ℂ) ^ 2 * z + 1 := by
                rw [Complex.I_sq, hcubeC]
                ring
              _ = 0 := by push_cast at hz; exact hz
          rcases mul_eq_zero.mp hfac with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact Or.inl (by linear_combination h1)
            · exact Or.inr (Or.inl (by linear_combination h2))
          · exact Or.inr (Or.inr (by linear_combination h3))
        · rintro (rfl | rfl | rfl)
          · push_cast
            calc (-2 * (σ₀ : ℂ)) ^ 3 + 2 * (σ₀ : ℂ) * (-2 * (σ₀ : ℂ)) ^ 2 +
                  (σ₀ : ℂ) ^ 2 * (-2 * (σ₀ : ℂ)) + 1
                = -2 * (σ₀ : ℂ) ^ 3 + 1 := by ring
              _ = 0 := by rw [hcubeC]; ring
          · push_cast
            calc (Complex.I * (σ₀ : ℂ)) ^ 3 + 2 * (σ₀ : ℂ) * (Complex.I * (σ₀ : ℂ)) ^ 2 +
                  (σ₀ : ℂ) ^ 2 * (Complex.I * (σ₀ : ℂ)) + 1
                = Complex.I * (σ₀ : ℂ) ^ 3 * (Complex.I ^ 2 + 1) +
                    (2 * Complex.I ^ 2 * (σ₀ : ℂ) ^ 3 + 1) := by ring
              _ = 0 := by rw [Complex.I_sq, hcubeC]; ring
          · push_cast
            calc (-Complex.I * (σ₀ : ℂ)) ^ 3 + 2 * (σ₀ : ℂ) * (-Complex.I * (σ₀ : ℂ)) ^ 2 +
                  (σ₀ : ℂ) ^ 2 * (-Complex.I * (σ₀ : ℂ)) + 1
                = -Complex.I * (σ₀ : ℂ) ^ 3 * (Complex.I ^ 2 + 1) +
                    (2 * Complex.I ^ 2 * (σ₀ : ℂ) ^ 3 + 1) := by ring
              _ = 0 := by rw [Complex.I_sq, hcubeC]; ring
      rw [hset]
      have himg :
          Complex.re '' {(-2 * σ₀ : ℂ), Complex.I * (σ₀ : ℂ), -Complex.I * (σ₀ : ℂ)} =
            {-2 * σ₀, 0} := by
        ext x
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
          exists_eq_left]
        simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        tauto
      rw [himg, csSup_pair (-2 * σ₀ : ℝ) (0 : ℝ)]
      exact max_eq_right (by linarith)
    · intro σ hσ
      rw [← Matrix.isComplexHurwitzStable_map_real_iff]
      have hmap : (diagScale M σ).map (algebraMap ℝ ℂ) = (diagScale M σ).toComplex := by
        rw [Matrix.toComplex_real]
        rfl
      rw [hmap, diagScale_toComplex]
      have hcharC : (diagScale M.toComplex (σ : ℂ)).charpoly =
          Polynomial.X ^ 3 +
            Polynomial.C (((2 * σ : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * Polynomial.X ^ 2 +
            Polynomial.C (((σ ^ 2 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * Polynomial.X +
            Polynomial.C (((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
        rw [Matrix.charpoly, Matrix.det_fin_three]
        simp [M, Matrix.toComplex_real, Polynomial.C_mul, Polynomial.C_ofNat]
        ring
      rw [Matrix.isComplexHurwitzStable_fin_three_iff_of_charpoly hcharC]
      have hcube_gt : 1 / 2 < σ ^ 3 := by
        rw [← hσ₀_cube]
        exact pow_lt_pow_left₀ hσ (le_of_lt hσ₀_pos) (by norm_num)
      have hdet2 : 0 < (2 * σ) ^ 2 * σ ^ 2 - 2 * σ * 1 + 2 * σ * 0 * 0 - 0 ^ 2 := by
        have hpos : 0 < (2 * σ) * (2 * σ ^ 3 - 1) := mul_pos (by linarith) (by linarith)
        linarith [show (2 * σ) ^ 2 * σ ^ 2 - 2 * σ * 1 + 2 * σ * 0 * 0 - 0 ^ 2 =
          (2 * σ) * (2 * σ ^ 3 - 1) by ring]
      refine ⟨by linarith, hdet2, ?_⟩
      have hdet3 :
          0 < ((2 * σ) ^ 2 * σ ^ 2 - 2 * σ * 1 + 2 * σ * 0 * 0 - 0 ^ 2) ^ 2 * 1 :=
        mul_pos (sq_pos_of_pos hdet2) zero_lt_one
      linarith [show
        ((2 * σ) ^ 2 * σ ^ 2 - 2 * σ * 1 + 2 * σ * 0 * 0 - 0 ^ 2) ^ 2 * 1 -
          (2 * σ) ^ 2 * ((2 * σ) * 0 - 0) ^ 2 =
        ((2 * σ) ^ 2 * σ ^ 2 - 2 * σ * 1 + 2 * σ * 0 * 0 - 0 ^ 2) ^ 2 * 1 by ring]
  have hmult : Polynomial.rootMultiplicity 0 (charpolyCoeffPoly M 1) = 2 := by
    rw [hp1]
    apply le_antisymm
    · by_contra! hgt
      have hdvd :=
        (Polynomial.le_rootMultiplicity_iff (pow_ne_zero 2 Polynomial.X_ne_zero)).mp hgt
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero 2 Polynomial.X_ne_zero)
      simp at hdeg
    · exact (Polynomial.le_rootMultiplicity_iff (pow_ne_zero 2 Polynomial.X_ne_zero)).mpr (by simp)
  refine ⟨hsigma, ?_, ?_, fun σ ↦ by simp [hp1, sq_nonneg]⟩
  · simp [hp1]
  · rw [hmult]
    decide

/-- **Errata Witness 4 (line 92)**: `oscillatoryThreeByThreeWitness` is $\sigma$-stable
(`IsSigmaStable oscillatoryThreeByThreeWitness`) with stability threshold $\sigma_0 = 1/2 > 0$,
yet its diagonal entries `M 0 0 = 0` and `M 1 1 = 0` vanish so `diagScale M σ` is never strictly
diagonally dominant for any $\sigma \in \mathbb{R}$. -/
theorem errata_non_diagonally_dominant_sigma_stable_witness :
    IsSigmaStable oscillatoryThreeByThreeWitness ∧
      ∀ σ : ℝ, ¬ (∀ i : Fin 3,
        diagScale oscillatoryThreeByThreeWitness σ i i +
          (diagScale oscillatoryThreeByThreeWitness σ).offDiagRowSum i < 0) := by
  refine ⟨isSigmaStable_oscillatoryThreeByThreeWitness, fun σ hdom ↦ ?_⟩
  have h0 := hdom 0
  rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3)),
    Fin.sum_univ_three, oscillatoryThreeByThreeWitness_def] at h0
  simp at h0
  norm_num at h0

/-- **Errata Witness 5 (line 122)**: for the $2 \times 2$ matrix
`M = ![![-2, 1], ![1, -2]]`, the characteristic polynomial of $\bar{M}_0$ is $X^2 - 1/4$ while
$p_0(\sigma) = 4\sigma^2 - 1 = 4 \cdot (diagInvScale M).charpoly(\sigma)$ differs by the factor
$(-1)^2 \det(D) = 4 \neq 1$, while both vanish at the same roots $\sigma = \pm 1/2$. -/
theorem errata_scaling_charpoly_scalar_factor_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![1, -2]]
    (diagInvScale M).charpoly ≠ charpolyCoeffPoly M 0 ∧
      ((diagInvScale M).charpoly.IsRoot (1 / 2) ∧ (charpolyCoeffPoly M 0).IsRoot (1 / 2)) := by
  intro M
  have hdiag : ∀ k : Fin 2, M k k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [M]
  have hprod : (-1 : ℝ) ^ Fintype.card (Fin 2) * ∏ k : Fin 2, M k k = 4 := by
    simp [Fin.prod_univ_two, M]
    norm_num
  have hne : (diagInvScale M).charpoly ≠ charpolyCoeffPoly M 0 := by
    rw [ne_eq, charpoly_diagInvScale_eq_charpolyCoeffPoly_zero_iff hdiag, hprod]
    norm_num
  have hp0_root : (charpolyCoeffPoly M 0).IsRoot (1 / 2) := by
    rw [Polynomial.IsRoot.def, eval_charpolyCoeffPoly_zero, Fintype.card_fin, Matrix.det_fin_two]
    simp [M]
  exact ⟨hne, (charpoly_diagInvScale_isRoot_iff hdiag (1 / 2)).mpr hp0_root, hp0_root⟩

end ErrataWitnesses

end Papers.arxiv_2012_04601
