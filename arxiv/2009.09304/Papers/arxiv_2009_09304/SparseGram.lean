module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Sparse-Subset Distribution, Sample Sparse Gram Matrix, and Conditional Spectrum

This module formalizes in Lean 4 under standard Lean axioms the bounded sparse-subset distribution
and exact sample/population algebraic identities for the lower-bound construction of Vaškevičius
and Zhivotovskiy (`arXiv:2009.09304v2`):

1. **Canonical vectors, sparse supports, and lower-bound law (`badDistMeasure`)**:
   The all-ones vector `allOnesVec d`, subset indicator vectors `indicatorVec d S`, the family
   `sparseSubsets d` of subsets of `Fin d` of cardinality `Nat.sqrt d`, the dense atom
   `densePoint d = ((d : ℝ)⁻¹ • allOnesVec d, 1)`, the sparse atoms
   `sparsePoint d S = ((Real.sqrt (Real.sqrt d))⁻¹ • indicatorVec d S, 0)`, and the probability
   measure `badDistMeasure d` on `EuclideanSpace ℝ (Fin d) × ℝ`, together with almost-sure unit
   norm bounds and its latent `(Bool × SparseSupport d)` Bernoulli-uniform product coupling.
2. **Sample sparse Gram matrix and deterministic counting identities**:
   For a covariate sample `X : Fin n → EuclideanSpace ℝ (Fin d)`, the active sparse index set
   `sparseIndexSet d n X = {i | X i ≠ (d : ℝ)⁻¹ • allOnesVec d}`, the sparse Gram matrix
   `sparseGramMatrix d n X = ∑ i ∈ I, X_i X_iᵀ`, the coordinate counts vector `countsVec d n X`,
   and the centered counts noise vector `centeredCountsVec d n X`, along with `A *ᵥ 1 = v`,
   `⟪ζ, 1⟫ = 0`, `1ᵀ A 1 = |I| √d`, and `|I| d^{-1/2} ≤ A.lambdaMax`.
3. **Exact conditional expectation, spectrum, and orthogonal projection**:
   Closed-form evaluation of the uniform-subset second-moment matrix `sparseUnitExpectedGram d`
   with diagonal `d⁻¹` and off-diagonal `(d^{3/2} + d)⁻¹`, its top eigenvalue `d^{-1/2}` on
   `ℝ · 1` and minor eigenvalue `d⁻¹ - (d^{3/2} + d)⁻¹ ≥ (2 * d)⁻¹` on `1ᗮ`, and the Loewner
   projection bound `P_⊥ E₁ P_⊥ ≤ d⁻¹ • I_d`.

## Main declarations

* `Papers.arxiv_2009_09304.allOnesVec`, `Papers.arxiv_2009_09304.indicatorVec`,
  `Papers.arxiv_2009_09304.sparseSubsets`, `Papers.arxiv_2009_09304.sparseCovariate`,
  `Papers.arxiv_2009_09304.densePoint`, `Papers.arxiv_2009_09304.sparsePoint`
* `Papers.arxiv_2009_09304.badDistMeasure`,
  `Papers.arxiv_2009_09304.integral_badDistMeasure`,
  `Papers.arxiv_2009_09304.ae_badDistMeasure_norm_le_one`,
  `Papers.arxiv_2009_09304.hasLaw_latentSamplePair_badDistMeasure`
* `Papers.arxiv_2009_09304.sparseIndexSet`, `Papers.arxiv_2009_09304.sparseGramMatrix`,
  `Papers.arxiv_2009_09304.countsVec`, `Papers.arxiv_2009_09304.centeredCountsVec`,
  `Papers.arxiv_2009_09304.sparseGramMatrix_mulVec_allOnesVec`,
  `Papers.arxiv_2009_09304.inner_centeredCountsVec_allOnesVec`,
  `Papers.arxiv_2009_09304.lambdaMax_sparseGramMatrix_ge`
* `Papers.arxiv_2009_09304.sparseUnitExpectedGram`,
  `Papers.arxiv_2009_09304.avg_sparseCovariate_outer_eq`,
  `Papers.arxiv_2009_09304.lambdaMax_sparseUnitExpectedGram`,
  `Papers.arxiv_2009_09304.lambdaMin_sparseUnitExpectedGram_ge`,
  `Papers.arxiv_2009_09304.perpProjMatrix`,
  `Papers.arxiv_2009_09304.perpProjMatrix_sparseUnitExpectedGram_le`

## Source correspondence

* `main.tex` (`arXiv:2009.09304v2`):
  - Section 3, Equation (16) (lines 528–540, 886): `allOnesVec`, `indicatorVec`,
    `sparseSubsets`, `badDistMeasure`, `ae_badDistMeasure_norm_le_one`.
  - Section 4.2, Equations (32)–(34) (lines 915–945): `sparseIndexSet`, `sparseGramMatrix`,
    `countsVec`, `centeredCountsVec`, `sparseGramMatrix_mulVec_allOnesVec`,
    `inner_centeredCountsVec_allOnesVec`.
  - Section 4.2 (lines 998–1010) and Appendix D.3 (lines 1493–1583):
    `sparseUnitExpectedGram`, `avg_sparseCovariate_outer_eq`, `perpProjMatrix`.
-/

public section

noncomputable section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace unitInterval

namespace Papers.arxiv_2009_09304

/-! ### 1. Canonical Vectors, Sparse Subsets, and Rank-One Atoms -/

/-- The all-ones vector in `EuclideanSpace ℝ (Fin d)`. -/
def allOnesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

/-- Definitional unfolding of `allOnesVec`. -/
lemma allOnesVec_def (d : ℕ) :
    allOnesVec d = toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by rfl

/-- Each coordinate of `allOnesVec d` equals `1`. -/
@[simp, grind =]
lemma allOnesVec_apply (d : ℕ) (j : Fin d) : (allOnesVec d).ofLp j = 1 := by rfl

/-- The squared Euclidean norm of `allOnesVec d` equals `d`. -/
@[grind =]
lemma norm_sq_allOnesVec (d : ℕ) : ‖allOnesVec d‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- The Euclidean norm of `allOnesVec d` equals `√d`. -/
@[simp, grind =]
lemma norm_allOnesVec (d : ℕ) : ‖allOnesVec d‖ = Real.sqrt (d : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_allOnesVec]

/-- Inner product of any Euclidean vector with `allOnesVec d` equals the sum of its coordinates. -/
lemma inner_allOnesVec_right (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, allOnesVec d⟫ = ∑ j : Fin d, x.ofLp j := by
  rw [PiLp.inner_apply]
  simp

/-- Inner product of `allOnesVec d` with any Euclidean vector equals the sum of its coordinates. -/
lemma inner_allOnesVec_left (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪allOnesVec d, x⟫ = ∑ j : Fin d, x.ofLp j := by
  rw [real_inner_comm, inner_allOnesVec_right]

/-- The `{0, 1}`-indicator vector in `EuclideanSpace ℝ (Fin d)` of a finite subset
`S : Finset (Fin d)`. -/
def indicatorVec (d : ℕ) (S : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 (fun j : Fin d ↦ if j ∈ S then (1 : ℝ) else 0)

/-- Definitional unfolding of `indicatorVec`. -/
lemma indicatorVec_def (d : ℕ) (S : Finset (Fin d)) :
    indicatorVec d S = toLp 2 (fun j : Fin d ↦ if j ∈ S then (1 : ℝ) else 0) := by rfl

/-- Coordinate evaluation of `indicatorVec d S`. -/
@[simp, grind =]
lemma indicatorVec_apply (d : ℕ) (S : Finset (Fin d)) (j : Fin d) :
    (indicatorVec d S).ofLp j = if j ∈ S then 1 else 0 := by rfl

/-- The squared Euclidean norm of `indicatorVec d S` equals `S.card`. -/
@[simp, grind =]
lemma norm_sq_indicatorVec (d : ℕ) (S : Finset (Fin d)) :
    ‖indicatorVec d S‖ ^ 2 = (S.card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∀ j : Fin d, ‖(indicatorVec d S).ofLp j‖ ^ 2 = if j ∈ S then (1 : ℝ) else 0 := by
    intro j
    by_cases hj : j ∈ S <;> simp [hj]
  simp_rw [hsq]
  simp

/-- Inner product of `indicatorVec d S` with `allOnesVec d` equals `S.card`. -/
@[simp, grind =]
lemma inner_indicatorVec_allOnesVec (d : ℕ) (S : Finset (Fin d)) :
    ⟪indicatorVec d S, allOnesVec d⟫ = (S.card : ℝ) := by
  rw [inner_allOnesVec_right]
  simp

/-- Inner product of two subset indicator vectors equals the cardinality of their intersection. -/
@[simp, grind =]
lemma inner_indicatorVec_indicatorVec (d : ℕ) (S T : Finset (Fin d)) :
    ⟪indicatorVec d S, indicatorVec d T⟫ = ((S ∩ T).card : ℝ) := by
  rw [PiLp.inner_apply]
  have hmul : ∀ j : Fin d,
      inner ℝ ((indicatorVec d S).ofLp j) ((indicatorVec d T).ofLp j) =
        if j ∈ S ∩ T then (1 : ℝ) else 0 := by
    intro j
    by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [hS, hT]
  simp_rw [hmul, Finset.sum_ite_mem, Finset.univ_inter]
  simp

/-- All subsets of `Fin d` of cardinality `Nat.sqrt d`. -/
def sparseSubsets (d : ℕ) : Finset (Finset (Fin d)) :=
  (Finset.univ : Finset (Fin d)).powersetCard (Nat.sqrt d)

/-- Definitional unfolding of `sparseSubsets`. -/
lemma sparseSubsets_def (d : ℕ) :
    sparseSubsets d = (Finset.univ : Finset (Fin d)).powersetCard (Nat.sqrt d) := by rfl

/-- Membership in `sparseSubsets d` holds iff the subset has cardinality `Nat.sqrt d`. -/
@[simp, grind =]
lemma mem_sparseSubsets {d : ℕ} {S : Finset (Fin d)} :
    S ∈ sparseSubsets d ↔ S.card = Nat.sqrt d :=
  Finset.mem_powersetCard_univ

/-- Every `d : ℕ` satisfies `Nat.sqrt d ≤ d`. -/
lemma nat_sqrt_le_self (d : ℕ) : Nat.sqrt d ≤ d :=
  (Nat.le_mul_self (Nat.sqrt d)).trans (Nat.sqrt_le d)

/-- The family `sparseSubsets d` is nonempty for every `d : ℕ`. -/
lemma sparseSubsets_nonempty (d : ℕ) : (sparseSubsets d).Nonempty := by
  rw [← Finset.card_pos, sparseSubsets_def, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  exact Nat.choose_pos (nat_sqrt_le_self d)

/-- The cardinality of `sparseSubsets d` is positive for every `d : ℕ`. -/
lemma card_sparseSubsets_pos (d : ℕ) : 0 < (sparseSubsets d).card :=
  Finset.card_pos.mpr (sparseSubsets_nonempty d)

/-- Characterization of integer-square dimensions via `Nat.sqrt`. -/
lemma isSquare_iff_sq_sqrt (d : ℕ) : IsSquare d ↔ Nat.sqrt d ^ 2 = d := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [Nat.sqrt_eq, sq]
  · intro h
    exact ⟨Nat.sqrt d, by rw [← sq, h]⟩

/-- When `IsSquare d`, `Real.sqrt d` equals `(Nat.sqrt d : ℝ)`. -/
lemma real_sqrt_eq_nat_sqrt {d : ℕ} (hd : IsSquare d) :
    Real.sqrt (d : ℝ) = (Nat.sqrt d : ℝ) := by
  have hsq : (d : ℝ) = (Nat.sqrt d : ℝ) ^ 2 := by
    exact_mod_cast ((isSquare_iff_sq_sqrt d).mp hd).symm
  rw [hsq, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Scaled sparse covariate vector `d^{-1/4} • 1_S` written canonically via iterated `Real.sqrt`. -/
def sparseCovariate (d : ℕ) (S : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (Real.sqrt (d : ℝ)))⁻¹ • indicatorVec d S

/-- Definitional unfolding of `sparseCovariate`. -/
lemma sparseCovariate_def (d : ℕ) (S : Finset (Fin d)) :
    sparseCovariate d S = (Real.sqrt (Real.sqrt (d : ℝ)))⁻¹ • indicatorVec d S := by rfl

/-- Coordinate evaluation of `sparseCovariate d S`. -/
@[simp, grind =]
lemma sparseCovariate_apply (d : ℕ) (S : Finset (Fin d)) (j : Fin d) :
    (sparseCovariate d S).ofLp j =
      if j ∈ S then (Real.sqrt (Real.sqrt (d : ℝ)))⁻¹ else 0 := by
  simp [sparseCovariate, mul_ite]

/-- Squared Euclidean norm of `sparseCovariate d S`. -/
lemma norm_sq_sparseCovariate (d : ℕ) (S : Finset (Fin d)) :
    ‖sparseCovariate d S‖ ^ 2 = (Real.sqrt (d : ℝ))⁻¹ * (S.card : ℝ) := by
  rw [sparseCovariate_def, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr
    (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), norm_sq_indicatorVec]

/-- When `IsSquare d`, `1 ≤ d`, and `S ∈ sparseSubsets d`, `sparseCovariate d S` is a unit
vector. -/
lemma norm_sparseCovariate_eq_one {d : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d)
    {S : Finset (Fin d)} (hS : S ∈ sparseSubsets d) :
    ‖sparseCovariate d S‖ = 1 := by
  have hsq : ‖sparseCovariate d S‖ ^ 2 = 1 := by
    rw [norm_sq_sparseCovariate, mem_sparseSubsets.mp hS, real_sqrt_eq_nat_sqrt hd]
    have hk : (Nat.sqrt d : ℝ) ≠ 0 := by
      rw [← real_sqrt_eq_nat_sqrt hd]
      exact (Real.sqrt_pos.mpr (by exact_mod_cast hd1)).ne'
    exact inv_mul_cancel₀ hk
  nlinarith [norm_nonneg (sparseCovariate d S)]

/-- For `IsSquare d` and `S ∈ sparseSubsets d`, `‖sparseCovariate d S‖ ≤ 1` unconditionally
(including `d = 0`). -/
lemma norm_sparseCovariate_le_one {d : ℕ} (hd : IsSquare d)
    {S : Finset (Fin d)} (hS : S ∈ sparseSubsets d) :
    ‖sparseCovariate d S‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [sparseCovariate]
  · exact (norm_sparseCovariate_eq_one hd hd_pos hS).le

/-- For `4 ≤ d` with `IsSquare d` and `S ∈ sparseSubsets d`, the sparse covariate
`sparseCovariate d S` is strictly distinct from the dense covariate `(d : ℝ)⁻¹ • allOnesVec d`. -/
lemma sparseCovariate_ne_dense {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    {S : Finset (Fin d)} (hS : S ∈ sparseSubsets d) :
    sparseCovariate d S ≠ (d : ℝ)⁻¹ • allOnesVec d := by
  have hk_sq : Nat.sqrt d ^ 2 = d := (isSquare_iff_sq_sqrt d).mp hd
  have hk2 : 2 ≤ Nat.sqrt d := by
    have h4 : (2 : ℕ) ^ 2 ≤ Nat.sqrt d ^ 2 := by rw [hk_sq]; omega
    nlinarith
  have hk_lt : Nat.sqrt d < d := by
    nlinarith
  have hcard : S.card < (Finset.univ : Finset (Fin d)).card := by
    rw [mem_sparseSubsets.mp hS, Finset.card_univ, Fintype.card_fin]
    exact hk_lt
  obtain ⟨j, _, hjS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  intro heq
  have hj := congrFun (congrArg WithLp.ofLp heq) j
  simp only [sparseCovariate_apply, hjS, ↓reduceIte, PiLp.smul_apply, allOnesVec_apply,
    smul_eq_mul, mul_one] at hj
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact (inv_pos.mpr hd_pos).ne hj

/-- High-probability dense atom `((d : ℝ)⁻¹ • 1, 1)` of the lower-bound distribution. -/
def densePoint (d : ℕ) : EuclideanSpace ℝ (Fin d) × ℝ :=
  ((d : ℝ)⁻¹ • allOnesVec d, 1)

/-- Low-probability sparse atom `(d^{-1/4} • 1_S, 0)` of the lower-bound distribution. -/
def sparsePoint (d : ℕ) (S : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) × ℝ :=
  (sparseCovariate d S, 0)

@[simp, grind =]
lemma densePoint_fst (d : ℕ) : (densePoint d).1 = (d : ℝ)⁻¹ • allOnesVec d := by rfl

@[simp, grind =]
lemma densePoint_snd (d : ℕ) : (densePoint d).2 = 1 := by rfl

@[simp, grind =]
lemma sparsePoint_fst (d : ℕ) (S : Finset (Fin d)) :
    (sparsePoint d S).1 = sparseCovariate d S := by rfl

@[simp, grind =]
lemma sparsePoint_snd (d : ℕ) (S : Finset (Fin d)) : (sparsePoint d S).2 = 0 := by rfl

/-! ### 2. The Bounded Lower-Bound Distribution (`badDistMeasure`) and Latent Coupling -/

/-- Bernoulli sparse-branch weight `d^{-1/2} ∈ [0, 1]` bundled in `unitInterval`. -/
def sparseWeight (d : ℕ) : I :=
  ⟨(Real.sqrt (d : ℝ))⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _), by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact inv_le_one_of_one_le₀ (by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hd))⟩

@[simp, grind =]
lemma coe_sparseWeight (d : ℕ) : (sparseWeight d : ℝ) = (Real.sqrt (d : ℝ))⁻¹ := by rfl

/-- The bounded covariate-response probability measure on `EuclideanSpace ℝ (Fin d) × ℝ`:
with probability `1 - d^{-1/2}` it outputs `((d : ℝ)⁻¹ • 1, 1)`, and with probability `d^{-1/2}`
it outputs `(d^{-1/4} • 1_S, 0)` for `S` uniform on `sparseSubsets d`. -/
def badDistMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ENNReal.ofReal (1 - (Real.sqrt (d : ℝ))⁻¹) • Measure.dirac (densePoint d) +
    ENNReal.ofReal (Real.sqrt (d : ℝ))⁻¹ •
      (((sparseSubsets d).card : ℝ≥0∞)⁻¹ •
        ∑ S ∈ sparseSubsets d, Measure.dirac (sparsePoint d S))

/-- Definitional unfolding of `badDistMeasure`. -/
lemma badDistMeasure_def (d : ℕ) :
    badDistMeasure d =
      ENNReal.ofReal (1 - (Real.sqrt (d : ℝ))⁻¹) • Measure.dirac (densePoint d) +
        ENNReal.ofReal (Real.sqrt (d : ℝ))⁻¹ •
          (((sparseSubsets d).card : ℝ≥0∞)⁻¹ •
            ∑ S ∈ sparseSubsets d, Measure.dirac (sparsePoint d S)) := by rfl

/-- `badDistMeasure d` is a probability measure for every dimension `d : ℕ`. -/
instance isProbabilityMeasure_badDistMeasure (d : ℕ) :
    IsProbabilityMeasure (badDistMeasure d) := by
  constructor
  rw [badDistMeasure_def]
  have hp0 : 0 ≤ (Real.sqrt (d : ℝ))⁻¹ := (sparseWeight d).2.1
  have hp1 : (Real.sqrt (d : ℝ))⁻¹ ≤ 1 := (sparseWeight d).2.2
  have hcard_ne : ((sparseSubsets d).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_sparseSubsets_pos d).ne'
  simp only [add_apply, smul_apply, _root_.sum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.inv_mul_cancel hcard_ne (ENNReal.natCast_ne_top _), mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- Every function into a normed space is Bochner integrable under `badDistMeasure d`. -/
lemma integrable_badDistMeasure {E : Type*} [NormedAddCommGroup E]
    (d : ℕ) (f : EuclideanSpace ℝ (Fin d) × ℝ → E) :
    Integrable f (badDistMeasure d) := by
  rw [badDistMeasure_def]
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine Integrable.smul_measure ?_ (by simp [(card_sparseSubsets_pos d).ne'])
    exact integrable_finsetSum_measure.mpr fun S _ ↦ integrable_dirac (by simp)

/-- Exact closed-form Bochner integral against `badDistMeasure d`. -/
theorem integral_badDistMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (d : ℕ) (f : EuclideanSpace ℝ (Fin d) × ℝ → E) :
    ∫ z, f z ∂badDistMeasure d =
      (1 - (Real.sqrt (d : ℝ))⁻¹) • f (densePoint d) +
        (Real.sqrt (d : ℝ))⁻¹ •
          (((sparseSubsets d).card : ℝ)⁻¹ • ∑ S ∈ sparseSubsets d, f (sparsePoint d S)) := by
  have hint_sum : Integrable f (∑ S ∈ sparseSubsets d, Measure.dirac (sparsePoint d S)) :=
    integrable_finsetSum_measure.mpr fun S _ ↦ integrable_dirac (by simp)
  rw [badDistMeasure_def, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((hint_sum.smul_measure (by simp [(card_sparseSubsets_pos d).ne'])).smul_measure
      ENNReal.ofReal_ne_top)]
  have hp0 : 0 ≤ (Real.sqrt (d : ℝ))⁻¹ := (sparseWeight d).2.1
  have hp1 : (Real.sqrt (d : ℝ))⁻¹ ≤ 1 := (sparseWeight d).2.2
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun S _ ↦ integrable_dirac (by simp))]
  simp_rw [integral_dirac]

/-- Almost-sure support decomposition of `badDistMeasure d`. -/
lemma ae_badDistMeasure_cases (d : ℕ) :
    ∀ᵐ z ∂badDistMeasure d,
      z = densePoint d ∨ ∃ S ∈ sparseSubsets d, z = sparsePoint d S := by
  rw [badDistMeasure_def, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure (by simp) _, ?_⟩
  refine Measure.ae_smul_measure (Measure.ae_smul_measure ?_ _) _
  rw [ae_finsetSum_measure_iff]
  intro S hS
  have hmem : sparsePoint d S ∈
      {z : EuclideanSpace ℝ (Fin d) × ℝ |
        z = densePoint d ∨ ∃ T ∈ sparseSubsets d, z = sparsePoint d T} :=
    Or.inr ⟨S, hS, rfl⟩
  simpa using hmem

/-- Under `badDistMeasure d` with `IsSquare d`, both `‖X‖ ≤ 1` and `|Y| ≤ 1` hold almost surely
(corresponding to boundedness parameters `m = 1` and `r = 1`). -/
theorem ae_badDistMeasure_norm_le_one {d : ℕ} (hd : IsSquare d) :
    ∀ᵐ z ∂badDistMeasure d, ‖z.1‖ ≤ 1 ∧ |z.2| ≤ 1 := by
  filter_upwards [ae_badDistMeasure_cases d] with z hz
  rcases hz with rfl | ⟨S, hS, rfl⟩
  · refine ⟨?_, by simp⟩
    simp only [densePoint_fst, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)),
      norm_allOnesVec]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp
    · have h1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hd_pos)
      have hsq : (d : ℝ)⁻¹ * Real.sqrt (d : ℝ) = (Real.sqrt (d : ℝ))⁻¹ := by
        have hd_ne : Real.sqrt (d : ℝ) ≠ 0 := by linarith
        have hd_pos' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        field_simp [hd_pos'.ne', hd_ne]
        exact Real.sq_sqrt (Nat.cast_nonneg d)
      rw [hsq]
      exact inv_le_one_of_one_le₀ h1
  · exact ⟨norm_sparseCovariate_le_one hd hS, by simp⟩

/-- Paper-local discrete carrier of subsets of `Fin d` of cardinality `Nat.sqrt d`, equipped with
its discrete measurable space for product-measure coupling. -/
structure SparseSupport (d : ℕ) where
  /-- Underlying subset of `Fin d`. -/
  support : Finset (Fin d)
  /-- Cardinality equals `Nat.sqrt d`. -/
  card_eq : support.card = Nat.sqrt d
  deriving DecidableEq

/-- Extensionality for `SparseSupport d`. -/
@[ext]
lemma SparseSupport.ext {d : ℕ} {u v : SparseSupport d} (h : u.support = v.support) : u = v := by
  cases u; cases v; congr

/-- Canonical equivalence between `SparseSupport d` and `{S // S ∈ sparseSubsets d}`. -/
def sparseSupportEquiv (d : ℕ) : SparseSupport d ≃ {S : Finset (Fin d) // S ∈ sparseSubsets d} where
  toFun u := ⟨u.support, mem_sparseSubsets.mpr u.card_eq⟩
  invFun S := ⟨S.1, mem_sparseSubsets.mp S.2⟩
  left_inv u := by cases u; rfl
  right_inv S := by cases S; rfl

instance instFintypeSparseSupport (d : ℕ) : Fintype (SparseSupport d) :=
  Fintype.ofEquiv {S : Finset (Fin d) // S ∈ sparseSubsets d} (sparseSupportEquiv d).symm

instance instNonemptySparseSupport (d : ℕ) : Nonempty (SparseSupport d) :=
  let ⟨S, hS⟩ := sparseSubsets_nonempty d
  ⟨⟨S, mem_sparseSubsets.mp hS⟩⟩

instance instMeasurableSpaceSparseSupport (d : ℕ) : MeasurableSpace (SparseSupport d) := ⊤

instance instDiscreteMeasurableSpaceSparseSupport (d : ℕ) :
    DiscreteMeasurableSpace (SparseSupport d) := inferInstance

lemma card_sparseSupport (d : ℕ) :
    Fintype.card (SparseSupport d) = (sparseSubsets d).card := by
  rw [Fintype.card_congr (sparseSupportEquiv d), Fintype.card_coe]

/-- Uniform probability measure on `SparseSupport d`. -/
def uniformSparseSupport (d : ℕ) : Measure (SparseSupport d) :=
  Measure.uniformOfFinset (Finset.univ : Finset (SparseSupport d))

instance isProbabilityMeasure_uniformSparseSupport (d : ℕ) :
    IsProbabilityMeasure (uniformSparseSupport d) :=
  TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ

/-- Map taking a latent pair `(b, u) : Bool × SparseSupport d` to `(X, Y)` under the lower-bound
construction. -/
def latentSamplePair (d : ℕ) (ω : Bool × SparseSupport d) : EuclideanSpace ℝ (Fin d) × ℝ :=
  if ω.1 then sparsePoint d ω.2.support else densePoint d

@[simp, grind =]
lemma latentSamplePair_true (d : ℕ) (u : SparseSupport d) :
    latentSamplePair d (true, u) = sparsePoint d u.support := by rfl

@[simp, grind =]
lemma latentSamplePair_false (d : ℕ) (u : SparseSupport d) :
    latentSamplePair d (false, u) = densePoint d := by rfl

/-- Pushing forward the product measure `Ber(true, false, sparseWeight d) × uniformSparseSupport d`
by `latentSamplePair d` yields `badDistMeasure d`. -/
theorem hasLaw_latentSamplePair_badDistMeasure (d : ℕ) :
    HasLaw (latentSamplePair d) (badDistMeasure d)
      ((Ber(true, false, sparseWeight d)).prod (uniformSparseSupport d)) := by
  have hm : Measurable (latentSamplePair d) := Measurable.of_discrete
  refine ⟨hm.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have hcount_b : ∀ f : Bool → ℝ≥0∞,
      ∫⁻ b, f b ∂Ber(true, false, sparseWeight d) =
        ENNReal.ofReal (Real.sqrt (d : ℝ))⁻¹ * f true +
          ENNReal.ofReal (1 - (Real.sqrt (d : ℝ))⁻¹) * f false := by
    intro f
    rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac, ENNReal.smul_def,
      ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    have h1 : (ENNReal.ofNNReal (unitInterval.toNNReal (sparseWeight d)) : ℝ≥0∞) =
        ENNReal.ofReal (Real.sqrt (d : ℝ))⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    have h2 : (ENNReal.ofNNReal (unitInterval.toNNReal (unitInterval.symm (sparseWeight d))) :
        ℝ≥0∞) = ENNReal.ofReal (1 - (Real.sqrt (d : ℝ))⁻¹) := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    rw [h1, h2]
  rw [hcount_b]
  have hfalse : uniformSparseSupport d (Prod.mk false ⁻¹' (latentSamplePair d ⁻¹' s)) =
      Measure.dirac (densePoint d) s := by
    by_cases hd_mem : densePoint d ∈ s
    · have hpre : Prod.mk false ⁻¹' (latentSamplePair d ⁻¹' s) = Set.univ := by
        ext u; simp [latentSamplePair, hd_mem]
      rw [hpre, measure_univ, Measure.dirac_apply' _ hs, Set.indicator_of_mem hd_mem, Pi.one_apply]
    · have hpre : Prod.mk false ⁻¹' (latentSamplePair d ⁻¹' s) = ∅ := by
        ext u; simp [latentSamplePair, hd_mem]
      rw [hpre, measure_empty, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hd_mem]
  have htrue : uniformSparseSupport d (Prod.mk true ⁻¹' (latentSamplePair d ⁻¹' s)) =
      ((sparseSubsets d).card : ℝ≥0∞)⁻¹ *
        ∑ S ∈ sparseSubsets d, Measure.dirac (sparsePoint d S) s := by
    rw [uniformSparseSupport, Measure.uniformOfFinset, _root_.sum_apply]
    simp only [smul_apply, Finset.card_univ, card_sparseSupport, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [← (sparseSupportEquiv d).symm.sum_comp
      (fun u : SparseSupport d ↦ Measure.dirac u (Prod.mk true ⁻¹' (latentSamplePair d ⁻¹' s))),
      Finset.univ_eq_attach, ← Finset.sum_attach (sparseSubsets d)
        (fun S ↦ Measure.dirac (sparsePoint d S) s)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hmem : sparsePoint d S.1 ∈ s <;>
      simp [sparseSupportEquiv, latentSamplePair, Measure.dirac_apply' _ hs,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, hmem]
  rw [hfalse, htrue, add_comm, badDistMeasure_def]
  simp [_root_.sum_apply, smul_eq_mul]

/-! ### 3. Sparse Sample Quantities and Deterministic Identities -/

/-- The active index set `I(X) = {i : Fin n | X i ≠ d⁻¹ • 1}` of non-dense sample covariates. -/
def sparseIndexSet (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ X i ≠ (d : ℝ)⁻¹ • allOnesVec d

/-- Definitional unfolding of `sparseIndexSet`. -/
lemma sparseIndexSet_def (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    sparseIndexSet d n X = Finset.univ.filter fun i : Fin n ↦ X i ≠ (d : ℝ)⁻¹ • allOnesVec d := by
  rfl

@[simp, grind =]
lemma mem_sparseIndexSet {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n} :
    i ∈ sparseIndexSet d n X ↔ X i ≠ (d : ℝ)⁻¹ • allOnesVec d :=
  Finset.mem_filter_univ i

/-- Unnormalized sparse Gram matrix `A(X) = ∑ i ∈ I(X), X_i X_iᵀ`. -/
def sparseGramMatrix (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i ∈ sparseIndexSet d n X, Matrix.vecMulVec (X i).ofLp (X i).ofLp

/-- Definitional unfolding of `sparseGramMatrix`. -/
lemma sparseGramMatrix_def (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    sparseGramMatrix d n X =
      ∑ i ∈ sparseIndexSet d n X, Matrix.vecMulVec (X i).ofLp (X i).ofLp := by rfl

private lemma mulVec_vecMulVec_self {d : ℕ} (v x : Fin d → ℝ) :
    Matrix.vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isSymm_vecMulVec_self {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.vecMulVec v v).IsSymm := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

private lemma posSemidef_vecMulVec_self {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_vecMulVec_self v)) fun x ↦ ?_
  rw [star_trivial, mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, dotProduct_comm x v]
  exact mul_self_nonneg (v ⬝ᵥ x)

/-- `sparseGramMatrix d n X` is always symmetric. -/
lemma isSymm_sparseGramMatrix (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sparseGramMatrix d n X).IsSymm := by
  classical
  rw [sparseGramMatrix_def]
  induction sparseIndexSet d n X using Finset.induction with
  | empty => exact Matrix.isSymm_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (isSymm_vecMulVec_self _).add ih

/-- `sparseGramMatrix d n X` is always positive semidefinite. -/
lemma posSemidef_sparseGramMatrix (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sparseGramMatrix d n X).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_vecMulVec_self (X i).ofLp

/-- Because `sparseGramMatrix d n X` is symmetric positive semidefinite, it is positive definite
if and only if it is invertible (`IsUnit`). -/
lemma posDef_sparseGramMatrix_iff_isUnit (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sparseGramMatrix d n X).PosDef ↔ IsUnit (sparseGramMatrix d n X) :=
  (posSemidef_sparseGramMatrix d n X).posDef_iff_isUnit

/-- Coordinate counts vector `v` defined by `v_j = A_{j, j} * √d`. -/
def countsVec (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun j : Fin d ↦ sparseGramMatrix d n X j j * Real.sqrt (d : ℝ)

/-- Definitional unfolding of `countsVec`. -/
lemma countsVec_def (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    countsVec d n X =
      toLp 2 fun j : Fin d ↦ sparseGramMatrix d n X j j * Real.sqrt (d : ℝ) := by rfl

@[simp, grind =]
lemma countsVec_apply (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (countsVec d n X).ofLp j = sparseGramMatrix d n X j j * Real.sqrt (d : ℝ) := by rfl

/-- Centered counts vector `ζ = v - |I| * d^{-1/2} • 1`. -/
def centeredCountsVec (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  countsVec d n X - (((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹) • allOnesVec d

/-- Definitional unfolding of `centeredCountsVec`. -/
lemma centeredCountsVec_def (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    centeredCountsVec d n X =
      countsVec d n X -
        (((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹) • allOnesVec d := by rfl

@[simp, grind =]
lemma centeredCountsVec_apply (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (centeredCountsVec d n X).ofLp j =
      (countsVec d n X).ofLp j -
        ((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := by
  simp [centeredCountsVec]

/-- Decomposition `v = |I| d^{-1/2} • 1 + ζ`. -/
lemma countsVec_eq_add_centeredCountsVec (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    countsVec d n X =
      (((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹) • allOnesVec d +
        centeredCountsVec d n X := by
  simp [centeredCountsVec]

/-- Rank-one action `(u_S u_Sᵀ) *ᵥ 1 = 1_S` for `S ∈ sparseSubsets d` when `IsSquare d`
(`1 ≤ d`). -/
lemma vecMulVec_sparseCovariate_mulVec_allOnesVec {d : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d)
    {S : Finset (Fin d)} (hS : S ∈ sparseSubsets d) :
    Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp *ᵥ
        (allOnesVec d).ofLp =
      (indicatorVec d S).ofLp := by
  rw [mulVec_vecMulVec_self]
  ext j
  rw [Pi.smul_apply, smul_eq_mul, sparseCovariate_apply, indicatorVec_apply]
  have hdot : (sparseCovariate d S).ofLp ⬝ᵥ (allOnesVec d).ofLp =
      Real.sqrt (Real.sqrt (d : ℝ)) := by
    simp only [dotProduct, sparseCovariate_apply, allOnesVec_apply, mul_one,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [mem_sparseSubsets.mp hS, ← real_sqrt_eq_nat_sqrt hd]
    have hpos : 0 < Real.sqrt (Real.sqrt (d : ℝ)) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hd1))
    nth_rw 1 [← Real.sq_sqrt (Real.sqrt_nonneg (d : ℝ))]
    rw [sq, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  rw [hdot]
  have hpos : Real.sqrt (Real.sqrt (d : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hd1))).ne'
  by_cases hj : j ∈ S <;> simp [hj, hpos]

/-- Deterministic identity `A *ᵥ 1 = v` whenever every active sample point in `I(X)` is a sparse
covariate `sparseCovariate d S` with `S ∈ sparseSubsets d`. -/
theorem sparseGramMatrix_mulVec_allOnesVec {d n : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i ∈ sparseIndexSet d n X, ∃ S ∈ sparseSubsets d, X i = sparseCovariate d S) :
    sparseGramMatrix d n X *ᵥ (allOnesVec d).ofLp = (countsVec d n X).ofLp := by
  ext j
  rw [countsVec_apply, sparseGramMatrix_def, Matrix.sum_mulVec, Finset.sum_apply,
    Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨S, hS, hXi⟩ := hX i hi
  rw [hXi]
  have h1 := congrFun (vecMulVec_sparseCovariate_mulVec_allOnesVec hd hd1 hS) j
  rw [h1, Matrix.vecMulVec_apply, sparseCovariate_apply, indicatorVec_apply]
  have hpos : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd1)).ne'
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    rw [← sq, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), inv_mul_cancel₀ hpos]
  · simp [hj]

/-- Deterministic orthogonality `⟪ζ, 1⟫ = 0` between the centered counts noise vector `ζ` and the
all-ones vector `1`. -/
theorem inner_centeredCountsVec_allOnesVec {d n : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i ∈ sparseIndexSet d n X, ∃ S ∈ sparseSubsets d, X i = sparseCovariate d S) :
    ⟪centeredCountsVec d n X, allOnesVec d⟫ = 0 := by
  rw [centeredCountsVec_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, norm_sq_allOnesVec, inner_allOnesVec_right]
  have hsum : ∑ j : Fin d, (countsVec d n X).ofLp j =
      ((sparseIndexSet d n X).card : ℝ) * Real.sqrt (d : ℝ) := by
    have hmul := sparseGramMatrix_mulVec_allOnesVec hd hd1 hX
    simp_rw [← hmul, sparseGramMatrix_def, Matrix.sum_mulVec, Finset.sum_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ i ∈ sparseIndexSet d n X,
        ∑ j : Fin d, (Matrix.vecMulVec (X i).ofLp (X i).ofLp *ᵥ (allOnesVec d).ofLp) j =
          Real.sqrt (d : ℝ) := by
      intro i hi
      obtain ⟨S, hS, hXi⟩ := hX i hi
      rw [hXi]
      simp_rw [congrFun (vecMulVec_sparseCovariate_mulVec_allOnesVec hd hd1 hS) _]
      simp [mem_sparseSubsets.mp hS, real_sqrt_eq_nat_sqrt hd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hpos : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd1)).ne'
  calc ((sparseIndexSet d n X).card : ℝ) * Real.sqrt (d : ℝ) -
        ((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹ * (d : ℝ)
      = ((sparseIndexSet d n X).card : ℝ) * Real.sqrt (d : ℝ) -
        ((sparseIndexSet d n X).card : ℝ) *
          ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg d), mul_assoc]
    _ = 0 := by rw [← mul_assoc (Real.sqrt (d : ℝ))⁻¹, inv_mul_cancel₀ hpos, one_mul, sub_self]

/-- Dot-product form `(centeredCountsVec d n X).ofLp ⬝ᵥ (allOnesVec d).ofLp = 0`. -/
lemma dotProduct_centeredCountsVec_allOnesVec {d n : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i ∈ sparseIndexSet d n X, ∃ S ∈ sparseSubsets d, X i = sparseCovariate d S) :
    (centeredCountsVec d n X).ofLp ⬝ᵥ (allOnesVec d).ofLp = 0 := by
  have h := inner_centeredCountsVec_allOnesVec hd hd1 hX
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h

/-- Exact quadratic form `1ᵀ A 1 = |I| √d`. -/
lemma allOnesVec_dotProduct_sparseGramMatrix {d n : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i ∈ sparseIndexSet d n X, ∃ S ∈ sparseSubsets d, X i = sparseCovariate d S) :
    (allOnesVec d).ofLp ⬝ᵥ (sparseGramMatrix d n X *ᵥ (allOnesVec d).ofLp) =
      ((sparseIndexSet d n X).card : ℝ) * Real.sqrt (d : ℝ) := by
  rw [sparseGramMatrix_mulVec_allOnesVec hd hd1 hX, countsVec_eq_add_centeredCountsVec]
  have hadd : ((((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹) • allOnesVec d +
      centeredCountsVec d n X).ofLp =
      (((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹) • (allOnesVec d).ofLp +
        (centeredCountsVec d n X).ofLp := rfl
  rw [hadd, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (allOnesVec d).ofLp (centeredCountsVec d n X).ofLp,
    dotProduct_centeredCountsVec_allOnesVec hd hd1 hX, add_zero]
  have hall : (allOnesVec d).ofLp ⬝ᵥ (allOnesVec d).ofLp = (d : ℝ) := by
    simp [dotProduct]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hpos : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  rw [hall]
  calc ((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹ * (d : ℝ)
      = ((sparseIndexSet d n X).card : ℝ) *
          ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg d), mul_assoc]
    _ = ((sparseIndexSet d n X).card : ℝ) * Real.sqrt (d : ℝ) := by
        rw [← mul_assoc (Real.sqrt (d : ℝ))⁻¹, inv_mul_cancel₀ hpos, one_mul]

/-- Deterministic Rayleigh-quotient lower bound `|I| d^{-1/2} ≤ A.lambdaMax`. -/
theorem lambdaMax_sparseGramMatrix_ge {d n : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i ∈ sparseIndexSet d n X, ∃ S ∈ sparseSubsets d, X i = sparseCovariate d S) :
    ((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹ ≤
      (sparseGramMatrix d n X).lambdaMax := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  have hAsymm := isSymm_sparseGramMatrix d n X
  have hle : sparseGramMatrix d n X ≤ (sparseGramMatrix d n X).lambdaMax • 1 :=
    (hAsymm.lambdaMax_le_iff_le_smul_one _).mp le_rfl
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (allOnesVec d).ofLp
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
  rw [allOnesVec_dotProduct_sparseGramMatrix hd hd1 hX] at hq
  have hall : (allOnesVec d).ofLp ⬝ᵥ (allOnesVec d).ofLp = (d : ℝ) := by simp [dotProduct]
  rw [hall] at hq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hdiv := (div_le_iff₀ hd_pos).mpr hq
  have hsimp : ((sparseIndexSet d n X).card : ℝ) * Real.sqrt (d : ℝ) / (d : ℝ) =
      ((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := by
    field_simp [hd_pos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg d)]
  rwa [hsimp] at hdiv

/-! ### 4. Exact Conditional Expectation, Spectrum, and Orthogonal Projection -/

/-- Off-diagonal expected entry `(d^{3/2} + d)⁻¹ = (d * √d + d)⁻¹` of a single uniform sparse
rank-one outer product. -/
def sparseOffDiagEntry (d : ℕ) : ℝ :=
  ((d : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ))⁻¹

/-- Definitional unfolding of `sparseOffDiagEntry`. -/
lemma sparseOffDiagEntry_def (d : ℕ) :
    sparseOffDiagEntry d = ((d : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ))⁻¹ := by rfl

/-- Expected single-observation Gram matrix
`E₁(d) = (d⁻¹ - (d^{3/2} + d)⁻¹) I_d + (d^{3/2} + d)⁻¹ 1 1ᵀ`
for a uniform draw from `sparseSubsets d`. -/
def sparseUnitExpectedGram (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ((d : ℝ)⁻¹ - sparseOffDiagEntry d) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    sparseOffDiagEntry d • Matrix.vecMulVec (allOnesVec d).ofLp (allOnesVec d).ofLp

/-- Definitional unfolding of `sparseUnitExpectedGram`. -/
lemma sparseUnitExpectedGram_def (d : ℕ) :
    sparseUnitExpectedGram d =
      ((d : ℝ)⁻¹ - sparseOffDiagEntry d) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        sparseOffDiagEntry d • Matrix.vecMulVec (allOnesVec d).ofLp (allOnesVec d).ofLp := by rfl

/-- Diagonal entry of `sparseUnitExpectedGram d` equals `d⁻¹`. -/
@[simp, grind =]
lemma sparseUnitExpectedGram_apply_diag (d : ℕ) (j : Fin d) :
    sparseUnitExpectedGram d j j = (d : ℝ)⁻¹ := by
  simp [sparseUnitExpectedGram, Matrix.vecMulVec_apply]

/-- Off-diagonal entry of `sparseUnitExpectedGram d` equals `sparseOffDiagEntry d`. -/
lemma sparseUnitExpectedGram_apply_offDiag {d : ℕ} {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂) :
    sparseUnitExpectedGram d j₁ j₂ = sparseOffDiagEntry d := by
  simp [sparseUnitExpectedGram, hne, Matrix.vecMulVec_apply]

/-- `sparseUnitExpectedGram d` is symmetric. -/
lemma isSymm_sparseUnitExpectedGram (d : ℕ) : (sparseUnitExpectedGram d).IsSymm :=
  (Matrix.isSymm_one.smul _).add ((isSymm_vecMulVec_self _).smul _)

private lemma sq_dotProduct_allOnesVec_le {d : ℕ} (x : Fin d → ℝ) :
    ((allOnesVec d).ofLp ⬝ᵥ x) ^ 2 ≤ (d : ℝ) * (x ⬝ᵥ x) := by
  have h := real_inner_mul_inner_self_le (allOnesVec d) (toLp 2 x)
  have h1 : ⟪allOnesVec d, toLp 2 x⟫ = (allOnesVec d).ofLp ⬝ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have h2 : ⟪allOnesVec d, allOnesVec d⟫ = (d : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_sq_allOnesVec]
  have h3 : ⟪toLp 2 x, toLp 2 x⟫ = x ⬝ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [h1, h2, h3] at h
  linarith [show ((allOnesVec d).ofLp ⬝ᵥ x) ^ 2 =
    ((allOnesVec d).ofLp ⬝ᵥ x) * ((allOnesVec d).ofLp ⬝ᵥ x) by ring]

private lemma card_filter_mem_powersetCard {d k : ℕ} (hk1 : 1 ≤ k) (j : Fin d) :
    (((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun S ↦ j ∈ S)).card =
      (d - 1).choose (k - 1) := by
  have hj_univ : ({j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  have hcard_sdiff : ((Finset.univ : Finset (Fin d)) \ {j}).card = d - 1 := by
    rw [Finset.card_sdiff_of_subset hj_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
  rw [← hcard_sdiff, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun S _ ↦ S.erase j) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
    (fun T hT ↦ ?_)
  · rcases Finset.mem_filter.mp hS with ⟨hSk, hjS⟩
    rcases Finset.mem_powersetCard.mp hSk with ⟨_, hcard⟩
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hjS, hcard]⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
      Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hx)⟩
  · have hj₁ := (Finset.mem_filter.mp hS₁).2
    have hj₂ := (Finset.mem_filter.mp hS₂).2
    rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, heq]
  · rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have hjT : j ∉ T := fun hj ↦
      Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (hTsub hj)).2 rfl
    refine ⟨insert j T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j T⟩, Finset.erase_insert hjT⟩
    rw [Finset.card_insert_of_notMem hjT, hTcard, Nat.sub_add_cancel hk1]

private lemma card_filter_mem_pair_powersetCard {d k : ℕ} (hk2 : 2 ≤ k) {j₁ j₂ : Fin d}
    (hne : j₁ ≠ j₂) :
    (((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun S ↦ j₁ ∈ S ∧ j₂ ∈ S)).card =
      (d - 2).choose (k - 2) := by
  let P : Finset (Fin d) := {j₁, j₂}
  have hP_sub : P ⊆ Finset.univ := Finset.subset_univ _
  have hP_card : P.card = 2 := Finset.card_pair hne
  have hcard_sdiff : ((Finset.univ : Finset (Fin d)) \ P).card = d - 2 := by
    rw [Finset.card_sdiff_of_subset hP_sub, Finset.card_univ, Fintype.card_fin, hP_card]
  rw [← hcard_sdiff, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun S _ ↦ S \ P) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
    (fun T hT ↦ ?_)
  · rcases Finset.mem_filter.mp hS with ⟨hSk, hj₁, hj₂⟩
    rcases Finset.mem_powersetCard.mp hSk with ⟨_, hcard⟩
    have hPS : P ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hj₁
      · exact (Finset.mem_singleton.mp hx2) ▸ hj₂
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · rw [Finset.card_sdiff_of_subset hPS, hcard, hP_card]
  · rcases Finset.mem_filter.mp hS₁ with ⟨_, h₁₁, h₁₂⟩
    rcases Finset.mem_filter.mp hS₂ with ⟨_, h₂₁, h₂₂⟩
    have hPS₁ : P ⊆ S₁ := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h₁₁
      · exact (Finset.mem_singleton.mp hx2) ▸ h₁₂
    have hPS₂ : P ⊆ S₂ := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h₂₁
      · exact (Finset.mem_singleton.mp hx2) ▸ h₂₂
    rw [← Finset.sdiff_union_of_subset hPS₁, ← Finset.sdiff_union_of_subset hPS₂, heq]
  · rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have hdisj : Disjoint T P := Finset.disjoint_left.mpr fun x hxT hxP ↦
      (Finset.mem_sdiff.mp (hTsub hxT)).2 hxP
    refine ⟨T ∪ P, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_union_right T (by simp [P]), Finset.mem_union_right T (by simp [P])⟩,
      Finset.union_sdiff_cancel_right hdisj⟩
    rw [Finset.card_union_of_disjoint hdisj, hTcard, hP_card, Nat.sub_add_cancel hk2]

/-- Single-coordinate inclusion frequency over `sparseSubsets d`:
for `IsSquare d` and `1 ≤ d`, the fraction of `S ∈ sparseSubsets d` containing `j` equals
`d^{-1/2}`. -/
lemma prob_mem_sparseSubsets {d : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d) (j : Fin d) :
    (((sparseSubsets d).filter (fun S ↦ j ∈ S)).card : ℝ) / ((sparseSubsets d).card : ℝ) =
      (Real.sqrt (d : ℝ))⁻¹ := by
  set k := Nat.sqrt d
  have hk_sq : k ^ 2 = d := (isSquare_iff_sq_sqrt d).mp hd
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    rw [h0] at hk_sq
    omega
  rw [sparseSubsets_def, card_filter_mem_powersetCard hk1 j, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  have hmul : d * (d - 1).choose (k - 1) = d.choose k * k := by
    have h := Nat.add_one_mul_choose_eq (d - 1) (k - 1)
    rwa [Nat.sub_add_cancel hd1, Nat.sub_add_cancel hk1] at h
  have hmulR : (d : ℝ) * ((d - 1).choose (k - 1) : ℝ) = (d.choose k : ℝ) * (k : ℝ) := by
    exact_mod_cast hmul
  have hch_ne : (d.choose k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (nat_sqrt_le_self d))).ne'
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [real_sqrt_eq_nat_sqrt hd, div_eq_iff hch_ne]
  have hdR : (d : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hk_sq.symm
  have h1 : (k : ℝ) * ((d - 1).choose (k - 1) : ℝ) = (d.choose k : ℝ) := by
    apply mul_left_cancel₀ hk_ne
    calc (k : ℝ) * ((k : ℝ) * ((d - 1).choose (k - 1) : ℝ))
        = (d : ℝ) * ((d - 1).choose (k - 1) : ℝ) := by rw [hdR]; ring
      _ = (d.choose k : ℝ) * (k : ℝ) := hmulR
      _ = (k : ℝ) * (d.choose k : ℝ) := mul_comm _ _
  calc (((d - 1).choose (k - 1) : ℕ) : ℝ)
      = (k : ℝ)⁻¹ * ((k : ℝ) * ((d - 1).choose (k - 1) : ℝ)) := by
          rw [inv_mul_cancel_left₀ hk_ne]
    _ = (k : ℝ)⁻¹ * (d.choose k : ℝ) := by rw [h1]
    _ = (k : ℝ)⁻¹ * ((d.choose k : ℕ) : ℝ) := rfl

/-- Pair-inclusion frequency over `sparseSubsets d`:
for `IsSquare d`, `4 ≤ d`, and `j₁ ≠ j₂`, the fraction of `S ∈ sparseSubsets d` containing both
`j₁` and `j₂` equals `(d + √d)⁻¹`. -/
lemma prob_mem_pair_sparseSubsets {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d) {j₁ j₂ : Fin d}
    (hne : j₁ ≠ j₂) :
    (((sparseSubsets d).filter (fun S ↦ j₁ ∈ S ∧ j₂ ∈ S)).card : ℝ) /
        ((sparseSubsets d).card : ℝ) =
      ((d : ℝ) + Real.sqrt (d : ℝ))⁻¹ := by
  set k := Nat.sqrt d
  have hk_sq : k ^ 2 = d := (isSquare_iff_sq_sqrt d).mp hd
  have hk2 : 2 ≤ k := by
    have h4 : (2 : ℕ) ^ 2 ≤ k ^ 2 := by rw [hk_sq]; omega
    nlinarith
  rw [sparseSubsets_def, card_filter_mem_pair_powersetCard hk2 hne, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  have hm1 : d * (d - 1).choose (k - 1) = d.choose k * k := by
    have h := Nat.add_one_mul_choose_eq (d - 1) (k - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
  have hm2 : (d - 1) * (d - 2).choose (k - 2) = (d - 1).choose (k - 1) * (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (d - 2) (k - 2)
    rwa [show d - 2 + 1 = d - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h
  have hprod_nat : d * (d - 1) * (d - 2).choose (k - 2) = d.choose k * k * (k - 1) := by
    calc d * (d - 1) * (d - 2).choose (k - 2)
        = d * ((d - 1) * (d - 2).choose (k - 2)) := by ring
      _ = d * ((d - 1).choose (k - 1) * (k - 1)) := by rw [hm2]
      _ = (d * (d - 1).choose (k - 1)) * (k - 1) := by ring
      _ = d.choose k * k * (k - 1) := by rw [hm1]
  have hprodR : (d : ℝ) * ((d : ℝ) - 1) * ((d - 2).choose (k - 2) : ℝ) =
      (d.choose k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) := by
    have hd1_le : 1 ≤ d := by omega
    have hk1_le : 1 ≤ k := by omega
    have hd1R : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd1_le]
    have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk1_le]
    have hcast : ((d * (d - 1) * (d - 2).choose (k - 2) : ℕ) : ℝ) =
        ((d.choose k * k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hprod_nat
    simpa only [Nat.cast_mul, hd1R, hk1R] using hcast
  have hch_ne : (d.choose k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (nat_sqrt_le_self d))).ne'
  have hdR : (d : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hk_sq.symm
  rw [real_sqrt_eq_nat_sqrt hd, div_eq_iff hch_ne]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2]
  have hkp1_pos : (0 : ℝ) < (k : ℝ) ^ 2 + (k : ℝ) := by positivity
  rw [hdR] at hprodR ⊢
  field_simp [hkp1_pos.ne']
  apply mul_left_cancel₀ hkm1_ne
  apply mul_left_cancel₀ hk_pos.ne'
  linear_combination hprodR

/-- Exact average over `S ∈ sparseSubsets d` of the rank-one outer products
`u_S u_Sᵀ = (sparseCovariate d S) (sparseCovariate d S)ᵀ` equals `sparseUnitExpectedGram d`
whenever `IsSquare d` and `4 ≤ d`. -/
theorem avg_sparseCovariate_outer_eq {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d) :
    ((sparseSubsets d).card : ℝ)⁻¹ •
        ∑ S ∈ sparseSubsets d,
          Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp =
      sparseUnitExpectedGram d := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  ext j₁ j₂
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  by_cases hjj : j₁ = j₂
  · subst hjj
    rw [sparseUnitExpectedGram_apply_diag]
    have hterm : ∀ S ∈ sparseSubsets d,
        Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp j₁ j₁ =
          if j₁ ∈ S then (Real.sqrt (d : ℝ))⁻¹ else 0 := by
      intro S _
      rw [Matrix.vecMulVec_apply, sparseCovariate_apply]
      by_cases hj : j₁ ∈ S
      · simp only [hj, ↓reduceIte]
        rw [← sq, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      · simp [hj]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hp := prob_mem_sparseSubsets hd hd1 j₁
    calc ((sparseSubsets d).card : ℝ)⁻¹ *
          ((((sparseSubsets d).filter (fun S ↦ j₁ ∈ S)).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹)
        = ((((sparseSubsets d).filter (fun S ↦ j₁ ∈ S)).card : ℝ) /
            ((sparseSubsets d).card : ℝ)) * (Real.sqrt (d : ℝ))⁻¹ := by ring
      _ = (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ := by rw [hp]
      _ = (d : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  · rw [sparseUnitExpectedGram_apply_offDiag hjj, sparseOffDiagEntry_def]
    have hterm : ∀ S ∈ sparseSubsets d,
        Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp j₁ j₂ =
          if j₁ ∈ S ∧ j₂ ∈ S then (Real.sqrt (d : ℝ))⁻¹ else 0 := by
      intro S _
      rw [Matrix.vecMulVec_apply, sparseCovariate_apply, sparseCovariate_apply]
      by_cases h1 : j₁ ∈ S <;> by_cases h2 : j₂ ∈ S
      · simp only [h1, h2, and_self, ↓reduceIte]
        rw [← sq, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hp := prob_mem_pair_sparseSubsets hd hd4 hjj
    calc ((sparseSubsets d).card : ℝ)⁻¹ *
          ((((sparseSubsets d).filter (fun S ↦ j₁ ∈ S ∧ j₂ ∈ S)).card : ℝ) *
            (Real.sqrt (d : ℝ))⁻¹)
        = ((((sparseSubsets d).filter (fun S ↦ j₁ ∈ S ∧ j₂ ∈ S)).card : ℝ) /
            ((sparseSubsets d).card : ℝ)) * (Real.sqrt (d : ℝ))⁻¹ := by ring
      _ = ((d : ℝ) + Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ := by rw [hp]
      _ = ((d : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ))⁻¹ := by
          rw [← mul_inv]
          congr 1
          calc ((d : ℝ) + Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ)
              = (d : ℝ) * Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) := by ring
            _ = (d : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ) := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]

/-- Bochner expectation of `u_S u_Sᵀ` under `uniformSparseSupport d` equals
`sparseUnitExpectedGram d`. -/
lemma integral_uniformSparseSupport_outer {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d) :
    ∫ u : SparseSupport d,
        Matrix.vecMulVec (sparseCovariate d u.support).ofLp (sparseCovariate d u.support).ofLp
          ∂uniformSparseSupport d =
      sparseUnitExpectedGram d := by
  rw [uniformSparseSupport, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, Finset.card_univ, card_sparseSupport]
  have hsum : (∑ u : SparseSupport d,
      Matrix.vecMulVec (sparseCovariate d u.support).ofLp (sparseCovariate d u.support).ofLp) =
      ∑ S ∈ sparseSubsets d,
        Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp := by
    rw [← (sparseSupportEquiv d).symm.sum_comp
      (fun u : SparseSupport d ↦
        Matrix.vecMulVec (sparseCovariate d u.support).ofLp (sparseCovariate d u.support).ofLp),
      Finset.univ_eq_attach]
    simpa [sparseSupportEquiv] using (Finset.sum_attach (sparseSubsets d)
      (fun S ↦ Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp))
  rw [hsum]
  exact avg_sparseCovariate_outer_eq hd hd4

/-- Algebraic identity `(d⁻¹ - (d^{3/2} + d)⁻¹) + d * (d^{3/2} + d)⁻¹ = d^{-1/2}` for `1 ≤ d`. -/
lemma sparseUnitExpectedGram_top_eigenvalue_eq {d : ℕ} (hd1 : 1 ≤ d) :
    ((d : ℝ)⁻¹ - sparseOffDiagEntry d) + (d : ℝ) * sparseOffDiagEntry d =
      (Real.sqrt (d : ℝ))⁻¹ := by
  rw [sparseOffDiagEntry_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hden_pos : 0 < (d : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ) := by positivity
  field_simp [hd_pos.ne', hsqrt_pos.ne', hden_pos.ne']
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  nlinarith

/-- Bounds on the minor eigenvalue `d⁻¹ - (d^{3/2} + d)⁻¹` for `1 ≤ d`:
`(2 * d)⁻¹ ≤ d⁻¹ - (d^{3/2} + d)⁻¹ ≤ d⁻¹`. -/
lemma sparseUnitExpectedGram_minor_eigenvalue_bounds {d : ℕ} (hd1 : 1 ≤ d) :
    (2 * (d : ℝ))⁻¹ ≤ (d : ℝ)⁻¹ - sparseOffDiagEntry d ∧
      (d : ℝ)⁻¹ - sparseOffDiagEntry d ≤ (d : ℝ)⁻¹ := by
  rw [sparseOffDiagEntry_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd1)
  have hden_pos : 0 < (d : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ) := by positivity
  refine ⟨?_, sub_le_self _ (inv_nonneg.mpr hden_pos.le)⟩
  have hle : (d : ℝ) * 2 ≤ (d : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ) := by nlinarith
  have hinv : ((d : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ))⁻¹ ≤ (2 * (d : ℝ))⁻¹ := by
    rw [mul_comm (2 : ℝ) (d : ℝ)]
    exact inv_anti₀ (by positivity) hle
  have hhalf : (d : ℝ)⁻¹ - (2 * (d : ℝ))⁻¹ = (2 * (d : ℝ))⁻¹ := by
    field_simp [hd_pos.ne']
    ring
  linarith

/-- Action of `sparseUnitExpectedGram d` on `allOnesVec d`: `E₁ *ᵥ 1 = d^{-1/2} • 1`. -/
lemma sparseUnitExpectedGram_mulVec_allOnesVec {d : ℕ} (hd1 : 1 ≤ d) :
    sparseUnitExpectedGram d *ᵥ (allOnesVec d).ofLp =
      (Real.sqrt (d : ℝ))⁻¹ • (allOnesVec d).ofLp := by
  rw [sparseUnitExpectedGram_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, mulVec_vecMulVec_self]
  have hall : (allOnesVec d).ofLp ⬝ᵥ (allOnesVec d).ofLp = (d : ℝ) := by simp [dotProduct]
  rw [hall, smul_smul, ← add_smul, mul_comm (sparseOffDiagEntry d) (d : ℝ),
    sparseUnitExpectedGram_top_eigenvalue_eq hd1]

/-- Action of `sparseUnitExpectedGram d` on any vector `z` orthogonal to `allOnesVec d`:
`E₁ *ᵥ z = (d⁻¹ - (d^{3/2} + d)⁻¹) • z`. -/
lemma sparseUnitExpectedGram_mulVec_of_orthog {d : ℕ} {z : Fin d → ℝ}
    (hz : (allOnesVec d).ofLp ⬝ᵥ z = 0) :
    sparseUnitExpectedGram d *ᵥ z = ((d : ℝ)⁻¹ - sparseOffDiagEntry d) • z := by
  rw [sparseUnitExpectedGram_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, mulVec_vecMulVec_self, hz, zero_smul, smul_zero, add_zero]

/-- `sparseUnitExpectedGram d` is positive semidefinite for `1 ≤ d`. -/
lemma posSemidef_sparseUnitExpectedGram {d : ℕ} (hd1 : 1 ≤ d) :
    (sparseUnitExpectedGram d).PosSemidef := by
  rw [sparseUnitExpectedGram_def]
  have hminor := (sparseUnitExpectedGram_minor_eigenvalue_bounds hd1).1
  have h1 : 0 ≤ (d : ℝ)⁻¹ - sparseOffDiagEntry d :=
    le_trans (by positivity) hminor
  have h2 : 0 ≤ sparseOffDiagEntry d := by
    rw [sparseOffDiagEntry_def]
    positivity
  exact (Matrix.PosSemidef.one.smul h1).add ((posSemidef_vecMulVec_self _).smul h2)

/-- Exact largest eigenvalue `(sparseUnitExpectedGram d).lambdaMax = d^{-1/2}` for `1 ≤ d`. -/
theorem lambdaMax_sparseUnitExpectedGram {d : ℕ} (hd1 : 1 ≤ d) :
    (sparseUnitExpectedGram d).lambdaMax = (Real.sqrt (d : ℝ))⁻¹ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  have hsymm := isSymm_sparseUnitExpectedGram d
  refine le_antisymm ?_ ?_
  · rw [hsymm.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul _).sub hsymm)) fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sparseUnitExpectedGram_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, mulVec_vecMulVec_self, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm x (allOnesVec d).ofLp]
    have hcs := sq_dotProduct_allOnesVec_le x
    have hoff : 0 ≤ sparseOffDiagEntry d := by rw [sparseOffDiagEntry_def]; positivity
    have htop := sparseUnitExpectedGram_top_eigenvalue_eq hd1
    have hmul_le : sparseOffDiagEntry d * ((allOnesVec d).ofLp ⬝ᵥ x * ((allOnesVec d).ofLp ⬝ᵥ x)) ≤
        ((d : ℝ) * sparseOffDiagEntry d) * (x ⬝ᵥ x) := by
      rw [← sq, mul_comm (d : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs hoff
    have htop_x : (((d : ℝ)⁻¹ - sparseOffDiagEntry d) + (d : ℝ) * sparseOffDiagEntry d) * (x ⬝ᵥ x) =
        (Real.sqrt (d : ℝ))⁻¹ * (x ⬝ᵥ x) := by rw [htop]
    linarith [show ((d : ℝ)⁻¹ - sparseOffDiagEntry d) * (x ⬝ᵥ x) +
        ((d : ℝ) * sparseOffDiagEntry d) * (x ⬝ᵥ x) =
      (((d : ℝ)⁻¹ - sparseOffDiagEntry d) + (d : ℝ) * sparseOffDiagEntry d) * (x ⬝ᵥ x) by ring]
  · have hle : sparseUnitExpectedGram d ≤ (sparseUnitExpectedGram d).lambdaMax • 1 :=
      (hsymm.lambdaMax_le_iff_le_smul_one _).mp le_rfl
    have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (allOnesVec d).ofLp
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sparseUnitExpectedGram_mulVec_allOnesVec hd1, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    have hall : (allOnesVec d).ofLp ⬝ᵥ (allOnesVec d).ofLp = (d : ℝ) := by simp [dotProduct]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [hall] at hq
    exact le_of_mul_le_mul_right hq hd_pos

/-- Exact operator norm `‖sparseUnitExpectedGram d‖ = d^{-1/2}` for `1 ≤ d`. -/
lemma norm_sparseUnitExpectedGram {d : ℕ} (hd1 : 1 ≤ d) :
    ‖sparseUnitExpectedGram d‖ = (Real.sqrt (d : ℝ))⁻¹ := by
  rw [← (posSemidef_sparseUnitExpectedGram hd1).lambdaMax_eq_norm,
    lambdaMax_sparseUnitExpectedGram hd1]

/-- Lower bound `(2 * d)⁻¹ ≤ (sparseUnitExpectedGram d).lambdaMin` for `1 ≤ d`. -/
theorem lambdaMin_sparseUnitExpectedGram_ge {d : ℕ} (hd1 : 1 ≤ d) :
    (2 * (d : ℝ))⁻¹ ≤ (sparseUnitExpectedGram d).lambdaMin := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  have hsymm := isSymm_sparseUnitExpectedGram d
  rw [hsymm.le_lambdaMin_iff_smul_one_le, Matrix.le_iff]
  have hminor := (sparseUnitExpectedGram_minor_eigenvalue_bounds hd1).1
  have hdiff : 0 ≤ ((d : ℝ)⁻¹ - sparseOffDiagEntry d) - (2 * (d : ℝ))⁻¹ := sub_nonneg.mpr hminor
  have hoff : 0 ≤ sparseOffDiagEntry d := by rw [sparseOffDiagEntry_def]; positivity
  have heq : sparseUnitExpectedGram d - (2 * (d : ℝ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (((d : ℝ)⁻¹ - sparseOffDiagEntry d) - (2 * (d : ℝ))⁻¹) • 1 +
        sparseOffDiagEntry d • Matrix.vecMulVec (allOnesVec d).ofLp (allOnesVec d).ofLp := by
    ext i j
    simp [sparseUnitExpectedGram_def]
    ring
  rw [heq]
  exact (Matrix.PosSemidef.one.smul hdiff).add ((posSemidef_vecMulVec_self _).smul hoff)

/-- Orthogonal projection matrix `P_⊥ = I_d - d⁻¹ • 1 1ᵀ` onto `(ℝ · 1)ᗮ`. -/
def perpProjMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) -
    (d : ℝ)⁻¹ • Matrix.vecMulVec (allOnesVec d).ofLp (allOnesVec d).ofLp

/-- `perpProjMatrix d` is symmetric. -/
lemma isSymm_perpProjMatrix (d : ℕ) : (perpProjMatrix d).IsSymm :=
  Matrix.isSymm_one.sub ((isSymm_vecMulVec_self _).smul _)

/-- `perpProjMatrix d *ᵥ 1 = 0` for `1 ≤ d`. -/
lemma perpProjMatrix_mulVec_allOnesVec {d : ℕ} (hd1 : 1 ≤ d) :
    perpProjMatrix d *ᵥ (allOnesVec d).ofLp = 0 := by
  rw [perpProjMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    mulVec_vecMulVec_self]
  have hall : (allOnesVec d).ofLp ⬝ᵥ (allOnesVec d).ofLp = (d : ℝ) := by simp [dotProduct]
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd1).ne'
  rw [hall, smul_smul, inv_mul_cancel₀ hd_ne, one_smul, sub_self]

/-- On vectors orthogonal to `1`, `perpProjMatrix d` acts as the identity. -/
lemma perpProjMatrix_mulVec_of_orthog {d : ℕ} {x : Fin d → ℝ}
    (hx : (allOnesVec d).ofLp ⬝ᵥ x = 0) :
    perpProjMatrix d *ᵥ x = x := by
  rw [perpProjMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    mulVec_vecMulVec_self, hx, zero_smul, smul_zero, sub_zero]

/-- `perpProjMatrix d` is positive semidefinite and bounded above by `1` in Loewner order. -/
lemma posSemidef_perpProjMatrix (d : ℕ) : (perpProjMatrix d).PosSemidef := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_perpProjMatrix 0)) fun x ↦ by simp
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_perpProjMatrix d)) fun x ↦ ?_
    rw [star_trivial, perpProjMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      mulVec_vecMulVec_self, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, dotProduct_comm x (allOnesVec d).ofLp]
    have hcs := sq_dotProduct_allOnesVec_le x
    have hd_pos' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hdiv : (d : ℝ)⁻¹ * ((allOnesVec d).ofLp ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by
      rw [inv_mul_eq_div, div_le_iff₀ hd_pos', mul_comm]
      exact hcs
    linarith [show (d : ℝ)⁻¹ * ((allOnesVec d).ofLp ⬝ᵥ x * ((allOnesVec d).ofLp ⬝ᵥ x)) =
      (d : ℝ)⁻¹ * ((allOnesVec d).ofLp ⬝ᵥ x) ^ 2 by ring]

/-- Operator norm bound `‖perpProjMatrix d‖ ≤ 1`. -/
lemma norm_perpProjMatrix_le_one (d : ℕ) : ‖perpProjMatrix d‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0 : perpProjMatrix 0 = 0 := Subsingleton.elim _ _
    simp [h0]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
    rw [← (posSemidef_perpProjMatrix d).lambdaMax_eq_norm,
      (isSymm_perpProjMatrix d).lambdaMax_le_iff_le_smul_one, one_smul, Matrix.le_iff]
    have heq : (1 : Matrix (Fin d) (Fin d) ℝ) - perpProjMatrix d =
        (d : ℝ)⁻¹ • Matrix.vecMulVec (allOnesVec d).ofLp (allOnesVec d).ofLp := by
      simp [perpProjMatrix]
    rw [heq]
    exact (posSemidef_vecMulVec_self _).smul (inv_nonneg.mpr (Nat.cast_nonneg d))

/-- Projected expectation `P_⊥ E₁ P_⊥ = (d⁻¹ - (d^{3/2} + d)⁻¹) P_⊥` for `1 ≤ d`. -/
lemma perpProjMatrix_mul_sparseUnitExpectedGram {d : ℕ} (hd1 : 1 ≤ d) :
    perpProjMatrix d * sparseUnitExpectedGram d * perpProjMatrix d =
      ((d : ℝ)⁻¹ - sparseOffDiagEntry d) • perpProjMatrix d := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : Fin d → ℝ := Pi.single j 1
  have hv_orth : (allOnesVec d).ofLp ⬝ᵥ (perpProjMatrix d *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_perpProjMatrix d).eq,
      perpProjMatrix_mulVec_allOnesVec hd1, zero_dotProduct]
  have h1 : (perpProjMatrix d * sparseUnitExpectedGram d * perpProjMatrix d) *ᵥ v =
      perpProjMatrix d *ᵥ (sparseUnitExpectedGram d *ᵥ (perpProjMatrix d *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change (perpProjMatrix d * sparseUnitExpectedGram d * perpProjMatrix d) *ᵥ v =
    (((d : ℝ)⁻¹ - sparseOffDiagEntry d) • perpProjMatrix d) *ᵥ v
  rw [h1, sparseUnitExpectedGram_mulVec_of_orthog hv_orth, Matrix.mulVec_smul,
    perpProjMatrix_mulVec_of_orthog hv_orth, Matrix.smul_mulVec]

/-- Loewner upper bound `P_⊥ E₁ P_⊥ ≤ d⁻¹ • I_d` for `1 ≤ d`. -/
lemma perpProjMatrix_sparseUnitExpectedGram_le {d : ℕ} (hd1 : 1 ≤ d) :
    perpProjMatrix d * sparseUnitExpectedGram d * perpProjMatrix d ≤
      (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  rw [perpProjMatrix_mul_sparseUnitExpectedGram hd1]
  have hminor_nn : 0 ≤ (d : ℝ)⁻¹ - sparseOffDiagEntry d :=
    le_trans (by positivity) (sparseUnitExpectedGram_minor_eigenvalue_bounds hd1).1
  have hminor_le : (d : ℝ)⁻¹ - sparseOffDiagEntry d ≤ (d : ℝ)⁻¹ :=
    (sparseUnitExpectedGram_minor_eigenvalue_bounds hd1).2
  have hP_le : perpProjMatrix d ≤ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← one_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ),
      ← (isSymm_perpProjMatrix d).lambdaMax_le_iff_le_smul_one,
      (posSemidef_perpProjMatrix d).lambdaMax_eq_norm]
    exact norm_perpProjMatrix_le_one d
  have hsmul1 : ((d : ℝ)⁻¹ - sparseOffDiagEntry d) • perpProjMatrix d ≤
      ((d : ℝ)⁻¹ - sparseOffDiagEntry d) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hP_le).smul hminor_nn
  have hsmul2 : ((d : ℝ)⁻¹ - sparseOffDiagEntry d) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hminor_le)
  exact hsmul1.trans hsmul2

/-- Operator norm bound `‖u_S u_Sᵀ‖ ≤ 1` for `S ∈ sparseSubsets d` when `IsSquare d`. -/
lemma norm_vecMulVec_sparseCovariate_le_one {d : ℕ} (hd : IsSquare d)
    {S : Finset (Fin d)} (hS : S ∈ sparseSubsets d) :
    ‖Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0 : Matrix.vecMulVec (sparseCovariate 0 S).ofLp (sparseCovariate 0 S).ofLp = 0 :=
      Subsingleton.elim _ _
    simp [h0]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
    set v := (sparseCovariate d S).ofLp
    rw [← (posSemidef_vecMulVec_self v).lambdaMax_eq_norm,
      (isSymm_vecMulVec_self v).lambdaMax_le_iff_le_smul_one, one_smul, Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (isSymm_vecMulVec_self v)))
      fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_vecMulVec_self, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg, dotProduct_comm x v]
    have hcs := real_inner_mul_inner_self_le (sparseCovariate d S) (toLp 2 x)
    have h1 : ⟪sparseCovariate d S, toLp 2 x⟫ = v ⬝ᵥ x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have h2 : ⟪sparseCovariate d S, sparseCovariate d S⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_sparseCovariate_eq_one hd hd_pos hS, one_pow]
    have h3 : ⟪toLp 2 x, toLp 2 x⟫ = x ⬝ᵥ x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [h1, h2, h3, one_mul] at hcs
    exact hcs

/-- Idempotence `(u_S u_Sᵀ) ^ 2 = u_S u_Sᵀ` for `S ∈ sparseSubsets d` when `IsSquare d` and
`1 ≤ d`. -/
lemma vecMulVec_sparseCovariate_sq {d : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d)
    {S : Finset (Fin d)} (hS : S ∈ sparseSubsets d) :
    (Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp) ^ 2 =
      Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp := by
  have hnorm : ∑ k : Fin d, (sparseCovariate d S).ofLp k ^ 2 = 1 := by
    have h : ‖sparseCovariate d S‖ ^ 2 = 1 := by
      rw [norm_sparseCovariate_eq_one hd hd1 hS, one_pow]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct] at h
    simpa only [sq] using h
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hsum : (∑ k : Fin d,
      Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp i k *
        Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp k j) =
      (∑ k : Fin d, (sparseCovariate d S).ofLp k ^ 2) *
        ((sparseCovariate d S).ofLp i * (sparseCovariate d S).ofLp j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.vecMulVec_apply]
    ring
  rw [hsum, hnorm, one_mul]

/-- Matrix variance Loewner bound `∫ (u_S u_Sᵀ - E₁) ^ 2 ≤ E₁` under `uniformSparseSupport d`
when `IsSquare d` and `4 ≤ d`. -/
lemma integral_uniformSparseSupport_centered_outer_sq_le {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d) :
    ∫ u : SparseSupport d,
        (Matrix.vecMulVec (sparseCovariate d u.support).ofLp (sparseCovariate d u.support).ofLp -
          sparseUnitExpectedGram d) ^ 2 ∂uniformSparseSupport d ≤
      sparseUnitExpectedGram d := by
  have hd1 : 1 ≤ d := by omega
  set E₁ := sparseUnitExpectedGram d
  let M : Finset (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun S ↦
    Matrix.vecMulVec (sparseCovariate d S).ofLp (sparseCovariate d S).ofLp
  rw [uniformSparseSupport, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, Finset.card_univ, card_sparseSupport]
  have hsum : (∑ u : SparseSupport d, (M u.support - E₁) ^ 2) =
      ∑ S ∈ sparseSubsets d, (M S - E₁) ^ 2 := by
    rw [← (sparseSupportEquiv d).symm.sum_comp (fun u : SparseSupport d ↦ (M u.support - E₁) ^ 2),
      Finset.univ_eq_attach]
    simpa [sparseSupportEquiv] using
      (Finset.sum_attach (sparseSubsets d) (fun S ↦ (M S - E₁) ^ 2))
  rw [hsum]
  have hexpand : ∀ S ∈ sparseSubsets d,
      (M S - E₁) ^ 2 = (M S - M S * E₁) - (E₁ * M S - E₁ ^ 2) := by
    intro S hS
    have hsq : M S ^ 2 = M S := vecMulVec_sparseCovariate_sq hd hd1 hS
    rw [sq (M S - E₁), sub_mul, mul_sub, mul_sub, ← sq (M S), ← sq E₁, hsq]
  have havg := avg_sparseCovariate_outer_eq hd hd4
  have hval : ((sparseSubsets d).card : ℝ)⁻¹ • ∑ S ∈ sparseSubsets d, (M S - E₁) ^ 2 =
      E₁ - E₁ ^ 2 := by
    rw [Finset.sum_congr rfl hexpand, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_sub, smul_sub, ← Matrix.smul_mul,
      ← Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (Nat.cast_pos.mpr (card_sparseSubsets_pos d)).ne', one_smul]
    change (((sparseSubsets d).card : ℝ)⁻¹ • ∑ S ∈ sparseSubsets d, M S -
        (((sparseSubsets d).card : ℝ)⁻¹ • ∑ S ∈ sparseSubsets d, M S) * E₁) -
        (E₁ * (((sparseSubsets d).card : ℝ)⁻¹ • ∑ S ∈ sparseSubsets d, M S) - E₁ ^ 2) =
      E₁ - E₁ ^ 2
    rw [havg, ← sq E₁]
    abel
  rw [hval, Matrix.le_iff, sub_sub_cancel]
  have hEsymm := isSymm_sparseUnitExpectedGram d
  have hEsq : E₁ ^ 2 = E₁ᴴ * E₁ := by
    rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hEsymm.eq]
  rw [hEsq]
  exact Matrix.posSemidef_conjTranspose_mul_self E₁

/-- Exact zero mean of `(#(u₁.support ∩ u₂.support) : ℝ) - 1` over `u₂ ~ uniformSparseSupport d`
for any fixed `u₁ : SparseSupport d` when `IsSquare d` and `1 ≤ d`. -/
lemma integral_uniformSparseSupport_card_inter_sub_one {d : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d)
    (u₁ : SparseSupport d) :
    ∫ u₂ : SparseSupport d,
        ((#(u₁.support ∩ u₂.support) : ℝ) - 1) ∂uniformSparseSupport d = 0 := by
  rw [uniformSparseSupport, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, Finset.card_univ, card_sparseSupport, smul_eq_mul]
  have hsum : (∑ u₂ : SparseSupport d, ((#(u₁.support ∩ u₂.support) : ℝ) - 1)) =
      ∑ S ∈ sparseSubsets d, ((#(u₁.support ∩ S) : ℝ) - 1) := by
    rw [← (sparseSupportEquiv d).symm.sum_comp
      (fun u₂ : SparseSupport d ↦ ((#(u₁.support ∩ u₂.support) : ℝ) - 1)),
      Finset.univ_eq_attach]
    simpa [sparseSupportEquiv] using
      (Finset.sum_attach (sparseSubsets d) (fun S ↦ ((#(u₁.support ∩ S) : ℝ) - 1)))
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hinter : ∀ S : Finset (Fin d),
      (#(u₁.support ∩ S) : ℝ) = ∑ j ∈ u₁.support, if j ∈ S then (1 : ℝ) else 0 := fun S ↦ by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hinter]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ u₁.support,
      (∑ S ∈ sparseSubsets d, if j ∈ S then (1 : ℝ) else 0) =
        ((sparseSubsets d).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := fun j _ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm]
    exact (div_eq_iff (Nat.cast_pos.mpr (card_sparseSubsets_pos d)).ne').mp
      (prob_mem_sparseSubsets hd hd1 j)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, u₁.card_eq,
    ← real_sqrt_eq_nat_sqrt hd]
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd1)).ne'
  have hmul_one : Real.sqrt (d : ℝ) * (((sparseSubsets d).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹) =
      ((sparseSubsets d).card : ℝ) := by field_simp [hsqrt_ne]
  rw [hmul_one, sub_self, mul_zero]

/-- Second-moment bound `∫ ((#(u₁.support ∩ u₂.support) : ℝ) - 1) ^ 2 ≤ 1` over
`u₂ ~ uniformSparseSupport d` for any fixed `u₁ : SparseSupport d` when `IsSquare d` and `4 ≤ d`. -/
lemma integral_uniformSparseSupport_card_inter_sub_one_sq_le {d : ℕ} (hd : IsSquare d)
    (hd4 : 4 ≤ d) (u₁ : SparseSupport d) :
    ∫ u₂ : SparseSupport d,
        ((#(u₁.support ∩ u₂.support) : ℝ) - 1) ^ 2 ∂uniformSparseSupport d ≤ 1 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlin := integral_uniformSparseSupport_card_inter_sub_one hd hd1 u₁
  have hid : (fun u₂ : SparseSupport d ↦ ((#(u₁.support ∩ u₂.support) : ℝ) - 1) ^ 2) =
      fun u₂ ↦ ((#(u₁.support ∩ u₂.support) : ℝ) ^ 2 - 1) -
        2 * ((#(u₁.support ∩ u₂.support) : ℝ) - 1) := by ext u₂; ring
  rw [hid, integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, hlin,
    mul_zero, sub_zero, integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
    probReal_univ, one_smul]
  suffices hsq : ∫ u₂ : SparseSupport d, (#(u₁.support ∩ u₂.support) : ℝ) ^ 2
      ∂uniformSparseSupport d ≤ 2 by linarith
  rw [uniformSparseSupport, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, Finset.card_univ, card_sparseSupport, smul_eq_mul]
  have hsum : (∑ u₂ : SparseSupport d, (#(u₁.support ∩ u₂.support) : ℝ) ^ 2) =
      ∑ S ∈ sparseSubsets d, (#(u₁.support ∩ S) : ℝ) ^ 2 := by
    rw [← (sparseSupportEquiv d).symm.sum_comp
      (fun u₂ : SparseSupport d ↦ (#(u₁.support ∩ u₂.support) : ℝ) ^ 2),
      Finset.univ_eq_attach]
    simpa [sparseSupportEquiv] using
      (Finset.sum_attach (sparseSubsets d) (fun S ↦ (#(u₁.support ∩ S) : ℝ) ^ 2))
  rw [hsum]
  have hsq_exp : ∀ S : Finset (Fin d), (#(u₁.support ∩ S) : ℝ) ^ 2 =
      ∑ p ∈ u₁.support ×ˢ u₁.support, if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0 := fun S ↦ by
    have h1 : (#(u₁.support ∩ S) : ℝ) = ∑ j ∈ u₁.support, if j ∈ S then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1p : p.1 ∈ S <;> by_cases h2p : p.2 ∈ S <;> simp [h1p, h2p]
  simp_rw [hsq_exp]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.diag_union_offDiag u₁.support,
    Finset.sum_union (Finset.disjoint_diag_offDiag u₁.support)]
  have hdiag : (∑ p ∈ u₁.support.diag, ((sparseSubsets d).card : ℝ)⁻¹ *
      ∑ S ∈ sparseSubsets d, if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0) = 1 := by
    have hterm : ∀ p ∈ u₁.support.diag, ((sparseSubsets d).card : ℝ)⁻¹ *
        (∑ S ∈ sparseSubsets d, if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0) =
        (Real.sqrt (d : ℝ))⁻¹ := fun p hp ↦ by
      rw [Finset.mem_diag] at hp
      have hiff : ∀ S ∈ sparseSubsets d,
          (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0) = if p.1 ∈ S then 1 else 0 :=
        fun _ _ ↦ by simp [hp.2]
      rw [Finset.sum_congr rfl hiff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        inv_mul_eq_div, prob_mem_sparseSubsets hd hd1 p.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.diag_card, nsmul_eq_mul,
      u₁.card_eq, ← real_sqrt_eq_nat_sqrt hd, mul_inv_cancel₀ hsqrt_pos.ne']
  have hoff : (∑ p ∈ u₁.support.offDiag, ((sparseSubsets d).card : ℝ)⁻¹ *
      ∑ S ∈ sparseSubsets d, if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0) ≤ 1 := by
    have hterm : ∀ p ∈ u₁.support.offDiag, ((sparseSubsets d).card : ℝ)⁻¹ *
        (∑ S ∈ sparseSubsets d, if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0) ≤ (d : ℝ)⁻¹ :=
      fun p hp ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_eq_div,
          prob_mem_pair_sparseSubsets hd hd4 (Finset.mem_offDiag.mp hp).2.2]
        exact inv_anti₀ hd_pos (by linarith)
    have hsub : u₁.support.offDiag ⊆ u₁.support ×ˢ u₁.support := fun _ hp ↦
      Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
    calc (∑ p ∈ u₁.support.offDiag, ((sparseSubsets d).card : ℝ)⁻¹ *
          ∑ S ∈ sparseSubsets d, if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0)
        ≤ ∑ _p ∈ u₁.support.offDiag, (d : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (u₁.support.offDiag.card : ℝ) * (d : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((u₁.support ×ˢ u₁.support).card : ℝ) * (d : ℝ)⁻¹ := by gcongr
      _ = 1 := by
          rw [Finset.card_product, u₁.card_eq, Nat.cast_mul, ← real_sqrt_eq_nat_sqrt hd,
            Real.mul_self_sqrt hd_pos.le, mul_inv_cancel₀ hd_pos.ne']
  linarith

end Papers.arxiv_2009_09304
