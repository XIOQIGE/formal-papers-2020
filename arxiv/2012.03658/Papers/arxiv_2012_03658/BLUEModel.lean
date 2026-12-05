module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schaden, Elisabeth Ullmann,
   "Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators", arXiv:2012.03658,
   https://arxiv.org/abs/2012.03658. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multilevel BLUE Model Moments, Groups, and Sample Estimators

Formalizes the probabilistic model, group-restriction linear algebra, normal-equation operators,
product sample space, and general linear estimators from Sections 2.1--2.3 of Schaden and Ullmann
(`arXiv:2012.03658`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_03658.modelMean`, `Papers.arxiv_2012_03658.modelCovMatrix`,
  `Papers.arxiv_2012_03658.isSymm_modelCovMatrix`,
  `Papers.arxiv_2012_03658.posSemidef_modelCovMatrix`,
  `Papers.arxiv_2012_03658.variance_linearComb_eq_dotProduct_mulVec`
- `Papers.arxiv_2012_03658.AllModelGroups`, `Papers.arxiv_2012_03658.allModelGroup`,
  `Papers.arxiv_2012_03658.restrictionMatrix`, `Papers.arxiv_2012_03658.prolongationMatrix`,
  `Papers.arxiv_2012_03658.groupCovMatrix`, `Papers.arxiv_2012_03658.psiMatrix`,
  `Papers.arxiv_2012_03658.normalEqRHS`, `Papers.arxiv_2012_03658.dotProduct_normalEqRHS_eq`
- `Papers.arxiv_2012_03658.SampleSpace`, `Papers.arxiv_2012_03658.sampleMeasure`,
  `Papers.arxiv_2012_03658.linearGroupEstimator`, `Papers.arxiv_2012_03658.groupVarianceSum`,
  `Papers.arxiv_2012_03658.generalSampleEstimator`, `Papers.arxiv_2012_03658.avgGroupCoeff`,
  `Papers.arxiv_2012_03658.groupVarianceSum_le_variance_generalSampleEstimator`

## Source correspondence

- `\label{section_problem_formulation}`: `modelMean`, `modelCovMatrix`,
  `isSymm_modelCovMatrix`, `posSemidef_modelCovMatrix`, `variance_linearComb_eq_dotProduct_mulVec`.
- `\label{section_blue}`, `\label{blue}`:
  `AllModelGroups`, `allModelGroup`, `restrictionMatrix`, `prolongationMatrix`, `groupCovMatrix`,
  `psiMatrix`, `normalEqRHS`, `dotProduct_normalEqRHS_eq`, `SampleSpace`, `sampleMeasure`,
  `generalSampleEstimator`, `avgGroupCoeff`, `groupVarianceSum_le_variance_generalSampleEstimator`.
- `\label{equation_estimator_general}`, `\label{equation_variance_general}`:
  `linearGroupEstimator`, `groupVarianceSum`, `memLp_linearGroupEstimator`,
  `integral_linearGroupEstimator`, `variance_linearGroupEstimator`,
  `meanSquaredError_linearGroupEstimator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03658

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal Matrix

/-! ### 1. Model Family, Mean Vector, and Covariance Matrix -/

section ModelMoments

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}

/-- The model mean vector $\mu = (\mathbb{E}[Z_1], \dots, \mathbb{E}[Z_L])^\top \in \mathbb{R}^L$
for a finite family $Z : \mathrm{Fin}\,L \to \Omega \to \mathbb{R}$ under $\mu$. -/
noncomputable def modelMean (Z : Fin L → Ω → ℝ) (μ : Measure Ω) : Fin L → ℝ :=
  fun ℓ ↦ ∫ ω, Z ℓ ω ∂μ

lemma modelMean_def (Z : Fin L → Ω → ℝ) (μ : Measure Ω) :
    modelMean Z μ = fun ℓ ↦ ∫ ω, Z ℓ ω ∂μ := by rfl

@[simp, grind =]
lemma modelMean_apply (Z : Fin L → Ω → ℝ) (μ : Measure Ω) (ℓ : Fin L) :
    modelMean Z μ ℓ = ∫ ω, Z ℓ ω ∂μ := by rfl

/-- The model covariance matrix $C = (\mathrm{Cov}_\mu(Z_\ell, Z_j))_{\ell, j} \in
\mathbb{R}^{L \times L}$ for $Z : \mathrm{Fin}\,L \to \Omega \to \mathbb{R}$ under $\mu$. -/
noncomputable def modelCovMatrix (Z : Fin L → Ω → ℝ) (μ : Measure Ω) :
    Matrix (Fin L) (Fin L) ℝ := Matrix.of fun ℓ j ↦ cov[Z ℓ, Z j; μ]

lemma modelCovMatrix_def (Z : Fin L → Ω → ℝ) (μ : Measure Ω) :
    modelCovMatrix Z μ = Matrix.of fun ℓ j ↦ cov[Z ℓ, Z j; μ] := by rfl

@[simp, grind =]
lemma modelCovMatrix_apply (Z : Fin L → Ω → ℝ) (μ : Measure Ω) (ℓ j : Fin L) :
    modelCovMatrix Z μ ℓ j = cov[Z ℓ, Z j; μ] := by rfl

/-- Symmetry of `modelCovMatrix`: $C^\top = C$. -/
theorem isSymm_modelCovMatrix (Z : Fin L → Ω → ℝ) (μ : Measure Ω) :
    (modelCovMatrix Z μ).IsSymm := by
  ext ℓ j; simp only [transpose_apply, modelCovMatrix_apply]; exact covariance_comm (Z j) (Z ℓ)

/-- Variance of $\sum_\ell \beta_\ell Z_\ell$ equals $\beta^\top C \beta$ on any finite measure
space for $Z_\ell \in L^2(\mu)$. -/
theorem variance_linearComb_eq_dotProduct_mulVec {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ) (β : Fin L → ℝ) :
    variance (fun ω ↦ ∑ ℓ, β ℓ * Z ℓ ω) μ = β ⬝ᵥ (modelCovMatrix Z μ *ᵥ β) := by
  have hmem : ∀ ℓ : Fin L, MemLp (fun ω ↦ β ℓ * Z ℓ ω) 2 μ := fun ℓ ↦ (hZ ℓ).const_mul (β ℓ)
  have hfun : (fun ω ↦ ∑ ℓ, β ℓ * Z ℓ ω) = ∑ ℓ, (fun ω ↦ β ℓ * Z ℓ ω) := by ext ω; simp
  rw [hfun, variance_sum hmem]
  simp only [dotProduct, mulVec, modelCovMatrix_apply, mul_sum]
  refine sum_congr rfl fun ℓ _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

/-- Positive semidefiniteness of `modelCovMatrix` when every $Z_\ell \in L^2(\mu)$. -/
theorem posSemidef_modelCovMatrix {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ) :
    (modelCovMatrix Z μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_modelCovMatrix Z μ)) fun β ↦ ?_
  simp only [star_trivial, ← variance_linearComb_eq_dotProduct_mulVec hZ β]
  exact variance_nonneg _ μ

end ModelMoments

/-! ### 2. Model Groups, Restriction/Prolongation, and Normal-Equation Operators -/

section ModelGroups

/-- Index type of all nonempty model groups $S \subseteq \mathrm{Fin}\,L$. -/
abbrev AllModelGroups (L : ℕ) : Type := {S : Finset (Fin L) // S.Nonempty}

/-- Underlying model group finset $S^k \subseteq \mathrm{Fin}\,L$. -/
def allModelGroup (L : ℕ) (k : AllModelGroups L) : Finset (Fin L) := k.val

lemma allModelGroup_def (L : ℕ) (k : AllModelGroups L) : allModelGroup L k = k.val := by rfl

@[simp, grind =]
lemma allModelGroup_apply (L : ℕ) (k : AllModelGroups L) : allModelGroup L k = k.val := by rfl

/-- Every group in `AllModelGroups` is nonempty. -/
theorem allModelGroup_nonempty (L : ℕ) (k : AllModelGroups L) : (allModelGroup L k).Nonempty := by
  exact k.property

/-- Restriction matrix $R^S \in \mathbb{R}^{|S| \times L}$ mapping $v \mapsto (v_\ell)_S$. -/
def restrictionMatrix {L : ℕ} (S : Finset (Fin L)) : Matrix {ℓ // ℓ ∈ S} (Fin L) ℝ :=
  Matrix.of fun i j ↦ if i.val = j then 1 else 0

lemma restrictionMatrix_def {L : ℕ} (S : Finset (Fin L)) :
    restrictionMatrix S = Matrix.of fun i j ↦ if i.val = j then 1 else 0 := by rfl

@[simp, grind =]
lemma restrictionMatrix_apply {L : ℕ} (S : Finset (Fin L)) (i : {ℓ // ℓ ∈ S}) (j : Fin L) :
    restrictionMatrix S i j = if i.val = j then 1 else 0 := by rfl

/-- Prolongation matrix $P^S = (R^S)^\top \in \mathbb{R}^{L \times |S|}$ extending by zero. -/
def prolongationMatrix {L : ℕ} (S : Finset (Fin L)) : Matrix (Fin L) {ℓ // ℓ ∈ S} ℝ :=
  (restrictionMatrix S)ᵀ

lemma prolongationMatrix_def {L : ℕ} (S : Finset (Fin L)) :
    prolongationMatrix S = (restrictionMatrix S)ᵀ := by rfl

@[simp, grind =]
lemma prolongationMatrix_apply {L : ℕ} (S : Finset (Fin L)) (j : Fin L) (i : {ℓ // ℓ ∈ S}) :
    prolongationMatrix S j i = if i.val = j then 1 else 0 := by rfl

@[simp, grind =]
lemma restrictionMatrix_mulVec {L : ℕ} (S : Finset (Fin L)) (v : Fin L → ℝ)
    (i : {ℓ // ℓ ∈ S}) : (restrictionMatrix S *ᵥ v) i = v i.val := by simp [mulVec, dotProduct]

/-- Action of `prolongationMatrix`: $(P^S u)_j = u_j$ if $j \in S$, else $0$. -/
lemma prolongationMatrix_mulVec {L : ℕ} (S : Finset (Fin L)) (u : {ℓ // ℓ ∈ S} → ℝ)
    (j : Fin L) :
    (prolongationMatrix S *ᵥ u) j = if hj : j ∈ S then u ⟨j, hj⟩ else 0 := by
  classical
  simp only [mulVec, dotProduct, prolongationMatrix_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hi; have hne : i.val ≠ j := fun h ↦ hi (Subtype.ext h); simp [hne]
    · intro h; exact (h (mem_univ _)).elim
  · refine sum_eq_zero fun i _ ↦ ?_
    have hne : i.val ≠ j := fun h ↦ hj (h ▸ i.property); simp [hne]

/-- Support property of `prolongationMatrix`: $(P^S u)_j = 0$ for $j \notin S$. -/
lemma prolongationMatrix_mulVec_of_notMem {L : ℕ} {S : Finset (Fin L)}
    (u : {ℓ // ℓ ∈ S} → ℝ) {j : Fin L} (hj : j ∉ S) : (prolongationMatrix S *ᵥ u) j = 0 := by
  rw [prolongationMatrix_mulVec]; simp [hj]

/-- Value of `prolongationMatrix` on $j \in S$. -/
lemma prolongationMatrix_mulVec_of_mem {L : ℕ} {S : Finset (Fin L)}
    (u : {ℓ // ℓ ∈ S} → ℝ) {j : Fin L} (hj : j ∈ S) :
    (prolongationMatrix S *ᵥ u) j = u ⟨j, hj⟩ := by rw [prolongationMatrix_mulVec]; simp [hj]

/-- Adjoint identity between prolongation and restriction: $(P^S u) \cdot v = u \cdot (R^S v)$. -/
lemma dotProduct_prolongationMatrix_mulVec {L : ℕ} (S : Finset (Fin L))
    (u : {ℓ // ℓ ∈ S} → ℝ) (v : Fin L → ℝ) :
    (prolongationMatrix S *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (restrictionMatrix S *ᵥ v) := by
  rw [prolongationMatrix_def, mulVec_transpose, dotProduct_mulVec]

/-- A vector supported in $S$ is reconstructed by prolonging its restriction:
$P^S (R^S v) = v$. -/
lemma prolongationMatrix_mulVec_restrictionMatrix_eq {L : ℕ} {S : Finset (Fin L)}
    {v : Fin L → ℝ} (hv : ∀ ℓ, ℓ ∉ S → v ℓ = 0) :
    prolongationMatrix S *ᵥ (restrictionMatrix S *ᵥ v) = v := by
  ext j
  by_cases hj : j ∈ S
  · rw [prolongationMatrix_mulVec_of_mem _ hj, restrictionMatrix_mulVec]
  · rw [prolongationMatrix_mulVec_of_notMem _ hj, hv j hj]

/-- Restriction followed by prolongation is the identity on $\mathbb{R}^{|S|}$: $R^S P^S = I$. -/
lemma restrictionMatrix_mul_prolongationMatrix {L : ℕ} (S : Finset (Fin L)) :
    restrictionMatrix S * prolongationMatrix S = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i.val]
  · simp only [restrictionMatrix_apply, prolongationMatrix_apply, ↓reduceIte, one_mul]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : k.val ≠ i.val := fun h ↦ hik (Subtype.ext h.symm); simp [hik, hne]
  · intro j _ hj; simp [restrictionMatrix_apply, hj.symm]
  · intro h; exact (h (mem_univ _)).elim

/-- Principal submatrix $C^S = C_{S, S} \in \mathbb{R}^{|S| \times |S|}$ of $C$. -/
def groupCovMatrix {L : ℕ} (C : Matrix (Fin L) (Fin L) ℝ) (S : Finset (Fin L)) :
    Matrix {ℓ // ℓ ∈ S} {ℓ // ℓ ∈ S} ℝ := C.submatrix Subtype.val Subtype.val

lemma groupCovMatrix_def {L : ℕ} (C : Matrix (Fin L) (Fin L) ℝ) (S : Finset (Fin L)) :
    groupCovMatrix C S = C.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =]
lemma groupCovMatrix_apply {L : ℕ} (C : Matrix (Fin L) (Fin L) ℝ) (S : Finset (Fin L))
    (i j : {ℓ // ℓ ∈ S}) : groupCovMatrix C S i j = C i.val j.val := by rfl

/-- Matrix-product identity $C^S = R^S C P^S$. -/
theorem groupCovMatrix_eq_mul {L : ℕ} (C : Matrix (Fin L) (Fin L) ℝ) (S : Finset (Fin L)) :
    groupCovMatrix C S = restrictionMatrix S * C * prolongationMatrix S := by
  ext i j
  rw [groupCovMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single j.val]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i.val]
    · simp [restrictionMatrix_apply, prolongationMatrix_apply]
    · intro a _ ha; simp [restrictionMatrix_apply, ha.symm]
    · intro h; exact (h (mem_univ _)).elim
  · intro b _ hb; simp [prolongationMatrix_apply, hb.symm]
  · intro h; exact (h (mem_univ _)).elim

/-- Every principal submatrix `groupCovMatrix` of a positive definite matrix is pos. def. -/
theorem posDef_groupCovMatrix {L : ℕ} {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    (S : Finset (Fin L)) : (groupCovMatrix C S).PosDef := hC.submatrix Subtype.val_injective

/-- Quadratic form identity for $v$ supported in $S$:
$v^\top C v = (R^S v)^\top C^S (R^S v)$. -/
lemma dotProduct_mulVec_eq_groupCovMatrix {L : ℕ} (C : Matrix (Fin L) (Fin L) ℝ)
    {S : Finset (Fin L)} {v : Fin L → ℝ} (hv : ∀ ℓ, ℓ ∉ S → v ℓ = 0) :
    v ⬝ᵥ (C *ᵥ v) = (restrictionMatrix S *ᵥ v) ⬝ᵥ
      (groupCovMatrix C S *ᵥ (restrictionMatrix S *ᵥ v)) := by
  have hrecon := prolongationMatrix_mulVec_restrictionMatrix_eq hv
  conv_lhs => rw [← hrecon]
  rw [dotProduct_prolongationMatrix_mulVec, groupCovMatrix_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec]

private lemma groupProj_transpose {L : ℕ} {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.IsSymm)
    (S : Finset (Fin L)) :
    (prolongationMatrix S * (groupCovMatrix C S)⁻¹ * restrictionMatrix S)ᵀ =
      prolongationMatrix S * (groupCovMatrix C S)⁻¹ * restrictionMatrix S := by
  have hCS : (groupCovMatrix C S)ᵀ = groupCovMatrix C S := by
    ext i j; simp only [transpose_apply, groupCovMatrix_apply]; exact hC.apply i.val j.val
  rw [transpose_mul, transpose_mul, prolongationMatrix_def, transpose_transpose,
    transpose_nonsing_inv, hCS, Matrix.mul_assoc]

/-- Normal-equation matrix $\Psi(m) = \sum_k m_k P^{S_k} (C^{S_k})^{-1} R^{S_k}$. -/
noncomputable def psiMatrix {ι : Type*} [Fintype ι] {L : ℕ}
    (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L)) (m : ι → ℕ) :
    Matrix (Fin L) (Fin L) ℝ :=
  ∑ k, (m k : ℝ) • (prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
    restrictionMatrix (S k))

lemma psiMatrix_def {ι : Type*} [Fintype ι] {L : ℕ}
    (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L)) (m : ι → ℕ) :
    psiMatrix C S m = ∑ k, (m k : ℝ) • (prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
      restrictionMatrix (S k)) := by rfl

/-- Action of `psiMatrix` on a vector $x \in \mathbb{R}^L$. -/
lemma psiMatrix_mulVec {ι : Type*} [Fintype ι] {L : ℕ}
    (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L)) (m : ι → ℕ) (x : Fin L → ℝ) :
    psiMatrix C S m *ᵥ x = ∑ k, (m k : ℝ) • ((prolongationMatrix (S k) *
      (groupCovMatrix C (S k))⁻¹ * restrictionMatrix (S k)) *ᵥ x) := by
  rw [psiMatrix_def, sum_mulVec]
  exact sum_congr rfl fun k _ ↦ by rw [smul_mulVec]

/-- Quadratic form of `psiMatrix`:
$v^\top \Psi(m) v = \sum_k m_k (R^{S_k} v)^\top (C^{S_k})^{-1} (R^{S_k} v)$. -/
lemma dotProduct_psiMatrix_mulVec {ι : Type*} [Fintype ι] {L : ℕ}
    (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L)) (m : ι → ℕ) (v : Fin L → ℝ) :
    v ⬝ᵥ (psiMatrix C S m *ᵥ v) = ∑ k, (m k : ℝ) * ((restrictionMatrix (S k) *ᵥ v) ⬝ᵥ
      ((groupCovMatrix C (S k))⁻¹ *ᵥ (restrictionMatrix (S k) *ᵥ v))) := by
  rw [psiMatrix_mulVec, dotProduct_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_comm,
    dotProduct_prolongationMatrix_mulVec, dotProduct_comm, ← mulVec_mulVec]

/-- Symmetry of `psiMatrix` whenever $C$ is symmetric. -/
theorem isSymm_psiMatrix {ι : Type*} [Fintype ι] {L : ℕ}
    {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.IsSymm) (S : ι → Finset (Fin L)) (m : ι → ℕ) :
    (psiMatrix C S m).IsSymm := by
  rw [Matrix.IsSymm, psiMatrix_def, transpose_sum]
  exact sum_congr rfl fun k _ ↦ by rw [transpose_smul, groupProj_transpose hC (S k)]

/-- Positive semidefiniteness of `psiMatrix` when $C$ is positive definite. -/
theorem posSemidef_psiMatrix {ι : Type*} [Fintype ι] {L : ℕ}
    {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef) (S : ι → Finset (Fin L)) (m : ι → ℕ) :
    (psiMatrix C S m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_psiMatrix hC.isHermitian.isSymm S m)) fun v ↦ ?_
  simp only [star_trivial, dotProduct_psiMatrix_mulVec]
  refine sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  have hinv : (groupCovMatrix C (S k))⁻¹.PosDef := (posDef_groupCovMatrix hC (S k)).inv
  simpa only [star_trivial] using hinv.posSemidef.dotProduct_mulVec_nonneg _

end ModelGroups

/-! ### 3. Product-Space Sample Model and Linear Estimators -/

section SampleSpaceDefs

/-- The product sample space $\prod_{k \in \iota} \Omega^{m_k}$ carrying $m_k$ independent
samples for each model group $k \in \iota$. -/
abbrev SampleSpace {ι : Type*} (Ω : Type*) (m : ι → ℕ) : Type _ := (k : ι) → Fin (m k) → Ω

section AvgGroupCoeff

variable {ι : Type*} {L : ℕ}

/-- Group-summed coefficient vector $\beta^k = \sum_{i = 1}^{m_k} \gamma^k_i$ (vanishing when
$m_k = 0$) matching `generalSampleEstimator` with `linearGroupEstimator`. -/
noncomputable def avgGroupCoeff (m : ι → ℕ)
    (γ : (k : ι) → Fin (m k) → Fin L → ℝ) (k : ι) : Fin L → ℝ :=
  if m k = 0 then 0 else ∑ i : Fin (m k), γ k i

lemma avgGroupCoeff_def (m : ι → ℕ) (γ : (k : ι) → Fin (m k) → Fin L → ℝ) :
    avgGroupCoeff m γ = fun k ↦ if m k = 0 then 0 else ∑ i : Fin (m k), γ k i := by rfl

@[simp, grind =]
lemma avgGroupCoeff_apply (m : ι → ℕ) (γ : (k : ι) → Fin (m k) → Fin L → ℝ) (k : ι) :
    avgGroupCoeff m γ k = if m k = 0 then 0 else ∑ i : Fin (m k), γ k i := by rfl

/-- Equality of `avgGroupCoeff` with the full sum $\sum_{i = 1}^{m_k} \gamma^k_i$. -/
lemma avgGroupCoeff_eq_sum (m : ι → ℕ) (γ : (k : ι) → Fin (m k) → Fin L → ℝ) (k : ι) :
    avgGroupCoeff m γ k = ∑ i : Fin (m k), γ k i := by
  rw [avgGroupCoeff_apply]
  split_ifs with hmk
  · exact (Finset.sum_eq_zero fun i _ ↦ by have := i.isLt; omega).symm
  · rfl

/-- `avgGroupCoeff` vanishes when $m_k = 0$. -/
lemma avgGroupCoeff_eq_zero_of_zero {m : ι → ℕ}
    (γ : (k : ι) → Fin (m k) → Fin L → ℝ) {k : ι} (hmk : m k = 0) :
    avgGroupCoeff m γ k = 0 := by simp [avgGroupCoeff_apply, hmk]

/-- Support preservation for `avgGroupCoeff`. -/
lemma avgGroupCoeff_supp {S : ι → Finset (Fin L)} {m : ι → ℕ}
    {γ : (k : ι) → Fin (m k) → Fin L → ℝ}
    (hsupp : ∀ k i ℓ, ℓ ∉ S k → γ k i ℓ = 0) (k : ι) (ℓ : Fin L) (hℓ : ℓ ∉ S k) :
    avgGroupCoeff m γ k ℓ = 0 := by
  rw [avgGroupCoeff_eq_sum, Finset.sum_apply]
  exact sum_eq_zero fun i _ ↦ hsupp k i ℓ hℓ

end AvgGroupCoeff

variable {Ω : Type*} {ι : Type*} [Fintype ι] {L : ℕ}

/-- Normal-equation right-hand side
$y(m) = \sum_k P^{S_k} (C^{S_k})^{-1} R^{S_k} \sum_{i = 1}^{m_k} Z(\omega^k_i) \in \mathbb{R}^L$.
-/
noncomputable def normalEqRHS (Z : Fin L → Ω → ℝ) (C : Matrix (Fin L) (Fin L) ℝ)
    (S : ι → Finset (Fin L)) (m : ι → ℕ) (ω : SampleSpace Ω m) : Fin L → ℝ :=
  ∑ k, (prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
    restrictionMatrix (S k)) *ᵥ (fun ℓ ↦ ∑ i : Fin (m k), Z ℓ (ω k i))

lemma normalEqRHS_def (Z : Fin L → Ω → ℝ) (C : Matrix (Fin L) (Fin L) ℝ)
    (S : ι → Finset (Fin L)) (m : ι → ℕ) (ω : SampleSpace Ω m) :
    normalEqRHS Z C S m ω = ∑ k, (prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
      restrictionMatrix (S k)) *ᵥ (fun ℓ ↦ ∑ i : Fin (m k), Z ℓ (ω k i)) := by rfl

@[simp, grind =]
lemma normalEqRHS_apply (Z : Fin L → Ω → ℝ) (C : Matrix (Fin L) (Fin L) ℝ)
    (S : ι → Finset (Fin L)) (m : ι → ℕ) (ω : SampleSpace Ω m) (j : Fin L) :
    normalEqRHS Z C S m ω j = ∑ k, ((prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
      restrictionMatrix (S k)) *ᵥ (fun ℓ ↦ ∑ i : Fin (m k), Z ℓ (ω k i))) j := by
  simp [normalEqRHS_def]

/-- Inner product identity for `normalEqRHS` when $C$ is symmetric. -/
theorem dotProduct_normalEqRHS_eq (Z : Fin L → Ω → ℝ) {C : Matrix (Fin L) (Fin L) ℝ}
    (hC : C.IsSymm) (S : ι → Finset (Fin L)) (m : ι → ℕ) (ω : SampleSpace Ω m)
    (x : Fin L → ℝ) :
    x ⬝ᵥ normalEqRHS Z C S m ω = ∑ k, ∑ i : Fin (m k), ∑ ℓ ∈ S k,
      ((prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
        restrictionMatrix (S k)) *ᵥ x) ℓ * Z ℓ (ω k i) := by
  rw [normalEqRHS_def, dotProduct_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  set M := prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ * restrictionMatrix (S k)
  rw [dotProduct_mulVec, ← mulVec_transpose, groupProj_transpose hC (S k)]
  have hsupp : ∀ ℓ : Fin L, ℓ ∉ S k → (M *ᵥ x) ℓ = 0 := fun ℓ hℓ ↦ by
    simp only [M, Matrix.mul_assoc, ← mulVec_mulVec]; exact prolongationMatrix_mulVec_of_notMem _ hℓ
  have hsub : (M *ᵥ x) ⬝ᵥ (fun ℓ ↦ ∑ i : Fin (m k), Z ℓ (ω k i)) =
      ∑ ℓ ∈ S k, (M *ᵥ x) ℓ * ∑ i : Fin (m k), Z ℓ (ω k i) :=
    (sum_subset (subset_univ (S k)) fun ℓ _ hℓ ↦ by simp [hsupp ℓ hℓ]).symm
  rw [hsub]; simp_rw [mul_sum]; exact sum_comm

/-- The general linear group estimator on `SampleSpace`:
$\widehat{\mu}_\alpha(\omega) = \sum_{k : m_k > 0} m_k^{-1} \sum_{i = 1}^{m_k}
\sum_{\ell \in S_k} \beta^k_\ell Z_\ell(\omega^k_i)$,
with unused groups ($m_k = 0$) contributing $0$. -/
noncomputable def linearGroupEstimator (Z : Fin L → Ω → ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (β : ι → Fin L → ℝ) : SampleSpace Ω m → ℝ :=
  fun ω ↦ ∑ k, if m k = 0 then 0 else
    (m k : ℝ)⁻¹ * ∑ i : Fin (m k), ∑ ℓ ∈ S k, β k ℓ * Z ℓ (ω k i)

lemma linearGroupEstimator_def (Z : Fin L → Ω → ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (β : ι → Fin L → ℝ) :
    linearGroupEstimator Z S m β = fun ω ↦ ∑ k, if m k = 0 then 0 else
      (m k : ℝ)⁻¹ * ∑ i : Fin (m k), ∑ ℓ ∈ S k, β k ℓ * Z ℓ (ω k i) := by rfl

@[simp, grind =]
lemma linearGroupEstimator_apply (Z : Fin L → Ω → ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (β : ι → Fin L → ℝ) (ω : SampleSpace Ω m) :
    linearGroupEstimator Z S m β ω = ∑ k, if m k = 0 then 0 else
      (m k : ℝ)⁻¹ * ∑ i : Fin (m k), ∑ ℓ ∈ S k, β k ℓ * Z ℓ (ω k i) := by rfl

/-- The theoretical variance sum $\sum_{k : m_k > 0} m_k^{-1} (\beta^k)^\top C \beta^k$. -/
noncomputable def groupVarianceSum (C : Matrix (Fin L) (Fin L) ℝ)
    (m : ι → ℕ) (β : ι → Fin L → ℝ) : ℝ :=
  ∑ k, if m k = 0 then 0 else (m k : ℝ)⁻¹ * (β k ⬝ᵥ (C *ᵥ β k))

lemma groupVarianceSum_def (C : Matrix (Fin L) (Fin L) ℝ)
    (m : ι → ℕ) (β : ι → Fin L → ℝ) :
    groupVarianceSum C m β =
      ∑ k, if m k = 0 then 0 else (m k : ℝ)⁻¹ * (β k ⬝ᵥ (C *ᵥ β k)) := by rfl

@[simp, grind =]
lemma groupVarianceSum_apply (C : Matrix (Fin L) (Fin L) ℝ)
    (m : ι → ℕ) (β : ι → Fin L → ℝ) :
    groupVarianceSum C m β =
      ∑ k, if m k = 0 then 0 else (m k : ℝ)⁻¹ * (β k ⬝ᵥ (C *ᵥ β k)) := by rfl

/-- Arbitrary sample-dependent linear estimator on `SampleSpace`:
$\widehat{\mu}(\omega) = \sum_k \sum_{i = 1}^{m_k} \sum_{\ell \in S_k}
\gamma^k_{i, \ell} Z_\ell(\omega^k_i)$. -/
noncomputable def generalSampleEstimator (Z : Fin L → Ω → ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (γ : (k : ι) → Fin (m k) → Fin L → ℝ) : SampleSpace Ω m → ℝ :=
  fun ω ↦ ∑ k, ∑ i : Fin (m k), ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ (ω k i)

lemma generalSampleEstimator_def (Z : Fin L → Ω → ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (γ : (k : ι) → Fin (m k) → Fin L → ℝ) :
    generalSampleEstimator Z S m γ =
      fun ω ↦ ∑ k, ∑ i : Fin (m k), ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ (ω k i) := by rfl

@[simp, grind =]
lemma generalSampleEstimator_apply (Z : Fin L → Ω → ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (γ : (k : ι) → Fin (m k) → Fin L → ℝ) (ω : SampleSpace Ω m) :
    generalSampleEstimator Z S m γ ω =
      ∑ k, ∑ i : Fin (m k), ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ (ω k i) := by rfl

end SampleSpaceDefs

section SampleSpaceMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}

private lemma memLp_subsetSum {μ : Measure Ω}
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ) (S : Finset (Fin L)) (v : Fin L → ℝ) :
    MemLp (fun ω ↦ ∑ ℓ ∈ S, v ℓ * Z ℓ ω) 2 μ := by
  have hfn : (fun ω ↦ ∑ ℓ ∈ S, v ℓ * Z ℓ ω) = ∑ ℓ ∈ S, fun ω ↦ v ℓ * Z ℓ ω := by ext ω; simp
  rw [hfn]
  exact memLp_finsetSum' S fun ℓ _ ↦ (hZ ℓ).const_mul (v ℓ)

private lemma memLp_groupTerm {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (S : ι → Finset (Fin L)) (m : ι → ℕ) (β : ι → Fin L → ℝ) (k : ι) :
    MemLp (fun (x : Fin (m k) → Ω) ↦ if m k = 0 then 0 else
      (m k : ℝ)⁻¹ * ∑ i : Fin (m k), ∑ ℓ ∈ S k, β k ℓ * Z ℓ (x i)) 2
      (Measure.pi fun _ : Fin (m k) ↦ μ) := by
  split_ifs with hmk
  · exact memLp_const 0
  · refine MemLp.const_mul ?_ (m k : ℝ)⁻¹
    have hsum : (fun (x : Fin (m k) → Ω) ↦ ∑ i : Fin (m k), ∑ ℓ ∈ S k, β k ℓ * Z ℓ (x i)) =
        ∑ i : Fin (m k), fun (x : Fin (m k) → Ω) ↦ ∑ ℓ ∈ S k, β k ℓ * Z ℓ (x i) := by
      ext x; simp
    rw [hsum]
    exact memLp_finsetSum' univ fun i _ ↦ (memLp_subsetSum hZ (S k) (β k)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin (m k) ↦ μ) i)

private lemma memLp_generalGroupTerm {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (S : ι → Finset (Fin L)) (m : ι → ℕ)
    (γ : (k : ι) → Fin (m k) → Fin L → ℝ) (k : ι) :
    MemLp (fun (x : Fin (m k) → Ω) ↦ ∑ i : Fin (m k), ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ (x i)) 2
      (Measure.pi fun _ : Fin (m k) ↦ μ) := by
  have hsum : (fun (x : Fin (m k) → Ω) ↦ ∑ i : Fin (m k), ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ (x i)) =
      ∑ i : Fin (m k), fun (x : Fin (m k) → Ω) ↦ ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ (x i) := by
    ext x; simp
  rw [hsum]
  exact memLp_finsetSum' univ fun i _ ↦ (memLp_subsetSum hZ (S k) (γ k i)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin (m k) ↦ μ) i)

private lemma inv_card_dotProduct_sum_le {n : ℕ} {C : Matrix (Fin L) (Fin L) ℝ}
    (hC : C.PosSemidef) (hn : n ≠ 0) (v : Fin n → Fin L → ℝ) :
    (n : ℝ)⁻¹ * ((∑ i, v i) ⬝ᵥ (C *ᵥ ∑ i, v i)) ≤ ∑ i, v i ⬝ᵥ (C *ᵥ v i) := by
  set S := ∑ i : Fin n, v i
  set vbar : Fin L → ℝ := (n : ℝ)⁻¹ • S
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hSymm : Cᵀ = C := hC.isHermitian.isSymm
  have hquad_nonneg : 0 ≤ ∑ i : Fin n, (v i - vbar) ⬝ᵥ (C *ᵥ (v i - vbar)) :=
    sum_nonneg fun i _ ↦ by simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg (v i - vbar)
  have hexpand : ∀ i : Fin n, (v i - vbar) ⬝ᵥ (C *ᵥ (v i - vbar)) =
      v i ⬝ᵥ (C *ᵥ v i) - 2 * (v i ⬝ᵥ (C *ᵥ vbar)) + vbar ⬝ᵥ (C *ᵥ vbar) := by
    intro i
    have hsym : vbar ⬝ᵥ (C *ᵥ v i) = v i ⬝ᵥ (C *ᵥ vbar) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSymm, dotProduct_comm]
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym]
    ring
  have hcross : ∑ i : Fin n, 2 * (v i ⬝ᵥ (C *ᵥ vbar)) = 2 * ((n : ℝ)⁻¹ * (S ⬝ᵥ (C *ᵥ S))) := by
    rw [← mul_sum, ← sum_dotProduct]
    simp only [vbar, mulVec_smul, dotProduct_smul, smul_eq_mul, S]
  have hdiag : ∑ _i : Fin n, vbar ⬝ᵥ (C *ᵥ vbar) = (n : ℝ)⁻¹ * (S ⬝ᵥ (C *ᵥ S)) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [vbar, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  simp_rw [hexpand, sum_add_distrib, sum_sub_distrib] at hquad_nonneg
  rw [hcross, hdiag] at hquad_nonneg
  linarith

variable {ι : Type*} [Fintype ι]

/-- The product probability measure on `SampleSpace` giving $m_k$ independent draws from $\mu$
for each model group $k \in \iota$, mutually independent across groups. -/
noncomputable def sampleMeasure (μ : Measure Ω) (m : ι → ℕ) : Measure (SampleSpace Ω m) :=
  Measure.pi fun k ↦ Measure.pi fun _ : Fin (m k) ↦ μ

lemma sampleMeasure_def (μ : Measure Ω) (m : ι → ℕ) :
    sampleMeasure μ m = Measure.pi fun k ↦ Measure.pi fun _ : Fin (m k) ↦ μ := by rfl

/-- Product probability measure instance on `SampleSpace`. -/
instance instIsProbabilityMeasureSampleMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ι → ℕ) : IsProbabilityMeasure (sampleMeasure μ m) := by
  rw [sampleMeasure_def]
  infer_instance

/-- $L^2$-membership of `linearGroupEstimator` on `SampleSpace` when all models lie in
$L^2(\mu)$. -/
theorem memLp_linearGroupEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (S : ι → Finset (Fin L)) (m : ι → ℕ) (β : ι → Fin L → ℝ) :
    MemLp (linearGroupEstimator Z S m β) 2 (sampleMeasure μ m) := by
  have hfun : linearGroupEstimator Z S m β =
      ∑ k : ι, fun ω : SampleSpace Ω m ↦ if m k = 0 then 0 else
        (m k : ℝ)⁻¹ * ∑ i : Fin (m k), ∑ ℓ ∈ S k, β k ℓ * Z ℓ (ω k i) := by
    ext ω; simp [linearGroupEstimator_apply]
  rw [hfun, sampleMeasure_def]
  exact memLp_finsetSum' univ fun k _ ↦ (memLp_groupTerm hZ S m β k).comp_measurePreserving
    (measurePreserving_eval (fun k ↦ Measure.pi fun _ : Fin (m k) ↦ μ) k)

/-- Expectation of `linearGroupEstimator`: when $\beta^k$ is supported in $S_k$ and vanishes
whenever $m_k = 0$, the expectation equals $(\sum_k \beta^k) \cdot \mu_Z$. -/
theorem integral_linearGroupEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {β : ι → Fin L → ℝ}
    (hsupp : ∀ k ℓ, ℓ ∉ S k → β k ℓ = 0) (hzero : ∀ k, m k = 0 → β k = 0) :
    ∫ ω, linearGroupEstimator Z S m β ω ∂(sampleMeasure μ m) =
      (∑ k, β k) ⬝ᵥ modelMean Z μ := by
  let μk : (k : ι) → Measure (Fin (m k) → Ω) := fun k ↦ Measure.pi fun _ : Fin (m k) ↦ μ
  have hintZ : ∀ ℓ, Integrable (Z ℓ) μ := fun ℓ ↦ (hZ ℓ).integrable one_le_two
  simp only [linearGroupEstimator_apply, sampleMeasure_def]
  rw [integral_finsetSum]
  · rw [sum_dotProduct]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [integral_comp_eval (μ := μk) (i := k) (memLp_groupTerm hZ S m β k).aestronglyMeasurable]
    split_ifs with hmk
    · rw [integral_zero, hzero k hmk, zero_dotProduct]
    · have hmk' : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk
      rw [integral_const_mul, integral_finsetSum]
      · have hinner : ∀ i : Fin (m k),
            ∫ x : Fin (m k) → Ω, (∑ ℓ ∈ S k, β k ℓ * Z ℓ (x i)) ∂(μk k) =
              β k ⬝ᵥ modelMean Z μ := fun i ↦ by
          rw [integral_comp_eval (μ := fun _ : Fin (m k) ↦ μ) (i := i)
              (memLp_subsetSum hZ (S k) (β k)).aestronglyMeasurable, integral_finsetSum]
          · simp only [integral_const_mul, dotProduct, modelMean_apply]
            exact sum_subset (subset_univ (S k)) fun ℓ _ hℓ ↦ by simp [hsupp k ℓ hℓ]
          · intro ℓ _; exact (hintZ ℓ).const_mul (β k ℓ)
        simp only [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hmk']
      · intro i _
        exact ((memLp_subsetSum hZ (S k) (β k)).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin (m k) ↦ μ) i)).integrable one_le_two
  · intro k _
    exact ((memLp_groupTerm hZ S m β k).comp_measurePreserving
      (measurePreserving_eval μk k)).integrable one_le_two

/-- Exact variance formula for `linearGroupEstimator`:
$\mathrm{Var}(\widehat{\mu}_\alpha) = \sum_{k : m_k > 0} m_k^{-1} (\beta^k)^\top C \beta^k$. -/
theorem variance_linearGroupEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {β : ι → Fin L → ℝ}
    (hsupp : ∀ k ℓ, ℓ ∉ S k → β k ℓ = 0) :
    variance (linearGroupEstimator Z S m β) (sampleMeasure μ m) =
      groupVarianceSum (modelCovMatrix Z μ) m β := by
  let μk : (k : ι) → Measure (Fin (m k) → Ω) := fun k ↦ Measure.pi fun _ : Fin (m k) ↦ μ
  let Xk : (k : ι) → (Fin (m k) → Ω) → ℝ := fun k x ↦ if m k = 0 then 0 else
    (m k : ℝ)⁻¹ * ∑ i : Fin (m k), ∑ ℓ ∈ S k, β k ℓ * Z ℓ (x i)
  have hfun : linearGroupEstimator Z S m β = ∑ k : ι, fun ω : SampleSpace Ω m ↦ Xk k (ω k) := by
    ext ω; simp [linearGroupEstimator_apply, Xk]
  rw [hfun, sampleMeasure_def,
    variance_sum_pi (μ := μk) (X := Xk) (fun k ↦ memLp_groupTerm hZ S m β k),
    groupVarianceSum_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  dsimp only [Xk]
  split_ifs with hmk
  · exact variance_zero (μk k)
  · have hmk' : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk
    have hmul : (fun x : Fin (m k) → Ω ↦ (m k : ℝ)⁻¹ * ∑ i : Fin (m k),
        ∑ ℓ ∈ S k, β k ℓ * Z ℓ (x i)) =
        (m k : ℝ)⁻¹ • ∑ i : Fin (m k), fun x : Fin (m k) → Ω ↦
          ∑ ℓ ∈ S k, β k ℓ * Z ℓ (x i) := by ext x; simp
    rw [hmul, variance_smul,
      variance_sum_pi (μ := fun _ : Fin (m k) ↦ μ)
        (X := fun _ ω ↦ ∑ ℓ ∈ S k, β k ℓ * Z ℓ ω) (fun _ ↦ memLp_subsetSum hZ (S k) (β k))]
    have hsumEq : (fun ω ↦ ∑ ℓ ∈ S k, β k ℓ * Z ℓ ω) = fun ω ↦ ∑ ℓ : Fin L, β k ℓ * Z ℓ ω := by
      ext ω; exact sum_subset (subset_univ (S k)) fun ℓ _ hℓ ↦ by simp [hsupp k ℓ hℓ]
    rw [hsumEq, variance_linearComb_eq_dotProduct_mulVec hZ (β k),
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmk']

/-- Bias--variance MSE decomposition for `linearGroupEstimator` relative to $\mathbb{E}[Z_0]$. -/
theorem meanSquaredError_linearGroupEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ) (Z₀ : Ω → ℝ)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {β : ι → Fin L → ℝ}
    (hsupp : ∀ k ℓ, ℓ ∉ S k → β k ℓ = 0) (hzero : ∀ k, m k = 0 → β k = 0) :
    meanSquaredError (linearGroupEstimator Z S m β) (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ m) =
      ((∑ k, β k) ⬝ᵥ modelMean Z μ - ∫ ω, Z₀ ω ∂μ) ^ 2 +
        groupVarianceSum (modelCovMatrix Z μ) m β := by
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq
      (memLp_linearGroupEstimator hZ S m β) (∫ ω, Z₀ ω ∂μ),
    variance_linearGroupEstimator hZ hsupp, estimatorBias_apply,
    integral_linearGroupEstimator hZ hsupp hzero, add_comm]

/-- $L^2$-membership of `generalSampleEstimator` on `SampleSpace` when all models lie in
$L^2(\mu)$. -/
theorem memLp_generalSampleEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (S : ι → Finset (Fin L)) (m : ι → ℕ) (γ : (k : ι) → Fin (m k) → Fin L → ℝ) :
    MemLp (generalSampleEstimator Z S m γ) 2 (sampleMeasure μ m) := by
  have hfun : generalSampleEstimator Z S m γ =
      ∑ k : ι, fun ω : SampleSpace Ω m ↦
        ∑ i : Fin (m k), ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ (ω k i) := by
    ext ω; simp [generalSampleEstimator_apply]
  rw [hfun, sampleMeasure_def]
  exact memLp_finsetSum' univ fun k _ ↦ (memLp_generalGroupTerm hZ S m γ k).comp_measurePreserving
    (measurePreserving_eval (fun k ↦ Measure.pi fun _ : Fin (m k) ↦ μ) k)

/-- Expectation of `generalSampleEstimator` when each $\gamma^k_i$ is supported in $S_k$. -/
theorem integral_generalSampleEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {γ : (k : ι) → Fin (m k) → Fin L → ℝ}
    (hsupp : ∀ k i ℓ, ℓ ∉ S k → γ k i ℓ = 0) :
    ∫ ω, generalSampleEstimator Z S m γ ω ∂(sampleMeasure μ m) =
      (∑ k, ∑ i : Fin (m k), γ k i) ⬝ᵥ modelMean Z μ := by
  let μk : (k : ι) → Measure (Fin (m k) → Ω) := fun k ↦ Measure.pi fun _ : Fin (m k) ↦ μ
  have hintZ : ∀ ℓ, Integrable (Z ℓ) μ := fun ℓ ↦ (hZ ℓ).integrable one_le_two
  simp only [generalSampleEstimator_apply, sampleMeasure_def]
  rw [integral_finsetSum]
  · rw [sum_dotProduct]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [integral_comp_eval (μ := μk) (i := k)
        (memLp_generalGroupTerm hZ S m γ k).aestronglyMeasurable, integral_finsetSum]
    · rw [sum_dotProduct]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [integral_comp_eval (μ := fun _ : Fin (m k) ↦ μ) (i := i)
          (memLp_subsetSum hZ (S k) (γ k i)).aestronglyMeasurable, integral_finsetSum]
      · simp only [integral_const_mul, dotProduct, modelMean_apply]
        exact sum_subset (subset_univ (S k)) fun ℓ _ hℓ ↦ by simp [hsupp k i ℓ hℓ]
      · intro ℓ _; exact (hintZ ℓ).const_mul (γ k i ℓ)
    · intro i _
      exact ((memLp_subsetSum hZ (S k) (γ k i)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin (m k) ↦ μ) i)).integrable one_le_two
  · intro k _
    exact ((memLp_generalGroupTerm hZ S m γ k).comp_measurePreserving
      (measurePreserving_eval μk k)).integrable one_le_two

/-- Exact variance formula for `generalSampleEstimator` when each $\gamma^k_i$ is supported in
$S_k$. -/
theorem variance_generalSampleEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {γ : (k : ι) → Fin (m k) → Fin L → ℝ}
    (hsupp : ∀ k i ℓ, ℓ ∉ S k → γ k i ℓ = 0) :
    variance (generalSampleEstimator Z S m γ) (sampleMeasure μ m) =
      ∑ k, ∑ i : Fin (m k), γ k i ⬝ᵥ (modelCovMatrix Z μ *ᵥ γ k i) := by
  let μk : (k : ι) → Measure (Fin (m k) → Ω) := fun k ↦ Measure.pi fun _ : Fin (m k) ↦ μ
  let Xk : (k : ι) → (Fin (m k) → Ω) → ℝ :=
    fun k x ↦ ∑ i : Fin (m k), ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ (x i)
  have hfun : generalSampleEstimator Z S m γ =
      ∑ k : ι, fun ω : SampleSpace Ω m ↦ Xk k (ω k) := by
    ext ω; simp [generalSampleEstimator_apply, Xk]
  rw [hfun, sampleMeasure_def,
    variance_sum_pi (μ := μk) (X := Xk) (fun k ↦ memLp_generalGroupTerm hZ S m γ k)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hkfun : Xk k =
      ∑ i : Fin (m k), fun x : Fin (m k) → Ω ↦ ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ (x i) := by
    ext x; simp [Xk]
  rw [hkfun, variance_sum_pi (μ := fun _ : Fin (m k) ↦ μ)
    (X := fun i ω ↦ ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ ω)
    (fun i ↦ memLp_subsetSum hZ (S k) (γ k i))]
  refine sum_congr rfl fun i _ ↦ ?_
  have hsumEq : (fun ω ↦ ∑ ℓ ∈ S k, γ k i ℓ * Z ℓ ω) =
      fun ω ↦ ∑ ℓ : Fin L, γ k i ℓ * Z ℓ ω := by
    ext ω; exact sum_subset (subset_univ (S k)) fun ℓ _ hℓ ↦ by simp [hsupp k i ℓ hℓ]
  rw [hsumEq, variance_linearComb_eq_dotProduct_mulVec hZ (γ k i)]

/-- Jensen variance reduction: replacing arbitrary sample-dependent group weights $\gamma^k_i$ by
their group sum $\beta^k = \sum_{i = 1}^{m_k} \gamma^k_i$ inside `groupVarianceSum` cannot
increase the variance. -/
theorem groupVarianceSum_le_variance_generalSampleEstimator
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {γ : (k : ι) → Fin (m k) → Fin L → ℝ}
    (hsupp : ∀ k i ℓ, ℓ ∉ S k → γ k i ℓ = 0) :
    groupVarianceSum (modelCovMatrix Z μ) m (fun k ↦ ∑ i : Fin (m k), γ k i) ≤
      variance (generalSampleEstimator Z S m γ) (sampleMeasure μ m) := by
  rw [variance_generalSampleEstimator hZ hsupp, groupVarianceSum_apply]
  refine sum_le_sum fun k _ ↦ ?_
  split_ifs with hmk
  · exact sum_nonneg fun i _ ↦ by have := i.isLt; omega
  · exact inv_card_dotProduct_sum_le (posSemidef_modelCovMatrix hZ) hmk (γ k)

end SampleSpaceMeasure

end Papers.arxiv_2012_03658
