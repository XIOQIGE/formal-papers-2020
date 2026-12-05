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

public import Papers.arxiv_2012_03658.BLUEModel
public import Papers.arxiv_2012_03658.ContinuousAllocation
public import Mathlib.Data.ENat.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Multilevel BLUE Normal Equations, SAOB Optimality, and Non-Vacuity

Formalizes the Multilevel Best Linear Unbiased Estimator (BLUE), its normal-equation solution
bridge, Sample Allocation Optimal BLUE ($\mathrm{SAOB}$ and $\mathrm{SAOB}, q$) variance
minimality and complexity optimality (for both group estimators, general sample-varying linear
estimators, and canonical `AllModelGroups` embeddings), and a correlated three-model non-vacuity
witness from Sections 2.1--2.2 and Section 3 of Schaden and Ullmann (`arXiv:2012.03658`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_03658.IsFeasibleBLUE`,
  `Papers.arxiv_2012_03658.isFeasibleBLUE_of_linearUnbiased`,
  `Papers.arxiv_2012_03658.blueCoeffOfSol`, `Papers.arxiv_2012_03658.blueCoeff`,
  `Papers.arxiv_2012_03658.blueVariance`, `Papers.arxiv_2012_03658.blueEstimator`,
  `Papers.arxiv_2012_03658.IsBLUENormalSol`,
  `Papers.arxiv_2012_03658.isBLUENormalSol_exists`,
  `Papers.arxiv_2012_03658.dotProduct_isBLUENormalSol_eq_blueEstimator`
- `Papers.arxiv_2012_03658.groupCost`, `Papers.arxiv_2012_03658.allocationCost`,
  `Papers.arxiv_2012_03658.IsAdmissibleSAOBAllocation`,
  `Papers.arxiv_2012_03658.IsSAOBAllocation`,
  `Papers.arxiv_2012_03658.exists_isSAOBAllocation`,
  `Papers.arxiv_2012_03658.saob_variance_minimal`,
  `Papers.arxiv_2012_03658.saob_variance_minimal_generalSample`,
  `Papers.arxiv_2012_03658.saob_complexity_optimal`,
  `Papers.arxiv_2012_03658.saob_complexity_optimal_generalSample`,
  `Papers.arxiv_2012_03658.saob_variance_minimal_allModelGroups`,
  `Papers.arxiv_2012_03658.saob_complexity_optimal_allModelGroups`
- `Papers.arxiv_2012_03658.witnessUniformMeasure`,
  `Papers.arxiv_2012_03658.witnessCorrelatedModels`,
  `Papers.arxiv_2012_03658.posDef_modelCovMatrix_witnessCorrelatedModels`,
  `Papers.arxiv_2012_03658.witness_saob_and_optContinuousSamples_nonvacuous`,
  `Papers.arxiv_2012_03658.witness_blueNormalSol_and_allModelGroups_nonvacuous`

## Source correspondence

- `\label{section_blue}`, `\label{blue}`: `IsFeasibleBLUE`, `isFeasibleBLUE_of_linearUnbiased`,
  `blueCoeffOfSol`, `blueCoeff`, `blueVariance`, `blueEstimator`, `IsBLUENormalSol`,
  `isBLUENormalSol_exists`, `dotProduct_isBLUENormalSol_eq_blueEstimator`.
- `\label{section_saob}`, `\label{theorem_saob_variance_minial}`:
  `groupCost`, `allocationCost`, `IsAdmissibleSAOBAllocation`, `IsSAOBAllocation`,
  `exists_isSAOBAllocation`, `saob_variance_minimal`, `saob_variance_minimal_generalSample`,
  `saob_variance_minimal_allModelGroups`.
- `\label{corollary_saob_complexity_optimal}`, `\label{remark_saob_kappa_complexity}`:
  `saob_complexity_optimal`, `saob_complexity_optimal_generalSample`,
  `saob_complexity_optimal_allModelGroups`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03658

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal Matrix

/-! ### 1. Multilevel BLUE, Gauss--Markov Minimality, and Normal-Equation Solution -/

section MultilevelBLUE

variable {ι : Type*} [Fintype ι] {L : ℕ}

/-- Feasibility of the normal equations $\Psi(m) x = \alpha$ for target linear functional
$\alpha \in \mathbb{R}^L$. This formulation applies without requiring $\Psi(m)$ to be
nonsingular. -/
def IsFeasibleBLUE (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (α : Fin L → ℝ) : Prop :=
  ∃ x : Fin L → ℝ, psiMatrix C S m *ᵥ x = α

/-- Definitional characterization of `IsFeasibleBLUE`. -/
lemma isFeasibleBLUE_def (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (α : Fin L → ℝ) :
    IsFeasibleBLUE C S m α ↔ ∃ x : Fin L → ℝ, psiMatrix C S m *ᵥ x = α := Iff.rfl

/-- Characterization of `IsFeasibleBLUE`. -/
@[simp, grind =]
lemma isFeasibleBLUE_iff (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (α : Fin L → ℝ) :
    IsFeasibleBLUE C S m α ↔ ∃ x : Fin L → ℝ, psiMatrix C S m *ᵥ x = α := Iff.rfl

private lemma restrictionMatrix_mulVec_eq_zero_of_psiMatrix_mulVec_eq_zero
    {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef) (S : ι → Finset (Fin L))
    (m : ι → ℕ) {v : Fin L → ℝ} (hv : psiMatrix C S m *ᵥ v = 0)
    {k : ι} (hmk : m k ≠ 0) :
    restrictionMatrix (S k) *ᵥ v = 0 := by
  have hsum : ∑ j : ι, (m j : ℝ) * ((restrictionMatrix (S j) *ᵥ v) ⬝ᵥ
      ((groupCovMatrix C (S j))⁻¹ *ᵥ (restrictionMatrix (S j) *ᵥ v))) = 0 := by
    rw [← dotProduct_psiMatrix_mulVec, hv, dotProduct_zero]
  have hnonneg : ∀ j ∈ (univ : Finset ι), 0 ≤ (m j : ℝ) * ((restrictionMatrix (S j) *ᵥ v) ⬝ᵥ
      ((groupCovMatrix C (S j))⁻¹ *ᵥ (restrictionMatrix (S j) *ᵥ v))) := fun j _ ↦ by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    simpa only [star_trivial] using
      (posDef_groupCovMatrix hC (S j)).inv.posSemidef.dotProduct_mulVec_nonneg _
  have hk0 : (m k : ℝ) * ((restrictionMatrix (S k) *ᵥ v) ⬝ᵥ
      ((groupCovMatrix C (S k))⁻¹ *ᵥ (restrictionMatrix (S k) *ᵥ v))) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum k (mem_univ k)
  have hquad0 : (restrictionMatrix (S k) *ᵥ v) ⬝ᵥ
      ((groupCovMatrix C (S k))⁻¹ *ᵥ (restrictionMatrix (S k) *ᵥ v)) = 0 := by
    rcases mul_eq_zero.mp hk0 with h | h
    · exact absurd (Nat.cast_eq_zero.mp h) hmk
    · exact h
  by_contra hne
  have hpos := (posDef_groupCovMatrix hC (S k)).inv.dotProduct_mulVec_pos hne
  simp only [star_trivial] at hpos
  linarith

private lemma toEuclideanLin_ofLp (A : Matrix (Fin L) (Fin L) ℝ) (v : EuclideanSpace ℝ (Fin L)) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  ext i
  simp [Matrix.toEuclideanLin, mulVec, dotProduct]

/-- Any linear unbiased estimator with coefficients $\beta$ supported in $S_k$ and vanishing when
$m_k = 0$ ensures feasibility of the normal equations $\Psi(m) x = \sum_k \beta^k$ whenever $C$ is
positive definite. -/
theorem isFeasibleBLUE_of_linearUnbiased {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {β : ι → Fin L → ℝ} {α : Fin L → ℝ}
    (hsupp : ∀ k ℓ, ℓ ∉ S k → β k ℓ = 0) (hzero : ∀ k, m k = 0 → β k = 0)
    (hsum : ∑ k, β k = α) :
    IsFeasibleBLUE C S m α := by
  let Ψ := psiMatrix C S m
  let αE : EuclideanSpace ℝ (Fin L) := (EuclideanSpace.equiv (Fin L) ℝ).symm α
  have hΨherm : Ψ.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_psiMatrix hC.isHermitian.isSymm S m)
  have hmem : αE ∈ (LinearMap.ker Ψ.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hv0 : Ψ *ᵥ v.ofLp = 0 := by
      have := congrArg WithLp.ofLp hv
      rw [toEuclideanLin_ofLp] at this
      exact this
    have hdot : α ⬝ᵥ v.ofLp = 0 := by
      rw [← hsum, sum_dotProduct]
      refine sum_eq_zero fun k _ ↦ ?_
      by_cases hmk : m k = 0
      · rw [hzero k hmk, zero_dotProduct]
      · have hRv : restrictionMatrix (S k) *ᵥ v.ofLp = 0 :=
          restrictionMatrix_mulVec_eq_zero_of_psiMatrix_mulVec_eq_zero hC S m hv0 hmk
        rw [← prolongationMatrix_mulVec_restrictionMatrix_eq (hsupp k),
          dotProduct_prolongationMatrix_mulVec, hRv, dotProduct_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [αE, dotProduct_comm] using hdot
  rw [LinearMap.orthogonal_ker, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hΨherm.eq] at hmem
  rcases hmem with ⟨x, hx⟩
  refine ⟨x.ofLp, ?_⟩
  have := congrArg WithLp.ofLp hx
  rw [toEuclideanLin_ofLp] at this
  simpa [αE, Ψ] using this

omit [Fintype ι] in
/-- The group-$k$ BLUE coefficient vector associated with a normal-equation solution $x$:
$m_k P^{S_k} (C^{S_k})^{-1} R^{S_k} x$. -/
noncomputable def blueCoeffOfSol (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (x : Fin L → ℝ) (k : ι) : Fin L → ℝ :=
  (m k : ℝ) • ((prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
    restrictionMatrix (S k)) *ᵥ x)

omit [Fintype ι] in
/-- Definitional expansion of `blueCoeffOfSol`. -/
lemma blueCoeffOfSol_def (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (x : Fin L → ℝ) (k : ι) :
    blueCoeffOfSol C S m x k =
      (m k : ℝ) • ((prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
        restrictionMatrix (S k)) *ᵥ x) := by rfl

omit [Fintype ι] in
/-- Evaluation of `blueCoeffOfSol`. -/
@[simp, grind =]
lemma blueCoeffOfSol_apply (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (x : Fin L → ℝ) (k : ι) :
    blueCoeffOfSol C S m x k =
      (m k : ℝ) • ((prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
        restrictionMatrix (S k)) *ᵥ x) := by rfl

/-- Solution-independence of `blueCoeffOfSol`: any two solutions $x_1, x_2$ of
$\Psi(m) x = \alpha$ produce the exact same group coefficients when $C$ is positive definite. -/
theorem blueCoeffOfSol_eq_of_psiMatrix_mulVec_eq {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {α x₁ x₂ : Fin L → ℝ}
    (hx₁ : psiMatrix C S m *ᵥ x₁ = α) (hx₂ : psiMatrix C S m *ᵥ x₂ = α) (k : ι) :
    blueCoeffOfSol C S m x₁ k = blueCoeffOfSol C S m x₂ k := by
  by_cases hmk : m k = 0
  · simp [blueCoeffOfSol_apply, hmk]
  · have hdiff : psiMatrix C S m *ᵥ (x₁ - x₂) = 0 := by
      rw [mulVec_sub, hx₁, hx₂, sub_self]
    have hRdiff : restrictionMatrix (S k) *ᵥ (x₁ - x₂) = 0 :=
      restrictionMatrix_mulVec_eq_zero_of_psiMatrix_mulVec_eq_zero hC S m hdiff hmk
    have hReq : restrictionMatrix (S k) *ᵥ x₁ = restrictionMatrix (S k) *ᵥ x₂ := by
      rw [mulVec_sub] at hRdiff
      exact sub_eq_zero.mp hRdiff
    simp only [blueCoeffOfSol_apply, ← mulVec_mulVec, hReq]

/-- Solution-independence of the BLUE variance quadratic form $\alpha^\top x$ for any two
solutions of $\Psi(m) x = \alpha$ when $C$ is symmetric. -/
theorem dotProduct_eq_of_psiMatrix_mulVec_eq {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.IsSymm)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {α x₁ x₂ : Fin L → ℝ}
    (hx₁ : psiMatrix C S m *ᵥ x₁ = α) (hx₂ : psiMatrix C S m *ᵥ x₂ = α) :
    α ⬝ᵥ x₁ = α ⬝ᵥ x₂ := by
  have hΨ : (psiMatrix C S m)ᵀ = psiMatrix C S m := isSymm_psiMatrix hC S m
  calc
    α ⬝ᵥ x₁ = (psiMatrix C S m *ᵥ x₂) ⬝ᵥ x₁ := by rw [hx₂]
    _ = x₁ ⬝ᵥ (psiMatrix C S m *ᵥ x₂) := dotProduct_comm _ _
    _ = ((psiMatrix C S m)ᵀ *ᵥ x₁) ⬝ᵥ x₂ := by rw [dotProduct_mulVec, ← mulVec_transpose]
    _ = (psiMatrix C S m *ᵥ x₁) ⬝ᵥ x₂ := by rw [hΨ]
    _ = α ⬝ᵥ x₂ := by rw [hx₁]

/-- The canonical Multilevel BLUE coefficient family $\beta^{\mathrm{BLUE}}$ for target $\alpha$,
equal to `blueCoeffOfSol` on any normal-equation solution when feasible, and $0$ otherwise. -/
noncomputable def blueCoeff (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (α : Fin L → ℝ) : ι → Fin L → ℝ :=
  @dite _ (IsFeasibleBLUE C S m α) (Classical.propDecidable _)
    (fun h ↦ blueCoeffOfSol C S m (Classical.choose ((isFeasibleBLUE_iff C S m α).mp h)))
    (fun _ ↦ 0)

/-- Definitional expansion of `blueCoeff`. -/
lemma blueCoeff_def (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (α : Fin L → ℝ) :
    blueCoeff C S m α =
      @dite _ (IsFeasibleBLUE C S m α) (Classical.propDecidable _)
        (fun h ↦ blueCoeffOfSol C S m
          (Classical.choose ((isFeasibleBLUE_iff C S m α).mp h)))
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `blueCoeff` at any solution $x$ of $\Psi(m) x = \alpha$ when
$C$ is positive definite. -/
theorem blueCoeff_eq_of_sol {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {α x : Fin L → ℝ}
    (hx : psiMatrix C S m *ᵥ x = α) (k : ι) :
    blueCoeff C S m α k = blueCoeffOfSol C S m x k := by
  have hfeas : IsFeasibleBLUE C S m α := ⟨x, hx⟩
  rw [blueCoeff_def, dite_eq_left_of_eq_true (eq_true hfeas)]
  exact blueCoeffOfSol_eq_of_psiMatrix_mulVec_eq hC
    (Classical.choose_spec ((isFeasibleBLUE_iff C S m α).mp hfeas)) hx k

/-- Closed-form BLUE coefficients $\beta^k = m_k P^{S_k} (C^{S_k})^{-1} R^{S_k} \Psi(m)^{-1}
\alpha$ when $\Psi(m)$ is nonsingular. -/
theorem blueCoeff_eq_of_isUnit {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} (hdet : IsUnit (psiMatrix C S m).det)
    (α : Fin L → ℝ) (k : ι) :
    blueCoeff C S m α k =
      (m k : ℝ) • ((prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
        restrictionMatrix (S k)) *ᵥ ((psiMatrix C S m)⁻¹ *ᵥ α)) := by
  have hx : psiMatrix C S m *ᵥ ((psiMatrix C S m)⁻¹ *ᵥ α) = α := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  exact blueCoeff_eq_of_sol hC hx k

/-- Support property of `blueCoeff`: $\beta^{\mathrm{BLUE}, k}_\ell = 0$ for
$\ell \notin S_k$. -/
lemma blueCoeff_eq_zero_of_notMem (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (α : Fin L → ℝ) (k : ι) {ℓ : Fin L} (hℓ : ℓ ∉ S k) :
    blueCoeff C S m α k ℓ = 0 := by
  by_cases h : IsFeasibleBLUE C S m α
  · rw [blueCoeff_def, dite_eq_left_of_eq_true (eq_true h), blueCoeffOfSol_apply, Pi.smul_apply,
      Matrix.mul_assoc, ← mulVec_mulVec, prolongationMatrix_mulVec_of_notMem _ hℓ, smul_zero]
  · rw [blueCoeff_def, dite_eq_right_of_eq_false (eq_false h)]; rfl

/-- Vanishing of `blueCoeff` on unused groups ($m_k = 0$). -/
lemma blueCoeff_eq_zero_of_m_eq_zero (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (α : Fin L → ℝ) {k : ι} (hmk : m k = 0) :
    blueCoeff C S m α k = 0 := by
  by_cases h : IsFeasibleBLUE C S m α
  · rw [blueCoeff_def, dite_eq_left_of_eq_true (eq_true h)]; simp [blueCoeffOfSol_apply, hmk]
  · rw [blueCoeff_def, dite_eq_right_of_eq_false (eq_false h)]; rfl

/-- Unbiasedness constraint for `blueCoeff`: whenever $\Psi(m) x = \alpha$ is
feasible, $\sum_k \beta^{\mathrm{BLUE}, k} = \alpha$. -/
theorem sum_blueCoeff_eq {C : Matrix (Fin L) (Fin L) ℝ}
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {α : Fin L → ℝ}
    (hfeas : IsFeasibleBLUE C S m α) :
    ∑ k, blueCoeff C S m α k = α := by
  rw [blueCoeff_def, dite_eq_left_of_eq_true (eq_true hfeas)]
  have hspec := Classical.choose_spec ((isFeasibleBLUE_iff C S m α).mp hfeas)
  simp_rw [blueCoeffOfSol_apply]
  rw [← psiMatrix_mulVec, hspec]

/-- The theoretical BLUE variance $\alpha^\top x$ for any solution $x$ of $\Psi(m) x = \alpha$,
defaulting to $0$ when infeasible. -/
noncomputable def blueVariance (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (α : Fin L → ℝ) : ℝ :=
  @dite _ (IsFeasibleBLUE C S m α) (Classical.propDecidable _)
    (fun h ↦ α ⬝ᵥ Classical.choose ((isFeasibleBLUE_iff C S m α).mp h))
    (fun _ ↦ 0)

/-- Definitional expansion of `blueVariance`. -/
lemma blueVariance_def (C : Matrix (Fin L) (Fin L) ℝ) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (α : Fin L → ℝ) :
    blueVariance C S m α =
      @dite _ (IsFeasibleBLUE C S m α) (Classical.propDecidable _)
        (fun h ↦ α ⬝ᵥ Classical.choose ((isFeasibleBLUE_iff C S m α).mp h))
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `blueVariance` at any solution $x$ of $\Psi(m) x = \alpha$
when $C$ is symmetric. -/
theorem blueVariance_eq_of_sol {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.IsSymm)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {α x : Fin L → ℝ}
    (hx : psiMatrix C S m *ᵥ x = α) :
    blueVariance C S m α = α ⬝ᵥ x := by
  have hfeas : IsFeasibleBLUE C S m α := ⟨x, hx⟩
  rw [blueVariance_def, dite_eq_left_of_eq_true (eq_true hfeas)]
  exact dotProduct_eq_of_psiMatrix_mulVec_eq hC
    (Classical.choose_spec ((isFeasibleBLUE_iff C S m α).mp hfeas)) hx

/-- Closed-form BLUE variance $\alpha^\top \Psi(m)^{-1} \alpha$ when $\Psi(m)$ is nonsingular. -/
theorem blueVariance_eq_of_isUnit {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.IsSymm)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} (hdet : IsUnit (psiMatrix C S m).det)
    (α : Fin L → ℝ) :
    blueVariance C S m α = α ⬝ᵥ ((psiMatrix C S m)⁻¹ *ᵥ α) := by
  have hx : psiMatrix C S m *ᵥ ((psiMatrix C S m)⁻¹ *ᵥ α) = α := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  exact blueVariance_eq_of_sol hC hx

/-- Exact identity connecting `groupVarianceSum` of `blueCoeff` to `blueVariance`:
$\sum_{k : m_k > 0} m_k^{-1} (\beta^{\mathrm{BLUE}, k})^\top C \beta^{\mathrm{BLUE}, k} =
\mathrm{blueVariance}(C, S, m, \alpha)$. -/
theorem groupVarianceSum_blueCoeff {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {α : Fin L → ℝ}
    (hfeas : IsFeasibleBLUE C S m α) :
    groupVarianceSum C m (blueCoeff C S m α) = blueVariance C S m α := by
  rcases hfeas with ⟨x, hx⟩
  rw [blueVariance_eq_of_sol hC.isHermitian.isSymm hx, groupVarianceSum_apply]
  have hdot : α ⬝ᵥ x =
      ∑ k, (m k : ℝ) * ((restrictionMatrix (S k) *ᵥ x) ⬝ᵥ
        ((groupCovMatrix C (S k))⁻¹ *ᵥ (restrictionMatrix (S k) *ᵥ x))) := by
    rw [← hx, dotProduct_comm, dotProduct_psiMatrix_mulVec]
  rw [hdot]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs with hmk
  · simp [hmk]
  · have hmk' : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk
    have hdetCk : IsUnit (groupCovMatrix C (S k)).det :=
      (isUnit_iff_isUnit_det _).mp (posDef_groupCovMatrix hC (S k)).isUnit
    have hβk := blueCoeff_eq_of_sol hC hx k
    rw [hβk, blueCoeffOfSol_apply]
    set u := (groupCovMatrix C (S k))⁻¹ *ᵥ (restrictionMatrix (S k) *ᵥ x)
    have hβu : (prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
        restrictionMatrix (S k)) *ᵥ x = prolongationMatrix (S k) *ᵥ u := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [hβu, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hquad : (prolongationMatrix (S k) *ᵥ u) ⬝ᵥ (C *ᵥ (prolongationMatrix (S k) *ᵥ u)) =
        (restrictionMatrix (S k) *ᵥ x) ⬝ᵥ u := by
      rw [dotProduct_prolongationMatrix_mulVec, mulVec_mulVec, mulVec_mulVec,
        ← groupCovMatrix_eq_mul, dotProduct_comm]
      dsimp only [u]
      rw [mulVec_mulVec, mul_nonsing_inv _ hdetCk, one_mulVec, dotProduct_comm]
    rw [hquad]
    field_simp [hmk']

/-- Gauss--Markov fixed-allocation variance minimality: for positive definite $C$ and any
coefficients $\beta$ supported in $S_k$, vanishing when $m_k = 0$, and summing to $\alpha$, the
normal equations are feasible and the BLUE variance is at most `groupVarianceSum` of $\beta$. -/
theorem blueVariance_le_groupVarianceSum {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {β : ι → Fin L → ℝ} {α : Fin L → ℝ}
    (hsupp : ∀ k ℓ, ℓ ∉ S k → β k ℓ = 0) (hzero : ∀ k, m k = 0 → β k = 0)
    (hsum : ∑ k, β k = α) :
    blueVariance C S m α ≤ groupVarianceSum C m β := by
  have hfeas := isFeasibleBLUE_of_linearUnbiased hC hsupp hzero hsum
  rcases hfeas with ⟨x, hx⟩
  rw [blueVariance_eq_of_sol hC.isHermitian.isSymm hx]
  let βStar := blueCoeff C S m α
  have hβStar_supp : ∀ k ℓ, ℓ ∉ S k → βStar k ℓ = 0 :=
    fun k _ hℓ ↦ blueCoeff_eq_zero_of_notMem C S m α k hℓ
  have hβStar_sum : ∑ k, βStar k = α := sum_blueCoeff_eq ⟨x, hx⟩
  have hvarStar : groupVarianceSum C m βStar = α ⬝ᵥ x := by
    rw [groupVarianceSum_blueCoeff hC ⟨x, hx⟩, blueVariance_eq_of_sol hC.isHermitian.isSymm hx]
  have hdiff_nonneg : 0 ≤ groupVarianceSum C m (fun k ↦ β k - βStar k) := by
    rw [groupVarianceSum_apply]
    refine sum_nonneg fun k _ ↦ ?_
    split_ifs with hmk
    · exact le_rfl
    · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
      simpa only [star_trivial] using hC.posSemidef.dotProduct_mulVec_nonneg _
  have hcross : ∑ k : ι, (if m k = 0 then (0 : ℝ) else
      (m k : ℝ)⁻¹ * ((β k - βStar k) ⬝ᵥ (C *ᵥ βStar k))) = 0 := by
    have hterm : ∀ k : ι, (if m k = 0 then (0 : ℝ) else
        (m k : ℝ)⁻¹ * ((β k - βStar k) ⬝ᵥ (C *ᵥ βStar k))) = (β k - βStar k) ⬝ᵥ x := by
      intro k
      split_ifs with hmk
      · have hβStar0 : βStar k = 0 := blueCoeff_eq_zero_of_m_eq_zero C S m α hmk
        rw [hzero k hmk, hβStar0, sub_self, zero_dotProduct]
      · have hmk' : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk
        have hdetCk : IsUnit (groupCovMatrix C (S k)).det :=
          (isUnit_iff_isUnit_det _).mp (posDef_groupCovMatrix hC (S k)).isUnit
        have hdk_supp : ∀ ℓ, ℓ ∉ S k → (β k - βStar k) ℓ = 0 := fun ℓ hℓ ↦ by
          simp [hsupp k ℓ hℓ, hβStar_supp k ℓ hℓ]
        have hdk_eq : β k - βStar k =
            prolongationMatrix (S k) *ᵥ (restrictionMatrix (S k) *ᵥ (β k - βStar k)) :=
          (prolongationMatrix_mulVec_restrictionMatrix_eq hdk_supp).symm
        have hβk := blueCoeff_eq_of_sol hC hx k
        dsimp only [βStar]
        rw [hdk_eq, hβk, blueCoeffOfSol_apply, mulVec_smul, dotProduct_smul, smul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hmk', one_mul]
        set u := (groupCovMatrix C (S k))⁻¹ *ᵥ (restrictionMatrix (S k) *ᵥ x)
        have hβu : (prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
            restrictionMatrix (S k)) *ᵥ x = prolongationMatrix (S k) *ᵥ u := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        rw [hβu, dotProduct_prolongationMatrix_mulVec, mulVec_mulVec, mulVec_mulVec,
          ← groupCovMatrix_eq_mul]
        dsimp only [u]
        rw [mulVec_mulVec, mul_nonsing_inv _ hdetCk, one_mulVec,
          ← dotProduct_prolongationMatrix_mulVec]
    simp_rw [hterm]
    rw [← sum_dotProduct, sum_sub_distrib, hsum, hβStar_sum, sub_self, zero_dotProduct]
  have hexpand : groupVarianceSum C m β =
      groupVarianceSum C m βStar + groupVarianceSum C m (fun k ↦ β k - βStar k) +
      2 * ∑ k : ι, (if m k = 0 then (0 : ℝ) else
        (m k : ℝ)⁻¹ * ((β k - βStar k) ⬝ᵥ (C *ᵥ βStar k))) := by
    simp only [groupVarianceSum_apply, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    split_ifs with hmk
    · ring
    · have hCsym : Cᵀ = C := hC.isHermitian.isSymm
      have hsym : βStar k ⬝ᵥ (C *ᵥ (β k - βStar k)) = (β k - βStar k) ⬝ᵥ (C *ᵥ βStar k) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hCsym, dotProduct_comm]
      have hsplit : β k = (β k - βStar k) + βStar k := (sub_add_cancel _ _).symm
      conv_lhs => rw [hsplit, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym]
      ring
  linarith

/-- The Multilevel BLUE estimator on `SampleSpace` for model family $Z$, groups $S$, sample
counts $m$, and target vector $\alpha$:
$\widehat{\mu}^{\mathrm{BLUE}}_\alpha(m) = \mathrm{linearGroupEstimator}(Z, S, m,
\beta^{\mathrm{BLUE}})$. -/
noncomputable def blueEstimator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Fin L → Ω → ℝ) (S : ι → Finset (Fin L)) (m : ι → ℕ) (α : Fin L → ℝ) :
    SampleSpace Ω m → ℝ :=
  linearGroupEstimator Z S m (blueCoeff (modelCovMatrix Z μ) S m α)

/-- Definitional expansion of `blueEstimator`. -/
lemma blueEstimator_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Fin L → Ω → ℝ) (S : ι → Finset (Fin L)) (m : ι → ℕ) (α : Fin L → ℝ) :
    blueEstimator μ Z S m α =
      linearGroupEstimator Z S m (blueCoeff (modelCovMatrix Z μ) S m α) := by rfl

/-- Evaluation of `blueEstimator`. -/
@[simp, grind =]
lemma blueEstimator_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Fin L → Ω → ℝ) (S : ι → Finset (Fin L)) (m : ι → ℕ) (α : Fin L → ℝ)
    (ω : SampleSpace Ω m) :
    blueEstimator μ Z S m α ω =
      linearGroupEstimator Z S m (blueCoeff (modelCovMatrix Z μ) S m α) ω := by rfl

/-- Unbiasedness of `blueEstimator`: under $L^2(\mu)$ models and feasibility
of $\Psi(m) x = \alpha$, $\mathbb{E}[\widehat{\mu}^{\mathrm{BLUE}}_\alpha(m)] = \alpha^\top \mu$. -/
theorem integral_blueEstimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {α : Fin L → ℝ}
    (hfeas : IsFeasibleBLUE (modelCovMatrix Z μ) S m α) :
    ∫ ω, blueEstimator μ Z S m α ω ∂(sampleMeasure μ m) = α ⬝ᵥ modelMean Z μ := by
  rw [blueEstimator_def, integral_linearGroupEstimator hZ
      (fun k _ hℓ ↦ blueCoeff_eq_zero_of_notMem _ S m α k hℓ)
      (fun _ hmk ↦ blueCoeff_eq_zero_of_m_eq_zero _ S m α hmk),
    sum_blueCoeff_eq hfeas]

/-- Exact variance of `blueEstimator`: under positive definite $C = \mathrm{Cov}(Z)$
and feasibility of $\Psi(m) x = \alpha$,
$\mathrm{Var}(\widehat{\mu}^{\mathrm{BLUE}}_\alpha(m)) = \mathrm{blueVariance}(C, S, m, \alpha)$. -/
theorem variance_blueEstimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (hC : (modelCovMatrix Z μ).PosDef)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {α : Fin L → ℝ}
    (hfeas : IsFeasibleBLUE (modelCovMatrix Z μ) S m α) :
    variance (blueEstimator μ Z S m α) (sampleMeasure μ m) =
      blueVariance (modelCovMatrix Z μ) S m α := by
  rw [blueEstimator_def, variance_linearGroupEstimator hZ
      (fun k _ hℓ ↦ blueCoeff_eq_zero_of_notMem _ S m α k hℓ),
    groupVarianceSum_blueCoeff hC hfeas]

/-- Exact bias--variance MSE identity for `blueEstimator`. -/
theorem meanSquaredError_blueEstimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (hC : (modelCovMatrix Z μ).PosDef) (Z₀ : Ω → ℝ)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {α : Fin L → ℝ}
    (hfeas : IsFeasibleBLUE (modelCovMatrix Z μ) S m α) :
    meanSquaredError (blueEstimator μ Z S m α) (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ m) =
      (α ⬝ᵥ modelMean Z μ - ∫ ω, Z₀ ω ∂μ) ^ 2 + blueVariance (modelCovMatrix Z μ) S m α := by
  rw [blueEstimator_def, meanSquaredError_linearGroupEstimator hZ Z₀
      (fun k _ hℓ ↦ blueCoeff_eq_zero_of_notMem _ S m α k hℓ)
      (fun _ hmk ↦ blueCoeff_eq_zero_of_m_eq_zero _ S m α hmk),
    sum_blueCoeff_eq hfeas, groupVarianceSum_blueCoeff hC hfeas]

/-- Normal-equation solution predicate $\Psi(m)\widehat{\mu} = y(m)$ on `SampleSpace`. -/
def IsBLUENormalSol {Ω : Type*} (Z : Fin L → Ω → ℝ) (C : Matrix (Fin L) (Fin L) ℝ)
    (S : ι → Finset (Fin L)) (m : ι → ℕ) (ω : SampleSpace Ω m) (μHat : Fin L → ℝ) : Prop :=
  psiMatrix C S m *ᵥ μHat = normalEqRHS Z C S m ω

/-- Definitional characterization of `IsBLUENormalSol`. -/
lemma isBLUENormalSol_def {Ω : Type*} (Z : Fin L → Ω → ℝ) (C : Matrix (Fin L) (Fin L) ℝ)
    (S : ι → Finset (Fin L)) (m : ι → ℕ) (ω : SampleSpace Ω m) (μHat : Fin L → ℝ) :
    IsBLUENormalSol Z C S m ω μHat ↔
      psiMatrix C S m *ᵥ μHat = normalEqRHS Z C S m ω := Iff.rfl

/-- Characterization of `IsBLUENormalSol`. -/
@[simp, grind =]
lemma isBLUENormalSol_iff {Ω : Type*} (Z : Fin L → Ω → ℝ) (C : Matrix (Fin L) (Fin L) ℝ)
    (S : ι → Finset (Fin L)) (m : ι → ℕ) (ω : SampleSpace Ω m) (μHat : Fin L → ℝ) :
    IsBLUENormalSol Z C S m ω μHat ↔
      psiMatrix C S m *ᵥ μHat = normalEqRHS Z C S m ω := Iff.rfl

/-- Solvability of the BLUE normal equations $\Psi(m)\widehat{\mu} = y(m)$ for every sample
outcome $\omega$ whenever $C$ is positive definite, without assuming $\Psi(m)$ is invertible. -/
theorem isBLUENormalSol_exists {Ω : Type*} (Z : Fin L → Ω → ℝ)
    {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef) (S : ι → Finset (Fin L))
    (m : ι → ℕ) (ω : SampleSpace Ω m) :
    ∃ μHat : Fin L → ℝ, IsBLUENormalSol Z C S m ω μHat := by
  let Ψ := psiMatrix C S m
  let yE : EuclideanSpace ℝ (Fin L) :=
    (EuclideanSpace.equiv (Fin L) ℝ).symm (normalEqRHS Z C S m ω)
  have hΨherm : Ψ.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_psiMatrix hC.isHermitian.isSymm S m)
  have hmem : yE ∈ (LinearMap.ker Ψ.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hv0 : Ψ *ᵥ v.ofLp = 0 := by
      have := congrArg WithLp.ofLp hv
      rw [toEuclideanLin_ofLp] at this
      exact this
    have hdot : v.ofLp ⬝ᵥ normalEqRHS Z C S m ω = 0 := by
      rw [dotProduct_normalEqRHS_eq Z hC.isHermitian.isSymm S m ω v.ofLp]
      refine sum_eq_zero fun k _ ↦ ?_
      by_cases hmk : m k = 0
      · exact sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
      · have hRv : restrictionMatrix (S k) *ᵥ v.ofLp = 0 :=
          restrictionMatrix_mulVec_eq_zero_of_psiMatrix_mulVec_eq_zero hC S m hv0 hmk
        have hM : (prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
            restrictionMatrix (S k)) *ᵥ v.ofLp = 0 := by
          rw [← mulVec_mulVec, ← mulVec_mulVec, hRv, mulVec_zero, mulVec_zero]
        simp [hM]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [yE, dotProduct_comm] using hdot
  rw [LinearMap.orthogonal_ker, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hΨherm.eq] at hmem
  rcases hmem with ⟨x, hx⟩
  refine ⟨x.ofLp, ?_⟩
  have := congrArg WithLp.ofLp hx
  rw [toEuclideanLin_ofLp] at this
  rw [isBLUENormalSol_iff]
  simpa [yE, Ψ] using this

/-- Bridge between any normal-equation solution $\widehat{\mu}$ satisfying
$\Psi(m)\widehat{\mu} = y(m)$ and the scalar estimator `blueEstimator`: for any feasible $\alpha$,
$\alpha^\top \widehat{\mu} = \widehat{\mu}^{\mathrm{BLUE}}_\alpha(m)(\omega)$. -/
theorem dotProduct_isBLUENormalSol_eq_blueEstimator {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Fin L → Ω → ℝ} (hC : (modelCovMatrix Z μ).PosDef)
    {S : ι → Finset (Fin L)} {m : ι → ℕ} {α : Fin L → ℝ}
    (hfeas : IsFeasibleBLUE (modelCovMatrix Z μ) S m α)
    {ω : SampleSpace Ω m} {μHat : Fin L → ℝ}
    (hsol : IsBLUENormalSol Z (modelCovMatrix Z μ) S m ω μHat) :
    α ⬝ᵥ μHat = blueEstimator μ Z S m α ω := by
  rcases hfeas with ⟨x, hx⟩
  let C := modelCovMatrix Z μ
  have hΨ : (psiMatrix C S m)ᵀ = psiMatrix C S m :=
    isSymm_psiMatrix hC.isHermitian.isSymm S m
  rw [isBLUENormalSol_iff] at hsol
  have hdot : α ⬝ᵥ μHat = x ⬝ᵥ normalEqRHS Z C S m ω := by
    calc
      α ⬝ᵥ μHat = (psiMatrix C S m *ᵥ x) ⬝ᵥ μHat := by rw [hx]
      _ = μHat ⬝ᵥ (psiMatrix C S m *ᵥ x) := dotProduct_comm _ _
      _ = ((psiMatrix C S m)ᵀ *ᵥ μHat) ⬝ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = (psiMatrix C S m *ᵥ μHat) ⬝ᵥ x := by rw [hΨ]
      _ = x ⬝ᵥ (psiMatrix C S m *ᵥ μHat) := dotProduct_comm _ _
      _ = x ⬝ᵥ normalEqRHS Z C S m ω := by rw [hsol]
  rw [hdot, dotProduct_normalEqRHS_eq Z hC.isHermitian.isSymm S m ω x,
    blueEstimator_apply, linearGroupEstimator_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs with hmk
  · exact sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
  · have hmk' : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk
    rw [blueCoeff_eq_of_sol hC hx k, blueCoeffOfSol_apply]
    have hinner : ∑ i : Fin (m k), ∑ ℓ ∈ S k,
        ((m k : ℝ) • ((prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
          restrictionMatrix (S k)) *ᵥ x)) ℓ * Z ℓ (ω k i) =
        (m k : ℝ) * ∑ i : Fin (m k), ∑ ℓ ∈ S k,
          ((prolongationMatrix (S k) * (groupCovMatrix C (S k))⁻¹ *
            restrictionMatrix (S k)) *ᵥ x) ℓ * Z ℓ (ω k i) := by
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    rw [hinner, inv_mul_cancel_left₀ hmk']

end MultilevelBLUE

/-! ### 2. Sample Costs, SAOB Optimization, Variance Minimality, and Complexity Optimality -/

section SAOB

variable {ι : Type*} [Fintype ι] {L : ℕ}

/-- The single-sample evaluation cost $W_S = \sum_{\ell \in S} w_\ell$ of a model group $S$. -/
def groupCost (w : Fin L → ℝ) (S : Finset (Fin L)) : ℝ :=
  ∑ ℓ ∈ S, w ℓ

/-- Definitional expansion of `groupCost`. -/
lemma groupCost_def (w : Fin L → ℝ) (S : Finset (Fin L)) :
    groupCost w S = ∑ ℓ ∈ S, w ℓ := by rfl

/-- Evaluation of `groupCost`. -/
@[simp, grind =]
lemma groupCost_apply (w : Fin L → ℝ) (S : Finset (Fin L)) :
    groupCost w S = ∑ ℓ ∈ S, w ℓ := by rfl

/-- Positivity of `groupCost` on any nonempty model group when all model costs
are strictly positive. -/
theorem groupCost_pos {w : Fin L → ℝ} (hw : ∀ ℓ, 0 < w ℓ) {S : Finset (Fin L)}
    (hS : S.Nonempty) :
    0 < groupCost w S :=
  sum_pos (fun ℓ _ ↦ hw ℓ) hS

/-- The total computational cost $\sum_k m_k W_k$ of a discrete sample allocation
$m : \iota \to \mathbb{N}$. -/
def allocationCost (w : Fin L → ℝ) (S : ι → Finset (Fin L)) (m : ι → ℕ) : ℝ :=
  ∑ k, (m k : ℝ) * groupCost w (S k)

/-- Definitional expansion of `allocationCost`. -/
lemma allocationCost_def (w : Fin L → ℝ) (S : ι → Finset (Fin L)) (m : ι → ℕ) :
    allocationCost w S m = ∑ k, (m k : ℝ) * groupCost w (S k) := by rfl

/-- Evaluation of `allocationCost`. -/
@[simp, grind =]
lemma allocationCost_apply (w : Fin L → ℝ) (S : ι → Finset (Fin L)) (m : ι → ℕ) :
    allocationCost w S m = ∑ k, (m k : ℝ) * groupCost w (S k) := by rfl

/-- Admissibility of a discrete sample allocation $m : \iota \to \mathbb{N}$ for the
$\mathrm{SAOB}, q$ optimization problem with covariance $C$, costs $w$, groups $S$, target
$\alpha$, budget $p$, and coupling bound $q \in \mathbb{N} \cup \{\infty\}$ (set $q = \top$ for
unrestricted $\mathrm{SAOB}$). -/
def IsAdmissibleSAOBAllocation (C : Matrix (Fin L) (Fin L) ℝ) (w : Fin L → ℝ)
    (S : ι → Finset (Fin L)) (α : Fin L → ℝ) (p : ℝ) (q : ℕ∞) (m : ι → ℕ) : Prop :=
  IsFeasibleBLUE C S m α ∧ allocationCost w S m ≤ p ∧
    ∀ k, q < ((S k).card : ℕ∞) → m k = 0

/-- Definitional characterization of `IsAdmissibleSAOBAllocation`. -/
lemma isAdmissibleSAOBAllocation_def (C : Matrix (Fin L) (Fin L) ℝ) (w : Fin L → ℝ)
    (S : ι → Finset (Fin L)) (α : Fin L → ℝ) (p : ℝ) (q : ℕ∞) (m : ι → ℕ) :
    IsAdmissibleSAOBAllocation C w S α p q m ↔
      IsFeasibleBLUE C S m α ∧ allocationCost w S m ≤ p ∧
        ∀ k, q < ((S k).card : ℕ∞) → m k = 0 := Iff.rfl

/-- Characterization of `IsAdmissibleSAOBAllocation`. -/
@[simp, grind =]
lemma isAdmissibleSAOBAllocation_iff (C : Matrix (Fin L) (Fin L) ℝ) (w : Fin L → ℝ)
    (S : ι → Finset (Fin L)) (α : Fin L → ℝ) (p : ℝ) (q : ℕ∞) (m : ι → ℕ) :
    IsAdmissibleSAOBAllocation C w S α p q m ↔
      IsFeasibleBLUE C S m α ∧ allocationCost w S m ≤ p ∧
        ∀ k, q < ((S k).card : ℕ∞) → m k = 0 := Iff.rfl

/-- Predicate expressing that $m^* : \iota \to \mathbb{N}$ is an optimal sample allocation
solving the $\mathrm{SAOB}, q$ problem with budget $p$ and coupling bound
$q \in \mathbb{N}\cup\{\infty\}$. -/
def IsSAOBAllocation (C : Matrix (Fin L) (Fin L) ℝ) (w : Fin L → ℝ)
    (S : ι → Finset (Fin L)) (α : Fin L → ℝ) (p : ℝ) (q : ℕ∞) (mStar : ι → ℕ) : Prop :=
  IsAdmissibleSAOBAllocation C w S α p q mStar ∧
    ∀ m, IsAdmissibleSAOBAllocation C w S α p q m →
      blueVariance C S mStar α ≤ blueVariance C S m α

/-- Definitional characterization of `IsSAOBAllocation`. -/
lemma isSAOBAllocation_def (C : Matrix (Fin L) (Fin L) ℝ) (w : Fin L → ℝ)
    (S : ι → Finset (Fin L)) (α : Fin L → ℝ) (p : ℝ) (q : ℕ∞) (mStar : ι → ℕ) :
    IsSAOBAllocation C w S α p q mStar ↔
      IsAdmissibleSAOBAllocation C w S α p q mStar ∧
        ∀ m, IsAdmissibleSAOBAllocation C w S α p q m →
          blueVariance C S mStar α ≤ blueVariance C S m α := Iff.rfl

/-- Characterization of `IsSAOBAllocation`. -/
@[simp, grind =]
lemma isSAOBAllocation_iff (C : Matrix (Fin L) (Fin L) ℝ) (w : Fin L → ℝ)
    (S : ι → Finset (Fin L)) (α : Fin L → ℝ) (p : ℝ) (q : ℕ∞) (mStar : ι → ℕ) :
    IsSAOBAllocation C w S α p q mStar ↔
      IsAdmissibleSAOBAllocation C w S α p q mStar ∧
        ∀ m, IsAdmissibleSAOBAllocation C w S α p q m →
          blueVariance C S mStar α ≤ blueVariance C S m α := Iff.rfl

private lemma finite_allocationCost_le {w : Fin L → ℝ} (hw : ∀ ℓ, 0 < w ℓ)
    {S : ι → Finset (Fin L)} (hS : ∀ k, (S k).Nonempty) (p : ℝ) :
    {m : ι → ℕ | allocationCost w S m ≤ p}.Finite := by
  let B : ι → ℕ := fun k ↦ Nat.floor (max p 0 / groupCost w (S k))
  have hsub : {m : ι → ℕ | allocationCost w S m ≤ p} ⊆
      Set.univ.pi fun k ↦ Set.Iic (B k) := by
    intro m hm k _
    have hWk : 0 < groupCost w (S k) := groupCost_pos hw (hS k)
    have hle_sum : (m k : ℝ) * groupCost w (S k) ≤ allocationCost w S m :=
      single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (groupCost_pos hw (hS j)).le)
        (mem_univ k)
    have hle_p : (m k : ℝ) * groupCost w (S k) ≤ max p 0 :=
      le_trans hle_sum (le_trans hm (le_max_left p 0))
    have hle_div : (m k : ℝ) ≤ max p 0 / groupCost w (S k) :=
      (le_div_iff₀ hWk).mpr hle_p
    exact Nat.le_floor hle_div
  exact (Set.Finite.pi fun k ↦ Set.finite_Iic (B k)).subset hsub

/-- Existence of an optimal $\mathrm{SAOB}, q$ sample allocation whenever model costs are strictly
positive, model groups are nonempty, and at least one admissible allocation exists. -/
theorem exists_isSAOBAllocation {C : Matrix (Fin L) (Fin L) ℝ} {w : Fin L → ℝ}
    (hw : ∀ ℓ, 0 < w ℓ) {S : ι → Finset (Fin L)} (hS : ∀ k, (S k).Nonempty)
    {α : Fin L → ℝ} {p : ℝ} {q : ℕ∞}
    (hnonempty : ∃ m, IsAdmissibleSAOBAllocation C w S α p q m) :
    ∃ mStar, IsSAOBAllocation C w S α p q mStar := by
  let A : Set (ι → ℕ) := {m | IsAdmissibleSAOBAllocation C w S α p q m}
  have hAfin : A.Finite :=
    (finite_allocationCost_le hw hS p).subset fun m hm ↦ hm.2.1
  obtain ⟨mStar, hmStarA, hmin⟩ :=
    Set.exists_min_image A (fun m ↦ blueVariance C S m α) hAfin hnonempty
  exact ⟨mStar, hmStarA, fun m hm ↦ hmin m hm⟩

/-- Variance minimality of $\mathrm{SAOB}$ and $\mathrm{SAOB}, q$ for group-averaged linear
estimators: if $C = \mathrm{Cov}_\mu(Z)$ is positive definite and $m^*$ solves the
$\mathrm{SAOB}, q$ allocation problem with budget $p$, then for every linear unbiased estimator for
$\alpha^\top \mu$ with cost $\le p$ and coupling $\le q$,
$\mathrm{Var}(\mathrm{SAOB}, q) \le \mathrm{Var}(\widehat{\mu}_\alpha)$. -/
theorem saob_variance_minimal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (hC : (modelCovMatrix Z μ).PosDef)
    {w : Fin L → ℝ} {S : ι → Finset (Fin L)} {α : Fin L → ℝ} {p : ℝ} {q : ℕ∞}
    {mStar : ι → ℕ} (hmStar : IsSAOBAllocation (modelCovMatrix Z μ) w S α p q mStar)
    {m : ι → ℕ} {β : ι → Fin L → ℝ}
    (hsupp : ∀ k ℓ, ℓ ∉ S k → β k ℓ = 0) (hzero : ∀ k, m k = 0 → β k = 0)
    (hsum : ∑ k, β k = α)
    (hcost : allocationCost w S m ≤ p)
    (hcouple : ∀ k, q < ((S k).card : ℕ∞) → m k = 0) :
    variance (blueEstimator μ Z S mStar α) (sampleMeasure μ mStar) ≤
      variance (linearGroupEstimator Z S m β) (sampleMeasure μ m) := by
  have hfeas_m := isFeasibleBLUE_of_linearUnbiased hC hsupp hzero hsum
  have hadm_m : IsAdmissibleSAOBAllocation (modelCovMatrix Z μ) w S α p q m :=
    ⟨hfeas_m, hcost, hcouple⟩
  rw [variance_blueEstimator hZ hC hmStar.1.1, variance_linearGroupEstimator hZ hsupp]
  exact le_trans (hmStar.2 m hadm_m) (blueVariance_le_groupVarianceSum hC hsupp hzero hsum)

/-- Variance minimality of $\mathrm{SAOB}$ and $\mathrm{SAOB}, q$ over general sample-varying
linear unbiased estimators `generalSampleEstimator` (Theorem `\label{theorem_saob_variance_minial}`
in full generality): if $C = \mathrm{Cov}_\mu(Z)$ is positive definite and $m^*$ solves the
$\mathrm{SAOB}, q$ problem with budget $p$, then for arbitrary per-sample weights
$\gamma^k_i$ supported in $S_k$ summing to $\alpha$ with cost $\le p$ and coupling $\le q$,
$\mathrm{Var}(\mathrm{SAOB}, q) \le \mathrm{Var}(\widehat{\mu}_{\gamma})$. -/
theorem saob_variance_minimal_generalSample {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (hC : (modelCovMatrix Z μ).PosDef)
    {w : Fin L → ℝ} {S : ι → Finset (Fin L)} {α : Fin L → ℝ} {p : ℝ} {q : ℕ∞}
    {mStar : ι → ℕ} (hmStar : IsSAOBAllocation (modelCovMatrix Z μ) w S α p q mStar)
    {m : ι → ℕ} {γ : (k : ι) → Fin (m k) → Fin L → ℝ}
    (hsupp : ∀ k i ℓ, ℓ ∉ S k → γ k i ℓ = 0)
    (hsum : ∑ k, ∑ i : Fin (m k), γ k i = α)
    (hcost : allocationCost w S m ≤ p)
    (hcouple : ∀ k, q < ((S k).card : ℕ∞) → m k = 0) :
    variance (blueEstimator μ Z S mStar α) (sampleMeasure μ mStar) ≤
      variance (generalSampleEstimator Z S m γ) (sampleMeasure μ m) := by
  let β : ι → Fin L → ℝ := avgGroupCoeff m γ
  have hβ_eq : β = fun k ↦ ∑ i : Fin (m k), γ k i := funext (avgGroupCoeff_eq_sum m γ)
  have hβ_supp : ∀ k ℓ, ℓ ∉ S k → β k ℓ = 0 := fun k ℓ hℓ ↦ avgGroupCoeff_supp hsupp k ℓ hℓ
  have hβ_zero : ∀ k, m k = 0 → β k = 0 := fun _ hmk ↦ avgGroupCoeff_eq_zero_of_zero γ hmk
  have hβ_sum : ∑ k, β k = α := by simpa [hβ_eq] using hsum
  have hfeas_m := isFeasibleBLUE_of_linearUnbiased hC hβ_supp hβ_zero hβ_sum
  have hadm_m : IsAdmissibleSAOBAllocation (modelCovMatrix Z μ) w S α p q m :=
    ⟨hfeas_m, hcost, hcouple⟩
  rw [variance_blueEstimator hZ hC hmStar.1.1]
  refine le_trans (hmStar.2 m hadm_m) ?_
  refine le_trans (blueVariance_le_groupVarianceSum hC hβ_supp hβ_zero hβ_sum) ?_
  rw [hβ_eq]
  exact groupVarianceSum_le_variance_generalSampleEstimator hZ hsupp

/-- Complexity comparison principle for $\mathrm{SAOB}$ ($q = \top$) and $\mathrm{SAOB}, q$
(finite $q$): if a linear unbiased group estimator for $\alpha^\top \mu$ with coupling $\le q$
achieves $\mathrm{MSE}(\widehat{\mu}_\alpha, \mathbb{E}[Z_0]) \le \varepsilon^2$ at cost
$\le \phi$, then with budget $p = \mathrm{Cost}(\widehat{\mu}_\alpha)$ there exists an optimal
$\mathrm{SAOB}, q$ allocation, and every optimal $\mathrm{SAOB}, q$ allocation achieves
$\mathrm{MSE}(\mathrm{SAOB}, q, \mathbb{E}[Z_0]) \le \varepsilon^2$ with
$\mathrm{Cost}(\mathrm{SAOB}, q) \le \mathrm{Cost}(\widehat{\mu}_\alpha) \le \phi$. -/
theorem saob_complexity_optimal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (hC : (modelCovMatrix Z μ).PosDef) (Z₀ : Ω → ℝ)
    {w : Fin L → ℝ} (hw : ∀ ℓ, 0 < w ℓ)
    {S : ι → Finset (Fin L)} (hS : ∀ k, (S k).Nonempty)
    {α : Fin L → ℝ} {q : ℕ∞} {ε φ : ℝ}
    {m : ι → ℕ} {β : ι → Fin L → ℝ}
    (hsupp : ∀ k ℓ, ℓ ∉ S k → β k ℓ = 0) (hzero : ∀ k, m k = 0 → β k = 0)
    (hsum : ∑ k, β k = α)
    (hcouple : ∀ k, q < ((S k).card : ℕ∞) → m k = 0)
    (hmse : meanSquaredError (linearGroupEstimator Z S m β) (∫ ω, Z₀ ω ∂μ)
      (sampleMeasure μ m) ≤ ε ^ 2)
    (hcost : allocationCost w S m ≤ φ) :
    (∃ mStar, IsSAOBAllocation (modelCovMatrix Z μ) w S α (allocationCost w S m) q mStar) ∧
      ∀ mStar, IsSAOBAllocation (modelCovMatrix Z μ) w S α (allocationCost w S m) q mStar →
        meanSquaredError (blueEstimator μ Z S mStar α) (∫ ω, Z₀ ω ∂μ)
          (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost w S mStar ≤ allocationCost w S m ∧
        allocationCost w S mStar ≤ φ := by
  have hfeas_m := isFeasibleBLUE_of_linearUnbiased hC hsupp hzero hsum
  have hadm_m : IsAdmissibleSAOBAllocation (modelCovMatrix Z μ) w S α (allocationCost w S m) q m :=
    ⟨hfeas_m, le_rfl, hcouple⟩
  refine ⟨exists_isSAOBAllocation hw hS ⟨m, hadm_m⟩, fun mStar hmStar ↦ ?_⟩
  have hvar_le : blueVariance (modelCovMatrix Z μ) S mStar α ≤
      groupVarianceSum (modelCovMatrix Z μ) m β :=
    le_trans (hmStar.2 m hadm_m) (blueVariance_le_groupVarianceSum hC hsupp hzero hsum)
  have hmse_est := meanSquaredError_linearGroupEstimator hZ Z₀ hsupp hzero
  rw [hsum] at hmse_est
  have hmse_blue := meanSquaredError_blueEstimator hZ hC Z₀ hmStar.1.1
  refine ⟨by linarith, hmStar.1.2.1, le_trans hmStar.1.2.1 hcost⟩

/-- Complexity comparison principle for $\mathrm{SAOB}$ and $\mathrm{SAOB}, q$ against any
general sample-varying linear unbiased estimator `generalSampleEstimator`. -/
theorem saob_complexity_optimal_generalSample {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (hC : (modelCovMatrix Z μ).PosDef) (Z₀ : Ω → ℝ)
    {w : Fin L → ℝ} (hw : ∀ ℓ, 0 < w ℓ)
    {S : ι → Finset (Fin L)} (hS : ∀ k, (S k).Nonempty)
    {α : Fin L → ℝ} {q : ℕ∞} {ε φ : ℝ}
    {m : ι → ℕ} {γ : (k : ι) → Fin (m k) → Fin L → ℝ}
    (hsupp : ∀ k i ℓ, ℓ ∉ S k → γ k i ℓ = 0)
    (hsum : ∑ k, ∑ i : Fin (m k), γ k i = α)
    (hcouple : ∀ k, q < ((S k).card : ℕ∞) → m k = 0)
    (hmse : meanSquaredError (generalSampleEstimator Z S m γ) (∫ ω, Z₀ ω ∂μ)
      (sampleMeasure μ m) ≤ ε ^ 2)
    (hcost : allocationCost w S m ≤ φ) :
    (∃ mStar, IsSAOBAllocation (modelCovMatrix Z μ) w S α (allocationCost w S m) q mStar) ∧
      ∀ mStar, IsSAOBAllocation (modelCovMatrix Z μ) w S α (allocationCost w S m) q mStar →
        meanSquaredError (blueEstimator μ Z S mStar α) (∫ ω, Z₀ ω ∂μ)
          (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost w S mStar ≤ allocationCost w S m ∧
        allocationCost w S mStar ≤ φ := by
  let β : ι → Fin L → ℝ := avgGroupCoeff m γ
  have hβ_eq : β = fun k ↦ ∑ i : Fin (m k), γ k i := funext (avgGroupCoeff_eq_sum m γ)
  have hβ_supp : ∀ k ℓ, ℓ ∉ S k → β k ℓ = 0 := fun k ℓ hℓ ↦ avgGroupCoeff_supp hsupp k ℓ hℓ
  have hβ_zero : ∀ k, m k = 0 → β k = 0 := fun _ hmk ↦ avgGroupCoeff_eq_zero_of_zero γ hmk
  have hβ_sum : ∑ k, β k = α := by simpa [hβ_eq] using hsum
  have hfeas_m := isFeasibleBLUE_of_linearUnbiased hC hβ_supp hβ_zero hβ_sum
  have hadm_m : IsAdmissibleSAOBAllocation (modelCovMatrix Z μ) w S α (allocationCost w S m) q m :=
    ⟨hfeas_m, le_rfl, hcouple⟩
  refine ⟨exists_isSAOBAllocation hw hS ⟨m, hadm_m⟩, fun mStar hmStar ↦ ?_⟩
  have hvar_le : blueVariance (modelCovMatrix Z μ) S mStar α ≤
      variance (generalSampleEstimator Z S m γ) (sampleMeasure μ m) := by
    rw [← variance_blueEstimator hZ hC hmStar.1.1]
    exact saob_variance_minimal_generalSample hZ hC hmStar hsupp hsum le_rfl hcouple
  have hmse_est :=
    meanSquaredError_eq_variance_add_estimatorBias_sq
      (memLp_generalSampleEstimator hZ S m γ) (∫ ω, Z₀ ω ∂μ)
  rw [estimatorBias_apply, integral_generalSampleEstimator hZ hsupp, hsum] at hmse_est
  have hmse_blue := meanSquaredError_blueEstimator hZ hC Z₀ hmStar.1.1
  refine ⟨by linarith, hmStar.1.2.1, le_trans hmStar.1.2.1 hcost⟩

end SAOB

section AllModelGroupsSAOB

variable {L : ℕ}

private noncomputable def liftGroupMap {ι' : Type*} {M : Type*} [Zero M]
    (S' : ι' → Finset (Fin L)) (f' : ι' → M) (g : AllModelGroups L) : M :=
  @dite _ (∃ k : ι', S' k = g.val) (Classical.propDecidable _)
    (fun h ↦ f' (Classical.choose h)) (fun _ ↦ 0)

private lemma liftGroupMap_apply_eq {ι' : Type*} {M : Type*} [Zero M]
    {S' : ι' → Finset (Fin L)} (hinj : Function.Injective S')
    (f' : ι' → M) (k : ι') (hk : (S' k).Nonempty) :
    liftGroupMap S' f' ⟨S' k, hk⟩ = f' k := by
  have hex : ∃ j : ι', S' j = S' k := ⟨k, rfl⟩
  rw [liftGroupMap, dite_eq_left_of_eq_true (eq_true hex), hinj (Classical.choose_spec hex)]

private lemma liftGroupMap_eq_zero_of_not_exists {ι' : Type*} {M : Type*} [Zero M]
    (S' : ι' → Finset (Fin L)) (f' : ι' → M) {g : AllModelGroups L}
    (hg : ∀ k : ι', S' k ≠ g.val) :
    liftGroupMap S' f' g = 0 := by
  have hnot : ¬∃ k : ι', S' k = g.val := fun ⟨k, hk⟩ ↦ hg k hk
  rw [liftGroupMap, dite_eq_right_of_eq_false (eq_false hnot)]

private lemma sum_liftGroupMap {ι' : Type*} [Fintype ι'] {M : Type*} [AddCommMonoid M]
    {S' : ι' → Finset (Fin L)} (hS' : ∀ k, (S' k).Nonempty) (hinj : Function.Injective S')
    (f' : ι' → M) :
    ∑ g : AllModelGroups L, liftGroupMap S' f' g = ∑ k : ι', f' k := by
  classical
  let emb : ι' ↪ AllModelGroups L :=
    ⟨fun k ↦ ⟨S' k, hS' k⟩, fun _ _ h ↦ hinj (congrArg Subtype.val h)⟩
  have hsub : ∑ g : AllModelGroups L, liftGroupMap S' f' g =
      ∑ g ∈ Finset.univ.map emb, liftGroupMap S' f' g := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_).symm
    refine liftGroupMap_eq_zero_of_not_exists S' f' fun k hk ↦ hg ?_
    refine Finset.mem_map.mpr ⟨k, Finset.mem_univ k, ?_⟩
    exact Subtype.ext hk
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact liftGroupMap_apply_eq hinj f' k (hS' k)

private lemma liftGroupMap_supp {ι' : Type*}
    {S' : ι' → Finset (Fin L)} {β' : ι' → Fin L → ℝ}
    (hsupp : ∀ k ℓ, ℓ ∉ S' k → β' k ℓ = 0) (g : AllModelGroups L) (ℓ : Fin L)
    (hℓ : ℓ ∉ allModelGroup L g) :
    liftGroupMap S' β' g ℓ = 0 := by
  by_cases hex : ∃ k : ι', S' k = g.val
  · rw [liftGroupMap, dite_eq_left_of_eq_true (eq_true hex)]
    have hnot : ℓ ∉ S' (Classical.choose hex) := by
      have heq : S' (Classical.choose hex) = allModelGroup L g := by
        rw [allModelGroup_apply]
        exact Classical.choose_spec hex
      rwa [heq]
    exact hsupp (Classical.choose hex) ℓ hnot
  · rw [liftGroupMap, dite_eq_right_of_eq_false (eq_false hex)]; rfl

private lemma liftGroupMap_zero_of_zero {ι' : Type*}
    (S' : ι' → Finset (Fin L)) {m' : ι' → ℕ} {β' : ι' → Fin L → ℝ}
    (hzero : ∀ k, m' k = 0 → β' k = 0) (g : AllModelGroups L)
    (hmg : liftGroupMap S' m' g = 0) :
    liftGroupMap S' β' g = 0 := by
  by_cases hex : ∃ k : ι', S' k = g.val
  · rw [liftGroupMap, dite_eq_left_of_eq_true (eq_true hex)] at hmg ⊢
    exact hzero (Classical.choose hex) hmg
  · rw [liftGroupMap, dite_eq_right_of_eq_false (eq_false hex)]

private lemma liftGroupMap_couple {ι' : Type*}
    {S' : ι' → Finset (Fin L)} {m' : ι' → ℕ} {q : ℕ∞}
    (hcouple : ∀ k, q < ((S' k).card : ℕ∞) → m' k = 0) (g : AllModelGroups L)
    (hg : q < ((allModelGroup L g).card : ℕ∞)) :
    liftGroupMap S' m' g = 0 := by
  by_cases hex : ∃ k : ι', S' k = g.val
  · rw [liftGroupMap, dite_eq_left_of_eq_true (eq_true hex)]
    have hcard : q < ((S' (Classical.choose hex)).card : ℕ∞) := by
      have heq : S' (Classical.choose hex) = allModelGroup L g := by
        rw [allModelGroup_apply]
        exact Classical.choose_spec hex
      rwa [heq]
    exact hcouple (Classical.choose hex) hcard
  · rw [liftGroupMap, dite_eq_right_of_eq_false (eq_false hex)]

private lemma allocationCost_liftGroupMap {ι' : Type*} [Fintype ι']
    (w : Fin L → ℝ) {S' : ι' → Finset (Fin L)}
    (hS' : ∀ k, (S' k).Nonempty) (hinj : Function.Injective S') (m' : ι' → ℕ) :
    allocationCost w (allModelGroup L) (liftGroupMap S' m') = allocationCost w S' m' := by
  rw [allocationCost_apply, allocationCost_apply]
  have hterm : (fun g : AllModelGroups L ↦
      ((liftGroupMap S' m' g : ℕ) : ℝ) * groupCost w (allModelGroup L g)) =
      liftGroupMap S' (fun k ↦ (m' k : ℝ) * groupCost w (S' k)) := by
    ext g
    by_cases hex : ∃ k : ι', S' k = g.val
    · simp only [liftGroupMap, dite_eq_left_of_eq_true (eq_true hex), allModelGroup_apply,
        Classical.choose_spec hex]
    · simp [liftGroupMap, dite_eq_right_of_eq_false (eq_false hex)]
  rw [hterm, sum_liftGroupMap hS' hinj]

private lemma groupVarianceSum_liftGroupMap {ι' : Type*} [Fintype ι']
    (C : Matrix (Fin L) (Fin L) ℝ) {S' : ι' → Finset (Fin L)}
    (hS' : ∀ k, (S' k).Nonempty) (hinj : Function.Injective S')
    (m' : ι' → ℕ) (β' : ι' → Fin L → ℝ) :
    groupVarianceSum C (liftGroupMap S' m') (liftGroupMap S' β') =
      groupVarianceSum C m' β' := by
  rw [groupVarianceSum_apply, groupVarianceSum_apply]
  have hterm : (fun g : AllModelGroups L ↦
      if liftGroupMap S' m' g = 0 then 0 else
        ((liftGroupMap S' m' g : ℕ) : ℝ)⁻¹ *
          (liftGroupMap S' β' g ⬝ᵥ (C *ᵥ liftGroupMap S' β' g))) =
      liftGroupMap S' (fun k ↦ if m' k = 0 then 0 else
        (m' k : ℝ)⁻¹ * (β' k ⬝ᵥ (C *ᵥ β' k))) := by
    ext g
    by_cases hex : ∃ k : ι', S' k = g.val
    · simp only [liftGroupMap, dite_eq_left_of_eq_true (eq_true hex)]
    · simp only [liftGroupMap, dite_eq_right_of_eq_false (eq_false hex), ↓reduceIte]
  rw [hterm, sum_liftGroupMap hS' hinj]

/-- Variance minimality of $\mathrm{SAOB}$ and $\mathrm{SAOB}, q$ on the canonical subset index
space `AllModelGroups` ($2^L - 1$ nonempty subsets) against any `linearGroupEstimator` indexed by
an arbitrary injective nonempty model-group family `S'`. -/
theorem saob_variance_minimal_allModelGroups
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (hC : (modelCovMatrix Z μ).PosDef)
    {w : Fin L → ℝ} {α : Fin L → ℝ} {p : ℝ} {q : ℕ∞}
    {mStar : AllModelGroups L → ℕ}
    (hmStar : IsSAOBAllocation (modelCovMatrix Z μ) w (allModelGroup L) α p q mStar)
    {ι' : Type*} [Fintype ι'] {S' : ι' → Finset (Fin L)}
    (hS' : ∀ k, (S' k).Nonempty) (hinj : Function.Injective S')
    {m' : ι' → ℕ} {β' : ι' → Fin L → ℝ}
    (hsupp : ∀ k ℓ, ℓ ∉ S' k → β' k ℓ = 0)
    (hzero : ∀ k, m' k = 0 → β' k = 0)
    (hsum : ∑ k, β' k = α)
    (hcost : allocationCost w S' m' ≤ p)
    (hcouple : ∀ k, q < ((S' k).card : ℕ∞) → m' k = 0) :
    variance (blueEstimator μ Z (allModelGroup L) mStar α) (sampleMeasure μ mStar) ≤
      variance (linearGroupEstimator Z S' m' β') (sampleMeasure μ m') := by
  let m := liftGroupMap S' m'
  let β := liftGroupMap S' β'
  have hsupp_lift := liftGroupMap_supp hsupp
  have hzero_lift := liftGroupMap_zero_of_zero S' hzero
  have hsum_lift : ∑ g : AllModelGroups L, β g = α := by
    rw [sum_liftGroupMap hS' hinj, hsum]
  have hcost_eq := allocationCost_liftGroupMap w hS' hinj m'
  have hcouple_lift := liftGroupMap_couple hcouple
  have hvar_eq : variance (linearGroupEstimator Z (allModelGroup L) m β) (sampleMeasure μ m) =
      variance (linearGroupEstimator Z S' m' β') (sampleMeasure μ m') := by
    rw [variance_linearGroupEstimator hZ hsupp_lift, variance_linearGroupEstimator hZ hsupp,
      groupVarianceSum_liftGroupMap (modelCovMatrix Z μ) hS' hinj m' β']
  rw [← hvar_eq]
  exact saob_variance_minimal hZ hC hmStar hsupp_lift hzero_lift hsum_lift
    (hcost_eq ▸ hcost) hcouple_lift

/-- Complexity comparison principle for $\mathrm{SAOB}$ and $\mathrm{SAOB}, q$ on the canonical
subset index space `AllModelGroups` against any `linearGroupEstimator` indexed by an arbitrary
injective nonempty model-group family `S'`. -/
theorem saob_complexity_optimal_allModelGroups
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (hC : (modelCovMatrix Z μ).PosDef) (Z₀ : Ω → ℝ)
    {w : Fin L → ℝ} (hw : ∀ ℓ, 0 < w ℓ)
    {α : Fin L → ℝ} {q : ℕ∞} {ε φ : ℝ}
    {ι' : Type*} [Fintype ι'] {S' : ι' → Finset (Fin L)}
    (hS' : ∀ k, (S' k).Nonempty) (hinj : Function.Injective S')
    {m' : ι' → ℕ} {β' : ι' → Fin L → ℝ}
    (hsupp : ∀ k ℓ, ℓ ∉ S' k → β' k ℓ = 0)
    (hzero : ∀ k, m' k = 0 → β' k = 0)
    (hsum : ∑ k, β' k = α)
    (hcouple : ∀ k, q < ((S' k).card : ℕ∞) → m' k = 0)
    (hmse : meanSquaredError (linearGroupEstimator Z S' m' β') (∫ ω, Z₀ ω ∂μ)
      (sampleMeasure μ m') ≤ ε ^ 2)
    (hcost : allocationCost w S' m' ≤ φ) :
    (∃ mStar, IsSAOBAllocation (modelCovMatrix Z μ) w (allModelGroup L) α
        (allocationCost w S' m') q mStar) ∧
      ∀ mStar, IsSAOBAllocation (modelCovMatrix Z μ) w (allModelGroup L) α
          (allocationCost w S' m') q mStar →
        meanSquaredError (blueEstimator μ Z (allModelGroup L) mStar α) (∫ ω, Z₀ ω ∂μ)
          (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost w (allModelGroup L) mStar ≤ allocationCost w S' m' ∧
        allocationCost w (allModelGroup L) mStar ≤ φ := by
  let m := liftGroupMap S' m'
  let β := liftGroupMap S' β'
  have hsupp_lift := liftGroupMap_supp hsupp
  have hzero_lift := liftGroupMap_zero_of_zero S' hzero
  have hsum_lift : ∑ g : AllModelGroups L, β g = α := by
    rw [sum_liftGroupMap hS' hinj, hsum]
  have hcost_eq := allocationCost_liftGroupMap w hS' hinj m'
  have hcouple_lift := liftGroupMap_couple hcouple
  have hmse_eq : meanSquaredError (linearGroupEstimator Z (allModelGroup L) m β) (∫ ω, Z₀ ω ∂μ)
      (sampleMeasure μ m) =
      meanSquaredError (linearGroupEstimator Z S' m' β') (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ m') := by
    rw [meanSquaredError_linearGroupEstimator hZ Z₀ hsupp_lift hzero_lift,
      meanSquaredError_linearGroupEstimator hZ Z₀ hsupp hzero,
      hsum_lift, hsum, groupVarianceSum_liftGroupMap (modelCovMatrix Z μ) hS' hinj m' β']
  have hres := saob_complexity_optimal hZ hC Z₀ hw (allModelGroup_nonempty L)
    hsupp_lift hzero_lift hsum_lift hcouple_lift (hmse_eq ▸ hmse) (hcost_eq ▸ hcost)
  rwa [hcost_eq] at hres

end AllModelGroupsSAOB

/-! ### 3. Non-Vacuity Witness on a Correlated Three-Model Probability Space -/

section NonVacuityWitness

/-- Uniform probability measure on `Fin 4` used to construct a concrete non-degenerate correlated
three-model family. -/
noncomputable def witnessUniformMeasure : Measure (Fin 4) :=
  PMF.toMeasure
    (PMF.ofFintype (fun _ : Fin 4 ↦ (4 : ℝ≥0∞)⁻¹)
      (by simp [Finset.sum_const, ENNReal.mul_inv_cancel]))

/-- Definitional expansion of `witnessUniformMeasure`. -/
lemma witnessUniformMeasure_def :
    witnessUniformMeasure =
      PMF.toMeasure
        (PMF.ofFintype (fun _ : Fin 4 ↦ (4 : ℝ≥0∞)⁻¹)
          (by simp [Finset.sum_const, ENNReal.mul_inv_cancel])) := by rfl

instance instIsProbabilityMeasureWitnessUniformMeasure :
    IsProbabilityMeasure witnessUniformMeasure := by
  rw [witnessUniformMeasure_def]
  infer_instance

/-- Concrete correlated three-model family $Z : \mathrm{Fin}\,3 \to \mathrm{Fin}\,4 \to \mathbb{R}$
with $Z_0 = (1, -1, 1, -1)$, $Z_1 = (1, 1, -1, -1)$, and $Z_2 = (2, 0, -1, -1)$ (non-diagonal
strictly positive-definite covariance matrix). -/
def witnessCorrelatedModels : Fin 3 → Fin 4 → ℝ :=
  ![![1, -1, 1, -1], ![1, 1, -1, -1], ![2, 0, -1, -1]]

/-- Definitional expansion of `witnessCorrelatedModels`. -/
lemma witnessCorrelatedModels_def :
    witnessCorrelatedModels =
      ![![1, -1, 1, -1], ![1, 1, -1, -1], ![2, 0, -1, -1]] := by rfl

private lemma integral_witnessUniformMeasure (f : Fin 4 → ℝ) :
    ∫ ω, f ω ∂witnessUniformMeasure = (1 / 4 : ℝ) * ∑ ω : Fin 4, f ω := by
  rw [witnessUniformMeasure_def, PMF.integral_eq_sum]
  simp [ENNReal.toReal_inv, mul_sum]

private lemma memLp_witnessCorrelatedModels (ℓ : Fin 3) :
    MemLp (witnessCorrelatedModels ℓ) 2 witnessUniformMeasure :=
  MemLp.of_discrete

private lemma witnessModelMean_eq_zero (ℓ : Fin 3) :
    modelMean witnessCorrelatedModels witnessUniformMeasure ℓ = 0 := by
  rw [modelMean_apply, integral_witnessUniformMeasure]
  fin_cases ℓ
  · simp [Fin.sum_univ_four, witnessCorrelatedModels_def]
  · simp [Fin.sum_univ_four, witnessCorrelatedModels_def]
  · simp [Fin.sum_univ_four, witnessCorrelatedModels_def]; norm_num

private lemma cov_witness (ℓ j : Fin 3) :
    cov[witnessCorrelatedModels ℓ, witnessCorrelatedModels j; witnessUniformMeasure] =
      (1 / 4 : ℝ) * ∑ ω : Fin 4,
        witnessCorrelatedModels ℓ ω * witnessCorrelatedModels j ω := by
  rw [covariance_eq_sub (memLp_witnessCorrelatedModels ℓ) (memLp_witnessCorrelatedModels j)]
  have hℓ := witnessModelMean_eq_zero ℓ
  have hj := witnessModelMean_eq_zero j
  rw [modelMean_apply] at hℓ hj
  rw [hℓ, hj, mul_zero, sub_zero, integral_witnessUniformMeasure]
  rfl

/-- The covariance matrix of `witnessCorrelatedModels` is strictly positive definite and has nonzero
off-diagonal correlation $\mathrm{Cov}(Z_0, Z_2) = 1/2$ and $\mathrm{Cov}(Z_1, Z_2) = 1$. -/
theorem posDef_modelCovMatrix_witnessCorrelatedModels :
    (modelCovMatrix witnessCorrelatedModels witnessUniformMeasure).PosDef ∧
      modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 0 2 = 1 / 2 ∧
      modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 1 2 = 1 := by
  have hc00 : modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 0 0 = 1 := by
    rw [modelCovMatrix_apply, cov_witness]
    simp [Fin.sum_univ_four, witnessCorrelatedModels_def]; norm_num
  have hc01 : modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 0 1 = 0 := by
    rw [modelCovMatrix_apply, cov_witness]
    simp [Fin.sum_univ_four, witnessCorrelatedModels_def]
  have hc02 : modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 0 2 = 1 / 2 := by
    rw [modelCovMatrix_apply, cov_witness]
    simp [Fin.sum_univ_four, witnessCorrelatedModels_def]; norm_num
  have hc11 : modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 1 1 = 1 := by
    rw [modelCovMatrix_apply, cov_witness]
    simp [Fin.sum_univ_four, witnessCorrelatedModels_def]; norm_num
  have hc12 : modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 1 2 = 1 := by
    rw [modelCovMatrix_apply, cov_witness]
    simp [Fin.sum_univ_four, witnessCorrelatedModels_def]; norm_num
  have hc22 : modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 2 2 = 3 / 2 := by
    rw [modelCovMatrix_apply, cov_witness]
    simp [Fin.sum_univ_four, witnessCorrelatedModels_def]; norm_num
  have hsym := isSymm_modelCovMatrix witnessCorrelatedModels witnessUniformMeasure
  have hc10 : modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 1 0 = 0 := by
    rw [modelCovMatrix_apply, covariance_comm, ← modelCovMatrix_apply, hc01]
  have hc20 : modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 2 0 = 1 / 2 := by
    rw [modelCovMatrix_apply, covariance_comm, ← modelCovMatrix_apply, hc02]
  have hc21 : modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 2 1 = 1 := by
    rw [modelCovMatrix_apply, covariance_comm, ← modelCovMatrix_apply, hc12]
  refine ⟨?_, hc02, hc12⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun v hv ↦ ?_
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three,
    hc00, hc01, hc02, hc10, hc11, hc12, hc20, hc21, hc22]
  have hquad : v 0 * (1 * v 0 + 0 * v 1 + 1 / 2 * v 2) +
      v 1 * (0 * v 0 + 1 * v 1 + 1 * v 2) +
      v 2 * (1 / 2 * v 0 + 1 * v 1 + 3 / 2 * v 2) =
      (v 0 + 1 / 2 * v 2) ^ 2 + (v 1 + v 2) ^ 2 + 1 / 4 * v 2 ^ 2 := by ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have h1 : (v 0 + 1 / 2 * v 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0 + 1 / 2 * v 2), sq_nonneg (v 1 + v 2), sq_nonneg (v 2)]
  have h2 : (v 1 + v 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0 + 1 / 2 * v 2), sq_nonneg (v 1 + v 2), sq_nonneg (v 2)]
  have h3 : v 2 ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0 + 1 / 2 * v 2), sq_nonneg (v 1 + v 2), sq_nonneg (v 2)]
  have hv2 : v 2 = 0 := sq_eq_zero_iff.mp h3
  have hv1 : v 1 = 0 := by linarith [sq_eq_zero_iff.mp h2]
  have hv0 : v 0 = 0 := by linarith [sq_eq_zero_iff.mp h1]
  apply hv
  ext i
  fin_cases i <;> assumption

/-- Joint non-vacuity witness simultaneously instantiating `saob_variance_minimal`,
`saob_complexity_optimal`, and the continuous optimal sample allocation theorems on the
non-degenerate correlated $L = 3$ model family `witnessCorrelatedModels`. -/
theorem witness_saob_and_optContinuousSamples_nonvacuous :
    let μ := witnessUniformMeasure
    let Z := witnessCorrelatedModels
    let C := modelCovMatrix Z μ
    let w : Fin 3 → ℝ := ![1, 2, 4]
    let S : AllModelGroups 3 → Finset (Fin 3) := allModelGroup 3
    let α : Fin 3 → ℝ := ![0, 0, 1]
    ∃ (mStar : AllModelGroups 3 → ℕ),
      IsSAOBAllocation C w S α 7 (2 : ℕ∞) mStar ∧
      variance (blueEstimator μ Z S mStar α) (sampleMeasure μ mStar) ≤ 3 / 2 ∧
      meanSquaredError (blueEstimator μ Z S mStar α)
        (∫ ω, Z 2 ω ∂μ) (sampleMeasure μ mStar) ≤ 3 / 2 ∧
      allocationCost w S mStar ≤ 7 ∧
      (∀ (β : AllModelGroups 3 → Fin 3 → ℝ), ∑ k, β k = α →
        ∑ k, optContinuousSamples C (fun k ↦ groupCost w (S k)) β 7 k *
          groupCost w (S k) = 7) := by
  intro μ Z C w S α
  have hC : C.PosDef := posDef_modelCovMatrix_witnessCorrelatedModels.1
  have hw : ∀ ℓ : Fin 3, 0 < w ℓ := by
    intro ℓ; fin_cases ℓ <;> norm_num [w]
  have hS : ∀ k : AllModelGroups 3, (S k).Nonempty := allModelGroup_nonempty 3
  let kTop : AllModelGroups 3 := ⟨{2}, singleton_nonempty 2⟩
  let m0 : AllModelGroups 3 → ℕ := fun k ↦ if k = kTop then 1 else 0
  let β0 : AllModelGroups 3 → Fin 3 → ℝ := fun k ↦ if k = kTop then α else 0
  have hsupp0 : ∀ k ℓ, ℓ ∉ S k → β0 k ℓ = 0 := by
    intro k ℓ hℓ
    dsimp only [β0]
    split_ifs with hk
    · subst hk
      dsimp only [S] at hℓ
      rw [allModelGroup_apply] at hℓ
      fin_cases ℓ
      · norm_num [α]
      · norm_num [α]
      · exact absurd (mem_singleton_self (2 : Fin 3)) hℓ
    · rfl
  have hzero0 : ∀ k, m0 k = 0 → β0 k = 0 := by
    intro k hmk
    dsimp only [m0, β0] at hmk ⊢
    split_ifs with hk
    · simp [hk] at hmk
    · rfl
  have hsum0 : ∑ k : AllModelGroups 3, β0 k = α := by
    rw [Finset.sum_eq_single kTop]
    · simp [β0]
    · intro k _ hk; simp [β0, hk]
    · intro h; exact (h (mem_univ kTop)).elim
  have hcouple0 : ∀ k : AllModelGroups 3, (2 : ℕ∞) < ((S k).card : ℕ∞) → m0 k = 0 := by
    intro k hcard
    dsimp only [m0]
    split_ifs with hk
    · subst hk
      simp [S, allModelGroup_apply, kTop] at hcard
    · rfl
  have hcost0 : allocationCost w S m0 = 4 := by
    rw [allocationCost_apply, Finset.sum_eq_single kTop]
    · simp [m0, S, allModelGroup_apply, kTop, groupCost_apply, w]
    · intro k _ hk; simp [m0, hk]
    · intro h; exact (h (mem_univ kTop)).elim
  have hvar0 : variance (linearGroupEstimator Z S m0 β0) (sampleMeasure μ m0) = 3 / 2 := by
    rw [variance_linearGroupEstimator memLp_witnessCorrelatedModels hsupp0,
      groupVarianceSum_apply, Finset.sum_eq_single kTop]
    · have hc22 : modelCovMatrix witnessCorrelatedModels witnessUniformMeasure 2 2 = 3 / 2 := by
        rw [modelCovMatrix_apply, cov_witness]
        simp [Fin.sum_univ_four, witnessCorrelatedModels_def]; norm_num
      simp only [m0, β0, ↓reduceIte, one_ne_zero, Nat.cast_one, inv_one, one_mul,
        dotProduct, mulVec, Fin.sum_univ_three, α, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, one_mul, zero_add, mul_zero, mul_one, hc22]
    · intro k _ hk; simp [m0, hk]
    · intro h; exact (h (mem_univ kTop)).elim
  have hdot0 : α ⬝ᵥ modelMean Z μ = 0 := by
    simp only [dotProduct]
    refine sum_eq_zero fun i _ ↦ ?_
    dsimp only [Z, μ]
    rw [witnessModelMean_eq_zero i, mul_zero]
  have hmean2 : ∫ ω, Z 2 ω ∂μ = 0 := by
    dsimp only [Z, μ]
    rw [← modelMean_apply]
    exact witnessModelMean_eq_zero 2
  have hfeas0 := isFeasibleBLUE_of_linearUnbiased hC hsupp0 hzero0 hsum0
  have hadm7 : IsAdmissibleSAOBAllocation C w S α 7 (2 : ℕ∞) m0 :=
    ⟨hfeas0, by linarith [hcost0], hcouple0⟩
  obtain ⟨mStar, hmStar⟩ := exists_isSAOBAllocation hw hS ⟨m0, hadm7⟩
  have hvar_le := saob_variance_minimal memLp_witnessCorrelatedModels hC hmStar hsupp0 hzero0
    hsum0 (by linarith [hcost0]) hcouple0
  have hmse_star : meanSquaredError (blueEstimator μ Z S mStar α) (∫ ω, Z 2 ω ∂μ)
      (sampleMeasure μ mStar) ≤ 3 / 2 := by
    rw [meanSquaredError_blueEstimator memLp_witnessCorrelatedModels hC (Z 2) hmStar.1.1,
      ← variance_blueEstimator memLp_witnessCorrelatedModels hC hmStar.1.1, hmean2, hdot0]
    linarith [hvar_le, hvar0]
  have hαne : α ≠ 0 := by
    intro h
    have := congrFun h 2
    norm_num [α] at this
  refine ⟨mStar, hmStar, by linarith [hvar_le, hvar0], hmse_star, hmStar.1.2.1, fun β hβ ↦ ?_⟩
  exact sum_optContinuousSamples_mul_eq hC (fun k ↦ groupCost_pos hw (hS k)) hαne hβ 7

/-- Joint non-vacuity witness instantiating `isBLUENormalSol_exists`,
`dotProduct_isBLUENormalSol_eq_blueEstimator`, and `saob_complexity_optimal_allModelGroups` on
`witnessCorrelatedModels`. -/
theorem witness_blueNormalSol_and_allModelGroups_nonvacuous :
    let μ := witnessUniformMeasure
    let Z := witnessCorrelatedModels
    let C := modelCovMatrix Z μ
    let w : Fin 3 → ℝ := ![1, 2, 4]
    let α : Fin 3 → ℝ := ![0, 0, 1]
    ∃ mStar : AllModelGroups 3 → ℕ,
      IsSAOBAllocation C w (allModelGroup 3) α 4 (2 : ℕ∞) mStar ∧
      meanSquaredError (blueEstimator μ Z (allModelGroup 3) mStar α)
        (∫ ω, Z 2 ω ∂μ) (sampleMeasure μ mStar) ≤ 3 / 2 ∧
      allocationCost w (allModelGroup 3) mStar ≤ 4 ∧
      ∀ ω : SampleSpace (Fin 4) mStar, ∃ μHat : Fin 3 → ℝ,
        IsBLUENormalSol Z C (allModelGroup 3) mStar ω μHat ∧
        α ⬝ᵥ μHat = blueEstimator μ Z (allModelGroup 3) mStar α ω := by
  intro μ Z C w α
  have hC : C.PosDef := posDef_modelCovMatrix_witnessCorrelatedModels.1
  have hw : ∀ ℓ : Fin 3, 0 < w ℓ := fun ℓ ↦ by fin_cases ℓ <;> norm_num [w]
  let S' : Fin 1 → Finset (Fin 3) := fun _ ↦ {2}
  let m' : Fin 1 → ℕ := fun _ ↦ 1
  let β' : Fin 1 → Fin 3 → ℝ := fun _ ↦ α
  have hS' : ∀ k : Fin 1, (S' k).Nonempty := fun _ ↦ singleton_nonempty 2
  have hinj : Function.Injective S' := Function.injective_of_subsingleton S'
  have hsupp : ∀ k ℓ, ℓ ∉ S' k → β' k ℓ = 0 := fun _ ℓ hℓ ↦ by
    dsimp only [S', β'] at hℓ ⊢
    fin_cases ℓ
    · norm_num [α]
    · norm_num [α]
    · exact absurd (mem_singleton_self (2 : Fin 3)) hℓ
  have hzero : ∀ k, m' k = 0 → β' k = 0 := fun k hmk ↦ by simp [m'] at hmk
  have hsum : ∑ k : Fin 1, β' k = α := by simp [β']
  have hcouple : ∀ k : Fin 1, (2 : ℕ∞) < ((S' k).card : ℕ∞) → m' k = 0 := fun k hcard ↦ by
    simp [S'] at hcard
  have hcost : allocationCost w S' m' = 4 := by
    simp [allocationCost_apply, m', S', groupCost_apply, w]
  have hmse : meanSquaredError (linearGroupEstimator Z S' m' β') (∫ ω, Z 2 ω ∂μ)
      (sampleMeasure μ m') ≤ (Real.sqrt (3 / 2)) ^ 2 := by
    rw [meanSquaredError_linearGroupEstimator memLp_witnessCorrelatedModels (Z 2) hsupp hzero,
      hsum]
    have hdot0 : α ⬝ᵥ modelMean Z μ = 0 := by
      simp only [dotProduct]
      refine sum_eq_zero fun i _ ↦ ?_
      dsimp only [Z, μ]
      rw [witnessModelMean_eq_zero i, mul_zero]
    have hmean2 : ∫ ω, Z 2 ω ∂μ = 0 := by
      dsimp only [Z, μ]
      rw [← modelMean_apply]
      exact witnessModelMean_eq_zero 2
    have hvar : groupVarianceSum C m' β' = 3 / 2 := by
      have hc22 : C 2 2 = 3 / 2 := by
        dsimp only [C, Z, μ]
        rw [modelCovMatrix_apply, cov_witness]
        simp [Fin.sum_univ_four, witnessCorrelatedModels_def]; norm_num
      simp [groupVarianceSum_apply, m', β', dotProduct, mulVec, Fin.sum_univ_three, α, hc22]
    rw [hdot0, hmean2, sub_self, zero_pow two_ne_zero, zero_add, hvar,
      Real.sq_sqrt (by norm_num)]
  have hopt := saob_complexity_optimal_allModelGroups memLp_witnessCorrelatedModels hC (Z 2) hw
    hS' hinj hsupp hzero hsum hcouple hmse (le_of_eq hcost)
  rcases hopt with ⟨⟨mStar, hmStar⟩, hall⟩
  have hmStar4 : IsSAOBAllocation C w (allModelGroup 3) α 4 (2 : ℕ∞) mStar := by
    simpa only [hcost] using hmStar
  have hbound := hall mStar hmStar
  have hmse_star : meanSquaredError (blueEstimator μ Z (allModelGroup 3) mStar α)
      (∫ ω, Z 2 ω ∂μ) (sampleMeasure μ mStar) ≤ 3 / 2 := by
    have hsq : (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    linarith [hbound.1, hsq]
  refine ⟨mStar, hmStar4, hmse_star, by simpa only [hcost] using hbound.2.1, fun ω ↦ ?_⟩
  rcases isBLUENormalSol_exists Z hC (allModelGroup 3) mStar ω with ⟨μHat, hsol⟩
  exact ⟨μHat, hsol, dotProduct_isBLUENormalSol_eq_blueEstimator hC hmStar4.1.1 hsol⟩

end NonVacuityWitness

end Papers.arxiv_2012_03658
