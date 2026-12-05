module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Jiang, Kun Wang, Xin Wang,
   "Physical Implementability of Linear Maps and Its Application in Error Mitigation",
   arXiv:2012.10959 (v1), https://arxiv.org/abs/2012.10959v1, DOI:
   https://doi.org/10.22331/q-2021-12-07-600. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2012_10959.StrongDuality

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.SubGaussian

/-!
# Probabilistic Error Cancellation and Sample Complexity

Section 4 of Jiaqing Jiang, Kun Wang, and Xin Wang,
*"Physical Implementability of Linear Maps and Its Application in Error Mitigation"*
(`arXiv:2012.10959v1`), proved under standard Lean axioms.

## Main declarations

- `paperSign`, `diagObservable`, `trace_comp_inv_mul`, `isDensityMatrix_apply_of_isCPTP`,
  `diag_re_nonneg_of_isDensityMatrix`, `sum_diag_re_eq_one_of_isDensityMatrix`: binary sign
  function, computational-basis diagonal observables, noise-inversion identity (`eq:invertible`),
  and Born-rule measurement probabilities on density matrices.
- `mitigationRoundProb`, `mitigationRoundPMF`, `mitigationRoundRV`, `mitigationRoundRV_mem_Icc`,
  `integral_mitigationRoundRV`: single-round quasiprobability branch-and-measurement distribution,
  single-round random variable $X^{(m)}$, boundedness in $[-\sum_\beta |\eta_\beta|,
  \sum_\beta |\eta_\beta|]$, and single-round expectation.
- `mitigationSampleMeasure`, `mitigationEstimator`, `integral_mitigationEstimator`,
  `mitigationEstimator_unbiased`, `exists_optimal_mitigation_unbiased`,
  `exists_optimal_qubit_mitigation_unbiased`: $M$-round product sampling measure, empirical mean
  estimator $\xi$ (`eq:empirical mean value`), and Lemma 16 (`lemma:unbiased`).
- `mitigationEstimator_hoeffding_bound`, `mitigationEstimator_hoeffding_bound_simplified`,
  `hoeffding_bound_le_iff_sample_complexity`, `mitigationEstimator_sample_complexity`,
  `mitigationEstimator_prob_lt_ge`, `mitigationEstimator_sample_complexity_logb`,
  `mitigationEstimator_prob_lt_ge_logb`: Hoeffding concentration inequality and sample-complexity
  bounds (`eq:number of copies`).
- `noisy_gate_decomposition`, `exists_optimal_noisy_gate_decomposition`: noisy-gate quasiprobability
  simulation identity $\mathcal{U} = \sum_\alpha \eta_\alpha \mathcal{E} \circ \mathcal{O}_\alpha
  \circ \mathcal{U}$.

## Source correspondence

-  (Section 4.1, `L1481–1528`): `paperSign`, `diagObservable`,
  `isDensityMatrix_apply_of_isCPTP`, `mitigationRoundPMF`, `mitigationRoundRV`,
  `mitigationRoundRV_mem_Icc`.
-  (`L1494–1496`): `trace_comp_inv_mul`.
-  (`L1529–1535`): `mitigationSampleMeasure`,
  `mitigationEstimator`, `mitigationEstimator_eq_div_sum`.
-  (Lemma 16, `L1554–1572`): `integral_mitigationRoundRV`,
  `integral_mitigationEstimator`, `mitigationEstimator_unbiased`,
  `exists_optimal_mitigation_unbiased`, `exists_optimal_qubit_mitigation_unbiased`.
-  (`L1542–1553`): `mitigationEstimator_hoeffding_bound`,
  `mitigationEstimator_hoeffding_bound_simplified`, `hoeffding_bound_le_iff_sample_complexity`,
  `mitigationEstimator_sample_complexity`, `mitigationEstimator_prob_lt_ge`,
  `mitigationEstimator_sample_complexity_logb`, `mitigationEstimator_prob_lt_ge_logb`,
  `exists_optimal_mitigation_sample_complexity`.
- Section 4.1 noisy-gate reduction (`L1596–1615`): `noisy_gate_decomposition`,
  `exists_optimal_noisy_gate_decomposition`.

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped ComplexOrder ENNReal Matrix MatrixOrder NNReal

namespace Papers.arxiv_2012_10959

/-! ### Binary sign function, diagonal observables, and Born probabilities -/

section ObservablesAndStates

/-- Binary sign function $\mathrm{sgn} : \mathbb{R} \to \{-1, 1\}$ from Section 5.1 (`L1526–1527`),
defined by $\mathrm{sgn}(x) = 1$ for $x > 0$ and $\mathrm{sgn}(x) = -1$ for $x \le 0$. -/
def paperSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else -1

theorem paperSign_def (x : ℝ) : paperSign x = if 0 < x then 1 else -1 := by rfl

/-- For $x > 0$, $\mathrm{sgn}(x) = 1$ (`L1527`). -/
theorem paperSign_of_pos {x : ℝ} (hx : 0 < x) : paperSign x = 1 := by
  simp [paperSign_def, hx]

/-- For $x \le 0$, $\mathrm{sgn}(x) = -1$ (`L1527`). -/
theorem paperSign_of_nonpos {x : ℝ} (hx : x ≤ 0) : paperSign x = -1 := by
  simp [paperSign_def, not_lt.mpr hx]

/-- $|\mathrm{sgn}(x)| = 1$ for every $x \in \mathbb{R}$. -/
@[simp]
theorem abs_paperSign (x : ℝ) : |paperSign x| = 1 := by
  by_cases hx : 0 < x
  · rw [paperSign_of_pos hx, abs_one]
  · rw [paperSign_of_nonpos (le_of_not_gt hx), abs_neg, abs_one]

/-- Polar identity $|x| \cdot \mathrm{sgn}(x) = x$ for every $x \in \mathbb{R}$, including
$x = 0$. -/
@[simp]
theorem abs_mul_paperSign (x : ℝ) : |x| * paperSign x = x := by
  by_cases hx : 0 < x
  · rw [paperSign_of_pos hx, mul_one, abs_of_pos hx]
  · have hle : x ≤ 0 := le_of_not_gt hx
    rw [paperSign_of_nonpos hle, abs_of_nonpos hle]
    ring

/-- Computational-basis diagonal observable $A = \sum_s a(s) |s\rangle\langle s|$ with real
eigenvalues $a : \iota \to \mathbb{R}$ (`L1483`). -/
def diagObservable {ι : Type*} [DecidableEq ι] (a : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun s ↦ (a s : ℂ)

theorem diagObservable_def {ι : Type*} [DecidableEq ι] (a : ι → ℝ) :
    diagObservable a = Matrix.diagonal fun s ↦ (a s : ℂ) := by rfl

@[simp]
theorem diagObservable_apply_same {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (s : ι) :
    diagObservable a s s = (a s : ℂ) := by
  rw [diagObservable_def, Matrix.diagonal_apply_eq]

theorem diagObservable_apply_ne {ι : Type*} [DecidableEq ι] (a : ι → ℝ) {s t : ι} (hst : s ≠ t) :
    diagObservable a s t = 0 := by
  rw [diagObservable_def, Matrix.diagonal_apply_ne _ hst]

/-- Every real computational-basis diagonal observable is Hermitian. -/
theorem isHermitian_diagObservable {ι : Type*} [DecidableEq ι] (a : ι → ℝ) :
    (diagObservable a).IsHermitian := by
  ext s t
  by_cases hst : s = t
  · subst hst
    simp [Matrix.conjTranspose_apply]
  · rw [Matrix.conjTranspose_apply, diagObservable_apply_ne a (Ne.symm hst),
      diagObservable_apply_ne a hst, star_zero]

/-- Expansion of `diagObservable a` in rank-one computational-basis projectors
$|s\rangle\langle s| = \mathrm{single}\,s\,s\,1$ (`L1483`). -/
theorem diagObservable_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    diagObservable a = ∑ s : ι, (a s : ℂ) • Matrix.single s s (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [diagObservable_apply_same, Fintype.sum_eq_single i fun s hs ↦ by simp [hs]]
    simp
  · rw [diagObservable_apply_ne a hij]
    symm
    exact Finset.sum_eq_zero fun s _ ↦ by
      by_cases hsi : s = i
      · subst hsi; simp [hij]
      · simp [hsi]

/-- Born expectation on a computational-basis projector:
$\mathrm{Tr}[X |s\rangle\langle s|] = X_{s,s}$ (`L1566`). -/
theorem trace_mul_single_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (s : ι) :
    (X * Matrix.single s s (1 : ℂ)).trace = X s s := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Fintype.sum_eq_single s fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]]
  rw [Fintype.sum_eq_single s fun j hj ↦ by simp [hj.symm]]
  simp

/-- Trace of $X A$ against a computational-basis diagonal observable $A$. -/
theorem trace_mul_diagObservable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (a : ι → ℝ) :
    (X * diagObservable a).trace = ∑ s : ι, X s s * (a s : ℂ) := by
  rw [diagObservable_def]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]

/-- Real part of $\mathrm{Tr}[X A]$ against a computational-basis diagonal observable $A$. -/
theorem re_trace_mul_diagObservable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (a : ι → ℝ) :
    (X * diagObservable a).trace.re = ∑ s : ι, (X s s).re * a s := by
  rw [trace_mul_diagObservable, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Complex.mul_re]

/-- For any Hermitian matrix $X$ (in particular any density matrix $\rho$) and real diagonal
observable $A$, $\mathrm{Tr}[X A]$ is real: $\mathrm{Tr}[X A] = \mathrm{Re}\,\mathrm{Tr}[X A]$. -/
theorem trace_mul_diagObservable_eq_ofReal_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (a : ι → ℝ) :
    (X * diagObservable a).trace = (((X * diagObservable a).trace.re : ℝ) : ℂ) :=
  trace_mul_eq_ofReal_re_of_isHermitian hX (isHermitian_diagObservable a)

/-- Noise-inversion identity (`eq:invertible`, `L1494–1496`): if $N$ is a left inverse of the
noise channel $E$, then $\mathrm{Tr}[(N \circ E)(\rho) A] = \mathrm{Tr}[\rho A]$. -/
theorem trace_comp_inv_mul {ι : Type*} [Fintype ι]
    {E N : Module.End ℂ (Matrix ι ι ℂ)} (hinv : ∀ X, N (E X) = X)
    (ρ A : Matrix ι ι ℂ) :
    ((N ∘ₗ E) ρ * A).trace = (ρ * A).trace := by
  rw [LinearMap.comp_apply, hinv ρ]

/-- Every CPTP quantum channel maps density matrices to density matrices. -/
theorem isDensityMatrix_apply_of_isCPTP {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Matrix A A ℂ} {O : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hρ : ρ.IsDensityMatrix) (hO : IsCPTP O) :
    (O ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨hO.isCP.isPositive.apply hρ.posSemidef, (hO.isTP.apply ρ).trans hρ.trace⟩

/-- Computational-basis diagonal entries of a density matrix have nonnegative real parts. -/
theorem diag_re_nonneg_of_isDensityMatrix {ι : Type*} [Fintype ι]
    {σ : Matrix ι ι ℂ} (hσ : σ.IsDensityMatrix) (s : ι) :
    0 ≤ (σ s s).re :=
  (Complex.nonneg_iff.mp hσ.posSemidef.diag_nonneg).1

/-- Computational-basis diagonal probabilities of a density matrix sum to $1$. -/
theorem sum_diag_re_eq_one_of_isDensityMatrix {ι : Type*} [Fintype ι]
    {σ : Matrix ι ι ℂ} (hσ : σ.IsDensityMatrix) :
    ∑ s : ι, (σ s s).re = 1 := by
  have htr : σ.trace.re = 1 := hσ.re_trace
  simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htr

end ObservablesAndStates

/-! ### Single-round quasiprobability sampling distribution and expectation -/

section SingleRound

/-- Joint single-round probability weight $(|\eta_\alpha| / \sum_\beta |\eta_\beta|) \cdot
\mathrm{Re}(\mathcal{O}_\alpha(\mathcal{E}(\rho))_{s,s})$ for branch $\alpha$ and
computational-basis outcome $s$ (`L1518–1522`). -/
def mitigationRoundProb {ι : Type*} {k : ℕ}
    (η : Fin k → ℝ) (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (ω : Fin k × ι) : ℝ :=
  (|η ω.1| / ∑ β : Fin k, |η β|) * (O ω.1 (E ρ) ω.2 ω.2).re

theorem mitigationRoundProb_def {ι : Type*} {k : ℕ}
    (η : Fin k → ℝ) (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (ω : Fin k × ι) :
    mitigationRoundProb η O E ρ ω =
      (|η ω.1| / ∑ β : Fin k, |η β|) * (O ω.1 (E ρ) ω.2 ω.2).re := by rfl

@[simp]
theorem mitigationRoundProb_apply {ι : Type*} {k : ℕ}
    (η : Fin k → ℝ) (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (ω : Fin k × ι) :
    mitigationRoundProb η O E ρ ω =
      (|η ω.1| / ∑ β : Fin k, |η β|) * (O ω.1 (E ρ) ω.2 ω.2).re := by rfl

/-- Nonnegativity of every single-round joint probability weight. -/
theorem mitigationRoundProb_nonneg {ι : Type*} [Fintype ι] {k : ℕ}
    (η : Fin k → ℝ) (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) (ω : Fin k × ι) :
    0 ≤ mitigationRoundProb η O E ρ ω := by
  rw [mitigationRoundProb_def]
  have hσ : (O ω.1 (E ρ)).IsDensityMatrix :=
    isDensityMatrix_apply_of_isCPTP (isDensityMatrix_apply_of_isCPTP hρ hE) (hO ω.1)
  exact mul_nonneg
    (div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (diag_re_nonneg_of_isDensityMatrix hσ ω.2)

/-- Normalization $\sum_{\alpha, s} p(\alpha, s) = 1$ of the single-round joint probabilities. -/
theorem sum_mitigationRoundProb_eq_one {ι : Type*} [Fintype ι] {k : ℕ}
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) :
    ∑ ω : Fin k × ι, mitigationRoundProb η O E ρ ω = 1 := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ α : Fin k,
      ∑ s : ι, mitigationRoundProb η O E ρ (α, s) = |η α| / ∑ β : Fin k, |η β| := fun α ↦ by
    simp only [mitigationRoundProb_apply, ← Finset.mul_sum]
    have hσ : (O α (E ρ)).IsDensityMatrix :=
      isDensityMatrix_apply_of_isCPTP (isDensityMatrix_apply_of_isCPTP hρ hE) (hO α)
    rw [sum_diag_re_eq_one_of_isDensityMatrix hσ, mul_one]
  simp_rw [hrow, ← Finset.sum_div]
  exact div_self hS.ne'

/-- `ℝ≥0∞`-valued normalization of the single-round joint probabilities. -/
theorem sum_ofReal_mitigationRoundProb_eq_one {ι : Type*} [Fintype ι] {k : ℕ}
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) :
    ∑ ω : Fin k × ι,
      ENNReal.ofReal ((|η ω.1| / ∑ β : Fin k, |η β|) * (O ω.1 (E ρ) ω.2 ω.2).re) = 1 := by
  change ∑ ω : Fin k × ι, ENNReal.ofReal (mitigationRoundProb η O E ρ ω) = 1
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun ω _ ↦ mitigationRoundProb_nonneg η O hO E hE ρ hρ ω),
    sum_mitigationRoundProb_eq_one η hS O hO E hE ρ hρ, ENNReal.ofReal_one]

/-- Joint single-round probability mass function on $\mathrm{Fin}\,k \times \iota$ for the
probabilistic error cancellation procedure (`L1518–1522`). -/
def mitigationRoundPMF {ι : Type*} [Fintype ι] {k : ℕ}
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) : PMF (Fin k × ι) :=
  PMF.ofFintype
    (fun ω ↦ ENNReal.ofReal ((|η ω.1| / ∑ β : Fin k, |η β|) * (O ω.1 (E ρ) ω.2 ω.2).re))
    (sum_ofReal_mitigationRoundProb_eq_one η hS O hO E hE ρ hρ)

theorem mitigationRoundPMF_def {ι : Type*} [Fintype ι] {k : ℕ}
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) :
    mitigationRoundPMF η hS O hO E hE ρ hρ =
      PMF.ofFintype
        (fun ω ↦ ENNReal.ofReal ((|η ω.1| / ∑ β : Fin k, |η β|) * (O ω.1 (E ρ) ω.2 ω.2).re))
        (sum_ofReal_mitigationRoundProb_eq_one η hS O hO E hE ρ hρ) := by rfl

@[simp]
theorem mitigationRoundPMF_apply {ι : Type*} [Fintype ι] {k : ℕ}
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) (ω : Fin k × ι) :
    mitigationRoundPMF η hS O hO E hE ρ hρ ω =
      ENNReal.ofReal ((|η ω.1| / ∑ β : Fin k, |η β|) * (O ω.1 (E ρ) ω.2 ω.2).re) := by rfl

/-- Single-round estimator random variable
$X^{(m)}(\alpha, s) = (\sum_\beta |\eta_\beta|) \cdot \mathrm{sgn}(\eta_\alpha) \cdot a(s)$
(`L1523–1525`). -/
def mitigationRoundRV {ι : Type*} {k : ℕ} (η : Fin k → ℝ) (a : ι → ℝ) (ω : Fin k × ι) : ℝ :=
  (∑ β : Fin k, |η β|) * paperSign (η ω.1) * a ω.2

theorem mitigationRoundRV_def {ι : Type*} {k : ℕ} (η : Fin k → ℝ) (a : ι → ℝ) (ω : Fin k × ι) :
    mitigationRoundRV η a ω = (∑ β : Fin k, |η β|) * paperSign (η ω.1) * a ω.2 := by rfl

/-- For an optimal quasiprobability decomposition of an HPTP map $N$ (`∑ |η_β| = γ(N)`), the
single-round random variable equals $2^{\nu(N)} \mathrm{sgn}(\eta_\alpha) a(s)$ (`L1523–1525`). -/
theorem mitigationRoundRV_eq_two_rpow_nu {A B ι : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {k : ℕ} {N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hN : IsHPTP N)
    {η : Fin k → ℝ} (hcost : ∑ β : Fin k, |η β| = gamma N) (a : ι → ℝ) (ω : Fin k × ι) :
    mitigationRoundRV η a ω = (2 : ℝ) ^ nu N * paperSign (η ω.1) * a ω.2 := by
  rw [mitigationRoundRV_def, hcost, two_rpow_nu_eq_gamma (gamma_pos_of_isHPTP hN)]

/-- Absolute-value bound $|X^{(m)}(\omega)| \le \sum_\beta |\eta_\beta|$ when $a(s) \in [-1, 1]$
(`L1551`). -/
theorem abs_mitigationRoundRV_le {ι : Type*} {k : ℕ} (η : Fin k → ℝ) {a : ι → ℝ}
    (ha : ∀ s, a s ∈ Set.Icc (-1) 1) (ω : Fin k × ι) :
    |mitigationRoundRV η a ω| ≤ ∑ β : Fin k, |η β| := by
  have hS_nonneg : 0 ≤ ∑ β : Fin k, |η β| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha_abs : |a ω.2| ≤ 1 := abs_le.mpr (ha ω.2)
  rw [mitigationRoundRV_def, abs_mul, abs_mul, abs_of_nonneg hS_nonneg, abs_paperSign, mul_one]
  exact mul_le_of_le_one_right hS_nonneg ha_abs

/-- Interval containment $X^{(m)}(\omega) \in [-\sum_\beta |\eta_\beta|, \sum_\beta |\eta_\beta|]$
when $a(s) \in [-1, 1]$ (`L1523–1525`). -/
theorem mitigationRoundRV_mem_Icc {ι : Type*} {k : ℕ} (η : Fin k → ℝ) {a : ι → ℝ}
    (ha : ∀ s, a s ∈ Set.Icc (-1) 1) (ω : Fin k × ι) :
    mitigationRoundRV η a ω ∈ Set.Icc (-(∑ β : Fin k, |η β|)) (∑ β : Fin k, |η β|) :=
  abs_le.mp (abs_mitigationRoundRV_le η ha ω)

/-- Any quasiprobability decomposition whose linear combination reverses a CPTP map on a nonempty
system has $\ell_1$-cost $\sum_\beta |\eta_\beta| \ge 1$ (hence strictly positive). -/
theorem one_le_sum_abs_of_comp_eq_id {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ}
    {η : Fin k → ℝ} {O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hO : ∀ α, IsCPTP (O α)) {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsCPTP E)
    (hinv : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id) :
    1 ≤ ∑ β : Fin k, |η β| := by
  have hTP : IsTP (∑ α : Fin k, (η α : ℂ) • O α) :=
    isTP_inverse_of_isTP hE.isTP fun X ↦ LinearMap.congr_fun hinv X
  exact one_le_of_mem_quasiprobCostSet hTP
    (mem_quasiprobCostSet_iff.mpr ⟨k, η, O, hO, rfl, rfl⟩)

/-- Single-round expectation identity (`L1563–1569`): the expected value of $X^{(m)}$ under
`mitigationRoundPMF` equals $\mathrm{Re}\,\mathrm{Tr}[(\sum_\alpha \eta_\alpha \mathcal{O}_\alpha)
(\mathcal{E}(\rho)) A]$. -/
theorem integral_mitigationRoundRV {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) (a : ι → ℝ) :
    ∫ ω, mitigationRoundRV η a ω
      ∂(mitigationRoundPMF η hS O hO E hE ρ hρ).toMeasure =
      (((∑ α : Fin k, (η α : ℂ) • O α) (E ρ)) * diagObservable a).trace.re := by
  set p := mitigationRoundPMF η hS O hO E hE ρ hρ
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  have hreal : ∀ ω : Fin k × ι,
      p.toMeasure.real {ω} = mitigationRoundProb η O E ρ ω := fun ω ↦ by
    rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_singleton p ω MeasurableSet.of_discrete,
      mitigationRoundPMF_apply]
    exact ENNReal.toReal_ofReal (mitigationRoundProb_nonneg η O hO E hE ρ hρ ω)
  simp_rw [hreal, smul_eq_mul, Fintype.sum_prod_type]
  have hterm : ∀ (α : Fin k) (s : ι),
      mitigationRoundProb η O E ρ (α, s) * mitigationRoundRV η a (α, s) =
        η α * ((O α (E ρ) s s).re * a s) := fun α s ↦ by
    rw [mitigationRoundProb_def, mitigationRoundRV_def]
    have hcancel : (|η α| / ∑ β : Fin k, |η β|) * (∑ β : Fin k, |η β|) = |η α| :=
      div_mul_cancel₀ |η α| hS.ne'
    calc ((|η α| / ∑ β : Fin k, |η β|) * (O α (E ρ) s s).re) *
          ((∑ β : Fin k, |η β|) * paperSign (η α) * a s)
        = ((|η α| / ∑ β : Fin k, |η β|) * (∑ β : Fin k, |η β|)) * paperSign (η α) *
            ((O α (E ρ) s s).re * a s) := by ring
      _ = (|η α| * paperSign (η α)) * ((O α (E ρ) s s).re * a s) := by rw [hcancel]
      _ = η α * ((O α (E ρ) s s).re * a s) := by rw [abs_mul_paperSign]
  simp_rw [hterm, ← Finset.mul_sum, ← re_trace_mul_diagObservable]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [Complex.mul_re]

/-- Single-round unbiasedness when $(\sum_\alpha \eta_\alpha \mathcal{O}_\alpha) \circ \mathcal{E}
= \mathrm{id}$. -/
theorem integral_mitigationRoundRV_of_comp_eq_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (hinv : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) (a : ι → ℝ) :
    ∫ ω, mitigationRoundRV η a ω
      ∂(mitigationRoundPMF η hS O hO E hE ρ hρ).toMeasure =
      (ρ * diagObservable a).trace.re := by
  rw [integral_mitigationRoundRV]
  have hρ_eq : (∑ α : Fin k, (η α : ℂ) • O α) (E ρ) = ρ := LinearMap.congr_fun hinv ρ
  rw [hρ_eq]

end SingleRound

/-! ### Multi-round empirical mean estimator and Lemma 16 (unbiasedness) -/

section MultiRoundEstimator

/-- $M$-round i.i.d. product probability measure on
$\mathrm{Fin}\,M \to \mathrm{Fin}\,k \times \iota$ for probabilistic error cancellation
(`L1515–1528`). -/
def mitigationSampleMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι] {k : ℕ}
    (M : ℕ) (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) :
    MeasureTheory.Measure (Fin M → Fin k × ι) :=
  MeasureTheory.Measure.pi fun _ : Fin M ↦ (mitigationRoundPMF η hS O hO E hE ρ hρ).toMeasure

theorem mitigationSampleMeasure_def {ι : Type*} [Fintype ι] [MeasurableSpace ι] {k : ℕ}
    (M : ℕ) (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) :
    mitigationSampleMeasure M η hS O hO E hE ρ hρ =
      MeasureTheory.Measure.pi
        fun _ : Fin M ↦ (mitigationRoundPMF η hS O hO E hE ρ hρ).toMeasure := by rfl

/-- The $M$-round sampling measure is a probability measure. -/
instance instIsProbabilityMeasureMitigationSampleMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] {k : ℕ} (M : ℕ) (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) :
    MeasureTheory.IsProbabilityMeasure (mitigationSampleMeasure M η hS O hO E hE ρ hρ) := by
  rw [mitigationSampleMeasure_def]
  infer_instance

/-- Empirical mean estimator $\xi = M^{-1} \sum_{m=1}^M X^{(m)}$ over $M$ sampling rounds
(`eq:empirical mean value`, `L1531–1532`). -/
def mitigationEstimator {ι : Type*} {k : ℕ} (M : ℕ) (η : Fin k → ℝ) (a : ι → ℝ)
    (ω : Fin M → Fin k × ι) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, mitigationRoundRV η a (ω m)

theorem mitigationEstimator_def {ι : Type*} {k : ℕ} (M : ℕ) (η : Fin k → ℝ) (a : ι → ℝ)
    (ω : Fin M → Fin k × ι) :
    mitigationEstimator M η a ω = (M : ℝ)⁻¹ * ∑ m : Fin M, mitigationRoundRV η a (ω m) := by rfl

/-- Expanded form $\xi = \frac{\sum_\beta |\eta_\beta|}{M} \sum_{m=1}^M \mathrm{sgn}(\eta^{(m)})
A(s^{(m)})$ matching the right-hand side of `eq:empirical mean value` (`L1531–1532`). -/
theorem mitigationEstimator_eq_div_sum {ι : Type*} {k : ℕ} (M : ℕ) (η : Fin k → ℝ) (a : ι → ℝ)
    (ω : Fin M → Fin k × ι) :
    mitigationEstimator M η a ω =
      ((∑ β : Fin k, |η β|) / (M : ℝ)) * ∑ m : Fin M, paperSign (η (ω m).1) * a (ω m).2 := by
  rw [mitigationEstimator_def]
  simp only [mitigationRoundRV_def, mul_assoc, ← Finset.mul_sum]
  ring

/-- Expected value of the $M$-round empirical mean estimator $\xi$ for any $M > 0$. -/
theorem integral_mitigationEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    {M : ℕ} (hM : 0 < M)
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) (a : ι → ℝ) :
    ∫ ω, mitigationEstimator M η a ω
      ∂mitigationSampleMeasure M η hS O hO E hE ρ hρ =
      (((∑ α : Fin k, (η α : ℂ) • O α) (E ρ)) * diagObservable a).trace.re := by
  let μ₀ := (mitigationRoundPMF η hS O hO E hE ρ hρ).toMeasure
  let μ := MeasureTheory.Measure.pi fun _ : Fin M ↦ μ₀
  simp_rw [mitigationSampleMeasure_def, mitigationEstimator_def]
  rw [MeasureTheory.integral_const_mul]
  have hsum_int : (∫ ω : Fin M → Fin k × ι, ∑ m : Fin M, mitigationRoundRV η a (ω m) ∂μ) =
      ∑ m : Fin M, ∫ ω : Fin M → Fin k × ι, mitigationRoundRV η a (ω m) ∂μ := by
    rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    simp_rw [smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    simp_rw [smul_eq_mul]
  rw [hsum_int]
  have hcoord : ∀ m : Fin M,
      (∫ ω : Fin M → Fin k × ι, mitigationRoundRV η a (ω m) ∂μ) =
        ∫ z, mitigationRoundRV η a z ∂μ₀ := fun m ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ μ₀) m
    rw [← hmp.map_eq, MeasureTheory.integral_map (measurable_pi_apply m).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [inv_mul_cancel_left₀ hM_ne]
  exact integral_mitigationRoundRV η hS O hO E hE ρ hρ a

/-- **Lemma 16** (`lemma:unbiased`, `L1554–1572`): For $M > 0$, whenever the quasiprobability
decomposition $\Phi = \sum_\alpha \eta_\alpha \mathcal{O}_\alpha$ satisfies
$\Phi \circ \mathcal{E} = \mathrm{id}$, the empirical mean estimator $\xi$ is an unbiased estimator
of $\mathrm{Re}\,\mathrm{Tr}[\rho A]$. -/
theorem mitigationEstimator_unbiased {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    {M : ℕ} (hM : 0 < M)
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (hinv : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) (a : ι → ℝ) :
    ∫ ω, mitigationEstimator M η a ω
      ∂mitigationSampleMeasure M η hS O hO E hE ρ hρ =
      (ρ * diagObservable a).trace.re := by
  rw [integral_mitigationEstimator hM η hS O hO E hE ρ hρ a]
  have hρ_eq : (∑ α : Fin k, (η α : ℂ) • O α) (E ρ) = ρ := LinearMap.congr_fun hinv ρ
  rw [hρ_eq]

/-- Optimal probabilistic error cancellation for any invertible CPTP noise channel $E$ with left
inverse $N$: combining Property 1 (`isHPTP_inverse_of_isCPTP`) with optimal attainment
(`exists_optimal_quasiprob_decomp`) yields an optimal CPTP decomposition of $N$ with $\ell_1$-cost
$2^{\nu(N)}$ whose $M$-round empirical mean estimator $\xi$ is unbiased for
$\mathrm{Tr}[\rho A]$. -/
theorem exists_optimal_mitigation_unbiased {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {E N : Module.End ℂ (Matrix ι ι ℂ)} (hE : IsCPTP E) (hinv : ∀ X, N (E X) = X)
    {M : ℕ} (hM : 0 < M) (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) (a : ι → ℝ) :
    ∃ (k : ℕ) (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
      (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α)),
      N = ∑ α : Fin k, (η α : ℂ) • O α ∧
      ∑ β : Fin k, |η β| = (2 : ℝ) ^ nu N ∧
      ∫ ω, mitigationEstimator M η a ω
        ∂mitigationSampleMeasure M η hS O hO E hE ρ hρ =
        (ρ * diagObservable a).trace.re := by
  have : Nonempty ι := hρ.nonempty
  have hN : IsHPTP N := isHPTP_inverse_of_isCPTP hE hinv
  obtain ⟨k, η, O, hO, hdecomp, hsum⟩ := exists_optimal_quasiprob_decomp hN
  have hcost : ∑ β : Fin k, |η β| = (2 : ℝ) ^ nu N :=
    hsum.trans (two_rpow_nu_eq_gamma (gamma_pos_of_isHPTP hN)).symm
  have hS : 0 < ∑ β : Fin k, |η β| := hcost ▸ Real.rpow_pos_of_pos two_pos (nu N)
  have hcomp : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id := by
    rw [← hdecomp]
    ext X i j
    exact congrArg (fun Z ↦ Z i j) (hinv X)
  exact ⟨k, η, hS, O, hO, hdecomp, hcost,
    mitigationEstimator_unbiased hM η hS O hO E hE hcomp ρ hρ a⟩

/-- $n$-qubit computational-basis specialization ($\iota = \mathrm{Fin}\,n \to \mathrm{Bool}$,
representing $\{0,1\}^n$ in `L1483` and `L1521–1522`) of `exists_optimal_mitigation_unbiased`. -/
theorem exists_optimal_qubit_mitigation_unbiased {n : ℕ}
    {E N : Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)}
    (hE : IsCPTP E) (hinv : ∀ X, N (E X) = X)
    {M : ℕ} (hM : 0 < M)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : ρ.IsDensityMatrix)
    (a : (Fin n → Bool) → ℝ) :
    ∃ (k : ℕ) (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
      (O : Fin k → (Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
      (hO : ∀ α, IsCPTP (O α)),
      N = ∑ α : Fin k, (η α : ℂ) • O α ∧
      ∑ β : Fin k, |η β| = (2 : ℝ) ^ nu N ∧
      ∫ ω, mitigationEstimator M η a ω
        ∂mitigationSampleMeasure M η hS O hO E hE ρ hρ =
        (ρ * diagObservable a).trace.re :=
  exists_optimal_mitigation_unbiased hE hinv hM ρ hρ a

end MultiRoundEstimator

/-! ### Hoeffding concentration inequality and sample complexity (`eq:number of copies`) -/

section HoeffdingAndSampleComplexity

private lemma centered_round_subgaussian {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {k : ℕ}
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix)
    {a : ι → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1) 1) :
    let μ₀ := (mitigationRoundPMF η hS O hO E hE ρ hρ).toMeasure
    let C := ∑ β : Fin k, |η β|
    ProbabilityTheory.HasSubgaussianMGF
      (fun z ↦ mitigationRoundRV η a z - ∫ z', mitigationRoundRV η a z' ∂μ₀)
      ⟨C ^ 2, sq_nonneg C⟩ μ₀ := by
  intro μ₀ C
  have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ₀)
    (X := mitigationRoundRV η a) (a := -C) (b := C)
    Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall fun z ↦ mitigationRoundRV_mem_Icc η ha z)
  have hparam : ((‖C - (-C)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨C ^ 2, sq_nonneg C⟩ := by
    ext
    push_cast
    rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    change (2 * C / 2) ^ 2 = C ^ 2
    ring
  rwa [hparam] at hsubG

/-- General Hoeffding concentration bound for the $M$-round empirical mean estimator $\xi$ around
its expectation, matching the exact uncancelled form in step `(a)` of `eq:number of copies`
(`L1546–1547`). -/
theorem mitigationEstimator_hoeffding_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    {M : ℕ} (hM : 0 < M)
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix)
    {a : ι → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1) 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (mitigationSampleMeasure M η hS O hO E hE ρ hρ).real
      {ω | δ ≤ |mitigationEstimator M η a ω -
        (((∑ α : Fin k, (η α : ℂ) • O α) (E ρ)) * diagObservable a).trace.re|} ≤
      2 * Real.exp
        (-(2 * (M : ℝ) ^ 2 * δ ^ 2) / (4 * (M : ℝ) * (∑ β : Fin k, |η β|) ^ 2)) := by
  let μ₀ := (mitigationRoundPMF η hS O hO E hE ρ hρ).toMeasure
  let μ := mitigationSampleMeasure M η hS O hO E hE ρ hρ
  let C := ∑ β : Fin k, |η β|
  let c₀ : ℝ≥0 := ⟨C ^ 2, sq_nonneg C⟩
  let μY : ℝ := ∫ z, mitigationRoundRV η a z ∂μ₀
  have hμY : μY = (((∑ α : Fin k, (η α : ℂ) • O α) (E ρ)) * diagObservable a).trace.re :=
    integral_mitigationRoundRV η hS O hO E hE ρ hρ a
  let Z : Fin k × ι → ℝ := fun z ↦ mitigationRoundRV η a z - μY
  have hZ₀ : ProbabilityTheory.HasSubgaussianMGF Z c₀ μ₀ :=
    centered_round_subgaussian η hS O hO E hE ρ hρ ha
  have hZ₀_neg : ProbabilityTheory.HasSubgaussianMGF (-Z) c₀ μ₀ := hZ₀.neg
  let X : Fin M → (Fin M → Fin k × ι) → ℝ := fun m ω ↦ Z (ω m)
  let Xneg : Fin M → (Fin M → Fin k × ι) → ℝ := fun m ω ↦ (-Z) (ω m)
  have h_indep : ProbabilityTheory.iIndepFun X μ := by
    rw [show μ = MeasureTheory.Measure.pi fun _ : Fin M ↦ μ₀ from rfl]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have h_indep_neg : ProbabilityTheory.iIndepFun Xneg μ := by
    rw [show μ = MeasureTheory.Measure.pi fun _ : Fin M ↦ μ₀ from rfl]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hmap_eval : ∀ m : Fin M, μ.map (Function.eval m) = μ₀ := fun m ↦ by
    rw [show μ = MeasureTheory.Measure.pi fun _ : Fin M ↦ μ₀ from rfl]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ μ₀) m).map_eq
  have hX_subG : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      ProbabilityTheory.HasSubgaussianMGF (X m) c₀ μ := fun m _ ↦ by
    have hZ_map : ProbabilityTheory.HasSubgaussianMGF Z c₀ (μ.map (Function.eval m)) := by
      rw [hmap_eval m]; exact hZ₀
    exact ProbabilityTheory.HasSubgaussianMGF.of_map Measurable.of_discrete.aemeasurable hZ_map
  have hXneg_subG : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      ProbabilityTheory.HasSubgaussianMGF (Xneg m) c₀ μ := fun m _ ↦ by
    have hZneg_map : ProbabilityTheory.HasSubgaussianMGF (-Z) c₀ (μ.map (Function.eval m)) := by
      rw [hmap_eval m]; exact hZ₀_neg
    exact ProbabilityTheory.HasSubgaussianMGF.of_map Measurable.of_discrete.aemeasurable hZneg_map
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ht : 0 ≤ (M : ℝ) * δ := mul_nonneg hM_pos.le hδ
  have htail_pos :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      h_indep hX_subG ht
  have htail_neg :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      h_indep_neg hXneg_subG ht
  have hsum_Z : ∀ ω : Fin M → Fin k × ι,
      ∑ m : Fin M, Z (ω m) = (M : ℝ) * (mitigationEstimator M η a ω - μY) := fun ω ↦ by
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mitigationEstimator_def]
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    field_simp [hM_ne]
  have hset_pos : {ω | δ ≤ mitigationEstimator M η a ω - μY} =
      {ω | (M : ℝ) * δ ≤ ∑ m : Fin M, X m ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X, hsum_Z ω]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hM_pos.le,
      fun h ↦ le_of_mul_le_mul_left h hM_pos⟩
  have hset_neg : {ω | δ ≤ -(mitigationEstimator M η a ω - μY)} =
      {ω | (M : ℝ) * δ ≤ ∑ m : Fin M, Xneg m ω} := by
    ext ω
    have hneg_sum : ∑ m : Fin M, Xneg m ω = -(∑ m : Fin M, Z (ω m)) := by
      simp [Xneg]
    simp only [Set.mem_ofPred_eq, hneg_sum, hsum_Z ω, ← mul_neg]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hM_pos.le,
      fun h ↦ le_of_mul_le_mul_left h hM_pos⟩
  have hset_union : {ω | δ ≤ |mitigationEstimator M η a ω - μY|} =
      {ω | δ ≤ mitigationEstimator M η a ω - μY} ∪
        {ω | δ ≤ -(mitigationEstimator M η a ω - μY)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  have hexp_eq :
      -((M : ℝ) * δ) ^ 2 / (2 * ↑(∑ _m : Fin M, c₀)) =
        -(2 * (M : ℝ) ^ 2 * δ ^ 2) / (4 * (M : ℝ) * C ^ 2) := by
    have hc : (↑(∑ _m : Fin M, c₀) : ℝ) = (M : ℝ) * C ^ 2 := by
      push_cast
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    rw [hc]
    have hden1 : (2 : ℝ) * ((M : ℝ) * C ^ 2) ≠ 0 := by positivity
    have hden2 : (4 : ℝ) * (M : ℝ) * C ^ 2 ≠ 0 := by positivity
    field_simp [hden1, hden2]
    ring
  rw [← hμY, hset_union]
  calc μ.real ({ω | δ ≤ mitigationEstimator M η a ω - μY} ∪
        {ω | δ ≤ -(mitigationEstimator M η a ω - μY)})
      ≤ μ.real {ω | δ ≤ mitigationEstimator M η a ω - μY} +
          μ.real {ω | δ ≤ -(mitigationEstimator M η a ω - μY)} :=
        MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-((M : ℝ) * δ) ^ 2 / (2 * ↑(∑ _m : Fin M, c₀))) +
          Real.exp (-((M : ℝ) * δ) ^ 2 / (2 * ↑(∑ _m : Fin M, c₀))) := by
        rw [hset_pos, hset_neg]
        exact add_le_add htail_pos htail_neg
    _ = 2 * Real.exp (-(2 * (M : ℝ) ^ 2 * δ ^ 2) / (4 * (M : ℝ) * C ^ 2)) := by
        rw [hexp_eq, ← two_mul]

/-- **Hoeffding tail bound** (`eq:number of copies`, step `(a)`, `L1546–1547`): when
$\Phi = \sum_\alpha \eta_\alpha \mathcal{O}_\alpha$ satisfies $\Phi \circ \mathcal{E} = \mathrm{id}$
and $a(s) \in [-1, 1]$,
$\Pr(|\xi - \mathrm{Tr}[\rho A]| \ge \delta) \le 2 \exp(-2 M^2 \delta^2 / (4 M C^2))$ where
$C = \sum_\beta |\eta_\beta|$. -/
theorem mitigationEstimator_hoeffding_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    {M : ℕ} (hM : 0 < M)
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (hinv : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix)
    {a : ι → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1) 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (mitigationSampleMeasure M η hS O hO E hE ρ hρ).real
      {ω | δ ≤ |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re|} ≤
      2 * Real.exp
        (-(2 * (M : ℝ) ^ 2 * δ ^ 2) / (4 * (M : ℝ) * (∑ β : Fin k, |η β|) ^ 2)) := by
  have hρ_eq : (∑ α : Fin k, (η α : ℂ) • O α) (E ρ) = ρ := LinearMap.congr_fun hinv ρ
  simpa only [hρ_eq] using
    mitigationEstimator_hoeffding_general hM η hS O hO E hE ρ hρ ha hδ

/-- Simplified Hoeffding tail bound (`2 * exp(-M δ^2 / (2 C^2))`) after cancelling $2M$ in the
fraction of `eq:number of copies` (`L1547`). -/
theorem mitigationEstimator_hoeffding_bound_simplified {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    {M : ℕ} (hM : 0 < M)
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hE : IsCPTP E)
    (hinv : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix)
    {a : ι → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1) 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (mitigationSampleMeasure M η hS O hO E hE ρ hρ).real
      {ω | δ ≤ |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re|} ≤
      2 * Real.exp (-((M : ℝ) * δ ^ 2) / (2 * (∑ β : Fin k, |η β|) ^ 2)) := by
  refine (mitigationEstimator_hoeffding_bound hM η hS O hO E hE hinv ρ hρ ha hδ).trans_eq ?_
  congr 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hden1 : (4 : ℝ) * (M : ℝ) * (∑ β : Fin k, |η β|) ^ 2 ≠ 0 := by positivity
  have hden2 : (2 : ℝ) * (∑ β : Fin k, |η β|) ^ 2 ≠ 0 := by positivity
  field_simp [hden1, hden2]
  ring

/-- Hoeffding tail bound in terms of $2^{2 \nu(N)}$ for an optimal quasiprobability decomposition
(`∑ |η_β| = (2 : ℝ) ^ nu N`), matching step `(a)` of `eq:number of copies` (`L1546–1547`)
verbatim. -/
theorem mitigationEstimator_hoeffding_bound_nu {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    {M : ℕ} (hM : 0 < M)
    {E N : Module.End ℂ (Matrix ι ι ℂ)} (hE : IsCPTP E)
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (hinv : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id)
    (hcost : ∑ β : Fin k, |η β| = (2 : ℝ) ^ nu N)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix)
    {a : ι → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1) 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (mitigationSampleMeasure M η hS O hO E hE ρ hρ).real
      {ω | δ ≤ |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re|} ≤
      2 * Real.exp (-(2 * (M : ℝ) ^ 2 * δ ^ 2) / (4 * (M : ℝ) * (2 : ℝ) ^ (2 * nu N))) := by
  have hpow : ((2 : ℝ) ^ nu N) ^ 2 = (2 : ℝ) ^ (2 * nu N) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ nu N) 2, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
      mul_comm]
  refine (mitigationEstimator_hoeffding_bound hM η hS O hO E hE hinv ρ hρ ha hδ).trans_eq ?_
  rw [hcost, hpow]

/-- Exact equivalence between the Hoeffding upper-bound threshold
$2 \exp(-2 M^2 \delta^2 / (4 M 2^{2\nu})) \le \varepsilon$ and the sample-complexity inequality
$M \ge 2^{2\nu + 1} \log(2 / \varepsilon) / \delta^2$ (`eq:number of copies`, `L1547–1549`). -/
theorem hoeffding_bound_le_iff_sample_complexity {ν δ ε : ℝ} {M : ℕ}
    (hM : 0 < M) (hδ : 0 < δ) (hε : 0 < ε) :
    2 * Real.exp (-(2 * (M : ℝ) ^ 2 * δ ^ 2) / (4 * (M : ℝ) * (2 : ℝ) ^ (2 * ν))) ≤ ε ↔
      (2 : ℝ) ^ (2 * ν + 1) * Real.log (2 / ε) / δ ^ 2 ≤ (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hR_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * ν) := Real.rpow_pos_of_pos two_pos (2 * ν)
  have hR1 : (2 : ℝ) ^ (2 * ν + 1) = 2 * (2 : ℝ) ^ (2 * ν) := by
    rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
  have hR1_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * ν + 1) := by rw [hR1]; positivity
  have hexp_arg :
      -(2 * (M : ℝ) ^ 2 * δ ^ 2) / (4 * (M : ℝ) * (2 : ℝ) ^ (2 * ν)) =
        -((M : ℝ) * δ ^ 2) / (2 : ℝ) ^ (2 * ν + 1) := by
    rw [hR1]
    have hden1 : (4 : ℝ) * (M : ℝ) * (2 : ℝ) ^ (2 * ν) ≠ 0 := by positivity
    have hden2 : (2 : ℝ) * (2 : ℝ) ^ (2 * ν) ≠ 0 := by positivity
    field_simp [hden1, hden2]
    ring
  have hlog_inv : Real.log (ε / 2) = -Real.log (2 / ε) := by
    rw [← Real.log_inv, inv_div]
  rw [hexp_arg]
  constructor
  · intro hle
    have hexp_le : Real.exp (-((M : ℝ) * δ ^ 2) / (2 : ℝ) ^ (2 * ν + 1)) ≤ ε / 2 := by linarith
    have harg_le : -((M : ℝ) * δ ^ 2) / (2 : ℝ) ^ (2 * ν + 1) ≤ Real.log (ε / 2) :=
      (Real.le_log_iff_exp_le (half_pos hε)).mpr hexp_le
    rw [hlog_inv, neg_div, neg_le_neg_iff, le_div_iff₀ hR1_pos, mul_comm] at harg_le
    exact (div_le_iff₀ (sq_pos_of_pos hδ)).mpr harg_le
  · intro hM_ge
    have h1 : (2 : ℝ) ^ (2 * ν + 1) * Real.log (2 / ε) ≤ (M : ℝ) * δ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hδ)).mp hM_ge
    have h2 : Real.log (2 / ε) ≤ ((M : ℝ) * δ ^ 2) / (2 : ℝ) ^ (2 * ν + 1) := by
      rwa [le_div_iff₀ hR1_pos, mul_comm]
    have h3 : -((M : ℝ) * δ ^ 2) / (2 : ℝ) ^ (2 * ν + 1) ≤ Real.log (ε / 2) := by
      rw [hlog_inv, neg_div, neg_le_neg_iff]
      exact h2
    have hexp_le : Real.exp (-((M : ℝ) * δ ^ 2) / (2 : ℝ) ^ (2 * ν + 1)) ≤ ε / 2 :=
      (Real.le_log_iff_exp_le (half_pos hε)).mp h3
    linarith

/-- **Sample complexity guarantee** (`eq:number of copies`, `L1542–1550`): for an optimal
quasiprobability decomposition (`∑ |η_β| = (2 : ℝ) ^ nu N`), if
$M \ge 2^{2\nu(N) + 1} \log(2 / \varepsilon) / \delta^2$, the probability of estimation error at
least $\delta$ is at most $\varepsilon$. -/
theorem mitigationEstimator_sample_complexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    {M : ℕ} (hM : 0 < M)
    {E N : Module.End ℂ (Matrix ι ι ℂ)} (hE : IsCPTP E)
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (hinv : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id)
    (hcost : ∑ β : Fin k, |η β| = (2 : ℝ) ^ nu N)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix)
    {a : ι → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1) 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hM_ge : (2 : ℝ) ^ (2 * nu N + 1) * Real.log (2 / ε) / δ ^ 2 ≤ (M : ℝ)) :
    (mitigationSampleMeasure M η hS O hO E hE ρ hρ).real
      {ω | δ ≤ |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re|} ≤ ε :=
  (mitigationEstimator_hoeffding_bound_nu hM hE η hS O hO hinv hcost ρ hρ ha hδ.le).trans
    ((hoeffding_bound_le_iff_sample_complexity hM hδ hε).mpr hM_ge)

/-- Complementary confidence guarantee (`L1543–1544`): under the sample-complexity condition
$M \ge 2^{2\nu(N) + 1} \log(2 / \varepsilon) / \delta^2$, the estimator $\xi$ approximates
$\mathrm{Tr}[\rho A]$ within error $\delta$ with probability at least $1 - \varepsilon$. -/
theorem mitigationEstimator_prob_lt_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    {M : ℕ} (hM : 0 < M)
    {E N : Module.End ℂ (Matrix ι ι ℂ)} (hE : IsCPTP E)
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (hinv : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id)
    (hcost : ∑ β : Fin k, |η β| = (2 : ℝ) ^ nu N)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix)
    {a : ι → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1) 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hM_ge : (2 : ℝ) ^ (2 * nu N + 1) * Real.log (2 / ε) / δ ^ 2 ≤ (M : ℝ)) :
    1 - ε ≤ (mitigationSampleMeasure M η hS O hO E hE ρ hρ).real
      {ω | |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re| < δ} := by
  let μ := mitigationSampleMeasure M η hS O hO E hE ρ hρ
  let S : Set (Fin M → Fin k × ι) :=
    {ω | |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re| < δ}
  have hSc : Sᶜ = {ω | δ ≤ |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re|} := by
    ext ω; simp [S]
  have htail : μ.real Sᶜ ≤ ε := by
    rw [hSc]
    exact mitigationEstimator_sample_complexity hM hE η hS O hO hinv hcost ρ hρ ha hδ hε hM_ge
  have hcompl : μ.real Sᶜ = 1 - μ.real S :=
    MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete
  linarith

private lemma log_le_logb_two_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ Real.logb 2 x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have hlt : Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log two_pos h2_lt_e
    rw [Real.log_exp] at hlt
    exact hlt.le
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.logb, le_div_iff₀ hlog2_pos]
  exact mul_le_of_le_one_right hlogx_nonneg hlog2_le_one

/-- Base-$2$ logarithm sample-complexity guarantee (`eq:number of copies`): for
$0 < \varepsilon \le 2$, if $M \ge 2^{2\nu(N) + 1} \log_2(2 / \varepsilon) / \delta^2$, then the
tail probability is at most $\varepsilon$. -/
theorem mitigationEstimator_sample_complexity_logb {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    {M : ℕ} (hM : 0 < M)
    {E N : Module.End ℂ (Matrix ι ι ℂ)} (hE : IsCPTP E)
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (hinv : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id)
    (hcost : ∑ β : Fin k, |η β| = (2 : ℝ) ^ nu N)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix)
    {a : ι → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1) 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hM_ge : (2 : ℝ) ^ (2 * nu N + 1) * Real.logb 2 (2 / ε) / δ ^ 2 ≤ (M : ℝ)) :
    (mitigationSampleMeasure M η hS O hO E hE ρ hρ).real
      {ω | δ ≤ |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re|} ≤ ε := by
  have h1 : 1 ≤ 2 / ε := (one_le_div hε).mpr hε2
  have hlog_le : Real.log (2 / ε) ≤ Real.logb 2 (2 / ε) := log_le_logb_two_of_one_le h1
  have hM_ge_nat : (2 : ℝ) ^ (2 * nu N + 1) * Real.log (2 / ε) / δ ^ 2 ≤ (M : ℝ) := by
    refine le_trans ?_ hM_ge
    gcongr
  exact mitigationEstimator_sample_complexity hM hE η hS O hO hinv hcost ρ hρ ha hδ hε hM_ge_nat

/-- Base-$2$ logarithm confidence guarantee (`eq:number of copies`): for $0 < \varepsilon \le 2$,
if $M \ge 2^{2\nu(N) + 1} \log_2(2 / \varepsilon) / \delta^2$, the estimator $\xi$ approximates
$\mathrm{Tr}[\rho A]$ within error $\delta$ with probability at least $1 - \varepsilon$. -/
theorem mitigationEstimator_prob_lt_ge_logb {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {k : ℕ}
    {M : ℕ} (hM : 0 < M)
    {E N : Module.End ℂ (Matrix ι ι ℂ)} (hE : IsCPTP E)
    (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
    (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α))
    (hinv : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id)
    (hcost : ∑ β : Fin k, |η β| = (2 : ℝ) ^ nu N)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix)
    {a : ι → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1) 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hM_ge : (2 : ℝ) ^ (2 * nu N + 1) * Real.logb 2 (2 / ε) / δ ^ 2 ≤ (M : ℝ)) :
    1 - ε ≤ (mitigationSampleMeasure M η hS O hO E hE ρ hρ).real
      {ω | |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re| < δ} := by
  have h1 : 1 ≤ 2 / ε := (one_le_div hε).mpr hε2
  have hlog_le : Real.log (2 / ε) ≤ Real.logb 2 (2 / ε) := log_le_logb_two_of_one_le h1
  have hM_ge_nat : (2 : ℝ) ^ (2 * nu N + 1) * Real.log (2 / ε) / δ ^ 2 ≤ (M : ℝ) := by
    refine le_trans ?_ hM_ge
    gcongr
  exact mitigationEstimator_prob_lt_ge hM hE η hS O hO hinv hcost ρ hρ ha hδ hε hM_ge_nat

/-- End-to-end optimal probabilistic error cancellation theorem combining existence of an optimal
CPTP decomposition of $N = E^{-1}$, Lemma 16 unbiasedness, and the $(1 - \varepsilon)$-confidence
bound from `eq:number of copies`. -/
theorem exists_optimal_mitigation_sample_complexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {E N : Module.End ℂ (Matrix ι ι ℂ)} (hE : IsCPTP E) (hinv : ∀ X, N (E X) = X)
    {M : ℕ} (hM : 0 < M) (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix)
    {a : ι → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1) 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hM_ge : (2 : ℝ) ^ (2 * nu N + 1) * Real.log (2 / ε) / δ ^ 2 ≤ (M : ℝ)) :
    ∃ (k : ℕ) (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
      (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (hO : ∀ α, IsCPTP (O α)),
      N = ∑ α : Fin k, (η α : ℂ) • O α ∧
      ∑ β : Fin k, |η β| = (2 : ℝ) ^ nu N ∧
      ∫ ω, mitigationEstimator M η a ω
        ∂mitigationSampleMeasure M η hS O hO E hE ρ hρ =
        (ρ * diagObservable a).trace.re ∧
      1 - ε ≤ (mitigationSampleMeasure M η hS O hO E hE ρ hρ).real
        {ω | |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re| < δ} := by
  obtain ⟨k, η, hS, O, hO, hdecomp, hcost, hunb⟩ :=
    exists_optimal_mitigation_unbiased hE hinv hM ρ hρ a
  have hcomp : (∑ α : Fin k, (η α : ℂ) • O α) ∘ₗ E = LinearMap.id := by
    rw [← hdecomp]
    ext X i j
    exact congrArg (fun Z ↦ Z i j) (hinv X)
  exact ⟨k, η, hS, O, hO, hdecomp, hcost, hunb,
    mitigationEstimator_prob_lt_ge hM hE η hS O hO hcomp hcost ρ hρ ha hδ hε hM_ge⟩

end HoeffdingAndSampleComplexity

/-! ### Noisy-gate decomposition identity (`L1596–1615`) -/

section NoisyGates

/-- **Noisy-gate quasiprobability simulation identity** (`L1605–1608`): if $E \circ N = \mathrm{id}$
and $N = \sum_\alpha \eta_\alpha \mathcal{O}_\alpha$, then every target quantum operation $U$
decomposes as $U = \sum_\alpha \eta_\alpha (E \circ \mathcal{O}_\alpha \circ U)$, where each
operation $\mathcal{O}_\alpha \circ U$ is followed by the unavoidable noise $E$. -/
theorem noisy_gate_decomposition {A ι : Type*} {k : ℕ}
    {E N : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    {η : Fin k → ℝ} {O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hEN : E.comp N = LinearMap.id) (hN : N = ∑ α : Fin k, (η α : ℂ) • O α)
    (U : Matrix A A ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    U = ∑ α : Fin k, (η α : ℂ) • (E.comp ((O α).comp U)) := by
  ext X i j
  have hUX : E (N (U X)) = U X := LinearMap.congr_fun hEN (U X)
  rw [← hUX, hN]
  simp [LinearMap.sum_apply, Matrix.sum_apply]

/-- Optimal noisy-gate decomposition for any invertible CPTP noise channel $E$ on a nonempty
finite-dimensional system: using automatic two-sidedness of the inverse in finite dimensions
(`comp_right_eq_id_of_left_inv`), there exists an optimal CPTP decomposition of $N = E^{-1}$ with
$\sum_\alpha |\eta_\alpha| = 2^{\nu(N)}$ realizing $U = \sum_\alpha \eta_\alpha
(E \circ \mathcal{O}_\alpha \circ U)$ for every target operation $U$ (`L1596–1615`). -/
theorem exists_optimal_noisy_gate_decomposition {ι : Type*} [Fintype ι] [Nonempty ι]
    {E N : Module.End ℂ (Matrix ι ι ℂ)} (hE : IsCPTP E) (hinv : ∀ X, N (E X) = X) :
    ∃ (k : ℕ) (η : Fin k → ℝ) (O : Fin k → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)),
      (∀ α, IsCPTP (O α)) ∧
      N = ∑ α : Fin k, (η α : ℂ) • O α ∧
      ∑ α : Fin k, |η α| = (2 : ℝ) ^ nu N ∧
      ∀ U : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ,
        U = ∑ α : Fin k, (η α : ℂ) • (E.comp ((O α).comp U)) := by
  have hN : IsHPTP N := isHPTP_inverse_of_isCPTP hE hinv
  obtain ⟨k, η, O, hO, hdecomp, hsum⟩ := exists_optimal_quasiprob_decomp hN
  have hright := comp_right_eq_id_of_left_inv hinv
  have hEN : E.comp N = LinearMap.id := by
    ext X i j
    exact congrArg (fun Z ↦ Z i j) (hright X)
  refine ⟨k, η, O, hO, hdecomp,
    hsum.trans (two_rpow_nu_eq_gamma (gamma_pos_of_isHPTP hN)).symm, fun U ↦ ?_⟩
  exact noisy_gate_decomposition hEN hdecomp U

end NoisyGates

/-! ### Non-vacuity witness on a noisy single-qubit depolarizing channel -/

section NonVacuity

/-- Concrete non-vacuity witness on the single-qubit computational basis
$\iota = (\mathrm{Fin}\,1 \to \mathrm{Bool})$: the half-depolarizing channel
$E(X) = \frac{1}{2} X + \frac{1}{2} \mathcal{D}(X)$ is CPTP, its linear inverse
$N(Y) = 2 Y - \mathcal{D}(Y)$ is HPTP but not CPTP, and the pure state $|0\rangle\langle 0|$ with
the Pauli-$Z$ observable $a(s) \in \{-1, 1\} \subseteq [-1, 1]$ jointly satisfies all hypotheses of
optimal error-mitigation unbiasedness and Hoeffding sample complexity. -/
theorem exists_noisy_qubit_error_mitigation_witness :
    ∃ (E N : Module.End ℂ (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
      (hE : IsCPTP E)
      (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (hρ : ρ.IsDensityMatrix)
      (a : (Fin 1 → Bool) → ℝ),
      (∀ X, N (E X) = X) ∧ ¬ IsCPTP N ∧ (∀ s, a s ∈ Set.Icc (-1) 1) ∧
      ∃ (k : ℕ) (η : Fin k → ℝ) (hS : 0 < ∑ β : Fin k, |η β|)
        (O : Fin k → (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ →ₗ[ℂ]
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
        (hO : ∀ α, IsCPTP (O α)) (M : ℕ),
        0 < M ∧
        ∫ ω, mitigationEstimator M η a ω
          ∂mitigationSampleMeasure M η hS O hO E hE ρ hρ =
          (ρ * diagObservable a).trace.re ∧
        (1 : ℝ) / 2 ≤ (mitigationSampleMeasure M η hS O hO E hE ρ hρ).real
          {ω | |mitigationEstimator M η a ω - (ρ * diagObservable a).trace.re| < 1 / 2} := by
  let D : Module.End ℂ (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := completelyDepolarizingChannel
  let E : Module.End ℂ (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :=
    ((1 / 2 : ℝ) : ℂ) • LinearMap.id + ((1 / 2 : ℝ) : ℂ) • D
  let N : Module.End ℂ (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :=
    (2 : ℂ) • LinearMap.id - D
  have hD : IsCPTP D := isCPTP_completelyDepolarizingChannel
  have hE : IsCPTP E := isCPTP_id.convex_add hD (by norm_num) (by norm_num) (by norm_num)
  have hcard_nat : Fintype.card (Fin 1 → Bool) = 2 := by decide
  have hcard : (Fintype.card (Fin 1 → Bool) : ℂ) = 2 := by exact_mod_cast hcard_nat
  have hDD : ∀ X, D (D X) = D X := fun X ↦ by
    simp only [D, completelyDepolarizingChannel_apply, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul, hcard]
    ext i j
    simp
  have hinv : ∀ X, N (E X) = X := fun X ↦ by
    simp only [N, E, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, hDD X]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    norm_num
    ring
  let s₀ : Fin 1 → Bool := fun _ ↦ false
  let s₁ : Fin 1 → Bool := fun _ ↦ true
  have hs₀₁ : s₀ ≠ s₁ := fun h ↦ by simpa [s₀, s₁] using congrFun h 0
  let ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := Matrix.single s₀ s₀ 1
  have hρ_psd : ρ.PosSemidef := by
    have heq : ρ = Matrix.vecMulVec (Pi.single s₀ (1 : ℂ)) (star (Pi.single s₀ (1 : ℂ))) := by
      ext i j
      by_cases hi : i = s₀ <;> by_cases hj : j = s₀
      · subst hi; subst hj; simp [ρ, Matrix.vecMulVec_apply]
      · subst hi; simp [ρ, Matrix.vecMulVec_apply, hj, Ne.symm hj]
      · simp [ρ, Matrix.vecMulVec_apply, hi, Ne.symm hi]
      · simp [ρ, Matrix.vecMulVec_apply, hi, Ne.symm hi]
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hρ : ρ.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hρ_psd, Matrix.trace_single_eq_same s₀ 1⟩
  have hnotCPTP : ¬ IsCPTP N := by
    intro hN_cptp
    have hout : (N ρ).IsDensityMatrix := isDensityMatrix_apply_of_isCPTP hρ hN_cptp
    have hnonneg := diag_re_nonneg_of_isDensityMatrix hout s₁
    have hval : (N ρ s₁ s₁).re = -1 / 2 := by
      simp only [N, D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        completelyDepolarizingChannel_apply, hcard, ρ, Matrix.trace_single_eq_same,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, hs₀₁, false_and, ↓reduceIte,
        Matrix.one_apply_eq, smul_eq_mul]
      norm_num
    linarith
  let a : (Fin 1 → Bool) → ℝ := fun s ↦ if s 0 then -1 else 1
  have ha : ∀ s, a s ∈ Set.Icc (-1) 1 := fun s ↦ by
    by_cases hs : s 0 <;> simp [a, hs]
  let B : ℝ := (2 : ℝ) ^ (2 * nu N + 1) * Real.log (2 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2
  let M : ℕ := Nat.ceil B + 1
  have hM : 0 < M := Nat.succ_pos _
  have hM_ge : B ≤ (M : ℝ) := by
    calc B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      _ ≤ (Nat.ceil B : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      _ = (M : ℝ) := by simp [M]
  obtain ⟨k, η, hS, O, hO, _, _, hunb, hconf⟩ :=
    exists_optimal_mitigation_sample_complexity hE hinv hM ρ hρ ha
      (δ := 1 / 2) (ε := 1 / 2) (by norm_num) (by norm_num) hM_ge
  refine ⟨E, N, hE, ρ, hρ, a, hinv, hnotCPTP, ha, k, η, hS, O, hO, M, hM, hunb, ?_⟩
  linarith

end NonVacuity

end Papers.arxiv_2012_10959
