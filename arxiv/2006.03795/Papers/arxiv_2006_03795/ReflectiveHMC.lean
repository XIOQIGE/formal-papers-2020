module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Naoya Takeishi, "An MCMC
   Method for Uncertainty Set Generation via Operator-Theoretic Metrics", arXiv:2006.03795 (v1),
   https://arxiv.org/abs/2006.03795, DOI: https://doi.org/10.1109/CDC42340.2020.9304222.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_03795.HamiltonianMonteCarlo
public import Papers.arxiv_2006_03795.InfiniteHorizonConvergence

import Mathlib.Topology.Order.IntermediateValue

/-!
# Reflective Hamiltonian Monte Carlo with Spectral Constraints

This module formalizes Section IV.E and Algorithm 1 of Srinivasan and Takeishi (*An MCMC Method for
Uncertainty Set Generation via Operator-Theoretic Metrics*, `arXiv:2006.03795v1`, lines 310–346)
under standard Lean axioms:

1. **Frobenius inner product, normal projection, and specular momentum reflection
   (Algorithm 1, lines 335–336)**:
   `Papers.arxiv_2006_03795.frobInner`, `Papers.arxiv_2006_03795.normalProj`, and
   `Papers.arxiv_2006_03795.reflectMomentum`, proving positive definiteness of the Frobenius inner
   product, involutivity and orthogonality of hyperplane reflection (`reflectMomentum_involutive`,
   `frobInner_reflectMomentum`, `frobInner_reflectMomentum_self`,
   `frobInner_reflectMomentum_normal`), and exact invariance of the Koopman Hamiltonian
   (`koopmanHamiltonian_reflectMomentum`).
2. **Boundary-hit existence via Intermediate Value Theorem**:
   `Papers.arxiv_2006_03795.exists_boundary_hit_upper` and
   `Papers.arxiv_2006_03795.exists_boundary_hit_lower`, guaranteeing a boundary-crossing time
   $\tau \in \mathrm{uIcc}(0, \epsilon)$ whenever a continuous constraint function $f(K + \tau R)$
   exits $[a, b]$.
3. **Reflective step and bounded leapfrog integrator (Algorithm 1, `Step` and `BoundedLeapfrog`)**:
   `Papers.arxiv_2006_03795.reflectiveStep`, `Papers.arxiv_2006_03795.reflectiveDrift`,
   `Papers.arxiv_2006_03795.boundedLeapfrogStep`, and `Papers.arxiv_2006_03795.boundedLeapfrog`,
   together with exact agreement with standard Störmer–Verlet leapfrog in the interior
   (`boundedLeapfrogStep_eq_interior`, `boundedLeapfrogStep_eq_leapfrogStep_of_interior`),
   interval membership upon step completion (`reflectiveStep_mem_Icc`), and time-reversal
   involutivity across a specular boundary bounce (`reflectiveStep_boundary_involutive`).
4. **Spectral radius constraint band (Section IV.E, lines 313 and 315)**:
   `Papers.arxiv_2006_03795.spectralConstraintSet` defining
   $\{K \in \mathbb{R}^{d \times d} \mid \rho(K_0) - \delta \le \rho(K) \le \rho(K_0) + \delta\}$,
   non-emptiness at $K_0$, monotonicity in $\delta$, emptiness for $\delta < 0$, and similarity
   invariance `matrixSpectralRadius_conj`.

## Main declarations

* `Papers.arxiv_2006_03795.frobInner`, `Papers.arxiv_2006_03795.normalProj`,
  `Papers.arxiv_2006_03795.reflectMomentum`,
  `Papers.arxiv_2006_03795.frobInner_self_eq_zero_iff`,
  `Papers.arxiv_2006_03795.reflectMomentum_zero`,
  `Papers.arxiv_2006_03795.reflectMomentum_involutive`,
  `Papers.arxiv_2006_03795.frobInner_reflectMomentum`,
  `Papers.arxiv_2006_03795.frobInner_reflectMomentum_self`,
  `Papers.arxiv_2006_03795.frobInner_reflectMomentum_normal`,
  `Papers.arxiv_2006_03795.koopmanHamiltonian_reflectMomentum`.
* `Papers.arxiv_2006_03795.exists_boundary_hit_upper`,
  `Papers.arxiv_2006_03795.exists_boundary_hit_upper_Icc`,
  `Papers.arxiv_2006_03795.exists_boundary_hit_lower`,
  `Papers.arxiv_2006_03795.exists_boundary_hit_lower_Icc`.
* `Papers.arxiv_2006_03795.reflectiveStep`, `Papers.arxiv_2006_03795.reflectiveDrift`,
  `Papers.arxiv_2006_03795.boundedLeapfrogStep`, `Papers.arxiv_2006_03795.boundedLeapfrog`,
  `Papers.arxiv_2006_03795.boundedLeapfrogStep_eq_interior`,
  `Papers.arxiv_2006_03795.boundedLeapfrogStep_eq_leapfrogStep_of_interior`,
  `Papers.arxiv_2006_03795.reflectiveStep_mem_Icc`,
  `Papers.arxiv_2006_03795.reflectiveStep_boundary_involutive`.
* `Papers.arxiv_2006_03795.spectralConstraintSet`,
  `Papers.arxiv_2006_03795.mem_spectralConstraintSet_self`,
  `Papers.arxiv_2006_03795.spectralConstraintSet_mono`,
  `Papers.arxiv_2006_03795.spectralConstraintSet_eq_empty_of_lt_zero`,
  `Papers.arxiv_2006_03795.matrixSpectralRadius_conj`,
  `Papers.arxiv_2006_03795.mem_spectralConstraintSet_conj`.

## Source correspondence

* `root.tex` (`arXiv:2006.03795v1`, Section IV.E, lines 310–346):
  * Lines 313, 315 ($\rho(K_0) - \epsilon \le \rho(K) \le \rho(K_0) + \epsilon$):
    `spectralConstraintSet`, `mem_spectralConstraintSet_self`, `spectralConstraintSet_mono`,
    `spectralConstraintSet_eq_empty_of_lt_zero`, `matrixSpectralRadius_conj`.
  * Algorithm 1 (`Step`, lines 332–343):
    `frobInner`, `normalProj`, `reflectMomentum`, `exists_boundary_hit_upper`,
    `exists_boundary_hit_lower`, `reflectiveStep`, `reflectiveStep_mem_Icc`,
    `reflectiveStep_boundary_involutive`.
  * Algorithm 1 (`BoundedLeapfrog`, lines 321–331):
    `reflectiveDrift`, `boundedLeapfrogStep`, `boundedLeapfrog`,
    `boundedLeapfrogStep_eq_interior`, `boundedLeapfrogStep_eq_leapfrogStep_of_interior`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the Algorithm 1 (`BoundedLeapfrog`) step-size
preservation and per-step half-momentum kick clarifications (`root.tex` lines 321–343).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2006_03795

section FrobeniusReflection

/-- Frobenius matrix inner product $\langle A, B \rangle_F = \mathrm{Tr}(A^{\mathsf{T}} B)$ on
`m × n` real matrices. -/
def frobInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Definitional unfolding of `Papers.arxiv_2006_03795.frobInner`. -/
theorem frobInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = (Aᵀ * B).trace := rfl

/-- Coordinate sum expansion $\langle A, B \rangle_F = \sum_{i, j} A_{i,j} B_{i,j}$. -/
theorem frobInner_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  rw [frobInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Symmetry of the Frobenius inner product: $\langle A, B \rangle_F = \langle B, A \rangle_F$. -/
theorem frobInner_symm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = frobInner B A := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  simp_rw [mul_comm]

@[simp]
theorem frobInner_zero_left {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobInner 0 B = 0 := by simp [frobInner_def]

@[simp]
theorem frobInner_zero_right {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobInner A 0 = 0 := by simp [frobInner_def]

theorem frobInner_add_left {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner_def, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

theorem frobInner_add_right {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner_def, Matrix.mul_add, Matrix.trace_add]

theorem frobInner_sub_left {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner_def, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem frobInner_sub_right {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner_def, Matrix.mul_sub, Matrix.trace_sub]

@[simp]
theorem frobInner_smul_left {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul]

@[simp]
theorem frobInner_smul_right {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner_def, Matrix.mul_smul, Matrix.trace_smul]

@[simp]
theorem frobInner_neg_left {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner (-A) B = -frobInner A B := by simp [frobInner_def]

@[simp]
theorem frobInner_neg_right {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A (-B) = -frobInner A B := by simp [frobInner_def]

/-- Non-negativity of the squared Frobenius norm $\langle A, A \rangle_F \ge 0$. -/
theorem frobInner_self_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

/-- Positive definiteness of the Frobenius inner product:
$\langle N, N \rangle_F = 0 \iff N = 0$. -/
theorem frobInner_self_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (N : Matrix m n ℝ) :
    frobInner N N = 0 ↔ N = 0 := by
  constructor
  · intro h0
    rw [frobInner_eq_sum, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (N i j))] at h0
    ext i j
    have hi := Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_self_nonneg (N i k)) |>.mp (h0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    exact frobInner_zero_left 0

/-- Agreement of `Papers.arxiv_2006_03795.frobInner` with the Euclidean inner product under
`Papers.arxiv_2006_03795.matEuclideanEquiv`. -/
theorem frobInner_eq_inner_matEuclideanEquiv (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = inner ℝ (matEuclideanEquiv d A) (matEuclideanEquiv d B) :=
  (inner_matEuclideanEquiv_eq_trace d A B).symm

/-- Orthogonal projection $R_\perp = \frac{\langle R, N \rangle}{\langle N, N \rangle} N$ of a
momentum matrix `R` onto the normal direction `N` (line 335 of Algorithm 1). -/
noncomputable def normalProj {m n : Type*} [Fintype m] [Fintype n]
    (N R : Matrix m n ℝ) : Matrix m n ℝ :=
  (frobInner R N / frobInner N N) • N

/-- Definitional unfolding of `Papers.arxiv_2006_03795.normalProj`. -/
theorem normalProj_def {m n : Type*} [Fintype m] [Fintype n] (N R : Matrix m n ℝ) :
    normalProj N R = (frobInner R N / frobInner N N) • N := rfl

@[simp]
theorem normalProj_zero_left {m n : Type*} [Fintype m] [Fintype n] (R : Matrix m n ℝ) :
    normalProj 0 R = 0 := by simp [normalProj_def]

@[simp]
theorem normalProj_zero_right {m n : Type*} [Fintype m] [Fintype n] (N : Matrix m n ℝ) :
    normalProj N 0 = 0 := by simp [normalProj_def]

theorem normalProj_sub_right {m n : Type*} [Fintype m] [Fintype n] (N R₁ R₂ : Matrix m n ℝ) :
    normalProj N (R₁ - R₂) = normalProj N R₁ - normalProj N R₂ := by
  simp only [normalProj_def, frobInner_sub_left, sub_div, sub_smul]

@[simp]
theorem normalProj_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (N : Matrix m n ℝ) (c : ℝ) (R : Matrix m n ℝ) :
    normalProj N (c • R) = c • normalProj N R := by
  simp only [normalProj_def, frobInner_smul_left, mul_div_assoc, smul_smul]

@[simp]
theorem normalProj_neg_right {m n : Type*} [Fintype m] [Fintype n] (N R : Matrix m n ℝ) :
    normalProj N (-R) = -normalProj N R := by
  simp only [normalProj_def, frobInner_neg_left, neg_div, neg_smul]

@[simp]
theorem normalProj_self {m n : Type*} [Fintype m] [Fintype n] (N : Matrix m n ℝ) :
    normalProj N N = N := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hnn : frobInner N N ≠ 0 := mt (frobInner_self_eq_zero_iff N).mp hN
    simp [normalProj_def, div_self hnn]

theorem frobInner_normalProj_self {m n : Type*} [Fintype m] [Fintype n] (N R : Matrix m n ℝ) :
    frobInner (normalProj N R) N = frobInner R N := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hnn : frobInner N N ≠ 0 := mt (frobInner_self_eq_zero_iff N).mp hN
    rw [normalProj_def, frobInner_smul_left, div_mul_cancel₀ _ hnn]

@[simp]
theorem normalProj_normalProj {m n : Type*} [Fintype m] [Fintype n] (N R : Matrix m n ℝ) :
    normalProj N (normalProj N R) = normalProj N R := by
  conv_lhs => rw [normalProj_def]
  rw [frobInner_normalProj_self, normalProj_def]

/-- Specular momentum reflection $R' = R - 2 R_\perp$ across the hyperplane orthogonal to `N`
(line 336 of Algorithm 1). -/
noncomputable def reflectMomentum {m n : Type*} [Fintype m] [Fintype n]
    (N R : Matrix m n ℝ) : Matrix m n ℝ :=
  R - (2 : ℝ) • normalProj N R

/-- Definitional unfolding of `Papers.arxiv_2006_03795.reflectMomentum`. -/
theorem reflectMomentum_def {m n : Type*} [Fintype m] [Fintype n] (N R : Matrix m n ℝ) :
    reflectMomentum N R = R - (2 : ℝ) • normalProj N R := rfl

/-- Reflecting across the zero normal leaves the momentum matrix unchanged. -/
@[simp]
theorem reflectMomentum_zero {m n : Type*} [Fintype m] [Fintype n] (R : Matrix m n ℝ) :
    reflectMomentum 0 R = R := by
  simp [reflectMomentum_def]

@[simp]
theorem reflectMomentum_neg_right {m n : Type*} [Fintype m] [Fintype n] (N R : Matrix m n ℝ) :
    reflectMomentum N (-R) = -reflectMomentum N R := by
  simp only [reflectMomentum_def, normalProj_neg_right, smul_neg, sub_neg_eq_add]
  abel

/-- Hyperplane momentum reflection is an involution: reflecting twice across `N` recovers `R`. -/
@[simp]
theorem reflectMomentum_involutive {m n : Type*} [Fintype m] [Fintype n] (N R : Matrix m n ℝ) :
    reflectMomentum N (reflectMomentum N R) = R := by
  rw [reflectMomentum_def, reflectMomentum_def, normalProj_sub_right, normalProj_smul_right,
    normalProj_normalProj]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Hyperplane reflection is an orthogonal transformation for the Frobenius inner product. -/
theorem frobInner_reflectMomentum {m n : Type*} [Fintype m] [Fintype n]
    (N R₁ R₂ : Matrix m n ℝ) :
    frobInner (reflectMomentum N R₁) (reflectMomentum N R₂) = frobInner R₁ R₂ := by
  rw [reflectMomentum_def, reflectMomentum_def, frobInner_sub_left, frobInner_sub_right,
    frobInner_sub_right, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
    frobInner_smul_left]
  have h1 : frobInner R₁ (normalProj N R₂) =
      (frobInner R₂ N / frobInner N N) * frobInner R₁ N := by
    rw [normalProj_def, frobInner_smul_right]
  have h2 : frobInner (normalProj N R₁) R₂ =
      (frobInner R₁ N / frobInner N N) * frobInner N R₂ := by
    rw [normalProj_def, frobInner_smul_left]
  have h3 : frobInner (normalProj N R₁) (normalProj N R₂) =
      (frobInner R₁ N / frobInner N N) * frobInner R₂ N := by
    rw [normalProj_def, frobInner_smul_left, frobInner_symm N (normalProj N R₂),
      frobInner_normalProj_self]
  rw [h1, h2, h3, frobInner_symm N R₂]
  ring

/-- Hyperplane reflection preserves the Frobenius norm squared $\langle R, R \rangle_F$. -/
@[simp]
theorem frobInner_reflectMomentum_self {m n : Type*} [Fintype m] [Fintype n]
    (N R : Matrix m n ℝ) :
    frobInner (reflectMomentum N R) (reflectMomentum N R) = frobInner R R :=
  frobInner_reflectMomentum N R R

/-- Hyperplane reflection negates the normal component
$\langle R', N \rangle_F = -\langle R, N \rangle_F$. -/
theorem frobInner_reflectMomentum_normal {m n : Type*} [Fintype m] [Fintype n]
    (N R : Matrix m n ℝ) :
    frobInner (reflectMomentum N R) N = -frobInner R N := by
  rw [reflectMomentum_def, frobInner_sub_left, frobInner_smul_left, frobInner_normalProj_self]
  ring

/-- Specular momentum reflection at a boundary preserves the Koopman Hamiltonian
$H(K, R') = H(K, R)$ (Eqs. (8)–(9) and Section IV.E, line 312). -/
theorem koopmanHamiltonian_reflectMomentum {d : ℕ} (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ K N R : Matrix (Fin d) (Fin d) ℝ) :
    koopmanHamiltonian p_D k K₀ K (reflectMomentum N R) =
      koopmanHamiltonian p_D k K₀ K R := by
  rw [koopmanHamiltonian_def, koopmanHamiltonian_def]
  change koopmanPotential p_D k K₀ K +
      (1 / 2 : ℝ) * frobInner (reflectMomentum N R) (reflectMomentum N R) =
    koopmanPotential p_D k K₀ K + (1 / 2 : ℝ) * frobInner R R
  rw [frobInner_reflectMomentum_self]

end FrobeniusReflection

section BoundaryHitIVT

/-- Upper boundary-hit existence via the Intermediate Value Theorem: if `f` is continuous,
`f K ≤ b`, and `b < f (K + ε • R)`, then `f (K + τ • R) = b` for some `τ ∈ Set.uIcc 0 ε`. -/
theorem exists_boundary_hit_upper {d : ℕ}
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf : Continuous f)
    {K R : Matrix (Fin d) (Fin d) ℝ} {ε b : ℝ}
    (hK : f K ≤ b) (hstep : b < f (K + ε • R)) :
    ∃ τ ∈ Set.uIcc (0 : ℝ) ε, f (K + τ • R) = b := by
  let g : ℝ → ℝ := fun τ ↦ f (K + τ • R)
  have hg : Continuous g := hf.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : g 0 = f K := by simp [g]
  have hb : b ∈ Set.uIcc (g 0) (g ε) :=
    Set.Icc_subset_uIcc ⟨hg0.symm ▸ hK, hstep.le⟩
  exact intermediate_value_uIcc hg.continuousOn hb

/-- Specialization of `Papers.arxiv_2006_03795.exists_boundary_hit_upper` to `Set.Icc 0 ε`
when `0 ≤ ε`. -/
theorem exists_boundary_hit_upper_Icc {d : ℕ}
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf : Continuous f)
    {K R : Matrix (Fin d) (Fin d) ℝ} {ε b : ℝ} (hε : 0 ≤ ε)
    (hK : f K ≤ b) (hstep : b < f (K + ε • R)) :
    ∃ τ ∈ Set.Icc (0 : ℝ) ε, f (K + τ • R) = b := by
  simpa [Set.uIcc_of_le hε] using exists_boundary_hit_upper hf hK hstep

/-- Lower boundary-hit existence via the Intermediate Value Theorem: if `f` is continuous,
`a ≤ f K`, and `f (K + ε • R) < a`, then `f (K + τ • R) = a` for some `τ ∈ Set.uIcc 0 ε`. -/
theorem exists_boundary_hit_lower {d : ℕ}
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf : Continuous f)
    {K R : Matrix (Fin d) (Fin d) ℝ} {ε a : ℝ}
    (hK : a ≤ f K) (hstep : f (K + ε • R) < a) :
    ∃ τ ∈ Set.uIcc (0 : ℝ) ε, f (K + τ • R) = a := by
  let g : ℝ → ℝ := fun τ ↦ f (K + τ • R)
  have hg : Continuous g := hf.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : g 0 = f K := by simp [g]
  have ha : a ∈ Set.uIcc (g 0) (g ε) :=
    Set.Icc_subset_uIcc' ⟨hstep.le, hg0.symm ▸ hK⟩
  exact intermediate_value_uIcc hg.continuousOn ha

/-- Specialization of `Papers.arxiv_2006_03795.exists_boundary_hit_lower` to `Set.Icc 0 ε`
when `0 ≤ ε`. -/
theorem exists_boundary_hit_lower_Icc {d : ℕ}
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf : Continuous f)
    {K R : Matrix (Fin d) (Fin d) ℝ} {ε a : ℝ} (hε : 0 ≤ ε)
    (hK : a ≤ f K) (hstep : f (K + ε • R) < a) :
    ∃ τ ∈ Set.Icc (0 : ℝ) ε, f (K + τ • R) = a := by
  simpa [Set.uIcc_of_le hε] using exists_boundary_hit_lower hf hK hstep

end BoundaryHitIVT

section ReflectiveLeapfrog

/-- Single reflective step `Step(K, R, ε, f, a, b)` from Algorithm 1 (lines 332–343), given
constraint function `f`, normal field `gradF`, bounds `a ≤ b`, and boundary hit time `τ`:
- if `f (K + ε • R) > b` or `f (K + ε • R) < a`, advances to `K' = K + τ • R`, reflects the
  momentum across `gradF K'`, and returns remaining step `ε - τ`;
- otherwise (`a ≤ f (K + ε • R) ≤ b`), takes the full step `(K + ε • R, R, 0)`. -/
noncomputable def reflectiveStep {d : ℕ}
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a b τ : ℝ)
    (state : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × ℝ) :
    Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × ℝ :=
  let K := state.1
  let R := state.2.1
  let ε := state.2.2
  if b < f (K + ε • R) then
    let K' := K + τ • R
    (K', reflectMomentum (gradF K') R, ε - τ)
  else if f (K + ε • R) < a then
    let K' := K + τ • R
    (K', reflectMomentum (gradF K') R, ε - τ)
  else
    (K + ε • R, R, 0)

/-- Definitional unfolding of `Papers.arxiv_2006_03795.reflectiveStep`. -/
theorem reflectiveStep_def {d : ℕ}
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a b τ : ℝ) (K R : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    reflectiveStep f gradF a b τ (K, R, ε) =
      if b < f (K + ε • R) then
        (K + τ • R, reflectMomentum (gradF (K + τ • R)) R, ε - τ)
      else if f (K + ε • R) < a then
        (K + τ • R, reflectMomentum (gradF (K + τ • R)) R, ε - τ)
      else
        (K + ε • R, R, 0) := rfl

/-- Interior evaluation of `Papers.arxiv_2006_03795.reflectiveStep` when
`a ≤ f (K + ε • R) ≤ b`. -/
theorem reflectiveStep_of_mem_Icc {d : ℕ}
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    {a b τ ε : ℝ} {K R : Matrix (Fin d) (Fin d) ℝ}
    (ha : a ≤ f (K + ε • R)) (hb : f (K + ε • R) ≤ b) :
    reflectiveStep f gradF a b τ (K, R, ε) = (K + ε • R, R, 0) := by
  rw [reflectiveStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hb),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ha)]

/-- Upper-boundary reflection evaluation of `Papers.arxiv_2006_03795.reflectiveStep` when
`b < f (K + ε • R)`. -/
theorem reflectiveStep_of_gt_upper {d : ℕ}
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    {a b τ ε : ℝ} {K R : Matrix (Fin d) (Fin d) ℝ}
    (hb : b < f (K + ε • R)) :
    reflectiveStep f gradF a b τ (K, R, ε) =
      (K + τ • R, reflectMomentum (gradF (K + τ • R)) R, ε - τ) := by
  rw [reflectiveStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hb h]

/-- Lower-boundary reflection evaluation of `Papers.arxiv_2006_03795.reflectiveStep` when
`a ≤ b` and `f (K + ε • R) < a`. -/
theorem reflectiveStep_of_lt_lower {d : ℕ}
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    {a b τ ε : ℝ} {K R : Matrix (Fin d) (Fin d) ℝ}
    (hab : a ≤ b) (ha : f (K + ε • R) < a) :
    reflectiveStep f gradF a b τ (K, R, ε) =
      (K + τ • R, reflectMomentum (gradF (K + τ • R)) R, ε - τ) := by
  rw [reflectiveStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (ha.le.trans hab)),
    ite_eq_left_iff.mpr fun h ↦ absurd ha h]

/-- Whenever `reflectiveStep` completes with remaining step `0` (given boundary-hit consistency
`f (K + τ • R) = b` on upper crossings and `f (K + τ • R) = a` on lower crossings), the output
position lies in `{K' | a ≤ f K' ∧ f K' ≤ b}`. -/
theorem reflectiveStep_mem_Icc {d : ℕ}
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {a b τ ε : ℝ} {K R : Matrix (Fin d) (Fin d) ℝ}
    (h_upper : b < f (K + ε • R) → f (K + τ • R) = b)
    (h_lower : f (K + ε • R) < a → f (K + τ • R) = a)
    (h_rem : (reflectiveStep f gradF a b τ (K, R, ε)).2.2 = 0) :
    (reflectiveStep f gradF a b τ (K, R, ε)).1 ∈ {K' | a ≤ f K' ∧ f K' ≤ b} := by
  rw [reflectiveStep_def] at h_rem ⊢
  split_ifs at h_rem ⊢ with hhi hlo
  · have hτ : τ = ε := (sub_eq_zero.mp h_rem).symm
    have hfb := h_upper hhi
    rw [hτ] at hfb
    exact absurd hfb hhi.ne'
  · have hτ : τ = ε := (sub_eq_zero.mp h_rem).symm
    have hfa := h_lower hlo
    rw [hτ] at hfa
    exact absurd hfa hlo.ne
  · exact ⟨not_lt.mp hlo, not_lt.mp hhi⟩

/-- Exact time-reversal involution across a single specular boundary bounce at `K_* = K + τ • R`:
negating the post-bounce momentum `R_* = reflectMomentum (gradF K_*) R`, reflecting across
`gradF K_*`, and drifting backward by `τ` recovers `(K, -R)`. -/
theorem boundaryBounce_time_reversal {d : ℕ}
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (K R : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    let K_star := K + τ • R
    let R_star := reflectMomentum (gradF K_star) R
    let R_rev := reflectMomentum (gradF K_star) (-R_star)
    (K_star + τ • R_rev, R_rev) = (K, -R) := by
  dsimp only
  have hR : reflectMomentum (gradF (K + τ • R)) (-reflectMomentum (gradF (K + τ • R)) R) = -R := by
    rw [reflectMomentum_neg_right, reflectMomentum_involutive]
  rw [hR]
  refine Prod.ext ?_ rfl
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Full two-stage `reflectiveStep` time-reversal involution across a single upper-boundary bounce:
advancing from `(K, R)` to hit the boundary at `K_* = K + τ • R` with reflected momentum `R_*` and
finishing the interior segment `ε - τ` to `(K', R')`, then reversing momentum to `(K', -R')` and
integrating for `ε` with hit time `ε - τ`, recovers `(K, -R)`. -/
theorem reflectiveStep_boundary_involutive {d : ℕ}
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    {a b τ ε : ℝ} {K R : Matrix (Fin d) (Fin d) ℝ}
    (h_orig : a ≤ f K ∧ f K ≤ b)
    (h_fwd_out : b < f (K + ε • R))
    (h_fwd_in :
      let K_star := K + τ • R
      let R_star := reflectMomentum (gradF K_star) R
      a ≤ f (K_star + (ε - τ) • R_star) ∧ f (K_star + (ε - τ) • R_star) ≤ b)
    (h_rev_out :
      let K_star := K + τ • R
      let R_star := reflectMomentum (gradF K_star) R
      let K' := K_star + (ε - τ) • R_star
      b < f (K' + ε • (-R_star))) :
    let s₁ := reflectiveStep f gradF a b τ (K, R, ε)
    let s₂ := reflectiveStep f gradF a b 0 (s₁.1, s₁.2.1, s₁.2.2)
    let r₁ := reflectiveStep f gradF a b (ε - τ) (s₂.1, -s₂.2.1, ε)
    let r₂ := reflectiveStep f gradF a b 0 (r₁.1, r₁.2.1, r₁.2.2)
    (r₂.1, r₂.2.1) = (K, -R) := by
  dsimp only at h_fwd_in h_rev_out ⊢
  have hs₁ := reflectiveStep_of_gt_upper f gradF (a := a) (τ := τ) h_fwd_out
  rw [hs₁]; dsimp only
  have hs₂ := reflectiveStep_of_mem_Icc f gradF (τ := 0) h_fwd_in.1 h_fwd_in.2
  rw [hs₂]; dsimp only
  have hr₁ := reflectiveStep_of_gt_upper f gradF (a := a) (τ := ε - τ) h_rev_out
  rw [hr₁]; dsimp only
  have hK_back :
      ((K + τ • R) + (ε - τ) • reflectMomentum (gradF (K + τ • R)) R) +
        (ε - τ) • (-reflectMomentum (gradF (K + τ • R)) R) = K + τ • R := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hR_back :
      reflectMomentum (gradF (K + τ • R)) (-reflectMomentum (gradF (K + τ • R)) R) = -R := by
    rw [reflectMomentum_neg_right, reflectMomentum_involutive]
  have hrem_back : ε - (ε - τ) = τ := by ring
  rw [hK_back, hR_back, hrem_back]
  have hK_orig : (K + τ • R) + τ • (-R) = K := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have h_in_orig : a ≤ f ((K + τ • R) + τ • (-R)) ∧ f ((K + τ • R) + τ • (-R)) ≤ b := by
    rw [hK_orig]; exact h_orig
  rw [reflectiveStep_of_mem_Icc f gradF h_in_orig.1 h_in_orig.2]; dsimp only
  exact Prod.ext hK_orig rfl

/-- Iterative position-reflection drift advancing `(K, R)` over time step `ε` with up to
`maxBounces` boundary reflections via `reflectiveStep` (the inner `while` loop of Algorithm 1,
lines 324–327). -/
noncomputable def reflectiveDrift {d : ℕ}
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hitTime : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    (a b ε : ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ
  | 0, (K, R) =>
      let s := reflectiveStep f gradF a b (hitTime K R ε) (K, R, ε)
      (s.1, s.2.1)
  | n + 1, (K, R) =>
      let s := reflectiveStep f gradF a b (hitTime K R ε) (K, R, ε)
      if s.2.2 = 0 then (s.1, s.2.1)
      else reflectiveDrift f gradF hitTime a b s.2.2 n (s.1, s.2.1)

/-- When `a ≤ f (K + ε • R) ≤ b`, `reflectiveDrift` takes the direct interior drift `(K + ε • R, R)`
without any boundary reflections. -/
theorem reflectiveDrift_of_mem_Icc {d : ℕ}
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hitTime : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    {a b ε : ℝ} (maxBounces : ℕ) {K R : Matrix (Fin d) (Fin d) ℝ}
    (ha : a ≤ f (K + ε • R)) (hb : f (K + ε • R) ≤ b) :
    reflectiveDrift f gradF hitTime a b ε maxBounces (K, R) = (K + ε • R, R) := by
  cases maxBounces <;> simp [reflectiveDrift, reflectiveStep_of_mem_Icc f gradF ha hb]

/-- Single bounded leapfrog step (half-momentum kick, reflective position drift, half-momentum
kick) with step size `ε`, potential gradient `gradU`, constraint `f` on `[a, b]`, normal field
`gradF`, hit-time rule `hitTime`, and bounce budget `maxBounces`. -/
noncomputable def boundedLeapfrogStep {d : ℕ}
    (gradU : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hitTime : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    (a b ε : ℝ) (maxBounces : ℕ)
    (z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ :=
  let R_half := z.2 - (1 / 2 * ε) • gradU z.1
  let drifted := reflectiveDrift f gradF hitTime a b ε maxBounces (z.1, R_half)
  (drifted.1, drifted.2 - (1 / 2 * ε) • gradU drifted.1)

/-- $L$-iteration bounded leapfrog integrator `BoundedLeapfrog` from Algorithm 1 (lines 321–331),
iterating `boundedLeapfrogStep` `L` times with half-momentum kicks `R ↦ R - (1 / 2 * ε) • gradU K`
before and after each position-reflection step. -/
noncomputable def boundedLeapfrog {d : ℕ}
    (gradU : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hitTime : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    (a b ε : ℝ) (maxBounces L : ℕ)
    (z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ :=
  (boundedLeapfrogStep gradU f gradF hitTime a b ε maxBounces)^[L] z

@[simp]
theorem boundedLeapfrog_zero {d : ℕ}
    (gradU : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hitTime : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    (a b ε : ℝ) (maxBounces : ℕ)
    (z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :
    boundedLeapfrog gradU f gradF hitTime a b ε maxBounces 0 z = z := rfl

@[simp]
theorem boundedLeapfrog_one {d : ℕ}
    (gradU : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hitTime : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    (a b ε : ℝ) (maxBounces : ℕ)
    (z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :
    boundedLeapfrog gradU f gradF hitTime a b ε maxBounces 1 z =
      boundedLeapfrogStep gradU f gradF hitTime a b ε maxBounces z := rfl

/-- When `a ≤ f (K + ε • (R - (1 / 2 * ε) • gradU K)) ≤ b` and no reflections occur,
`boundedLeapfrogStep` reduces to the standard Störmer–Verlet kick–drift–kick update. -/
theorem boundedLeapfrogStep_eq_interior {d : ℕ}
    (gradU : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hitTime : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    {a b ε : ℝ} (maxBounces : ℕ) {K R : Matrix (Fin d) (Fin d) ℝ}
    (ha : a ≤ f (K + ε • (R - (1 / 2 * ε) • gradU K)))
    (hb : f (K + ε • (R - (1 / 2 * ε) • gradU K)) ≤ b) :
    boundedLeapfrogStep gradU f gradF hitTime a b ε maxBounces (K, R) =
      (K + ε • (R - (1 / 2 * ε) • gradU K),
       (R - (1 / 2 * ε) • gradU K) -
         (1 / 2 * ε) • gradU (K + ε • (R - (1 / 2 * ε) • gradU K))) := by
  dsimp only [boundedLeapfrogStep]
  rw [reflectiveDrift_of_mem_Icc f gradF hitTime maxBounces ha hb]

/-- Under `Papers.arxiv_2006_03795.matEuclideanEquiv`, an interior step of `boundedLeapfrogStep`
coincides with `ProbabilityTheory.leapfrogStep` with identity mass matrix `M = 1`. -/
theorem boundedLeapfrogStep_eq_leapfrogStep_of_interior {d : ℕ}
    (gradU : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gradF : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hitTime : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    {a b ε : ℝ} (maxBounces : ℕ) {K R : Matrix (Fin d) (Fin d) ℝ}
    (ha : a ≤ f (K + ε • (R - (1 / 2 * ε) • gradU K)))
    (hb : f (K + ε • (R - (1 / 2 * ε) • gradU K)) ≤ b) :
    Prod.map (matEuclideanEquiv d) (matEuclideanEquiv d)
        (boundedLeapfrogStep gradU f gradF hitTime a b ε maxBounces (K, R)) =
      ProbabilityTheory.leapfrogStep (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
        (fun x ↦ matEuclideanEquiv d (gradU ((matEuclideanEquiv d).symm x))) ε
        (matEuclideanEquiv d K, matEuclideanEquiv d R) := by
  rw [boundedLeapfrogStep_eq_interior gradU f gradF hitTime maxBounces ha hb]
  have heps : (2 : ℝ)⁻¹ * ε = ε / 2 := by ring
  ext <;> simp [ProbabilityTheory.leapfrogStep_fst, ProbabilityTheory.leapfrogStep_snd, heps]

end ReflectiveLeapfrog

section SpectralConstraint

/-- Spectral radius constraint band
$\{K \in \mathbb{R}^{d \times d} \mid \rho(K_0) - \delta \le \rho(K) \le \rho(K_0) + \delta\}$
encoding structural stability perturbations around a nominal Koopman operator `K₀`
(Section IV.E, lines 313 and 315). -/
noncomputable def spectralConstraintSet {d : ℕ} (K₀ : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {K | matrixSpectralRadius K₀ - δ ≤ matrixSpectralRadius K ∧
       matrixSpectralRadius K ≤ matrixSpectralRadius K₀ + δ}

/-- Definitional unfolding of `Papers.arxiv_2006_03795.spectralConstraintSet`. -/
theorem spectralConstraintSet_def {d : ℕ} (K₀ : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    spectralConstraintSet K₀ δ =
      {K | matrixSpectralRadius K₀ - δ ≤ matrixSpectralRadius K ∧
           matrixSpectralRadius K ≤ matrixSpectralRadius K₀ + δ} := rfl

/-- Membership characterization for `Papers.arxiv_2006_03795.spectralConstraintSet`. -/
@[simp]
theorem mem_spectralConstraintSet_iff {d : ℕ}
    (K₀ K : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    K ∈ spectralConstraintSet K₀ δ ↔
      matrixSpectralRadius K₀ - δ ≤ matrixSpectralRadius K ∧
        matrixSpectralRadius K ≤ matrixSpectralRadius K₀ + δ := Iff.rfl

/-- Absolute deviation characterization $|\rho(K) - \rho(K_0)| \le \delta$ for
`Papers.arxiv_2006_03795.spectralConstraintSet`. -/
theorem mem_spectralConstraintSet_iff_abs {d : ℕ}
    (K₀ K : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    K ∈ spectralConstraintSet K₀ δ ↔
      |matrixSpectralRadius K - matrixSpectralRadius K₀| ≤ δ := by
  rw [mem_spectralConstraintSet_iff, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- The nominal Koopman matrix `K₀` lies in `spectralConstraintSet K₀ δ` for any `0 ≤ δ`. -/
theorem mem_spectralConstraintSet_self {d : ℕ}
    (K₀ : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    K₀ ∈ spectralConstraintSet K₀ δ := by
  rw [mem_spectralConstraintSet_iff]; constructor <;> linarith

/-- Monotonicity of `spectralConstraintSet K₀ δ` with respect to the tolerance `δ`. -/
theorem spectralConstraintSet_mono {d : ℕ}
    (K₀ : Matrix (Fin d) (Fin d) ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    spectralConstraintSet K₀ δ₁ ⊆ spectralConstraintSet K₀ δ₂ := by
  intro K hK; rw [mem_spectralConstraintSet_iff] at hK ⊢; constructor <;> linarith

/-- For any negative tolerance `δ < 0`, `spectralConstraintSet K₀ δ` is empty. -/
theorem spectralConstraintSet_eq_empty_of_lt_zero {d : ℕ}
    (K₀ : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ} (hδ : δ < 0) :
    spectralConstraintSet K₀ δ = ∅ := by
  ext K; simp only [mem_spectralConstraintSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro h1 h2; linarith

private lemma matrixSpectralRadius_conj_le {d : ℕ}
    (P : (Matrix (Fin d) (Fin d) ℝ)ˣ) (K : Matrix (Fin d) (Fin d) ℝ) :
    matrixSpectralRadius ((P : Matrix (Fin d) (Fin d) ℝ) * K * (P⁻¹ : Matrix (Fin d) (Fin d) ℝ)) ≤
      matrixSpectralRadius K := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r : ℝ := matrixSpectralRadius K + ε
  have hr : matrixSpectralRadius K < r := lt_add_of_pos_right _ hε
  have hr_pos : 0 < r := (matrixSpectralRadius_nonneg K).trans_lt hr
  obtain ⟨C, hC_pos, hC⟩ := exists_frobeniusNorm_pow_le K hr
  let P0 : Matrix (Fin d) (Fin d) ℝ := (P : Matrix (Fin d) (Fin d) ℝ)
  let P1 : Matrix (Fin d) (Fin d) ℝ := ((P⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ) :
    Matrix (Fin d) (Fin d) ℝ)
  have hP1 : P1 = (P : Matrix (Fin d) (Fin d) ℝ)⁻¹ :=
    (Matrix.inv_eq_right_inv P.mul_inv).symm
  let M : ℝ := ‖P0‖ * C * ‖P1‖ + 1
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ ‖P0‖ * C * ‖P1‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg _) hC_pos.le) (norm_nonneg _)
    dsimp [M]; linarith
  have hbound : ∀ᶠ t : ℕ in atTop,
      ‖(P0 * K * P1) ^ t‖ ^ (1 / (t : ℝ)) ≤ M ^ (1 / (t : ℝ)) * r := by
    filter_upwards [eventually_gt_atTop 0] with t ht0
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht0
    have hconj_pow : (P0 * K * P1) ^ t = P0 * K ^ t * P1 := Units.conj_pow P K t
    have hnorm : ‖(P0 * K * P1) ^ t‖ ≤ M * r ^ t := by
      calc
        ‖(P0 * K * P1) ^ t‖ = ‖P0 * K ^ t * P1‖ := by rw [hconj_pow]
        _ ≤ ‖P0 * K ^ t‖ * ‖P1‖ := norm_mul_le _ _
        _ ≤ (‖P0‖ * ‖K ^ t‖) * ‖P1‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (‖P0‖ * (C * r ^ t)) * ‖P1‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)) (norm_nonneg _)
        _ = (‖P0‖ * C * ‖P1‖) * r ^ t := by ring
        _ ≤ M * r ^ t :=
          mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (pow_nonneg hr_pos.le t)
    have hrpow : ‖(P0 * K * P1) ^ t‖ ^ (1 / (t : ℝ)) ≤ (M * r ^ t) ^ (1 / (t : ℝ)) :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm (one_div_nonneg.mpr ht_pos.le)
    rw [Real.mul_rpow hM_pos.le (pow_nonneg hr_pos.le t), ← Real.rpow_natCast r t,
      ← Real.rpow_mul hr_pos.le, mul_one_div_cancel ht_pos.ne', Real.rpow_one] at hrpow
    exact hrpow
  have hlim_rhs : Tendsto (fun t : ℕ ↦ M ^ (1 / (t : ℝ)) * r) atTop (nhds r) := by
    have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun t : ℕ ↦ M ^ (1 / (t : ℝ))) atTop (nhds (M ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hM_pos.ne').tendsto.comp h1
    rw [Real.rpow_zero] at h2
    simpa using h2.mul_const r
  have hlim_lhs := tendsto_frobeniusNorm_pow_one_div (P0 * K * P1)
  rw [hP1] at hlim_lhs hbound
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hbound

/-- Similarity invariance of the real matrix spectral radius:
$\rho(P K P^{-1}) = \rho(K)$ for any invertible matrix $P \in \mathrm{GL}_d(\mathbb{R})$. -/
theorem matrixSpectralRadius_conj {d : ℕ}
    (P : (Matrix (Fin d) (Fin d) ℝ)ˣ) (K : Matrix (Fin d) (Fin d) ℝ) :
    matrixSpectralRadius ((P : Matrix (Fin d) (Fin d) ℝ) * K * (P⁻¹ : Matrix (Fin d) (Fin d) ℝ)) =
      matrixSpectralRadius K := by
  refine le_antisymm (matrixSpectralRadius_conj_le P K) ?_
  have h := matrixSpectralRadius_conj_le P⁻¹
    ((P : Matrix (Fin d) (Fin d) ℝ) * K * (P⁻¹ : Matrix (Fin d) (Fin d) ℝ))
  have hPinv : ((P⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ) : Matrix (Fin d) (Fin d) ℝ) =
      (P : Matrix (Fin d) (Fin d) ℝ)⁻¹ :=
    (Matrix.inv_eq_right_inv P.mul_inv).symm
  rw [hPinv] at h
  have hsimp :
      (P : Matrix (Fin d) (Fin d) ℝ)⁻¹ *
        ((P : Matrix (Fin d) (Fin d) ℝ) * K * (P : Matrix (Fin d) (Fin d) ℝ)⁻¹) *
        ((P : Matrix (Fin d) (Fin d) ℝ)⁻¹)⁻¹ = K := by
    simp [Matrix.mul_assoc]
  rwa [hsimp] at h

/-- Similarity invariance of `Papers.arxiv_2006_03795.spectralConstraintSet`:
$P K P^{-1}$ satisfies the spectral radius constraint band if and only if $K$ does. -/
theorem mem_spectralConstraintSet_conj {d : ℕ}
    (P : (Matrix (Fin d) (Fin d) ℝ)ˣ) (K₀ K : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    (P : Matrix (Fin d) (Fin d) ℝ) * K * (P⁻¹ : Matrix (Fin d) (Fin d) ℝ) ∈
      spectralConstraintSet K₀ δ ↔ K ∈ spectralConstraintSet K₀ δ := by
  simp only [mem_spectralConstraintSet_iff, matrixSpectralRadius_conj]

end SpectralConstraint

end Papers.arxiv_2006_03795
