module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Caudrelier, Matteo Stoppato, Benoît
   Vicedo, "On the Zakharov–Mikhailov action: 4d Chern–Simons origin and covariant
   Poisson algebra of the Lax connection", arXiv:2012.04431, https://arxiv.org/abs/2012.04431,
   DOI: https://doi.org/10.1007/s11005-021-01425-x. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04431.LaxResidues

/-!
# Zero-Curvature Decomposition and Hamiltonian Residue Formula for Zakharov–Mikhailov Systems

This module establishes the algebraic zero-curvature partial-fraction decomposition, its residue
equivalence with the Zakharov–Mikhailov defect equations, the covariant Hamiltonian density
$h_{\mathrm{ZM}}$, and its iterated complex residue representation for $GL_N(\mathbb{C})$
systems under standard Lean axioms.

## Main declarations

- **Algebraic zero-curvature decomposition & residue equivalence**:
  `Papers.«arxiv-2012.04431».zmResU`, `Papers.«arxiv-2012.04431».zmResV`,
  `Papers.«arxiv-2012.04431».spectralZeroCurvature`,
  `Papers.«arxiv-2012.04431».spectralZeroCurvature_partial_fraction`,
  `Papers.«arxiv-2012.04431».residue_spectralZeroCurvature_poleU`,
  `Papers.«arxiv-2012.04431».residue_spectralZeroCurvature_poleV`,
  `Papers.«arxiv-2012.04431».spectralZeroCurvature_eq_zero_iff`.
- **Covariant Hamiltonian density & iterated residue formula**:
  `Papers.«arxiv-2012.04431».hamiltonianDensityZM`,
  `Papers.«arxiv-2012.04431».iteratedResidue_hamiltonianKernel_eq_neg`,
  `Papers.«arxiv-2012.04431».iteratedResidue_hamiltonianKernel_eq`,
  `Papers.«arxiv-2012.04431».exists_hamiltonian_residue_sign_discrepancy`.

## Source correspondence

- Section 2.5 (eqs. (2.9), (2.14)): partial-fraction zero-curvature
  decomposition and complex residue equivalence with the defect equations.
- Section 3.4 (eq. (3.9)): covariant Hamiltonian density `hamiltonianDensityZM` and
  iterated complex residue representation.

## Formalization notes

- In Section 3.4 (eq. (3.9)), evaluating the iterated residue of
  `(z - w)⁻¹ * Tr(laxEta 0 b V z * laxXi 0 a U w - laxXi 0 a U z * laxEta 0 b V w)` at `w = b n`
  and `z = a m` produces `-hamiltonianDensityZM a b U V`, whereas `(w - z)⁻¹` recovers
  `+hamiltonianDensityZM a b U V`; `exists_hamiltonian_residue_sign_discrepancy` gives a
  concrete $GL_2(\mathbb{C})$ counterexample.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

/-! ### 1. Algebraic Zero-Curvature Decomposition and Residue Equivalence -/

section ZeroCurvature

/-- Defect equation residual at $a_m$:
$\partial_\eta U_m + [U_m, V_0 + \sum_{n=1}^{N_2} (a_m - b_n)^{-1} V_n]$. -/
def zmResU {N N₁ N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dEtaU : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (m : Fin N₁) :
    Matrix (Fin N) (Fin N) ℂ :=
  dEtaU m + (U m * (V₀ + ∑ n : Fin N₂, (a m - b n)⁻¹ • V n) -
    (V₀ + ∑ n : Fin N₂, (a m - b n)⁻¹ • V n) * U m)

/-- Definitional unfolding of `zmResU`. -/
theorem zmResU_def {N N₁ N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (b : Fin N₂ → ℂ) (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dEtaU : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (m : Fin N₁) :
    zmResU V₀ a b U V dEtaU m =
      dEtaU m + (U m * (V₀ + ∑ n : Fin N₂, (a m - b n)⁻¹ • V n) -
        (V₀ + ∑ n : Fin N₂, (a m - b n)⁻¹ • V n) * U m) :=
  rfl

@[simp, grind =]
theorem zmResU_apply {N N₁ N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (b : Fin N₂ → ℂ) (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dEtaU : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (m : Fin N₁) (i j : Fin N) :
    zmResU V₀ a b U V dEtaU m i j =
      dEtaU m i j +
        ∑ k : Fin N, (U m i k * (V₀ k j + ∑ n : Fin N₂, (a m - b n)⁻¹ * V n k j) -
          (V₀ i k + ∑ n : Fin N₂, (a m - b n)⁻¹ * V n i k) * U m k j) := by
  simp [zmResU, Matrix.mul_apply, Matrix.sum_apply, Finset.sum_sub_distrib]

/-- Defect equation residual at $b_n$:
$\partial_\xi V_n + [V_n, U_0 + \sum_{m=1}^{N_1} (b_n - a_m)^{-1} U_m]$. -/
def zmResV {N N₁ N₂ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dXiV : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (n : Fin N₂) :
    Matrix (Fin N) (Fin N) ℂ :=
  dXiV n + (V n * (U₀ + ∑ m : Fin N₁, (b n - a m)⁻¹ • U m) -
    (U₀ + ∑ m : Fin N₁, (b n - a m)⁻¹ • U m) * V n)

/-- Definitional unfolding of `zmResV`. -/
theorem zmResV_def {N N₁ N₂ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (b : Fin N₂ → ℂ) (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dXiV : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (n : Fin N₂) :
    zmResV U₀ a b U V dXiV n =
      dXiV n + (V n * (U₀ + ∑ m : Fin N₁, (b n - a m)⁻¹ • U m) -
        (U₀ + ∑ m : Fin N₁, (b n - a m)⁻¹ • U m) * V n) :=
  rfl

@[simp, grind =]
theorem zmResV_apply {N N₁ N₂ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (b : Fin N₂ → ℂ) (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dXiV : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (n : Fin N₂) (i j : Fin N) :
    zmResV U₀ a b U V dXiV n i j =
      dXiV n i j +
        ∑ k : Fin N, (V n i k * (U₀ k j + ∑ m : Fin N₁, (b n - a m)⁻¹ * U m k j) -
          (U₀ i k + ∑ m : Fin N₁, (b n - a m)⁻¹ * U m i k) * V n k j) := by
  simp [zmResV, Matrix.mul_apply, Matrix.sum_apply, Finset.sum_sub_distrib]

/-- Zero-curvature expression $\partial_\eta \mathcal{L}_\xi(z) - \partial_\xi \mathcal{L}_\eta(z)
+ [\mathcal{L}_\eta(z), \mathcal{L}_\xi(z)]$ for the rational Zakharov–Shabat Lax pair. -/
def spectralZeroCurvature {N N₁ N₂ : ℕ} (U₀ V₀ dEtaU₀ dXiV₀ : Matrix (Fin N) (Fin N) ℂ)
    (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dEtaU : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (dXiV : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (-dEtaU₀ - ∑ m : Fin N₁, (z - a m)⁻¹ • dEtaU m) -
    (-dXiV₀ - ∑ n : Fin N₂, (z - b n)⁻¹ • dXiV n) +
    (laxEta V₀ b V z * laxXi U₀ a U z - laxXi U₀ a U z * laxEta V₀ b V z)

/-- Definitional unfolding of `spectralZeroCurvature`. -/
theorem spectralZeroCurvature_def {N N₁ N₂ : ℕ}
    (U₀ V₀ dEtaU₀ dXiV₀ : Matrix (Fin N) (Fin N) ℂ)
    (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dEtaU : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (dXiV : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) :
    spectralZeroCurvature U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV z =
      (-dEtaU₀ - ∑ m : Fin N₁, (z - a m)⁻¹ • dEtaU m) -
        (-dXiV₀ - ∑ n : Fin N₂, (z - b n)⁻¹ • dXiV n) +
        (laxEta V₀ b V z * laxXi U₀ a U z - laxXi U₀ a U z * laxEta V₀ b V z) :=
  rfl

private lemma commutator_sum_matrix_left {N : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    (∑ i ∈ s, c i • A i) * B - B * (∑ i ∈ s, c i • A i) =
      ∑ i ∈ s, c i • (A i * B - B * A i) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Exact partial-fraction decomposition of `spectralZeroCurvature`: away from all poles
$a_m$ and $b_n$ (assuming $a_m \neq b_n$ for all $m, n$),
$$\text{ZC}(z) = -( \partial_\eta U_0 - \partial_\xi V_0 + [U_0, V_0] )
- \sum_{m=1}^{N_1} (z - a_m)^{-1} \, \mathrm{zmResU}_m
+ \sum_{n=1}^{N_2} (z - b_n)^{-1} \, \mathrm{zmResV}_n.$$ -/
theorem spectralZeroCurvature_partial_fraction {N N₁ N₂ : ℕ}
    (U₀ V₀ dEtaU₀ dXiV₀ : Matrix (Fin N) (Fin N) ℂ)
    (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dEtaU : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (dXiV : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    {z : ℂ} (hza : ∀ m : Fin N₁, z ≠ a m) (hzb : ∀ n : Fin N₂, z ≠ b n) :
    spectralZeroCurvature U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV z =
      -(dEtaU₀ - dXiV₀ + (U₀ * V₀ - V₀ * U₀)) -
        ∑ m : Fin N₁, (z - a m)⁻¹ • zmResU V₀ a b U V dEtaU m +
        ∑ n : Fin N₂, (z - b n)⁻¹ • zmResV U₀ a b U V dXiV n := by
  have hcomm :
      laxEta V₀ b V z * laxXi U₀ a U z - laxXi U₀ a U z * laxEta V₀ b V z =
        (V₀ * U₀ - U₀ * V₀) +
        (V₀ * (∑ m : Fin N₁, (z - a m)⁻¹ • U m) - (∑ m : Fin N₁, (z - a m)⁻¹ • U m) * V₀) +
        ((∑ n : Fin N₂, (z - b n)⁻¹ • V n) * U₀ - U₀ * (∑ n : Fin N₂, (z - b n)⁻¹ • V n)) +
        ((∑ n : Fin N₂, (z - b n)⁻¹ • V n) * (∑ m : Fin N₁, (z - a m)⁻¹ • U m) -
          (∑ m : Fin N₁, (z - a m)⁻¹ • U m) * (∑ n : Fin N₂, (z - b n)⁻¹ • V n)) := by
    simp only [laxEta_def, laxXi_def, sub_eq_add_neg, neg_add, add_mul, mul_add, neg_mul,
      mul_neg, neg_neg]
    abel
  have hcross :
      (∑ n : Fin N₂, (z - b n)⁻¹ • V n) * (∑ m : Fin N₁, (z - a m)⁻¹ • U m) -
          (∑ m : Fin N₁, (z - a m)⁻¹ • U m) * (∑ n : Fin N₂, (z - b n)⁻¹ • V n) =
        ∑ m : Fin N₁, ∑ n : Fin N₂,
          (((z - a m)⁻¹ * (a m - b n)⁻¹) • (V n * U m - U m * V n) +
            ((z - b n)⁻¹ * (b n - a m)⁻¹) • (V n * U m - U m * V n)) := by
    calc
      (∑ n : Fin N₂, (z - b n)⁻¹ • V n) * (∑ m : Fin N₁, (z - a m)⁻¹ • U m) -
          (∑ m : Fin N₁, (z - a m)⁻¹ • U m) * (∑ n : Fin N₂, (z - b n)⁻¹ • V n)
          = ∑ m : Fin N₁, ∑ n : Fin N₂,
              ((z - a m) * (z - b n))⁻¹ • (V n * U m - U m * V n) := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, smul_smul, mul_comm (z - b n)⁻¹, ← smul_sub, ← mul_inv]
      _ = ∑ m : Fin N₁, ∑ n : Fin N₂,
            (((z - a m)⁻¹ * (a m - b n)⁻¹) • (V n * U m - U m * V n) +
              ((z - b n)⁻¹ * (b n - a m)⁻¹) • (V n * U m - U m * V n)) := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          rw [inv_sub_mul_sub_poles_eq (hab m n) (hza m) (hzb n)]
          have hscalar :
              (a m - b n)⁻¹ * ((z - a m)⁻¹ - (z - b n)⁻¹) =
                (z - a m)⁻¹ * (a m - b n)⁻¹ + (z - b n)⁻¹ * (b n - a m)⁻¹ := by
            rw [show b n - a m = -(a m - b n) by ring, inv_neg]
            ring
          rw [hscalar, add_smul]
  have hcross_split :
      (∑ m : Fin N₁, ∑ n : Fin N₂,
          (((z - a m)⁻¹ * (a m - b n)⁻¹) • (V n * U m - U m * V n) +
            ((z - b n)⁻¹ * (b n - a m)⁻¹) • (V n * U m - U m * V n))) =
        (-∑ m : Fin N₁, (z - a m)⁻¹ •
            (U m * (∑ n : Fin N₂, (a m - b n)⁻¹ • V n) -
              (∑ n : Fin N₂, (a m - b n)⁻¹ • V n) * U m)) +
          ∑ n : Fin N₂, (z - b n)⁻¹ •
            (V n * (∑ m : Fin N₁, (b n - a m)⁻¹ • U m) -
              (∑ m : Fin N₁, (b n - a m)⁻¹ • U m) * V n) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, ← smul_neg, neg_sub]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]
  have hU_part :
      ∑ m : Fin N₁, (z - a m)⁻¹ • zmResU V₀ a b U V dEtaU m =
        (∑ m : Fin N₁, (z - a m)⁻¹ • dEtaU m) -
          (V₀ * (∑ m : Fin N₁, (z - a m)⁻¹ • U m) - (∑ m : Fin N₁, (z - a m)⁻¹ • U m) * V₀) +
          ∑ m : Fin N₁, (z - a m)⁻¹ •
            (U m * (∑ n : Fin N₂, (a m - b n)⁻¹ • V n) -
              (∑ n : Fin N₂, (a m - b n)⁻¹ • V n) * U m) := by
    simp only [zmResU_def, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
    have hV₀ :
        -(V₀ * (∑ m : Fin N₁, (z - a m)⁻¹ • U m) - (∑ m : Fin N₁, (z - a m)⁻¹ • U m) * V₀) =
          ∑ m : Fin N₁, (z - a m)⁻¹ • (U m * V₀ - V₀ * U m) := by
      rw [neg_sub, commutator_sum_matrix_left]
    have hsum_eq :
        ∑ m : Fin N₁, (z - a m)⁻¹ •
            ((U m * V₀ + U m * ∑ n : Fin N₂, (a m - b n)⁻¹ • V n) -
              (V₀ * U m + (∑ n : Fin N₂, (a m - b n)⁻¹ • V n) * U m)) =
          (∑ m : Fin N₁, (z - a m)⁻¹ • (U m * V₀ - V₀ * U m)) +
            ∑ m : Fin N₁, (z - a m)⁻¹ •
              (U m * (∑ n : Fin N₂, (a m - b n)⁻¹ • V n) -
                (∑ n : Fin N₂, (a m - b n)⁻¹ • V n) * U m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← smul_add]
      congr 1
      abel
    rw [hsum_eq, ← hV₀]
    abel
  have hV_part :
      ∑ n : Fin N₂, (z - b n)⁻¹ • zmResV U₀ a b U V dXiV n =
        (∑ n : Fin N₂, (z - b n)⁻¹ • dXiV n) +
          ((∑ n : Fin N₂, (z - b n)⁻¹ • V n) * U₀ - U₀ * (∑ n : Fin N₂, (z - b n)⁻¹ • V n)) +
          ∑ n : Fin N₂, (z - b n)⁻¹ •
            (V n * (∑ m : Fin N₁, (b n - a m)⁻¹ • U m) -
              (∑ m : Fin N₁, (b n - a m)⁻¹ • U m) * V n) := by
    simp only [zmResV_def, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
    have hU₀ :
        (∑ n : Fin N₂, (z - b n)⁻¹ • V n) * U₀ - U₀ * (∑ n : Fin N₂, (z - b n)⁻¹ • V n) =
          ∑ n : Fin N₂, (z - b n)⁻¹ • (V n * U₀ - U₀ * V n) := by
      rw [commutator_sum_matrix_left]
    have hsum_eq :
        ∑ n : Fin N₂, (z - b n)⁻¹ •
            ((V n * U₀ + V n * ∑ m : Fin N₁, (b n - a m)⁻¹ • U m) -
              (U₀ * V n + (∑ m : Fin N₁, (b n - a m)⁻¹ • U m) * V n)) =
          (∑ n : Fin N₂, (z - b n)⁻¹ • (V n * U₀ - U₀ * V n)) +
            ∑ n : Fin N₂, (z - b n)⁻¹ •
              (V n * (∑ m : Fin N₁, (b n - a m)⁻¹ • U m) -
                (∑ m : Fin N₁, (b n - a m)⁻¹ • U m) * V n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← smul_add]
      congr 1
      abel
    rw [hsum_eq, hU₀, add_assoc]
  rw [spectralZeroCurvature_def, hcomm, hcross, hcross_split, hU_part, hV_part]
  abel

private lemma mem_compl_sdiff_singleton_mem_nhdsNE (S : Set ℂ) (hS : S.Finite) (z₀ : ℂ) :
    Sᶜ ∈ 𝓝[≠] z₀ := by
  rw [mem_nhdsWithin]
  refine ⟨Sᶜ ∪ {z₀}, ?_, ?_, ?_⟩
  · have : (Sᶜ ∪ {z₀})ᶜ = S \ {z₀} := by
      ext z; simp [not_or, and_comm]
    rw [← isClosed_compl_iff, this]
    exact (hS.sdiff (t := {z₀})).isClosed
  · simp
  · intro z hz
    rcases hz.1 with hnot | rfl
    · exact hnot
    · exact absurd rfl hz.2

private lemma spectralZeroCurvature_eventuallyEq_partial {N N₁ N₂ : ℕ}
    (U₀ V₀ dEtaU₀ dXiV₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dEtaU : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (dXiV : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n) (z₀ : ℂ) :
    spectralZeroCurvature U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV =ᶠ[𝓝[≠] z₀]
      fun z ↦ -(dEtaU₀ - dXiV₀ + (U₀ * V₀ - V₀ * U₀)) -
        ∑ m : Fin N₁, (z - a m)⁻¹ • zmResU V₀ a b U V dEtaU m +
        ∑ n : Fin N₂, (z - b n)⁻¹ • zmResV U₀ a b U V dXiV n := by
  let S : Set ℂ := (Set.range a) ∪ (Set.range b)
  have hS_fin : S.Finite := (Set.finite_range a).union (Set.finite_range b)
  filter_upwards [mem_compl_sdiff_singleton_mem_nhdsNE S hS_fin z₀] with z hz
  have hza : ∀ m : Fin N₁, z ≠ a m := fun m hm ↦ hz (Or.inl ⟨m, hm.symm⟩)
  have hzb : ∀ n : Fin N₂, z ≠ b n := fun n hn ↦ hz (Or.inr ⟨n, hn.symm⟩)
  exact spectralZeroCurvature_partial_fraction U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV hab
    hza hzb

/-- Complex residue extraction of `zmResU` at each pole $a_m$:
$\mathrm{res}_{z = a_m} \text{ZC}(z) = -\mathrm{zmResU}_m$. -/
theorem residue_spectralZeroCurvature_poleU {N N₁ N₂ : ℕ}
    (U₀ V₀ dEtaU₀ dXiV₀ : Matrix (Fin N) (Fin N) ℂ) {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (ha : Function.Injective a) (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dEtaU : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (dXiV : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (m : Fin N₁) :
    TauCeti.Contour.residue
        (spectralZeroCurvature U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV) (a m) =
      -zmResU V₀ a b U V dEtaU m := by
  rw [TauCeti.Contour.residue_congr_nhdsNE
    (spectralZeroCurvature_eventuallyEq_partial U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV hab
      (a m))]
  have hU_mer : ∀ m' : Fin N₁,
      MeromorphicAt (fun z ↦ (z - a m')⁻¹ • zmResU V₀ a b U V dEtaU m') (a m) := by
    intro m'
    rw [meromorphicAt_matrix_iff]
    intro i j
    have hmer : MeromorphicAt
        (fun z ↦ (z - a m')⁻¹ * zmResU V₀ a b U V dEtaU m' i j) (a m) :=
      (((analyticAt_id.sub analyticAt_const).meromorphicAt).inv).mul
        analyticAt_const.meromorphicAt
    exact hmer.congr (Filter.Eventually.of_forall fun z ↦ by simp [Matrix.smul_apply])
  have hV_an : AnalyticAt ℂ
      (fun z ↦ ∑ n : Fin N₂, (z - b n)⁻¹ • zmResV U₀ a b U V dXiV n) (a m) := by
    rw [analyticAt_matrix_iff]
    intro i j
    have hsum : AnalyticAt ℂ
        (fun z ↦ ∑ n : Fin N₂, (z - b n)⁻¹ * zmResV U₀ a b U V dXiV n i j) (a m) := by
      refine Finset.analyticAt_fun_sum Finset.univ fun n _ ↦ ?_
      simpa [mul_comm] using
        TauCeti.Contour.analyticAt_const_mul_sub_inv
          (A := zmResV U₀ a b U V dXiV n i j) (Or.inr (hab m n))
    exact hsum.congr (Filter.Eventually.of_forall fun z ↦ by
      simp [Matrix.sum_apply, Matrix.smul_apply])
  have hconst_an :
      AnalyticAt ℂ (fun _ : ℂ ↦ -(dEtaU₀ - dXiV₀ + (U₀ * V₀ - V₀ * U₀))) (a m) :=
    analyticAt_const
  have hsplit_fun :
      (fun z ↦ -(dEtaU₀ - dXiV₀ + (U₀ * V₀ - V₀ * U₀)) -
          ∑ m' : Fin N₁, (z - a m')⁻¹ • zmResU V₀ a b U V dEtaU m' +
          ∑ n : Fin N₂, (z - b n)⁻¹ • zmResV U₀ a b U V dXiV n) =
        ((fun _ ↦ -(dEtaU₀ - dXiV₀ + (U₀ * V₀ - V₀ * U₀))) -
          ∑ m' : Fin N₁, fun z ↦ (z - a m')⁻¹ • zmResU V₀ a b U V dEtaU m') +
          fun z ↦ ∑ n : Fin N₂, (z - b n)⁻¹ • zmResV U₀ a b U V dXiV n := by
    ext z i j
    simp
  rw [hsplit_fun, TauCeti.Contour.residue_add
    (hconst_an.meromorphicAt.sub (MeromorphicAt.sum fun m' _ ↦ hU_mer m'))
    hV_an.meromorphicAt,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hV_an, add_zero,
    TauCeti.Contour.residue_sub hconst_an.meromorphicAt (MeromorphicAt.sum fun m' _ ↦ hU_mer m'),
    TauCeti.Contour.residue_eq_zero_of_analyticAt hconst_an, zero_sub,
    TauCeti.Contour.residue_sum _ fun m' _ ↦ hU_mer m', neg_inj]
  rw [Finset.sum_eq_single m]
  · simp [TauCeti.Contour.residue_sub_inv]
  · intro m' _ hm'
    have hne : a m ≠ a m' := fun h ↦ hm' (ha h.symm)
    refine TauCeti.Contour.residue_eq_zero_of_analyticAt ?_
    rw [analyticAt_matrix_iff]
    intro i j
    simpa [Matrix.smul_apply, smul_eq_mul, mul_comm] using
      TauCeti.Contour.analyticAt_const_mul_sub_inv (A := zmResU V₀ a b U V dEtaU m' i j)
        (Or.inr hne)
  · simp

/-- Complex residue extraction of `zmResV` at each pole $b_n$:
$\mathrm{res}_{z = b_n} \text{ZC}(z) = +\mathrm{zmResV}_n$. -/
theorem residue_spectralZeroCurvature_poleV {N N₁ N₂ : ℕ}
    (U₀ V₀ dEtaU₀ dXiV₀ : Matrix (Fin N) (Fin N) ℂ) {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (hb : Function.Injective b) (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dEtaU : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (dXiV : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (n : Fin N₂) :
    TauCeti.Contour.residue
        (spectralZeroCurvature U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV) (b n) =
      zmResV U₀ a b U V dXiV n := by
  rw [TauCeti.Contour.residue_congr_nhdsNE
    (spectralZeroCurvature_eventuallyEq_partial U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV hab
      (b n))]
  have hV_mer : ∀ n' : Fin N₂,
      MeromorphicAt (fun z ↦ (z - b n')⁻¹ • zmResV U₀ a b U V dXiV n') (b n) := by
    intro n'
    rw [meromorphicAt_matrix_iff]
    intro i j
    have hmer : MeromorphicAt
        (fun z ↦ (z - b n')⁻¹ * zmResV U₀ a b U V dXiV n' i j) (b n) :=
      (((analyticAt_id.sub analyticAt_const).meromorphicAt).inv).mul
        analyticAt_const.meromorphicAt
    exact hmer.congr (Filter.Eventually.of_forall fun z ↦ by simp [Matrix.smul_apply])
  have hU_an : AnalyticAt ℂ
      (fun z ↦ -(dEtaU₀ - dXiV₀ + (U₀ * V₀ - V₀ * U₀)) -
        ∑ m : Fin N₁, (z - a m)⁻¹ • zmResU V₀ a b U V dEtaU m) (b n) := by
    rw [analyticAt_matrix_iff]
    intro i j
    have hsum_an : AnalyticAt ℂ
        (fun z ↦ ∑ m : Fin N₁, (z - a m)⁻¹ * zmResU V₀ a b U V dEtaU m i j) (b n) := by
      refine Finset.analyticAt_fun_sum Finset.univ fun m _ ↦ ?_
      simpa [mul_comm] using
        TauCeti.Contour.analyticAt_const_mul_sub_inv
          (A := zmResU V₀ a b U V dEtaU m i j) (Or.inr (hab m n).symm)
    have hsub : AnalyticAt ℂ
        (fun z ↦ -(dEtaU₀ i j - dXiV₀ i j + ((U₀ * V₀) i j - (V₀ * U₀) i j)) -
          ∑ m : Fin N₁, (z - a m)⁻¹ * zmResU V₀ a b U V dEtaU m i j) (b n) :=
      analyticAt_const.sub hsum_an
    exact hsub.congr (Filter.Eventually.of_forall fun z ↦ by
      simp [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul])
  have hsplit_fun :
      (fun z ↦ -(dEtaU₀ - dXiV₀ + (U₀ * V₀ - V₀ * U₀)) -
          ∑ m : Fin N₁, (z - a m)⁻¹ • zmResU V₀ a b U V dEtaU m +
          ∑ n' : Fin N₂, (z - b n')⁻¹ • zmResV U₀ a b U V dXiV n') =
        (fun z ↦ -(dEtaU₀ - dXiV₀ + (U₀ * V₀ - V₀ * U₀)) -
          ∑ m : Fin N₁, (z - a m)⁻¹ • zmResU V₀ a b U V dEtaU m) +
          ∑ n' : Fin N₂, fun z ↦ (z - b n')⁻¹ • zmResV U₀ a b U V dXiV n' := by
    ext z i j
    simp
  rw [hsplit_fun, TauCeti.Contour.residue_add hU_an.meromorphicAt
    (MeromorphicAt.sum fun n' _ ↦ hV_mer n'),
    TauCeti.Contour.residue_eq_zero_of_analyticAt hU_an, zero_add,
    TauCeti.Contour.residue_sum _ fun n' _ ↦ hV_mer n']
  rw [Finset.sum_eq_single n]
  · simp [TauCeti.Contour.residue_sub_inv]
  · intro n' _ hn'
    have hne : b n ≠ b n' := fun h ↦ hn' (hb h.symm)
    refine TauCeti.Contour.residue_eq_zero_of_analyticAt ?_
    rw [analyticAt_matrix_iff]
    intro i j
    simpa [Matrix.smul_apply, smul_eq_mul, mul_comm] using
      TauCeti.Contour.analyticAt_const_mul_sub_inv (A := zmResV U₀ a b U V dXiV n' i j)
        (Or.inr hne)
  · simp

/-- Exact equivalence between the spectral zero-curvature equation on $\mathbb{C} \setminus
(\{a_m\} \cup \{b_n\})$ and the system consisting of the constant-term curvature equation together
with the defect equations `zmResU m = 0` and `zmResV n = 0`. -/
theorem spectralZeroCurvature_eq_zero_iff {N N₁ N₂ : ℕ}
    (U₀ V₀ dEtaU₀ dXiV₀ : Matrix (Fin N) (Fin N) ℂ) {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (dEtaU : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (dXiV : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) :
    (∀ z : ℂ, (∀ m : Fin N₁, z ≠ a m) → (∀ n : Fin N₂, z ≠ b n) →
        spectralZeroCurvature U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV z = 0) ↔
      (dEtaU₀ - dXiV₀ + (U₀ * V₀ - V₀ * U₀) = 0 ∧
        (∀ m : Fin N₁, zmResU V₀ a b U V dEtaU m = 0) ∧
        (∀ n : Fin N₂, zmResV U₀ a b U V dXiV n = 0)) := by
  constructor
  · intro hzc
    let S : Set ℂ := (Set.range a) ∪ (Set.range b)
    have hS_fin : S.Finite := (Set.finite_range a).union (Set.finite_range b)
    have hU : ∀ m : Fin N₁, zmResU V₀ a b U V dEtaU m = 0 := by
      intro m
      have hzero : spectralZeroCurvature U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV =ᶠ[𝓝[≠] (a m)]
          fun _ ↦ 0 := by
        filter_upwards [mem_compl_sdiff_singleton_mem_nhdsNE S hS_fin (a m)] with z hz
        exact hzc z (fun m' hm' ↦ hz (Or.inl ⟨m', hm'.symm⟩))
          (fun n hn ↦ hz (Or.inr ⟨n, hn.symm⟩))
      have hres := TauCeti.Contour.residue_congr_nhdsNE hzero
      rw [residue_spectralZeroCurvature_poleU U₀ V₀ dEtaU₀ dXiV₀ ha hab,
        TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const, neg_eq_zero] at hres
      exact hres
    have hV : ∀ n : Fin N₂, zmResV U₀ a b U V dXiV n = 0 := by
      intro n
      have hzero : spectralZeroCurvature U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV =ᶠ[𝓝[≠] (b n)]
          fun _ ↦ 0 := by
        filter_upwards [mem_compl_sdiff_singleton_mem_nhdsNE S hS_fin (b n)] with z hz
        exact hzc z (fun m hm ↦ hz (Or.inl ⟨m, hm.symm⟩))
          (fun n' hn' ↦ hz (Or.inr ⟨n', hn'.symm⟩))
      have hres := TauCeti.Contour.residue_congr_nhdsNE hzero
      rw [residue_spectralZeroCurvature_poleV U₀ V₀ dEtaU₀ dXiV₀ hb hab,
        TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const] at hres
      exact hres
    have hex_z : ∃ z : ℂ, (∀ m : Fin N₁, z ≠ a m) ∧ (∀ n : Fin N₂, z ≠ b n) := by
      have hnonempty : (Sᶜ : Set ℂ).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
        have hfin : (Set.univ : Set ℂ).Finite := hempty ▸ hS_fin
        exact Set.infinite_univ hfin
      obtain ⟨z, hz⟩ := hnonempty
      exact ⟨z, fun m hm ↦ hz (Or.inl ⟨m, hm.symm⟩), fun n hn ↦ hz (Or.inr ⟨n, hn.symm⟩)⟩
    obtain ⟨z, hza, hzb⟩ := hex_z
    have hconst := hzc z hza hzb
    rw [spectralZeroCurvature_partial_fraction U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV hab hza hzb]
      at hconst
    simp only [hU, hV, smul_zero, Finset.sum_const_zero, sub_zero, add_zero, neg_eq_zero] at hconst
    exact ⟨hconst, hU, hV⟩
  · rintro ⟨h0, hU, hV⟩ z hza hzb
    rw [spectralZeroCurvature_partial_fraction U₀ V₀ dEtaU₀ dXiV₀ a b U V dEtaU dXiV hab hza hzb,
      h0]
    simp [hU, hV]

end ZeroCurvature

/-! ### 2. Covariant Hamiltonian Density and Iterated Residue Formula -/

section HamiltonianDensity

/-- Covariant Hamiltonian density
$h_{\mathrm{ZM}} = \sum_{m=1}^{N_1} \sum_{n=1}^{N_2} (a_m - b_n)^{-1} \mathrm{Tr}(U_m V_n)$. -/
def hamiltonianDensityZM {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∑ m : Fin N₁, ∑ n : Fin N₂, (a m - b n)⁻¹ * Matrix.trace (U m * V n)

/-- Definitional unfolding of `hamiltonianDensityZM`. -/
theorem hamiltonianDensityZM_def {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) :
    hamiltonianDensityZM a b U V =
      ∑ m : Fin N₁, ∑ n : Fin N₂, (a m - b n)⁻¹ * Matrix.trace (U m * V n) :=
  rfl

/-- Simultaneous $GL_N(\mathbb{C})$ gauge invariance of `hamiltonianDensityZM`. -/
@[simp]
theorem hamiltonianDensityZM_adjointOrbit {N N₁ N₂ : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) ℂ) (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) :
    hamiltonianDensityZM a b (fun m ↦ adjointOrbit g (U m)) (fun n ↦ adjointOrbit g (V n)) =
      hamiltonianDensityZM a b U V := by
  simp only [hamiltonianDensityZM, ← adjointOrbit_matrix_mul, trace_adjointOrbit]

private lemma residue_hamiltonianKernel_inner {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) {b : Fin N₂ → ℂ}
    (hb : Function.Injective b) (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {z : ℂ} (hzb : ∀ n' : Fin N₂, z ≠ b n') (n : Fin N₂) :
    TauCeti.Contour.residue
        (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
          laxXi 0 a U z * laxEta 0 b V w))
        (b n) =
      (z - b n)⁻¹ * Matrix.trace (laxXi 0 a U z * V n) := by
  have heq :
      (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
          laxXi 0 a U z * laxEta 0 b V w)) =
        (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w)) -
          fun w ↦ (z - w)⁻¹ * Matrix.trace (laxXi 0 a U z * laxEta 0 b V w) := by
    ext w
    simp [Matrix.trace_sub, mul_sub]
  have hzsub : z - b n ≠ 0 := sub_ne_zero.mpr (hzb n)
  have hinv_an : AnalyticAt ℂ (fun w ↦ (z - w)⁻¹) (b n) := by
    fun_prop (disch := exact hzsub)
  have h1_an : AnalyticAt ℂ
      (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w)) (b n) := by
    have htr : AnalyticAt ℂ (fun w ↦ Matrix.trace (laxEta 0 b V z * laxXi 0 a U w)) (b n) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_
      refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
      exact analyticAt_const.mul
        (analyticAt_laxXi_apply 0 a U (fun m ↦ (hab m n).symm) j i)
    exact hinv_an.mul htr
  have h2_mer : ∀ n' : Fin N₂,
      MeromorphicAt
        (fun w ↦ ((z - w)⁻¹ * (w - b n')⁻¹) * Matrix.trace (laxXi 0 a U z * V n')) (b n) := by
    intro n'
    exact ((hinv_an.meromorphicAt).mul
      ((analyticAt_id.sub analyticAt_const).meromorphicAt).inv).mul
      analyticAt_const.meromorphicAt
  have h2_eq :
      (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxXi 0 a U z * laxEta 0 b V w)) =
        -∑ n' : Fin N₂,
          fun w ↦ ((z - w)⁻¹ * (w - b n')⁻¹) * Matrix.trace (laxXi 0 a U z * V n') := by
    ext w
    simp only [laxEta_zero_left, Matrix.trace_neg, mul_neg, Pi.neg_apply,
      Finset.sum_apply]
    congr 1
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  have h2_mer_total : MeromorphicAt
      (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxXi 0 a U z * laxEta 0 b V w)) (b n) := by
    rw [h2_eq]
    exact (MeromorphicAt.sum fun n' _ ↦ h2_mer n').neg
  rw [heq, TauCeti.Contour.residue_sub h1_an.meromorphicAt h2_mer_total,
    TauCeti.Contour.residue_eq_zero_of_analyticAt h1_an, zero_sub, h2_eq,
    ← neg_one_smul ℂ (∑ n' : Fin N₂,
      fun w ↦ ((z - w)⁻¹ * (w - b n')⁻¹) * Matrix.trace (laxXi 0 a U z * V n')),
    TauCeti.Contour.residue_const_smul, neg_one_smul, neg_neg,
    TauCeti.Contour.residue_sum _ fun n' _ ↦ h2_mer n']
  rw [Finset.sum_eq_single n]
  · have hg : AnalyticAt ℂ (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxXi 0 a U z * V n)) (b n) :=
      hinv_an.mul analyticAt_const
    have hf_eq :
        (fun w ↦ ((z - w)⁻¹ * (w - b n)⁻¹) * Matrix.trace (laxXi 0 a U z * V n)) =ᶠ[𝓝[≠] (b n)]
          fun w ↦ (w - b n) ^ (-1 : ℤ) •
            ((z - w)⁻¹ * Matrix.trace (laxXi 0 a U z * V n)) := by
      refine Filter.Eventually.of_forall fun w ↦ ?_
      simp [smul_eq_mul]
      ring
    simpa using TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hg hf_eq
  · intro n' _ hn'
    have hne : b n ≠ b n' := fun h ↦ hn' (hb h.symm)
    refine TauCeti.Contour.residue_eq_zero_of_analyticAt ?_
    have hinv' : AnalyticAt ℂ (fun w ↦ (w - b n')⁻¹) (b n) := by
      have hsub : b n - b n' ≠ 0 := sub_ne_zero.mpr hne
      fun_prop (disch := exact hsub)
    exact (hinv_an.mul hinv').mul analyticAt_const
  · simp

/-- Iterated complex residue representation of the covariant Hamiltonian density (`\label{Ham ZM}`),
retaining the exact negative sign arising from the negative convention in `laxXi` and `laxEta`:
$$\sum_{m=1}^{N_1} \sum_{n=1}^{N_2} \mathrm{res}_{z = a_m} \mathrm{res}_{w = b_n}
\frac{\mathrm{Tr}(\mathcal{L}_\eta(z)\mathcal{L}_\xi(w) - \mathcal{L}_\xi(z)\mathcal{L}_\eta(w))}
{z - w} = -h_{\mathrm{ZM}}.$$ -/
theorem iteratedResidue_hamiltonianKernel_eq_neg {N N₁ N₂ : ℕ} {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) :
    ∑ m : Fin N₁, ∑ n : Fin N₂,
        TauCeti.Contour.residue
          (fun z ↦ TauCeti.Contour.residue
            (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
              laxXi 0 a U z * laxEta 0 b V w))
            (b n))
          (a m) =
      -hamiltonianDensityZM a b U V := by
  have hinner_eq : ∀ (m : Fin N₁) (n : Fin N₂),
      (fun z ↦ TauCeti.Contour.residue
        (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
          laxXi 0 a U z * laxEta 0 b V w))
        (b n)) =ᶠ[𝓝[≠] (a m)]
        fun z ↦ (z - b n)⁻¹ * Matrix.trace (laxXi 0 a U z * V n) := by
    intro m n
    let S : Set ℂ := Set.range b
    have hS_fin : S.Finite := Set.finite_range b
    filter_upwards [mem_compl_sdiff_singleton_mem_nhdsNE S hS_fin (a m)] with z hz
    have hzb : ∀ n' : Fin N₂, z ≠ b n' := fun n' hn' ↦ hz ⟨n', hn'.symm⟩
    exact residue_hamiltonianKernel_inner a hb hab U V hzb n
  have houter : ∀ (m : Fin N₁) (n : Fin N₂),
      TauCeti.Contour.residue
        (fun z ↦ (z - b n)⁻¹ * Matrix.trace (laxXi 0 a U z * V n)) (a m) =
      -((a m - b n)⁻¹ * Matrix.trace (U m * V n)) := by
    intro m n
    have hinv_an : AnalyticAt ℂ (fun z ↦ (z - b n)⁻¹) (a m) := by
      have hsub : a m - b n ≠ 0 := sub_ne_zero.mpr (hab m n)
      fun_prop (disch := exact hsub)
    have hsplit :
        (fun z ↦ (z - b n)⁻¹ * Matrix.trace (laxXi 0 a U z * V n)) =
          -∑ m' : Fin N₁,
            fun z ↦ ((z - b n)⁻¹ * (z - a m')⁻¹) * Matrix.trace (U m' * V n) := by
      ext z
      simp only [laxXi_zero_left, Matrix.neg_mul, Matrix.trace_neg, mul_neg, Pi.neg_apply,
        Finset.sum_apply]
      congr 1
      rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
    have hterm_mer : ∀ m' : Fin N₁,
        MeromorphicAt
          (fun z ↦ ((z - b n)⁻¹ * (z - a m')⁻¹) * Matrix.trace (U m' * V n)) (a m) := by
      intro m'
      exact ((hinv_an.meromorphicAt).mul
        ((analyticAt_id.sub analyticAt_const).meromorphicAt).inv).mul
        analyticAt_const.meromorphicAt
    rw [hsplit,
      ← neg_one_smul ℂ (∑ m' : Fin N₁,
        fun z ↦ ((z - b n)⁻¹ * (z - a m')⁻¹) * Matrix.trace (U m' * V n)),
      TauCeti.Contour.residue_const_smul, neg_one_smul,
      TauCeti.Contour.residue_sum _ fun m' _ ↦ hterm_mer m']
    congr 1
    rw [Finset.sum_eq_single m]
    · have hg : AnalyticAt ℂ (fun z ↦ (z - b n)⁻¹ * Matrix.trace (U m * V n)) (a m) :=
        hinv_an.mul analyticAt_const
      have hf_eq :
          (fun z ↦ ((z - b n)⁻¹ * (z - a m)⁻¹) * Matrix.trace (U m * V n)) =ᶠ[𝓝[≠] (a m)]
            fun z ↦ (z - a m) ^ (-1 : ℤ) • ((z - b n)⁻¹ * Matrix.trace (U m * V n)) := by
        refine Filter.Eventually.of_forall fun z ↦ ?_
        simp [smul_eq_mul]
        ring
      simpa using TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hg hf_eq
    · intro m' _ hm'
      have hne : a m ≠ a m' := fun h ↦ hm' (ha h.symm)
      refine TauCeti.Contour.residue_eq_zero_of_analyticAt ?_
      have hinv' : AnalyticAt ℂ (fun z ↦ (z - a m')⁻¹) (a m) := by
        have hsub : a m - a m' ≠ 0 := sub_ne_zero.mpr hne
        fun_prop (disch := exact hsub)
      exact (hinv_an.mul hinv').mul analyticAt_const
    · simp
  calc
    ∑ m : Fin N₁, ∑ n : Fin N₂,
        TauCeti.Contour.residue
          (fun z ↦ TauCeti.Contour.residue
            (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
              laxXi 0 a U z * laxEta 0 b V w))
            (b n))
          (a m)
        = ∑ m : Fin N₁, ∑ n : Fin N₂, -((a m - b n)⁻¹ * Matrix.trace (U m * V n)) := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          rw [TauCeti.Contour.residue_congr_nhdsNE (hinner_eq m n), houter m n]
    _ = -hamiltonianDensityZM a b U V := by
          simp [hamiltonianDensityZM, Finset.sum_neg_distrib]

/-- Sign-repaired iterated residue formula recovering `+hamiltonianDensityZM a b U V` by using
the kernel `(w - z)⁻¹` (equivalently, negating `(z - w)⁻¹`). -/
theorem iteratedResidue_hamiltonianKernel_eq {N N₁ N₂ : ℕ} {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) :
    ∑ m : Fin N₁, ∑ n : Fin N₂,
        TauCeti.Contour.residue
          (fun z ↦ TauCeti.Contour.residue
            (fun w ↦ (w - z)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
              laxXi 0 a U z * laxEta 0 b V w))
            (b n))
          (a m) =
      hamiltonianDensityZM a b U V := by
  have hneg : ∀ (m : Fin N₁) (n : Fin N₂),
      TauCeti.Contour.residue
        (fun z ↦ TauCeti.Contour.residue
          (fun w ↦ (w - z)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
            laxXi 0 a U z * laxEta 0 b V w))
          (b n))
        (a m) =
      -TauCeti.Contour.residue
        (fun z ↦ TauCeti.Contour.residue
          (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
            laxXi 0 a U z * laxEta 0 b V w))
          (b n))
        (a m) := by
    intro m n
    have hfun :
        (fun z ↦ TauCeti.Contour.residue
          (fun w ↦ (w - z)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
            laxXi 0 a U z * laxEta 0 b V w))
          (b n)) =
        (-1 : ℂ) • fun z ↦ TauCeti.Contour.residue
          (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
            laxXi 0 a U z * laxEta 0 b V w))
          (b n) := by
      ext z
      have hinner :
          (fun w ↦ (w - z)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
            laxXi 0 a U z * laxEta 0 b V w)) =
          (-1 : ℂ) • fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
            laxXi 0 a U z * laxEta 0 b V w) := by
        ext w
        rw [Pi.smul_apply, smul_eq_mul, show w - z = -(z - w) by ring, inv_neg]
        ring
      rw [hinner, TauCeti.Contour.residue_const_smul, Pi.smul_apply]
    rw [hfun, TauCeti.Contour.residue_const_smul, neg_one_smul]
  simp_rw [hneg, Finset.sum_neg_distrib]
  rw [iteratedResidue_hamiltonianKernel_eq_neg ha hb hab, neg_neg]

/-- Concrete $GL_2(\mathbb{C})$ orbit witness showing that the unnegated iterated residue with
`(z - w)⁻¹` evaluates to `-2 ≠ 2 = hamiltonianDensityZM`. -/
theorem exists_hamiltonian_residue_sign_discrepancy :
    ∃ (a b : Fin 1 → ℂ) (U₀_orb V₀_orb : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (φ ψ : Fin 1 → Matrix.GeneralLinearGroup (Fin 2) ℂ),
      Function.Injective a ∧ Function.Injective b ∧ (∀ m n : Fin 1, a m ≠ b n) ∧
      let U := dressedU U₀_orb φ
      let V := dressedV V₀_orb ψ
      (∑ m : Fin 1, ∑ n : Fin 1,
        TauCeti.Contour.residue
          (fun z ↦ TauCeti.Contour.residue
            (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
              laxXi 0 a U z * laxEta 0 b V w))
            (b n))
          (a m)) = -2 ∧
      hamiltonianDensityZM a b U V = 2 ∧
      (∑ m : Fin 1, ∑ n : Fin 1,
        TauCeti.Contour.residue
          (fun z ↦ TauCeti.Contour.residue
            (fun w ↦ (z - w)⁻¹ * Matrix.trace (laxEta 0 b V z * laxXi 0 a U w -
              laxXi 0 a U z * laxEta 0 b V w))
            (b n))
          (a m)) ≠ hamiltonianDensityZM a b U V := by
  refine ⟨![1], ![0], ![(1 : Matrix (Fin 2) (Fin 2) ℂ)], ![(1 : Matrix (Fin 2) (Fin 2) ℂ)],
    ![(1 : Matrix.GeneralLinearGroup (Fin 2) ℂ)],
    ![(1 : Matrix.GeneralLinearGroup (Fin 2) ℂ)],
    Function.injective_of_subsingleton _, Function.injective_of_subsingleton _,
    fun m n ↦ by fin_cases m; fin_cases n; norm_num, ?_⟩
  intro
  have hres :
      (∑ m : Fin 1, ∑ n : Fin 1,
        TauCeti.Contour.residue
          (fun z ↦ TauCeti.Contour.residue
            (fun w ↦ (z - w)⁻¹ * Matrix.trace
              (laxEta 0 ![0] (dressedV ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) z *
                laxXi 0 ![1] (dressedU ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) w -
              laxXi 0 ![1] (dressedU ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) z *
                laxEta 0 ![0] (dressedV ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) w))
            ((![0] : Fin 1 → ℂ) n))
          ((![1] : Fin 1 → ℂ) m)) =
        -hamiltonianDensityZM ![1] ![0] (dressedU ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1])
          (dressedV ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) :=
    iteratedResidue_hamiltonianKernel_eq_neg
      (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
      (fun m n ↦ by fin_cases m; fin_cases n; norm_num) _ _
  have hham :
      hamiltonianDensityZM ![1] ![0] (dressedU ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1])
        (dressedV ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) = 2 := by
    simp [hamiltonianDensityZM, dressedU_apply, dressedV_apply]
  change (∑ m : Fin 1, ∑ n : Fin 1,
        TauCeti.Contour.residue
          (fun z ↦ TauCeti.Contour.residue
            (fun w ↦ (z - w)⁻¹ * Matrix.trace
              (laxEta 0 ![0] (dressedV ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) z *
                laxXi 0 ![1] (dressedU ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) w -
              laxXi 0 ![1] (dressedU ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) z *
                laxEta 0 ![0] (dressedV ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) w))
            ((![0] : Fin 1 → ℂ) n))
          ((![1] : Fin 1 → ℂ) m)) = -2 ∧
      hamiltonianDensityZM ![1] ![0] (dressedU ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1])
        (dressedV ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) = 2 ∧
      (∑ m : Fin 1, ∑ n : Fin 1,
        TauCeti.Contour.residue
          (fun z ↦ TauCeti.Contour.residue
            (fun w ↦ (z - w)⁻¹ * Matrix.trace
              (laxEta 0 ![0] (dressedV ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) z *
                laxXi 0 ![1] (dressedU ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) w -
              laxXi 0 ![1] (dressedU ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) z *
                laxEta 0 ![0] (dressedV ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1]) w))
            ((![0] : Fin 1 → ℂ) n))
          ((![1] : Fin 1 → ℂ) m)) ≠
        hamiltonianDensityZM ![1] ![0] (dressedU ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1])
          (dressedV ![(1 : Matrix (Fin 2) (Fin 2) ℂ)] ![1])
  rw [hres, hham]
  refine ⟨rfl, rfl, by norm_num⟩

end HamiltonianDensity

end Papers.arxiv_2012_04431

end
