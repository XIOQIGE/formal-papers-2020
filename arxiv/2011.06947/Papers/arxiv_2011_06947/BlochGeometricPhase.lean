module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek M. Vyas, Dibyendu Roy, "Topological
   aspects of periodically driven non-Hermitian Su-Schrieffer-Heeger model", arXiv:2011.06947
   (v3), https://arxiv.org/abs/2011.06947, DOI: https://doi.org/10.1103/PhysRevB.103.075441.
   Original paper copyright (c) 2020-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06947.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bloch Eigenstates, Möbius Topology, and Pancharatnam–Zak Phases

Formalizes the $k$-space Bloch analysis of the non-Hermitian Su–Schrieffer–Heeger (SSH)
model under periodic boundary conditions: discrete Bloch plane-wave reduction, chiral
anticommutation, bi-orthonormal left and right eigenstates, cylinder versus Möbius strip
band topology across the three parameter regimes, gauge invariance, and quantization of the
bi-orthonormal Pancharatnam–Zak geometric phase over $2\pi$ and $4\pi$ Brillouin-zone circuits.

## Main declarations

- `Papers.arxiv_2011_06947.blochHamiltonian_add_two_pi`,
  `Papers.arxiv_2011_06947.sigmaZ_anticomm_blochHamiltonian`,
  `Papers.arxiv_2011_06947.sshHamiltonian_pbc_bloch_action`: Symmetries and discrete Bloch
  plane-wave reduction of $H(k)$.
- `Papers.arxiv_2011_06947.bandEnergy_sq`,
  `Papers.arxiv_2011_06947.leftBlochVec_mul_blochHamiltonian`,
  `Papers.arxiv_2011_06947.blochHamiltonian_mulVec_rightBlochVec`,
  `Papers.arxiv_2011_06947.biorthDot_left_right_same`,
  `Papers.arxiv_2011_06947.biorthDot_left_right_opp`: Dispersion, eigenstates, and
  bi-orthonormality relations.
- `Papers.arxiv_2011_06947.bandEnergy_contDiff_insulator`,
  `Papers.arxiv_2011_06947.bandEnergy_add_two_pi`,
  `Papers.arxiv_2011_06947.bandEnergyPM_add_two_pi`,
  `Papers.arxiv_2011_06947.mobiusBandEnergy_add_two_pi`,
  `Papers.arxiv_2011_06947.mobiusBandEnergy_add_four_pi`: Cylinder versus Möbius strip band
  topology across the three phases.
- `Papers.arxiv_2011_06947.zakPhase2Pi_gauge_invariant`,
  `Papers.arxiv_2011_06947.zakPhase2Pi_trivialInsulator`,
  `Papers.arxiv_2011_06947.zakPhase2Pi_nontrivialInsulator`,
  `Papers.arxiv_2011_06947.zakPhase4Pi_mobiusMetal`: Gauge invariance and quantized
  Pancharatnam–Zak geometric phases.

## Source correspondence

- `DrivenNonHerSSH7.tex` (`arXiv:2011.06947v3`) Section 2.1, Eqs. (3)–(11) (lines 60–153), and
  topological phase summary (lines 251–255).
-/

namespace Papers.arxiv_2011_06947

open Complex Matrix MeasureTheory
open scoped Real

public section

/-! ### Symmetries and Discrete Fourier Decomposition -/

/-- The upper-right Bloch matrix element `w * exp (i * k) + v` is `2π`-periodic in `k`. -/
lemma blochUpper_add_two_pi (v w k : ℝ) :
    blochUpper v w (k + 2 * Real.pi) = blochUpper v w k := by
  rw [blochUpper_def, blochUpper_def,
    show Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (k : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The lower-left Bloch matrix element `w * exp (θ - i * k) + v` is `2π`-periodic in `k`. -/
lemma blochLower_add_two_pi (v w θ k : ℝ) :
    blochLower v w θ (k + 2 * Real.pi) = blochLower v w θ k := by
  rw [blochLower_def, blochLower_def,
    show (θ : ℂ) - Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) =
      ((θ : ℂ) - Complex.I * (k : ℂ)) + (-1 : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The `k`-space Bloch Hamiltonian satisfies `H(k + 2π) = H(k)`. -/
theorem blochHamiltonian_add_two_pi (v w θ k : ℝ) :
    blochHamiltonian v w θ (k + 2 * Real.pi) = blochHamiltonian v w θ k := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blochUpper_add_two_pi, blochLower_add_two_pi]

/-- Sublattice chiral symmetry `{σ_z, H(k)} = 0` of the `k`-space Bloch Hamiltonian. -/
theorem sigmaZ_anticomm_blochHamiltonian (v w θ k : ℝ) :
    Matrix.diagonal ![1, -1] * blochHamiltonian v w θ k +
      blochHamiltonian v w θ k * Matrix.diagonal ![1, -1] = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Discrete Brillouin-zone wave number `k_j = 2π j / N` for `j : Fin N` (`a = 1`). -/
noncomputable def blochWaveNumber (N : ℕ) (j : Fin N) : ℝ :=
  2 * Real.pi * (j : ℝ) / N

lemma blochWaveNumber_def (N : ℕ) (j : Fin N) :
    blochWaveNumber N j = 2 * Real.pi * (j : ℝ) / N := by
  unfold blochWaveNumber; rfl

/-- Discrete Bloch plane-wave state on `N` unit cells with cell spinor `u : Fin 2 → ℂ`. -/
noncomputable def blochPlaneWave (N : ℕ) (j : Fin N) (u : Fin 2 → ℂ) : Fin N ⊕ Fin N → ℂ
  | Sum.inl n =>
      Complex.exp (Complex.I * (blochWaveNumber N j : ℂ) * (n : ℂ)) * u 0 / (Real.sqrt N : ℂ)
  | Sum.inr n =>
      Complex.exp (Complex.I * (blochWaveNumber N j : ℂ) * (n : ℂ)) * u 1 / (Real.sqrt N : ℂ)

@[simp]
lemma blochPlaneWave_inl (N : ℕ) (j : Fin N) (u : Fin 2 → ℂ) (n : Fin N) :
    blochPlaneWave N j u (Sum.inl n) =
      Complex.exp (Complex.I * (blochWaveNumber N j : ℂ) * (n : ℂ)) * u 0 / (Real.sqrt N : ℂ) := by
  unfold blochPlaneWave; rfl

@[simp]
lemma blochPlaneWave_inr (N : ℕ) (j : Fin N) (u : Fin 2 → ℂ) (n : Fin N) :
    blochPlaneWave N j u (Sum.inr n) =
      Complex.exp (Complex.I * (blochWaveNumber N j : ℂ) * (n : ℂ)) * u 1 / (Real.sqrt N : ℂ) := by
  unfold blochPlaneWave; rfl

private lemma fin_pred_phase (N : ℕ) [NeZero N] (j n : Fin N) :
    Complex.exp (Complex.I * (blochWaveNumber N j : ℂ) * ((n - 1 : Fin N) : ℂ)) =
      Complex.exp (-Complex.I * (blochWaveNumber N j : ℂ)) *
        Complex.exp (Complex.I * (blochWaveNumber N j : ℂ) * (n : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← Complex.exp_add]
  by_cases hn : n.1 = 0
  · have hpred : ((n - 1 : Fin N) : ℕ) = N - 1 := by
      rcases N with _ | N'
      · exact absurd rfl (NeZero.ne 0)
      · have hn0 : n = 0 := Fin.ext hn
        subst hn0
        rcases N' with _ | N''
        · simp
        · simp
    rw [show Complex.I * (blochWaveNumber N j : ℂ) * (((n - 1 : Fin N) : ℕ) : ℂ) =
        (-Complex.I * (blochWaveNumber N j : ℂ) +
          Complex.I * (blochWaveNumber N j : ℂ) * ((n : ℕ) : ℂ)) +
          (j : ℤ) * (2 * Real.pi * Complex.I) by
      rw [hpred, Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne N)),
        show ((n : ℕ) : ℂ) = 0 by simp [hn], blochWaveNumber_def]
      push_cast; field_simp [hN]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have hpred : ((n - 1 : Fin N) : ℕ) = n.1 - 1 :=
      Fin.val_sub_one_of_ne_zero (fun h ↦ hn (by simp [h]))
    congr 1; rw [hpred, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]; push_cast; ring

private lemma sshBlockAB_one_eq (N : ℕ) [NeZero N] (v₂ w₁ : ℂ) (n m : Fin N) :
    sshBlockAB N v₂ w₁ 1 n m = (if n = m then v₂ else 0) + (if n = m + 1 then w₁ else 0) := by
  rw [sshBlockAB_apply, add_assoc, one_mul]
  congr 1
  have hiff : (n = m + 1) ↔ (n.1 = m.1 + 1) ∨ (n.1 = 0 ∧ m.1 + 1 = N) := by
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    by_cases hm : m.1 + 1 = N
    · rw [hm, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne m.2 hm)]; omega
  simp only [hiff]
  split_ifs <;> first | (exfalso; omega) | (exfalso; tauto) | abel

private lemma sshBlockBA_one_eq (N : ℕ) [NeZero N] (v₁ w₂ : ℂ) (n m : Fin N) :
    sshBlockBA N v₁ w₂ 1 n m = (if n = m then v₁ else 0) + (if m = n + 1 then w₂ else 0) := by
  rw [sshBlockBA_apply, add_assoc, one_mul]
  congr 1
  have hiff : (m = n + 1) ↔ (m.1 = n.1 + 1) ∨ (n.1 + 1 = N ∧ m.1 = 0) := by
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    by_cases hn : n.1 + 1 = N
    · rw [hn, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne n.2 hn)]; omega
  simp only [hiff]
  split_ifs <;> first | (exfalso; omega) | (exfalso; tauto) | abel

/-- Discrete Bloch plane waves are eigenstates of `T(a)` with eigenvalue `exp (-i * k_j)`. -/
theorem cellShiftOp_mulVec_blochPlaneWave (N : ℕ) [NeZero N] (j : Fin N) (u : Fin 2 → ℂ) :
    cellShiftOp N *ᵥ blochPlaneWave N j u =
      Complex.exp (-Complex.I * (blochWaveNumber N j : ℂ)) • blochPlaneWave N j u := by
  ext x; rcases x with n | n <;>
  · simp only [cellShiftOp_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, ite_mul, one_mul, Pi.smul_apply, smul_eq_mul,
      blochPlaneWave_inl, blochPlaneWave_inr]
    rw [Finset.sum_eq_single (n - 1)
      (fun m _ hm ↦ by
        have hne : ¬ n = m + 1 := fun h ↦ hm (eq_sub_of_add_eq h.symm)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [sub_add_cancel, ↓reduceIte, fin_pred_phase]
    ring

/-- Under periodic boundary conditions (`l = 1`), the real-space SSH Hamiltonian acts on
discrete Bloch plane waves via `blochHamiltonian`. -/
theorem sshHamiltonian_pbc_bloch_action (N : ℕ) [NeZero N] (v w θ : ℝ) (j : Fin N)
    (u : Fin 2 → ℂ) :
    sshHamiltonian N v w θ 1 *ᵥ blochPlaneWave N j u =
      blochPlaneWave N j (blochHamiltonian v w θ (-blochWaveNumber N j) *ᵥ u) := by
  ext x; rcases x with n | n
  · rw [sshHamiltonian_def]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sshHamiltonianGen_zero_zero,
      sshHamiltonianGen_zero_one, zero_mul, Finset.sum_const_zero, zero_add, blochPlaneWave_inl,
      blochPlaneWave_inr, Fin.sum_univ_two, blochHamiltonian_zero_zero,
      blochHamiltonian_zero_one, blochUpper_def, Complex.ofReal_one, sshBlockAB_one_eq]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single (n - 1)
      (fun m _ hm ↦ by
        have hne : ¬ n = m + 1 := fun h ↦ hm (eq_sub_of_add_eq h.symm)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [sub_add_cancel, ↓reduceIte, fin_pred_phase]
    rw [show Complex.I * ((-blochWaveNumber N j : ℝ) : ℂ) =
      -Complex.I * (blochWaveNumber N j : ℂ) by push_cast; ring]
    ring
  · rw [sshHamiltonian_def]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sshHamiltonianGen_one_zero,
      sshHamiltonianGen_one_one, zero_mul, Finset.sum_const_zero, add_zero, blochPlaneWave_inl,
      blochPlaneWave_inr, Fin.sum_univ_two, blochHamiltonian_one_zero, blochHamiltonian_one_one,
      blochLower_def, Complex.ofReal_one, sshBlockBA_one_eq]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsucc : Complex.exp (Complex.I * (blochWaveNumber N j : ℂ) * ((n + 1 : Fin N) : ℂ)) =
        Complex.exp (Complex.I * (blochWaveNumber N j : ℂ)) *
          Complex.exp (Complex.I * (blochWaveNumber N j : ℂ) * (n : ℂ)) := by
      have h := fin_pred_phase N j (n + 1); rw [add_sub_cancel_right] at h
      calc Complex.exp (Complex.I * (blochWaveNumber N j : ℂ) * ((n + 1 : Fin N) : ℂ))
          = Complex.exp (Complex.I * (blochWaveNumber N j : ℂ)) *
              (Complex.exp (-Complex.I * (blochWaveNumber N j : ℂ)) *
                Complex.exp (Complex.I * (blochWaveNumber N j : ℂ) * ((n + 1 : Fin N) : ℂ))) := by
              rw [← mul_assoc, ← Complex.exp_add]; simp
        _ = _ := by rw [← h]
    rw [hsucc, show Complex.exp ((θ : ℂ) - Complex.I * ((-blochWaveNumber N j : ℝ) : ℂ)) =
        Complex.exp (θ : ℂ) * Complex.exp (Complex.I * (blochWaveNumber N j : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring

/-! ### Eigenvalues, Eigenvectors, and Bi-Orthonormality -/

/-- `(bandEnergy v w θ k) ^ 2 = blochUpper v w k * blochLower v w θ k`. -/
theorem bandEnergy_sq (v w θ k : ℝ) :
    (bandEnergy v w θ k) ^ 2 = blochUpper v w k * blochLower v w θ k := by
  rw [bandEnergy_def, Complex.sq_sqrt]

/-- Away from `|w| = v` (with `0 < v`), `blochUpper v w k` is nonzero. -/
theorem blochUpper_ne_zero {v w : ℝ} (hv : 0 < v) (hw : |w| ≠ v) (k : ℝ) :
    blochUpper v w k ≠ 0 := by
  rw [blochUpper_def]; intro h
  have hnorm := congr_arg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hv] at hnorm
  exact hw hnorm

/-- Away from `|w| = v * exp (-θ)` (with `0 < v`), `blochLower v w θ k` is nonzero. -/
theorem blochLower_ne_zero {v w θ : ℝ} (hv : 0 < v) (hw : |w| ≠ v * Real.exp (-θ)) (k : ℝ) :
    blochLower v w θ k ≠ 0 := by
  rw [blochLower_def]; intro h
  have h0 := eq_neg_of_add_eq_zero_left h
  have he : Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) =
      Complex.exp (θ : ℂ) * Complex.exp ((-k : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he, ← mul_assoc] at h0
  have hnorm := congr_arg norm h0
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal,
    Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hv] at hnorm
  exact hw (by
    calc |w| = (|w| * Real.exp θ) * Real.exp (-θ) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = v * Real.exp (-θ) := by rw [hnorm])

/-- `bandEnergy v w θ k` is nonzero whenever both off-diagonal entries are nonzero. -/
theorem bandEnergy_ne_zero {v w θ k : ℝ} (hu : blochUpper v w k ≠ 0)
    (hl : blochLower v w θ k ≠ 0) : bandEnergy v w θ k ≠ 0 := by
  intro h; have hsq := bandEnergy_sq v w θ k
  rw [h, zero_pow (by decide)] at hsq; exact mul_ne_zero hu hl hsq.symm

/-- `leftBlochVec` is a left eigenvector of `blochHamiltonian` with eigenvalue `bandEnergyPM`. -/
theorem leftBlochVec_mul_blochHamiltonian (s : Bool) {v w θ k : ℝ} (lam : ℝ → ℝ)
    (hl : blochLower v w θ k ≠ 0) :
    leftBlochVec s v w θ lam k ᵥ* blochHamiltonian v w θ k =
      bandEnergyPM s v w θ k • leftBlochVec s v w θ lam k := by
  ext j; fin_cases j
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.zero_eta, leftBlochVec_zero,
      leftBlochVec_one, blochHamiltonian_zero_zero, blochHamiltonian_one_zero, Pi.smul_apply,
      smul_eq_mul, bandEnergyPM_def, mul_zero, zero_add]
    rw [mul_assoc (Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)),
      div_mul_cancel₀ _ hl]
    cases s <;> simp <;> ring
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.mk_one, leftBlochVec_zero,
      leftBlochVec_one, blochHamiltonian_zero_one, blochHamiltonian_one_one, Pi.smul_apply,
      smul_eq_mul, bandEnergyPM_def, mul_zero, add_zero]
    let p := Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
    let σ : ℂ := if s then 1 else -1
    have hσ : σ ^ 2 = 1 := by dsimp [σ]; cases s <;> norm_num
    have hE : (if s then bandEnergy v w θ k else -bandEnergy v w θ k) =
        σ * bandEnergy v w θ k := by dsimp [σ]; cases s <;> simp
    change p * blochUpper v w k = (if s then bandEnergy v w θ k else -bandEnergy v w θ k) *
      (p * (σ * bandEnergy v w θ k / blochLower v w θ k))
    rw [hE, show σ * bandEnergy v w θ k * (p * (σ * bandEnergy v w θ k / blochLower v w θ k)) =
      p * ((σ ^ 2 * bandEnergy v w θ k ^ 2) / blochLower v w θ k) by ring,
      hσ, one_mul, bandEnergy_sq, mul_comm (blochUpper v w k), mul_div_cancel_left₀ _ hl]

/-- `rightBlochVec` is a right eigenvector of `blochHamiltonian` with eigenvalue `bandEnergyPM`. -/
theorem blochHamiltonian_mulVec_rightBlochVec (s : Bool) {v w θ k : ℝ} (lam : ℝ → ℝ)
    (hu : blochUpper v w k ≠ 0) :
    blochHamiltonian v w θ k *ᵥ rightBlochVec s v w θ lam k =
      bandEnergyPM s v w θ k • rightBlochVec s v w θ lam k := by
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, rightBlochVec_zero,
      rightBlochVec_one, blochHamiltonian_zero_zero, blochHamiltonian_zero_one, Pi.smul_apply,
      smul_eq_mul, bandEnergyPM_def, zero_mul, zero_add]
    calc blochUpper v w k *
          ((Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
            ((if s then (1 : ℂ) else -1) * bandEnergy v w θ k / blochUpper v w k))
        = (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
            ((if s then (1 : ℂ) else -1) * bandEnergy v w θ k) *
            (blochUpper v w k / blochUpper v w k) := by ring
      _ = (if s then bandEnergy v w θ k else -bandEnergy v w θ k) *
            (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) := by
          rw [div_self hu, mul_one]; cases s <;> simp <;> ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, rightBlochVec_zero,
      rightBlochVec_one, blochHamiltonian_one_zero, blochHamiltonian_one_one, Pi.smul_apply,
      smul_eq_mul, bandEnergyPM_def, zero_mul, add_zero]
    let p := Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
    let σ : ℂ := if s then 1 else -1
    have hσ : σ ^ 2 = 1 := by dsimp [σ]; cases s <;> norm_num
    have hE : (if s then bandEnergy v w θ k else -bandEnergy v w θ k) =
        σ * bandEnergy v w θ k := by dsimp [σ]; cases s <;> simp
    change blochLower v w θ k * p = (if s then bandEnergy v w θ k else -bandEnergy v w θ k) *
      (p * (σ * bandEnergy v w θ k / blochUpper v w k))
    rw [hE, show σ * bandEnergy v w θ k * (p * (σ * bandEnergy v w θ k / blochUpper v w k)) =
      p * ((σ ^ 2 * bandEnergy v w θ k ^ 2) / blochUpper v w k) by ring,
      hσ, one_mul, bandEnergy_sq, mul_div_cancel_left₀ _ hu, mul_comm]

private lemma blochPref_mul (lam : ℝ → ℝ) (k : ℝ) :
    (Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
      (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hexp :
      Complex.exp (Complex.I * (lam k : ℂ)) * Complex.exp (-Complex.I * (lam k : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc _ = (Complex.exp (Complex.I * (lam k : ℂ)) * Complex.exp (-Complex.I * (lam k : ℂ))) /
          ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by ring
    _ = 1 / 2 := by rw [hexp, hsqrt]

/-- Bi-orthonormal normalization `Φ_±(k) · Ψ_±(k) = 1`. -/
theorem biorthDot_left_right_same (s : Bool) {v w θ k : ℝ} (lam : ℝ → ℝ)
    (hu : blochUpper v w k ≠ 0) (hl : blochLower v w θ k ≠ 0) :
    biorthDot (leftBlochVec s v w θ lam k) (rightBlochVec s v w θ lam k) = 1 := by
  rw [biorthDot_apply, leftBlochVec_zero, leftBlochVec_one, rightBlochVec_zero, rightBlochVec_one]
  let σ : ℂ := if s then 1 else -1
  have hσ : σ ^ 2 = 1 := by dsimp [σ]; cases s <;> norm_num
  have hterm : (σ * bandEnergy v w θ k / blochLower v w θ k) *
      (σ * bandEnergy v w θ k / blochUpper v w k) = 1 := by
    rw [div_mul_div_comm, show (σ * bandEnergy v w θ k) * (σ * bandEnergy v w θ k) =
      σ ^ 2 * bandEnergy v w θ k ^ 2 by ring, hσ, one_mul, bandEnergy_sq,
      mul_comm (blochUpper v w k), div_self (mul_ne_zero hl hu)]
  calc _ = ((Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
          (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ))) *
          (1 + (σ * bandEnergy v w θ k / blochLower v w θ k) *
            (σ * bandEnergy v w θ k / blochUpper v w k)) := by dsimp [σ]; ring
    _ = 1 := by rw [blochPref_mul, hterm]; norm_num

/-- Bi-orthonormal orthogonality `Φ_∓(k) · Ψ_±(k) = 0`. -/
theorem biorthDot_left_right_opp (s : Bool) {v w θ k : ℝ} (lam : ℝ → ℝ)
    (hu : blochUpper v w k ≠ 0) (hl : blochLower v w θ k ≠ 0) :
    biorthDot (leftBlochVec (!s) v w θ lam k) (rightBlochVec s v w θ lam k) = 0 := by
  rw [biorthDot_apply, leftBlochVec_zero, leftBlochVec_one, rightBlochVec_zero, rightBlochVec_one]
  let σ : ℂ := if s then 1 else -1
  have hσ : (if (!s) then (1 : ℂ) else -1) = -σ := by dsimp [σ]; cases s <;> simp
  have hσ2 : σ ^ 2 = 1 := by dsimp [σ]; cases s <;> norm_num
  have hterm : (-σ * bandEnergy v w θ k / blochLower v w θ k) *
      (σ * bandEnergy v w θ k / blochUpper v w k) = -1 := by
    rw [div_mul_div_comm, show (-σ * bandEnergy v w θ k) * (σ * bandEnergy v w θ k) =
      -(σ ^ 2 * bandEnergy v w θ k ^ 2) by ring, hσ2, one_mul, bandEnergy_sq, neg_div,
      mul_comm (blochUpper v w k), div_self (mul_ne_zero hl hu)]
  calc _ = ((Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
          (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ))) *
          (1 + (-σ * bandEnergy v w θ k / blochLower v w θ k) *
            (σ * bandEnergy v w θ k / blochUpper v w k)) := by rw [hσ]; dsimp [σ]; ring
    _ = 0 := by rw [blochPref_mul, hterm]; norm_num

/-! ### Cylinder vs. Möbius Strip Topology Across the Three Phases -/

private lemma blochProduct_re_im (v w θ k : ℝ) :
    (blochUpper v w k * blochLower v w θ k).re =
        w ^ 2 * Real.exp θ + v ^ 2 + v * w * (1 + Real.exp θ) * Real.cos k ∧
      (blochUpper v w k * blochLower v w θ k).im =
        v * w * (1 - Real.exp θ) * Real.sin k := by
  rw [blochUpper_def, blochLower_def, mul_comm Complex.I (k : ℂ),
    show (θ : ℂ) - (k : ℂ) * Complex.I = (θ : ℂ) + ((-k : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_add, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
  simp only [Real.cos_neg, Real.sin_neg, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_im, add_im]
  exact ⟨by linear_combination w ^ 2 * Real.exp θ * Real.sin_sq_add_cos_sq k, by ring⟩

/-- In both insulator regimes (`|w| < v * exp (-θ)` or `v < |w|`), `blochUpper * blochLower`
remains in `Complex.slitPlane` for all `k`. -/
theorem blochProduct_mem_slitPlane_insulator {v w θ : ℝ} (hv : 0 < v) (hθ : 0 ≤ θ)
    (hins : |w| < v * Real.exp (-θ) ∨ v < |w|) (k : ℝ) :
    blochUpper v w k * blochLower v w θ k ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  rcases blochProduct_re_im v w θ k with ⟨hre, him⟩
  by_cases him0 : (blochUpper v w k * blochLower v w θ k).im ≠ 0
  · exact Or.inr him0
  · left; push Not at him0; rw [him] at him0; rw [hre]
    by_cases hw0 : w = 0
    · subst hw0; nlinarith [sq_pos_of_pos hv]
    · by_cases hθ0 : θ = 0
      · subst hθ0; rw [Real.exp_zero]
        have hne : |w| ≠ v := by
          rcases hins with h1 | h2
          · rw [neg_zero, Real.exp_zero, mul_one] at h1; exact ne_of_lt h1
          · exact ne_of_gt h2
        have hcos1 := Real.neg_one_le_cos k
        have hcos2 := Real.cos_le_one k
        have habs : -(v * |w|) ≤ v * w * Real.cos k := by
          rcases le_or_gt 0 w with hw | hw
          · rw [abs_of_nonneg hw]; nlinarith [mul_nonneg hv.le hw]
          · rw [abs_of_neg hw]
            have hvw : 0 ≤ -(v * w) * (1 - Real.cos k) :=
              mul_nonneg (by nlinarith) (by linarith)
            nlinarith
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), sq_abs w]
      · have hexp1 : 1 < Real.exp θ := Real.one_lt_exp_iff.mpr (lt_of_le_of_ne hθ (Ne.symm hθ0))
        have hsin : Real.sin k = 0 := by
          rcases mul_eq_zero.mp him0 with h1 | h2
          · rcases mul_eq_zero.mp h1 with h11 | h12
            · rcases mul_eq_zero.mp h11 with hv0 | hw0'
              · linarith
              · exact absurd hw0' hw0
            · linarith
          · exact h2
        have hcos_cases : Real.cos k = 1 ∨ Real.cos k = -1 :=
          sq_eq_one_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq k, hsin])
        have sign_agree : ∀ u : ℝ, (|u| < v * Real.exp (-θ) ∨ v < |u|) →
            (u + v) * (u * Real.exp θ + v) > 0 := by
          intro u hu; rcases hu with h1 | h2
          · have hu1 : |u| < v := by
              have hexp_le : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); nlinarith
            have hu2 : |u * Real.exp θ| < v := by
              rw [abs_mul, abs_of_pos (Real.exp_pos θ)]
              calc |u| * Real.exp θ < (v * Real.exp (-θ)) * Real.exp θ :=
                    mul_lt_mul_of_pos_right h1 (Real.exp_pos θ)
                _ = v := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            exact mul_pos (by linarith [(abs_lt.mp hu1).1]) (by linarith [(abs_lt.mp hu2).1])
          · have hexp_ge : 1 ≤ Real.exp θ := Real.one_le_exp hθ
            rcases lt_abs.mp h2 with hpos | hneg
            · exact mul_pos (by linarith) (by nlinarith)
            · exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
        rcases hcos_cases with hc | hc
        · rw [show w ^ 2 * Real.exp θ + v ^ 2 + v * w * (1 + Real.exp θ) * Real.cos k =
            (w + v) * (w * Real.exp θ + v) by rw [hc]; ring]; exact sign_agree w hins
        · rw [show w ^ 2 * Real.exp θ + v ^ 2 + v * w * (1 + Real.exp θ) * Real.cos k =
            (-w + v) * ((-w) * Real.exp θ + v) by rw [hc]; ring]
          exact sign_agree (-w) (by simpa [abs_neg] using hins)

private lemma contDiff_exp_complex : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
  Complex.contDiff_exp (𝕜 := ℝ) (n := (⊤ : ℕ∞))

private lemma contDiff_blochUpper (v w : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (blochUpper v w) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun k : ℝ ↦
      (w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) + (v : ℂ) :=
    (contDiff_const.mul (contDiff_exp_complex.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))).add contDiff_const
  rwa [show (fun k : ℝ ↦ (w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) + (v : ℂ)) =
    blochUpper v w from funext fun k ↦ (blochUpper_def v w k).symm] at h

private lemma contDiff_blochLower (v w θ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (blochLower v w θ) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun k : ℝ ↦
      (w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) + (v : ℂ) :=
    (contDiff_const.mul (contDiff_exp_complex.comp
      (contDiff_const.sub (contDiff_const.mul Complex.ofRealCLM.contDiff)))).add contDiff_const
  rwa [show (fun k : ℝ ↦ (w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) + (v : ℂ)) =
    blochLower v w θ from funext fun k ↦ (blochLower_def v w θ k).symm] at h

private lemma contDiff_sqrt_slitPlane {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hslit : ∀ k, f k ∈ Complex.slitPlane) :
    ContDiff ℝ (⊤ : ℕ∞) fun k ↦ Complex.sqrt (f k) := by
  have han : AnalyticOnNhd ℂ Complex.sqrt Complex.slitPlane :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (Complex.hasDerivAt_sqrt hz).differentiableAt.differentiableWithinAt)
      Complex.isOpen_slitPlane
  refine contDiff_iff_contDiffAt.mpr fun k ↦ ?_
  have hca : ContDiffAt ℂ (⊤ : ℕ∞) Complex.sqrt (f k) :=
    AnalyticAt.contDiffAt (𝕜 := ℂ) (n := (⊤ : ℕ∞)) (han (f k) (hslit k))
  exact (hca.restrict_scalars ℝ).comp k hf.contDiffAt

/-- In both insulator regimes, `bandEnergy v w θ` is smooth (`ContDiff ℝ (⊤ : ℕ∞)`) on `ℝ`. -/
theorem bandEnergy_contDiff_insulator {v w θ : ℝ} (hv : 0 < v) (hθ : 0 ≤ θ)
    (hins : |w| < v * Real.exp (-θ) ∨ v < |w|) :
    ContDiff ℝ (⊤ : ℕ∞) (bandEnergy v w θ) := by
  have h := contDiff_sqrt_slitPlane ((contDiff_blochUpper v w).mul (contDiff_blochLower v w θ))
    (blochProduct_mem_slitPlane_insulator hv hθ hins)
  rwa [show (fun k ↦ Complex.sqrt (blochUpper v w k * blochLower v w θ k)) =
    bandEnergy v w θ from funext fun k ↦ (bandEnergy_def v w θ k).symm] at h

/-- The principal band energy `E(k)` is `2π`-periodic in `k`. -/
theorem bandEnergy_add_two_pi (v w θ k : ℝ) :
    bandEnergy v w θ (k + 2 * Real.pi) = bandEnergy v w θ k := by
  rw [bandEnergy_def, bandEnergy_def, blochUpper_add_two_pi, blochLower_add_two_pi]

/-- Both complex energy bands `±E(k)` are `2π`-periodic in `k` (cylinder band topology). -/
theorem bandEnergyPM_add_two_pi (s : Bool) (v w θ k : ℝ) :
    bandEnergyPM s v w θ (k + 2 * Real.pi) = bandEnergyPM s v w θ k := by
  rw [bandEnergyPM_def, bandEnergyPM_def, bandEnergy_add_two_pi]

/-- In both insulator phases, the spectrum has a strict real-part band gap `0 < (E(k)).re`. -/
theorem bandEnergy_re_pos_insulator {v w θ : ℝ} (hv : 0 < v) (hθ : 0 ≤ θ)
    (hins : |w| < v * Real.exp (-θ) ∨ v < |w|) (k : ℝ) : 0 < (bandEnergy v w θ k).re := by
  rw [bandEnergy_def]
  exact (Complex.sqrt_re_pos_iff _).mpr (blochProduct_mem_slitPlane_insulator hv hθ hins k)

private lemma blochPref_norm (lam : ℝ → ℝ) (x : ℝ) :
    ‖Complex.exp (-Complex.I * (lam x : ℂ)) / (Real.sqrt 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
  rw [norm_div, show -Complex.I * (lam x : ℂ) = ((-lam x : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Right Bloch eigenvector component norms are `2π`-periodic (cylinder state-space topology). -/
theorem rightBlochVec_normSq_add_two_pi (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ)
    (j : Fin 2) :
    ‖rightBlochVec s v w θ lam (k + 2 * Real.pi) j‖ ^ 2 =
      ‖rightBlochVec s v w θ lam k j‖ ^ 2 := by
  fin_cases j
  · simp only [Fin.zero_eta, rightBlochVec_zero, blochPref_norm]
  · simp only [Fin.mk_one, rightBlochVec_one, norm_mul, blochPref_norm, bandEnergy_add_two_pi,
      blochUpper_add_two_pi]

private lemma blochPref_pos_norm (lam : ℝ → ℝ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (lam x : ℂ)) / (Real.sqrt 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
  rw [norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Left Bloch eigenvector component norms are `2π`-periodic (cylinder state-space topology,
Section 2.1, line 107 of `DrivenNonHerSSH7.tex`). -/
theorem leftBlochVec_normSq_add_two_pi (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ)
    (j : Fin 2) :
    ‖leftBlochVec s v w θ lam (k + 2 * Real.pi) j‖ ^ 2 =
      ‖leftBlochVec s v w θ lam k j‖ ^ 2 := by
  fin_cases j
  · simp only [Fin.zero_eta, leftBlochVec_zero, blochPref_pos_norm]
  · simp only [Fin.mk_one, leftBlochVec_one, norm_mul, blochPref_pos_norm, bandEnergy_add_two_pi,
      blochLower_add_two_pi]

/-! ### Möbius Strip Band Topology in the Metallic Phase -/

/-- Smooth analytic continuation branch of the complex band energy in the Möbius metallic regime
`v * exp (-θ) < |w| < v`, exchanging signs every `2π` and returning after `4π`. -/
noncomputable def mobiusBandEnergy (v w θ k : ℝ) : ℂ :=
  Complex.sqrt (blochUpper v w k) * ((Real.sqrt (|w| * Real.exp θ) : ℂ) *
    (if 0 ≤ w then (1 : ℂ) else Complex.I) *
    Complex.exp (-Complex.I * (k : ℂ) / 2) *
    Complex.sqrt (1 + ((v * Real.exp (-θ) / w : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ))))

/-- Left Möbius Bloch eigenvector `Φ_±(k)` using the analytic continuation branch. -/
noncomputable def mobiusLeftVec (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) : Fin 2 → ℂ :=
  let pref := Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
  let sign : ℂ := if s then 1 else -1
  fun j ↦ match j with
    | 0 => pref
    | 1 => pref * (sign * mobiusBandEnergy v w θ k / blochLower v w θ k)

/-- Right Möbius Bloch eigenvector `Ψ_±(k)` using the analytic continuation branch. -/
noncomputable def mobiusRightVec (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) : Fin 2 → ℂ :=
  let pref := Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
  let sign : ℂ := if s then 1 else -1
  fun j ↦ match j with
    | 0 => pref
    | 1 => pref * (sign * mobiusBandEnergy v w θ k / blochUpper v w k)

@[simp]
lemma mobiusLeftVec_zero (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) :
    mobiusLeftVec s v w θ lam k 0 = Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ) := by
  unfold mobiusLeftVec; rfl

@[simp]
lemma mobiusLeftVec_one (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) :
    mobiusLeftVec s v w θ lam k 1 =
      (Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
        ((if s then (1 : ℂ) else -1) * mobiusBandEnergy v w θ k / blochLower v w θ k) := by
  unfold mobiusLeftVec; rfl

@[simp]
lemma mobiusRightVec_zero (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) :
    mobiusRightVec s v w θ lam k 0 =
      Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ) := by
  unfold mobiusRightVec; rfl

@[simp]
lemma mobiusRightVec_one (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) :
    mobiusRightVec s v w θ lam k 1 =
      (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
        ((if s then (1 : ℂ) else -1) * mobiusBandEnergy v w θ k / blochUpper v w k) := by
  unfold mobiusRightVec; rfl

private lemma mobius_w_ne_zero {v w θ : ℝ} (hv : 0 < v) (hlow : v * Real.exp (-θ) < |w|) :
    w ≠ 0 :=
  abs_ne_zero.mp (ne_of_gt (lt_trans (mul_pos hv (Real.exp_pos _)) hlow))

/-- In the Möbius metallic regime `v * exp (-θ) < |w|`, `(mobiusBandEnergy v w θ k) ^ 2`
equals `blochUpper v w k * blochLower v w θ k`. -/
theorem mobiusBandEnergy_sq {v w θ : ℝ} (hv : 0 < v) (hlow : v * Real.exp (-θ) < |w|) (k : ℝ) :
    mobiusBandEnergy v w θ k ^ 2 = blochUpper v w k * blochLower v w θ k := by
  have hw0 := mobius_w_ne_zero hv hlow
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0
  have hsignw : ((Real.sqrt (|w| * Real.exp θ) : ℂ) * (if 0 ≤ w then (1 : ℂ) else Complex.I)) ^ 2 =
      (w : ℂ) * Complex.exp (θ : ℂ) := by
    rw [mul_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (mul_nonneg (abs_nonneg w) (Real.exp_nonneg θ))]
    by_cases hw : 0 ≤ w
    · simp only [hw, ↓reduceIte, abs_of_nonneg hw, one_pow, mul_one, Complex.ofReal_mul,
        Complex.ofReal_exp]
    · have hw' : w < 0 := lt_of_not_ge hw
      simp only [hw, ↓reduceIte, abs_of_neg hw', Complex.I_sq, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_exp]
      ring
  rw [mobiusBandEnergy, mul_pow, mul_pow, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt,
    hsignw, ← Complex.exp_nat_mul, blochLower_def,
    show Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) =
      Complex.exp (θ : ℂ) * Complex.exp (-Complex.I * (k : ℂ)) by
      rw [← Complex.exp_add]; congr 1; ring]
  have he1 : Complex.exp ((2 : ℕ) * (-Complex.I * (k : ℂ) / 2)) *
      Complex.exp (Complex.I * (k : ℂ)) = 1 := by
    rw [← Complex.exp_add,
      show (2 : ℕ) * (-Complex.I * (k : ℂ) / 2) + Complex.I * (k : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero]
  have he2 : Complex.exp ((2 : ℕ) * (-Complex.I * (k : ℂ) / 2)) =
      Complex.exp (-Complex.I * (k : ℂ)) := by congr 1; push_cast; ring
  have heθ : Complex.exp (θ : ℂ) * Complex.exp (-(θ : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hmid : (w : ℂ) * Complex.exp (θ : ℂ) *
      Complex.exp ((2 : ℕ) * (-Complex.I * (k : ℂ) / 2)) *
      (1 + ((v * Real.exp (-θ) / w : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ))) =
    (w : ℂ) * Complex.exp (θ : ℂ) * Complex.exp ((2 : ℕ) * (-Complex.I * (k : ℂ) / 2)) +
      (v : ℂ) * (Complex.exp (θ : ℂ) * Complex.exp (-(θ : ℂ))) *
        (Complex.exp ((2 : ℕ) * (-Complex.I * (k : ℂ) / 2)) *
          Complex.exp (Complex.I * (k : ℂ))) := by
    push_cast; field_simp [hwC]
  push_cast at hmid ⊢
  rw [hmid]; push_cast at he1 he2; rw [he1, he2, heθ]; ring

/-- `mobiusLeftVec` is a left eigenvector of `blochHamiltonian` with eigenvalue
`±mobiusBandEnergy`. -/
theorem mobiusLeftVec_mul_blochHamiltonian (s : Bool) {v w θ k : ℝ} (hv : 0 < v)
    (hlow : v * Real.exp (-θ) < |w|) (lam : ℝ → ℝ) :
    mobiusLeftVec s v w θ lam k ᵥ* blochHamiltonian v w θ k =
      ((if s then (1 : ℂ) else -1) * mobiusBandEnergy v w θ k) •
        mobiusLeftVec s v w θ lam k := by
  have hl := blochLower_ne_zero hv hlow.ne' k
  ext j; fin_cases j
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.zero_eta, mobiusLeftVec_zero,
      mobiusLeftVec_one, blochHamiltonian_zero_zero, blochHamiltonian_one_zero, Pi.smul_apply,
      smul_eq_mul, mul_zero, zero_add]
    rw [mul_assoc (Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)),
      div_mul_cancel₀ _ hl]
    ring
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.mk_one, mobiusLeftVec_zero,
      mobiusLeftVec_one, blochHamiltonian_zero_one, blochHamiltonian_one_one, Pi.smul_apply,
      smul_eq_mul, mul_zero, add_zero]
    let p := Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
    let σ : ℂ := if s then 1 else -1
    have hσ : σ ^ 2 = 1 := by dsimp [σ]; cases s <;> norm_num
    change p * blochUpper v w k = (σ * mobiusBandEnergy v w θ k) *
      (p * (σ * mobiusBandEnergy v w θ k / blochLower v w θ k))
    rw [show (σ * mobiusBandEnergy v w θ k) *
        (p * (σ * mobiusBandEnergy v w θ k / blochLower v w θ k)) =
      p * ((σ ^ 2 * mobiusBandEnergy v w θ k ^ 2) / blochLower v w θ k) by ring,
      hσ, one_mul, mobiusBandEnergy_sq hv hlow k, mul_comm (blochUpper v w k),
      mul_div_cancel_left₀ _ hl]

/-- `mobiusRightVec` is a right eigenvector of `blochHamiltonian` with eigenvalue
`±mobiusBandEnergy`. -/
theorem blochHamiltonian_mulVec_mobiusRightVec (s : Bool) {v w θ k : ℝ} (hv : 0 < v)
    (hlow : v * Real.exp (-θ) < |w|) (hhigh : |w| < v) (lam : ℝ → ℝ) :
    blochHamiltonian v w θ k *ᵥ mobiusRightVec s v w θ lam k =
      ((if s then (1 : ℂ) else -1) * mobiusBandEnergy v w θ k) •
        mobiusRightVec s v w θ lam k := by
  have hu := blochUpper_ne_zero hv hhigh.ne k
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, mobiusRightVec_zero,
      mobiusRightVec_one, blochHamiltonian_zero_zero, blochHamiltonian_zero_one, Pi.smul_apply,
      smul_eq_mul, zero_mul, zero_add]
    calc blochUpper v w k *
          ((Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
            ((if s then (1 : ℂ) else -1) * mobiusBandEnergy v w θ k / blochUpper v w k))
        = (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
            ((if s then (1 : ℂ) else -1) * mobiusBandEnergy v w θ k) *
            (blochUpper v w k / blochUpper v w k) := by ring
      _ = ((if s then (1 : ℂ) else -1) * mobiusBandEnergy v w θ k) *
            (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) := by
          rw [div_self hu, mul_one]; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, mobiusRightVec_zero,
      mobiusRightVec_one, blochHamiltonian_one_zero, blochHamiltonian_one_one, Pi.smul_apply,
      smul_eq_mul, zero_mul, add_zero]
    let p := Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
    let σ : ℂ := if s then 1 else -1
    have hσ : σ ^ 2 = 1 := by dsimp [σ]; cases s <;> norm_num
    change blochLower v w θ k * p = (σ * mobiusBandEnergy v w θ k) *
      (p * (σ * mobiusBandEnergy v w θ k / blochUpper v w k))
    rw [show (σ * mobiusBandEnergy v w θ k) *
        (p * (σ * mobiusBandEnergy v w θ k / blochUpper v w k)) =
      p * ((σ ^ 2 * mobiusBandEnergy v w θ k ^ 2) / blochUpper v w k) by ring,
      hσ, one_mul, mobiusBandEnergy_sq hv hlow k, mul_div_cancel_left₀ _ hu, mul_comm]

/-- Bi-orthonormal normalization `Φ_±(k) · Ψ_±(k) = 1` for Möbius eigenstates. -/
theorem biorthDot_mobius_same (s : Bool) {v w θ k : ℝ} (hv : 0 < v)
    (hlow : v * Real.exp (-θ) < |w|) (hhigh : |w| < v) (lam : ℝ → ℝ) :
    biorthDot (mobiusLeftVec s v w θ lam k) (mobiusRightVec s v w θ lam k) = 1 := by
  have hu := blochUpper_ne_zero hv hhigh.ne k
  have hl := blochLower_ne_zero hv hlow.ne' k
  rw [biorthDot_apply, mobiusLeftVec_zero, mobiusLeftVec_one, mobiusRightVec_zero,
    mobiusRightVec_one]
  let σ : ℂ := if s then 1 else -1
  have hσ : σ ^ 2 = 1 := by dsimp [σ]; cases s <;> norm_num
  have hterm : (σ * mobiusBandEnergy v w θ k / blochLower v w θ k) *
      (σ * mobiusBandEnergy v w θ k / blochUpper v w k) = 1 := by
    rw [div_mul_div_comm, show (σ * mobiusBandEnergy v w θ k) * (σ * mobiusBandEnergy v w θ k) =
      σ ^ 2 * mobiusBandEnergy v w θ k ^ 2 by ring, hσ, one_mul, mobiusBandEnergy_sq hv hlow k,
      mul_comm (blochUpper v w k), div_self (mul_ne_zero hl hu)]
  calc _ = ((Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
          (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ))) *
          (1 + (σ * mobiusBandEnergy v w θ k / blochLower v w θ k) *
            (σ * mobiusBandEnergy v w θ k / blochUpper v w k)) := by dsimp [σ]; ring
    _ = 1 := by rw [blochPref_mul, hterm]; norm_num

private lemma circle_shift_re_pos {a b : ℝ} (ha : |b| < a) (k : ℝ) :
    0 < ((a : ℂ) + (b : ℂ) * Complex.exp (Complex.I * (k : ℂ))).re := by
  rw [mul_comm Complex.I (k : ℂ), Complex.exp_ofReal_mul_I]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    zero_mul, add_zero]
  have hcos1 := Real.neg_one_le_cos k
  have hcos2 := Real.cos_le_one k
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb] at ha; nlinarith
  · rw [abs_of_neg hb] at ha; nlinarith

/-- In the Möbius metallic regime `v * exp (-θ) < |w| < v`, `mobiusBandEnergy v w θ` is smooth
(`ContDiff ℝ (⊤ : ℕ∞)`) on `ℝ`. -/
theorem mobiusBandEnergy_contDiff {v w θ : ℝ} (hv : 0 < v) (hlow : v * Real.exp (-θ) < |w|)
    (hhigh : |w| < v) : ContDiff ℝ (⊤ : ℕ∞) (mobiusBandEnergy v w θ) := by
  have hw0 := mobius_w_ne_zero hv hlow
  have hexpC : ContDiff ℝ (⊤ : ℕ∞) fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ)) :=
    contDiff_exp_complex.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hs1 := contDiff_sqrt_slitPlane (contDiff_blochUpper v w) fun k ↦ by
    rw [Complex.slitPlane_eq_union]; left
    simpa [blochUpper_def, add_comm] using circle_shift_re_pos (a := v) (b := w) hhigh k
  let r : ℝ := v * Real.exp (-θ) / w
  have hr : |r| < 1 := by
    rw [abs_div, abs_of_pos (mul_pos hv (Real.exp_pos _)), div_lt_one (abs_pos.mpr hw0)]
    exact hlow
  have hs2 := contDiff_sqrt_slitPlane (contDiff_const.add (contDiff_const.mul hexpC)) fun k ↦ by
    rw [Complex.slitPlane_eq_union]; left; exact circle_shift_re_pos hr k
  have hexp : ContDiff ℝ (⊤ : ℕ∞) fun k : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) / 2) :=
    contDiff_exp_complex.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const 2)
  exact hs1.mul ((((contDiff_const.mul contDiff_const).mul hexp)).mul hs2)

/-- Advancing `k` by `2π` negates `mobiusBandEnergy` (`E_-(k + 2π) = E_+(k)`). -/
theorem mobiusBandEnergy_add_two_pi (v w θ k : ℝ) :
    mobiusBandEnergy v w θ (k + 2 * Real.pi) = -mobiusBandEnergy v w θ k := by
  rw [mobiusBandEnergy, mobiusBandEnergy, blochUpper_add_two_pi,
    show Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (k : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
    show -Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) / 2 =
      (-Complex.I * (k : ℂ) / 2) - Real.pi * Complex.I by push_cast; ring,
    Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

/-- Advancing `k` by `4π` restores `mobiusBandEnergy` (`4π`-periodicity on the Möbius cover). -/
theorem mobiusBandEnergy_add_four_pi (v w θ k : ℝ) :
    mobiusBandEnergy v w θ (k + 4 * Real.pi) = mobiusBandEnergy v w θ k := by
  rw [show k + 4 * Real.pi = (k + 2 * Real.pi) + 2 * Real.pi by ring,
    mobiusBandEnergy_add_two_pi, mobiusBandEnergy_add_two_pi, neg_neg]

private lemma ofReal_sqrt_eq {x : ℝ} (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) = Complex.sqrt (x : ℂ) := by
  have hsq : (Complex.sqrt (x : ℂ)) ^ 2 = (x : ℂ) := Complex.sq_sqrt (x : ℂ)
  have hre : (Complex.sqrt (x : ℂ)).re = Real.sqrt x := Complex.re_sqrt_ofReal
  have him2 : (Complex.sqrt (x : ℂ)).im ^ 2 = 0 := by
    have h := congr_arg Complex.re hsq
    simp only [sq, mul_re, hre, Complex.ofReal_re] at h
    nlinarith [Real.sq_sqrt hx]
  exact Complex.ext hre.symm (sq_eq_zero_iff.mp him2).symm

/-- At `k = π` in the Möbius metallic regime `v * exp (-θ) < w < v`,
`(mobiusBandEnergy v w θ π).re = 0`. -/
theorem mobiusBandEnergy_pi_re_eq_zero {v w θ : ℝ} (hv : 0 < v) (hlow : v * Real.exp (-θ) < w)
    (hhigh : w < v) : (mobiusBandEnergy v w θ Real.pi).re = 0 := by
  have hw : 0 < w := lt_trans (mul_pos hv (Real.exp_pos _)) hlow
  rw [mobiusBandEnergy, ite_eq_left_iff.mpr (fun h ↦ absurd hw.le h), abs_of_pos hw, mul_one,
    blochUpper_def, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
    show -Complex.I * (Real.pi : ℂ) / 2 = -(Real.pi / 2 * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I,
    show (w : ℂ) * (-1) + (v : ℂ) = ((v - w : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) + ((v * Real.exp (-θ) / w : ℝ) : ℂ) * (-1) =
      ((1 - v * Real.exp (-θ) / w : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_sqrt_eq (by linarith : 0 ≤ v - w),
    ← ofReal_sqrt_eq (by rw [sub_nonneg, div_le_one hw]; exact hlow.le)]
  simp only [mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- Right Möbius eigenvector component norms exchange bands after `2π`. -/
theorem mobiusRightVec_normSq_add_two_pi (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ)
    (j : Fin 2) :
    ‖mobiusRightVec s v w θ lam (k + 2 * Real.pi) j‖ ^ 2 =
      ‖mobiusRightVec (!s) v w θ lam k j‖ ^ 2 := by
  fin_cases j
  · simp only [Fin.zero_eta, mobiusRightVec_zero, blochPref_norm]
  · simp only [Fin.mk_one, mobiusRightVec_one, norm_mul, blochPref_norm,
      mobiusBandEnergy_add_two_pi, blochUpper_add_two_pi]
    cases s <;> simp

/-- Right Möbius eigenvector component norms return to their initial values after `4π`. -/
theorem mobiusRightVec_normSq_add_four_pi (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ)
    (j : Fin 2) :
    ‖mobiusRightVec s v w θ lam (k + 4 * Real.pi) j‖ ^ 2 =
      ‖mobiusRightVec s v w θ lam k j‖ ^ 2 := by
  rw [show k + 4 * Real.pi = (k + 2 * Real.pi) + 2 * Real.pi by ring,
    mobiusRightVec_normSq_add_two_pi, mobiusRightVec_normSq_add_two_pi, Bool.not_not]

/-- After one `2π` circuit in the Möbius metallic regime (with `lam (2π) = lam 0`),
`Φ_±(0) · Ψ_±(2π) = 0`. -/
theorem biorthDot_mobiusLeft_zero_mobiusRight_two_pi (s : Bool) {v w θ : ℝ} (hv : 0 < v)
    (hlow : v * Real.exp (-θ) < |w|) (hhigh : |w| < v) (lam : ℝ → ℝ)
    (hlam : lam (2 * Real.pi) = lam 0) :
    biorthDot (mobiusLeftVec s v w θ lam 0) (mobiusRightVec s v w θ lam (2 * Real.pi)) = 0 := by
  have hu := blochUpper_ne_zero hv hhigh.ne 0
  have hl := blochLower_ne_zero hv hlow.ne' 0
  rw [biorthDot_apply, mobiusLeftVec_zero, mobiusLeftVec_one, mobiusRightVec_zero,
    mobiusRightVec_one, hlam, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring,
    mobiusBandEnergy_add_two_pi, blochUpper_add_two_pi]
  let σ : ℂ := if s then 1 else -1
  have hσ2 : σ ^ 2 = 1 := by dsimp [σ]; cases s <;> norm_num
  have hterm : (σ * mobiusBandEnergy v w θ 0 / blochLower v w θ 0) *
      (σ * -mobiusBandEnergy v w θ 0 / blochUpper v w 0) = -1 := by
    rw [div_mul_div_comm, show (σ * mobiusBandEnergy v w θ 0) * (σ * -mobiusBandEnergy v w θ 0) =
      -(σ ^ 2 * mobiusBandEnergy v w θ 0 ^ 2) by ring, hσ2, one_mul,
      mobiusBandEnergy_sq hv hlow 0, neg_div, mul_comm (blochUpper v w 0),
      div_self (mul_ne_zero hl hu)]
  calc _ = ((Complex.exp (Complex.I * (lam 0 : ℂ)) / (Real.sqrt 2 : ℂ)) *
          (Complex.exp (-Complex.I * (lam 0 : ℂ)) / (Real.sqrt 2 : ℂ))) *
          (1 + (σ * mobiusBandEnergy v w θ 0 / blochLower v w θ 0) *
            (σ * -mobiusBandEnergy v w θ 0 / blochUpper v w 0)) := by dsimp [σ]; ring
    _ = 0 := by rw [blochPref_mul, hterm]; norm_num

/-! ### Gauge Invariance and Quantized Pancharatnam–Zak Geometric Phases -/

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
  (Complex.ofRealCLM.hasDerivAt (x := x)).congr_deriv Complex.ofReal_one

private lemma gauge_circuit_shift (L : ℝ) {uLeft uRight : ℝ → Fin 2 → ℂ}
    (hbi : ∀ k, biorthDot (uLeft k) (uRight k) = 1) (hdiff : Differentiable ℝ uRight)
    (hint : IntervalIntegrable (fun k ↦ biorthDot (uLeft k) (deriv uRight k)) volume 0 L)
    {Λ : ℝ → ℝ} (hΛ : ContDiff ℝ 1 Λ) :
    let uLeft' : ℝ → Fin 2 → ℂ := fun k j ↦ Complex.exp (Complex.I * (Λ k : ℂ)) * uLeft k j
    let uRight' : ℝ → Fin 2 → ℂ := fun k j ↦ Complex.exp (-Complex.I * (Λ k : ℂ)) * uRight k j
    biorthDot (uLeft' 0) (uRight' L) =
        Complex.exp (-Complex.I * ((Λ L - Λ 0 : ℝ) : ℂ)) * biorthDot (uLeft 0) (uRight L) ∧
      Complex.I * ∫ k in (0 : ℝ)..L, biorthDot (uLeft' k) (deriv uRight' k) =
        ((Λ L - Λ 0 : ℝ) : ℂ) +
          Complex.I * ∫ k in (0 : ℝ)..L, biorthDot (uLeft k) (deriv uRight k) := by
  intro uLeft' uRight'
  have hdΛ : Differentiable ℝ Λ := hΛ.differentiable one_ne_zero
  have hcΛ : Continuous (deriv Λ) := hΛ.continuous_deriv le_rfl
  refine ⟨?_, ?_⟩
  · simp only [uLeft', uRight', biorthDot_apply]
    have he : Complex.exp (Complex.I * (Λ 0 : ℂ)) * Complex.exp (-Complex.I * (Λ L : ℂ)) =
        Complex.exp (-Complex.I * ((Λ L - Λ 0 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (Complex.I * (Λ 0 : ℂ)) * uLeft 0 0 *
          (Complex.exp (-Complex.I * (Λ L : ℂ)) * uRight L 0) +
        Complex.exp (Complex.I * (Λ 0 : ℂ)) * uLeft 0 1 *
          (Complex.exp (-Complex.I * (Λ L : ℂ)) * uRight L 1)
      = (Complex.exp (Complex.I * (Λ 0 : ℂ)) * Complex.exp (-Complex.I * (Λ L : ℂ))) *
          (uLeft 0 0 * uRight L 0 + uLeft 0 1 * uRight L 1) := by ring
      _ = _ := by rw [he]
  · have hpt : ∀ k, biorthDot (uLeft' k) (deriv uRight' k) =
        -Complex.I * ((deriv Λ k : ℝ) : ℂ) + biorthDot (uLeft k) (deriv uRight k) := by
      intro k
      let dΛ : ℂ := ((deriv Λ k : ℝ) : ℂ)
      have hd : HasDerivAt (fun x : ℝ ↦ (Λ x : ℂ)) dΛ k := (hdΛ k).hasDerivAt.ofReal_comp
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * (Λ x : ℂ)))
          ((-Complex.I * dΛ) * Complex.exp (-Complex.I * (Λ k : ℂ))) k :=
        ((Complex.hasDerivAt_exp (-Complex.I * (Λ k : ℂ))).comp k
          (hd.const_mul (-Complex.I))).congr_deriv (by ring)
      have hR_pi := hasDerivAt_pi.mp (hdiff k).hasDerivAt
      have hd0 : HasDerivAt (fun x ↦ uRight' x 0)
          ((-Complex.I * dΛ) * Complex.exp (-Complex.I * (Λ k : ℂ)) * uRight k 0 +
            Complex.exp (-Complex.I * (Λ k : ℂ)) * deriv uRight k 0) k :=
        hexp.mul (hR_pi 0)
      have hd1 : HasDerivAt (fun x ↦ uRight' x 1)
          ((-Complex.I * dΛ) * Complex.exp (-Complex.I * (Λ k : ℂ)) * uRight k 1 +
            Complex.exp (-Complex.I * (Λ k : ℂ)) * deriv uRight k 1) k :=
        hexp.mul (hR_pi 1)
      have hR'_pi : HasDerivAt uRight'
          (fun j ↦ match j with
            | 0 => (-Complex.I * dΛ) * Complex.exp (-Complex.I * (Λ k : ℂ)) * uRight k 0 +
                Complex.exp (-Complex.I * (Λ k : ℂ)) * deriv uRight k 0
            | 1 => (-Complex.I * dΛ) * Complex.exp (-Complex.I * (Λ k : ℂ)) * uRight k 1 +
                Complex.exp (-Complex.I * (Λ k : ℂ)) * deriv uRight k 1) k := by
        rw [hasDerivAt_pi]; intro j; fin_cases j
        · exact hd0
        · exact hd1
      simp only [uLeft', biorthDot_apply, hR'_pi.deriv]
      have he1 :
          Complex.exp (Complex.I * (Λ k : ℂ)) * Complex.exp (-Complex.I * (Λ k : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have halg : Complex.exp (Complex.I * (Λ k : ℂ)) * uLeft k 0 *
            ((-Complex.I * dΛ) * Complex.exp (-Complex.I * (Λ k : ℂ)) * uRight k 0 +
              Complex.exp (-Complex.I * (Λ k : ℂ)) * deriv uRight k 0) +
          Complex.exp (Complex.I * (Λ k : ℂ)) * uLeft k 1 *
            ((-Complex.I * dΛ) * Complex.exp (-Complex.I * (Λ k : ℂ)) * uRight k 1 +
              Complex.exp (-Complex.I * (Λ k : ℂ)) * deriv uRight k 1) =
        (-Complex.I * dΛ) *
            (Complex.exp (Complex.I * (Λ k : ℂ)) * Complex.exp (-Complex.I * (Λ k : ℂ))) *
            (uLeft k 0 * uRight k 0 + uLeft k 1 * uRight k 1) +
          (Complex.exp (Complex.I * (Λ k : ℂ)) * Complex.exp (-Complex.I * (Λ k : ℂ))) *
            (uLeft k 0 * deriv uRight k 0 + uLeft k 1 * deriv uRight k 1) := by ring
      rw [halg, ← biorthDot_apply, he1, hbi k]
      dsimp [dΛ]; ring
    have h1 : IntervalIntegrable (fun k : ℝ ↦ -Complex.I * ((deriv Λ k : ℝ) : ℂ)) volume 0 L :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hcΛ)).intervalIntegrable 0 L
    rw [intervalIntegral.integral_congr fun k _ ↦ hpt k, intervalIntegral.integral_add h1 hint,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k _ ↦ (hdΛ k).hasDerivAt)
        (hcΛ.intervalIntegrable 0 L)]
    calc Complex.I * (-Complex.I * ((Λ L - Λ 0 : ℝ) : ℂ) +
          ∫ k in (0 : ℝ)..L, biorthDot (uLeft k) (deriv uRight k))
      = -(Complex.I ^ 2) * ((Λ L - Λ 0 : ℝ) : ℂ) +
          Complex.I * ∫ k in (0 : ℝ)..L, biorthDot (uLeft k) (deriv uRight k) := by ring
      _ = _ := by rw [Complex.I_sq]; ring

private lemma arg_exp_neg_I_mul_sub (Δ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∃ n : ℤ, ((Complex.arg (Complex.exp (-Complex.I * (Δ : ℂ)) * z) : ℝ) : ℂ) + (Δ : ℂ) -
      ((Complex.arg z : ℝ) : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) := by
  have hang : ((Complex.arg (Complex.exp (-Complex.I * (Δ : ℂ)) * z) + Δ : ℝ) : Real.Angle) =
      (Complex.arg z : Real.Angle) := by
    rw [show Complex.exp (-Complex.I * (Δ : ℂ)) = Complex.exp (((-Δ : ℝ) : ℂ) * Complex.I) by
      congr 1; push_cast; ring, Real.Angle.coe_add,
      Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) hz, Complex.arg_exp_mul_I,
      Real.Angle.coe_toIocMod, Real.Angle.coe_neg]
    abel
  rcases Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hcast := congr_arg (fun x : ℝ ↦ (x : ℂ)) hn
  push_cast at hcast
  linear_combination hcast

/-- Gauge invariance of `zakPhase2Pi` modulo `2π` under arbitrary `C^1` gauge transformations. -/
theorem zakPhase2Pi_gauge_invariant {uLeft uRight : ℝ → Fin 2 → ℂ}
    (hbi : ∀ k, biorthDot (uLeft k) (uRight k) = 1) (hdiff : Differentiable ℝ uRight)
    (hint : IntervalIntegrable (fun k ↦ biorthDot (uLeft k) (deriv uRight k)) volume 0
      (2 * Real.pi))
    (hbnd : biorthDot (uLeft 0) (uRight (2 * Real.pi)) ≠ 0) {Λ : ℝ → ℝ} (hΛ : ContDiff ℝ 1 Λ) :
    ∃ n : ℤ, zakPhase2Pi (fun k j ↦ Complex.exp (Complex.I * (Λ k : ℂ)) * uLeft k j)
        (fun k j ↦ Complex.exp (-Complex.I * (Λ k : ℂ)) * uRight k j) -
      zakPhase2Pi uLeft uRight = (n : ℂ) * (2 * (Real.pi : ℂ)) := by
  rcases gauge_circuit_shift (2 * Real.pi) hbi hdiff hint hΛ with ⟨hb, hi⟩
  rw [zakPhase2Pi_def, zakPhase2Pi_def, hb, hi]
  rcases arg_exp_neg_I_mul_sub (Λ (2 * Real.pi) - Λ 0) hbnd with ⟨n, hn⟩
  exact ⟨n, by linear_combination hn⟩

/-- Gauge invariance of `zakPhase4Pi` modulo `2π` under arbitrary `C^1` gauge transformations. -/
theorem zakPhase4Pi_gauge_invariant {uLeft uRight : ℝ → Fin 2 → ℂ}
    (hbi : ∀ k, biorthDot (uLeft k) (uRight k) = 1) (hdiff : Differentiable ℝ uRight)
    (hint : IntervalIntegrable (fun k ↦ biorthDot (uLeft k) (deriv uRight k)) volume 0
      (4 * Real.pi))
    (hbnd : biorthDot (uLeft 0) (uRight (4 * Real.pi)) ≠ 0) {Λ : ℝ → ℝ} (hΛ : ContDiff ℝ 1 Λ) :
    ∃ n : ℤ, zakPhase4Pi (fun k j ↦ Complex.exp (Complex.I * (Λ k : ℂ)) * uLeft k j)
        (fun k j ↦ Complex.exp (-Complex.I * (Λ k : ℂ)) * uRight k j) -
      zakPhase4Pi uLeft uRight = (n : ℂ) * (2 * (Real.pi : ℂ)) := by
  rcases gauge_circuit_shift (4 * Real.pi) hbi hdiff hint hΛ with ⟨hb, hi⟩
  rw [zakPhase4Pi_def, zakPhase4Pi_def, hb, hi]
  rcases arg_exp_neg_I_mul_sub (Λ (4 * Real.pi) - Λ 0) hbnd with ⟨n, hn⟩
  exact ⟨n, by linear_combination hn⟩

private lemma hasDerivAt_blochUpper (v w k : ℝ) :
    HasDerivAt (blochUpper v w) ((w : ℂ) * Complex.I * Complex.exp (Complex.I * (k : ℂ))) k := by
  rw [show blochUpper v w = fun x : ℝ ↦ (w : ℂ) * Complex.exp (Complex.I * (x : ℂ)) + (v : ℂ) from
    funext fun x ↦ blochUpper_def v w x]
  exact ((((Complex.hasDerivAt_exp (Complex.I * (k : ℂ))).comp k
    ((hasDerivAt_ofReal k).const_mul Complex.I)).const_mul (w : ℂ)).add_const (v : ℂ)).congr_deriv
    (by ring)

private lemma hasDerivAt_blochLower (v w θ k : ℝ) :
    HasDerivAt (blochLower v w θ)
      (-(w : ℂ) * Complex.I * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ))) k := by
  rw [show blochLower v w θ =
      fun x : ℝ ↦ (w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (x : ℂ)) + (v : ℂ) from
    funext fun x ↦ blochLower_def v w θ x]
  have hd : HasDerivAt (fun x : ℝ ↦ (θ : ℂ) - Complex.I * (x : ℂ)) (-Complex.I) k :=
    ((hasDerivAt_const k (θ : ℂ)).sub
      ((hasDerivAt_ofReal k).const_mul Complex.I)).congr_deriv (by ring)
  exact ((((Complex.hasDerivAt_exp ((θ : ℂ) - Complex.I * (k : ℂ))).comp k hd).const_mul
    (w : ℂ)).add_const (v : ℂ)).congr_deriv (by ring)

private lemma zakPhase_periodicGauge_eval (L : ℝ) (s : Bool) {v w θ : ℝ} {E : ℝ → ℂ}
    (hsq : ∀ k, E k ^ 2 = blochUpper v w k * blochLower v w θ k) (hEdiff : Differentiable ℝ E)
    (hu0 : ∀ k, blochUpper v w k ≠ 0) (hl0 : ∀ k, blochLower v w θ k ≠ 0)
    (hEL : E L = E 0) (huL : blochUpper v w L = blochUpper v w 0)
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam) (hlam_per : lam L = lam 0) :
    let prefL : ℝ → ℂ := fun k ↦ Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
    let prefR : ℝ → ℂ := fun k ↦ Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
    let sign : ℂ := if s then 1 else -1
    let uL : ℝ → Fin 2 → ℂ := fun k j ↦
      if j = 0 then prefL k else prefL k * (sign * E k / blochLower v w θ k)
    let uR : ℝ → Fin 2 → ℂ := fun k j ↦
      if j = 0 then prefR k else prefR k * (sign * E k / blochUpper v w k)
    (Complex.arg (biorthDot (uL 0) (uR L)) : ℂ) +
        Complex.I * ∫ k in (0 : ℝ)..L, biorthDot (uL k) (deriv uR k) =
      Complex.I * ((1 / 4 : ℂ) *
        ((∫ k in (0 : ℝ)..L, (-(w : ℂ) * Complex.I *
            Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ))) / blochLower v w θ k) -
          (∫ k in (0 : ℝ)..L, ((w : ℂ) * Complex.I *
            Complex.exp (Complex.I * (k : ℂ))) / blochUpper v w k))) := by
  intro prefL prefR sign uL uR
  let uL₀ : ℝ → Fin 2 → ℂ := fun k j ↦
    if j = 0 then 1 / (Real.sqrt 2 : ℂ)
    else (1 / (Real.sqrt 2 : ℂ)) * (sign * E k / blochLower v w θ k)
  let uR₀ : ℝ → Fin 2 → ℂ := fun k j ↦
    if j = 0 then 1 / (Real.sqrt 2 : ℂ)
    else (1 / (Real.sqrt 2 : ℂ)) * (sign * E k / blochUpper v w k)
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsign2 : sign ^ 2 = 1 := by dsimp [sign]; cases s <;> norm_num
  have hbi : ∀ k, biorthDot (uL₀ k) (uR₀ k) = 1 := by
    intro k; rw [biorthDot_apply]
    change (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
      ((1 / (Real.sqrt 2 : ℂ)) * (sign * E k / blochLower v w θ k)) *
        ((1 / (Real.sqrt 2 : ℂ)) * (sign * E k / blochUpper v w k)) = 1
    have hterm : (sign * E k / blochLower v w θ k) * (sign * E k / blochUpper v w k) = 1 := by
      rw [div_mul_div_comm, show (sign * E k) * (sign * E k) = sign ^ 2 * E k ^ 2 by ring,
        hsign2, one_mul, hsq k, mul_comm (blochUpper v w k), div_self (mul_ne_zero (hl0 k) (hu0 k))]
    calc (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
          ((1 / (Real.sqrt 2 : ℂ)) * (sign * E k / blochLower v w θ k)) *
            ((1 / (Real.sqrt 2 : ℂ)) * (sign * E k / blochUpper v w k))
        = (1 / ((Real.sqrt 2 : ℝ) : ℂ) ^ 2) *
            (1 + (sign * E k / blochLower v w θ k) * (sign * E k / blochUpper v w k)) := by ring
      _ = 1 := by rw [hsqrt, hterm]; norm_num
  have hudiff : Differentiable ℝ (blochUpper v w) :=
    (contDiff_blochUpper v w).differentiable (by decide)
  have hRdiff : Differentiable ℝ uR₀ := by
    rw [differentiable_pi]; intro j; fin_cases j
    · exact differentiable_const _
    · exact (differentiable_const _).mul (((differentiable_const _).mul hEdiff).div hudiff hu0)
  have hconn : ∀ k, biorthDot (uL₀ k) (deriv uR₀ k) = (1 / 4 : ℂ) *
      ((-(w : ℂ) * Complex.I * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ))) / blochLower v w θ k -
        ((w : ℂ) * Complex.I * Complex.exp (Complex.I * (k : ℂ))) / blochUpper v w k) := by
    intro k
    have hR_pi := hasDerivAt_pi.mp (hRdiff k).hasDerivAt
    have hq := ((hEdiff k).hasDerivAt.const_mul sign).fun_div (hasDerivAt_blochUpper v w k) (hu0 k)
    have hd0 : deriv uR₀ k 0 = 0 :=
      ((hasDerivAt_const k (1 / (Real.sqrt 2 : ℂ))).unique (hR_pi 0)).symm
    have hd1 : deriv uR₀ k 1 = (1 / (Real.sqrt 2 : ℂ)) *
        ((sign * deriv E k * blochUpper v w k -
          sign * E k * ((w : ℂ) * Complex.I * Complex.exp (Complex.I * (k : ℂ)))) /
            blochUpper v w k ^ 2) :=
      ((hq.const_mul (1 / (Real.sqrt 2 : ℂ))).unique (hR_pi 1)).symm
    have hsq_deriv : HasDerivAt (E * E) (deriv E k * E k + E k * deriv E k) k :=
      (hEdiff k).hasDerivAt.mul (hEdiff k).hasDerivAt
    have hprod_deriv := (hasDerivAt_blochUpper v w k).mul (hasDerivAt_blochLower v w θ k)
    rw [show E * E = blochUpper v w * blochLower v w θ from
      funext fun x ↦ by simp only [Pi.mul_apply, ← sq, hsq x]] at hsq_deriv
    have hEE : 2 * E k * deriv E k =
        (w : ℂ) * Complex.I * Complex.exp (Complex.I * (k : ℂ)) * blochLower v w θ k +
          blochUpper v w k *
            (-(w : ℂ) * Complex.I * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ))) := by
      linear_combination hsq_deriv.unique hprod_deriv
    rw [biorthDot_apply]
    change (1 / (Real.sqrt 2 : ℂ)) * deriv uR₀ k 0 +
      ((1 / (Real.sqrt 2 : ℂ)) * (sign * E k / blochLower v w θ k)) * deriv uR₀ k 1 = _
    rw [hd0, hd1, mul_zero, zero_add]
    have hE2 := hsq k
    have hsqrt0 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    field_simp [hu0 k, hl0 k, hsqrt0]
    calc sign ^ 2 * E k *
            (deriv E k * blochUpper v w k -
              E k * (w : ℂ) * Complex.I * Complex.exp (Complex.I * (k : ℂ))) * 4
        = 2 * ((2 * E k * deriv E k) * blochUpper v w k -
            2 * E k ^ 2 * (w : ℂ) * Complex.I * Complex.exp (Complex.I * (k : ℂ))) := by
          rw [hsign2]; ring
      _ = 2 * (((w : ℂ) * Complex.I * Complex.exp (Complex.I * (k : ℂ)) * blochLower v w θ k +
              blochUpper v w k *
                (-(w : ℂ) * Complex.I * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)))) *
              blochUpper v w k -
            2 * (blochUpper v w k * blochLower v w θ k) *
              (w : ℂ) * Complex.I * Complex.exp (Complex.I * (k : ℂ))) := by
          rw [hEE, hE2]
      _ = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * blochUpper v w k * (w : ℂ) * Complex.I *
            (-(blochUpper v w k * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ))) -
              blochLower v w θ k * Complex.exp (Complex.I * (k : ℂ))) := by
          rw [hsqrt]; ring
  have hint1 : IntervalIntegrable
      (fun k ↦ ((w : ℂ) * Complex.I * Complex.exp (Complex.I * (k : ℂ))) / blochUpper v w k)
      volume 0 L :=
    ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).div
      hudiff.continuous hu0).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun k ↦ (-(w : ℂ) * Complex.I * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ))) /
        blochLower v w θ k) volume 0 L :=
    ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.sub
      (continuous_const.mul Complex.continuous_ofReal)))).div
      (contDiff_blochLower v w θ).continuous hl0).intervalIntegrable _ _
  have hint : IntervalIntegrable (fun k ↦ biorthDot (uL₀ k) (deriv uR₀ k)) volume 0 L :=
    ((hint2.sub hint1).const_mul (1 / 4 : ℂ)).congr fun k _ ↦ (hconn k).symm
  have hL : uL = fun k j ↦ Complex.exp (Complex.I * (lam k : ℂ)) * uL₀ k j := by
    ext k j; fin_cases j <;> simp [uL, uL₀, prefL] <;> ring
  have hR : uR = fun k j ↦ Complex.exp (-Complex.I * (lam k : ℂ)) * uR₀ k j := by
    ext k j; fin_cases j <;> simp [uR, uR₀, prefR] <;> ring
  rcases gauge_circuit_shift L hbi hRdiff hint hlam with ⟨hb, hi⟩
  have huRL : uR₀ L = uR₀ 0 := by ext j; fin_cases j <;> simp [uR₀, hEL, huL]
  rw [hL, hR, hb, hi, hlam_per, huRL, hbi 0, sub_self, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, Complex.arg_one, Complex.ofReal_zero, zero_add, zero_add,
    intervalIntegral.integral_congr fun k _ ↦ hconn k, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint2 hint1]

private lemma logDeriv_integral_nonwinding {f f' : ℝ → ℂ} {L : ℝ}
    (hre : ∀ k : ℝ, 0 < (f k).re) (hper : f L = f 0) (hf : ∀ k, HasDerivAt f (f' k) k)
    (hc : Continuous f') : ∫ k in (0 : ℝ)..L, f' k / f k = 0 := by
  have hslit : ∀ k, f k ∈ Complex.slitPlane := fun k ↦ by
    rw [Complex.slitPlane_eq_union]; exact Or.inl (hre k)
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun k ↦ (hf k).continuousAt
  have hint : IntervalIntegrable (fun k ↦ f' k / f k) volume 0 L :=
    (hc.div hcf fun k ↦ Complex.slitPlane_ne_zero (hslit k)).intervalIntegrable 0 L
  have hlog : ∀ k ∈ Set.uIcc 0 L, HasDerivAt (fun x ↦ Complex.log (f x)) (f' k / f k) k :=
    fun k _ ↦ ((Complex.hasDerivAt_log (hslit k)).comp k (hf k)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hint, hper, sub_self]

private lemma logDeriv_integral_winding {f f' : ℝ → ℂ} {c : ℂ} {σ L : ℝ} (hc0 : c ≠ 0)
    (hre : ∀ k : ℝ, 0 < ((c⁻¹ * Complex.exp (-(σ : ℂ) * Complex.I * (k : ℂ)) * f k)).re)
    (hper : (c⁻¹ * Complex.exp (-(σ : ℂ) * Complex.I * (L : ℂ)) * f L) =
      (c⁻¹ * Complex.exp (-(σ : ℂ) * Complex.I * (0 : ℂ)) * f 0))
    (hf : ∀ k, HasDerivAt f (f' k) k) (hcf : Continuous f') :
    ∫ k in (0 : ℝ)..L, f' k / f k = (σ : ℂ) * Complex.I * (L : ℂ) := by
  let h : ℝ → ℂ := fun k ↦ c⁻¹ * Complex.exp (-(σ : ℂ) * Complex.I * (k : ℂ)) * f k
  let h' : ℝ → ℂ := fun k ↦
    c⁻¹ * Complex.exp (-(σ : ℂ) * Complex.I * (k : ℂ)) * (f' k - (σ : ℂ) * Complex.I * f k)
  have hh : ∀ k, HasDerivAt h (h' k) k := by
    intro k
    have hd : HasDerivAt (fun x : ℝ ↦ -(σ : ℂ) * Complex.I * (x : ℂ))
        (-(σ : ℂ) * Complex.I) k :=
      ((hasDerivAt_ofReal k).const_mul (-(σ : ℂ) * Complex.I)).congr_deriv (by ring)
    have he := (Complex.hasDerivAt_exp (-(σ : ℂ) * Complex.I * (k : ℂ))).comp k hd
    have hm := (he.const_mul c⁻¹).mul (hf k)
    exact hm.congr_deriv (by dsimp [h']; ring)
  have hcf0 : Continuous f := continuous_iff_continuousAt.mpr fun k ↦ (hf k).continuousAt
  have hch : Continuous h' :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).mul
      (hcf.sub (continuous_const.mul hcf0))
  have hch0 : Continuous h := continuous_iff_continuousAt.mpr fun k ↦ (hh k).continuousAt
  have hslit : ∀ k, h k ∈ Complex.slitPlane := fun k ↦ by
    rw [Complex.slitPlane_eq_union]; exact Or.inl (hre k)
  have hpt : ∀ k : ℝ, f' k / f k = (σ : ℂ) * Complex.I + h' k / h k := by
    intro k; have hh0 := Complex.slitPlane_ne_zero (hslit k)
    have hf0 : f k ≠ 0 := fun hfk ↦ hh0 (by simp [h, hfk])
    dsimp [h, h']; field_simp [hc0, Complex.exp_ne_zero _, hf0]; ring
  have hint_h : IntervalIntegrable (fun k ↦ h' k / h k) volume 0 L :=
    (hch.div hch0 fun k ↦ Complex.slitPlane_ne_zero (hslit k)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_congr fun k _ ↦ hpt k,
    intervalIntegral.integral_add intervalIntegrable_const hint_h,
    logDeriv_integral_nonwinding hre hper hh hch, add_zero, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul]
  ring

private lemma integral_logDeriv_blochUpper_nonwinding {v w L : ℝ} (hwv : |w| < v)
    (huL : blochUpper v w L = blochUpper v w 0) :
    ∫ k in (0 : ℝ)..L,
      ((w : ℂ) * Complex.I * Complex.exp (Complex.I * (k : ℂ))) / blochUpper v w k = 0 :=
  logDeriv_integral_nonwinding
    (fun k ↦ by simpa [blochUpper_def, add_comm] using circle_shift_re_pos hwv k) huL
    (hasDerivAt_blochUpper v w)
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))

private lemma integral_logDeriv_blochLower_nonwinding {v w θ L : ℝ} (hwθ : |w * Real.exp θ| < v)
    (hlL : blochLower v w θ L = blochLower v w θ 0) :
    ∫ k in (0 : ℝ)..L,
      (-(w : ℂ) * Complex.I * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ))) /
        blochLower v w θ k = 0 :=
  logDeriv_integral_nonwinding
    (fun k ↦ by
      have hpos := circle_shift_re_pos (a := v) (b := w * Real.exp θ) hwθ (-k)
      convert hpos using 2
      rw [blochLower_def]; push_cast
      rw [show (θ : ℂ) - Complex.I * (k : ℂ) = (θ : ℂ) + Complex.I * -(k : ℂ) by ring,
        Complex.exp_add]; ring)
    hlL (hasDerivAt_blochLower v w θ)
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.sub
      (continuous_const.mul Complex.continuous_ofReal))))

private lemma integral_logDeriv_blochLower_winding {v w θ L : ℝ} (hv : 0 < v) (hw0 : w ≠ 0)
    (hwθ : v * Real.exp (-θ) < |w|)
    (hper : Complex.exp (-((-1 : ℝ) : ℂ) * Complex.I * (L : ℂ)) =
      Complex.exp (-((-1 : ℝ) : ℂ) * Complex.I * (0 : ℂ)))
    (hlL : blochLower v w θ L = blochLower v w θ 0) :
    ∫ k in (0 : ℝ)..L,
      (-(w : ℂ) * Complex.I * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ))) /
        blochLower v w θ k = (-1 : ℝ) * Complex.I * (L : ℂ) := by
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0
  have hr2 : |v * Real.exp (-θ) / w| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos hv, abs_of_pos (Real.exp_pos _),
      div_lt_one (abs_pos.mpr hw0)]
    exact hwθ
  refine logDeriv_integral_winding (c := (w : ℂ) * Complex.exp (θ : ℂ)) (σ := -1)
    (mul_ne_zero hwC (Complex.exp_ne_zero _))
    (fun k ↦ by
      have hpos := circle_shift_re_pos (a := 1) (b := v * Real.exp (-θ) / w) hr2 k
      convert hpos using 2
      rw [blochLower_def]; push_cast
      have he : Complex.exp (Complex.I * (k : ℂ)) *
          Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) = Complex.exp (θ : ℂ) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hex : Complex.exp (-(-1 : ℂ) * Complex.I * (k : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ)) := by congr 1; ring
      rw [hex, Complex.exp_neg]
      calc ((w : ℂ) * Complex.exp (θ : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ)) *
            ((w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) + (v : ℂ))
          = ((w : ℂ)⁻¹ * (w : ℂ)) * ((Complex.exp (θ : ℂ))⁻¹ *
              (Complex.exp (Complex.I * (k : ℂ)) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)))) +
            (v : ℂ) * (Complex.exp (θ : ℂ))⁻¹ / (w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) := by
            ring
        _ = 1 + (v : ℂ) * (Complex.exp (θ : ℂ))⁻¹ / (w : ℂ) *
              Complex.exp (Complex.I * (k : ℂ)) := by
            rw [inv_mul_cancel₀ hwC, he, inv_mul_cancel₀ (Complex.exp_ne_zero _)]; ring)
    (by rw [hper, hlL]) (hasDerivAt_blochLower v w θ)
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.sub
      (continuous_const.mul Complex.continuous_ofReal))))

/-- In the trivial insulator phase (`|w| < v * exp (-θ)`), `γ_±(2π) = 0`. -/
theorem zakPhase2Pi_trivialInsulator (s : Bool) {v w θ : ℝ} (hv : 0 < v) (hθ : 0 ≤ θ)
    (hw : |w| < v * Real.exp (-θ)) {lam : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam)
    (hlam_per : lam (2 * Real.pi) = lam 0) :
    zakPhase2Pi (leftBlochVec s v w θ lam) (rightBlochVec s v w θ lam) = 0 := by
  have hexp_le : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hwv : |w| < v := by nlinarith
  have hwθ : |w * Real.exp θ| < v := by
    rw [abs_mul, abs_of_pos (Real.exp_pos θ)]
    calc |w| * Real.exp θ < (v * Real.exp (-θ)) * Real.exp θ :=
          mul_lt_mul_of_pos_right hw (Real.exp_pos θ)
      _ = v := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hu0 := blochUpper_ne_zero hv hwv.ne
  have hl0 := blochLower_ne_zero hv hw.ne
  have hL : leftBlochVec s v w θ lam = fun k j ↦
      if j = 0 then Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
      else (Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
        ((if s then 1 else -1) * bandEnergy v w θ k / blochLower v w θ k) := by
    ext k j; fin_cases j <;> simp [leftBlochVec_zero, leftBlochVec_one]
  have hR : rightBlochVec s v w θ lam = fun k j ↦
      if j = 0 then Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
      else (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
        ((if s then 1 else -1) * bandEnergy v w θ k / blochUpper v w k) := by
    ext k j; fin_cases j <;> simp [rightBlochVec_zero, rightBlochVec_one]
  rw [zakPhase2Pi_def, hL, hR, zakPhase_periodicGauge_eval (2 * Real.pi) s (bandEnergy_sq v w θ)
    ((bandEnergy_contDiff_insulator hv hθ (Or.inl hw)).differentiable (by decide)) hu0 hl0
    (by simpa using bandEnergy_add_two_pi v w θ 0)
    (by simpa using blochUpper_add_two_pi v w 0) hlam hlam_per,
    integral_logDeriv_blochUpper_nonwinding hwv (by simpa using blochUpper_add_two_pi v w 0),
    integral_logDeriv_blochLower_nonwinding hwθ (by simpa using blochLower_add_two_pi v w θ 0)]
  simp

/-- In the non-trivial insulator phase (`v < |w|`), `γ_±(2π) = π`. -/
theorem zakPhase2Pi_nontrivialInsulator (s : Bool) {v w θ : ℝ} (hv : 0 < v) (hθ : 0 ≤ θ)
    (hw : v < |w|) {lam : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam)
    (hlam_per : lam (2 * Real.pi) = lam 0) :
    zakPhase2Pi (leftBlochVec s v w θ lam) (rightBlochVec s v w θ lam) = (Real.pi : ℂ) := by
  have hw0 : w ≠ 0 := abs_ne_zero.mp (by linarith)
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0
  have hwθ : v * Real.exp (-θ) < |w| := by
    have hexp_le : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); nlinarith
  have hu0 := blochUpper_ne_zero hv hw.ne'
  have hl0 := blochLower_ne_zero hv hwθ.ne'
  have hr1 : |v / w| < 1 := by rw [abs_div, abs_of_pos hv, div_lt_one (abs_pos.mpr hw0)]; exact hw
  have hL : leftBlochVec s v w θ lam = fun k j ↦
      if j = 0 then Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
      else (Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
        ((if s then 1 else -1) * bandEnergy v w θ k / blochLower v w θ k) := by
    ext k j; fin_cases j <;> simp [leftBlochVec_zero, leftBlochVec_one]
  have hR : rightBlochVec s v w θ lam = fun k j ↦
      if j = 0 then Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
      else (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
        ((if s then 1 else -1) * bandEnergy v w θ k / blochUpper v w k) := by
    ext k j; fin_cases j <;> simp [rightBlochVec_zero, rightBlochVec_one]
  rw [zakPhase2Pi_def, hL, hR, zakPhase_periodicGauge_eval (2 * Real.pi) s (bandEnergy_sq v w θ)
    ((bandEnergy_contDiff_insulator hv hθ (Or.inr hw)).differentiable (by decide)) hu0 hl0
    (by simpa using bandEnergy_add_two_pi v w θ 0)
    (by simpa using blochUpper_add_two_pi v w 0) hlam hlam_per,
    logDeriv_integral_winding (c := (w : ℂ)) (σ := 1) hwC
      (fun k ↦ by
        have hpos := circle_shift_re_pos (a := 1) (b := v / w) hr1 (-k)
        convert hpos using 2
        rw [blochUpper_def]; push_cast
        have he : Complex.exp (-1 * Complex.I * (k : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
        have hexp_neg : Complex.exp (-1 * Complex.I * (k : ℂ)) =
            Complex.exp (Complex.I * -(k : ℂ)) := by congr 1; ring
        calc (w : ℂ)⁻¹ * Complex.exp (-1 * Complex.I * (k : ℂ)) *
              ((w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) + (v : ℂ))
            = ((w : ℂ)⁻¹ * (w : ℂ)) * (Complex.exp (-1 * Complex.I * (k : ℂ)) *
                Complex.exp (Complex.I * (k : ℂ))) +
              (v : ℂ) / (w : ℂ) * Complex.exp (-1 * Complex.I * (k : ℂ)) := by ring
          _ = 1 + (v : ℂ) / (w : ℂ) * Complex.exp (Complex.I * -(k : ℂ)) := by
              rw [inv_mul_cancel₀ hwC, he, hexp_neg]; ring)
      (by
        have h1 : Complex.exp (-((1 : ℝ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp (-((1 : ℝ) : ℂ) * Complex.I * (0 : ℂ)) := by
          rw [show -((1 : ℝ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
            (-((1 : ℝ) : ℂ) * Complex.I * (0 : ℂ)) + (-1 : ℤ) * (2 * Real.pi * Complex.I) by
            push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [h1, show blochUpper v w (2 * Real.pi) = blochUpper v w 0 by
          simpa using blochUpper_add_two_pi v w 0])
      (hasDerivAt_blochUpper v w)
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))),
    integral_logDeriv_blochLower_winding hv hw0 hwθ
      (by
        rw [show -((-1 : ℝ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (-((-1 : ℝ) : ℂ) * Complex.I * (0 : ℂ)) + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
      (by simpa using blochLower_add_two_pi v w θ 0)]
  push_cast
  calc Complex.I * ((1 / 4 : ℂ) * (-1 * Complex.I * (2 * (Real.pi : ℂ)) -
        1 * Complex.I * (2 * (Real.pi : ℂ))))
    = -(Complex.I ^ 2) * (Real.pi : ℂ) := by ring
    _ = (Real.pi : ℂ) := by rw [Complex.I_sq]; ring

/-- In the Möbius metallic phase (`v * exp (-θ) < |w| < v`), `γ(4π) = π`. -/
theorem zakPhase4Pi_mobiusMetal (s : Bool) {v w θ : ℝ} (hv : 0 < v)
    (hlow : v * Real.exp (-θ) < |w|) (hhigh : |w| < v) {lam : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam)
    (hlam_per : lam (4 * Real.pi) = lam 0) :
    zakPhase4Pi (mobiusLeftVec s v w θ lam) (mobiusRightVec s v w θ lam) = (Real.pi : ℂ) := by
  have hw0 := mobius_w_ne_zero hv hlow
  have hu0 := blochUpper_ne_zero hv hhigh.ne
  have hl0 := blochLower_ne_zero hv hlow.ne'
  have h4pi : (4 * Real.pi : ℝ) = (0 + 2 * Real.pi) + 2 * Real.pi := by ring
  have hu4 : blochUpper v w (4 * Real.pi) = blochUpper v w 0 := by
    rw [h4pi, blochUpper_add_two_pi, blochUpper_add_two_pi]
  have hL : mobiusLeftVec s v w θ lam = fun k j ↦
      if j = 0 then Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
      else (Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
        ((if s then 1 else -1) * mobiusBandEnergy v w θ k / blochLower v w θ k) := by
    ext k j; fin_cases j <;> simp [mobiusLeftVec_zero, mobiusLeftVec_one]
  have hR : mobiusRightVec s v w θ lam = fun k j ↦
      if j = 0 then Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
      else (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
        ((if s then 1 else -1) * mobiusBandEnergy v w θ k / blochUpper v w k) := by
    ext k j; fin_cases j <;> simp [mobiusRightVec_zero, mobiusRightVec_one]
  rw [zakPhase4Pi_def, hL, hR,
    zakPhase_periodicGauge_eval (4 * Real.pi) s (mobiusBandEnergy_sq hv hlow)
      ((mobiusBandEnergy_contDiff hv hlow hhigh).differentiable (by decide)) hu0 hl0
      (by simpa using mobiusBandEnergy_add_four_pi v w θ 0) hu4 hlam hlam_per,
    integral_logDeriv_blochUpper_nonwinding hhigh hu4,
    integral_logDeriv_blochLower_winding hv hw0 hlow
      (by
        rw [show -((-1 : ℝ) : ℂ) * Complex.I * ((4 * Real.pi : ℝ) : ℂ) =
          (-((-1 : ℝ) : ℂ) * Complex.I * (0 : ℂ)) + (2 : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
      (by rw [h4pi, blochLower_add_two_pi, blochLower_add_two_pi])]
  push_cast
  calc Complex.I * ((1 / 4 : ℂ) * (-1 * Complex.I * (4 * (Real.pi : ℂ)) - 0))
    = -(Complex.I ^ 2) * (Real.pi : ℂ) := by ring
    _ = (Real.pi : ℂ) := by rw [Complex.I_sq]; ring

end

end Papers.arxiv_2011_06947
