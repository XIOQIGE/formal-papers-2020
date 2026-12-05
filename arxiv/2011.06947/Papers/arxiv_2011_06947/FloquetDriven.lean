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
public import Papers.arxiv_2011_06947.BlochGeometricPhase
public import PaperLib.Analysis.RadonTransform.BesselZero

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Driven Non-Hermitian SSH Model, Sambe–Floquet Blocks, and Topological Phase Transitions

Formalization of Section 3 of Vyas and Roy (`arXiv:2011.06947v3`, `DrivenNonHerSSH7.tex`) for the
sinusoidally driven non-Hermitian Su–Schrieffer–Heeger (SSH) model:

1. **Time-periodicity, discrete spatial translation symmetry, and Floquet quasienergy shifts**:
   `drivenSSHHamiltonian_periodic`, `drivenSSHHamiltonian_zero_eq`,
   `commute_cellShiftOp_drivenSSHHamiltonian_one`, and `floquet_quasienergy_harmonic_shift`.
2. **Exact Sambe–Fourier matrix elements of the Floquet–Bloch operator**:
   `sambe_floquetBloch_matrix_elements` expressing
   $\langle\!\langle m', a | \mathcal{H}_k(t) | m, b \rangle\!\rangle$ via integer-order Bessel
   functions $J_{m - m'}(A_0)$ and $J_{m' - m}(A_0)$, together with
   `floquetBlochBlock_off_diagonal_v_discrepancy` documenting the omitted Kronecker delta
   $\delta_{m',m}$ multiplying $v$ in Eq. (30) of `DrivenNonHerSSH7.tex`.
3. **High-frequency effective Hamiltonian and driving-induced topological transitions**:
   `floquetBlochBlock_diag_eq`, `effFloquetHamiltonian_eq_renormalized`,
   `effFloquet_phase_characterization`, `effFloquet_zakPhase2Pi_trivialInsulator`,
   `effFloquet_zakPhase2Pi_nontrivialInsulator`, `effFloquet_zakPhase4Pi_mobiusMetal`,
   `driving_amplitude_induces_all_three_phases`, and `effFloquet_negative_lobe_phase_witness`.
4. **Low-frequency adiabatic driving invariance**:
   `instantaneousBlochHamiltonian_eq_shift`, `zakPhase2Pi_shift_invariant`, and
   `zakPhase4Pi_shift_invariant`.

## Main declarations

- `Papers.arxiv_2011_06947.drivenSSHHamiltonian_periodic`: Time periodicity with period
  $2\pi / \Omega$.
- `Papers.arxiv_2011_06947.drivenSSHHamiltonian_zero_eq`: Reduction to the undriven Hamiltonian
  at $t = 0$.
- `Papers.arxiv_2011_06947.commute_cellShiftOp_drivenSSHHamiltonian_one`: Periodic unit-cell
  translation symmetry $[T(a), H_D(t)] = 0$.
- `Papers.arxiv_2011_06947.floquet_quasienergy_harmonic_shift`: Quasienergy ambiguity
  $\varepsilon \mapsto \varepsilon + m\Omega$ under harmonic modulation $e^{i m \Omega t}$.
- `Papers.arxiv_2011_06947.sambeFourierBasis`,
  `Papers.arxiv_2011_06947.sambe_floquetBloch_matrix_elements`: Exact Sambe–Fourier matrix
  elements in terms of Bessel functions.
- `Papers.arxiv_2011_06947.floquetBlochBlock_off_diagonal_v_discrepancy`: Concrete witness
  showing the omitted $\delta_{m',m}$ factor on $v$ in Eq. (30).
- `Papers.arxiv_2011_06947.floquetBlochBlock_diag_eq`,
  `Papers.arxiv_2011_06947.effFloquetHamiltonian_eq_renormalized`,
  `Papers.arxiv_2011_06947.effFloquet_phase_characterization`,
  `Papers.arxiv_2011_06947.effFloquet_zakPhase2Pi_trivialInsulator`,
  `Papers.arxiv_2011_06947.effFloquet_zakPhase2Pi_nontrivialInsulator`,
  `Papers.arxiv_2011_06947.effFloquet_zakPhase4Pi_mobiusMetal`,
  `Papers.arxiv_2011_06947.driving_amplitude_induces_all_three_phases`,
  `Papers.arxiv_2011_06947.effFloquet_negative_lobe_phase_witness`: High-frequency effective
  Hamiltonian, quantized driven geometric phases, and driving-induced topological transitions.
- `Papers.arxiv_2011_06947.instantaneousBlochHamiltonian_eq_shift`,
  `Papers.arxiv_2011_06947.zakPhase2Pi_shift_invariant`,
  `Papers.arxiv_2011_06947.zakPhase4Pi_shift_invariant`: Low-frequency adiabatic wavevector
  shift and geometric-phase invariance.

## Source correspondence

- `DrivenNonHerSSH7.tex` (`arXiv:2011.06947v3`) Section 3, Eqs. (24)–(28) (lines 262–286):
  driven Hamiltonian $H_D(t)$, discrete space/time translation symmetries, and Floquet–Bloch
  quasienergy shift.
- `DrivenNonHerSSH7.tex` Section 3, Eqs. (29)–(30) (lines 288–310): Sambe inner product and
  exact Bessel-function matrix elements $[\mathcal{H}_{m',m}(k)]$.
- `DrivenNonHerSSH7.tex` Section 3, Eqs. (31)–(34) (lines 315–340): high-frequency effective
  Hamiltonian $\mathcal{H}_0(k)$, renormalized hopping $w J_0(A_0)$, and driving-induced
  transitions between trivial insulator, Möbius metal, and non-trivial insulator.
- `DrivenNonHerSSH7.tex` Section 3, Eqs. (37)–(38) (lines 376–394): low-frequency adiabatic
  evolution $H(k + A(\varphi))$ and invariance of the Pancharatnam–Zak phase.

## Formalization notes

In `DrivenNonHerSSH7.tex` Section 3, Eq. (30) (lines 304–310), the off-diagonal entries of
$[\mathcal{H}_{m',m}(k)]$ omit the Kronecker delta $\delta_{m',m}$ multiplying the
time-independent intracell hopping $v$. Theorem `sambe_floquetBloch_matrix_elements` proves the
exact formula with $v \delta_{m',m}$, and `floquetBlochBlock_off_diagonal_v_discrepancy`
exhibits an explicit parameter point where the unguarded source formula disagrees with the Sambe
integral. For the high-frequency phase boundaries (lines 333–340), phase classification uses
$|\tilde{\kappa}| = |w J_0(A_0) / v|$ to account uniformly for negative oscillations of
$J_0(A_0)$.
-/

namespace Papers.arxiv_2011_06947

open Complex Matrix
open scoped Real

public section

/-! ### Time periodicity, spatial translation symmetry, and Floquet harmonic shifts -/

/-- Time periodicity `H_D(t + 2π / Ω) = H_D(t)` of the sinusoidally driven SSH Hamiltonian for
`Ω ≠ 0` (Section 3, line 271 of `DrivenNonHerSSH7.tex`). -/
theorem drivenSSHHamiltonian_periodic (N : ℕ) (v w θ l A₀ Ω t : ℝ) (hΩ : Ω ≠ 0) :
    drivenSSHHamiltonian N v w θ l A₀ Ω (t + 2 * Real.pi / Ω) =
      drivenSSHHamiltonian N v w θ l A₀ Ω t := by
  have harg : Ω * (t + 2 * Real.pi / Ω) = Ω * t + 2 * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ hΩ]
  simp only [drivenSSHHamiltonian_def, vectorPotential_def, harg, Real.sin_add_two_pi]

/-- At `t = 0`, the vector potential `A(0) = 0` vanishes and `H_D(0)` reduces to the undriven
non-Hermitian SSH Hamiltonian `H`. -/
theorem drivenSSHHamiltonian_zero_eq (N : ℕ) (v w θ l A₀ Ω : ℝ) :
    drivenSSHHamiltonian N v w θ l A₀ Ω 0 = sshHamiltonian N v w θ l := by
  simp [drivenSSHHamiltonian_def, sshHamiltonian_def, vectorPotential_def]

private lemma fin_val_add_one_eq_iff (N : ℕ) [NeZero N] (a b : Fin N) :
    (a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 + 1 = N)) ↔ a = b + 1 := by
  have hN0 : 0 < N := NeZero.pos N
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one']
  rcases eq_or_ne N 1 with rfl | hN1
  · have ha : a.1 = 0 := by omega
    have hb : b.1 = 0 := by omega
    omega
  · have h1N : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1N]
    rcases lt_or_eq_of_le (show b.1 + 1 ≤ N by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [heq, Nat.mod_self]; omega

private lemma sshBlockAB_one_eq (N : ℕ) [NeZero N] (v₂ w₁ : ℂ) (a b : Fin N) :
    sshBlockAB N v₂ w₁ 1 a b =
      (if a = b then v₂ else 0) + (if a = b + 1 then w₁ else 0) := by
  rw [sshBlockAB_apply, one_mul]
  have hiff := fin_val_add_one_eq_iff N a b
  split_ifs <;> simp at * <;> omega

private lemma sshBlockBA_one_eq (N : ℕ) [NeZero N] (v₁ w₂ : ℂ) (a b : Fin N) :
    sshBlockBA N v₁ w₂ 1 a b =
      (if a = b then v₁ else 0) + (if b = a + 1 then w₂ else 0) := by
  rw [sshBlockBA_apply, one_mul]
  have hiff := fin_val_add_one_eq_iff N b a
  split_ifs <;> simp at * <;> omega

private lemma commute_cellShiftOp_sshHamiltonianGen_one (N : ℕ) [NeZero N]
    (v₁ v₂ w₁ w₂ : ℂ) :
    Commute (cellShiftOp N) (sshHamiltonianGen N v₁ v₂ w₁ w₂ 1) := by
  unfold Commute SemiconjBy
  rw [cellShiftOp_def, sshHamiltonianGen_def]
  dsimp only
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single (i - 1)
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (eq_sub_of_add_eq h.symm) hk)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left_iff.mpr fun h ↦ absurd (sub_add_cancel i 1).symm h,
      Finset.sum_eq_single (j + 1)
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [sshBlockAB_one_eq, sshBlockAB_one_eq]
    have h1 : (i - 1 = j) ↔ (i = j + 1) := sub_eq_iff_eq_add
    have h2 : (i - 1 = j + 1) ↔ (i = j + 1 + 1) := sub_eq_iff_eq_add
    simp only [h1, h2]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single (i - 1)
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (eq_sub_of_add_eq h.symm) hk)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left_iff.mpr fun h ↦ absurd (sub_add_cancel i 1).symm h,
      Finset.sum_eq_single (j + 1)
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [sshBlockBA_one_eq, sshBlockBA_one_eq]
    have h1 : (i - 1 = j) ↔ (i = j + 1) := sub_eq_iff_eq_add
    have h2 : (j = i - 1 + 1) ↔ (j + 1 = i + 1) := by
      rw [sub_add_cancel]; exact ⟨fun h ↦ by rw [h], fun h ↦ add_right_cancel h⟩
    simp only [h1, h2]

/-- Discrete unit-cell translation symmetry `[T(a), H_D(t)] = 0` under periodic boundary
conditions `l = 1` (Section 3, line 271 of `DrivenNonHerSSH7.tex`). -/
theorem commute_cellShiftOp_drivenSSHHamiltonian_one (N : ℕ) [NeZero N]
    (v w θ A₀ Ω t : ℝ) :
    Commute (cellShiftOp N) (drivenSSHHamiltonian N v w θ 1 A₀ Ω t) := by
  rw [drivenSSHHamiltonian_def]
  exact commute_cellShiftOp_sshHamiltonianGen_one N _ _ _ _

/-- Floquet quasienergy harmonic shift (Section 3, line 280 and Eq. (28) of
`DrivenNonHerSSH7.tex`): multiplying a Floquet–Bloch eigenmode `u(t)` of quasienergy `ε` by
`exp(i m Ω t)` produces a Floquet–Bloch eigenmode of shifted quasienergy `ε + m Ω`. -/
theorem floquet_quasienergy_harmonic_shift (v w θ A₀ Ω k : ℝ) (ε : ℂ) (m : ℤ)
    (u : ℝ → Fin 2 → ℂ) (t : ℝ) (hu : DifferentiableAt ℝ u t)
    (heig : (blochHamiltonian v w θ (k + A₀ * Real.sin (Ω * t))).mulVec (u t) -
      Complex.I • deriv u t = ε • u t) :
    let u' : ℝ → Fin 2 → ℂ := fun s ↦ Complex.exp (Complex.I * (m : ℂ) * (Ω : ℂ) * s) • u s
    (blochHamiltonian v w θ (k + A₀ * Real.sin (Ω * t))).mulVec (u' t) -
      Complex.I • deriv u' t = (ε + (m : ℂ) * (Ω : ℂ)) • u' t := by
  intro u'
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (m : ℂ) * (Ω : ℂ) * (s : ℂ))
      (Complex.I * (m : ℂ) * (Ω : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (m : ℂ) * (Ω : ℂ))
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (Ω : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)) *
        (Complex.I * (m : ℂ) * (Ω : ℂ))) t :=
    Complex.hasDerivAt_exp _ |>.comp t harg
  have hprod : deriv u' t =
      Complex.exp (Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)) • deriv u t +
        (Complex.exp (Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)) *
          (Complex.I * (m : ℂ) * (Ω : ℂ))) • u t :=
    (hexp.smul hu.hasDerivAt).deriv
  set φ : ℂ := Complex.exp (Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ))
  have hmulVec : (blochHamiltonian v w θ (k + A₀ * Real.sin (Ω * t))).mulVec (u' t) =
      φ • (blochHamiltonian v w θ (k + A₀ * Real.sin (Ω * t))).mulVec (u t) := by
    dsimp only [u', φ]
    rw [Matrix.mulVec_smul]
  rw [hmulVec, hprod]
  ext j
  have hj := congrFun heig j
  simp only [u', φ, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hj ⊢
  linear_combination φ * hj - (m : ℂ) * (Ω : ℂ) * φ * u t j * Complex.I_mul_I

/-! ### Exact Sambe–Fourier matrix elements of the Floquet–Bloch operator -/

/-- Sambe-space Fourier basis mode `|m, b⟩` with temporal harmonic `exp(-i m Ω t)` and
sublattice basis vector `Pi.single b 1`. -/
noncomputable def sambeFourierBasis (Ω : ℝ) (m : ℤ) (b : Fin 2) (t : ℝ) : Fin 2 → ℂ :=
  Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)) • Pi.single b 1

lemma sambeFourierBasis_def (Ω : ℝ) (m : ℤ) (b : Fin 2) :
    sambeFourierBasis Ω m b =
      fun t : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)) • Pi.single b 1 := by
  unfold sambeFourierBasis; rfl

@[simp]
lemma sambeFourierBasis_apply (Ω : ℝ) (m : ℤ) (b : Fin 2) (t : ℝ) :
    sambeFourierBasis Ω m b t =
      Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)) • Pi.single b 1 := by
  unfold sambeFourierBasis; rfl

private lemma deriv_sambeFourierBasis (Ω : ℝ) (m : ℤ) (b : Fin 2) (t : ℝ) :
    deriv (sambeFourierBasis Ω m b) t =
      (Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)) *
        (-Complex.I * (m : ℂ) * (Ω : ℂ))) • Pi.single b 1 := by
  have harg : HasDerivAt (fun s : ℝ ↦ -Complex.I * (m : ℂ) * (Ω : ℂ) * (s : ℂ))
      (-Complex.I * (m : ℂ) * (Ω : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (m : ℂ) * (Ω : ℂ))
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (s : ℂ)))
      (Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)) *
        (-Complex.I * (m : ℂ) * (Ω : ℂ))) t :=
    Complex.hasDerivAt_exp _ |>.comp t harg
  let e : Fin 2 → ℂ := Pi.single b 1
  have hd := (hexp.smul (hasDerivAt_const t e)).deriv
  rw [sambeFourierBasis_def]
  change deriv ((fun s : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (s : ℂ))) •
    fun _ : ℝ ↦ e) t = _
  rw [hd]
  dsimp only [e]
  simp only [smul_zero, zero_add]

private lemma integral_cexp_int_zero_two_pi (n : ℤ) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (u : ℂ))) =
      if n = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [sub_zero, real_smul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hc : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) /
            (Complex.I * (n : ℂ)))
          (Complex.exp (Complex.I * (n : ℂ) * (u : ℂ))) u := by
      intro u _
      have ha : HasDerivAt (fun x : ℝ ↦ Complex.I * (n : ℂ) * (x : ℂ))
          (Complex.I * (n : ℂ)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (n : ℂ))
      refine ((Complex.hasDerivAt_exp _ |>.comp u ha).div_const
        (Complex.I * (n : ℂ))).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc]
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) MeasureTheory.volume 0
          (2 * Real.pi) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (Complex.I * (n : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      have harg : Complex.I * (n : ℂ) * (2 * (Real.pi : ℂ)) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    push_cast
    rw [h2pi, mul_zero, Complex.exp_zero, sub_self]

private lemma integral_cexp_bessel_zero_two_pi (n : ℤ) (z : ℂ) :
    (∫ u in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (z * Real.sin u - (n : ℂ) * (u : ℂ)))) =
      2 * (Real.pi : ℂ) * Complex.besselJ n z := by
  let f : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (z * Real.sin u - (n : ℂ) * (u : ℂ)))
  have hper : Function.Periodic f (2 * Real.pi) := fun u ↦ by
    dsimp only [f]
    have harg :
        Complex.I * (z * Real.sin (u + 2 * Real.pi) -
          (n : ℂ) * ((u + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * (z * Real.sin u - (n : ℂ) * (u : ℂ)) +
          (-n : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [Real.sin_add_two_pi]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  change ∫ u in (0 : ℝ)..(2 * Real.pi), f u = _
  rw [← hshift, Complex.besselJ_int_eq_integral n z, mul_inv_cancel_left₀ hpi]

/-- Exact Sambe–Fourier matrix elements `⟨⟨m', a | ℋ_k(t) | m, b⟩⟩` of the Floquet–Bloch
operator `ℋ_k(t) = H(k + A(t)) - i ∂_t` (Section 3, Eqs. (29)–(30) of `DrivenNonHerSSH7.tex`,
with the Kronecker delta `δ_{m',m}` multiplying `v`). -/
theorem sambe_floquetBloch_matrix_elements (v w θ A₀ Ω k : ℝ) (hΩ : 0 < Ω)
    (m' m : ℤ) (a b : Fin 2) :
    sambeInner Ω (sambeFourierBasis Ω m' a)
      (fun t ↦ (blochHamiltonian v w θ (k + vectorPotential A₀ Ω t)).mulVec
          (sambeFourierBasis Ω m b t) -
        Complex.I • deriv (sambeFourierBasis Ω m b) t) =
      floquetBlochBlock v w θ A₀ Ω k m' m a b := by
  have hΩ_ne : Ω ≠ 0 := hΩ.ne'
  have hΩC_ne : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ_ne
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hstar (t : ℝ) :
      star (Complex.exp (-Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ)) := by
    have harg : -Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ) =
        ((-(m' : ℝ) * Ω * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.star_def, ← Complex.exp_conj]
    congr 1; simp; ring
  have hexp_prod (t : ℝ) :
      Complex.exp (Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * ((Ω * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hchange (g : ℝ → ℂ) :
      (Ω / (2 * Real.pi) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), g (Ω * t) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
    have hmul := intervalIntegral.integral_comp_mul_left g hΩ_ne
      (a := (0 : ℝ)) (b := 2 * Real.pi / Ω)
    rw [mul_zero, mul_div_cancel₀ _ hΩ_ne, Complex.real_smul] at hmul
    rw [hmul, ← mul_assoc]
    congr 1
    have hcast : ((Ω⁻¹ : ℝ) : ℂ) = (Ω : ℂ)⁻¹ := Complex.ofReal_inv Ω
    rw [hcast]
    field_simp [hΩC_ne, h2pi_ne]
  have fin2_cases : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c ↦ by fin_cases c <;> simp
  have hdiag_aux (c : Fin 2) :
      sambeInner Ω (sambeFourierBasis Ω m' c)
        (fun t ↦ (blochHamiltonian v w θ (k + vectorPotential A₀ Ω t)).mulVec
            (sambeFourierBasis Ω m c t) -
          Complex.I • deriv (sambeFourierBasis Ω m c) t) =
        -(m' : ℂ) * (Ω : ℂ) * (if m' = m then 1 else 0) := by
    rw [sambeInner_def]
    have hcongr :
        (∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
          (star (sambeFourierBasis Ω m' c t 0) *
              ((blochHamiltonian v w θ (k + vectorPotential A₀ Ω t)).mulVec
                  (sambeFourierBasis Ω m c t) -
                Complex.I • deriv (sambeFourierBasis Ω m c) t) 0 +
            star (sambeFourierBasis Ω m' c t 1) *
              ((blochHamiltonian v w θ (k + vectorPotential A₀ Ω t)).mulVec
                  (sambeFourierBasis Ω m c t) -
                Complex.I • deriv (sambeFourierBasis Ω m c) t) 1)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
          (-(m : ℂ) * (Ω : ℂ)) * Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * (Ω * t : ℝ)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rcases fin2_cases c with rfl | rfl <;>
        (simp only [sambeFourierBasis_apply, deriv_sambeFourierBasis, Pi.single_apply,
           Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero,
           star_zero, zero_mul, add_zero, zero_add, zero_sub, Pi.sub_apply, Pi.smul_apply,
           Matrix.mulVec, dotProduct, Fin.sum_univ_two, blochHamiltonian_zero_zero,
           blochHamiltonian_zero_one, blochHamiltonian_one_zero, blochHamiltonian_one_one, hstar]
         rw [mul_neg, ← mul_assoc (Complex.exp _),
           mul_right_comm (Complex.exp _) Complex.I,
           ← mul_assoc (Complex.exp (Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ))),
           hexp_prod]
         have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
         linear_combination (m : ℂ) * (Ω : ℂ) *
           Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * ((Ω * t : ℝ) : ℂ)) * hI2)
    rw [hcongr, intervalIntegral.integral_const_mul, mul_left_comm,
      hchange (fun u ↦ Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * u)),
      integral_cexp_int_zero_two_pi]
    by_cases hmn : m' = m
    · subst hmn
      simp only [sub_self, ↓reduceIte]
      field_simp [h2pi_ne]
    · simp [hmn, sub_ne_zero.mpr hmn]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · rw [hdiag_aux 0, floquetBlochBlock_zero_zero]
  · rw [sambeInner_def]
    have hcongr :
        (∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
          (star (sambeFourierBasis Ω m' 0 t 0) *
              ((blochHamiltonian v w θ (k + vectorPotential A₀ Ω t)).mulVec
                  (sambeFourierBasis Ω m 1 t) -
                Complex.I • deriv (sambeFourierBasis Ω m 1) t) 0 +
            star (sambeFourierBasis Ω m' 0 t 1) *
              ((blochHamiltonian v w θ (k + vectorPotential A₀ Ω t)).mulVec
                  (sambeFourierBasis Ω m 1 t) -
                Complex.I • deriv (sambeFourierBasis Ω m 1) t) 1)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
          ((v : ℂ) * Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * (Ω * t : ℝ)) +
            (w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) *
              Complex.exp (Complex.I * ((A₀ : ℂ) * Real.sin (Ω * t) -
                ((m - m' : ℤ) : ℂ) * (Ω * t : ℝ)))) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [sambeFourierBasis_apply, deriv_sambeFourierBasis, Pi.single_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero,
        star_zero, zero_mul, add_zero, zero_add, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, blochHamiltonian_zero_zero, blochHamiltonian_zero_one,
        blochUpper_def, vectorPotential_def, sub_zero, hstar]
      calc Complex.exp (Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ)) *
              (((w : ℂ) * Complex.exp (Complex.I * ((k + A₀ * Real.sin (Ω * t) : ℝ) : ℂ)) +
                (v : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)))
          = (v : ℂ) * (Complex.exp (Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ))) +
            (w : ℂ) * (Complex.exp (Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * ((k + A₀ * Real.sin (Ω * t) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ))) := by ring
        _ = (v : ℂ) * Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * ((Ω * t : ℝ) : ℂ)) +
              (w : ℂ) * (Complex.exp (Complex.I * (k : ℂ)) *
                Complex.exp (Complex.I * ((A₀ : ℂ) * Real.sin (Ω * t) -
                  ((m - m' : ℤ) : ℂ) * ((Ω * t : ℝ) : ℂ)))) := by
            rw [hexp_prod, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 3; push_cast; ring
        _ = _ := by ring
    rw [hcongr,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mul_add, mul_left_comm _ (v : ℂ),
      mul_left_comm _ ((w : ℂ) * Complex.exp (Complex.I * (k : ℂ))),
      hchange (fun u ↦ Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * u)),
      hchange (fun u ↦ Complex.exp (Complex.I * ((A₀ : ℂ) * Real.sin u -
        ((m - m' : ℤ) : ℂ) * u))),
      integral_cexp_int_zero_two_pi, integral_cexp_bessel_zero_two_pi,
      floquetBlochBlock_zero_one]
    congr 1
    · by_cases hmn : m' = m
      · subst hmn
        simp only [sub_self, ↓reduceIte, mul_one]
        field_simp [h2pi_ne]
      · simp [hmn, sub_ne_zero.mpr hmn]
    · rw [inv_mul_cancel_left₀ h2pi_ne]
      push_cast; rfl
  · rw [sambeInner_def]
    have hcongr :
        (∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
          (star (sambeFourierBasis Ω m' 1 t 0) *
              ((blochHamiltonian v w θ (k + vectorPotential A₀ Ω t)).mulVec
                  (sambeFourierBasis Ω m 0 t) -
                Complex.I • deriv (sambeFourierBasis Ω m 0) t) 0 +
            star (sambeFourierBasis Ω m' 1 t 1) *
              ((blochHamiltonian v w θ (k + vectorPotential A₀ Ω t)).mulVec
                  (sambeFourierBasis Ω m 0 t) -
                Complex.I • deriv (sambeFourierBasis Ω m 0) t) 1)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
          ((v : ℂ) * Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * (Ω * t : ℝ)) +
            (w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) *
              Complex.exp (Complex.I * ((-A₀ : ℂ) * Real.sin (Ω * t) -
                ((m - m' : ℤ) : ℂ) * (Ω * t : ℝ)))) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [sambeFourierBasis_apply, deriv_sambeFourierBasis, Pi.single_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero,
        star_zero, zero_mul, add_zero, zero_add, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, blochHamiltonian_one_zero, blochHamiltonian_one_one,
        blochLower_def, vectorPotential_def, sub_zero, hstar]
      calc Complex.exp (Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ)) *
              (((w : ℂ) * Complex.exp ((θ : ℂ) -
                Complex.I * ((k + A₀ * Real.sin (Ω * t) : ℝ) : ℂ)) + (v : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ)))
          = (v : ℂ) * (Complex.exp (Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ))) +
            (w : ℂ) * (Complex.exp (Complex.I * (m' : ℂ) * (Ω : ℂ) * (t : ℂ)) *
              Complex.exp ((θ : ℂ) - Complex.I * ((k + A₀ * Real.sin (Ω * t) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * (Ω : ℂ) * (t : ℂ))) := by ring
        _ = (v : ℂ) * Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * ((Ω * t : ℝ) : ℂ)) +
              (w : ℂ) * (Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) *
                Complex.exp (Complex.I * ((-A₀ : ℂ) * Real.sin (Ω * t) -
                  ((m - m' : ℤ) : ℂ) * ((Ω * t : ℝ) : ℂ)))) := by
            rw [hexp_prod, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 3; push_cast; ring
        _ = _ := by ring
    rw [hcongr,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mul_add, mul_left_comm _ (v : ℂ),
      mul_left_comm _ ((w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ))),
      hchange (fun u ↦ Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * u)),
      hchange (fun u ↦ Complex.exp (Complex.I * ((-A₀ : ℂ) * Real.sin u -
        ((m - m' : ℤ) : ℂ) * u))),
      integral_cexp_int_zero_two_pi, integral_cexp_bessel_zero_two_pi,
      floquetBlochBlock_one_zero]
    congr 1
    · by_cases hmn : m' = m
      · subst hmn
        simp only [sub_self, ↓reduceIte, mul_one]
        field_simp [h2pi_ne]
      · simp [hmn, sub_ne_zero.mpr hmn]
    · rw [inv_mul_cancel_left₀ h2pi_ne, Complex.besselJ_int_neg, ← Complex.besselJ_neg_int]
      congr 2; push_cast; ring
  · rw [hdiag_aux 1, floquetBlochBlock_one_one]

/-- Concrete witness to the unguarded off-diagonal formula in Eq. (30) of `DrivenNonHerSSH7.tex`:
for `v = 1`, `w = 0`, `m' = 0`, `m = 1`, the exact Sambe–Fourier block entry vanishes while the
source formula without `δ_{m',m}` evaluates to `1`. -/
theorem floquetBlochBlock_off_diagonal_v_discrepancy :
    floquetBlochBlock 1 0 0 0 1 0 0 1 0 1 = 0 ∧
      floquetBlochBlockSource 1 0 0 0 1 0 0 1 0 1 = 1 := by
  simp

/-! ### High-frequency effective Hamiltonian and driving-induced topological transitions -/

/-- Diagonal Fourier block decomposition `[\mathcal{H}_{m,m}(k)] = -m Ω I_2 + \mathcal{H}_0(k)`
(Section 3, Eqs. (31)–(32) of `DrivenNonHerSSH7.tex`, lines 316–326). -/
theorem floquetBlochBlock_diag_eq (v w θ A₀ Ω k : ℝ) (m : ℤ) :
    floquetBlochBlock v w θ A₀ Ω k m m =
      (-(m : ℂ) * (Ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        effFloquetHamiltonian v w θ A₀ k := by
  have hb : (Real.besselJ 0 A₀ : ℂ) = Complex.besselJ 0 (A₀ : ℂ) := by
    simpa using Real.ofReal_besselJ_intCast 0 A₀
  ext i j
  rw [effFloquetHamiltonian_def]
  fin_cases i <;> fin_cases j <;> simp [blochUpper_def, blochLower_def, hb] <;> ring

/-- The high-frequency effective Floquet Hamiltonian `\mathcal{H}_0(k)` equals the undriven
Bloch Hamiltonian `H(k)` with renormalized intercell hopping `w ↦ w * J_0(A₀)` (Section 3,
Eq. (32) and line 329 of `DrivenNonHerSSH7.tex`). -/
theorem effFloquetHamiltonian_eq_renormalized (v w θ A₀ k : ℝ) :
    effFloquetHamiltonian v w θ A₀ k = blochHamiltonian v (w * Real.besselJ 0 A₀) θ k :=
  effFloquetHamiltonian_def v w θ A₀ k

/-- Phase characterization of the high-frequency effective Floquet Hamiltonian in terms of the
renormalized intercell hopping `w * J_0(A₀)` (Section 3, Eq. (33) and lines 333–340 of
`DrivenNonHerSSH7.tex`). -/
theorem effFloquet_phase_characterization {v w θ A₀ : ℝ} (hv : 0 < v) (hθ : 0 < θ) :
    (∀ k, effFloquetHamiltonian v w θ A₀ k =
      blochHamiltonian v (w * Real.besselJ 0 A₀) θ k) ∧
    (|w * Real.besselJ 0 A₀| < v * Real.exp (-θ) →
      classifyPhase ((w * Real.besselJ 0 A₀) / v) θ = .trivialInsulator) ∧
    (v < |w * Real.besselJ 0 A₀| →
      classifyPhase ((w * Real.besselJ 0 A₀) / v) θ = .nontrivialInsulator) ∧
    (v * Real.exp (-θ) < |w * Real.besselJ 0 A₀| ∧ |w * Real.besselJ 0 A₀| < v →
      classifyPhase ((w * Real.besselJ 0 A₀) / v) θ = .mobiusMetal) := by
  have hexp_lt : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have habs_div : |(w * Real.besselJ 0 A₀) / v| = |w * Real.besselJ 0 A₀| / v := by
    rw [abs_div, abs_of_pos hv]
  refine ⟨fun k ↦ effFloquetHamiltonian_def v w θ A₀ k, ?_, ?_, ?_⟩
  · intro hlt
    have hlt' : |(w * Real.besselJ 0 A₀) / v| < Real.exp (-θ) := by
      rw [habs_div, div_lt_iff₀ hv]
      linarith
    rw [classifyPhase_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt' h]
  · intro hgt
    have hgt1 : 1 < |(w * Real.besselJ 0 A₀) / v| := by rwa [habs_div, one_lt_div hv]
    rw [classifyPhase_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (hexp_lt.le.trans hgt1.le))),
      ite_eq_left_iff.mpr fun h ↦ absurd hgt1 h]
  · rintro ⟨hlt_lo, hlt_hi⟩
    have hlo : Real.exp (-θ) < |(w * Real.besselJ 0 A₀) / v| := by
      rw [habs_div, lt_div_iff₀ hv]
      linarith
    have hhi : |(w * Real.besselJ 0 A₀) / v| < 1 := by
      rwa [habs_div, div_lt_one hv]
    rw [classifyPhase_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlo.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hhi.le))]

/-- In the high-frequency trivial insulator regime `|w * J_0(A₀)| < v * exp (-θ)`, the
bi-orthonormal Pancharatnam–Zak phase of the effective Floquet Hamiltonian `H_0(k)` vanishes:
`γ_±(2π) = 0` (Section 3, Eq. (34) and lines 335–340 of `DrivenNonHerSSH7.tex`). -/
theorem effFloquet_zakPhase2Pi_trivialInsulator (s : Bool) {v w θ A₀ : ℝ} (hv : 0 < v)
    (hθ : 0 ≤ θ) (hw : |w * Real.besselJ 0 A₀| < v * Real.exp (-θ)) {lam : ℝ → ℝ}
    (hlam : ContDiff ℝ 1 lam) (hlam_per : lam (2 * Real.pi) = lam 0) :
    zakPhase2Pi (leftBlochVec s v (w * Real.besselJ 0 A₀) θ lam)
      (rightBlochVec s v (w * Real.besselJ 0 A₀) θ lam) = 0 :=
  zakPhase2Pi_trivialInsulator s hv hθ hw hlam hlam_per

/-- In the high-frequency non-trivial insulator regime `v < |w * J_0(A₀)|`, the bi-orthonormal
Pancharatnam–Zak phase of the effective Floquet Hamiltonian `H_0(k)` equals `π`: `γ_±(2π) = π`
(Section 3, Eq. (34) and lines 335–340 of `DrivenNonHerSSH7.tex`). -/
theorem effFloquet_zakPhase2Pi_nontrivialInsulator (s : Bool) {v w θ A₀ : ℝ} (hv : 0 < v)
    (hθ : 0 ≤ θ) (hw : v < |w * Real.besselJ 0 A₀|) {lam : ℝ → ℝ}
    (hlam : ContDiff ℝ 1 lam) (hlam_per : lam (2 * Real.pi) = lam 0) :
    zakPhase2Pi (leftBlochVec s v (w * Real.besselJ 0 A₀) θ lam)
      (rightBlochVec s v (w * Real.besselJ 0 A₀) θ lam) = (Real.pi : ℂ) :=
  zakPhase2Pi_nontrivialInsulator s hv hθ hw hlam hlam_per

/-- In the high-frequency Möbius metallic regime `v * exp (-θ) < |w * J_0(A₀)| < v`, the
two-circuit bi-orthonormal Pancharatnam–Zak phase of the effective Floquet Hamiltonian `H_0(k)`
equals `π`: `γ(4π) = π` (Section 3, Eq. (34) and lines 335–340 of `DrivenNonHerSSH7.tex`). -/
theorem effFloquet_zakPhase4Pi_mobiusMetal (s : Bool) {v w θ A₀ : ℝ} (hv : 0 < v)
    (hlow : v * Real.exp (-θ) < |w * Real.besselJ 0 A₀|)
    (hhigh : |w * Real.besselJ 0 A₀| < v) {lam : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam)
    (hlam_per : lam (4 * Real.pi) = lam 0) :
    zakPhase4Pi (mobiusLeftVec s v (w * Real.besselJ 0 A₀) θ lam)
      (mobiusRightVec s v (w * Real.besselJ 0 A₀) θ lam) = (Real.pi : ℂ) :=
  zakPhase4Pi_mobiusMetal s hv hlow hhigh hlam hlam_per

/-- Driving-induced topological phase transitions (Section 3, lines 333–340 and Fig. 4 of
`DrivenNonHerSSH7.tex`): for `0 < v < w` and `0 < θ`, increasing the driving amplitude `A₀`
steers the high-frequency system from the non-trivial insulator (`A₀ = 0`) through the Möbius
metallic phase (`A₀ ∈ (0, j_{0,1})`) into the trivial insulator (`A₀ = j_{0,1}`), with infinitely
many trivial-insulator zeros `A₀ > 0` and re-entry into both the Möbius metallic and non-trivial
insulator phases when `1 < (w / v) * |J_0(4)|`. -/
theorem driving_amplitude_induces_all_three_phases {v w θ : ℝ}
    (hv : 0 < v) (hvw : v < w) (hθ : 0 < θ) :
    classifyPhase ((w * Real.besselJ 0 0) / v) θ = .nontrivialInsulator ∧
    classifyPhase ((w * Real.besselJ 0 (Real.besselJZero 1)) / v) θ = .trivialInsulator ∧
    (∃ A₀ ∈ Set.Ioo 0 (Real.besselJZero 1),
      classifyPhase ((w * Real.besselJ 0 A₀) / v) θ = .mobiusMetal) ∧
    {A₀ : ℝ | 0 < A₀ ∧
      classifyPhase ((w * Real.besselJ 0 A₀) / v) θ = .trivialInsulator}.Infinite ∧
    (1 < (w / v) * |Real.besselJ 0 4| →
      classifyPhase ((w * Real.besselJ 0 4) / v) θ = .nontrivialInsulator ∧
      ∃ A₁ ∈ Set.Ioo (Real.besselJZero 1) 4,
        classifyPhase ((w * Real.besselJ 0 A₁) / v) θ = .mobiusMetal) := by
  have hw : 0 < w := hv.trans hvw
  have hexp_pos : 0 < Real.exp (-θ) := Real.exp_pos (-θ)
  have hexp_lt : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have hj1_pos : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
  have hcont_J0 : Continuous (Real.besselJ 0) := by
    simpa using Real.continuous_besselJ_natCast 0
  have htriv_of_zero : ∀ A₀, Real.besselJ 0 A₀ = 0 →
      classifyPhase ((w * Real.besselJ 0 A₀) / v) θ = .trivialInsulator := by
    intro A₀ hA₀
    rw [hA₀, mul_zero, zero_div, classifyPhase_def, abs_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hexp_pos h]
  have hnontriv : classifyPhase ((w * Real.besselJ 0 0) / v) θ = .nontrivialInsulator := by
    rw [Real.besselJ_zero_zero, mul_one, classifyPhase_def, abs_of_pos (div_pos hw hv)]
    have hgt1 : 1 < w / v := (one_lt_div hv).mpr hvw
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (hexp_lt.le.trans hgt1.le))),
      ite_eq_left_iff.mpr fun h ↦ absurd hgt1 h]
  have htriv1 : classifyPhase ((w * Real.besselJ 0 (Real.besselJZero 1)) / v) θ =
      .trivialInsulator :=
    htriv_of_zero _ (Real.besselJ_besselJZero le_rfl)
  let y : ℝ := (Real.exp (-θ) + 1) / 2
  have hy_lo : Real.exp (-θ) < y := by dsimp [y]; linarith
  have hy_hi : y < 1 := by dsimp [y]; linarith
  have hy_pos : 0 < y := hexp_pos.trans hy_lo
  have hmob1 : ∃ A₀ ∈ Set.Ioo 0 (Real.besselJZero 1),
      classifyPhase ((w * Real.besselJ 0 A₀) / v) θ = .mobiusMetal := by
    let f : ℝ → ℝ := fun A ↦ (w * Real.besselJ 0 A) / v
    have hf_cont : Continuous f := (continuous_const.mul hcont_J0).div_const v
    have hf0 : f 0 = w / v := by simp [f]
    have hfj1 : f (Real.besselJZero 1) = 0 := by
      change (w * Real.besselJ 0 (Real.besselJZero 1)) / v = 0
      rw [Real.besselJ_besselJZero le_rfl]; simp
    have hy_mem : y ∈ Set.Ioo (f (Real.besselJZero 1)) (f 0) := by
      rw [hfj1, hf0]
      exact ⟨hy_pos, hy_hi.trans ((one_lt_div hv).mpr hvw)⟩
    obtain ⟨A₀, hA₀_mem, hA₀_eq⟩ :=
      intermediate_value_Ioo' hj1_pos.le hf_cont.continuousOn hy_mem
    refine ⟨A₀, hA₀_mem, ?_⟩
    change classifyPhase (f A₀) θ = .mobiusMetal
    rw [hA₀_eq, classifyPhase_def, abs_of_pos hy_pos,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy_lo.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy_hi.le))]
  have hinf :
      {A₀ : ℝ | 0 < A₀ ∧
        classifyPhase ((w * Real.besselJ 0 A₀) / v) θ = .trivialInsulator}.Infinite :=
    Real.infinite_posZeros_besselJ_zero.mono
      fun A₀ (h : A₀ ∈ {x : ℝ | 0 < x ∧ Real.besselJ 0 x = 0}) ↦
        ⟨h.1, htriv_of_zero A₀ h.2⟩
  refine ⟨hnontriv, htriv1, hmob1, hinf, ?_⟩
  intro hre
  have hj1_lt_4 : Real.besselJZero 1 < 4 := by
    obtain ⟨x, hx, hx0⟩ := Real.exists_besselJ_zero_mem_Icc (by norm_num : (0 : ℝ) < 1 / 2)
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_lt_4 : x < 4 := by linarith [hx.2, Real.pi_lt_d2]
    obtain ⟨k, hk, rfl⟩ := (Real.besselJ_zero_eq_zero_iff_exists_besselJZero hx_pos).mp hx0
    exact (Real.strictMono_besselJZero.monotone hk).trans_lt hx_lt_4
  have habs4 : 1 < |(w * Real.besselJ 0 4) / v| := by
    rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos hv, mul_div_right_comm]
    exact hre
  refine ⟨?_, ?_⟩
  · rw [classifyPhase_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (hexp_lt.le.trans habs4.le))),
      ite_eq_left_iff.mpr fun h ↦ absurd habs4 h]
  · let g : ℝ → ℝ := fun A ↦ |(w * Real.besselJ 0 A) / v|
    have hg_cont : Continuous g := ((continuous_const.mul hcont_J0).div_const v).abs
    have hgj1 : g (Real.besselJZero 1) = 0 := by
      change |(w * Real.besselJ 0 (Real.besselJZero 1)) / v| = 0
      rw [Real.besselJ_besselJZero le_rfl]
      simp
    have hy_mem : y ∈ Set.Ioo (g (Real.besselJZero 1)) (g 4) := by
      rw [hgj1]
      exact ⟨hy_pos, hy_hi.trans habs4⟩
    obtain ⟨A₁, hA₁_mem, hA₁_eq⟩ :=
      intermediate_value_Ioo hj1_lt_4.le hg_cont.continuousOn hy_mem
    refine ⟨A₁, hA₁_mem, ?_⟩
    rw [classifyPhase_def]
    change (if g A₁ < Real.exp (-θ) then TopologicalPhase.trivialInsulator
      else if 1 < g A₁ then TopologicalPhase.nontrivialInsulator
      else TopologicalPhase.mobiusMetal) = TopologicalPhase.mobiusMetal
    rw [hA₁_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy_lo.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy_hi.le))]

/-- Witness showing why absolute values `|w * J_0(A₀) / v|` are needed in Section 3 (lines
333–340 of `DrivenNonHerSSH7.tex`): there exist positive parameters `v, w, θ, A₀ > 0` with
`J_0(A₀) < 0` such that the signed ratio `κ̃ = w * J_0(A₀) / v = -2 < 0` fails the unsigned
condition `1 < κ̃`, yet the effective Floquet system is in the non-trivial insulator phase with
`γ_+(2π) = π`. -/
theorem effFloquet_negative_lobe_phase_witness {v θ : ℝ} (hv : 0 < v) (hθ : 0 < θ) :
    ∃ w A₀ : ℝ, 0 < w ∧ 0 < A₀ ∧
      (w * Real.besselJ 0 A₀) / v = -2 ∧
      classifyPhase ((w * Real.besselJ 0 A₀) / v) θ = .nontrivialInsulator ∧
      zakPhase2Pi (leftBlochVec true v (w * Real.besselJ 0 A₀) θ (fun _ ↦ 0))
        (rightBlochVec true v (w * Real.besselJ 0 A₀) θ (fun _ ↦ 0)) = (Real.pi : ℂ) := by
  set j₁ : ℝ := Real.besselJZero 1
  have hj₁_pos : 0 < j₁ := Real.besselJZero_pos le_rfl
  have hj₁_zero : Real.besselJ 0 j₁ = 0 := Real.besselJ_besselJZero le_rfl
  have hd : HasDerivAt (Real.besselJ 0) (deriv (Real.besselJ 0) j₁) j₁ := by
    have h0 := Real.hasDerivAt_besselJ_zero j₁
    rw [h0.deriv]
    exact h0
  have hd_ne : deriv (Real.besselJ 0) j₁ ≠ 0 :=
    Real.deriv_besselJ_zero_ne_zero_of_eq_zero hj₁_pos hj₁_zero
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd)
  have hneg : ∃ A₀ : ℝ, 0 < A₀ ∧ Real.besselJ 0 A₀ < 0 := by
    rcases lt_or_gt_of_ne hd_ne with hd_lt | hd_gt
    · have hev : ∀ᶠ t in nhdsWithin j₁ (Set.Ioi j₁),
          slope (Real.besselJ 0) j₁ t < 0 :=
        (hslope.mono_left (nhdsWithin_mono j₁ (fun _ hx ↦ ne_of_gt hx))).eventually
          (Iio_mem_nhds hd_lt)
      obtain ⟨A₀, hA₀_sl, hA₀_gt⟩ := (hev.and self_mem_nhdsWithin).exists
      have hsub : 0 < A₀ - j₁ := sub_pos.mpr hA₀_gt
      have hJ : Real.besselJ 0 A₀ < 0 := by
        rw [slope_def_field, hj₁_zero, sub_zero, div_lt_iff₀ hsub, zero_mul] at hA₀_sl
        exact hA₀_sl
      exact ⟨A₀, hj₁_pos.trans hA₀_gt, hJ⟩
    · have hev : ∀ᶠ t in nhdsWithin j₁ (Set.Iio j₁),
          0 < slope (Real.besselJ 0) j₁ t :=
        (hslope.mono_left (nhdsWithin_mono j₁ (fun _ hx ↦ ne_of_lt hx))).eventually
          (Ioi_mem_nhds hd_gt)
      have hpos_nhds : ∀ᶠ t in nhdsWithin j₁ (Set.Iio j₁), 0 < t :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hj₁_pos)
      obtain ⟨A₀, ⟨hA₀_sl, hA₀_pos⟩, hA₀_lt⟩ :=
        ((hev.and hpos_nhds).and self_mem_nhdsWithin).exists
      have hsub : A₀ - j₁ < 0 := sub_neg.mpr hA₀_lt
      have hJ : Real.besselJ 0 A₀ < 0 := by
        rw [slope_def_field, hj₁_zero, sub_zero, lt_div_iff_of_neg hsub, zero_mul] at hA₀_sl
        exact hA₀_sl
      exact ⟨A₀, hA₀_pos, hJ⟩
  obtain ⟨A₀, hA₀_pos, hJ_neg⟩ := hneg
  refine ⟨2 * v / (-Real.besselJ 0 A₀), A₀,
    div_pos (by linarith) (neg_pos.mpr hJ_neg), hA₀_pos, ?_, ?_, ?_⟩
  · have hJ_ne : Real.besselJ 0 A₀ ≠ 0 := ne_of_lt hJ_neg
    have hv_ne : v ≠ 0 := ne_of_gt hv
    field_simp [hJ_ne, hv_ne]
  · have hJ_ne : Real.besselJ 0 A₀ ≠ 0 := ne_of_lt hJ_neg
    have hv_ne : v ≠ 0 := ne_of_gt hv
    have hrat : (2 * v / -Real.besselJ 0 A₀ * Real.besselJ 0 A₀) / v = -2 := by
      field_simp [hJ_ne, hv_ne]
    rw [hrat, classifyPhase_def]
    have hexp_lt : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
    have habs : |(-2 : ℝ)| = 2 := by norm_num
    rw [habs, ite_eq_right_iff.mpr (fun h ↦ by linarith),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h)]
  · have hJ_ne : Real.besselJ 0 A₀ ≠ 0 := ne_of_lt hJ_neg
    have hmul : 2 * v / -Real.besselJ 0 A₀ * Real.besselJ 0 A₀ = -2 * v := by
      field_simp [hJ_ne]
    have habs : v < |2 * v / -Real.besselJ 0 A₀ * Real.besselJ 0 A₀| := by
      rw [hmul, show -2 * v = -(2 * v) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    exact effFloquet_zakPhase2Pi_nontrivialInsulator true hv hθ.le habs contDiff_const rfl

/-! ### Low-frequency adiabatic driving invariance -/

/-- Instantaneous adiabatic Bloch Hamiltonian `H(k + A(φ))` at dimensionless phase `φ = Ω t`
(Section 3, Eq. (38) of `DrivenNonHerSSH7.tex`, lines 388–392). -/
theorem instantaneousBlochHamiltonian_eq_shift (v w θ A₀ φ k : ℝ) :
    instantaneousBlochHamiltonian v w θ A₀ φ k =
      blochHamiltonian v w θ (k + A₀ * Real.sin φ) :=
  instantaneousBlochHamiltonian_def v w θ A₀ φ k

private lemma zakPhase_integral_shift_invariant (uLeft uRight : ℝ → Fin 2 → ℂ) (P : ℝ)
    (hLeft : Function.Periodic uLeft P) (hRight : Function.Periodic uRight P) (c : ℝ) :
    (∫ k in (0 : ℝ)..P, biorthDot (uLeft (k + c)) (deriv (fun x ↦ uRight (x + c)) k)) =
      ∫ k in (0 : ℝ)..P, biorthDot (uLeft k) (deriv uRight k) := by
  let g : ℝ → ℂ := fun k ↦ biorthDot (uLeft k) (deriv uRight k)
  have hderiv_shift : ∀ k : ℝ, deriv (fun x ↦ uRight (x + c)) k = deriv uRight (k + c) :=
    fun k ↦ deriv_comp_add_const uRight c k
  have hper_deriv : Function.Periodic (deriv uRight) P := fun k ↦ by
    have hfun : (fun x ↦ uRight (x + P)) = uRight := funext hRight
    rw [← deriv_comp_add_const uRight P k, hfun]
  have hper_g : Function.Periodic g P := fun k ↦ by
    dsimp only [g]
    rw [hLeft k, hper_deriv k]
  have hint_congr :
      (∫ k in (0 : ℝ)..P, biorthDot (uLeft (k + c)) (deriv (fun x ↦ uRight (x + c)) k)) =
      ∫ k in (0 : ℝ)..P, g (k + c) :=
    intervalIntegral.integral_congr fun k _ ↦ by simp only [g, hderiv_shift]
  rw [hint_congr, intervalIntegral.integral_comp_add_right g c,
    show (0 : ℝ) + c = c by ring, show P + c = c + P by ring]
  simpa [g] using hper_g.intervalIntegral_add_eq c 0

/-- Wavevector-shift invariance of the `2π`-circuit bi-orthonormal Pancharatnam–Zak phase
`γ(2π)` for `2π`-periodic bi-orthonormal Bloch states (Section 3, line 393 of
`DrivenNonHerSSH7.tex`). -/
theorem zakPhase2Pi_shift_invariant (uLeft uRight : ℝ → Fin 2 → ℂ)
    (hLeft : Function.Periodic uLeft (2 * Real.pi))
    (hRight : Function.Periodic uRight (2 * Real.pi))
    (hnorm : ∀ k, biorthDot (uLeft k) (uRight k) = 1) (c : ℝ) :
    zakPhase2Pi (fun k ↦ uLeft (k + c)) (fun k ↦ uRight (k + c)) =
      zakPhase2Pi uLeft uRight := by
  rw [zakPhase2Pi_def, zakPhase2Pi_def]
  have hbnd_shift : biorthDot (uLeft (0 + c)) (uRight (2 * Real.pi + c)) = 1 := by
    rw [zero_add, add_comm (2 * Real.pi) c, hRight c, hnorm c]
  have hbnd_orig : biorthDot (uLeft 0) (uRight (2 * Real.pi)) = 1 := by
    rw [← zero_add (2 * Real.pi), hRight 0, hnorm 0]
  rw [hbnd_shift, hbnd_orig, zakPhase_integral_shift_invariant uLeft uRight _ hLeft hRight c]

/-- Wavevector-shift invariance of the `4π`-circuit bi-orthonormal Pancharatnam–Zak phase
`γ(4π)` for `4π`-periodic bi-orthonormal Bloch states in the Möbius metallic phase (Section 3,
line 393 of `DrivenNonHerSSH7.tex`). -/
theorem zakPhase4Pi_shift_invariant (uLeft uRight : ℝ → Fin 2 → ℂ)
    (hLeft : Function.Periodic uLeft (4 * Real.pi))
    (hRight : Function.Periodic uRight (4 * Real.pi))
    (hnorm : ∀ k, biorthDot (uLeft k) (uRight k) = 1) (c : ℝ) :
    zakPhase4Pi (fun k ↦ uLeft (k + c)) (fun k ↦ uRight (k + c)) =
      zakPhase4Pi uLeft uRight := by
  rw [zakPhase4Pi_def, zakPhase4Pi_def]
  have hbnd_shift : biorthDot (uLeft (0 + c)) (uRight (4 * Real.pi + c)) = 1 := by
    rw [zero_add, add_comm (4 * Real.pi) c, hRight c, hnorm c]
  have hbnd_orig : biorthDot (uLeft 0) (uRight (4 * Real.pi)) = 1 := by
    rw [← zero_add (4 * Real.pi), hRight 0, hnorm 0]
  rw [hbnd_shift, hbnd_orig, zakPhase_integral_shift_invariant uLeft uRight _ hLeft hRight c]

/-- Low-frequency adiabatic driving invariance (Section 3, line 393 of `DrivenNonHerSSH7.tex`):
evolving along the instantaneous Bloch states `|u_±(k + A(φ))⟩` leaves both `γ(2π)` and `γ(4π)`
unchanged for any driving amplitude `A₀` and phase `φ`. -/
theorem adiabatic_zakPhase_invariant (uLeft uRight : ℝ → Fin 2 → ℂ)
    (hLeft : Function.Periodic uLeft (2 * Real.pi))
    (hRight : Function.Periodic uRight (2 * Real.pi))
    (hnorm : ∀ k, biorthDot (uLeft k) (uRight k) = 1) (A₀ φ : ℝ) :
    zakPhase2Pi (fun k ↦ uLeft (k + A₀ * Real.sin φ))
        (fun k ↦ uRight (k + A₀ * Real.sin φ)) = zakPhase2Pi uLeft uRight ∧
      zakPhase4Pi (fun k ↦ uLeft (k + A₀ * Real.sin φ))
        (fun k ↦ uRight (k + A₀ * Real.sin φ)) = zakPhase4Pi uLeft uRight := by
  have hLeft4 : Function.Periodic uLeft (4 * Real.pi) := fun k ↦ by
    rw [show k + 4 * Real.pi = (k + 2 * Real.pi) + 2 * Real.pi by ring, hLeft, hLeft]
  have hRight4 : Function.Periodic uRight (4 * Real.pi) := fun k ↦ by
    rw [show k + 4 * Real.pi = (k + 2 * Real.pi) + 2 * Real.pi by ring, hRight, hRight]
  exact ⟨zakPhase2Pi_shift_invariant uLeft uRight hLeft hRight hnorm _,
    zakPhase4Pi_shift_invariant uLeft uRight hLeft4 hRight4 hnorm _⟩

end

end Papers.arxiv_2011_06947
