module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Bergamaschi, "Simulated Quantum
   Annealing is Efficient on the Spike Hamiltonian", arXiv:2011.15094,
   https://arxiv.org/abs/2011.15094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2011_15094.Defs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thermal Sampling Error (Section 2.2, Lemma 2.1)

This module formalizes Section 2.2 of Thiago Bergamaschi, *Simulated Quantum Annealing is
Efficient on the Spike Hamiltonian* (`arXiv:2011.15094`):

- `traceNorm_diagonal_ofReal`: trace norm of a real diagonal complex matrix equals `∑ i, |d i|`.
- `gibbsDensityMatrix_isDensityMatrix`: the thermal state `σ = e^{-β H} / Tr(e^{-β H})` of a
  Hermitian Hamiltonian `H` is a density matrix (`Cslib.Quantum.IsDensityMatrix`).
- `thermal_sampling_error_bounds` (Lemma 2.1, `main.tex:180-185`):
  for an `n`-qubit (`1 ≤ n`) Hermitian Hamiltonian `H` with unique ground state `|ψ₀⟩` and
  energy gap `Δ > 0`, at inverse temperature `β ≥ 0`,
  `2 / (1 + exp (β * Δ)) ≤ ‖σ - |ψ₀⟩⟨ψ₀|‖₁ ≤ 2^(n+1) * exp (-β * Δ)`.
- `thermal_error_poly_gap_exp_decay` (`main.tex:192`) and
  `thermal_error_exp_gap_lower_bound` (`main.tex:196`): the polynomial-gap exponential decay and
  exponential-gap constant lower-bound consequences.
- `thermal_sampling_error_witness`: concrete 2-qubit non-vacuity witness.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators ComplexOrder Matrix

/-! ### Trace Norm of Real Diagonal Matrices -/

/-- The trace norm of a real diagonal matrix `diagonal (fun i ↦ (d i : ℂ))` equals `∑ i, |d i|`. -/
theorem traceNorm_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).traceNorm = ∑ i : ι, |d i| := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  apply le_antisymm
  · obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace D
    rw [← hmax, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, D, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hre : (Uᴴ i i * (d i : ℂ)).re = (Uᴴ i i).re * d i := by simp
    rw [hre]
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hdiag : (U * Uᴴ) i i = 1 := by rw [hUU, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hdiag
    have hnorm_sq : ‖U i i‖ ^ 2 ≤ 1 := by
      have hre1 : (∑ j : ι, U i j * Uᴴ j i).re = 1 := by rw [hdiag]; simp
      have hterm : ∀ j : ι, (U i j * Uᴴ j i).re = ‖U i j‖ ^ 2 := fun j ↦ by
        simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.sq_norm, Complex.normSq_apply]
      rw [Complex.re_sum] at hre1
      simp_rw [hterm] at hre1
      calc ‖U i i‖ ^ 2 ≤ ∑ j : ι, ‖U i j‖ ^ 2 :=
            Finset.single_le_sum (f := fun j ↦ ‖U i j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
              (Finset.mem_univ i)
        _ = 1 := hre1
    have hnorm : ‖U i i‖ ≤ 1 := by nlinarith [norm_nonneg (U i i)]
    have habs_re : |(Uᴴ i i).re| ≤ 1 := by
      have h1 : |(Uᴴ i i).re| ≤ ‖Uᴴ i i‖ := Complex.abs_re_le_norm _
      have h2 : ‖Uᴴ i i‖ = ‖U i i‖ := by simp [Matrix.conjTranspose_apply]
      linarith
    calc (Uᴴ i i).re * d i ≤ |(Uᴴ i i).re * d i| := le_abs_self _
      _ = |(Uᴴ i i).re| * |d i| := abs_mul _ _
      _ ≤ 1 * |d i| := mul_le_mul_of_nonneg_right habs_re (abs_nonneg _)
      _ = |d i| := one_mul _
  · let s : ι → ℝ := fun i ↦ if 0 ≤ d i then 1 else -1
    let V : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (s i : ℂ)
    have hs_sq : ∀ i : ι, (s i : ℂ) * (s i : ℂ) = 1 := fun i ↦ by
      dsimp only [s]
      split_ifs <;> norm_num
    have hV : V ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      have hVstar : Vᴴ = V := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [V, Matrix.conjTranspose_apply]
        · simp [V, Matrix.conjTranspose_apply, hij, Ne.symm hij]
      rw [Matrix.star_eq_conjTranspose, hVstar]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [V, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact hs_sq i
      · simp [V, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hle := Matrix.re_trace_conjTranspose_mul_le_traceNorm D V hV
    have hval : (Vᴴ * D).trace.re = ∑ i : ι, |d i| := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, V, D, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Complex.re_sum, Complex.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : ((s i : ℂ) * (d i : ℂ)).re = s i * d i := by simp
      rw [hre]
      dsimp only [s]
      split_ifs with hd
      · rw [one_mul, abs_of_nonneg hd]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hd)]
    linarith

/-! ### Spectral Diagonalization of the Gibbs Density Matrix -/

private theorem conjStarAlgAut_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    NormedSpace.exp (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U A) =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (NormedSpace.exp A) := by
  have hunit : IsUnit (U : Matrix ι ι ℂ) :=
    isUnit_iff_exists_inv.mpr ⟨star (U : Matrix ι ι ℂ), U.2.2⟩
  have hinv : (U : Matrix ι ι ℂ)⁻¹ = star (U : Matrix ι ι ℂ) := by
    rw [Matrix.inv_eq_right_inv]
    exact U.2.2
  change NormedSpace.exp ((U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ)) =
    (U : Matrix ι ι ℂ) * NormedSpace.exp A * star (U : Matrix ι ι ℂ)
  rw [← hinv]
  exact Matrix.exp_conj (U : Matrix ι ι ℂ) A hunit

private theorem exp_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    NormedSpace.exp (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      Matrix.diagonal fun i ↦ (Real.exp (d i) : ℂ) := by
  rw [Matrix.exp_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp [Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  · simp [h]

private theorem exp_neg_smul_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    NormedSpace.exp (-(β • H)) =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ (Real.exp (-(β * hH.eigenvalues i)) : ℂ)) := by
  have hspec := hH.spectral_theorem
  have hsmul : -(β • H) =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ (-(β * hH.eigenvalues i) : ℂ)) := by
    have hsmulC : β • H = (β : ℂ) • H := by
      ext a b; simp [Complex.real_smul]
    rw [hsmulC]
    conv_lhs => rw [hspec]
    rw [← map_smul, ← map_neg]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hsmul, conjStarAlgAut_exp]
  congr 1
  convert exp_diagonal_ofReal (fun i ↦ -(β * hH.eigenvalues i)) using 2
  ext i
  simp

private theorem trace_exp_neg_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (-(β • H))).trace =
      ((∑ i : ι, Real.exp (-(β * hH.eigenvalues i)) : ℝ) : ℂ) := by
  rw [exp_neg_smul_eq_conj hH β, Matrix.trace_conjStarAlgAut, Matrix.trace_diagonal]
  simp

/-- The thermal equilibrium Gibbs matrix `σ = e^{-β H} / Tr(e^{-β H})` of a Hermitian Hamiltonian
`H` is a quantum density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem gibbsDensityMatrix_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    Cslib.Quantum.IsDensityMatrix (gibbsDensityMatrix H β) := by
  have hZpos : 0 < ∑ i : ι, Real.exp (-(β * hH.eigenvalues i)) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have htr : (NormedSpace.exp (-(β • H))).trace =
      ((∑ i : ι, Real.exp (-(β * hH.eigenvalues i)) : ℝ) : ℂ) :=
    trace_exp_neg_smul hH β
  have htr_ne : (NormedSpace.exp (-(β • H))).trace ≠ 0 := by
    rw [htr]
    exact Complex.ofReal_ne_zero.mpr hZpos.ne'
  refine ⟨?_, ?_⟩
  · rw [gibbsDensityMatrix_eq_smul_exp, htr, exp_neg_smul_eq_conj hH β, ← map_smul]
    have hdiag_psd :
        (((∑ i : ι, Real.exp (-(β * hH.eigenvalues i)) : ℝ) : ℂ)⁻¹ •
          Matrix.diagonal fun i ↦ (Real.exp (-(β * hH.eigenvalues i)) : ℂ)).PosSemidef := by
      have hEq :
          (((∑ i : ι, Real.exp (-(β * hH.eigenvalues i)) : ℝ) : ℂ)⁻¹ •
            Matrix.diagonal fun i ↦ (Real.exp (-(β * hH.eigenvalues i)) : ℂ)) =
            Matrix.diagonal fun i ↦
              ((Real.exp (-(β * hH.eigenvalues i)) /
                ∑ j : ι, Real.exp (-(β * hH.eigenvalues j)) : ℝ) : ℂ) := by
        ext i j
        by_cases h : i = j
        · subst h
          simp [div_eq_inv_mul]
        · simp [h]
      rw [hEq]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      exact Complex.nonneg_iff.mpr ⟨div_nonneg (Real.exp_pos _).le hZpos.le, rfl⟩
    change ((hH.eigenvectorUnitary : Matrix ι ι ℂ) * _ *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ).PosSemidef
    exact hdiag_psd.mul_mul_conjTranspose_same _
  · rw [gibbsDensityMatrix_eq_smul_exp, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

private theorem pureState_eigenvectorBasis_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i₀ : ι) :
    Cslib.Quantum.pureState (hH.eigenvectorBasis i₀) =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ if i = i₀ then (1 : ℂ) else 0) := by
  ext a b
  rw [Cslib.Quantum.pureState_apply]
  change (hH.eigenvectorBasis i₀).ofLp a * star ((hH.eigenvectorBasis i₀).ofLp b) =
    ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      (Matrix.diagonal fun i ↦ if i = i₀ then (1 : ℂ) else 0) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ)) a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul, mul_one,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply]

private theorem pureState_eq_of_unique_groundState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {E₀ : ℝ} {i₀ : ι}
    (huniq : ∀ i ≠ i₀, E₀ < hH.eigenvalues i)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_eig : H *ᵥ ψ₀.ofLp = (E₀ : ℂ) • ψ₀.ofLp) :
    Cslib.Quantum.pureState ψ₀ = Cslib.Quantum.pureState (hH.eigenvectorBasis i₀) := by
  have hcoeff_zero : ∀ i ≠ i₀, inner ℂ (hH.eigenvectorBasis i) ψ₀ = 0 := by
    intro i hi
    have hmul : inner ℂ (hH.eigenvectorBasis i) (WithLp.toLp 2 (H *ᵥ ψ₀.ofLp)) =
        (E₀ : ℂ) * inner ℂ (hH.eigenvectorBasis i) ψ₀ := by
      have h1 : WithLp.toLp 2 (H *ᵥ ψ₀.ofLp) = (E₀ : ℂ) • ψ₀ := by
        ext k; simp [hψ₀_eig]
      rw [h1, inner_smul_right]
    have hsym : inner ℂ (hH.eigenvectorBasis i) (WithLp.toLp 2 (H *ᵥ ψ₀.ofLp)) =
        (hH.eigenvalues i : ℂ) * inner ℂ (hH.eigenvectorBasis i) ψ₀ := by
      have hHeig : H *ᵥ (hH.eigenvectorBasis i).ofLp =
          (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp :=
        hH.mulVec_eigenvectorBasis i
      have hcalc : inner ℂ (hH.eigenvectorBasis i) (WithLp.toLp 2 (H *ᵥ ψ₀.ofLp)) =
          inner ℂ (WithLp.toLp 2 (H *ᵥ (hH.eigenvectorBasis i).ofLp)) ψ₀ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum,
          star_sum, star_mul']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hHab : star (H b a) = H a b := by
          have := congrFun (congrFun hH.eq a) b
          simpa [Matrix.conjTranspose_apply] using this
        rw [← hHab, star_star]
        ring
      rw [hcalc]
      have h2 : WithLp.toLp 2 (H *ᵥ (hH.eigenvectorBasis i).ofLp) =
          (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
        ext k; simp [hHeig]
      rw [h2, inner_smul_left]
      simp
    have hdiff : ((hH.eigenvalues i - E₀ : ℝ) : ℂ) * inner ℂ (hH.eigenvectorBasis i) ψ₀ = 0 := by
      push_cast
      linear_combination hsym.symm.trans hmul
    have hne : ((hH.eigenvalues i - E₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (huniq i hi).ne')
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hrep : ψ₀ = (inner ℂ (hH.eigenvectorBasis i₀) ψ₀) • hH.eigenvectorBasis i₀ := by
    have hsum := hH.eigenvectorBasis.sum_repr' ψ₀
    conv_lhs => rw [← hsum]
    rw [Finset.sum_eq_single i₀]
    · intro i _ hi
      rw [hcoeff_zero i hi, zero_smul]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  set c : ℂ := inner ℂ (hH.eigenvectorBasis i₀) ψ₀
  have hcnorm : ‖c‖ = 1 := by
    have h1 := congrArg (‖·‖) hrep
    rw [hψ₀_norm, norm_smul, hH.eigenvectorBasis.orthonormal.1 i₀, mul_one] at h1
    exact h1.symm
  have hc_mul : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hcnorm]
    simp
  ext a b
  rw [Cslib.Quantum.pureState_apply, Cslib.Quantum.pureState_apply, hrep]
  simp only [PiLp.smul_apply, smul_eq_mul, star_mul']
  calc c * (hH.eigenvectorBasis i₀).ofLp a * (star c * star ((hH.eigenvectorBasis i₀).ofLp b))
      = (c * star c) * ((hH.eigenvectorBasis i₀).ofLp a * star ((hH.eigenvectorBasis i₀).ofLp b)) :=
        by ring
    _ = (hH.eigenvectorBasis i₀).ofLp a * star ((hH.eigenvectorBasis i₀).ofLp b) := by
        rw [hc_mul, one_mul]

/-! ### Lemma 2.1: Thermal Sampling Error Bounds -/

/-- **Lemma 2.1 (Thermal Sampling Error, `main.tex:180-185`)**:
For a quantum system on `n` qubits with Hermitian Hamiltonian `H`, unique ground state `|ψ₀⟩`
of energy `E₀`, and spectral gap `Δ > 0`, at inverse temperature `β ≥ 0`, the trace norm
`‖σ - |ψ₀⟩⟨ψ₀|‖₁` between the Gibbs state `σ = e^{-β H} / Tr(e^{-β H})` and `|ψ₀⟩⟨ψ₀|` satisfies
`2 / (1 + e^{β Δ}) ≤ ‖σ - |ψ₀⟩⟨ψ₀|‖₁ ≤ 2^{n + 1} e^{-β Δ}`. -/
theorem thermal_sampling_error_bounds {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    {E₀ Δ β : ℝ} (hΔ : 0 < Δ) (hβ : 0 ≤ β)
    {ψ₀ : EuclideanSpace ℂ (Fin n → Bool)} (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_eig : H *ᵥ ψ₀.ofLp = (E₀ : ℂ) • ψ₀.ofLp)
    (hspec : ∃ i₀ : Fin n → Bool,
      hH.eigenvalues i₀ = E₀ ∧
      (∀ i ≠ i₀, E₀ + Δ ≤ hH.eigenvalues i) ∧
      ∃ i₁ ≠ i₀, hH.eigenvalues i₁ = E₀ + Δ) :
    2 / (1 + Real.exp (β * Δ)) ≤
        (gibbsDensityMatrix H β - Cslib.Quantum.pureState ψ₀).traceNorm ∧
      (gibbsDensityMatrix H β - Cslib.Quantum.pureState ψ₀).traceNorm ≤
        (2 : ℝ) ^ (n + 1) * Real.exp (-(β * Δ)) := by
  obtain ⟨i₀, hE₀, hgap, ⟨i₁, hi₁_ne, hE₁⟩⟩ := hspec
  have huniq : ∀ i ≠ i₀, E₀ < hH.eigenvalues i := fun i hi ↦ by linarith [hgap i hi]
  rw [pureState_eq_of_unique_groundState hH huniq hψ₀_norm hψ₀_eig]
  let S : ℝ := ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(β * (hH.eigenvalues i - E₀)))
  let Z₀ : ℝ := 1 + S
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hZ₀_pos : 0 < Z₀ := by linarith
  have hZ_eq : ∑ i : Fin n → Bool, Real.exp (-(β * hH.eigenvalues i)) =
      Real.exp (-(β * E₀)) * Z₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hE₀]
    dsimp only [Z₀, S]
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  let d : (Fin n → Bool) → ℝ := fun i ↦
    Real.exp (-(β * (hH.eigenvalues i - E₀))) / Z₀ - if i = i₀ then 1 else 0
  have hdiff_eq :
      gibbsDensityMatrix H β - Cslib.Quantum.pureState (hH.eigenvectorBasis i₀) =
        Unitary.conjStarAlgAut ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
    rw [gibbsDensityMatrix_eq_smul_exp, trace_exp_neg_smul hH β, exp_neg_smul_eq_conj hH β,
      pureState_eigenvectorBasis_eq_conj, ← map_smul, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, ite_true,
        smul_eq_mul, d]
      rw [hZ_eq]
      have hexp : Real.exp (-(β * hH.eigenvalues i)) =
          Real.exp (-(β * E₀)) * Real.exp (-(β * (hH.eigenvalues i - E₀))) := by
        rw [← Real.exp_add]; congr 1; ring
      have he0_ne : Real.exp (-(β * E₀)) ≠ 0 := (Real.exp_pos _).ne'
      have hterm : ((Real.exp (-(β * E₀)) * Z₀ : ℝ) : ℂ)⁻¹ *
          (Real.exp (-(β * hH.eigenvalues i)) : ℂ) =
          ((Real.exp (-(β * (hH.eigenvalues i - E₀))) / Z₀ : ℝ) : ℂ) := by
        rw [hexp]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr he0_ne, Complex.ofReal_ne_zero.mpr hZ₀_pos.ne']
      rw [hterm]
      split_ifs <;> simp
    · simp [hij]
  have htn : (gibbsDensityMatrix H β - Cslib.Quantum.pureState (hH.eigenvectorBasis i₀)).traceNorm =
      2 * S / Z₀ := by
    rw [hdiff_eq, Matrix.traceNorm_conjStarAlgAut, traceNorm_diagonal_ofReal,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hd₀ : |d i₀| = S / Z₀ := by
      have h1 : d i₀ = -(S / Z₀) := by
        dsimp only [d, Z₀]
        rw [hE₀, sub_self, mul_zero, neg_zero, Real.exp_zero, ite_eq_left rfl]
        field_simp [hZ₀_pos.ne']
        ring
      rw [h1, abs_neg, abs_of_nonneg (div_nonneg hS_nonneg hZ₀_pos.le)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, |d i| = S / Z₀ := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀,
          |d i| = Real.exp (-(β * (hH.eigenvalues i - E₀))) / Z₀ := by
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        dsimp only [d]
        rw [ite_eq_right hne, sub_zero, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hZ₀_pos.le)]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    rw [hd₀, hrest]
    ring
  rw [htn]
  have hS_lb : Real.exp (-(β * Δ)) ≤ S := by
    have hmem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ i₁⟩
    have hterm : Real.exp (-(β * (hH.eigenvalues i₁ - E₀))) = Real.exp (-(β * Δ)) := by
      rw [hE₁, add_sub_cancel_left]
    rw [← hterm]
    exact Finset.single_le_sum (f := fun i ↦ Real.exp (-(β * (hH.eigenvalues i - E₀))))
      (fun _ _ ↦ (Real.exp_pos _).le) hmem
  have hS_ub : S ≤ (2 : ℝ) ^ n * Real.exp (-(β * Δ)) := by
    have hcard_le : ((Finset.univ.erase i₀).card : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : (Finset.univ.erase i₀).card ≤ Fintype.card (Fin n → Bool) :=
        Finset.card_le_univ _
      have h2 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      rw [h2] at h1
      exact_mod_cast h1
    calc S ≤ ∑ _i ∈ Finset.univ.erase i₀, Real.exp (-(β * Δ)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          apply Real.exp_le_exp.mpr
          have hgi : Δ ≤ hH.eigenvalues i - E₀ := by linarith [hgap i (Finset.ne_of_mem_erase hi)]
          nlinarith
      _ = ((Finset.univ.erase i₀).card : ℝ) * Real.exp (-(β * Δ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * Real.exp (-(β * Δ)) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
  constructor
  · have hpos1 : 0 < 1 + Real.exp (β * Δ) := by positivity
    rw [div_le_div_iff₀ hpos1 hZ₀_pos]
    have hmul : Real.exp (-(β * Δ)) * Real.exp (β * Δ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 : 1 ≤ S * Real.exp (β * Δ) := by
      calc (1 : ℝ) = Real.exp (-(β * Δ)) * Real.exp (β * Δ) := hmul.symm
        _ ≤ S * Real.exp (β * Δ) := mul_le_mul_of_nonneg_right hS_lb (Real.exp_pos _).le
    dsimp only [Z₀]
    linarith
  · calc 2 * S / Z₀ ≤ 2 * S / 1 := by
          exact div_le_div_of_nonneg_left (by linarith) zero_lt_one (by dsimp [Z₀]; linarith)
      _ = 2 * S := div_one _
      _ ≤ 2 * ((2 : ℝ) ^ n * Real.exp (-(β * Δ))) := by linarith
      _ = (2 : ℝ) ^ (n + 1) * Real.exp (-(β * Δ)) := by rw [pow_succ]; ring

/-- Equivalent statement of Lemma 2.1 in terms of `Cslib.Quantum.traceDistance`. -/
theorem thermal_traceDistance_bounds {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    {E₀ Δ β : ℝ} (hΔ : 0 < Δ) (hβ : 0 ≤ β)
    {ψ₀ : EuclideanSpace ℂ (Fin n → Bool)} (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_eig : H *ᵥ ψ₀.ofLp = (E₀ : ℂ) • ψ₀.ofLp)
    (hspec : ∃ i₀ : Fin n → Bool,
      hH.eigenvalues i₀ = E₀ ∧
      (∀ i ≠ i₀, E₀ + Δ ≤ hH.eigenvalues i) ∧
      ∃ i₁ ≠ i₀, hH.eigenvalues i₁ = E₀ + Δ) :
    1 / (1 + Real.exp (β * Δ)) ≤
        Cslib.Quantum.traceDistance (gibbsDensityMatrix H β) (Cslib.Quantum.pureState ψ₀) ∧
      Cslib.Quantum.traceDistance (gibbsDensityMatrix H β) (Cslib.Quantum.pureState ψ₀) ≤
        (2 : ℝ) ^ n * Real.exp (-(β * Δ)) := by
  have ⟨hlb, hub⟩ := thermal_sampling_error_bounds hH hΔ hβ hψ₀_norm hψ₀_eig hspec
  rw [Cslib.Quantum.traceDistance]
  constructor
  · have hhalf : 1 / (1 + Real.exp (β * Δ)) = (2 / (1 + Real.exp (β * Δ))) / 2 := by ring
    rw [hhalf]
    exact div_le_div_of_nonneg_right hlb (by norm_num)
  · rw [pow_succ] at hub
    linarith

/-- Polynomial-gap thermal sampling corollary (`main.tex:192`): when `Δ ≥ c₁ n^{1/2 - α - η}` and
`β ≥ C n^{1/2 + α + η}` with `c := C * c₁ - log 2 > 0`, the thermal error decays exponentially
as `2 * exp (-c * n)`. -/
theorem thermal_error_poly_gap_exp_decay {n : ℕ} (hn : 1 ≤ n)
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    {E₀ Δ β α η c₁ C : ℝ} (hΔ : 0 < Δ) (hc₁ : 0 < c₁) (hC : 0 < C)
    (hΔ_lb : c₁ * (n : ℝ) ^ ((1 : ℝ) / 2 - α - η) ≤ Δ)
    (hβ_lb : C * (n : ℝ) ^ ((1 : ℝ) / 2 + α + η) ≤ β)
    {ψ₀ : EuclideanSpace ℂ (Fin n → Bool)} (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_eig : H *ᵥ ψ₀.ofLp = (E₀ : ℂ) • ψ₀.ofLp)
    (hspec : ∃ i₀ : Fin n → Bool,
      hH.eigenvalues i₀ = E₀ ∧
      (∀ i ≠ i₀, E₀ + Δ ≤ hH.eigenvalues i) ∧
      ∃ i₁ ≠ i₀, hH.eigenvalues i₁ = E₀ + Δ) :
    (gibbsDensityMatrix H β - Cslib.Quantum.pureState ψ₀).traceNorm ≤
      2 * Real.exp (-((C * c₁ - Real.log 2) * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 ≤ β := le_trans (mul_nonneg hC.le (Real.rpow_pos_of_pos hn_pos _).le) hβ_lb
  have hub := (thermal_sampling_error_bounds hH hΔ hβ_pos hψ₀_norm hψ₀_eig hspec).2
  have hprod : C * c₁ * (n : ℝ) ≤ β * Δ := by
    have hpow_mul :
        (n : ℝ) ^ ((1 : ℝ) / 2 + α + η) * (n : ℝ) ^ ((1 : ℝ) / 2 - α - η) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      have hexp : ((1 : ℝ) / 2 + α + η) + ((1 : ℝ) / 2 - α - η) = 1 := by ring
      rw [hexp, Real.rpow_one]
    have hmul_eq :
        C * c₁ * (n : ℝ) =
          (C * (n : ℝ) ^ ((1 : ℝ) / 2 + α + η)) * (c₁ * (n : ℝ) ^ ((1 : ℝ) / 2 - α - η)) := by
      calc C * c₁ * (n : ℝ)
          = C * c₁ * ((n : ℝ) ^ ((1 : ℝ) / 2 + α + η) * (n : ℝ) ^ ((1 : ℝ) / 2 - α - η)) := by
            rw [hpow_mul]
        _ = (C * (n : ℝ) ^ ((1 : ℝ) / 2 + α + η)) * (c₁ * (n : ℝ) ^ ((1 : ℝ) / 2 - α - η)) := by
            ring
    rw [hmul_eq]
    exact mul_le_mul hβ_lb hΔ_lb (by positivity) hβ_pos
  have h2pow : (2 : ℝ) ^ (n + 1) = 2 * Real.exp ((n : ℝ) * Real.log 2) := by
    rw [pow_succ', mul_comm (n : ℝ) (Real.log 2), Real.exp_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  calc (gibbsDensityMatrix H β - Cslib.Quantum.pureState ψ₀).traceNorm
      ≤ (2 : ℝ) ^ (n + 1) * Real.exp (-(β * Δ)) := hub
    _ = 2 * Real.exp ((n : ℝ) * Real.log 2 - β * Δ) := by
        rw [h2pow, mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ 2 * Real.exp (-((C * c₁ - Real.log 2) * (n : ℝ))) := by
        gcongr
        linarith

/-- Exponential-gap thermal sampling lower bound (`main.tex:196`): whenever `β * Δ ≤ ε` with
`0 < ε`, `2 / (1 + exp ε) ≤ ‖σ - |ψ₀⟩⟨ψ₀|‖₁` (approaching `1` as `β * Δ → 0`). -/
theorem thermal_error_exp_gap_lower_bound {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    {E₀ Δ β ε : ℝ} (hΔ : 0 < Δ) (hβ : 0 ≤ β) (hsmall : β * Δ ≤ ε)
    {ψ₀ : EuclideanSpace ℂ (Fin n → Bool)} (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_eig : H *ᵥ ψ₀.ofLp = (E₀ : ℂ) • ψ₀.ofLp)
    (hspec : ∃ i₀ : Fin n → Bool,
      hH.eigenvalues i₀ = E₀ ∧
      (∀ i ≠ i₀, E₀ + Δ ≤ hH.eigenvalues i) ∧
      ∃ i₁ ≠ i₀, hH.eigenvalues i₁ = E₀ + Δ) :
    2 / (1 + Real.exp ε) ≤
      (gibbsDensityMatrix H β - Cslib.Quantum.pureState ψ₀).traceNorm := by
  have hlb := (thermal_sampling_error_bounds hH hΔ hβ hψ₀_norm hψ₀_eig hspec).1
  refine le_trans ?_ hlb
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add_right (Real.exp_le_exp.mpr hsmall) 1)

/-- Concrete non-vacuity witness for Lemma 2.1 on the 2-qubit diagonal Hamming-weight Hamiltonian
`H = diagHamiltonian spikelessCost` (`E₀ = 0`, `Δ = 1`, ground state `|00⟩`, `β = 2`). -/
theorem thermal_sampling_error_witness :
    let H := diagHamiltonian (n := 2) spikelessCost
    let ψ₀ : EuclideanSpace ℂ (Fin 2 → Bool) :=
      WithLp.toLp 2 fun w ↦ if w = (fun _ ↦ false) then (1 : ℂ) else 0
    2 / (1 + Real.exp 2) ≤
        (gibbsDensityMatrix H 2 - Cslib.Quantum.pureState ψ₀).traceNorm ∧
      (gibbsDensityMatrix H 2 - Cslib.Quantum.pureState ψ₀).traceNorm ≤
        (2 : ℝ) ^ 3 * Real.exp (-2) := by
  let H := diagHamiltonian (n := 2) spikelessCost
  let hH := diagHamiltonian_isHermitian (n := 2) spikelessCost
  let z : Fin 2 → Bool := fun _ ↦ false
  let ψ₀ : EuclideanSpace ℂ (Fin 2 → Bool) :=
    WithLp.toLp 2 fun w ↦ if w = z then (1 : ℂ) else 0
  have hnorm : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ x : Fin 2 → Bool, ‖if x = z then (1 : ℂ) else 0‖ ^ 2 = 1
      rw [Finset.sum_eq_single z]
      · simp
      · intro b _ hb; simp [hb]
      · intro hz; exact absurd (Finset.mem_univ z) hz
    nlinarith [norm_nonneg ψ₀]
  have heig : H *ᵥ ψ₀.ofLp = (0 : ℂ) • ψ₀.ofLp := by
    ext w
    rw [diagHamiltonian_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul, ψ₀]
    split_ifs with hw
    · subst hw
      rw [spikelessCost_eq_hammingWeight, hammingWeight_const_false]
      simp
    · simp
  have hdiag_sub : ∀ r : ℝ,
      algebraMap ℝ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) r - H =
        Matrix.diagonal fun u ↦ ((r - spikelessCost u : ℝ) : ℂ) := by
    intro r
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [H, Matrix.algebraMap_eq_diagonal, diagHamiltonian_apply_eq]
    · simp [H, Matrix.algebraMap_eq_diagonal, diagHamiltonian_apply_ne _ huv, huv]
  have hspec : ∃ i₀ : Fin 2 → Bool,
      hH.eigenvalues i₀ = 0 ∧
      (∀ i ≠ i₀, (0 : ℝ) + 1 ≤ hH.eigenvalues i) ∧
      ∃ i₁ ≠ i₀, hH.eigenvalues i₁ = (0 : ℝ) + 1 := by
    have hchar : ∀ w : Fin 2 → Bool, ∃ i, hH.eigenvalues i = spikelessCost w := by
      intro w
      have hmem : spikelessCost w ∈ spectrum ℝ H := by
        rw [spectrum.mem_iff]
        intro hunit
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
        rw [hdiag_sub, Matrix.det_diagonal] at hdet
        have h0 : ∏ u : Fin 2 → Bool, ((spikelessCost w - spikelessCost u : ℝ) : ℂ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ w) (by simp)
        rw [h0] at hdet
        exact zero_ne_one (isUnit_zero_iff.mp hdet)
      have hspec_eq : spectrum ℝ H = Set.range hH.eigenvalues := by
        ext r
        constructor
        · intro hr
          by_contra hnot
          have hunit : IsUnit (algebraMap ℝ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) r - H) := by
            have h1 : algebraMap ℝ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) r - H =
                Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
                  (Matrix.diagonal fun i ↦ ((r - hH.eigenvalues i : ℝ) : ℂ)) := by
              have hsc : algebraMap ℝ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) r =
                  Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
                    (Matrix.diagonal fun _ : Fin 2 → Bool ↦ (r : ℂ)) := by
                have hdiag1 : Matrix.diagonal (fun _ : Fin 2 → Bool ↦ (r : ℂ)) = (r : ℂ) • 1 := by
                  ext a b; by_cases hab : a = b <;> simp [hab]
                rw [hdiag1, map_smul, map_one, Matrix.algebraMap_eq_diagonal]
                ext a b; by_cases hab : a = b <;> simp [hab]
              conv_lhs => rw [hsc]; rhs; rw [show H = _ from hH.spectral_theorem]
              rw [← map_sub]
              congr 1
              ext a b; by_cases hab : a = b <;> simp [hab]
            rw [h1]
            apply IsUnit.map
            rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
              Finset.prod_ne_zero_iff]
            intro i _
            exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun hri ↦ hnot ⟨i, hri.symm⟩)
          exact hr hunit
        · rintro ⟨i, rfl⟩
          exact hH.eigenvalues_mem_spectrum_real i
      rw [hspec_eq] at hmem
      exact hmem
    have hall : ∀ i, hH.eigenvalues i = 0 ∨ 1 ≤ hH.eigenvalues i := by
      intro i
      have hmem := hH.eigenvalues_mem_spectrum_real i
      rw [spectrum.mem_iff] at hmem
      by_contra hnot
      push Not at hnot
      apply hmem
      rw [hdiag_sub, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
        Finset.prod_ne_zero_iff]
      intro u _
      apply Complex.ofReal_ne_zero.mpr
      apply sub_ne_zero.mpr
      have hu : spikelessCost u = 0 ∨ 1 ≤ spikelessCost u := by
        rcases Nat.eq_zero_or_pos (hammingWeight u) with h0 | hp
        · left; rw [spikelessCost_eq_hammingWeight, h0]; simp
        · right; rw [spikelessCost_eq_hammingWeight]; exact_mod_cast hp
      rcases hu with h0 | h1
      · intro heq; exact hnot.1 (heq.trans h0)
      · linarith
    obtain ⟨i₀, hi₀⟩ := hchar z
    have hi₀_eq : hH.eigenvalues i₀ = 0 := by
      rw [hi₀, spikelessCost_eq_hammingWeight, hammingWeight_const_false]; simp
    obtain ⟨i₁, hi₁⟩ := hchar (fun j ↦ decide (j = (0 : Fin 2)))
    have hi₁_eq : hH.eigenvalues i₁ = 1 := by
      rw [hi₁, spikelessCost_eq_hammingWeight, hammingWeight_single (0 : Fin 2)]; simp
    have hi₁_ne : i₁ ≠ i₀ := by
      intro heq; rw [heq, hi₀_eq] at hi₁_eq; norm_num at hi₁_eq
    have hhw_fin2 : ∀ w : Fin 2 → Bool,
        (hammingWeight w : ℝ) =
          (if w 0 = true then (1 : ℝ) else 0) + (if w 1 = true then (1 : ℝ) else 0) := by
      intro w
      rw [hammingWeight_eq_sum, Fin.sum_univ_two]
    have htr : ∑ i : Fin 2 → Bool, hH.eigenvalues i = 4 := by
      have ht1 : H.trace = (4 : ℂ) := by
        rw [diagHamiltonian_trace]
        have hsum_r : ∑ w : Fin 2 → Bool, spikelessCost w = 4 := by
          simp_rw [spikelessCost_eq_hammingWeight, hhw_fin2]
          let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
            { toFun := fun p i ↦ if i = 0 then p.1 else p.2
              invFun := fun w ↦ (w 0, w 1)
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun w ↦ by funext i; fin_cases i <;> rfl }
          rw [← Equiv.sum_comp e]
          simp [e, Fintype.sum_prod_type]
          norm_num
        have hcast : ∑ w : Fin 2 → Bool, (spikelessCost w : ℂ) =
            ((∑ w : Fin 2 → Bool, spikelessCost w : ℝ) : ℂ) := by simp
        rw [hcast, hsum_r]; norm_num
      have ht2 : H.trace = ((∑ i : Fin 2 → Bool, hH.eigenvalues i : ℝ) : ℂ) := by
        rw [show H = _ from hH.spectral_theorem, Matrix.trace_conjStarAlgAut, Matrix.trace_diagonal]
        simp
      exact Complex.ofReal_injective (ht2.symm.trans ht1)
    have htr2 : ∑ i : Fin 2 → Bool, hH.eigenvalues i ^ 2 = 6 := by
      have hH2 : (H * H).trace = (6 : ℂ) := by
        rw [diagHamiltonian_mul_self, Matrix.trace_diagonal]
        have hsum_r : ∑ w : Fin 2 → Bool, spikelessCost w ^ 2 = 6 := by
          simp_rw [spikelessCost_eq_hammingWeight, hhw_fin2]
          let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
            { toFun := fun p i ↦ if i = 0 then p.1 else p.2
              invFun := fun w ↦ (w 0, w 1)
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun w ↦ by funext i; fin_cases i <;> rfl }
          rw [← Equiv.sum_comp e]
          simp [e, Fintype.sum_prod_type]
          norm_num
        have hcast : ∑ w : Fin 2 → Bool, ((spikelessCost w ^ 2 : ℝ) : ℂ) =
            ((∑ w : Fin 2 → Bool, spikelessCost w ^ 2 : ℝ) : ℂ) := by simp
        rw [hcast, hsum_r]; norm_num
      have hH2' : (H * H).trace = ((∑ i : Fin 2 → Bool, hH.eigenvalues i ^ 2 : ℝ) : ℂ) := by
        rw [show H = _ from hH.spectral_theorem, ← map_mul, Matrix.trace_conjStarAlgAut]
        have hd : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix _ _ ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
            Matrix.diagonal fun i ↦ ((hH.eigenvalues i ^ 2 : ℝ) : ℂ) := by
          ext u v
          by_cases huv : u = v
          · subst huv; simp [sq]
          · simp [huv]
        rw [hd, Matrix.trace_diagonal]; simp
      exact Complex.ofReal_injective (hH2'.symm.trans hH2)
    have hle2 : ∀ i, hH.eigenvalues i ≤ 2 := by
      intro i
      have hmem := hH.eigenvalues_mem_spectrum_real i
      rw [spectrum.mem_iff] at hmem
      by_contra hgt
      push Not at hgt
      apply hmem
      rw [hdiag_sub, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
        Finset.prod_ne_zero_iff]
      intro u _
      apply Complex.ofReal_ne_zero.mpr
      apply sub_ne_zero.mpr
      have hu : spikelessCost u ≤ 2 := by
        rw [spikelessCost_eq_hammingWeight]
        exact_mod_cast hammingWeight_le u
      linarith
    refine ⟨i₀, hi₀_eq, ?_, ⟨i₁, hi₁_ne, by linarith⟩⟩
    intro i hi
    rcases hall i with hi0 | hi1
    · exfalso
      have hcard : ((Finset.univ.erase i₀).erase i).card = 2 := by
        have h1 : (Finset.univ.erase i₀).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩), h1]
      have hsum_rem : ∑ j ∈ (Finset.univ.erase i₀).erase i, hH.eigenvalues j = 4 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_eq, zero_add,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩), hi0,
          zero_add] at htr
        exact htr
      have hsum2_rem : ∑ j ∈ (Finset.univ.erase i₀).erase i, hH.eigenvalues j ^ 2 = 6 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_eq, zero_pow (by norm_num),
          zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩),
          hi0, zero_pow (by norm_num), zero_add] at htr2
        exact htr2
      have hall2 : ∀ j ∈ (Finset.univ.erase i₀).erase i, hH.eigenvalues j = 2 := by
        intro j hj
        by_contra hne2
        have hlt2 : hH.eigenvalues j < 2 := lt_of_le_of_ne (hle2 j) hne2
        have hsum_lt : ∑ k ∈ (Finset.univ.erase i₀).erase i, hH.eigenvalues k <
            ∑ _k ∈ (Finset.univ.erase i₀).erase i, (2 : ℝ) :=
          Finset.sum_lt_sum (fun k _ ↦ hle2 k) ⟨j, hj, hlt2⟩
        simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at hsum_lt
        linarith
      have hsum2_eq8 : ∑ j ∈ (Finset.univ.erase i₀).erase i, hH.eigenvalues j ^ 2 = 8 := by
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [hall2 j hj]]
        simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
        norm_num
      linarith
    · linarith
  simpa using thermal_sampling_error_bounds (n := 2) hH (E₀ := 0) (Δ := 1) (β := 2)
    zero_lt_one (by norm_num) hnorm heig hspec

end Papers.arxiv_2011_15094
