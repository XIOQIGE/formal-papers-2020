module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.BakerInversion
public import Papers.arxiv_2001_01098.ExponentialDifferentials

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Spectral Characterization of Baker Inversion and Logarithmic SDE Coefficients

This module establishes the sharp spectral characterization of invertibility for
`Papers.arxiv_2001_01098.dExpOp` (`ℒ_A`) together with the drift and diffusion coefficient maps
of the logarithmic Itô stochastic differential equation over `[RCLike 𝕜]`:

1. **Sharp spectral characterization of invertibility and real `2 × 2` counterexamples**:
   `dExpOp ℂ A` (respectively `dExpOp ℝ A`) is bijective if and only if `ad_A` (respectively its
   complexification) has no eigenvalue of the form `2mπi` with `m ∈ ℤ \ {0}`, accompanied by
   explicit `2 × 2` real counterexamples refuting both directions of the literal real-eigenvalue
   condition `λ ≠ 2mπ`.
2. **Logarithmic SDE diffusion and drift maps (`Papers.arxiv_2001_01098.magnusSigmaCoeff`,
   `Papers.arxiv_2001_01098.magnusMuCoeff`)**: explicit Bernoulli-series formulas, uniform
   spectral-norm bounds on closed balls `‖Y‖ ≤ r < π`, continuity in `Y` on `{Y | ‖Y‖ < π}`, and
   the exact algebraic inversion equivalence on `‖Y‖ < π`.

## Main declarations

- `Papers.arxiv_2001_01098.bijective_dExpOp_complex_iff`,
  `Papers.arxiv_2001_01098.isUnit_dExpOp_complex_iff`,
  `Papers.arxiv_2001_01098.bijective_dExpOp_real_iff`,
  `Papers.arxiv_2001_01098.isUnit_dExpOp_real_iff`,
  `Papers.arxiv_2001_01098.dExpOp_bijective_with_real_two_pi_eigenvalue`,
  `Papers.arxiv_2001_01098.dExpOp_not_bijective_without_real_two_pi_eigenvalue`.
- `Papers.arxiv_2001_01098.magnusSigmaCoeff`, `Papers.arxiv_2001_01098.magnusMuCoeff`,
  `Papers.arxiv_2001_01098.magnusSigmaCoeff_eq_tsum`,
  `Papers.arxiv_2001_01098.magnusMuCoeff_eq_tsum`,
  `Papers.arxiv_2001_01098.magnusMuCoeff_eq_tsum_double`,
  `Papers.arxiv_2001_01098.norm_magnusSigmaCoeff_le_of_norm_le`,
  `Papers.arxiv_2001_01098.norm_magnusMuCoeff_le_of_norm_le`,
  `Papers.arxiv_2001_01098.continuousOn_magnusSigmaCoeff`,
  `Papers.arxiv_2001_01098.continuousOn_magnusMuCoeff`,
  `Papers.arxiv_2001_01098.dExpOp_ito_system_iff_magnusCoeff`.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  - `\label{lem:Baker}`, `\label{eq:inversion_baker}`:
    `Papers.arxiv_2001_01098.bijective_dExpOp_complex_iff`,
    `Papers.arxiv_2001_01098.bijective_dExpOp_real_iff`,
    `Papers.arxiv_2001_01098.isUnit_dExpOp_complex_iff`,
    `Papers.arxiv_2001_01098.isUnit_dExpOp_real_iff`.
  - `\label{sec:formal_expansion}`, `\label{eq:rep_A}`, `\label{eq:rep_B}`, `\label{ae1}`,
    `\label{ae2}`:
    `Papers.arxiv_2001_01098.magnusSigmaCoeff`, `Papers.arxiv_2001_01098.magnusMuCoeff`,
    `Papers.arxiv_2001_01098.magnusSigmaCoeff_eq_tsum`,
    `Papers.arxiv_2001_01098.magnusMuCoeff_eq_tsum`,
    `Papers.arxiv_2001_01098.magnusMuCoeff_eq_tsum_double`,
    `Papers.arxiv_2001_01098.dExpOp_ito_system_iff_magnusCoeff`.

## Formalization notes

- **Statement discrepancy in `\label{lem:Baker}`**: In `magnus_final.tex` (`arXiv:2001.01098v5`,
  lines 1322–1324), the invertibility criterion for `ℒ_Σ` (`Papers.arxiv_2001_01098.dExpOp`) on
  `d × d` real matrices states that `ℒ_Σ` is invertible if and only if the eigenvalues of `ad_Σ`
  differ from `2mπ` for all `m ∈ ℤ \ {0}`. Because the scalar symbol of `ℒ_Σ` is `(e^z - 1) / z`,
  whose nonzero roots in `ℂ` are purely imaginary integer multiples `2mπi` (`m ∈ ℤ \ {0}`), the
  exact necessary and sufficient spectral condition is that the complexified adjoint operator
  `ad_Σ` has no eigenvalue equal to `2mπi` for `m ∈ ℤ \ {0}`
  (`Papers.arxiv_2001_01098.bijective_dExpOp_complex_iff`,
  `Papers.arxiv_2001_01098.bijective_dExpOp_real_iff`). Both directions of the literal `2mπ`
  condition admit `2 × 2` real counterexamples: `Σ = Matrix.of ![![2π, 0], ![0, 0]]` has `2π`
  (`m = 1`) as an eigenvalue of `ad_Σ` while `ℒ_Σ` is bijective
  (`Papers.arxiv_2001_01098.dExpOp_bijective_with_real_two_pi_eigenvalue`), whereas the
  skew-symmetric matrix `Σ = Matrix.of ![![0, -π], ![π, 0]]` has no nonzero real eigenvalue `2mπ`
  for `ad_Σ` (over `ℝ` or `ℂ`) while `ℒ_Σ` annihilates `Matrix.of ![![1, 0], ![0, -1]]` and is not
  bijective (`Papers.arxiv_2001_01098.dExpOp_not_bijective_without_real_two_pi_eigenvalue`). The
  power-series inversion formula `\label{eq:inversion_baker}` on `‖Σ‖ < π` is unaffected, since
  `‖ad_Σ‖ ≤ 2‖Σ‖ < 2π` excludes both `2mπ` and `2mπi`.
-/

public section

namespace Papers.arxiv_2001_01098

open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### 1. Repaired Spectral Characterization and `2 × 2` Real Counterexamples -/

section SpectralCharacterization

private lemma adPow_apply_of_adOp_eq_smul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A v : Matrix (Fin d) (Fin d) 𝕜} {μ : 𝕜} (hv : adOp 𝕜 A v = μ • v) (n : ℕ) :
    adPow 𝕜 A n v = (μ ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [adPow_succ_apply, ← adOp_apply, ih, _root_.map_smul, hv, smul_smul, ← pow_succ]

private lemma dExpOp_apply_of_adOp_eq_smul {d : ℕ} {A v : Matrix (Fin d) (Fin d) ℂ} {μ : ℂ}
    (hv : adOp ℂ A v = μ • v) :
    dExpOp ℂ A v = (∑' n : ℕ, μ ^ n / (n + 1).factorial) • v := by
  have hsum_scalar : Summable (fun n : ℕ ↦ μ ^ n / ((n + 1).factorial : ℂ)) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖μ‖) fun n ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]; gcongr; exact Nat.le_succ n
  let L : ℂ →L[ℂ] Matrix (Fin d) (Fin d) ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  rw [dExpOp_apply_eq_tsum]
  change _ = L (∑' n : ℕ, μ ^ n / ((n + 1).factorial : ℂ))
  rw [L.map_tsum hsum_scalar]
  refine tsum_congr fun n ↦ ?_
  rw [adPow_apply_of_adOp_eq_smul hv n, smul_smul]
  change ((((n + 1).factorial : ℂ)⁻¹ * μ ^ n) • v) = (μ ^ n / ((n + 1).factorial : ℂ)) • v
  rw [div_eq_inv_mul]

private lemma mul_tsum_pow_div_succ_factorial (μ : ℂ) :
    μ * (∑' n : ℕ, μ ^ n / (n + 1).factorial) = Complex.exp μ - 1 := by
  have hexp_sum : Summable (fun k : ℕ ↦ μ ^ k / (k.factorial : ℂ)) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖μ‖) fun k ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
  have hshift : Complex.exp μ = 1 + ∑' n : ℕ, μ ^ (n + 1) / ((n + 1).factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    dsimp only; rw [hexp_sum.tsum_eq_zero_add]; simp
  have hmul : (∑' n : ℕ, μ ^ (n + 1) / ((n + 1).factorial : ℂ)) =
      μ * ∑' n : ℕ, μ ^ n / ((n + 1).factorial : ℂ) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ', mul_div_assoc]
  rw [hshift, hmul]; ring

private lemma adPow_adOp_comm_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A M : Matrix (Fin d) (Fin d) 𝕜) (n : ℕ) :
    adPow 𝕜 A n (adOp 𝕜 A M) = adOp 𝕜 A (adPow 𝕜 A n M) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [adPow_succ_apply, adOp_apply] at ih ⊢; rw [ih]

private lemma dExpOp_adOp_comm_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A M : Matrix (Fin d) (Fin d) 𝕜) :
    dExpOp 𝕜 A (adOp 𝕜 A M) = adOp 𝕜 A (dExpOp 𝕜 A M) := by
  rw [dExpOp_apply_eq_tsum, dExpOp_apply_eq_tsum,
    (adOp 𝕜 A).map_tsum (summable_dExpOp_apply A M)]
  exact tsum_congr fun n ↦ by rw [_root_.map_smul, adPow_adOp_comm_apply]

/-- Spectral characterization of invertibility of `dExpOp` over `ℂ`: `dExpOp ℂ A` is bijective if
and only if `(adOp ℂ A).toLinearMap` has no eigenvalue of the form `2mπi` with `m ∈ ℤ \ {0}`. -/
theorem bijective_dExpOp_complex_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Function.Bijective (dExpOp ℂ A) ↔
      ∀ m : ℤ, m ≠ 0 →
        ¬ Module.End.HasEigenvalue (adOp ℂ A).toLinearMap
          ((2 * (m : ℝ) * Real.pi : ℂ) * Complex.I) := by
  let V := Matrix (Fin d) (Fin d) ℂ
  let T : Module.End ℂ V := (adOp ℂ A).toLinearMap
  constructor
  · intro hbij m hm0 heig
    set μ : ℂ := (2 * (m : ℝ) * Real.pi : ℂ) * Complex.I
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hv_eq : adOp ℂ A v = μ • v := hv.apply_eq_smul
    have hμ0 : μ ≠ 0 := by
      dsimp only [μ]
      exact mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hm0)))
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hexp : Complex.exp μ = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨m, by dsimp only [μ]; push_cast; ring⟩
    have hsum_zero : (∑' n : ℕ, μ ^ n / ((n + 1).factorial : ℂ)) = 0 := by
      have hmul := mul_tsum_pow_div_succ_factorial μ
      rw [hexp, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hμ0
    have hd_zero : dExpOp ℂ A v = 0 := by
      rw [dExpOp_apply_of_adOp_eq_smul hv_eq, hsum_zero, zero_smul]
    exact hv.2 (hbij.1 (hd_zero.trans (map_zero (dExpOp ℂ A)).symm))
  · intro hno
    suffices hinj : Function.Injective (dExpOp ℂ A) by
      exact ⟨hinj, (dExpOp ℂ A).toLinearMap.injective_iff_surjective.mp hinj⟩
    change Function.Injective (dExpOp ℂ A).toLinearMap
    rw [← LinearMap.ker_eq_bot]
    by_contra hW
    let W : Submodule ℂ V := LinearMap.ker (dExpOp ℂ A).toLinearMap
    have hW_inv : ∀ x ∈ W, T x ∈ W := by
      intro x hx; rw [LinearMap.mem_ker] at hx ⊢
      change dExpOp ℂ A x = 0 at hx; change dExpOp ℂ A (adOp ℂ A x) = 0
      rw [dExpOp_adOp_comm_apply, hx, map_zero]
    obtain ⟨v₀, hv₀W, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    let : Nontrivial W := ⟨⟨⟨v₀, hv₀W⟩, 0, Subtype.coe_ne_coe.mp hv₀0⟩⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T.restrict hW_inv)
    obtain ⟨⟨w, hwW⟩, hw_eig⟩ := hμ.exists_hasEigenvector
    have hw0 : w ≠ 0 := fun hzero ↦ hw_eig.2 (Subtype.ext hzero)
    have hTw : adOp ℂ A w = μ • w := congrArg Subtype.val hw_eig.apply_eq_smul
    have hw_ker : dExpOp ℂ A w = 0 := LinearMap.mem_ker.mp hwW
    rw [dExpOp_apply_of_adOp_eq_smul hTw] at hw_ker
    have hsum_zero : (∑' n : ℕ, μ ^ n / ((n + 1).factorial : ℂ)) = 0 :=
      (smul_eq_zero.mp hw_ker).resolve_right hw0
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [tsum_eq_single 0] at hsum_zero
      · norm_num at hsum_zero
      · intro n hn; cases n with
        | zero => exact (hn rfl).elim
        | succ n => simp
    have hexp1 : Complex.exp μ = 1 := by
      have hmul := mul_tsum_pow_div_succ_factorial μ
      rw [hsum_zero, mul_zero] at hmul; exact sub_eq_zero.mp hmul.symm
    obtain ⟨m, hm_eq⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hm0 : m ≠ 0 := by
      rintro rfl; simp only [Int.cast_zero, zero_mul] at hm_eq; exact hμ0 hm_eq
    have hμ_form : μ = (2 * (m : ℝ) * Real.pi : ℂ) * Complex.I := by rw [hm_eq]; push_cast; ring
    have heig_full : Module.End.HasEigenvalue T μ :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hTw, hw0⟩
    rw [hμ_form] at heig_full
    exact hno m hm0 heig_full

/-- Algebra-unit formulation of `bijective_dExpOp_complex_iff`. -/
theorem isUnit_dExpOp_complex_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsUnit (dExpOp ℂ A) ↔
      ∀ m : ℤ, m ≠ 0 →
        ¬ Module.End.HasEigenvalue (adOp ℂ A).toLinearMap
          ((2 * (m : ℝ) * Real.pi : ℂ) * Complex.I) :=
  ContinuousLinearMap.isUnit_iff_bijective.trans (bijective_dExpOp_complex_iff A)

private lemma bijective_dExpOp_real_iff_complex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Function.Bijective (dExpOp ℝ A) ↔
      Function.Bijective (dExpOp ℂ (A.map Complex.ofRealHom)) := by
  let AC : Matrix (Fin d) (Fin d) ℂ := A.map Complex.ofRealHom
  constructor
  · intro hbij
    suffices hinj : Function.Injective (dExpOp ℂ AC) by
      exact ⟨hinj, (dExpOp ℂ AC).toLinearMap.injective_iff_surjective.mp hinj⟩
    change Function.Injective (dExpOp ℂ AC).toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro Z hZ; rw [LinearMap.mem_ker] at hZ; change dExpOp ℂ AC Z = 0 at hZ
    let Zre : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ (Z i j).re
    let Zim : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ (Z i j).im
    have hZ_decomp : Z = Zre.map Complex.ofRealHom + Complex.I • Zim.map Complex.ofRealHom := by
      ext i j
      simp only [Zre, Zim, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm Complex.I]
      exact (Complex.re_add_im (Z i j)).symm
    have happly : dExpOp ℂ AC Z =
        (dExpOp ℝ A Zre).map Complex.ofRealHom +
          Complex.I • (dExpOp ℝ A Zim).map Complex.ofRealHom := by
      conv_lhs => rw [hZ_decomp]
      rw [map_add, _root_.map_smul, map_ofReal_dExpOp, map_ofReal_dExpOp]
    rw [hZ] at happly
    have hre_zero : dExpOp ℝ A Zre = 0 := by
      ext i j; simpa using congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M i j).re) happly.symm
    have him_zero : dExpOp ℝ A Zim = 0 := by
      ext i j; simpa using congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M i j).im) happly.symm
    rw [hZ_decomp, hbij.1 (hre_zero.trans (map_zero (dExpOp ℝ A)).symm),
      hbij.1 (him_zero.trans (map_zero (dExpOp ℝ A)).symm)]
    ext i j; simp
  · intro hbij
    suffices hinj : Function.Injective (dExpOp ℝ A) by
      exact ⟨hinj, (dExpOp ℝ A).toLinearMap.injective_iff_surjective.mp hinj⟩
    change Function.Injective (dExpOp ℝ A).toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro M hM; rw [LinearMap.mem_ker] at hM; change dExpOp ℝ A M = 0 at hM
    have hMC : dExpOp ℂ AC (M.map Complex.ofRealHom) = 0 := by
      rw [← map_ofReal_dExpOp, hM]; ext i j; simp
    have hM0 : M.map Complex.ofRealHom = 0 :=
      hbij.1 (hMC.trans (map_zero (dExpOp ℂ AC)).symm)
    ext i j; simpa using congrArg (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X i j) hM0

/-- Spectral characterization of invertibility of `dExpOp` for real matrices: `dExpOp ℝ A` is
bijective if and only if the complexified adjoint `(adOp ℂ (A.map Complex.ofRealHom)).toLinearMap`
has no eigenvalue of the form `2mπi` with `m ∈ ℤ \ {0}`. -/
theorem bijective_dExpOp_real_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Function.Bijective (dExpOp ℝ A) ↔
      ∀ m : ℤ, m ≠ 0 →
        ¬ Module.End.HasEigenvalue (adOp ℂ (A.map Complex.ofRealHom)).toLinearMap
          ((2 * (m : ℝ) * Real.pi : ℂ) * Complex.I) :=
  (bijective_dExpOp_real_iff_complex A).trans (bijective_dExpOp_complex_iff _)

/-- Algebra-unit formulation of `bijective_dExpOp_real_iff`. -/
theorem isUnit_dExpOp_real_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    IsUnit (dExpOp ℝ A) ↔
      ∀ m : ℤ, m ≠ 0 →
        ¬ Module.End.HasEigenvalue (adOp ℂ (A.map Complex.ofRealHom)).toLinearMap
          ((2 * (m : ℝ) * Real.pi : ℂ) * Complex.I) :=
  ContinuousLinearMap.isUnit_iff_bijective.trans (bijective_dExpOp_real_iff A)

private lemma adOp_fin_two_entries {𝕜 : Type*} [RCLike 𝕜] (a b c d : 𝕜)
    (Z : Matrix (Fin 2) (Fin 2) 𝕜) :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![a, b], ![c, d]]
    adOp 𝕜 A Z 0 0 = b * Z 1 0 - c * Z 0 1 ∧
      adOp 𝕜 A Z 0 1 = (a - d) * Z 0 1 + b * (Z 1 1 - Z 0 0) ∧
      adOp 𝕜 A Z 1 0 = (d - a) * Z 1 0 + c * (Z 0 0 - Z 1 1) ∧
      adOp 𝕜 A Z 1 1 = c * Z 0 1 - b * Z 1 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [adOp_apply, matComm_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring)

private lemma mat_fin_two_eq_zero {R : Type*} [Zero R] {Z : Matrix (Fin 2) (Fin 2) R}
    (h00 : Z 0 0 = 0) (h01 : Z 0 1 = 0) (h10 : Z 1 0 = 0) (h11 : Z 1 1 = 0) : Z = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- First counterexample to the literal real-eigenvalue exclusion `λ ≠ 2mπ`: for
`A = Matrix.of ![![2 * Real.pi, 0], ![0, 0]]`, both `adOp ℝ A` and its complexification have `2π`
(`m = 1`) as an eigenvalue, yet `dExpOp ℝ A` is bijective. -/
theorem dExpOp_bijective_with_real_two_pi_eigenvalue :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 * Real.pi, 0], ![0, 0]]
    Module.End.HasEigenvalue (adOp ℝ A).toLinearMap (2 * ((1 : ℤ) : ℝ) * Real.pi) ∧
      Module.End.HasEigenvalue (adOp ℂ (A.map Complex.ofRealHom)).toLinearMap
        (2 * ((1 : ℤ) : ℝ) * Real.pi) ∧
      Function.Bijective (dExpOp ℝ A) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 * Real.pi, 0], ![0, 0]]
  let E01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hE01_ne : E01 ≠ 0 := fun h ↦ by simpa [E01] using congrArg (fun X ↦ X 0 1) h
  have had_real : adOp ℝ A E01 = (2 * ((1 : ℤ) : ℝ) * Real.pi) • E01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, E01, adOp_apply, matComm_def]
  have hE01C_ne : E01.map Complex.ofRealHom ≠ 0 := fun h ↦ by
    simpa [E01] using congrArg (fun X ↦ X 0 1) h
  have had_complex :
      adOp ℂ (A.map Complex.ofRealHom) (E01.map Complex.ofRealHom) =
        ((2 * ((1 : ℤ) : ℝ) * Real.pi : ℂ)) • E01.map Complex.ofRealHom := by
    rw [adOp_apply, ← map_matComm, ← adOp_apply, had_real]; ext i j; simp
  refine ⟨Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr had_real, hE01_ne⟩,
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr had_complex, hE01C_ne⟩,
    (bijective_dExpOp_real_iff A).mpr ?_⟩
  intro m hm0 heig
  set μ : ℂ := (2 * (m : ℝ) * Real.pi : ℂ) * Complex.I
  obtain ⟨Z, hZ⟩ := heig.exists_hasEigenvector
  have hAC : A.map Complex.ofRealHom = Matrix.of ![![(2 * Real.pi : ℂ), 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hZ_eq : adOp ℂ (Matrix.of ![![(2 * Real.pi : ℂ), 0], ![0, 0]]) Z = μ • Z :=
    hAC ▸ hZ.apply_eq_smul
  obtain ⟨e00, e01, e10, e11⟩ := adOp_fin_two_entries (2 * Real.pi : ℂ) 0 0 0 Z
  have hμ0 : μ ≠ 0 := by
    dsimp only [μ]
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hm0)))
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hpos_ne : (2 * Real.pi : ℂ) - μ ≠ 0 := fun hsub ↦ by
    have hre := congrArg Complex.re (sub_eq_zero.mp hsub)
    simp only [μ, Complex.mul_I_re] at hre; norm_cast at hre; linarith [Real.pi_pos]
  have hneg_ne : -(2 * Real.pi : ℂ) - μ ≠ 0 := fun hsub ↦ by
    have hre := congrArg Complex.re (sub_eq_zero.mp hsub)
    simp only [μ, Complex.mul_I_re] at hre; norm_cast at hre; linarith [Real.pi_pos]
  have h00 : Z 0 0 = 0 := by
    have h : μ * Z 0 0 = 0 := by simpa using (congrArg (fun X ↦ X 0 0) hZ_eq).symm.trans e00
    exact (mul_eq_zero.mp h).resolve_left hμ0
  have h11 : Z 1 1 = 0 := by
    have h : μ * Z 1 1 = 0 := by simpa using (congrArg (fun X ↦ X 1 1) hZ_eq).symm.trans e11
    exact (mul_eq_zero.mp h).resolve_left hμ0
  have h01 : Z 0 1 = 0 := by
    have h1 : μ * Z 0 1 = (2 * Real.pi : ℂ) * Z 0 1 := by
      simpa using (congrArg (fun X ↦ X 0 1) hZ_eq).symm.trans e01
    exact (mul_eq_zero.mp (by linear_combination -h1 : ((2 * Real.pi : ℂ) - μ) * Z 0 1 = 0)
      ).resolve_left hpos_ne
  have h10 : Z 1 0 = 0 := by
    have h1 : μ * Z 1 0 = -(2 * Real.pi : ℂ) * Z 1 0 := by
      simpa using (congrArg (fun X ↦ X 1 0) hZ_eq).symm.trans e10
    exact (mul_eq_zero.mp (by linear_combination -h1 : (-(2 * Real.pi : ℂ) - μ) * Z 1 0 = 0)
      ).resolve_left hneg_ne
  exact hZ.2 (mat_fin_two_eq_zero h00 h01 h10 h11)

private def complexToRotRingHom : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := Matrix.of ![![z.re, -z.im], ![z.im, z.re]]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp; ring

private lemma continuous_mat_fin_two {X : Type*} [TopologicalSpace X] (a b c d : X → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x : X ↦
      (Matrix.of ![![a x, b x], ![c x, d x]] : Matrix (Fin 2) (Fin 2) ℝ)) := by
  change Continuous (fun (x : X) (i j : Fin 2) ↦
    (Matrix.of ![![a x, b x], ![c x, d x]] : Matrix (Fin 2) (Fin 2) ℝ) i j)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

private lemma exp_skewSymm_two_by_two (θ : ℝ) :
    exp (Matrix.of ![![0, -θ], ![θ, 0]] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
  let : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := TauCeti.normedAlgebraRatOfReal
  have hcont : Continuous complexToRotRingHom :=
    continuous_mat_fin_two Complex.re (fun z ↦ -z.im) Complex.im Complex.re
      Complex.continuous_re Complex.continuous_im.neg Complex.continuous_im Complex.continuous_re
  have harg : complexToRotRingHom ((θ : ℂ) * Complex.I) =
      (Matrix.of ![![0, -θ], ![θ, 0]] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [complexToRotRingHom]
  rw [← harg, ← NormedSpace.map_exp complexToRotRingHom hcont, ← Complex.exp_eq_exp_ℂ,
    Complex.exp_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexToRotRingHom, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

/-- Second counterexample to the literal real-eigenvalue exclusion `λ ≠ 2mπ`: for the real
skew-symmetric generator `A = Matrix.of ![![0, -Real.pi], ![Real.pi, 0]]`, neither `adOp ℝ A` nor
its complexification has any nonzero real eigenvalue `2mπ`, yet `dExpOp ℝ A` annihilates the
nonzero matrix `M = Matrix.of ![![1, 0], ![0, -1]]` (via `expAd` conjugation by planar rotation
matrices) and is therefore not bijective. -/
theorem dExpOp_not_bijective_without_real_two_pi_eigenvalue :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -Real.pi], ![Real.pi, 0]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    (∀ m : ℤ, m ≠ 0 →
        ¬ Module.End.HasEigenvalue (adOp ℝ A).toLinearMap (2 * (m : ℝ) * Real.pi)) ∧
      (∀ m : ℤ, m ≠ 0 →
        ¬ Module.End.HasEigenvalue (adOp ℂ (A.map Complex.ofRealHom)).toLinearMap
          (2 * (m : ℝ) * Real.pi)) ∧
      M ≠ 0 ∧ dExpOp ℝ A M = 0 ∧ ¬ Function.Bijective (dExpOp ℝ A) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -Real.pi], ![Real.pi, 0]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  have hno_complex : ∀ m : ℤ, m ≠ 0 →
      ¬ Module.End.HasEigenvalue (adOp ℂ (A.map Complex.ofRealHom)).toLinearMap
        (2 * (m : ℝ) * Real.pi) := by
    intro m hm0 heig
    set r : ℝ := 2 * (m : ℝ) * Real.pi
    have hr0 : r ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm0)) Real.pi_ne_zero
    have hrC0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
    have hquad_ne : ((r : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < r ^ 2 + 4 * Real.pi ^ 2).ne'
    obtain ⟨Z, hZ⟩ := heig.exists_hasEigenvector
    have hAC :
        A.map Complex.ofRealHom = Matrix.of ![![0, -(Real.pi : ℂ)], ![(Real.pi : ℂ), 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hZ_eq :
        adOp ℂ (Matrix.of ![![0, -(Real.pi : ℂ)], ![(Real.pi : ℂ), 0]]) Z = (r : ℂ) • Z := by
      rw [← hAC]; simpa [r] using hZ.apply_eq_smul
    obtain ⟨e00, e01, e10, e11⟩ := adOp_fin_two_entries 0 (-(Real.pi : ℂ)) (Real.pi : ℂ) 0 Z
    have h00 : (r : ℂ) * Z 0 0 = -(Real.pi : ℂ) * Z 1 0 - (Real.pi : ℂ) * Z 0 1 := by
      simpa using (congrArg (fun X ↦ X 0 0) hZ_eq).symm.trans e00
    have h01 : (r : ℂ) * Z 0 1 = -(Real.pi : ℂ) * (Z 1 1 - Z 0 0) := by
      simpa using (congrArg (fun X ↦ X 0 1) hZ_eq).symm.trans e01
    have h10 : (r : ℂ) * Z 1 0 = (Real.pi : ℂ) * (Z 0 0 - Z 1 1) := by
      simpa using (congrArg (fun X ↦ X 1 0) hZ_eq).symm.trans e10
    have h11 : (r : ℂ) * Z 1 1 = (Real.pi : ℂ) * Z 0 1 + (Real.pi : ℂ) * Z 1 0 := by
      simpa using (congrArg (fun X ↦ X 1 1) hZ_eq).symm.trans e11
    have hbc_mul : ((r : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2) * (Z 0 1 + Z 1 0) = 0 := by
      linear_combination (r : ℂ) * h01 + (r : ℂ) * h10 +
        2 * (Real.pi : ℂ) * h00 - 2 * (Real.pi : ℂ) * h11
    have hbc : Z 0 1 + Z 1 0 = 0 := (mul_eq_zero.mp hbc_mul).resolve_left hquad_ne
    have ha : Z 0 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h00 - (Real.pi : ℂ) * hbc : (r : ℂ) * Z 0 0 = 0)
        ).resolve_left hrC0
    have hd : Z 1 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h11 + (Real.pi : ℂ) * hbc : (r : ℂ) * Z 1 1 = 0)
        ).resolve_left hrC0
    have hb : Z 0 1 = 0 := by
      rw [ha, hd, sub_self, mul_zero] at h01; exact (mul_eq_zero.mp h01).resolve_left hrC0
    have hc : Z 1 0 = 0 := by
      rw [ha, hd, sub_self, mul_zero] at h10; exact (mul_eq_zero.mp h10).resolve_left hrC0
    exact hZ.2 (mat_fin_two_eq_zero ha hb hc hd)
  have hno_real : ∀ m : ℤ, m ≠ 0 →
      ¬ Module.End.HasEigenvalue (adOp ℝ A).toLinearMap (2 * (m : ℝ) * Real.pi) := by
    intro m hm0 heig
    obtain ⟨X, hX⟩ := heig.exists_hasEigenvector
    have hXC_ne : X.map Complex.ofRealHom ≠ 0 := fun h0 ↦ hX.2 <| by
      ext i j; simpa using congrArg (fun Y ↦ Y i j) h0
    have hXC_eq :
        adOp ℂ (A.map Complex.ofRealHom) (X.map Complex.ofRealHom) =
          (2 * (m : ℝ) * Real.pi : ℂ) • X.map Complex.ofRealHom := by
      rw [adOp_apply, ← map_matComm, ← adOp_apply,
        show adOp ℝ A X = (2 * (m : ℝ) * Real.pi) • X from hX.apply_eq_smul]
      ext i j; simp
    exact hno_complex m hm0
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hXC_eq, hXC_ne⟩)
  have hM_ne : M ≠ 0 := fun h0 ↦ by simpa [M] using congrArg (fun X ↦ X 0 0) h0
  have hexpAd_rot (τ : ℝ) :
      expAd ℝ (τ • A) M =
        Matrix.of ![![Real.cos (2 * Real.pi * τ), Real.sin (2 * Real.pi * τ)],
          ![Real.sin (2 * Real.pi * τ), -Real.cos (2 * Real.pi * τ)]] := by
    have hτA : τ • A = Matrix.of ![![0, -(τ * Real.pi)], ![τ * Real.pi, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hneg :
        -(Matrix.of ![![0, -(τ * Real.pi)], ![τ * Real.pi, 0]] : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of ![![0, -(-(τ * Real.pi))], ![-(τ * Real.pi), 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [expAd_apply_eq_conj, hτA, hneg, exp_skewSymm_two_by_two, exp_skewSymm_two_by_two,
      Real.cos_neg, Real.sin_neg]
    have hcos2 : Real.cos (τ * Real.pi) ^ 2 - Real.sin (τ * Real.pi) ^ 2 =
        Real.cos (2 * Real.pi * τ) := by
      rw [show 2 * Real.pi * τ = 2 * (τ * Real.pi) by ring, Real.cos_two_mul']
    have hsin2 : 2 * Real.sin (τ * Real.pi) * Real.cos (τ * Real.pi) =
        Real.sin (2 * Real.pi * τ) := by
      rw [show 2 * Real.pi * τ = 2 * (τ * Real.pi) by ring, Real.sin_two_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    · linear_combination hcos2
    · linear_combination hsin2
    · linear_combination hsin2
    · linear_combination -hcos2
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hint_cos : (∫ τ in (0 : ℝ)..1, Real.cos (2 * Real.pi * τ)) = 0 := by
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * τ)) τ := fun τ _ ↦
      (((Real.hasDerivAt_sin (2 * Real.pi * τ)).comp τ
        ((hasDerivAt_id τ).const_mul (2 * Real.pi))).div_const (2 * Real.pi)).congr_deriv
        (by field_simp [h2pi])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [Real.sin_two_pi]
  have hint_sin : (∫ τ in (0 : ℝ)..1, Real.sin (2 * Real.pi * τ)) = 0 := by
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -Real.cos (2 * Real.pi * s) / (2 * Real.pi))
          (Real.sin (2 * Real.pi * τ)) τ := fun τ _ ↦
      ((((Real.hasDerivAt_cos (2 * Real.pi * τ)).comp τ
        ((hasDerivAt_id τ).const_mul (2 * Real.pi))).neg).div_const (2 * Real.pi)).congr_deriv
        (by field_simp [h2pi])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [Real.cos_two_pi]
  have hdM : dExpOp ℝ A M = 0 := by
    let : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.l2OpNormedAlgebraReal
    rw [dExpOp_apply_eq_integral]
    simp_rw [RCLike.ofReal_real_eq_id, id_eq, hexpAd_rot]
    have hint_mat : IntervalIntegrable
        (fun τ : ℝ ↦
          (Matrix.of ![![Real.cos (2 * Real.pi * τ), Real.sin (2 * Real.pi * τ)],
            ![Real.sin (2 * Real.pi * τ), -Real.cos (2 * Real.pi * τ)]] :
            Matrix (Fin 2) (Fin 2) ℝ))
        volume 0 1 :=
      (continuous_mat_fin_two
        (fun τ ↦ Real.cos (2 * Real.pi * τ)) (fun τ ↦ Real.sin (2 * Real.pi * τ))
        (fun τ ↦ Real.sin (2 * Real.pi * τ)) (fun τ ↦ -Real.cos (2 * Real.pi * τ))
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).intervalIntegrable 0 1
    ext i j
    let evalIJ : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      { toLinearMap := { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl,
                         map_smul' := fun _ _ ↦ rfl }
        cont := (continuous_apply j).comp (continuous_apply i) }
    change evalIJ (∫ τ in (0 : ℝ)..1,
      Matrix.of ![![Real.cos (2 * Real.pi * τ), Real.sin (2 * Real.pi * τ)],
        ![Real.sin (2 * Real.pi * τ), -Real.cos (2 * Real.pi * τ)]]) = 0
    rw [← evalIJ.intervalIntegral_comp_comm hint_mat]
    fin_cases i <;> fin_cases j <;>
      simp [evalIJ, hint_cos, hint_sin, intervalIntegral.integral_neg]
  exact ⟨hno_real, hno_complex, hM_ne, hdM,
    fun hbij ↦ hM_ne (hbij.1 (hdM.trans (map_zero (dExpOp ℝ A)).symm))⟩

end SpectralCharacterization

/-! ### 2. Logarithmic SDE Drift and Diffusion Coefficient Maps -/

section LogarithmicSDECoefficients

/-- Diffusion coefficient map `σ^ε_j(Y) = ε • ℒ_Y⁻¹(A^{(j)})` of the logarithmic Itô stochastic
differential equation on `(d × d)` matrices. -/
@[expose] noncomputable def magnusSigmaCoeff (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (ε : 𝕜)
    (Aj Y : Matrix (Fin d) (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜 :=
  ε • dExpInvOp 𝕜 Y Aj

/-- Drift coefficient map
`μ^{ε,δ}(Y) = ℒ_Y⁻¹(δ • B - 2⁻¹ • ∑ j, 𝒬_Y(σ^ε_j(Y), σ^ε_j(Y)))`
of the logarithmic Itô stochastic differential equation on `(d × d)` matrices. -/
@[expose] noncomputable def magnusMuCoeff (𝕜 : Type*) [RCLike 𝕜] {d q : ℕ} (ε δ : 𝕜)
    (A : Fin q → Matrix (Fin d) (Fin d) 𝕜) (B Y : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 :=
  dExpInvOp 𝕜 Y
    (δ • B -
      (2⁻¹ : 𝕜) •
        ∑ j : Fin q, ddExpOp 𝕜 Y (magnusSigmaCoeff 𝕜 ε (A j) Y) (magnusSigmaCoeff 𝕜 ε (A j) Y))

section MagnusCoeffAPI

variable {𝕜 : Type*} [RCLike 𝕜] {d q : ℕ}

/-- Definitional expansion of `magnusSigmaCoeff`. -/
theorem magnusSigmaCoeff_def (ε : 𝕜) (Aj Y : Matrix (Fin d) (Fin d) 𝕜) :
    magnusSigmaCoeff 𝕜 ε Aj Y = ε • dExpInvOp 𝕜 Y Aj := rfl

/-- Definitional expansion of `magnusMuCoeff`. -/
theorem magnusMuCoeff_def (ε δ : 𝕜) (A : Fin q → Matrix (Fin d) (Fin d) 𝕜)
    (B Y : Matrix (Fin d) (Fin d) 𝕜) :
    magnusMuCoeff 𝕜 ε δ A B Y =
      dExpInvOp 𝕜 Y
        (δ • B -
          (2⁻¹ : 𝕜) •
            ∑ j : Fin q,
              ddExpOp 𝕜 Y (magnusSigmaCoeff 𝕜 ε (A j) Y) (magnusSigmaCoeff 𝕜 ε (A j) Y)) := rfl

@[simp, grind =]
theorem magnusSigmaCoeff_zero_right (ε : 𝕜) (Aj : Matrix (Fin d) (Fin d) 𝕜) :
    magnusSigmaCoeff 𝕜 ε Aj 0 = ε • Aj := by
  simp [magnusSigmaCoeff_def]

@[simp, grind =]
theorem magnusMuCoeff_zero_right (ε δ : 𝕜) (A : Fin q → Matrix (Fin d) (Fin d) 𝕜)
    (B : Matrix (Fin d) (Fin d) 𝕜) :
    magnusMuCoeff 𝕜 ε δ A B 0 =
      δ • B - (2⁻¹ : 𝕜) • ∑ j : Fin q, (ε ^ 2) • (A j ^ 2) := by
  rw [magnusMuCoeff_def, dExpInvOp_zero, ContinuousLinearMap.id_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [magnusSigmaCoeff_zero_right, ddExpOp_zero_apply, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, ← two_smul 𝕜, smul_smul, smul_smul, smul_smul, sq, sq]
  congr 1; have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero; field_simp [h2]

/-- Convergent Bernoulli-adjoint series expansion of `magnusSigmaCoeff` on `‖Y‖ < Real.pi`. -/
theorem magnusSigmaCoeff_eq_tsum (ε : 𝕜) (Aj : Matrix (Fin d) (Fin d) 𝕜)
    {Y : Matrix (Fin d) (Fin d) 𝕜} (hY : ‖Y‖ < Real.pi) :
    magnusSigmaCoeff 𝕜 ε Aj Y =
      ε • ∑' k : ℕ, ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 Y k Aj := by
  rw [magnusSigmaCoeff_def, dExpInvOp_apply_eq_tsum hY]

/-- Convergent Bernoulli-adjoint series expansion of `magnusMuCoeff` on `‖Y‖ < Real.pi`. -/
theorem magnusMuCoeff_eq_tsum (ε δ : 𝕜) (A : Fin q → Matrix (Fin d) (Fin d) 𝕜)
    (B : Matrix (Fin d) (Fin d) 𝕜) {Y : Matrix (Fin d) (Fin d) 𝕜} (hY : ‖Y‖ < Real.pi) :
    magnusMuCoeff 𝕜 ε δ A B Y =
      ∑' k : ℕ, ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) •
        adPow 𝕜 Y k
          (δ • B -
            (2⁻¹ : 𝕜) •
              ∑ j : Fin q,
                ddExpOp 𝕜 Y (magnusSigmaCoeff 𝕜 ε (A j) Y) (magnusSigmaCoeff 𝕜 ε (A j) Y)) :=
  dExpInvOp_apply_eq_tsum hY _

/-- Expanded Bernoulli-adjoint and double-series representation of `magnusMuCoeff` on
`‖Y‖ < Real.pi`. -/
theorem magnusMuCoeff_eq_tsum_double (ε δ : 𝕜) (A : Fin q → Matrix (Fin d) (Fin d) 𝕜)
    (B : Matrix (Fin d) (Fin d) 𝕜) {Y : Matrix (Fin d) (Fin d) 𝕜} (hY : ‖Y‖ < Real.pi) :
    magnusMuCoeff 𝕜 ε δ A B Y =
      ∑' k : ℕ, ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) •
        adPow 𝕜 Y k
          (δ • B -
            (2⁻¹ : 𝕜) •
              ∑ j : Fin q,
                ((∑' n : ℕ, ∑' m : ℕ,
                    (((n + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 Y n (magnusSigmaCoeff 𝕜 ε (A j) Y)) *
                      (((m + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 Y m (magnusSigmaCoeff 𝕜 ε (A j) Y))) +
                  (∑' n : ℕ, ∑' m : ℕ,
                    (((n + m + 2) * (n + 1).factorial * m.factorial : ℕ) : 𝕜)⁻¹ •
                      matComm (adPow 𝕜 Y n (magnusSigmaCoeff 𝕜 ε (A j) Y))
                        (adPow 𝕜 Y m (magnusSigmaCoeff 𝕜 ε (A j) Y))))) := by
  rw [magnusMuCoeff_eq_tsum ε δ A B hY]; simp_rw [ddExpOp_apply_eq_tsum]

/-- Uniform spectral-norm bound on `magnusSigmaCoeff` over closed balls `‖Y‖ ≤ r` with
`r < Real.pi`. -/
theorem norm_magnusSigmaCoeff_le_of_norm_le (ε : 𝕜) (Aj : Matrix (Fin d) (Fin d) 𝕜)
    {Y : Matrix (Fin d) (Fin d) 𝕜} {r : ℝ} (hYr : ‖Y‖ ≤ r) (hr : r < Real.pi) :
    ‖magnusSigmaCoeff 𝕜 ε Aj Y‖ ≤
      ‖ε‖ * (∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (2 * r) ^ k) * ‖Aj‖ := by
  rw [magnusSigmaCoeff_def, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_dExpInvOp_apply_le_of_norm_le hYr hr Aj) (norm_nonneg ε)

/-- Uniform spectral-norm bound on `magnusMuCoeff` over closed balls `‖Y‖ ≤ r` with
`r < Real.pi`. -/
theorem norm_magnusMuCoeff_le_of_norm_le (ε δ : 𝕜) (A : Fin q → Matrix (Fin d) (Fin d) 𝕜)
    (B : Matrix (Fin d) (Fin d) 𝕜) {Y : Matrix (Fin d) (Fin d) 𝕜} {r : ℝ}
    (hYr : ‖Y‖ ≤ r) (hr : r < Real.pi) :
    ‖magnusMuCoeff 𝕜 ε δ A B Y‖ ≤
      (∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (2 * r) ^ k) *
        (‖δ‖ * ‖B‖ +
          (3 / 2 : ℝ) * Real.exp (4 * r) *
            (‖ε‖ ^ 2 * (∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (2 * r) ^ k) ^ 2) *
            ∑ j : Fin q, ‖A j‖ ^ 2) := by
  have hr0 : 0 ≤ r := (norm_nonneg Y).trans hYr
  set C : ℝ := ∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (2 * r) ^ k
  have hC0 : 0 ≤ C := tsum_nonneg fun _ ↦ by positivity
  rw [magnusMuCoeff_def]
  refine (norm_dExpInvOp_apply_le_of_norm_le hYr hr _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, RCLike.norm_ofNat]
  refine add_le_add le_rfl ?_
  calc
    (2 : ℝ)⁻¹ * ‖∑ j : Fin q,
        ddExpOp 𝕜 Y (magnusSigmaCoeff 𝕜 ε (A j) Y) (magnusSigmaCoeff 𝕜 ε (A j) Y)‖
        ≤ (2 : ℝ)⁻¹ * ∑ j : Fin q,
            ‖ddExpOp 𝕜 Y (magnusSigmaCoeff 𝕜 ε (A j) Y) (magnusSigmaCoeff 𝕜 ε (A j) Y)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * ∑ j : Fin q,
          (3 * Real.exp (4 * r)) * (‖ε‖ * C * ‖A j‖) * (‖ε‖ * C * ‖A j‖) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      have hσ := norm_magnusSigmaCoeff_le_of_norm_le ε (A j) hYr hr
      have hexp : Real.exp (4 * ‖Y‖) ≤ Real.exp (4 * r) := Real.exp_le_exp.mpr (by linarith)
      exact (norm_ddExpOp_apply_le Y _ _).trans
        (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hσ
            (norm_nonneg _) (by positivity))
          hσ (norm_nonneg _) (by positivity))
    _ = (3 / 2 : ℝ) * Real.exp (4 * r) * (‖ε‖ ^ 2 * C ^ 2) * ∑ j : Fin q, ‖A j‖ ^ 2 := by
      rw [show (∑ j : Fin q, (3 * Real.exp (4 * r)) * (‖ε‖ * C * ‖A j‖) * (‖ε‖ * C * ‖A j‖)) =
          (3 * Real.exp (4 * r) * (‖ε‖ ^ 2 * C ^ 2)) * ∑ j : Fin q, ‖A j‖ ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      ring

/-- Continuity of `Y ↦ magnusSigmaCoeff 𝕜 ε Aj Y` on the open ball `{Y | ‖Y‖ < Real.pi}`. -/
theorem continuousOn_magnusSigmaCoeff (ε : 𝕜) (Aj : Matrix (Fin d) (Fin d) 𝕜) :
    ContinuousOn (magnusSigmaCoeff 𝕜 ε Aj) {Y | ‖Y‖ < Real.pi} := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  have heq : magnusSigmaCoeff 𝕜 ε Aj =
      fun Y ↦ ContinuousLinearMap.lsmul 𝕜 𝕜 ε (ContinuousLinearMap.apply 𝕜 E Aj (dExpInvOp 𝕜 Y)) :=
    rfl
  rw [heq]
  exact (ContinuousLinearMap.lsmul 𝕜 𝕜 ε).continuous.comp_continuousOn
    ((ContinuousLinearMap.apply 𝕜 E Aj).continuous.comp_continuousOn continuousOn_dExpInvOp)

/-- Continuity of `Y ↦ magnusMuCoeff 𝕜 ε δ A B Y` on the open ball `{Y | ‖Y‖ < Real.pi}`. -/
theorem continuousOn_magnusMuCoeff (ε δ : 𝕜) (A : Fin q → Matrix (Fin d) (Fin d) 𝕜)
    (B : Matrix (Fin d) (Fin d) 𝕜) :
    ContinuousOn (magnusMuCoeff 𝕜 ε δ A B) {Y | ‖Y‖ < Real.pi} := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  let rhs : E → E := fun Y ↦
    δ • B - ContinuousLinearMap.lsmul 𝕜 𝕜 (2⁻¹ : 𝕜)
      (∑ j : Fin q, ddExpOp 𝕜 Y (magnusSigmaCoeff 𝕜 ε (A j) Y) (magnusSigmaCoeff 𝕜 ε (A j) Y))
  have hrhs_cont : ContinuousOn rhs {Y | ‖Y‖ < Real.pi} := by
    refine continuousOn_const.sub
      ((ContinuousLinearMap.lsmul 𝕜 𝕜 (2⁻¹ : 𝕜)).continuous.comp_continuousOn ?_)
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    have hσ := continuousOn_magnusSigmaCoeff ε (A j)
    exact (continuous_ddExpOp_uncurry (𝕜 := 𝕜) (d := d)).comp_continuousOn
      (continuousOn_id.prodMk (hσ.prodMk hσ))
  have hev : Continuous (fun p : (E →L[𝕜] E) × E ↦ p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have heq : magnusMuCoeff 𝕜 ε δ A B = fun Y ↦ (dExpInvOp 𝕜 Y) (rhs Y) := rfl
  rw [heq]
  exact hev.comp_continuousOn (continuousOn_dExpInvOp.prodMk hrhs_cont)

/-- Exact equivalence between the implicit exponential-differential Itô matching equations and
Baker's explicit diffusion and drift formulas on the open ball `‖Y‖ < Real.pi`. -/
theorem dExpOp_ito_system_iff_magnusCoeff (ε δ : 𝕜) (A : Fin q → Matrix (Fin d) (Fin d) 𝕜)
    (B : Matrix (Fin d) (Fin d) 𝕜) {Y : Matrix (Fin d) (Fin d) 𝕜} (hY : ‖Y‖ < Real.pi)
    {σ : Fin q → Matrix (Fin d) (Fin d) 𝕜} {μ : Matrix (Fin d) (Fin d) 𝕜} :
    ((∀ j : Fin q, dExpOp 𝕜 Y (σ j) = ε • A j) ∧
        dExpOp 𝕜 Y μ + (2⁻¹ : 𝕜) • ∑ j : Fin q, ddExpOp 𝕜 Y (σ j) (σ j) = δ • B) ↔
      (∀ j : Fin q, σ j = magnusSigmaCoeff 𝕜 ε (A j) Y) ∧
        μ = magnusMuCoeff 𝕜 ε δ A B Y := by
  have hinv (X Z : Matrix (Fin d) (Fin d) 𝕜) :
      dExpOp 𝕜 Y X = Z ↔ X = dExpInvOp 𝕜 Y Z :=
    ⟨fun h ↦ by rw [← h, dExpInvOp_dExpOp_apply hY],
      by rintro rfl; exact dExpOp_dExpInvOp_apply hY Z⟩
  have hσ_iff :
      (∀ j : Fin q, dExpOp 𝕜 Y (σ j) = ε • A j) ↔
        ∀ j : Fin q, σ j = magnusSigmaCoeff 𝕜 ε (A j) Y :=
    forall_congr' fun j ↦ by rw [hinv, _root_.map_smul, magnusSigmaCoeff_def]
  constructor
  · rintro ⟨hσ, hμ⟩
    have hσ' := hσ_iff.mp hσ
    refine ⟨hσ', (hinv _ _).mp ?_⟩
    rw [eq_sub_iff_add_eq]; simpa only [hσ'] using hμ
  · rintro ⟨hσ', rfl⟩
    refine ⟨hσ_iff.mpr hσ', ?_⟩
    rw [magnusMuCoeff_def, dExpOp_dExpInvOp_apply hY]
    simp only [hσ', sub_add_cancel]

end MagnusCoeffAPI

end LogarithmicSDECoefficients

end Papers.arxiv_2001_01098
