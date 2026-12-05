module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Farzaneh Pouladi Najafabadi and Hamid Reza Moradi, "Advanced Refinements of Numerical Radius
Inequalities", arXiv:2011.08443 (v1), https://arxiv.org/abs/2011.08443. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.KatoInequality
public import PaperLib.Analysis.PositiveOperator.Basic
public import PaperLib.Analysis.PositiveOperator.Cordes

import PaperLib.Analysis.InnerProductSpace.NumericalRangeCompression
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Preliminaries for "Advanced Refinements of Numerical Radius Inequalities"

Section 1 of Najafabadi and Moradi (`arXiv:2011.08443v1`), building directly on
`PaperLib.Analysis.InnerProductSpace.KatoInequality` and `PaperLib.Analysis.PositiveOperator`:
* Equality cases in the norm equivalence `(1 / 2) * ‖A‖ ≤ ω(A) ≤ ‖A‖`: `A ^ 2 = 0` gives
  `ω(A) = (1 / 2) * ‖A‖` and `IsStarNormal A` gives `ω(A) = ‖A‖`.
* Berger's power inequality `ω(A ^ n) ≤ ω(A) ^ n` (`n : ℕ`), proved via Pearcy's roots-of-unity
  resolvent identity.
* Kittaneh's inequalities `ω(A) ≤ (1 / 2) * (‖A‖ + √‖A ^ 2‖)`,
  `ω(A) ^ 2 ≤ (1 / 2) * ‖|A|^2 + |A^*|^2‖`, and `(1 / 4) * ‖|A|^2 + |A^*|^2‖ ≤ ω(A) ^ 2`.
* The power quadratic-form specialization of Kato's mixed Cauchy–Schwarz inequality in square-root
  form with exponents `2 * (1 - v)` and `2 * v` (`0 ≤ v ≤ 1`).

Note: The monotone functional calculus identity `‖f(|A|)‖ = f(‖A‖)` (Section 1 remark),
Kittaneh's block-sum and modulus-square sum inequalities (Lemma 1.1), Kittaneh's modulus-sum bound
`ω(A) ≤ (1 / 2) * ‖|A| + |A^*|‖`, and Kato's general continuous-function mixed Cauchy–Schwarz
inequality (first half of Lemma 1.2) are proven directly in
`PaperLib.Analysis.PositiveOperator.Basic` and
`PaperLib.Analysis.InnerProductSpace.KatoInequality`.

## Main declarations

* `Papers.arxiv_2011_08443.numericalRadius_le_half_add_sqrt_norm_sq`
* `Papers.arxiv_2011_08443.numericalRadius_eq_opNorm_of_isStarNormal`
* `Papers.arxiv_2011_08443.numericalRadius_eq_half_opNorm_of_sq_eq_zero`
* `Papers.arxiv_2011_08443.numericalRadius_pow_le`
* `Papers.arxiv_2011_08443.numericalRadius_sq_le_half_norm_modulus_sq_add`
* `Papers.arxiv_2011_08443.quarter_norm_modulus_sq_add_le_numericalRadius_sq`
* `Papers.arxiv_2011_08443.norm_inner_le_sqrt_re_inner_rpow_modulus_mul`

## Source correspondence

Compiled `main.tex` (`arXiv:2011.08443v1`):
* Section 1 (eq. (1.1) equalities, eq. (1.2), eq. (1.3), eq. (1.5), eq. (1.6)):
  `Papers.arxiv_2011_08443.numericalRadius_eq_opNorm_of_isStarNormal`,
  `Papers.arxiv_2011_08443.numericalRadius_eq_half_opNorm_of_sq_eq_zero`,
  `Papers.arxiv_2011_08443.numericalRadius_pow_le`,
  `Papers.arxiv_2011_08443.numericalRadius_le_half_add_sqrt_norm_sq`,
  `Papers.arxiv_2011_08443.numericalRadius_sq_le_half_norm_modulus_sq_add`,
  `Papers.arxiv_2011_08443.quarter_norm_modulus_sq_add_le_numericalRadius_sq`.
* Lemma 1.2 (second inequality):
  `Papers.arxiv_2011_08443.norm_inner_le_sqrt_re_inner_rpow_modulus_mul`.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2011_08443

section Preliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma pearcy_zeta_pow {n : ℕ} (hn : 0 < n) :
    Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) ^ n = 1 := by
  rw [← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma pearcy_zeta_sum_zero {n j : ℕ} (hn : 0 < n) (hj_pos : 0 < j) (hj_lt : j < n) :
    ∑ k ∈ Finset.range n,
      (Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) ^ k) ^ j = 0 := by
  set ζ : ℂ := Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I)
  have hζ_pow : ζ ^ n = 1 := pearcy_zeta_pow hn
  have hne : ζ ^ j ≠ 1 := by
    intro heq
    have hexp : Complex.exp ((((j : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [ζ, ← Complex.exp_nat_mul, mul_assoc] using heq
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
    have hm' : (((j : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc (((j : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I
          = ↑m * (2 * ↑Real.pi * Complex.I) := hm
        _ = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hre : (j : ℝ) * (2 * Real.pi / n) = (m : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_inj.mp hm'
    have hdiv : (j : ℝ) / n = m := by
      have hmul : ((j : ℝ) / n) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
        calc (j : ℝ) / n * (2 * Real.pi)
            = (j : ℝ) * (2 * Real.pi / n) := by ring
          _ = (m : ℝ) * (2 * Real.pi) := hre
      exact mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne') hmul
    have hm_gt0 : (0 : ℝ) < m := by
      rw [← hdiv]
      exact div_pos (Nat.cast_pos.mpr hj_pos) (Nat.cast_pos.mpr hn)
    have hm_lt1 : (m : ℝ) < 1 := by
      rw [← hdiv, div_lt_one (Nat.cast_pos.mpr hn)]
      exact Nat.cast_lt.mpr hj_lt
    have hm_ge1 : (1 : ℤ) ≤ m := by exact_mod_cast hm_gt0
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm_ge1
    linarith
  have hgeom := geom_sum_mul (ζ ^ j) n
  rw [← pow_mul, mul_comm j n, pow_mul, hζ_pow, one_pow, sub_self] at hgeom
  have hsum := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
  simpa [pow_right_comm] using hsum

private lemma pearcy_resolvent_identity {R : H →L[ℂ] H} (hR_rad : R.numericalRadius < 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ u : ℕ → H →L[ℂ] H,
      (∀ k : ℕ,
        (1 - (Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) ^ k) • R) * u k = 1) ∧
      (∑ k ∈ Finset.range n, u k) * (1 - R ^ n) = (n : ℂ) • (1 : H →L[ℂ] H) := by
  set ζ : ℂ := Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ_pow : ζ ^ n = 1 := pearcy_zeta_pow hn
  have hunit : ∀ k : ℕ, IsUnit (1 - (ζ ^ k) • R) := by
    intro k
    by_contra hnot
    have hmem : (1 : ℂ) ∈ spectrum ℂ ((ζ ^ k) • R) := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul]
      exact hnot
    have hnorm_le := norm_le_numericalRadius_of_mem_spectrum hmem
    have hzk_rad : ((ζ ^ k) • R).numericalRadius = R.numericalRadius := by
      rw [numericalRadius_smul, norm_pow, hζ_norm, one_pow, one_mul]
    rw [norm_one, hzk_rad] at hnorm_le
    linarith
  let u : ℕ → H →L[ℂ] H := fun k ↦ ↑((hunit k).unit⁻¹)
  have hu_mul : ∀ k : ℕ, (1 - (ζ ^ k) • R) * u k = 1 := fun k ↦ by
    dsimp only [u]
    calc (1 - (ζ ^ k) • R) * ↑((hunit k).unit⁻¹)
        = ((hunit k).unit : H →L[ℂ] H) * ↑((hunit k).unit⁻¹) :=
            congrArg (· * ↑((hunit k).unit⁻¹)) (hunit k).unit_spec.symm
      _ = ↑((hunit k).unit * (hunit k).unit⁻¹) := (Units.val_mul _ _).symm
      _ = 1 := by rw [mul_inv_cancel, Units.val_one]
  have hcomm_u_R : ∀ k : ℕ, Commute (u k) R := fun k ↦ by
    have hcomm1 : Commute (1 - (ζ ^ k) • R) R :=
      (Commute.one_left R).sub_left ((Commute.refl R).smul_left (ζ ^ k))
    have hcomm_unit : Commute ((hunit k).unit : H →L[ℂ] H) R := by
      simpa [(hunit k).unit_spec] using hcomm1
    exact hcomm_unit.units_inv_left
  refine ⟨u, hu_mul, ?_⟩
  have hterm : ∀ k ∈ Finset.range n,
      (1 - R ^ n) * u k = ∑ j ∈ Finset.range n, (ζ ^ k) ^ j • R ^ j := by
    intro k _
    have hzk : 1 - R ^ n = 1 - ((ζ ^ k) • R) ^ n := by
      conv_rhs => rw [smul_pow, ← pow_mul, mul_comm k n, pow_mul, hζ_pow, one_pow, one_smul]
    have hgeom : 1 - ((ζ ^ k) • R) ^ n =
        (1 - (ζ ^ k) • R) * ∑ j ∈ Finset.range n, ((ζ ^ k) • R) ^ j :=
      (mul_neg_geom_sum ((ζ ^ k) • R) n).symm
    have hcomm_sum : Commute (∑ j ∈ Finset.range n, ((ζ ^ k) • R) ^ j) (u k) :=
      Commute.sum_left _ _ _ fun j _ ↦ (((hcomm_u_R k).smul_right (ζ ^ k)).pow_right j).symm
    calc (1 - R ^ n) * u k
        = ((1 - (ζ ^ k) • R) * ∑ j ∈ Finset.range n, ((ζ ^ k) • R) ^ j) * u k := by
            rw [hzk, hgeom]
      _ = (1 - (ζ ^ k) • R) * ((∑ j ∈ Finset.range n, ((ζ ^ k) • R) ^ j) * u k) :=
            mul_assoc _ _ _
      _ = (1 - (ζ ^ k) • R) * (u k * ∑ j ∈ Finset.range n, ((ζ ^ k) • R) ^ j) := by
            rw [hcomm_sum]
      _ = ((1 - (ζ ^ k) • R) * u k) * ∑ j ∈ Finset.range n, ((ζ ^ k) • R) ^ j := by
            rw [mul_assoc]
      _ = ∑ j ∈ Finset.range n, (ζ ^ k) ^ j • R ^ j := by
            rw [hu_mul k, one_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_pow]
  have hcomm_prod : Commute (∑ k ∈ Finset.range n, u k) (1 - R ^ n) :=
    Commute.sum_left _ _ _ fun k _ ↦ (Commute.one_right _).sub_right ((hcomm_u_R k).pow_right n)
  rw [hcomm_prod, Finset.mul_sum]
  calc ∑ k ∈ Finset.range n, (1 - R ^ n) * u k
      = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, (ζ ^ k) ^ j • R ^ j :=
          Finset.sum_congr rfl hterm
    _ = ∑ j ∈ Finset.range n, (∑ k ∈ Finset.range n, (ζ ^ k) ^ j) • R ^ j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_smul]
    _ = (n : ℂ) • (1 : H →L[ℂ] H) := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j hj hj0
            rw [pearcy_zeta_sum_zero hn (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj),
              zero_smul]
          · intro h0
            exact absurd (Finset.mem_range.mpr hn) h0

private lemma numericalRadius_pow_le_one {T : H →L[ℂ] H} (hT : T.numericalRadius ≤ 1)
    {n : ℕ} (hn : 0 < n) : (T ^ n).numericalRadius ≤ 1 := by
  rw [numericalRadius_le_iff zero_le_one]
  intro x hx
  obtain ⟨α, hα_norm, hα_mul⟩ := RCLike.exists_norm_eq_mul_self ⟪x, (T ^ n) x⟫_ℂ
  set θ : ℂ := Complex.exp (((Complex.arg α / n : ℝ) : ℂ) * Complex.I)
  have hθ_norm : ‖θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hθ_pow : θ ^ n = α := by
    have hpow : θ ^ n = Complex.exp ((Complex.arg α : ℂ) * Complex.I) := by
      dsimp only [θ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
    have hpolar := Complex.norm_mul_exp_arg_mul_I α
    rw [hα_norm, Complex.ofReal_one, one_mul] at hpolar
    exact hpow.trans hpolar
  set S : H →L[ℂ] H := θ • T
  have hS_rad : S.numericalRadius ≤ 1 := by
    rw [numericalRadius_smul, hθ_norm, one_mul]
    exact hT
  have hSn_re : RCLike.re ⟪x, (S ^ n) x⟫_ℂ = ‖⟪x, (T ^ n) x⟫_ℂ‖ := by
    rw [show S ^ n = α • T ^ n by rw [smul_pow, hθ_pow], smul_apply, inner_smul_right, ← hα_mul,
      RCLike.ofReal_re]
  rw [← hSn_re]
  set ζ : ℂ := Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hrad_bound : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r ^ n * RCLike.re ⟪x, (S ^ n) x⟫_ℂ ≤ 1 := by
    intro r hr
    set R : H →L[ℂ] H := (r : ℂ) • S
    have hR_rad : R.numericalRadius < 1 := by
      rw [numericalRadius_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      nlinarith [hr.1, hr.2, hS_rad, S.numericalRadius_nonneg]
    obtain ⟨u, hu_mul, hsum_inv⟩ := pearcy_resolvent_identity hR_rad hn
    let v : ℕ → H := fun k ↦ ((n : ℂ)⁻¹ • u k) ((1 - R ^ n) x)
    have hv_sum : ∑ k ∈ Finset.range n, v k = x := by
      have hlin : ∑ k ∈ Finset.range n, ((n : ℂ)⁻¹ • u k) =
          (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, u k := (Finset.smul_sum).symm
      calc ∑ k ∈ Finset.range n, v k
          = (∑ k ∈ Finset.range n, ((n : ℂ)⁻¹ • u k)) ((1 - R ^ n) x) := by
              simp [v, sum_apply]
        _ = (n : ℂ)⁻¹ • (((∑ k ∈ Finset.range n, u k) * (1 - R ^ n)) x) := by
              rw [hlin, smul_apply, mul_def, comp_apply]
        _ = x := by
              rw [hsum_inv, smul_apply, one_apply_eq_self, smul_smul,
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
    have hv_img : ∀ k : ℕ, (1 - (ζ ^ k) • R) (v k) = (n : ℂ)⁻¹ • (1 - R ^ n) x := fun k ↦ by
      dsimp only [v]
      rw [smul_apply, map_smul, ← comp_apply, ← mul_def, hu_mul k, one_apply_eq_self]
    have hinner_id : (n : ℂ)⁻¹ * ⟪x, (1 - R ^ n) x⟫_ℂ =
        ∑ k ∈ Finset.range n, ⟪v k, (1 - (ζ ^ k) • R) (v k)⟫_ℂ := by
      calc (n : ℂ)⁻¹ * ⟪x, (1 - R ^ n) x⟫_ℂ
          = ⟪x, (n : ℂ)⁻¹ • (1 - R ^ n) x⟫_ℂ := (inner_smul_right _ _ _).symm
        _ = ⟪∑ k ∈ Finset.range n, v k, (n : ℂ)⁻¹ • (1 - R ^ n) x⟫_ℂ := by rw [hv_sum]
        _ = ∑ k ∈ Finset.range n, ⟪v k, (n : ℂ)⁻¹ • (1 - R ^ n) x⟫_ℂ := sum_inner _ _ _
        _ = ∑ k ∈ Finset.range n, ⟪v k, (1 - (ζ ^ k) • R) (v k)⟫_ℂ :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hv_img k]
    have hre_nonneg : 0 ≤ RCLike.re ⟪x, (1 - R ^ n) x⟫_ℂ := by
      have hre_term : ∀ k : ℕ, 0 ≤ RCLike.re ⟪v k, (1 - (ζ ^ k) • R) (v k)⟫_ℂ := fun k ↦ by
        rw [sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, inner_smul_right, map_sub,
          inner_self_eq_norm_sq]
        have hle := ((R.norm_inner_apply_self_le_numericalRadius (v k)).trans
          (mul_le_mul_of_nonneg_right hR_rad.le (sq_nonneg ‖v k‖)))
        have habs : RCLike.re (ζ ^ k * ⟪v k, R (v k)⟫_ℂ) ≤ ‖v k‖ ^ 2 := by
          calc RCLike.re (ζ ^ k * ⟪v k, R (v k)⟫_ℂ)
              ≤ ‖ζ ^ k * ⟪v k, R (v k)⟫_ℂ‖ := RCLike.re_le_norm _
            _ = ‖⟪v k, R (v k)⟫_ℂ‖ := by rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
            _ ≤ ‖v k‖ ^ 2 := hle.trans (by nlinarith [sq_nonneg ‖v k‖])
        linarith
      have hre_eq : (n : ℝ)⁻¹ * RCLike.re ⟪x, (1 - R ^ n) x⟫_ℂ =
          ∑ k ∈ Finset.range n, RCLike.re ⟪v k, (1 - (ζ ^ k) • R) (v k)⟫_ℂ := by
        have hre_l := congrArg RCLike.re hinner_id
        rw [show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          RCLike.re_to_complex, Complex.re_ofReal_mul, map_sum] at hre_l
        simpa only [RCLike.re_to_complex] using hre_l
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, RCLike.re ⟪v k, (1 - (ζ ^ k) • R) (v k)⟫_ℂ :=
        Finset.sum_nonneg fun k _ ↦ hre_term k
      have hn_inv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
      nlinarith
    have hexpand : RCLike.re ⟪x, (1 - R ^ n) x⟫_ℂ = 1 - r ^ n * RCLike.re ⟪x, (S ^ n) x⟫_ℂ := by
      rw [sub_apply, one_apply_eq_self, inner_sub_right, map_sub, inner_self_eq_norm_sq, hx,
        one_pow, show R ^ n = (((r ^ n : ℝ) : ℂ)) • S ^ n by rw [smul_pow]; push_cast; rfl,
        smul_apply, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul]
      rfl
    linarith
  have htend : Tendsto (fun r : ℝ ↦ r ^ n * RCLike.re ⟪x, (S ^ n) x⟫_ℂ) (𝓝[<] (1 : ℝ))
      (𝓝 (RCLike.re ⟪x, (S ^ n) x⟫_ℂ)) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ n * RCLike.re ⟪x, (S ^ n) x⟫_ℂ) := by fun_prop
    simpa only [one_pow, one_mul] using
      (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact hrad_bound r hr

/-- **Berger's power inequality**: for every bounded linear operator `A : H →L[ℂ] H` on a complete
complex Hilbert space and every natural number `n : ℕ`,
`(A ^ n).numericalRadius ≤ A.numericalRadius ^ n`. -/
theorem numericalRadius_pow_le (A : H →L[ℂ] H) (n : ℕ) :
    (A ^ n).numericalRadius ≤ A.numericalRadius ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [pow_zero, pow_zero]
    by_cases hH : Nontrivial H
    · rw [numericalRadius_one]
    · rw [not_nontrivial_iff_subsingleton] at hH
      rw [numericalRadius_eq_zero_of_subsingleton]
      exact zero_le_one
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    rcases eq_or_lt_of_le A.numericalRadius_nonneg with h0 | hpos
    · have hA0 : A = 0 := A.numericalRadius_eq_zero_iff.mp h0.symm
      rw [hA0, zero_pow hn0, numericalRadius_zero, zero_pow hn0]
    · set c : ℝ := A.numericalRadius
      set T : H →L[ℂ] H := ((c⁻¹ : ℝ) : ℂ) • A
      have hT_rad : T.numericalRadius ≤ 1 := by
        rw [numericalRadius_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have hTn := numericalRadius_pow_le_one hT_rad hn_pos
      have hscale : (A ^ n).numericalRadius = c ^ n * (T ^ n).numericalRadius := by
        have hAn : A ^ n = ((c ^ n : ℝ) : ℂ) • T ^ n := by
          rw [smul_pow, smul_smul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow,
            mul_inv_cancel₀ hpos.ne', one_pow, Complex.ofReal_one, one_smul]
        rw [hAn, numericalRadius_smul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hpos.le n)]
      rw [hscale]
      exact mul_le_of_le_one_right (pow_nonneg hpos.le n) hTn

/-- **Kittaneh's quadratic numerical radius bound**:
`A.numericalRadius ≤ (1 / 2) * (‖A‖ + √‖A ^ 2‖)`. -/
theorem numericalRadius_le_half_add_sqrt_norm_sq (A : H →L[ℂ] H) :
    A.numericalRadius ≤ (1 / 2 : ℝ) * (‖A‖ + √‖A ^ 2‖) := by
  have h1 : A.numericalRadius ≤ (1 / 2 : ℝ) * ‖A.modulus + (A†).modulus‖ :=
    A.numericalRadius_le_half_norm_modulus_add
  have h2 := norm_add_le_half_add_sqrt_of_nonneg A.modulus_nonneg (A†).modulus_nonneg
  have hmod1 : ‖A.modulus‖ = ‖A‖ := A.norm_modulus
  have hmod2 : ‖(A†).modulus‖ = ‖A‖ := (A†).norm_modulus.trans (adjoint.norm_map A)
  have hsq1 : CFC.sqrt A.modulus = A.modulus ^ (1 / 2 : ℝ) := CFC.sqrt_eq_rpow
  have hsq2 : CFC.sqrt (A†).modulus = (A†).modulus ^ (1 / 2 : ℝ) := CFC.sqrt_eq_rpow
  have hcord : ‖(A.modulus ^ (1 / 2 : ℝ)) ∘L ((A†).modulus ^ (1 / 2 : ℝ))‖ ≤ √‖A ^ 2‖ := by
    have hc := norm_rpow_comp_rpow_le A.modulus_nonneg (A†).modulus_nonneg
      (p := 1 / 2) (by norm_num)
    rwa [A.norm_modulus_comp_adjoint_modulus, ← Real.sqrt_eq_rpow] at hc
  rw [hmod1, hmod2, hsq1, hsq2, sub_self, zero_pow two_ne_zero, zero_add] at h2
  have hsqrt4 :
      √(4 * ‖(A.modulus ^ (1 / 2 : ℝ)) ∘L ((A†).modulus ^ (1 / 2 : ℝ))‖ ^ 2) =
        2 * ‖(A.modulus ^ (1 / 2 : ℝ)) ∘L ((A†).modulus ^ (1 / 2 : ℝ))‖ := by
    rw [show 4 * ‖(A.modulus ^ (1 / 2 : ℝ)) ∘L ((A†).modulus ^ (1 / 2 : ℝ))‖ ^ 2 =
        (2 * ‖(A.modulus ^ (1 / 2 : ℝ)) ∘L ((A†).modulus ^ (1 / 2 : ℝ))‖) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt4] at h2
  linarith

/-- Normal bounded operators on a complex Hilbert space achieve `A.numericalRadius = ‖A‖`. -/
theorem numericalRadius_eq_opNorm_of_isStarNormal (A : H →L[ℂ] H) [IsStarNormal A] :
    A.numericalRadius = ‖A‖ := by
  have hsr : (spectralRadius ℂ A).toReal = ‖A‖ := by
    rw [IsStarNormal.spectralRadius_eq_nnNorm A, ENNReal.coe_toReal, coe_nnNorm]
  exact le_antisymm A.numericalRadius_le_opNorm
    (hsr ▸ A.toReal_spectralRadius_le_numericalRadius)

/-- Operators with `A ^ 2 = 0` achieve the lower equivalence bound
`A.numericalRadius = (1 / 2) * ‖A‖`. -/
theorem numericalRadius_eq_half_opNorm_of_sq_eq_zero {A : H →L[ℂ] H} (hsq : A ^ 2 = 0) :
    A.numericalRadius = (1 / 2 : ℝ) * ‖A‖ := by
  have hle : A.numericalRadius ≤ (1 / 2 : ℝ) * ‖A‖ := by
    simpa [hsq] using numericalRadius_le_half_add_sqrt_norm_sq A
  exact le_antisymm hle (by linarith [A.half_opNorm_le_numericalRadius])

/-- **Kittaneh's modulus-square numerical radius bound**:
`A.numericalRadius ^ 2 ≤ (1 / 2) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖`. -/
theorem numericalRadius_sq_le_half_norm_modulus_sq_add (A : H →L[ℂ] H) :
    A.numericalRadius ^ 2 ≤ (1 / 2 : ℝ) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ := by
  have hsq := pow_le_pow_left₀ A.numericalRadius_nonneg
    A.numericalRadius_le_sqrt_half_norm_modulus_sq_add 2
  rw [Real.sq_sqrt (norm_nonneg _), ← smul_add,
    show (A† ∘L A) + (A ∘L A†) = A.modulus ^ 2 + (A†).modulus ^ 2 by
      rw [sq, sq, mul_def, mul_def, modulus_comp_modulus, modulus_comp_modulus, adjoint_adjoint],
    norm_smul, Real.norm_of_nonneg (by norm_num)] at hsq
  exact hsq

/-- **Kittaneh's modulus-square lower bound on the numerical radius**:
`(1 / 4) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ ≤ A.numericalRadius ^ 2`. -/
theorem quarter_norm_modulus_sq_add_le_numericalRadius_sq (A : H →L[ℂ] H) :
    (1 / 4 : ℝ) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ ≤ A.numericalRadius ^ 2 := by
  set B : H →L[ℂ] H := (ℜ A : H →L[ℂ] H)
  set C : H →L[ℂ] H := (ℑ A : H →L[ℂ] H)
  have hB_sa : IsSelfAdjoint B := (ℜ A).2
  have hC_sa : IsSelfAdjoint C := (ℑ A).2
  have hcart : B + Complex.I • C = A := realPart_add_I_smul_imaginaryPart A
  have hcart_adj : B - Complex.I • C = A† := by
    calc B - Complex.I • C = star B + star (Complex.I • C) := by
          rw [hB_sa.star_eq, star_smul, hC_sa.star_eq, Complex.star_def, Complex.conj_I, neg_smul,
            sub_eq_add_neg]
      _ = star (B + Complex.I • C) := (star_add _ _).symm
      _ = A† := by rw [hcart, star_eq_adjoint]
  have hadd_mod : A.modulus ^ 2 + (A†).modulus ^ 2 = (2 : ℝ) • (B ^ 2 + C ^ 2) := by
    have h1 : A.modulus ^ 2 = (B - Complex.I • C) * (B + Complex.I • C) := by
      rw [sq, mul_def, modulus_comp_modulus, hcart, hcart_adj, ← mul_def]
    have h2 : (A†).modulus ^ 2 = (B + Complex.I • C) * (B - Complex.I • C) := by
      rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint, hcart, hcart_adj, ← mul_def]
    have hIC : (Complex.I • C) * (Complex.I • C) = -(C ^ 2) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, sq]
    rw [h1, h2, sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, hIC, ← sq,
      two_smul ℝ (B ^ 2 + C ^ 2)]
    simp only [sub_eq_add_neg, neg_neg]
    abel
  have hB_le : ‖B‖ ≤ A.numericalRadius := by
    rw [← hB_sa.numericalRadius_eq_opNorm, numericalRadius_le_iff A.numericalRadius_nonneg]
    intro x hx
    rw [inner_realPart_apply_self, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (by simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x)
  have hC_le : ‖C‖ ≤ A.numericalRadius := by
    rw [← hC_sa.numericalRadius_eq_opNorm, numericalRadius_le_iff A.numericalRadius_nonneg]
    intro x hx
    rw [inner_imaginaryPart_apply_self, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans
      (by simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x)
  have hB2_norm : ‖B ^ 2‖ = ‖B‖ ^ 2 := by
    rw [sq]; nth_rw 1 [← hB_sa.star_eq]; rw [CStarRing.norm_star_mul_self, sq]
  have hC2_norm : ‖C ^ 2‖ = ‖C‖ ^ 2 := by
    rw [sq]; nth_rw 1 [← hC_sa.star_eq]; rw [CStarRing.norm_star_mul_self, sq]
  have hB2_le : ‖B‖ ^ 2 ≤ A.numericalRadius ^ 2 := pow_le_pow_left₀ (norm_nonneg B) hB_le 2
  have hC2_le : ‖C‖ ^ 2 ≤ A.numericalRadius ^ 2 := pow_le_pow_left₀ (norm_nonneg C) hC_le 2
  rw [hadd_mod, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have htri : ‖B ^ 2 + C ^ 2‖ ≤ ‖B‖ ^ 2 + ‖C‖ ^ 2 :=
    (norm_add_le (B ^ 2) (C ^ 2)).trans_eq (by rw [hB2_norm, hC2_norm])
  linarith

/-- **Power square-root form of Kato's mixed Cauchy–Schwarz inequality**: for `v ∈ [0, 1]` and
all `x, y : H`, `‖⟪A x, y⟫_ℂ‖ ≤ √(re ⟪|A| ^ (2(1-v)) x, x⟫ * re ⟪|A†| ^ (2v) y, y⟫)`. -/
theorem norm_inner_le_sqrt_re_inner_rpow_modulus_mul (A : H →L[ℂ] H) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (x y : H) :
    ‖⟪A x, y⟫_ℂ‖ ≤
      √(RCLike.re ⟪(A.modulus ^ (2 * (1 - v))) x, x⟫_ℂ *
        RCLike.re ⟪((A†).modulus ^ (2 * v)) y, y⟫_ℂ) := by
  have h1v : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
  have hsq := A.norm_inner_sq_le_re_inner_rpow_modulus_mul h1v x y
  rw [show 1 - (1 - v) = v by ring] at hsq
  exact Real.le_sqrt_of_sq_le hsq

end Preliminaries

end Papers.arxiv_2011_08443
