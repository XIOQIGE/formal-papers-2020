module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Bhunia, Kais Feki, Kallol Paul,
   "Numerical radius inequalities for products and sums of semi-Hilbertian space operators",
   arXiv:2012.12034v1, https://arxiv.org/abs/2012.12034. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.InnerProductSpace.Modulus

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Classical Hilbert-space inner product and power-sum operator inequalities

This module proves the classical complex Hilbert-space inequalities used in Section 3 of
`arXiv:2012.12034` (*Numerical radius inequalities for products and sums of semi-Hilbertian space
operators*, by Pintu Bhunia, Kais Feki, and Kallol Paul), stated on canonical
`PaperLib.Analysis.InnerProductSpace.NumericalRange` and
`TauCeti.Analysis.InnerProductSpace.Modulus` carriers:

- Buzano's inequality (`buzano_inner_le`),
- Dragomir's two-vector inequality (`dragomir_inner_sq_add_le`),
- Bohr's power-sum inequality (`bohr_sum_pow_le`),
- Kato's mixed Schwarz inequality (`kato_mixed_schwarz`),
- McCarthy's power inequality for positive operators (`mccarthy_pow_le`),
- Classical Hilbert-space sum-of-operators numerical radius bounds `\eqref{H1}`, `\eqref{H2}`,
  and `\eqref{H3}` (`classical_sum_pow_four_le`, `classical_sum_pow_two_le`,
  `classical_sum_pow_two_complex_le`).

## Main declarations

- `Papers.«arxiv-2012.12034».buzano_inner_le`: Buzano's inequality.
- `Papers.«arxiv-2012.12034».dragomir_inner_sq_add_le`: Dragomir's inequality.
- `Papers.«arxiv-2012.12034».bohr_sum_pow_le`: Bohr's inequality.
- `Papers.«arxiv-2012.12034».kato_mixed_schwarz`: Kato's mixed Schwarz inequality.
- `Papers.«arxiv-2012.12034».mccarthy_pow_le`: McCarthy's inequality.
- `Papers.«arxiv-2012.12034».classical_sum_pow_four_le`: classical bound `\eqref{H1}`.
- `Papers.«arxiv-2012.12034».classical_sum_pow_two_le`: classical bound `\eqref{H2}`.
- `Papers.«arxiv-2012.12034».classical_sum_pow_two_complex_le`: classical bound `\eqref{H3}`.
-/

@[expose] public section

namespace Papers.arxiv_2012_12034

open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexOrder
open Complex ContinuousLinearMap

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Buzano's inequality: for `x, y, e` in a complex inner product space with `‖e‖ = 1`,
`|\langle x, e \rangle \langle e, y \rangle| \le \frac{1}{2}(|\langle x, y \rangle| + \|x\|\|y\|)`.
-/
theorem buzano_inner_le {x y e : E} (he : ‖e‖ = 1) :
    ‖inner ℂ x e * inner ℂ e y‖ ≤ (1 / 2 : ℝ) * (‖inner ℂ x y‖ + ‖x‖ * ‖y‖) := by
  let r : E := x - ((2 : ℂ) * inner ℂ e x) • e
  have hr_norm : ‖r‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have he_inner : inner ℂ e e = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, he]; norm_num
    have hcalc : inner ℂ r r = inner ℂ x x := by
      simp only [r, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        he_inner, map_mul, mul_one]
      have hconj : starRingEnd ℂ (inner ℂ e x) = inner ℂ x e := inner_conj_symm x e
      have htwo : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := map_ofNat _ 2
      rw [htwo, hconj]
      ring
    exact congrArg Complex.re hcalc
  have hinner_ry : inner ℂ r y = inner ℂ x y - (2 : ℂ) * (inner ℂ x e * inner ℂ e y) := by
    simp only [r, inner_sub_left, inner_smul_left, map_mul]
    have hconj : starRingEnd ℂ (inner ℂ e x) = inner ℂ x e := inner_conj_symm x e
    have htwo : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := map_ofNat _ 2
    rw [htwo, hconj]
    ring
  have hcs : ‖inner ℂ r y‖ ≤ ‖x‖ * ‖y‖ := by
    rw [← hr_norm]
    exact norm_inner_le_norm r y
  rw [hinner_ry] at hcs
  have htri : ‖(2 : ℂ) * (inner ℂ x e * inner ℂ e y)‖ ≤
      ‖inner ℂ x y‖ + ‖inner ℂ x y - (2 : ℂ) * (inner ℂ x e * inner ℂ e y)‖ := by
    have heq : (2 : ℂ) * (inner ℂ x e * inner ℂ e y) =
        inner ℂ x y - (inner ℂ x y - (2 : ℂ) * (inner ℂ x e * inner ℂ e y)) := by ring
    conv_lhs => rw [heq]
    exact norm_sub_le _ _
  rw [norm_mul] at htri
  have htwo_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo_norm] at htri
  linarith

/-- Dragomir's two-vector inequality:
`|\langle x, y \rangle|^2 + |\langle x, z \rangle|^2 \le`
`\|x\|^2 (\max\{\|y\|^2, \|z\|^2\} + |\langle y, z \rangle|)`. -/
theorem dragomir_inner_sq_add_le (x y z : E) :
    ‖inner ℂ x y‖ ^ 2 + ‖inner ℂ x z‖ ^ 2 ≤
      ‖x‖ ^ 2 * (max (‖y‖ ^ 2) (‖z‖ ^ 2) + ‖inner ℂ y z‖) := by
  set S : ℝ := ‖inner ℂ x y‖ ^ 2 + ‖inner ℂ x z‖ ^ 2
  by_cases hS : S = 0
  · rw [hS]
    positivity
  have hS_pos : 0 < S := lt_of_le_of_ne (by positivity) (Ne.symm hS)
  let u : E := inner ℂ y x • y + inner ℂ z x • z
  have hxu : inner ℂ x u = (S : ℂ) := by
    have hy : inner ℂ y x * inner ℂ x y = ((‖inner ℂ x y‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm x y, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.norm_conj]
    have hz : inner ℂ z x * inner ℂ x z = ((‖inner ℂ x z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm x z, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.norm_conj]
    simp only [u, inner_add_right, inner_smul_right, hy, hz, S, Complex.ofReal_add]
  have hu_norm_sq : ‖u‖ ^ 2 ≤ S * (max (‖y‖ ^ 2) (‖z‖ ^ 2) + ‖inner ℂ y z‖) := by
    have hexp : ‖u‖ ^ 2 = (inner ℂ u u).re := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    have hinner_uu : inner ℂ u u =
        (‖inner ℂ x y‖ ^ 2 : ℂ) * (‖y‖ ^ 2 : ℂ) +
        (‖inner ℂ x z‖ ^ 2 : ℂ) * (‖z‖ ^ 2 : ℂ) +
        (2 : ℂ) * (((inner ℂ y x * inner ℂ x z) * inner ℂ z y).re : ℂ) := by
      have hy_self : inner ℂ y y = (‖y‖ ^ 2 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hz_self : inner ℂ z z = (‖z‖ ^ 2 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hy_norm : starRingEnd ℂ (inner ℂ y x) * inner ℂ y x = (‖inner ℂ x y‖ ^ 2 : ℂ) := by
        rw [inner_conj_symm x y, ← inner_conj_symm y x, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hz_norm : starRingEnd ℂ (inner ℂ z x) * inner ℂ z x = (‖inner ℂ x z‖ ^ 2 : ℂ) := by
        rw [inner_conj_symm x z, ← inner_conj_symm z x, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hcross : starRingEnd ℂ (inner ℂ y x) * (inner ℂ z x * inner ℂ y z) +
          starRingEnd ℂ (inner ℂ z x) * (inner ℂ y x * inner ℂ z y) =
          (2 : ℂ) * (((inner ℂ y x * inner ℂ x z) * inner ℂ z y).re : ℂ) := by
        set w : ℂ := starRingEnd ℂ (inner ℂ y x) * (inner ℂ z x * inner ℂ y z)
        have hw_conj : starRingEnd ℂ w =
            starRingEnd ℂ (inner ℂ z x) * (inner ℂ y x * inner ℂ z y) := by
          simp only [w, map_mul, inner_conj_symm]
          ring
        have hw_re : w.re = ((inner ℂ y x * inner ℂ x z) * inner ℂ z y).re := by
          have hconj_eq : starRingEnd ℂ w = (inner ℂ y x * inner ℂ x z) * inner ℂ z y := by
            simp only [w, map_mul, inner_conj_symm]
            ring
          rw [← Complex.conj_re w, hconj_eq]
        rw [← hw_conj, Complex.add_conj, hw_re]
        push_cast
        ring
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hy_self, hz_self]
      calc inner ℂ y x * (starRingEnd ℂ (inner ℂ y x) * (‖y‖ ^ 2 : ℂ) +
              starRingEnd ℂ (inner ℂ z x) * inner ℂ z y) +
            inner ℂ z x * (starRingEnd ℂ (inner ℂ y x) * inner ℂ y z +
              starRingEnd ℂ (inner ℂ z x) * (‖z‖ ^ 2 : ℂ))
          = (starRingEnd ℂ (inner ℂ y x) * inner ℂ y x) * (‖y‖ ^ 2 : ℂ) +
              (starRingEnd ℂ (inner ℂ z x) * inner ℂ z x) * (‖z‖ ^ 2 : ℂ) +
              (starRingEnd ℂ (inner ℂ y x) * (inner ℂ z x * inner ℂ y z) +
                starRingEnd ℂ (inner ℂ z x) * (inner ℂ y x * inner ℂ z y)) := by ring
        _ = (‖inner ℂ x y‖ ^ 2 : ℂ) * (‖y‖ ^ 2 : ℂ) +
              (‖inner ℂ x z‖ ^ 2 : ℂ) * (‖z‖ ^ 2 : ℂ) +
              (2 : ℂ) * (((inner ℂ y x * inner ℂ x z) * inner ℂ z y).re : ℂ) := by
            rw [hy_norm, hz_norm, hcross]
    rw [hexp, hinner_uu]
    have hre_eq : ((‖inner ℂ x y‖ ^ 2 : ℂ) * (‖y‖ ^ 2 : ℂ) +
        (‖inner ℂ x z‖ ^ 2 : ℂ) * (‖z‖ ^ 2 : ℂ) +
        (2 : ℂ) * (((inner ℂ y x * inner ℂ x z) * inner ℂ z y).re : ℂ)).re =
        ‖inner ℂ x y‖ ^ 2 * ‖y‖ ^ 2 + ‖inner ℂ x z‖ ^ 2 * ‖z‖ ^ 2 +
        2 * ((inner ℂ y x * inner ℂ x z) * inner ℂ z y).re := by
      norm_cast
    rw [hre_eq]
    have hcross_le : 2 * ((inner ℂ y x * inner ℂ x z) * inner ℂ z y).re ≤
        S * ‖inner ℂ y z‖ := by
      have h1 : ((inner ℂ y x * inner ℂ x z) * inner ℂ z y).re ≤
          ‖(inner ℂ y x * inner ℂ x z) * inner ℂ z y‖ := Complex.re_le_norm _
      have h2 : ‖(inner ℂ y x * inner ℂ x z) * inner ℂ z y‖ =
          ‖inner ℂ x y‖ * ‖inner ℂ x z‖ * ‖inner ℂ y z‖ := by
        simp only [norm_mul, ← inner_conj_symm x y, ← inner_conj_symm x z,
          ← inner_conj_symm y z, RCLike.norm_conj]
      have h3 : 2 * (‖inner ℂ x y‖ * ‖inner ℂ x z‖) ≤ S := by
        have : 0 ≤ (‖inner ℂ x y‖ - ‖inner ℂ x z‖) ^ 2 := sq_nonneg _
        dsimp [S]
        linarith
      calc 2 * ((inner ℂ y x * inner ℂ x z) * inner ℂ z y).re
          ≤ 2 * (‖inner ℂ x y‖ * ‖inner ℂ x z‖ * ‖inner ℂ y z‖) := by linarith
        _ = (2 * (‖inner ℂ x y‖ * ‖inner ℂ x z‖)) * ‖inner ℂ y z‖ := by ring
        _ ≤ S * ‖inner ℂ y z‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have hdiag_le : ‖inner ℂ x y‖ ^ 2 * ‖y‖ ^ 2 + ‖inner ℂ x z‖ ^ 2 * ‖z‖ ^ 2 ≤
        S * max (‖y‖ ^ 2) (‖z‖ ^ 2) := by
      dsimp [S]
      have hy_m : ‖y‖ ^ 2 ≤ max (‖y‖ ^ 2) (‖z‖ ^ 2) := le_max_left _ _
      have hz_m : ‖z‖ ^ 2 ≤ max (‖y‖ ^ 2) (‖z‖ ^ 2) := le_max_right _ _
      nlinarith [sq_nonneg ‖inner ℂ x y‖, sq_nonneg ‖inner ℂ x z‖]
    linarith
  have hS_sq : S ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) x u
    rw [hxu, Complex.norm_real, Real.norm_of_nonneg hS_pos.le] at hcs
    nlinarith [norm_nonneg x, norm_nonneg u]
  have hmul : S * S ≤ S * (‖x‖ ^ 2 * (max (‖y‖ ^ 2) (‖z‖ ^ 2) + ‖inner ℂ y z‖)) := by
    calc S * S = S ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := hS_sq
      _ ≤ ‖x‖ ^ 2 * (S * (max (‖y‖ ^ 2) (‖z‖ ^ 2) + ‖inner ℂ y z‖)) :=
          mul_le_mul_of_nonneg_left hu_norm_sq (sq_nonneg _)
      _ = S * (‖x‖ ^ 2 * (max (‖y‖ ^ 2) (‖z‖ ^ 2) + ‖inner ℂ y z‖)) := by ring
  exact le_of_mul_le_mul_left hmul hS_pos

/-- Bohr's power-sum inequality: for nonnegative reals $a_i$ ($i \in s$) and $m \ge 1$,
$\left(\sum_{i \in s} a_i\right)^m \le (\#s)^{m-1} \sum_{i \in s} a_i^m$. -/
theorem bohr_sum_pow_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ s, a i) ^ m ≤ (s.card : ℝ) ^ (m - 1) * ∑ i ∈ s, a i ^ m := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hm)]
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hjen := Real.pow_arith_mean_le_arith_mean_pow s (fun _ ↦ (s.card : ℝ)⁻¹) a
    (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
    ha m
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, inv_pow] at hjen
  have hmul : (s.card : ℝ) ^ m * (((s.card : ℝ) ^ m)⁻¹ * (∑ i ∈ s, a i) ^ m) ≤
      (s.card : ℝ) ^ m * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, a i ^ m) :=
    mul_le_mul_of_nonneg_left hjen (by positivity)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  have hpow_eq : (s.card : ℝ) ^ m * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hm))
    simp [pow_succ, mul_assoc, mul_inv_cancel₀ hcard.ne']
  linarith [show (s.card : ℝ) ^ m * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, a i ^ m) =
    (s.card : ℝ) ^ (m - 1) * ∑ i ∈ s, a i ^ m by rw [← mul_assoc, hpow_eq]]

end InnerProduct

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma pow_adjoint_of_adjoint {A : E →L[ℂ] E} (hA : A† = A) (k : ℕ) :
    (A ^ k)† = A ^ k := by
  induction k with
  | zero => simp [adjoint_one]
  | succ k ih =>
    conv_lhs => rw [pow_succ]
    rw [mul_def, adjoint_comp, ih, hA, ← mul_def, ← pow_succ']

omit [CompleteSpace E] in
private lemma norm_inner_apply_self_le_opNorm (T : E →L[ℂ] E) (x : E) :
    ‖inner ℂ (T x) x‖ ≤ ‖T‖ * ‖x‖ ^ 2 := by
  calc ‖inner ℂ (T x) x‖
      ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm (T x) x
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

omit [CompleteSpace E] in
private lemma norm_inner_apply_self_le_nr (T : E →L[ℂ] E) (x : E) :
    ‖inner ℂ (T x) x‖ ≤ T.numericalRadius * ‖x‖ ^ 2 := by
  rw [norm_inner_symm]
  exact T.norm_inner_apply_self_le_numericalRadius x

/-- Kato's mixed Schwarz inequality:
`|\langle T x, x \rangle|^2 \le \langle |T| x, x \rangle \langle |T^\dagger| x, x \rangle`. -/
theorem kato_mixed_schwarz (T : E →L[ℂ] E) (x : E) :
    ‖inner ℂ (T x) x‖ ^ 2 ≤
      (inner ℂ (T.modulus x) x).re * (inner ℂ ((T†).modulus x) x).re := by
  let U : E →L[ℂ] E := T.factorThru T.modulus
  let M : E →L[ℂ] E := CFC.sqrt T.modulus
  have hM_nonneg : 0 ≤ M := CFC.sqrt_nonneg T.modulus
  have hM_pos : M.IsPositive := nonneg_iff_isPositive.mp hM_nonneg
  have hM_adj : M† = M := hM_pos.isSelfAdjoint.adjoint_eq
  have hM_sq : M ∘L M = T.modulus :=
    CFC.sqrt_mul_sqrt_self T.modulus T.modulus_nonneg
  have hU_factor : U ∘L T.modulus = T :=
    T.factorThru_comp ⟨1, fun y ↦ by rw [one_mul, T.norm_modulus_apply]⟩
  have hU_adj_comp : U† ∘L T = T.modulus :=
    T.adjoint_factorThru_comp fun y ↦ (T.norm_modulus_apply y).symm
  have hT_adj_factor : T.modulus ∘L U† = T† := by
    have h := congrArg ContinuousLinearMap.adjoint hU_factor
    rwa [adjoint_comp, T.adjoint_modulus] at h
  have hconj_mod : U ∘L T.modulus ∘L U† = (T†).modulus := by
    refine eq_modulus_iff.2 ⟨T.isPositive_modulus.conj_adjoint U, ?_⟩
    calc (U ∘L T.modulus ∘L U†) ∘L (U ∘L T.modulus ∘L U†)
        = ((U ∘L T.modulus) ∘L U†) ∘L ((U ∘L T.modulus) ∘L U†) := by
            simp only [comp_assoc]
      _ = (T ∘L U†) ∘L (T ∘L U†) := by rw [hU_factor]
      _ = T ∘L (U† ∘L T) ∘L U† := by simp only [comp_assoc]
      _ = T ∘L T.modulus ∘L U† := by rw [hU_adj_comp]
      _ = T ∘L T† := by simp only [hT_adj_factor]
      _ = (T†)† ∘L T† := by rw [adjoint_adjoint]
  have hinner_eq : inner ℂ (T x) x = inner ℂ (M x) (M ((U†) x)) := by
    have hT_eq : T x = U (M (M x)) := by
      rw [← hU_factor, comp_apply, ← hM_sq, comp_apply]
    rw [hT_eq, ← adjoint_inner_right U, ← adjoint_inner_right M, hM_adj]
  have hcs : ‖inner ℂ (T x) x‖ ^ 2 ≤ ‖M x‖ ^ 2 * ‖M ((U†) x)‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (M x) (M ((U†) x))
    calc ‖inner ℂ (T x) x‖ ^ 2
        = ‖inner ℂ (M x) (M ((U†) x))‖ ^ 2 := by rw [hinner_eq]
      _ ≤ (‖M x‖ * ‖M ((U†) x)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ‖M x‖ ^ 2 * ‖M ((U†) x)‖ ^ 2 := mul_pow _ _ _
  have hMx_sq : ‖M x‖ ^ 2 = (inner ℂ (T.modulus x) x).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right M, hM_adj, ← hM_sq, comp_apply,
      ← inner_conj_symm]
    simp only [RCLike.re_to_complex, Complex.conj_re]
  have hMUx_sq : ‖M ((U†) x)‖ ^ 2 = (inner ℂ ((T†).modulus x) x).re := by
    have h1 : inner ℂ (M ((U†) x)) (M ((U†) x)) =
        starRingEnd ℂ (inner ℂ (((T†).modulus) x) x) := by
      calc inner ℂ (M ((U†) x)) (M ((U†) x))
          = inner ℂ ((U†) x) ((M†) (M ((U†) x))) := (adjoint_inner_right M _ _).symm
        _ = inner ℂ ((U†) x) ((M ∘L M) ((U†) x)) := by rw [hM_adj, comp_apply]
        _ = inner ℂ ((U†) x) (T.modulus ((U†) x)) := by rw [hM_sq]
        _ = inner ℂ x (U (T.modulus ((U†) x))) :=
              adjoint_inner_left U (T.modulus ((U†) x)) x
        _ = inner ℂ x ((U ∘L T.modulus ∘L U†) x) := by simp only [comp_apply]
        _ = inner ℂ x (((T†).modulus) x) := by rw [hconj_mod]
        _ = starRingEnd ℂ (inner ℂ (((T†).modulus) x) x) := (inner_conj_symm _ _).symm
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1]
    simp only [RCLike.re_to_complex, Complex.conj_re]
  rwa [hMx_sq, hMUx_sq] at hcs

/-- McCarthy's inequality: for a positive operator $P \ge 0$, unit vector $\|x\| = 1$, and
$m \ge 1$, $\langle P x, x \rangle^m \le \langle P^m x, x \rangle$. -/
theorem mccarthy_pow_le {P : E →L[ℂ] E} (hP : P.IsPositive) {x : E} (hx : ‖x‖ = 1)
    {m : ℕ} (_hm : 1 ≤ m) :
    (inner ℂ (P x) x).re ^ m ≤ (inner ℂ ((P ^ m) x) x).re := by
  let M : E →L[ℂ] E := CFC.sqrt P
  have hM_pos : M.IsPositive := nonneg_iff_isPositive.mp (CFC.sqrt_nonneg P)
  have hM_adj : M† = M := hM_pos.isSelfAdjoint.adjoint_eq
  have hM_sq : M ^ 2 = P := by
    rw [sq, mul_def]
    exact CFC.sqrt_mul_sqrt_self P (nonneg_iff_isPositive.mpr hP)
  let c : ℕ → ℝ := fun k ↦ ‖(M ^ k) x‖ ^ 2
  have hc_eq (k : ℕ) : (inner ℂ ((P ^ k) x) x).re = c k := by
    have hPk : P ^ k = (M ^ k)† ∘L (M ^ k) := by
      rw [pow_adjoint_of_adjoint hM_adj k, ← mul_def, ← pow_add, ← two_mul, pow_mul, hM_sq]
    rw [hPk, comp_apply, adjoint_inner_left, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hc0 : c 0 = 1 := by simp [c, hx]
  have hlogconv (k : ℕ) : c (k + 1) ^ 2 ≤ c k * c (k + 2) := by
    have hinner : c (k + 1) = (inner ℂ ((M ^ (k + 2)) x) ((M ^ k) x)).re := by
      have hstep : M ^ (k + 2) = M ∘L (M ^ (k + 1)) := by
        rw [pow_succ', mul_def]
      have hstep2 : M ^ (k + 1) = M† ∘L (M ^ k) := by
        rw [hM_adj, pow_succ', mul_def]
      calc c (k + 1)
          = (inner ℂ ((M ^ (k + 1)) x) ((M ^ (k + 1)) x)).re :=
              (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        _ = (inner ℂ ((M ^ (k + 1)) x) ((M† ∘L (M ^ k)) x)).re := by rw [← hstep2]
        _ = (inner ℂ ((M ∘L (M ^ (k + 1))) x) ((M ^ k) x)).re := by
              rw [comp_apply, adjoint_inner_right, comp_apply]
        _ = (inner ℂ ((M ^ (k + 2)) x) ((M ^ k) x)).re := by rw [← hstep]
    have hc_nonneg : 0 ≤ (inner ℂ ((M ^ (k + 2)) x) ((M ^ k) x)).re := by
      rw [← hinner]
      exact sq_nonneg _
    have hre_sq : c (k + 1) ^ 2 ≤ ‖inner ℂ ((M ^ (k + 2)) x) ((M ^ k) x)‖ ^ 2 := by
      rw [hinner]
      exact (sq_le_sq₀ hc_nonneg (norm_nonneg _)).mpr (Complex.re_le_norm _)
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ((M ^ (k + 2)) x) ((M ^ k) x)
    have hcs_sq : ‖inner ℂ ((M ^ (k + 2)) x) ((M ^ k) x)‖ ^ 2 ≤ c (k + 2) * c k := by
      calc ‖inner ℂ ((M ^ (k + 2)) x) ((M ^ k) x)‖ ^ 2
          ≤ (‖(M ^ (k + 2)) x‖ * ‖(M ^ k) x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
        _ = c (k + 2) * c k := by dsimp [c]; ring
    linarith [show c (k + 2) * c k = c k * c (k + 2) by ring]
  have hstep_mul (k : ℕ) : c 1 * c k ≤ c (k + 1) := by
    induction k with
    | zero => simp [hc0]
    | succ k ih =>
      by_cases hck : c k = 0
      · have hck1 : c (k + 1) = 0 := by
          have h := hlogconv k
          rw [hck, zero_mul] at h
          nlinarith [sq_nonneg (c (k + 1))]
        rw [hck1, mul_zero]
        exact sq_nonneg _
      · have hck_pos : 0 < c k := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hck)
        have h1 : c k * (c 1 * c (k + 1)) ≤ c k * c (k + 2) := by
          calc c k * (c 1 * c (k + 1))
              = (c 1 * c k) * c (k + 1) := by ring
            _ ≤ c (k + 1) * c (k + 1) := mul_le_mul_of_nonneg_right ih (sq_nonneg _)
            _ = c (k + 1) ^ 2 := by ring
            _ ≤ c k * c (k + 2) := hlogconv k
        exact le_of_mul_le_mul_left h1 hck_pos
  have hpow_le : ∀ k : ℕ, c 1 ^ k ≤ c k := by
    intro k
    induction k with
    | zero => simp [hc0]
    | succ k ih =>
      calc c 1 ^ (k + 1)
          = c 1 * c 1 ^ k := pow_succ' _ _
        _ ≤ c 1 * c k := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ ≤ c (k + 1) := hstep_mul k
  have h1 := hc_eq 1
  rw [pow_one] at h1
  rw [h1, hc_eq m]
  exact hpow_le m

private lemma isPositive_pow {P : E →L[ℂ] E} (hP : P.IsPositive) {n : ℕ} (hn : 1 ≤ n) :
    (P ^ n).IsPositive := by
  have hadj : IsSelfAdjoint (P ^ n) := pow_adjoint_of_adjoint hP.isSelfAdjoint.adjoint_eq n
  rw [isPositive_iff_complex]
  intro y
  have hconj : starRingEnd ℂ (inner ℂ ((P ^ n) y) y) = inner ℂ ((P ^ n) y) y := by
    rw [inner_conj_symm, ← adjoint_inner_left, hadj.adjoint_eq]
  refine ⟨Complex.conj_eq_iff_re.mp hconj, ?_⟩
  by_cases hy0 : y = 0
  · simp [hy0]
  let u : E := (‖y‖⁻¹ : ℂ) • y
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  have hm : 0 ≤ (inner ℂ ((P ^ n) u) u).re :=
    (pow_nonneg (hP.re_inner_nonneg_left u) n).trans (mccarthy_pow_le hP hu hn)
  have hsc : (inner ℂ ((P ^ n) y) y).re = ‖y‖ ^ 2 * (inner ℂ ((P ^ n) u) u).re := by
    have hy_eq : y = (‖y‖ : ℂ) • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr hy0)), one_smul]
    calc (inner ℂ ((P ^ n) y) y).re
        = (inner ℂ ((P ^ n) ((‖y‖ : ℂ) • u)) ((‖y‖ : ℂ) • u)).re := by
            conv_lhs => rw [hy_eq]
      _ = ((‖y‖ : ℂ) * ((‖y‖ : ℂ) * inner ℂ ((P ^ n) u) u)).re := by
            simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      _ = ‖y‖ ^ 2 * (inner ℂ ((P ^ n) u) u).re := by
            rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
  rw [RCLike.re_to_complex, hsc]
  exact mul_nonneg (sq_nonneg _) hm

private lemma norm_inner_pow_two_mul_le_modulus_re_mul (T : E →L[ℂ] E) {x : E} (hx : ‖x‖ = 1)
    (m : ℕ) (hm : 1 ≤ m) :
    ‖inner ℂ (T x) x‖ ^ (2 * m) ≤
      (inner ℂ ((T.modulus ^ m) x) x).re * (inner ℂ (((T†).modulus ^ m) x) x).re := by
  have hkato := kato_mixed_schwarz T x
  have hpos1 : (inner ℂ (T.modulus x) x).re ≥ 0 := T.isPositive_modulus.re_inner_nonneg_left x
  have hpos2 : (inner ℂ ((T†).modulus x) x).re ≥ 0 := (T†).isPositive_modulus.re_inner_nonneg_left x
  have hmcc1 := mccarthy_pow_le T.isPositive_modulus hx hm
  have hmcc2 := mccarthy_pow_le (T†).isPositive_modulus hx hm
  have hpos1_m : (inner ℂ ((T.modulus ^ m) x) x).re ≥ 0 := (pow_nonneg hpos1 _).trans hmcc1
  calc ‖inner ℂ (T x) x‖ ^ (2 * m)
      = (‖inner ℂ (T x) x‖ ^ 2) ^ m := by rw [← pow_mul]
    _ ≤ ((inner ℂ (T.modulus x) x).re * (inner ℂ ((T†).modulus x) x).re) ^ m :=
        pow_le_pow_left₀ (sq_nonneg _) hkato _
    _ = (inner ℂ (T.modulus x) x).re ^ m * (inner ℂ ((T†).modulus x) x).re ^ m := mul_pow _ _ _
    _ ≤ (inner ℂ ((T.modulus ^ m) x) x).re * (inner ℂ (((T†).modulus ^ m) x) x).re :=
        mul_le_mul hmcc1 hmcc2 (pow_nonneg hpos2 _) hpos1_m

/-- Classical Hilbert-space sum inequality `\eqref{H1}` used in Theorem 3.10 (`\label{theo1}`). -/
theorem classical_sum_pow_four_le {ι : Type*} (s : Finset ι) (S : ι → (E →L[ℂ] E))
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ s, S i).numericalRadius ^ (4 * n) ≤
      ((s.card : ℝ) ^ (4 * n - 1) / 4) *
        ‖∑ i ∈ s, ((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n))‖ +
      ((s.card : ℝ) ^ (4 * n - 1) / 2) *
        ∑ i ∈ s, (((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))).numericalRadius := by
  set R : ℝ := ((s.card : ℝ) ^ (4 * n - 1) / 4) *
      ‖∑ i ∈ s, ((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n))‖ +
    ((s.card : ℝ) ^ (4 * n - 1) / 2) *
      ∑ i ∈ s, (((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))).numericalRadius
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg
      (mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num)) (norm_nonneg _))
      (mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num))
        (Finset.sum_nonneg fun i _ ↦ numericalRadius_nonneg _))
  have hbase : (∑ i ∈ s, S i).numericalRadius ≤ R ^ (4 * (n : ℝ))⁻¹ := by
    rw [numericalRadius_le_iff (by positivity)]
    intro x hx
    rw [norm_inner_symm, Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hR (by positivity)]
    have hcast : ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (4 * (n : ℝ)) =
        ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (4 * n) := by
      have : (4 * (n : ℝ)) = ((4 * n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hcast]
    have htri : ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ≤ ∑ i ∈ s, ‖inner ℂ (S i x) x‖ := by
      simp only [sum_apply, sum_inner]
      exact norm_sum_le _ _
    have h1 : ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (4 * n) ≤
        (s.card : ℝ) ^ (4 * n - 1) * ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (4 * n) := by
      calc ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (4 * n)
          ≤ (∑ i ∈ s, ‖inner ℂ (S i x) x‖) ^ (4 * n) :=
              pow_le_pow_left₀ (norm_nonneg _) htri _
        _ ≤ (s.card : ℝ) ^ (4 * n - 1) * ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (4 * n) :=
              bohr_sum_pow_le s _ (fun _ _ ↦ norm_nonneg _) (by omega)
    have hterm (i : ι) : ‖inner ℂ (S i x) x‖ ^ (4 * n) ≤
        (1 / 4 : ℝ) * (inner ℂ (((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n)) x) x).re +
        (1 / 2 : ℝ) *
          (((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))).numericalRadius := by
      have hpos2 : (inner ℂ (((S i)†).modulus x) x).re ≥ 0 :=
        ((S i)†).isPositive_modulus.re_inner_nonneg_left x
      have hmcc2 := mccarthy_pow_le ((S i)†).isPositive_modulus hx (m := 2 * n) (by omega)
      have hpos2_2n : (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x).re ≥ 0 :=
        (pow_nonneg hpos2 _).trans hmcc2
      have hstep_kato : ‖inner ℂ (S i x) x‖ ^ (4 * n) ≤
          (inner ℂ (((S i).modulus ^ (2 * n)) x) x).re *
          (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x).re := by
        have h := norm_inner_pow_two_mul_le_modulus_re_mul (S i) hx (2 * n) (by omega)
        rwa [show 2 * (2 * n) = 4 * n by omega] at h
      let u : E := ((S i).modulus ^ (2 * n)) x
      let w : E := (((S i)†).modulus ^ (2 * n)) x
      have hself_u : (inner ℂ u x).re = (inner ℂ (((S i).modulus ^ (2 * n)) x) x).re := rfl
      have hself_w : (inner ℂ x w).re = (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x).re := by
        dsimp [w]
        rw [← inner_conj_symm]
        simp only [Complex.conj_re]
      have hprod_re : (inner ℂ (((S i).modulus ^ (2 * n)) x) x).re *
          (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x).re ≤
          ‖inner ℂ u x * inner ℂ x w‖ := by
        rw [← hself_u, ← hself_w]
        have hre1 : (inner ℂ u x).re ≤ ‖inner ℂ u x‖ := Complex.re_le_norm _
        have hre2 : (inner ℂ x w).re ≤ ‖inner ℂ x w‖ := Complex.re_le_norm _
        have hxw_nonneg : 0 ≤ (inner ℂ x w).re := hself_w ▸ hpos2_2n
        calc (inner ℂ u x).re * (inner ℂ x w).re
            ≤ ‖inner ℂ u x‖ * ‖inner ℂ x w‖ := mul_le_mul hre1 hre2 hxw_nonneg (norm_nonneg _)
          _ = ‖inner ℂ u x * inner ℂ x w‖ := (norm_mul _ _).symm
      have hbuz := buzano_inner_le (x := u) (y := w) hx
      have hnorm_uw : ‖u‖ * ‖w‖ ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
        nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
      have hu_sq : ‖u‖ ^ 2 = (inner ℂ (((S i).modulus ^ (4 * n)) x) x).re := by
        have hadj := pow_adjoint_of_adjoint (S i).adjoint_modulus (2 * n)
        have h4n : (S i).modulus ^ (4 * n) =
            ((S i).modulus ^ (2 * n))† ∘L ((S i).modulus ^ (2 * n)) := by
          rw [hadj, ← mul_def, ← pow_add]; congr 1; omega
        rw [h4n, comp_apply, adjoint_inner_left, ← RCLike.re_to_complex,
          inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hw_sq : ‖w‖ ^ 2 = (inner ℂ ((((S i)†).modulus ^ (4 * n)) x) x).re := by
        have hadj := pow_adjoint_of_adjoint ((S i)†).adjoint_modulus (2 * n)
        have h4n : ((S i)†).modulus ^ (4 * n) =
            (((S i)†).modulus ^ (2 * n))† ∘L (((S i)†).modulus ^ (2 * n)) := by
          rw [hadj, ← mul_def, ← pow_add]; congr 1; omega
        rw [h4n, comp_apply, adjoint_inner_left, ← RCLike.re_to_complex,
          inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hinner_uw : ‖inner ℂ u w‖ ≤
          (((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))).numericalRadius := by
        have hadj := pow_adjoint_of_adjoint (S i).adjoint_modulus (2 * n)
        have heq : inner ℂ u w =
            inner ℂ x ((((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))) x) := by
          dsimp [u, w]
          rw [← adjoint_inner_right ((S i).modulus ^ (2 * n)), hadj, ← comp_apply]
        rw [heq, norm_inner_symm]
        have h := norm_inner_apply_self_le_nr
          (((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))) x
        rw [hx] at h
        simpa using h
      have hsum_re : (inner ℂ (((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n)) x) x).re =
          (inner ℂ (((S i).modulus ^ (4 * n)) x) x).re +
          (inner ℂ ((((S i)†).modulus ^ (4 * n)) x) x).re := by
        simp [add_apply, inner_add_left]
      linarith
    have hsum_terms : ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (4 * n) ≤
        (1 / 4 : ℝ) * ‖∑ i ∈ s, ((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n))‖ +
        (1 / 2 : ℝ) * ∑ i ∈ s,
          (((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))).numericalRadius := by
      calc ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (4 * n)
          ≤ ∑ i ∈ s, ((1 / 4 : ℝ) *
              (inner ℂ (((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n)) x) x).re +
              (1 / 2 : ℝ) *
                (((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))).numericalRadius) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (1 / 4 : ℝ) * (inner ℂ ((∑ i ∈ s, ((S i).modulus ^ (4 * n) +
              ((S i)†).modulus ^ (4 * n))) x) x).re +
            (1 / 2 : ℝ) * ∑ i ∈ s,
              (((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))).numericalRadius := by
            have hre1 : (∑ i ∈ s, (inner ℂ (((S i).modulus ^ (4 * n)) x) x).re) =
                (inner ℂ ((∑ i ∈ s, (S i).modulus ^ (4 * n)) x) x).re := by
              simp only [sum_apply, sum_inner]
              exact (map_sum Complex.reAddGroupHom _ s).symm
            have hre2 : (∑ i ∈ s, (inner ℂ ((((S i)†).modulus ^ (4 * n)) x) x).re) =
                (inner ℂ ((∑ i ∈ s, ((S i)†).modulus ^ (4 * n)) x) x).re := by
              simp only [sum_apply, sum_inner]
              exact (map_sum Complex.reAddGroupHom _ s).symm
            simp only [add_apply, inner_add_left, Complex.add_re, mul_add,
              Finset.sum_add_distrib, ← hre1, ← hre2, Finset.mul_sum]
        _ ≤ (1 / 4 : ℝ) * ‖∑ i ∈ s, ((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n))‖ +
            (1 / 2 : ℝ) * ∑ i ∈ s,
              (((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))).numericalRadius := by
            have hnorm_re : (inner ℂ ((∑ i ∈ s, ((S i).modulus ^ (4 * n) +
                ((S i)†).modulus ^ (4 * n))) x) x).re ≤
                ‖∑ i ∈ s, ((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n))‖ := by
              calc (inner ℂ ((∑ i ∈ s, ((S i).modulus ^ (4 * n) +
                    ((S i)†).modulus ^ (4 * n))) x) x).re
                  ≤ ‖inner ℂ ((∑ i ∈ s, ((S i).modulus ^ (4 * n) +
                      ((S i)†).modulus ^ (4 * n))) x) x‖ := Complex.re_le_norm _
                _ ≤ ‖∑ i ∈ s, ((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n))‖ * ‖x‖ ^ 2 :=
                    norm_inner_apply_self_le_opNorm _ x
                _ = ‖∑ i ∈ s, ((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n))‖ := by
                    rw [hx]; ring
            gcongr
    calc ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (4 * n)
        ≤ (s.card : ℝ) ^ (4 * n - 1) * ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (4 * n) := h1
      _ ≤ (s.card : ℝ) ^ (4 * n - 1) *
            ((1 / 4 : ℝ) * ‖∑ i ∈ s, ((S i).modulus ^ (4 * n) + ((S i)†).modulus ^ (4 * n))‖ +
            (1 / 2 : ℝ) * ∑ i ∈ s,
              (((S i).modulus ^ (2 * n)) ∘L (((S i)†).modulus ^ (2 * n))).numericalRadius) :=
          mul_le_mul_of_nonneg_left hsum_terms (by positivity)
      _ = R := by dsimp [R]; ring
  calc (∑ i ∈ s, S i).numericalRadius ^ (4 * n)
      ≤ (R ^ (4 * (n : ℝ))⁻¹) ^ (4 * n) := pow_le_pow_left₀ (numericalRadius_nonneg _) hbase _
    _ = R := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR]
        have hexp : (4 * (n : ℝ))⁻¹ * ((4 * n : ℕ) : ℝ) = 1 := by
          push_cast; field_simp
        rw [hexp, Real.rpow_one]

/-- Classical Hilbert-space sum inequality `\eqref{H2}` used in Theorem 3.12 (`\label{theo2}`). -/
theorem classical_sum_pow_two_le {ι : Type*} (s : Finset ι) (S : ι → (E →L[ℂ] E))
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ s, S i).numericalRadius ^ (2 * n) ≤
      ((s.card : ℝ) ^ (2 * n - 1) / 2) *
        ‖∑ i ∈ s, ((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n))‖ := by
  set R : ℝ := ((s.card : ℝ) ^ (2 * n - 1) / 2) *
      ‖∑ i ∈ s, ((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n))‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hbase : (∑ i ∈ s, S i).numericalRadius ≤ R ^ (2 * (n : ℝ))⁻¹ := by
    rw [numericalRadius_le_iff (by positivity)]
    intro x hx
    rw [norm_inner_symm, Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hR (by positivity)]
    have hcast : ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (2 * (n : ℝ)) =
        ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (2 * n) := by
      have : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hcast]
    have htri : ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ≤ ∑ i ∈ s, ‖inner ℂ (S i x) x‖ := by
      simp only [sum_apply, sum_inner]
      exact norm_sum_le _ _
    have h1 : ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (2 * n) ≤
        (s.card : ℝ) ^ (2 * n - 1) * ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (2 * n) := by
      calc ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (2 * n)
          ≤ (∑ i ∈ s, ‖inner ℂ (S i x) x‖) ^ (2 * n) :=
              pow_le_pow_left₀ (norm_nonneg _) htri _
        _ ≤ (s.card : ℝ) ^ (2 * n - 1) * ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (2 * n) :=
              bohr_sum_pow_le s _ (fun _ _ ↦ norm_nonneg _) (by omega)
    have hterm (i : ι) : ‖inner ℂ (S i x) x‖ ^ (2 * n) ≤
        (1 / 2 : ℝ) *
          (inner ℂ (((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n)) x) x).re := by
      have hstep := norm_inner_pow_two_mul_le_modulus_re_mul (S i) hx n hn
      have hamgm : (inner ℂ (((S i).modulus ^ n) x) x).re *
          (inner ℂ ((((S i)†).modulus ^ n) x) x).re ≤
          (1 / 2 : ℝ) * ((inner ℂ (((S i).modulus ^ n) x) x).re ^ 2 +
            (inner ℂ ((((S i)†).modulus ^ n) x) x).re ^ 2) := by
        nlinarith [sq_nonneg ((inner ℂ (((S i).modulus ^ n) x) x).re -
          (inner ℂ ((((S i)†).modulus ^ n) x) x).re)]
      have hsq1 : (inner ℂ (((S i).modulus ^ n) x) x).re ^ 2 ≤
          (inner ℂ (((S i).modulus ^ (2 * n)) x) x).re := by
        have h2 := mccarthy_pow_le (isPositive_pow (S i).isPositive_modulus hn) hx
          (m := 2) (by norm_num)
        rwa [← pow_mul, mul_comm n 2] at h2
      have hsq2 : (inner ℂ ((((S i)†).modulus ^ n) x) x).re ^ 2 ≤
          (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x).re := by
        have h2 := mccarthy_pow_le (isPositive_pow ((S i)†).isPositive_modulus hn) hx
          (m := 2) (by norm_num)
        rwa [← pow_mul, mul_comm n 2] at h2
      have hsum_re : (inner ℂ (((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n)) x) x).re =
          (inner ℂ (((S i).modulus ^ (2 * n)) x) x).re +
          (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x).re := by
        simp [add_apply, inner_add_left]
      linarith
    have hsum_terms : ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (2 * n) ≤
        (1 / 2 : ℝ) * ‖∑ i ∈ s, ((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n))‖ := by
      calc ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (2 * n)
          ≤ ∑ i ∈ s, (1 / 2 : ℝ) *
              (inner ℂ (((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n)) x) x).re :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (1 / 2 : ℝ) * (inner ℂ ((∑ i ∈ s, ((S i).modulus ^ (2 * n) +
              ((S i)†).modulus ^ (2 * n))) x) x).re := by
            simp [Finset.mul_sum, sum_apply, sum_inner]
        _ ≤ (1 / 2 : ℝ) * ‖∑ i ∈ s, ((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n))‖ := by
            have hnorm_re : (inner ℂ ((∑ i ∈ s, ((S i).modulus ^ (2 * n) +
                ((S i)†).modulus ^ (2 * n))) x) x).re ≤
                ‖∑ i ∈ s, ((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n))‖ := by
              calc (inner ℂ ((∑ i ∈ s, ((S i).modulus ^ (2 * n) +
                    ((S i)†).modulus ^ (2 * n))) x) x).re
                  ≤ ‖inner ℂ ((∑ i ∈ s, ((S i).modulus ^ (2 * n) +
                      ((S i)†).modulus ^ (2 * n))) x) x‖ := Complex.re_le_norm _
                _ ≤ ‖∑ i ∈ s, ((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n))‖ * ‖x‖ ^ 2 :=
                    norm_inner_apply_self_le_opNorm _ x
                _ = ‖∑ i ∈ s, ((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n))‖ := by
                    rw [hx]; ring
            gcongr
    calc ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (2 * n)
        ≤ (s.card : ℝ) ^ (2 * n - 1) * ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (2 * n) := h1
      _ ≤ (s.card : ℝ) ^ (2 * n - 1) *
            ((1 / 2 : ℝ) * ‖∑ i ∈ s, ((S i).modulus ^ (2 * n) + ((S i)†).modulus ^ (2 * n))‖) :=
          mul_le_mul_of_nonneg_left hsum_terms (by positivity)
      _ = R := by dsimp [R]; ring
  calc (∑ i ∈ s, S i).numericalRadius ^ (2 * n)
      ≤ (R ^ (2 * (n : ℝ))⁻¹) ^ (2 * n) := pow_le_pow_left₀ (numericalRadius_nonneg _) hbase _
    _ = R := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR]
        have hexp : (2 * (n : ℝ))⁻¹ * ((2 * n : ℕ) : ℝ) = 1 := by
          push_cast; field_simp
        rw [hexp, Real.rpow_one]

/-- Classical Hilbert-space sum inequality `\eqref{H3}` used in Theorem 3.13 (`\label{theo3}`). -/
theorem classical_sum_pow_two_complex_le {ι : Type*} (s : Finset ι) (S : ι → (E →L[ℂ] E))
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ s, S i).numericalRadius ^ (2 * n) ≤
      ((s.card : ℝ) ^ (2 * n - 1) / Real.sqrt 2) *
        ∑ i ∈ s, ((S i).modulus ^ (2 * n) + I • ((S i)†).modulus ^ (2 * n)).numericalRadius := by
  set R : ℝ := ((s.card : ℝ) ^ (2 * n - 1) / Real.sqrt 2) *
      ∑ i ∈ s, ((S i).modulus ^ (2 * n) + I • ((S i)†).modulus ^ (2 * n)).numericalRadius
  have hR : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg 2))
      (Finset.sum_nonneg fun i _ ↦ numericalRadius_nonneg _)
  have hbase : (∑ i ∈ s, S i).numericalRadius ≤ R ^ (2 * (n : ℝ))⁻¹ := by
    rw [numericalRadius_le_iff (by positivity)]
    intro x hx
    rw [norm_inner_symm, Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hR (by positivity)]
    have hcast : ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (2 * (n : ℝ)) =
        ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (2 * n) := by
      have : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hcast]
    have htri : ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ≤ ∑ i ∈ s, ‖inner ℂ (S i x) x‖ := by
      simp only [sum_apply, sum_inner]
      exact norm_sum_le _ _
    have h1 : ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (2 * n) ≤
        (s.card : ℝ) ^ (2 * n - 1) * ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (2 * n) := by
      calc ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (2 * n)
          ≤ (∑ i ∈ s, ‖inner ℂ (S i x) x‖) ^ (2 * n) :=
              pow_le_pow_left₀ (norm_nonneg _) htri _
        _ ≤ (s.card : ℝ) ^ (2 * n - 1) * ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (2 * n) :=
              bohr_sum_pow_le s _ (fun _ _ ↦ norm_nonneg _) (by omega)
    have hterm (i : ι) : ‖inner ℂ (S i x) x‖ ^ (2 * n) ≤
        (1 / Real.sqrt 2) *
          ((S i).modulus ^ (2 * n) + I • ((S i)†).modulus ^ (2 * n)).numericalRadius := by
      have hpos1 : (inner ℂ ((S i).modulus x) x).re ≥ 0 :=
        (S i).isPositive_modulus.re_inner_nonneg_left x
      have hpos2 : (inner ℂ (((S i)†).modulus x) x).re ≥ 0 :=
        ((S i)†).isPositive_modulus.re_inner_nonneg_left x
      have hmcc1 := mccarthy_pow_le (S i).isPositive_modulus hx (m := 2 * n) (by omega)
      have hmcc2 := mccarthy_pow_le ((S i)†).isPositive_modulus hx (m := 2 * n) (by omega)
      have hpos1_2n : (inner ℂ (((S i).modulus ^ (2 * n)) x) x).re ≥ 0 :=
        (pow_nonneg hpos1 _).trans hmcc1
      have hpos2_2n : (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x).re ≥ 0 :=
        (pow_nonneg hpos2 _).trans hmcc2
      have hstep := norm_inner_pow_two_mul_le_modulus_re_mul (S i) hx n hn
      set a : ℝ := (inner ℂ (((S i).modulus ^ n) x) x).re
      set b : ℝ := (inner ℂ ((((S i)†).modulus ^ n) x) x).re
      have ha_sq : a ^ 2 ≤ (inner ℂ (((S i).modulus ^ (2 * n)) x) x).re := by
        have h2 := mccarthy_pow_le (isPositive_pow (S i).isPositive_modulus hn) hx
          (m := 2) (by norm_num)
        rwa [← pow_mul, mul_comm n 2] at h2
      have hb_sq : b ^ 2 ≤ (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x).re := by
        have h2 := mccarthy_pow_le (isPositive_pow ((S i)†).isPositive_modulus hn) hx
          (m := 2) (by norm_num)
        rwa [← pow_mul, mul_comm n 2] at h2
      have hle_half : ‖inner ℂ (S i x) x‖ ^ (2 * n) ≤
          (1 / 2 : ℝ) * ((inner ℂ (((S i).modulus ^ (2 * n)) x) x).re +
            (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x).re) := by
        nlinarith [sq_nonneg (a - b)]
      set u : ℝ := (inner ℂ (((S i).modulus ^ (2 * n)) x) x).re
      set w : ℝ := (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x).re
      have hreal_mod1 : inner ℂ (((S i).modulus ^ (2 * n)) x) x = (u : ℂ) := by
        have hsym : IsSelfAdjoint ((S i).modulus ^ (2 * n)) :=
          pow_adjoint_of_adjoint (S i).adjoint_modulus (2 * n)
        have hconj : starRingEnd ℂ (inner ℂ (((S i).modulus ^ (2 * n)) x) x) =
            inner ℂ (((S i).modulus ^ (2 * n)) x) x := by
          rw [inner_conj_symm, ← adjoint_inner_left, hsym.adjoint_eq]
        exact (Complex.conj_eq_iff_re.mp hconj).symm
      have hreal_mod2 : inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x = (w : ℂ) := by
        have hsym : IsSelfAdjoint (((S i)†).modulus ^ (2 * n)) :=
          pow_adjoint_of_adjoint ((S i)†).adjoint_modulus (2 * n)
        have hconj : starRingEnd ℂ (inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x) =
            inner ℂ ((((S i)†).modulus ^ (2 * n)) x) x := by
          rw [inner_conj_symm, ← adjoint_inner_left, hsym.adjoint_eq]
        exact (Complex.conj_eq_iff_re.mp hconj).symm
      have hcomplex_inner : inner ℂ (((S i).modulus ^ (2 * n) +
          I • ((S i)†).modulus ^ (2 * n)) x) x = (u : ℂ) - I * (w : ℂ) := by
        simp only [add_apply, smul_apply, inner_add_left, inner_smul_left,
          Complex.conj_I, hreal_mod1, hreal_mod2]
        ring
      have hsq_uw : (u + w) ^ 2 ≤ 2 * ‖(u : ℂ) - I * (w : ℂ)‖ ^ 2 := by
        have hnorm_sq : ‖(u : ℂ) - I * (w : ℂ)‖ ^ 2 = u ^ 2 + w ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sq]
        rw [hnorm_sq]
        nlinarith [sq_nonneg (u - w)]
      have huw_le : (1 / 2 : ℝ) * (u + w) ≤ (1 / Real.sqrt 2) * ‖(u : ℂ) - I * (w : ℂ)‖ := by
        have h1' : u + w ≤ Real.sqrt 2 * ‖(u : ℂ) - I * (w : ℂ)‖ := by
          rw [← sq_le_sq₀ (add_nonneg hpos1_2n hpos2_2n) (by positivity), mul_pow,
            Real.sq_sqrt zero_le_two]
          exact hsq_uw
        have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        have h2' : 2 * Real.sqrt 2 * ((1 / 2 : ℝ) * (u + w)) ≤
            2 * Real.sqrt 2 * ((1 / Real.sqrt 2) * ‖(u : ℂ) - I * (w : ℂ)‖) := by
          calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) * (u + w))
              = Real.sqrt 2 * (u + w) := by ring
            _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖(u : ℂ) - I * (w : ℂ)‖) :=
                mul_le_mul_of_nonneg_left h1' hsq2_pos.le
            _ = 2 * Real.sqrt 2 * ((1 / Real.sqrt 2) * ‖(u : ℂ) - I * (w : ℂ)‖) := by
                field_simp [hsq2_pos.ne']
                rw [Real.sq_sqrt zero_le_two]
                ring
        exact le_of_mul_le_mul_left h2' (by positivity)
      have hnr_le : ‖(u : ℂ) - I * (w : ℂ)‖ ≤
          ((S i).modulus ^ (2 * n) + I • ((S i)†).modulus ^ (2 * n)).numericalRadius := by
        rw [← hcomplex_inner]
        have h := norm_inner_apply_self_le_nr
          ((S i).modulus ^ (2 * n) + I • ((S i)†).modulus ^ (2 * n)) x
        rw [hx] at h
        simpa using h
      calc ‖inner ℂ (S i x) x‖ ^ (2 * n)
          ≤ (1 / 2 : ℝ) * (u + w) := hle_half
        _ ≤ (1 / Real.sqrt 2) * ‖(u : ℂ) - I * (w : ℂ)‖ := huw_le
        _ ≤ (1 / Real.sqrt 2) *
              ((S i).modulus ^ (2 * n) + I • ((S i)†).modulus ^ (2 * n)).numericalRadius :=
            mul_le_mul_of_nonneg_left hnr_le (by positivity)
    calc ‖inner ℂ ((∑ i ∈ s, S i) x) x‖ ^ (2 * n)
        ≤ (s.card : ℝ) ^ (2 * n - 1) * ∑ i ∈ s, ‖inner ℂ (S i x) x‖ ^ (2 * n) := h1
      _ ≤ (s.card : ℝ) ^ (2 * n - 1) * ∑ i ∈ s, (1 / Real.sqrt 2) *
            ((S i).modulus ^ (2 * n) + I • ((S i)†).modulus ^ (2 * n)).numericalRadius :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = R := by dsimp [R]; rw [← Finset.mul_sum]; ring
  calc (∑ i ∈ s, S i).numericalRadius ^ (2 * n)
      ≤ (R ^ (2 * (n : ℝ))⁻¹) ^ (2 * n) := pow_le_pow_left₀ (numericalRadius_nonneg _) hbase _
    _ = R := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR]
        have hexp : (2 * (n : ℝ))⁻¹ * ((2 * n : ℕ) : ℝ) = 1 := by
          push_cast; field_simp
        rw [hexp, Real.rpow_one]

end Operators

end Papers.arxiv_2012_12034
