module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Guo Liu, "Kronecker theta function and
   a decomposition theorem for theta functions I", arXiv:2012.01670,
   https://arxiv.org/abs/2012.01670v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_01670.RamanujanEisenstein

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.LegendreSymbol
import Papers.arxiv_2012_01670.SpecialThetaEta

/-!
# Ramanujan and Shen Lambert Series Limits and Dedekind $\eta$-Quotients

This module formalizes in Lean under standard Lean axioms the limiting identities, series
rearrangements, $\theta_2$-Lambert series transformations, special-value $\eta$-quotients, and
verified source-erratum counterexamples from Section 6.2 (part 1) of Zhi-Guo Liu,
*Kronecker theta function and a decomposition theorem for theta functions I* (`arXiv:2012.01670v1`).

## Main declarations

- `Papers.arxiv_2012_01670.ramanujan_lambert_eta_quotient_five_num`,
  `Papers.arxiv_2012_01670.tsum_mod5_char_eq_tsum_jacobiSym_five_div_sq`,
  `Papers.arxiv_2012_01670.ramanujan_lambert_eta_quotient_five_den`: Ramanujan's two
  modulo-$5$ Lambert series / Dedekind $\eta$-quotient identities and the intermediate double-series
  rearrangement.
- `Papers.arxiv_2012_01670.ramanujan_lambert_theta2_five`,
  `Papers.arxiv_2012_01670.shen_lambert_eta_quotient_ten_sq_den`,
  `Papers.arxiv_2012_01670.ramanujan_lambert_eta_quotient_fifteen`,
  `Papers.arxiv_2012_01670.ramanujan_lambert_eta_quotient_twenty`: the $\theta_2$-shifted
  mod-$5$ Lambert series identity, Shen's $\eta$-quotient limit as $z \to 0$, and the repaired
  specializations at $z = \pi/3$ and $z = \pi/4$.
- `Papers.arxiv_2012_01670.ramanujan_lambert_theta2_five_tau`,
  `Papers.arxiv_2012_01670.ramanujan_lambert_mod5_char_three_eta`,
  `Papers.arxiv_2012_01670.ramanujan_lambert_mod5_eta_cube`: the $\theta_2$-shifted $5\tau$
  Lambert series identity, its $z = \pi/3$ specialization, and its repaired $z \to 0$ limit.
- `Papers.arxiv_2012_01670.kiepert_eqn13_source_counterexample`,
  `Papers.arxiv_2012_01670.kiepert_eqn14_source_counterexample`,
  `Papers.arxiv_2012_01670.kiepert_eqn17_source_counterexample`: verified counterexamples at
  $\tau = i$ refuting the printed formulas.

## Source correspondence

- `main.tex`, Section 6.2 (lines 804--872):
  - Eq. (, line 806): `ramanujan_lambert_eta_quotient_five_num`.
  - Intermediate identity (lines 819--820): `tsum_mod5_char_eq_tsum_jacobiSym_five_div_sq`.
  - Eq. (, line 810): `ramanujan_lambert_eta_quotient_five_den`.
  - Eq. (, lines 829--833): `ramanujan_lambert_theta2_five`.
  - Eq. (, lines 837--838): `shen_lambert_eta_quotient_ten_sq_den`.
  - Eq. (, lines 843--844): `ramanujan_lambert_eta_quotient_fifteen` and
    `kiepert_eqn13_source_counterexample`.
  - Eq. (, lines 850--851): `ramanujan_lambert_eta_quotient_twenty` and
    `kiepert_eqn14_source_counterexample`.
  - Eq. (, lines 856--858): `ramanujan_lambert_theta2_five_tau`.
  - Eq. (, lines 863--864): `ramanujan_lambert_mod5_char_three_eta`.
  - Eq. (, lines 869--871): `ramanujan_lambert_mod5_eta_cube` and
    `kiepert_eqn17_source_counterexample`.

## Formalization Notes

- In Eq. (, line 843), the summand prints an extraneous factor $n$
  (carried over from line 837); omitting it yields `ramanujan_lambert_eta_quotient_fifteen`,
  while the printed equation fails at $\tau = i$ (`kiepert_eqn13_source_counterexample`).
- In Eq. (, line 850), the summand prints an extraneous factor $2n+1$;
  omitting it yields `ramanujan_lambert_eta_quotient_twenty`, while the printed equation fails
  at $\tau = i$ (`kiepert_eqn14_source_counterexample`).
- In Eq. (, line 871), the right-hand numerator prints $\eta^3(2\tau)$
  instead of $\eta^3(\tau)$; the repaired identity is `ramanujan_lambert_mod5_eta_cube`, while
  the printed equation fails at $\tau = i$ (`kiepert_eqn17_source_counterexample`).
-/

public section

namespace Papers.arxiv_2012_01670

open scoped Topology

/-! ### 1. Analytical, Trigonometric, and Jacobi Symbol Helpers -/

private lemma im_nat_mul {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((k : ℂ) * τ).im := by
  have him : ((k : ℂ) * τ).im = (k : ℝ) * τ.im := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
  rw [him]
  exact mul_pos (Nat.cast_pos.mpr hk) hτ

private lemma eta_ne_zero_nat_mul {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta ((k : ℂ) * τ) ≠ 0 :=
  eta_ne_zero (im_nat_mul hk hτ)

private lemma norm_qParam_pow_lt_one {τ : ℂ} (hτ : 0 < τ.im) {m : ℕ} (hm : 0 < m) :
    ‖qParam τ ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (norm_qParam_lt_one hτ) hm.ne'

private lemma one_sub_norm_qParam_le_norm_one_sub_pow {τ : ℂ} (hτ : 0 < τ.im) {m : ℕ}
    (hm : 0 < m) :
    1 - ‖qParam τ‖ ≤ ‖1 - qParam τ ^ m‖ := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hpow : ‖qParam τ ^ m‖ ≤ ‖qParam τ‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) hq.le hm.ne'
  have hrev : 1 - ‖qParam τ ^ m‖ ≤ ‖1 - qParam τ ^ m‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (qParam τ ^ m)
  linarith

private lemma norm_jacobiSym_le_one (a : ℤ) (b : ℕ) : ‖(jacobiSym a b : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]

private lemma norm_jacobi_quot_le {τ : ℂ} (hτ : 0 < τ.im) (a : ℤ) (b : ℕ) {m : ℕ}
    (hm : 0 < m) :
    ‖(jacobiSym a b : ℂ) * (qParam τ ^ m / (1 - qParam τ ^ m))‖ ≤
      (1 / (1 - ‖qParam τ‖)) * ‖qParam τ‖ ^ m := by
  have hden_pos : 0 < 1 - ‖qParam τ‖ := sub_pos.mpr (norm_qParam_lt_one hτ)
  have hden_le := one_sub_norm_qParam_le_norm_one_sub_pow hτ hm
  rw [norm_mul, norm_div, norm_pow]
  calc ‖(jacobiSym a b : ℂ)‖ * (‖qParam τ‖ ^ m / ‖1 - qParam τ ^ m‖)
      ≤ 1 * (‖qParam τ‖ ^ m / (1 - ‖qParam τ‖)) :=
        mul_le_mul (norm_jacobiSym_le_one _ _)
          (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) hden_pos hden_le)
          (div_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) zero_le_one
    _ = (1 / (1 - ‖qParam τ‖)) * ‖qParam τ‖ ^ m := by ring

private lemma norm_mod5_quot_le {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) :
    ‖(qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
        qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
      (1 - qParam τ ^ (5 * (n + 1)))‖ ≤
      (4 / (1 - ‖qParam τ‖)) * ‖qParam τ‖ ^ (n + 1) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hp (k : ℕ) (hk : 1 ≤ k) : ‖qParam τ ^ (k * (n + 1))‖ ≤ ‖qParam τ‖ ^ (n + 1) := by
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_mul_of_pos_left _ hk)
  have h1 := norm_add_le (qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) - qParam τ ^ (3 * (n + 1)))
    (qParam τ ^ (4 * (n + 1)))
  have h2 := norm_sub_le (qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1))) (qParam τ ^ (3 * (n + 1)))
  have h3 := norm_sub_le (qParam τ ^ (n + 1)) (qParam τ ^ (2 * (n + 1)))
  have hnum : ‖qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
      qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))‖ ≤ 4 * ‖qParam τ‖ ^ (n + 1) := by
    have hp1 : ‖qParam τ ^ (n + 1)‖ = ‖qParam τ‖ ^ (n + 1) := norm_pow _ _
    linarith [hp 2 (by decide), hp 3 (by decide), hp 4 (by decide)]
  have hden_pos : 0 < 1 - ‖qParam τ‖ := sub_pos.mpr hq
  have hden_le := one_sub_norm_qParam_le_norm_one_sub_pow hτ (m := 5 * (n + 1)) (by positivity)
  rw [norm_div]
  calc _ ≤ (4 * ‖qParam τ‖ ^ (n + 1)) / (1 - ‖qParam τ‖) :=
        (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
    _ = (4 / (1 - ‖qParam τ‖)) * ‖qParam τ‖ ^ (n + 1) := by ring

private lemma complex_sin_add_nat_mul_two_pi (w : ℂ) (k : ℕ) :
    Complex.sin (w + (k : ℂ) * (2 * Real.pi)) = Complex.sin w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Complex.sin_add_two_pi, ih]

private lemma complex_sin_add_nat_mul_pi (w : ℂ) (k : ℕ) :
    Complex.sin (w + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.sin w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Complex.sin_add_pi, ih,
      pow_succ]
    ring

private lemma hasSum_fin_mul_add_nat {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [RegularSpace E] {f : ℕ → E} {a : E} (hf : HasSum f a) (M : ℕ)
    [NeZero M] : HasSum (fun n : ℕ ↦ ∑ r : Fin M, f (n * M + r)) a :=
  (((Nat.divModEquiv M).symm.hasSum_iff.mpr hf).prod_fiberwise fun _ ↦
    hasSum_fintype _).congr_fun fun _ ↦ rfl

private lemma tendsto_div_ofReal_of_hasDerivAt_zero {f : ℂ → ℂ} {L : ℂ}
    (hf0 : f 0 = 0) (hf' : HasDerivAt f L 0) :
    Filter.Tendsto (fun t : ℝ ↦ f (t : ℂ) / (t : ℂ)) (𝓝[≠] 0) (𝓝 L) := by
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hf'
  have hof : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ Complex.ofReal_ne_zero.mpr ht)
  refine (hsl.comp hof).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [Function.comp_def, smul_eq_mul, zero_add, hf0, sub_zero]
  rw [div_eq_mul_inv, mul_comm]

private lemma tendsto_sin_scale_div_ofReal (c : ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ Complex.sin (c * (t : ℂ)) / (t : ℂ)) (𝓝[≠] 0) (𝓝 c) := by
  have h0 : Complex.sin (c * 0) = 0 := by simp
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.sin (c * z)) c 0 := by
    have hcomp := (Complex.hasDerivAt_sin (c * 0)).comp 0 ((hasDerivAt_id 0).const_mul c)
    simpa only [Function.comp_def, id_eq, mul_zero, Complex.cos_zero, one_mul, mul_one] using hcomp
  exact tendsto_div_ofReal_of_hasDerivAt_zero h0 hd

private lemma tendsto_theta1_scale_div_ofReal {c τ' : ℂ} (hτ' : 0 < τ'.im) :
    Filter.Tendsto (fun t : ℝ ↦ theta1 (c * (t : ℂ)) τ' / (t : ℂ))
      (𝓝[≠] 0) (𝓝 (c * (2 * ModularForm.eta τ' ^ 3))) := by
  have h0 : theta1 (c * 0) τ' = 0 := by simp
  have hd : HasDerivAt (fun z : ℂ ↦ theta1 (c * z) τ') (c * (2 * ModularForm.eta τ' ^ 3)) 0 := by
    have hcomp := (differentiable_theta1 hτ' (c * 0)).hasDerivAt.comp 0
      ((hasDerivAt_id 0).const_mul c)
    simpa only [Function.comp_def, mul_zero, id_eq, mul_one,
      deriv_theta1_zero_eq_two_mul_eta_cube hτ', mul_comm _ c] using hcomp
  exact tendsto_div_ofReal_of_hasDerivAt_zero h0 hd

private lemma tendsto_cos_scale_ofReal (c : ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ Complex.cos (c * (t : ℂ))) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Continuous (fun t : ℝ ↦ Complex.cos (c * (t : ℂ))) :=
    Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_theta2_eta_quot {c τ' : ℂ} (hτ' : 0 < τ'.im) :
    Filter.Tendsto (fun t : ℝ ↦ theta2 (c * (t : ℂ)) τ') (𝓝[≠] 0)
      (𝓝 (2 * ModularForm.eta (2 * τ') ^ 2 / ModularForm.eta τ')) := by
  rw [← theta2_zero_eq_eta hτ']
  have hc : Continuous (fun t : ℝ ↦ theta2 (c * (t : ℂ)) τ') :=
    (differentiable_theta2 hτ').continuous.comp (continuous_const.mul Complex.continuous_ofReal)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_tsum_mul_sin_div_ofReal {c : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : ∀ n : ℕ, ‖c n‖ ≤ C * r ^ (n + 1)) :
    Filter.Tendsto
      (fun t : ℝ ↦
        (∑' n : ℕ, c n * Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ))) / (t : ℂ))
      (𝓝[≠] 0)
      (𝓝 (2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * c n)) := by
  let f : ℝ → ℕ → ℂ := fun t n ↦ c n * (Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) / (t : ℂ))
  let g : ℕ → ℂ := fun n ↦ 2 * (((n + 1 : ℕ) : ℂ) * c n)
  let bound : ℕ → ℝ := fun n ↦ (2 * C) * (((n + 1 : ℕ) : ℝ) * r ^ (n + 1))
  have hsum_geo : Summable fun n : ℕ ↦ ((n : ℝ) ^ 1) * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa [Real.norm_of_nonneg hr0] using hr1)
  have hsum_shift : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := by
    simpa using (summable_nat_add_iff 1).mpr hsum_geo
  have hab : ∀ n : ℕ, Filter.Tendsto (fun t : ℝ ↦ f t n) (𝓝[≠] 0) (𝓝 (g n)) := fun n ↦ by
    have hs := (tendsto_sin_scale_div_ofReal (2 * ((n + 1 : ℕ) : ℂ))).const_mul (c n)
    rwa [show c n * (2 * ((n + 1 : ℕ) : ℂ)) = g n by dsimp only [g]; ring] at hs
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ n : ℕ, ‖f t n‖ ≤ bound n := by
    filter_upwards [self_mem_nhdsWithin] with t ht n
    dsimp only [f, bound]
    have hsin_eq : Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) / (t : ℂ) =
        ((Real.sin (2 * ((n + 1 : ℕ) : ℝ) * t) / t : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_sin]; push_cast; ring
    have hsin_bd : ‖Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) / (t : ℂ)‖ ≤
        2 * ((n + 1 : ℕ) : ℝ) := by
      rw [hsin_eq, Complex.norm_real, Real.norm_eq_abs, abs_div]
      calc |Real.sin (2 * ((n + 1 : ℕ) : ℝ) * t)| / |t|
          ≤ |2 * ((n + 1 : ℕ) : ℝ) * t| / |t| :=
            div_le_div_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg t)
        _ = (2 * ((n + 1 : ℕ) : ℝ) * |t|) / |t| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
        _ = 2 * ((n + 1 : ℕ) : ℝ) := mul_div_cancel_right₀ _ (abs_ne_zero.mpr ht)
    rw [norm_mul]
    calc _ ≤ (C * r ^ (n + 1)) * (2 * ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul (hc n) hsin_bd (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have ht := tendsto_tsum_of_dominated_convergence (hsum_shift.mul_left (2 * C)) hab hbound
  have hrw : (fun t : ℝ ↦ ∑' n : ℕ, f t n) =
      fun t : ℝ ↦ (∑' n : ℕ, c n * Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ))) / (t : ℂ) := by
    ext t; dsimp only [f]; rw [div_eq_mul_inv, ← tsum_mul_right]
    exact tsum_congr fun n ↦ by ring
  rw [hrw] at ht
  simpa only [g, tsum_mul_left] using ht

private lemma eventually_sin_five_ne_zero :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, Complex.sin (5 * (t : ℂ)) ≠ 0 := by
  have hmem : Set.Ioo (-(Real.pi / 5)) (Real.pi / 5) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne hsin
  have hreal : Complex.sin (5 * (t : ℂ)) = (Real.sin (5 * t) : ℂ) := by
    rw [← Complex.ofReal_ofNat 5, ← Complex.ofReal_mul, Complex.ofReal_sin]
  rw [hreal, Complex.ofReal_eq_zero] at hsin
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hpos : 0 < Real.sin (-(5 * t)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1])
    rw [Real.sin_neg] at hpos; linarith
  · exact hne rfl
  · have hpos : 0 < Real.sin (5 * t) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])
    linarith

private lemma eventually_cos_five_ne_zero :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, Complex.cos (5 * (t : ℂ)) ≠ 0 := by
  have hmem : Set.Ioo (-(Real.pi / 10)) (Real.pi / 10) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  filter_upwards [nhdsWithin_le_nhds hmem] with t ht hcos
  have hreal : Complex.cos (5 * (t : ℂ)) = (Real.cos (5 * t) : ℂ) := by
    rw [Complex.ofReal_cos]; push_cast; rfl
  rw [hreal, Complex.ofReal_eq_zero] at hcos
  have hpos : 0 < Real.cos (5 * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  linarith

private lemma eventually_ofReal_not_mem_periodLattice {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, (t : ℂ) ∉ periodLattice τ := by
  have hmem : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne hlat
  rw [mem_periodLattice_iff] at hlat
  obtain ⟨m, n, hmn⟩ := hlat
  have him : (0 : ℝ) = (n : ℝ) * Real.pi * τ.im := by
    have h := congrArg Complex.im hmn
    simpa only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, mul_zero, sub_zero,
      zero_mul, add_zero, zero_add] using h
  have hn0 : n = 0 := by_contra fun hn ↦
    mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.pi_ne_zero) hτ.ne' him.symm
  have hre : t = (m : ℝ) * Real.pi := by
    have h := congrArg Complex.re hmn
    rw [hn0] at h
    simpa only [Int.cast_zero, zero_mul, add_zero, Complex.ofReal_re, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero] using h
  have hml : (-1 : ℝ) * Real.pi < (m : ℝ) * Real.pi ∧ (m : ℝ) * Real.pi < 1 * Real.pi := by
    rw [← hre]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm1 : (-1 : ℤ) < m ∧ m < 1 := by
    exact_mod_cast (⟨lt_of_mul_lt_mul_right hml.1 Real.pi_pos.le,
      lt_of_mul_lt_mul_right hml.2 Real.pi_pos.le⟩ : (-1 : ℝ) < m ∧ (m : ℝ) < 1)
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero, zero_mul] at hre
  exact hne hre

/-! ### 2. Ramanujan's Modulo-5 Lambert Series Limits -/

/-- Ramanujan's modulo-$5$ numerator Lambert series identity: for $\mathrm{Im}\,\tau > 0$,
$$1 - 5\sum_{n=0}^{\infty} \left(\frac{n+1}{5}\right)\frac{(n+1)q^{n+1}}{1-q^{n+1}}
  = \frac{\eta(\tau)^5}{\eta(5\tau)}.$$ -/
theorem ramanujan_lambert_eta_quotient_five_num {τ : ℂ} (hτ : 0 < τ.im) :
    1 - 5 * ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (((n + 1 : ℕ) : ℂ) * qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) =
      ModularForm.eta τ ^ 5 / ModularForm.eta (5 * τ) := by
  have h5τ : 0 < (5 * τ).im := im_nat_mul (by norm_num) hτ
  have heta1 : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  have heta5 : ModularForm.eta (5 * τ) ≠ 0 := eta_ne_zero h5τ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hlim_sum := tendsto_tsum_mul_sin_div_ofReal
    (div_nonneg zero_le_one (sub_nonneg.mpr hq.le)) (norm_nonneg _) hq
    (fun n ↦ norm_jacobi_quot_le hτ ((n + 1 : ℕ) : ℤ) 5 (Nat.succ_pos n))
  have hlim_trig : Filter.Tendsto
      (fun t : ℝ ↦ (Complex.sin (t : ℂ) * Complex.sin (2 * (t : ℂ)) /
        Complex.sin (5 * (t : ℂ))) / (t : ℂ))
      (𝓝[≠] 0) (𝓝 (2 / 5 : ℂ)) := by
    have hdiv := ((tendsto_sin_scale_div_ofReal 1).mul (tendsto_sin_scale_div_ofReal 2)).div
      (tendsto_sin_scale_div_ofReal 5) (by norm_num : (5 : ℂ) ≠ 0)
    rw [show (1 : ℂ) * 2 / 5 = 2 / 5 by ring] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_sin_five_ne_zero] with t ht hs5
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Pi.div_apply, one_mul]
    field_simp [htC, hs5]
  have hlim_rhs : Filter.Tendsto
      (fun t : ℝ ↦ (ModularForm.eta (5 * τ) ^ 2 * theta1 (t : ℂ) τ *
          theta1 (2 * (t : ℂ)) τ /
        (2 * ModularForm.eta τ * theta1 (5 * (t : ℂ)) (5 * τ))) / (t : ℂ))
      (𝓝[≠] 0)
      (𝓝 (2 / 5 * (ModularForm.eta τ ^ 5 / ModularForm.eta (5 * τ)))) := by
    have hden_ne : 5 * (2 * ModularForm.eta (5 * τ) ^ 3) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero two_ne_zero (pow_ne_zero 3 heta5))
    have hquot := (((tendsto_theta1_scale_div_ofReal (c := 1) hτ).mul
        (tendsto_theta1_scale_div_ofReal (c := 2) hτ)).div
      (tendsto_theta1_scale_div_ofReal (c := 5) h5τ) hden_ne).const_mul
      (ModularForm.eta (5 * τ) ^ 2 / (2 * ModularForm.eta τ))
    set e1 := ModularForm.eta τ
    set e5 := ModularForm.eta (5 * τ)
    have hval : (e5 ^ 2 / (2 * e1)) * ((1 * (2 * e1 ^ 3) * (2 * (2 * e1 ^ 3))) /
        (5 * (2 * e5 ^ 3))) = 2 / 5 * (e1 ^ 5 / e5) := by
      field_simp [heta1, heta5]
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Pi.div_apply, one_mul]
    field_simp [htC]
  have hev : (fun t : ℝ ↦ (Complex.sin (t : ℂ) * Complex.sin (2 * (t : ℂ)) /
          Complex.sin (5 * (t : ℂ))) / (t : ℂ) -
        (∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ))) / (t : ℂ)) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ ↦ (ModularForm.eta (5 * τ) ^ 2 * theta1 (t : ℂ) τ *
          theta1 (2 * (t : ℂ)) τ /
        (2 * ModularForm.eta τ * theta1 (5 * (t : ℂ)) (5 * τ))) / (t : ℂ)) := by
    filter_upwards [eventually_sin_five_ne_zero] with t hs5
    have hz_im : |(t : ℂ).im| < Real.pi * τ.im := by
      simpa [Complex.ofReal_im] using mul_pos Real.pi_pos hτ
    rw [← sub_div, ramanujan_lambert_theta1_five hτ hz_im hs5]
  have hlim_eq := tendsto_nhds_unique ((hlim_trig.sub hlim_sum).congr' hev) hlim_rhs
  apply mul_left_cancel₀ (by norm_num : (2 / 5 : ℂ) ≠ 0)
  calc (2 / 5 : ℂ) * (1 - 5 * ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (((n + 1 : ℕ) : ℂ) * qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))))
      = 2 / 5 - 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * ((jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)))) := by
        rw [mul_sub, mul_one, ← mul_assoc (2 / 5 : ℂ) 5, show (2 / 5 : ℂ) * 5 = 2 by norm_num]
        congr 1
        rw [← tsum_mul_left, ← tsum_mul_left]
        exact tsum_congr fun n ↦ by ring
    _ = 2 / 5 * (ModularForm.eta τ ^ 5 / ModularForm.eta (5 * τ)) := hlim_eq

private noncomputable def mod5Term (τ : ℂ) (m a : ℕ) : ℂ :=
  ((m + 1 : ℕ) : ℂ) * (jacobiSym (a : ℤ) 5 : ℂ) * (qParam τ ^ (m + 1)) ^ a

private lemma sum_fin5_jacobiFive_pow (x : ℂ) (k : ℕ) :
    (∑ r : Fin 5, (jacobiSym ((k * 5 + r.1 : ℕ) : ℤ) 5 : ℂ) * x ^ (k * 5 + r.1)) =
      (x - x ^ 2 - x ^ 3 + x ^ 4) * (x ^ 5) ^ k := by
  have hj' : ∀ r : Fin 5, jacobiSym ((k * 5 + r.1 : ℕ) : ℤ) 5 = jacobiSym (r.1 : ℤ) 5 := fun r ↦ by
    rw [jacobiSym.mod_left]; congr 1; have := r.isLt; omega
  rw [Fin.sum_univ_five, hj' 0, hj' 1, hj' 2, hj' 3, hj' 4]
  have h0 : ((0 : Fin 5) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 5) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 5) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have hj0 : jacobiSym ((0 : ℕ) : ℤ) 5 = 0 := by norm_num
  have hj1 : jacobiSym ((1 : ℕ) : ℤ) 5 = 1 := by norm_num
  have hj2 : jacobiSym ((2 : ℕ) : ℤ) 5 = -1 := by norm_num
  have hj3 : jacobiSym ((3 : ℕ) : ℤ) 5 = -1 := by norm_num
  have hj4 : jacobiSym ((4 : ℕ) : ℤ) 5 = 1 := by norm_num
  rw [h0, h1, h2, h3, h4, hj0, hj1, hj2, hj3, hj4]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul, zero_add]
  rw [pow_add, pow_add, pow_add, pow_add, mul_comm k 5, pow_mul]
  ring

private lemma mod5Term_norm_row_summable {τ : ℂ} (hτ : 0 < τ.im) (m : ℕ) :
    Summable fun a : ℕ ↦ ‖mod5Term τ m a‖ := by
  have hqm : ‖qParam τ ^ (m + 1)‖ < 1 := norm_qParam_pow_lt_one hτ (Nat.succ_pos m)
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hqm).mul_left
    ((m + 1 : ℕ) : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ ?_
  dsimp only [mod5Term]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  calc _ ≤ ((m + 1 : ℕ) : ℝ) * 1 * ‖qParam τ ^ (m + 1)‖ ^ a := by
        gcongr; exact norm_jacobiSym_le_one _ _
    _ = _ := by ring

private lemma mod5Term_summable {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (Function.uncurry (mod5Term τ)) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq_nn : 0 ≤ ‖qParam τ‖ := norm_nonneg _
  have hden_pos : 0 < 1 - ‖qParam τ‖ := sub_pos.mpr hq
  have hs0 : Summable fun n : ℕ ↦ (n : ℝ) * ‖qParam τ‖ ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg hq_nn]; exact hq)
  have hs_maj : Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * ‖qParam τ‖ ^ (m + 1) / (1 - ‖qParam τ‖) :=
    ((summable_nat_add_iff 1).mpr hs0).div_const (1 - ‖qParam τ‖)
  refine (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖mod5Term τ p.1 p.2‖)
    (fun _ ↦ norm_nonneg _)).mpr ⟨mod5Term_norm_row_summable hτ, ?_⟩ |>.of_norm
  refine hs_maj.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have hqm : ‖qParam τ ^ (m + 1)‖ < 1 := norm_qParam_pow_lt_one hτ (Nat.succ_pos m)
  have h0 : ‖mod5Term τ m 0‖ = 0 := by
    have hj : jacobiSym (0 : ℤ) 5 = 0 := by norm_num
    simp [mod5Term, hj]
  rw [(mod5Term_norm_row_summable hτ m).tsum_eq_zero_add, h0, zero_add]
  have htail : (∑' k : ℕ, ‖mod5Term τ m (k + 1)‖) ≤
      ∑' k : ℕ, ((m + 1 : ℕ) : ℝ) * ‖qParam τ ^ (m + 1)‖ * ‖qParam τ ^ (m + 1)‖ ^ k := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr (mod5Term_norm_row_summable hτ m))
      ((summable_geometric_of_lt_one (norm_nonneg _) hqm).mul_left _)
    dsimp only [mod5Term]
    rw [norm_mul, norm_mul, norm_pow, pow_succ', Complex.norm_natCast]
    calc _ ≤ ((m + 1 : ℕ) : ℝ) * 1 * (‖qParam τ ^ (m + 1)‖ * ‖qParam τ ^ (m + 1)‖ ^ k) := by
          gcongr; exact norm_jacobiSym_le_one _ _
      _ = _ := by ring
  refine htail.trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hqm, ← div_eq_mul_inv, norm_pow]
  have hden_le : 1 - ‖qParam τ‖ ≤ 1 - ‖qParam τ‖ ^ (m + 1) := by
    have : ‖qParam τ‖ ^ (m + 1) ≤ ‖qParam τ‖ :=
      pow_le_of_le_one hq_nn hq.le (Nat.succ_ne_zero m)
    linarith
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

private lemma mod5Term_row_tsum {τ : ℂ} (hτ : 0 < τ.im) (m : ℕ) :
    (∑' a : ℕ, mod5Term τ m a) =
      ((m + 1 : ℕ) : ℂ) *
        ((qParam τ ^ (m + 1) - qParam τ ^ (2 * (m + 1)) -
            qParam τ ^ (3 * (m + 1)) + qParam τ ^ (4 * (m + 1))) /
          (1 - qParam τ ^ (5 * (m + 1)))) := by
  have hfa : Summable (mod5Term τ m) := (mod5Term_norm_row_summable hτ m).of_norm
  rw [← (hasSum_fin_mul_add_nat hfa.hasSum 5).tsum_eq]
  have hfin : ∀ k : ℕ, (∑ r : Fin 5, mod5Term τ m (k * 5 + r.1)) =
      (((m + 1 : ℕ) : ℂ) * (qParam τ ^ (m + 1) - qParam τ ^ (2 * (m + 1)) -
        qParam τ ^ (3 * (m + 1)) + qParam τ ^ (4 * (m + 1)))) *
        (qParam τ ^ (5 * (m + 1))) ^ k := by
    intro k
    have hrw : (∑ r : Fin 5, mod5Term τ m (k * 5 + r.1)) =
        ((m + 1 : ℕ) : ℂ) * ∑ r : Fin 5,
          (jacobiSym ((k * 5 + r.1 : ℕ) : ℤ) 5 : ℂ) * (qParam τ ^ (m + 1)) ^ (k * 5 + r.1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [mod5Term]; ring
    rw [hrw, sum_fin5_jacobiFive_pow]
    have hp (r : ℕ) : (qParam τ ^ (m + 1)) ^ r = qParam τ ^ (r * (m + 1)) := by
      rw [← pow_mul, mul_comm]
    rw [hp 2, hp 3, hp 4, hp 5]
    ring
  simp_rw [hfin]
  have hq5m : ‖qParam τ ^ (5 * (m + 1))‖ < 1 := norm_qParam_pow_lt_one hτ (by positivity)
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq5m]
  ring

private lemma mod5Term_col_tsum {τ : ℂ} (hτ : 0 < τ.im) (a : ℕ) :
    (∑' m : ℕ, mod5Term τ m a) =
      if a = 0 then 0
      else (jacobiSym (a : ℤ) 5 : ℂ) * (qParam τ ^ a / (1 - qParam τ ^ a) ^ 2) := by
  cases a with
  | zero =>
    have hj : jacobiSym (0 : ℤ) 5 = 0 := by norm_num
    simp [mod5Term, hj]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hqa : ‖qParam τ ^ (n + 1)‖ < 1 := norm_qParam_pow_lt_one hτ (Nat.succ_pos n)
    have hgeom := hasSum_coe_mul_geometric_of_norm_lt_one hqa
    have hgeom1 : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * (qParam τ ^ (n + 1)) ^ (m + 1))
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)) ^ 2) := by
      convert (hasSum_nat_add_iff' 1).mpr hgeom using 1
      simp
    have hrew : (fun m : ℕ ↦ mod5Term τ m (n + 1)) = fun m : ℕ ↦
        (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (((m + 1 : ℕ) : ℂ) * (qParam τ ^ (n + 1)) ^ (m + 1)) := by
      ext m; dsimp only [mod5Term]; rw [← pow_mul, ← pow_mul, mul_comm (m + 1) (n + 1)]; ring
    rw [hrew, tsum_mul_left, hgeom1.tsum_eq]

/-- Intermediate series rearrangement: for $\mathrm{Im}\,\tau > 0$,
$$\sum_{n=0}^{\infty} (n+1)\,\frac{q^{n+1} - q^{2(n+1)} - q^{3(n+1)} + q^{4(n+1)}}{1 - q^{5(n+1)}}
  = \sum_{n=0}^{\infty} \left(\frac{n+1}{5}\right)\frac{q^{n+1}}{(1 - q^{n+1})^2}.$$ -/
theorem tsum_mod5_char_eq_tsum_jacobiSym_five_div_sq {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) *
          ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
              qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
            (1 - qParam τ ^ (5 * (n + 1)))) =
      ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)) ^ 2) := by
  have hf := mod5Term_summable hτ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hs_col : Summable fun a : ℕ ↦ ∑' m : ℕ, mod5Term τ m a := by
    have hden_pos : 0 < 1 - ‖qParam τ‖ := sub_pos.mpr hq
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left
      (1 / (1 - ‖qParam τ‖) ^ 2)).of_norm_bounded fun a ↦ ?_
    rw [mod5Term_col_tsum hτ a]
    cases a with
    | zero => simp only [↓reduceIte, norm_zero]; positivity
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, norm_mul, norm_div,
        norm_pow]
      have hden_le := one_sub_norm_qParam_le_norm_one_sub_pow hτ (Nat.succ_pos n)
      calc _ ≤ 1 * (‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖) ^ 2) :=
            mul_le_mul (norm_jacobiSym_le_one _ _)
              (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) (sq_pos_of_pos hden_pos)
                (pow_le_pow_left₀ hden_pos.le hden_le 2))
              (by positivity) zero_le_one
        _ = _ := by ring
  calc ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) *
          ((qParam τ ^ (m + 1) - qParam τ ^ (2 * (m + 1)) -
              qParam τ ^ (3 * (m + 1)) + qParam τ ^ (4 * (m + 1))) /
            (1 - qParam τ ^ (5 * (m + 1))))
      = ∑' m : ℕ, ∑' a : ℕ, mod5Term τ m a := tsum_congr fun m ↦ (mod5Term_row_tsum hτ m).symm
    _ = ∑' a : ℕ, ∑' m : ℕ, mod5Term τ m a := hf.tsum_comm.symm
    _ = (∑' m : ℕ, mod5Term τ m 0) + ∑' n : ℕ, ∑' m : ℕ, mod5Term τ m (n + 1) :=
        hs_col.tsum_eq_zero_add
    _ = ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)) ^ 2) := by
        rw [mod5Term_col_tsum hτ 0]
        simp only [↓reduceIte, zero_add]
        refine tsum_congr fun n ↦ ?_
        rw [mod5Term_col_tsum hτ (n + 1)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
          Nat.cast_one]

/-- Ramanujan's modulo-$5$ denominator Lambert series identity: for $\mathrm{Im}\,\tau > 0$,
$$\sum_{n=0}^{\infty} \left(\frac{n+1}{5}\right)\frac{q^{n+1}}{(1 - q^{n+1})^2}
  = \frac{\eta(5\tau)^5}{\eta(\tau)}.$$ -/
theorem ramanujan_lambert_eta_quotient_five_den {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)) ^ 2) =
      ModularForm.eta (5 * τ) ^ 5 / ModularForm.eta τ := by
  have h5τ : 0 < (5 * τ).im := im_nat_mul (by norm_num) hτ
  have heta1 : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  have heta5 : ModularForm.eta (5 * τ) ≠ 0 := eta_ne_zero h5τ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hlim_lhs := tendsto_tsum_mul_sin_div_ofReal
    (div_nonneg (by norm_num) (sub_nonneg.mpr hq.le)) (norm_nonneg _) hq (norm_mod5_quot_le hτ)
  have hlim_rhs : Filter.Tendsto
      (fun t : ℝ ↦ (ModularForm.eta τ ^ 2 * theta1 (t : ℂ) (5 * τ) *
          theta1 (2 * (t : ℂ)) (5 * τ) /
        (2 * ModularForm.eta (5 * τ) * theta1 (t : ℂ) τ)) / (t : ℂ))
      (𝓝[≠] 0)
      (𝓝 (2 * (ModularForm.eta (5 * τ) ^ 5 / ModularForm.eta τ))) := by
    have hden_ne : 1 * (2 * ModularForm.eta τ ^ 3) ≠ 0 :=
      mul_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 heta1))
    have hquot := (((tendsto_theta1_scale_div_ofReal (c := 1) h5τ).div
        (tendsto_theta1_scale_div_ofReal (c := 1) hτ) hden_ne).mul
      (tendsto_theta1_scale_div_ofReal (c := 2) h5τ)).const_mul
      (ModularForm.eta τ ^ 2 / (2 * ModularForm.eta (5 * τ)))
    set e1 := ModularForm.eta τ
    set e5 := ModularForm.eta (5 * τ)
    have hval : (e1 ^ 2 / (2 * e5)) * (((1 * (2 * e5 ^ 3)) / (1 * (2 * e1 ^ 3))) *
        (2 * (2 * e5 ^ 3))) = 2 * (e5 ^ 5 / e1) := by
      field_simp [heta1, heta5]
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Pi.div_apply, one_mul]
    field_simp [htC]
  have hev : (fun t : ℝ ↦
        (∑' n : ℕ, (qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ))) / (t : ℂ)) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ ↦ (ModularForm.eta τ ^ 2 * theta1 (t : ℂ) (5 * τ) *
          theta1 (2 * (t : ℂ)) (5 * τ) /
        (2 * ModularForm.eta (5 * τ) * theta1 (t : ℂ) τ)) / (t : ℂ)) := by
    filter_upwards [eventually_ofReal_not_mem_periodLattice hτ] with t hlat
    have hz_im : |(t : ℂ).im| < Real.pi * τ.im := by
      simpa [Complex.ofReal_im] using mul_pos Real.pi_pos hτ
    rw [ramanujan_lambert_theta1_five_tau hτ hz_im hlat]
  have hlim_eq := tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  rw [← tsum_mod5_char_eq_tsum_jacobiSym_five_div_sq hτ]
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hlim_eq

/-! ### 3. $\theta_2$-Shifted Mod-5 Lambert Identities, Shen's Limit, and Special Values -/

/-- Shifted first modulo-$5$ Lambert series identity with $\theta_2$: for $\mathrm{Im}\,\tau > 0$,
$|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$, and $\cos(5z) \neq 0$,
$$\frac{\cos z\,\sin(2z)}{\cos(5z)} + \sum_{n=0}^{\infty} (-1)^{n+1} \left(\frac{n+1}{5}\right)
  \frac{q^{n+1}}{1 - q^{n+1}}\,\sin(2(n+1)z)
  = \frac{\eta(5\tau)^2\,\theta_2(z \mid \tau)\,\theta_1(2z \mid \tau)}
         {2\,\eta(\tau)\,\theta_2(5z \mid 5\tau)}.$$ -/
theorem ramanujan_lambert_theta2_five {z τ : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (hcos5 : Complex.cos (5 * z) ≠ 0) :
    Complex.cos z * Complex.sin (2 * z) / Complex.cos (5 * z) +
        ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z) =
      ModularForm.eta (5 * τ) ^ 2 * theta2 z τ * theta1 (2 * z) τ /
        (2 * ModularForm.eta τ * theta2 (5 * z) (5 * τ)) := by
  have h5τ : 0 < (5 * τ).im := im_nat_mul (by norm_num) hτ
  have hw_im : |(z + Real.pi / 2).im| < Real.pi * τ.im := by
    simpa [Complex.add_im, Complex.ofReal_im] using hz_im
  have hs5 : Complex.sin (5 * (z + Real.pi / 2)) = Complex.cos (5 * z) := by
    rw [show 5 * (z + Real.pi / 2) = (5 * z + Real.pi / 2) + 2 * Real.pi by ring,
      Complex.sin_add_two_pi, Complex.sin_add_pi_div_two]
  have hid := ramanujan_lambert_theta1_five hτ hw_im (by rwa [hs5])
  have htrig : Complex.sin (z + Real.pi / 2) * Complex.sin (2 * (z + Real.pi / 2)) /
        Complex.sin (5 * (z + Real.pi / 2)) =
      -(Complex.cos z * Complex.sin (2 * z) / Complex.cos (5 * z)) := by
    have hs2 : Complex.sin (2 * (z + Real.pi / 2)) = -Complex.sin (2 * z) := by
      rw [show 2 * (z + Real.pi / 2) = 2 * z + Real.pi by ring, Complex.sin_add_pi]
    rw [Complex.sin_add_pi_div_two, hs2, hs5]
    ring
  have htsum : (∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (z + Real.pi / 2))) =
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z) := by
    refine tsum_congr fun n ↦ ?_
    rw [show 2 * ((n + 1 : ℕ) : ℂ) * (z + Real.pi / 2) =
        2 * ((n + 1 : ℕ) : ℂ) * z + ((n + 1 : ℕ) : ℂ) * Real.pi by ring,
      complex_sin_add_nat_mul_pi]
    ring
  have hth2 : theta1 (2 * (z + Real.pi / 2)) τ = -theta1 (2 * z) τ := by
    rw [show 2 * (z + Real.pi / 2) = 2 * z + Real.pi by ring, theta1_add_pi _ hτ]
  have hth5 : theta1 (5 * (z + Real.pi / 2)) (5 * τ) = theta2 (5 * z) (5 * τ) := by
    rw [show 5 * (z + Real.pi / 2) = (5 * z + Real.pi / 2) + Real.pi + Real.pi by ring,
      theta1_add_pi _ h5τ, theta1_add_pi _ h5τ, neg_neg, theta1_add_pi_div_two_all]
  rw [htrig, htsum, theta1_add_pi_div_two_all, hth2, hth5] at hid
  linear_combination -hid

/-- Shen's $\eta$-quotient Lambert series identity: for $\mathrm{Im}\,\tau > 0$,
$$1 + \sum_{n=0}^{\infty} (-1)^{n+1} \left(\frac{n+1}{5}\right)\frac{(n+1)q^{n+1}}{1-q^{n+1}}
  = \frac{\eta(\tau)\,\eta(2\tau)^2\,\eta(5\tau)^3}{\eta(10\tau)^2}.$$ -/
theorem shen_lambert_eta_quotient_ten_sq_den {τ : ℂ} (hτ : 0 < τ.im) :
    1 + ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (((n + 1 : ℕ) : ℂ) * qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) =
      ModularForm.eta τ * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (5 * τ) ^ 3 /
        ModularForm.eta (10 * τ) ^ 2 := by
  have h5τ : 0 < (5 * τ).im := im_nat_mul (by norm_num) hτ
  have heta1 : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  have heta2 : ModularForm.eta (2 * τ) ≠ 0 := eta_ne_zero_nat_mul (by norm_num) hτ
  have heta5 : ModularForm.eta (5 * τ) ≠ 0 := eta_ne_zero h5τ
  have heta10 : ModularForm.eta (10 * τ) ≠ 0 := eta_ne_zero_nat_mul (by norm_num) hτ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hc_bd : ∀ n : ℕ,
      ‖(-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)))‖ ≤
        (1 / (1 - ‖qParam τ‖)) * ‖qParam τ‖ ^ (n + 1) := fun n ↦ by
    rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_jacobi_quot_le hτ ((n + 1 : ℕ) : ℤ) 5 (Nat.succ_pos n)
  have hlim_sum := tendsto_tsum_mul_sin_div_ofReal
    (div_nonneg zero_le_one (sub_nonneg.mpr hq.le)) (norm_nonneg _) hq hc_bd
  have hlim_trig : Filter.Tendsto
      (fun t : ℝ ↦ (Complex.cos (t : ℂ) * Complex.sin (2 * (t : ℂ)) /
        Complex.cos (5 * (t : ℂ))) / (t : ℂ))
      (𝓝[≠] 0) (𝓝 (2 : ℂ)) := by
    have hcos1 : Filter.Tendsto (fun t : ℝ ↦ Complex.cos (t : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
      simpa only [one_mul] using tendsto_cos_scale_ofReal 1
    have hprod := (hcos1.mul (tendsto_sin_scale_div_ofReal 2)).div
      (tendsto_cos_scale_ofReal 5) one_ne_zero
    rw [show (1 * (2 : ℂ)) / 1 = 2 by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_cos_five_ne_zero] with t ht hc5
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Pi.div_apply]
    field_simp [htC, hc5]
  have hlim_rhs : Filter.Tendsto
      (fun t : ℝ ↦ (ModularForm.eta (5 * τ) ^ 2 * theta2 (t : ℂ) τ *
          theta1 (2 * (t : ℂ)) τ /
        (2 * ModularForm.eta τ * theta2 (5 * (t : ℂ)) (5 * τ))) / (t : ℂ))
      (𝓝[≠] 0)
      (𝓝 (2 * (ModularForm.eta τ * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (5 * τ) ^ 3 /
        ModularForm.eta (10 * τ) ^ 2))) := by
    have hct2 : Filter.Tendsto (fun t : ℝ ↦ theta2 (t : ℂ) τ) (𝓝[≠] 0)
        (𝓝 (2 * ModularForm.eta (2 * τ) ^ 2 / ModularForm.eta τ)) := by
      simpa only [one_mul] using tendsto_theta2_eta_quot (c := 1) hτ
    have hct5 : Filter.Tendsto (fun t : ℝ ↦ theta2 (5 * (t : ℂ)) (5 * τ)) (𝓝[≠] 0)
        (𝓝 (2 * ModularForm.eta (10 * τ) ^ 2 / ModularForm.eta (5 * τ))) := by
      rw [show 10 * τ = 2 * (5 * τ) by ring]
      exact tendsto_theta2_eta_quot (c := 5) h5τ
    have hden_ne : 2 * ModularForm.eta (10 * τ) ^ 2 / ModularForm.eta (5 * τ) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 heta10)) heta5
    have hquot := ((hct2.div hct5 hden_ne).mul
      (tendsto_theta1_scale_div_ofReal (c := 2) hτ)).const_mul
      (ModularForm.eta (5 * τ) ^ 2 / (2 * ModularForm.eta τ))
    set e1 := ModularForm.eta τ
    set e2 := ModularForm.eta (2 * τ)
    set e5 := ModularForm.eta (5 * τ)
    set e10 := ModularForm.eta (10 * τ)
    have hval : (e5 ^ 2 / (2 * e1)) * (((2 * e2 ^ 2 / e1) / (2 * e10 ^ 2 / e5)) *
        (2 * (2 * e1 ^ 3))) = 2 * (e1 * e2 ^ 2 * e5 ^ 3 / e10 ^ 2) := by
      field_simp [heta1, heta2, heta5, heta10]
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Pi.div_apply]
    field_simp [htC]
  have hev : (fun t : ℝ ↦ (Complex.cos (t : ℂ) * Complex.sin (2 * (t : ℂ)) /
          Complex.cos (5 * (t : ℂ))) / (t : ℂ) +
        (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ))) / (t : ℂ)) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ ↦ (ModularForm.eta (5 * τ) ^ 2 * theta2 (t : ℂ) τ *
          theta1 (2 * (t : ℂ)) τ /
        (2 * ModularForm.eta τ * theta2 (5 * (t : ℂ)) (5 * τ))) / (t : ℂ)) := by
    filter_upwards [eventually_cos_five_ne_zero] with t hc5
    have hz_im : |(t : ℂ).im| < Real.pi * τ.im := by
      simpa [Complex.ofReal_im] using mul_pos Real.pi_pos hτ
    rw [← add_div, ramanujan_lambert_theta2_five hτ hz_im hc5]
  have hlim_eq := tendsto_nhds_unique ((hlim_trig.add hlim_sum).congr' hev) hlim_rhs
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  calc 2 * (1 + ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (((n + 1 : ℕ) : ℂ) * qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))))
      = 2 + 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ (n + 1) *
          (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)))) := by
        rw [mul_add, mul_one]; congr 1
        rw [← tsum_mul_left, ← tsum_mul_left]
        exact tsum_congr fun n ↦ by ring
    _ = 2 * (ModularForm.eta τ * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (5 * τ) ^ 3 /
          ModularForm.eta (10 * τ) ^ 2) := hlim_eq

private lemma sin_two_mul_nat_mul_pi_div_three (m : ℕ) :
    Complex.sin (2 * (m : ℂ) * (Real.pi / 3)) =
      ((Real.sqrt 3 : ℂ) / 2) * (jacobiSym (m : ℤ) 3 : ℂ) := by
  set q := m / 3; set r := m % 3
  have hmC : (m : ℂ) = 3 * (q : ℂ) + (r : ℂ) := by exact_mod_cast (Nat.div_add_mod m 3).symm
  have hr : r < 3 := Nat.mod_lt m (by decide)
  have hs_mod : Complex.sin (2 * (m : ℂ) * (Real.pi / 3)) =
      Complex.sin (2 * (r : ℂ) * (Real.pi / 3)) := by
    rw [hmC, show 2 * (3 * (q : ℂ) + (r : ℂ)) * (Real.pi / 3) =
      2 * (r : ℂ) * (Real.pi / 3) + (q : ℂ) * (2 * Real.pi) by ring,
      complex_sin_add_nat_mul_two_pi]
  have hj_mod : jacobiSym (m : ℤ) 3 = jacobiSym (r : ℤ) 3 := by
    rw [jacobiSym.mod_left (m : ℤ) 3]
    exact congrArg (fun x : ℤ ↦ jacobiSym x 3) (by exact_mod_cast (rfl : m % 3 = r))
  rw [hs_mod, hj_mod]
  have hs_pi3 : Complex.sin (Real.pi / 3) = (Real.sqrt 3 : ℂ) / 2 := by
    rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, ← Complex.ofReal_sin,
      Real.sin_pi_div_three]; push_cast; rfl
  interval_cases r
  · norm_num
  · have h23 : Complex.sin (2 * ((1 : ℕ) : ℂ) * (Real.pi / 3)) = Complex.sin (Real.pi / 3) := by
      rw [show 2 * ((1 : ℕ) : ℂ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
        Complex.sin_pi_sub]
    have hj1 : jacobiSym ((1 : ℕ) : ℤ) 3 = 1 := by norm_num
    rw [h23, hs_pi3, hj1, Int.cast_one, mul_one]
  · have h43 : Complex.sin (2 * ((2 : ℕ) : ℂ) * (Real.pi / 3)) = -Complex.sin (Real.pi / 3) := by
      rw [show 2 * ((2 : ℕ) : ℂ) * (Real.pi / 3) = (Real.pi / 3) + Real.pi by push_cast; ring,
        Complex.sin_add_pi]
    have hj2 : jacobiSym ((2 : ℕ) : ℤ) 3 = -1 := by norm_num
    rw [h43, hs_pi3, hj2, Int.cast_neg, Int.cast_one, mul_neg_one]

/-- Repaired modulo-$15$ alternating Lambert series identity: for $\mathrm{Im}\,\tau > 0$,
$$1 + \sum_{n=0}^{\infty} (-1)^{n+1} \left(\frac{n+1}{15}\right)\frac{q^{n+1}}{1 - q^{n+1}}
  = \frac{\eta(\tau)\,\eta(6\tau)\,\eta(10\tau)\,\eta(15\tau)}{\eta(2\tau)\,\eta(30\tau)}.$$ -/
theorem ramanujan_lambert_eta_quotient_fifteen {τ : ℂ} (hτ : 0 < τ.im) :
    1 + ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) =
      ModularForm.eta τ * ModularForm.eta (6 * τ) *
          ModularForm.eta (10 * τ) * ModularForm.eta (15 * τ) /
        (ModularForm.eta (2 * τ) * ModularForm.eta (30 * τ)) := by
  have h5τ : 0 < (5 * τ).im := im_nat_mul (by norm_num) hτ
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hz_im : |((Real.pi : ℂ) / 3).im| < Real.pi * τ.im := by
    simpa [Complex.ofReal_im] using mul_pos Real.pi_pos hτ
  have hcos_pi3 : Complex.cos (Real.pi / 3) = 1 / 2 := by
    rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, ← Complex.ofReal_cos,
      Real.cos_pi_div_three]; push_cast; rfl
  have hcos5 : Complex.cos (5 * ((Real.pi : ℂ) / 3)) = 1 / 2 := by
    rw [show 5 * ((Real.pi : ℂ) / 3) = -(Real.pi / 3) + 2 * Real.pi by ring,
      Complex.cos_add_two_pi, Complex.cos_neg, hcos_pi3]
  have hid := ramanujan_lambert_theta2_five hτ hz_im (by rw [hcos5]; norm_num)
  have hsin_pi3 : Complex.sin (2 * ((Real.pi : ℂ) / 3)) = (Real.sqrt 3 : ℂ) / 2 := by
    rw [show 2 * ((Real.pi : ℂ) / 3) = Real.pi - Real.pi / 3 by ring, Complex.sin_pi_sub,
      ← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, ← Complex.ofReal_sin,
      Real.sin_pi_div_three]; push_cast; rfl
  have htrig : Complex.cos (Real.pi / 3) * Complex.sin (2 * ((Real.pi : ℂ) / 3)) /
      Complex.cos (5 * ((Real.pi : ℂ) / 3)) = (Real.sqrt 3 : ℂ) / 2 := by
    rw [hcos_pi3, hcos5, hsin_pi3]; ring
  have hsum : (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 3))) =
      ((Real.sqrt 3 : ℂ) / 2) * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) *
        (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [sin_two_mul_nat_mul_pi_div_three (n + 1), show (15 : ℕ) = 5 * 3 by rfl,
      jacobiSym.mul_right, Int.cast_mul]; ring
  have hth1_2 : theta1 (2 * ((Real.pi : ℂ) / 3)) τ =
      (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) := by
    rw [show 2 * ((Real.pi : ℂ) / 3) = 2 * Real.pi / 3 by ring]
    exact theta1_two_pi_div_three_eq_eta hτ
  have hth2_5 : theta2 (5 * ((Real.pi : ℂ) / 3)) (5 * τ) =
      ModularForm.eta (5 * τ) ^ 2 * ModularForm.eta (30 * τ) /
        (ModularForm.eta (10 * τ) * ModularForm.eta (15 * τ)) := by
    rw [show 5 * ((Real.pi : ℂ) / 3) = -(Real.pi / 3) + Real.pi + Real.pi by ring,
      theta2_add_pi _ h5τ, theta2_add_pi _ h5τ, neg_neg, theta2_neg,
      theta2_pi_div_three_eq_eta h5τ, show 6 * (5 * τ) = 30 * τ by ring,
      show 2 * (5 * τ) = 10 * τ by ring, show 3 * (5 * τ) = 15 * τ by ring]
  rw [htrig, hsum, theta2_pi_div_three_eq_eta hτ, hth1_2, hth2_5] at hid
  apply mul_left_cancel₀ (div_ne_zero hsqrt3 two_ne_zero)
  set e1 := ModularForm.eta τ; set e2 := ModularForm.eta (2 * τ)
  set e3 := ModularForm.eta (3 * τ); set e5 := ModularForm.eta (5 * τ)
  set e6 := ModularForm.eta (6 * τ); set e10 := ModularForm.eta (10 * τ)
  set e15 := ModularForm.eta (15 * τ); set e30 := ModularForm.eta (30 * τ)
  have he1 : e1 ≠ 0 := eta_ne_zero hτ
  have he2 : e2 ≠ 0 := eta_ne_zero_nat_mul (k := 2) (by norm_num) hτ
  have he3 : e3 ≠ 0 := eta_ne_zero_nat_mul (k := 3) (by norm_num) hτ
  have he5 : e5 ≠ 0 := eta_ne_zero h5τ
  have he10 : e10 ≠ 0 := eta_ne_zero_nat_mul (k := 10) (by norm_num) hτ
  have he15 : e15 ≠ 0 := eta_ne_zero_nat_mul (k := 15) (by norm_num) hτ
  have he30 : e30 ≠ 0 := eta_ne_zero_nat_mul (k := 30) (by norm_num) hτ
  calc ((Real.sqrt 3 : ℂ) / 2) *
          (1 + ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
            (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))))
      = (Real.sqrt 3 : ℂ) / 2 + ((Real.sqrt 3 : ℂ) / 2) *
          ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
            (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) := by ring
    _ = e5 ^ 2 * (e1 ^ 2 * e6 / (e2 * e3)) * ((Real.sqrt 3 : ℂ) * e3) /
          (2 * e1 * (e5 ^ 2 * e30 / (e10 * e15))) := hid
    _ = ((Real.sqrt 3 : ℂ) / 2) * (e1 * e6 * e10 * e15 / (e2 * e30)) := by
        field_simp [he1, he2, he3, he5, he10, he15, he30]

/-- Repaired modulo-$5$ odd-index alternating Lambert series identity: for $\mathrm{Im}\,\tau > 0$,
$$1 + \sum_{n=0}^{\infty} (-1)^n \left(\frac{2n+1}{5}\right)\frac{q^{2n+1}}{1 - q^{2n+1}}
  = \frac{\eta(2\tau)\,\eta(4\tau)\,\eta(5\tau)\,\eta(10\tau)}{\eta(\tau)\,\eta(20\tau)}.$$ -/
theorem ramanujan_lambert_eta_quotient_twenty {τ : ℂ} (hτ : 0 < τ.im) :
    1 + ∑' n : ℕ, (-1 : ℂ) ^ n * (jacobiSym ((2 * n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (2 * n + 1) / (1 - qParam τ ^ (2 * n + 1))) =
      ModularForm.eta (2 * τ) * ModularForm.eta (4 * τ) *
          ModularForm.eta (5 * τ) * ModularForm.eta (10 * τ) /
        (ModularForm.eta τ * ModularForm.eta (20 * τ)) := by
  have h5τ : 0 < (5 * τ).im := im_nat_mul (by norm_num) hτ
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hz_im : |((Real.pi : ℂ) / 4).im| < Real.pi * τ.im := by
    simpa [Complex.ofReal_im] using mul_pos Real.pi_pos hτ
  have hcos_pi4 : Complex.cos (Real.pi / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, ← Complex.ofReal_cos,
      Real.cos_pi_div_four]; push_cast; rfl
  have hcos5 : Complex.cos (5 * ((Real.pi : ℂ) / 4)) = -((Real.sqrt 2 : ℂ) / 2) := by
    rw [show 5 * ((Real.pi : ℂ) / 4) = Real.pi / 4 + Real.pi by ring, Complex.cos_add_pi,
      hcos_pi4]
  have hid := ramanujan_lambert_theta2_five hτ hz_im
    (by rw [hcos5]; exact neg_ne_zero.mpr (div_ne_zero hsqrt2 two_ne_zero))
  have hsin_pi2 : Complex.sin (2 * ((Real.pi : ℂ) / 4)) = 1 := by
    rw [show 2 * ((Real.pi : ℂ) / 4) = Real.pi / 2 by ring, Complex.sin_pi_div_two]
  have htrig : Complex.cos (Real.pi / 4) * Complex.sin (2 * ((Real.pi : ℂ) / 4)) /
      Complex.cos (5 * ((Real.pi : ℂ) / 4)) = -1 := by
    rw [hcos_pi4, hsin_pi2, hcos5]; field_simp [hsqrt2]
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  let g : ℕ → ℂ := fun n ↦
    (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
      (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
      Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 4))
  have hg_sum : Summable g := by
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left
      (‖qParam τ‖ / (1 - ‖qParam τ‖))).of_norm_bounded fun n ↦ ?_
    dsimp only [g]
    have hsin_bd : ‖Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 4))‖ ≤ 1 := by
      rw [show 2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 4) =
          (((2 * ((n + 1 : ℕ) : ℝ) * (Real.pi / 4) : ℝ) : ℂ)) by push_cast; ring,
        ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have hq_bd : ‖(-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)))‖ ≤
        (1 / (1 - ‖qParam τ‖)) * ‖qParam τ‖ ^ (n + 1) := by
      rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact norm_jacobi_quot_le hτ ((n + 1 : ℕ) : ℤ) 5 (Nat.succ_pos n)
    rw [norm_mul]
    calc _ ≤ ((1 / (1 - ‖qParam τ‖)) * ‖qParam τ‖ ^ (n + 1)) * 1 :=
          mul_le_mul hq_bd hsin_bd (norm_nonneg _) (by positivity)
      _ = ‖qParam τ‖ / (1 - ‖qParam τ‖) * ‖qParam τ‖ ^ n := by rw [pow_succ']; ring
  have hg_grp : (∑' n : ℕ, g n) =
      -∑' k : ℕ, (-1 : ℂ) ^ k * (jacobiSym ((2 * k + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (2 * k + 1) / (1 - qParam τ ^ (2 * k + 1))) := by
    rw [← (hasSum_fin_mul_add_nat hg_sum.hasSum 2).tsum_eq, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, add_zero]
    have hodd : g (k * 2 + 1) = 0 := by
      dsimp only [g]
      have harg : 2 * ((k * 2 + 1 + 1 : ℕ) : ℂ) * (Real.pi / 4) =
          0 + ((k + 1 : ℕ) : ℂ) * Real.pi := by push_cast; ring
      rw [harg, complex_sin_add_nat_mul_pi, Complex.sin_zero, mul_zero, mul_zero]
    have heven : g (k * 2) =
        -((-1 : ℂ) ^ k * (jacobiSym ((2 * k + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (2 * k + 1) / (1 - qParam τ ^ (2 * k + 1)))) := by
      dsimp only [g]
      have harg : 2 * ((k * 2 + 1 : ℕ) : ℂ) * (Real.pi / 4) =
          Real.pi / 2 + (k : ℂ) * Real.pi := by push_cast; ring
      rw [harg, complex_sin_add_nat_mul_pi, Complex.sin_pi_div_two, mul_one,
        show k * 2 + 1 = 2 * k + 1 by ring, pow_succ, pow_mul,
        show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]; ring
    rw [hodd, heven, add_zero]
  have hth1_2 : theta1 (2 * ((Real.pi : ℂ) / 4)) τ =
      2 * ModularForm.eta (2 * τ) ^ 2 / ModularForm.eta τ := by
    rw [show 2 * ((Real.pi : ℂ) / 4) = 0 + Real.pi / 2 by ring, theta1_add_pi_div_two_all,
      theta2_zero_eq_eta hτ]
  have hth2_5 : theta2 (5 * ((Real.pi : ℂ) / 4)) (5 * τ) =
      -((Real.sqrt 2 : ℂ) * ModularForm.eta (5 * τ) * ModularForm.eta (20 * τ) /
        ModularForm.eta (10 * τ)) := by
    rw [show 5 * ((Real.pi : ℂ) / 4) = Real.pi / 4 + Real.pi by ring, theta2_add_pi _ h5τ,
      theta2_pi_div_four_eq_eta h5τ, show 4 * (5 * τ) = 20 * τ by ring,
      show 2 * (5 * τ) = 10 * τ by ring]
  change Complex.cos (Real.pi / 4) * Complex.sin (2 * ((Real.pi : ℂ) / 4)) /
      Complex.cos (5 * ((Real.pi : ℂ) / 4)) + ∑' n : ℕ, g n = _ at hid
  rw [htrig, hg_grp, theta2_pi_div_four_eq_eta hτ, hth1_2, hth2_5] at hid
  set e1 := ModularForm.eta τ; set e2 := ModularForm.eta (2 * τ)
  set e4 := ModularForm.eta (4 * τ); set e5 := ModularForm.eta (5 * τ)
  set e10 := ModularForm.eta (10 * τ); set e20 := ModularForm.eta (20 * τ)
  have he1 : e1 ≠ 0 := eta_ne_zero hτ
  have he2 : e2 ≠ 0 := eta_ne_zero_nat_mul (k := 2) (by norm_num) hτ
  have he5 : e5 ≠ 0 := eta_ne_zero h5τ
  have he10 : e10 ≠ 0 := eta_ne_zero_nat_mul (k := 10) (by norm_num) hτ
  have he20 : e20 ≠ 0 := eta_ne_zero_nat_mul (k := 20) (by norm_num) hτ
  have hrhs_simp : e5 ^ 2 * ((Real.sqrt 2 : ℂ) * e1 * e4 / e2) * (2 * e2 ^ 2 / e1) /
        (2 * e1 * (-((Real.sqrt 2 : ℂ) * e5 * e20 / e10))) =
      -(e2 * e4 * e5 * e10 / (e1 * e20)) := by
    field_simp [he1, he2, he5, he10, he20, hsqrt2]
  rw [hrhs_simp] at hid
  linear_combination -hid

/-! ### 4. Shifted $5\tau$ Lambert Identity, Mod-3 Specialization, and $\eta^3$ Limit -/

/-- Shifted second modulo-$5$ Lambert series identity with $\theta_2$: for $\mathrm{Im}\,\tau > 0$,
$|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$, and $\theta_2(z \mid \tau) \neq 0$,
$$\sum_{n=0}^{\infty} (-1)^n \frac{q^{n+1} - q^{2(n+1)} - q^{3(n+1)} + q^{4(n+1)}}{1 - q^{5(n+1)}}
    \sin(2(n+1)z)
  = \frac{\eta(\tau)^2\,\theta_2(z \mid 5\tau)\,\theta_1(2z \mid 5\tau)}
         {2\,\eta(5\tau)\,\theta_2(z \mid \tau)}.$$ -/
theorem ramanujan_lambert_theta2_five_tau {z τ : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (htheta2 : theta2 z τ ≠ 0) :
    (∑' n : ℕ, (-1 : ℂ) ^ n *
        ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1)))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z)) =
      ModularForm.eta τ ^ 2 * theta2 z (5 * τ) * theta1 (2 * z) (5 * τ) /
        (2 * ModularForm.eta (5 * τ) * theta2 z τ) := by
  have h5τ : 0 < (5 * τ).im := im_nat_mul (by norm_num) hτ
  have hw_im : |(z + Real.pi / 2).im| < Real.pi * τ.im := by
    simpa [Complex.add_im, Complex.ofReal_im] using hz_im
  have hw_lat : z + Real.pi / 2 ∉ periodLattice τ := by
    rw [← theta1_eq_zero_iff _ hτ, theta1_add_pi_div_two_all]; exact htheta2
  have hid := ramanujan_lambert_theta1_five_tau hτ hw_im hw_lat
  have htsum : (∑' n : ℕ,
        (qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (z + Real.pi / 2))) =
      -∑' n : ℕ, (-1 : ℂ) ^ n *
        ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1)))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [show 2 * ((n + 1 : ℕ) : ℂ) * (z + Real.pi / 2) =
        2 * ((n + 1 : ℕ) : ℂ) * z + ((n + 1 : ℕ) : ℂ) * Real.pi by ring,
      complex_sin_add_nat_mul_pi, pow_succ]; ring
  have hth2 : theta1 (2 * (z + Real.pi / 2)) (5 * τ) = -theta1 (2 * z) (5 * τ) := by
    rw [show 2 * (z + Real.pi / 2) = 2 * z + Real.pi by ring, theta1_add_pi _ h5τ]
  rw [htsum, theta1_add_pi_div_two_all, hth2, theta1_add_pi_div_two_all] at hid
  linear_combination -hid

/-- Modulo-$3$ character specialization of the $5\tau$ Lambert series identity: for
$\mathrm{Im}\,\tau > 0$,
$$\sum_{n=0}^{\infty} (-1)^n \left(\frac{n+1}{3}\right)
  \frac{q^{n+1} - q^{2(n+1)} - q^{3(n+1)} + q^{4(n+1)}}{1 - q^{5(n+1)}}
  = \frac{\eta(2\tau)\,\eta(3\tau)\,\eta(5\tau)\,\eta(30\tau)}{\eta(6\tau)\,\eta(10\tau)}.$$ -/
theorem ramanujan_lambert_mod5_char_three_eta {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
        ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1))))) =
      ModularForm.eta (2 * τ) * ModularForm.eta (3 * τ) *
          ModularForm.eta (5 * τ) * ModularForm.eta (30 * τ) /
        (ModularForm.eta (6 * τ) * ModularForm.eta (10 * τ)) := by
  have h5τ : 0 < (5 * τ).im := im_nat_mul (by norm_num) hτ
  set e1 := ModularForm.eta τ; set e2 := ModularForm.eta (2 * τ)
  set e3 := ModularForm.eta (3 * τ); set e5 := ModularForm.eta (5 * τ)
  set e6 := ModularForm.eta (6 * τ); set e10 := ModularForm.eta (10 * τ)
  set e15 := ModularForm.eta (15 * τ); set e30 := ModularForm.eta (30 * τ)
  have he1 : e1 ≠ 0 := eta_ne_zero hτ
  have he2 : e2 ≠ 0 := eta_ne_zero_nat_mul (k := 2) (by norm_num) hτ
  have he3 : e3 ≠ 0 := eta_ne_zero_nat_mul (k := 3) (by norm_num) hτ
  have he5 : e5 ≠ 0 := eta_ne_zero h5τ
  have he6 : e6 ≠ 0 := eta_ne_zero_nat_mul (k := 6) (by norm_num) hτ
  have he10 : e10 ≠ 0 := eta_ne_zero_nat_mul (k := 10) (by norm_num) hτ
  have he15 : e15 ≠ 0 := eta_ne_zero_nat_mul (k := 15) (by norm_num) hτ
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hth2_1 := theta2_pi_div_three_eq_eta hτ
  have hth2_ne : theta2 (Real.pi / 3) τ ≠ 0 := by
    rw [hth2_1]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 he1) he6) (mul_ne_zero he2 he3)
  have hz_im : |((Real.pi : ℂ) / 3).im| < Real.pi * τ.im := by
    simpa [Complex.ofReal_im] using mul_pos Real.pi_pos hτ
  have hid := ramanujan_lambert_theta2_five_tau hτ hz_im hth2_ne
  have hsum : (∑' n : ℕ, (-1 : ℂ) ^ n *
        ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1)))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 3))) =
      ((Real.sqrt 3 : ℂ) / 2) * ∑' n : ℕ, (-1 : ℂ) ^ n *
        (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
        ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1)))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [sin_two_mul_nat_mul_pi_div_three (n + 1)]; ring
  have hth2_5 : theta2 (Real.pi / 3) (5 * τ) = e5 ^ 2 * e30 / (e10 * e15) := by
    rw [theta2_pi_div_three_eq_eta h5τ, show 6 * (5 * τ) = 30 * τ by ring,
      show 2 * (5 * τ) = 10 * τ by ring, show 3 * (5 * τ) = 15 * τ by ring]
  have hth1_5 : theta1 (2 * ((Real.pi : ℂ) / 3)) (5 * τ) = (Real.sqrt 3 : ℂ) * e15 := by
    rw [show 2 * ((Real.pi : ℂ) / 3) = 2 * Real.pi / 3 by ring,
      theta1_two_pi_div_three_eq_eta h5τ, show 3 * (5 * τ) = 15 * τ by ring]
  rw [hsum, hth2_1, hth2_5, hth1_5] at hid
  apply mul_left_cancel₀ (div_ne_zero hsqrt3 two_ne_zero)
  calc ((Real.sqrt 3 : ℂ) / 2) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
            ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
                qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
              (1 - qParam τ ^ (5 * (n + 1)))))
      = e1 ^ 2 * (e5 ^ 2 * e30 / (e10 * e15)) * ((Real.sqrt 3 : ℂ) * e15) /
          (2 * e5 * (e1 ^ 2 * e6 / (e2 * e3))) := hid
    _ = ((Real.sqrt 3 : ℂ) / 2) * (e2 * e3 * e5 * e30 / (e6 * e10)) := by
        field_simp [he1, he2, he3, he5, he6, he10, he15]

/-- Repaired alternating $5\tau$ Lambert series limit as $z \to 0$: for $\mathrm{Im}\,\tau > 0$,
$$\sum_{n=0}^{\infty} (-1)^n (n+1)
  \frac{q^{n+1} - q^{2(n+1)} - q^{3(n+1)} + q^{4(n+1)}}{1 - q^{5(n+1)}}
  = \frac{\eta(\tau)^3\,\eta(5\tau)\,\eta(10\tau)^2}{\eta(2\tau)^2}.$$ -/
theorem ramanujan_lambert_mod5_eta_cube {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * ((n + 1 : ℕ) : ℂ) *
        ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1))))) =
      ModularForm.eta τ ^ 3 * ModularForm.eta (5 * τ) *
          ModularForm.eta (10 * τ) ^ 2 /
        ModularForm.eta (2 * τ) ^ 2 := by
  have h5τ : 0 < (5 * τ).im := im_nat_mul (by norm_num) hτ
  have heta5 : ModularForm.eta (5 * τ) ≠ 0 := eta_ne_zero h5τ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hc_bd : ∀ n : ℕ,
      ‖(-1 : ℂ) ^ n * ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
          qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
        (1 - qParam τ ^ (5 * (n + 1))))‖ ≤
        (4 / (1 - ‖qParam τ‖)) * ‖qParam τ‖ ^ (n + 1) := fun n ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_mod5_quot_le hτ n
  have hlim_lhs := tendsto_tsum_mul_sin_div_ofReal
    (div_nonneg (by norm_num) (sub_nonneg.mpr hq.le)) (norm_nonneg _) hq hc_bd
  have hlim_rhs : Filter.Tendsto
      (fun t : ℝ ↦ (ModularForm.eta τ ^ 2 * theta2 (t : ℂ) (5 * τ) *
          theta1 (2 * (t : ℂ)) (5 * τ) /
        (2 * ModularForm.eta (5 * τ) * theta2 (t : ℂ) τ)) / (t : ℂ))
      (𝓝[≠] 0)
      (𝓝 (2 * (ModularForm.eta τ ^ 3 * ModularForm.eta (5 * τ) *
        ModularForm.eta (10 * τ) ^ 2 / ModularForm.eta (2 * τ) ^ 2))) := by
    have hct5 : Filter.Tendsto (fun t : ℝ ↦ theta2 (t : ℂ) (5 * τ)) (𝓝[≠] 0)
        (𝓝 (2 * ModularForm.eta (10 * τ) ^ 2 / ModularForm.eta (5 * τ))) := by
      rw [show 10 * τ = 2 * (5 * τ) by ring]
      simpa only [one_mul] using tendsto_theta2_eta_quot (c := 1) h5τ
    have hct1 : Filter.Tendsto (fun t : ℝ ↦ theta2 (t : ℂ) τ) (𝓝[≠] 0)
        (𝓝 (2 * ModularForm.eta (2 * τ) ^ 2 / ModularForm.eta τ)) := by
      simpa only [one_mul] using tendsto_theta2_eta_quot (c := 1) hτ
    have hden_ne : 2 * ModularForm.eta (5 * τ) *
        (2 * ModularForm.eta (2 * τ) ^ 2 / ModularForm.eta τ) ≠ 0 := by
      rw [← theta2_zero_eq_eta hτ]
      exact mul_ne_zero (mul_ne_zero two_ne_zero heta5) (theta2_zero_ne_zero hτ)
    have hquot := ((hct5.mul (tendsto_theta1_scale_div_ofReal (c := 2) h5τ)).div
      (hct1.const_mul (2 * ModularForm.eta (5 * τ))) hden_ne).const_mul (ModularForm.eta τ ^ 2)
    set e1 := ModularForm.eta τ; set e2 := ModularForm.eta (2 * τ)
    set e5 := ModularForm.eta (5 * τ); set e10 := ModularForm.eta (10 * τ)
    have he1 : e1 ≠ 0 := eta_ne_zero hτ
    have he2 : e2 ≠ 0 := eta_ne_zero_nat_mul (k := 2) (by norm_num) hτ
    have he10 : e10 ≠ 0 := eta_ne_zero_nat_mul (k := 10) (by norm_num) hτ
    have hval : e1 ^ 2 * ((2 * e10 ^ 2 / e5 * (2 * (2 * e5 ^ 3))) /
        (2 * e5 * (2 * e2 ^ 2 / e1))) = 2 * (e1 ^ 3 * e5 * e10 ^ 2 / e2 ^ 2) := by
      field_simp [he1, he2, heta5, he10]
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Pi.div_apply]; field_simp [htC]
  have hev_theta2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, theta2 (t : ℂ) τ ≠ 0 := by
    have hct : ContinuousAt (fun t : ℝ ↦ theta2 (t : ℂ) τ) 0 :=
      ((differentiable_theta2 hτ).continuous.comp Complex.continuous_ofReal).continuousAt
    exact nhdsWithin_le_nhds (hct.eventually_ne (theta2_zero_ne_zero hτ))
  have hev : (fun t : ℝ ↦
        (∑' n : ℕ, (-1 : ℂ) ^ n *
          ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
              qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
            (1 - qParam τ ^ (5 * (n + 1)))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ))) / (t : ℂ)) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ ↦ (ModularForm.eta τ ^ 2 * theta2 (t : ℂ) (5 * τ) *
          theta1 (2 * (t : ℂ)) (5 * τ) /
        (2 * ModularForm.eta (5 * τ) * theta2 (t : ℂ) τ)) / (t : ℂ)) := by
    filter_upwards [hev_theta2] with t ht2
    have hz_im : |(t : ℂ).im| < Real.pi * τ.im := by
      simpa [Complex.ofReal_im] using mul_pos Real.pi_pos hτ
    rw [ramanujan_lambert_theta2_five_tau hτ hz_im ht2]
  have hlim_eq := tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  have hrew : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ n *
        ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1)))))) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * ((n + 1 : ℕ) : ℂ) *
        ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1)))) := tsum_congr fun _ ↦ by ring
  rw [hrew] at hlim_eq
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hlim_eq

/-! ### 5. Source-Erratum Counterexamples at $\tau = i$ -/

private lemma qParam_I_eq_ofReal :
    qParam Complex.I = ((Real.exp (-2 * Real.pi) : ℝ) : ℂ) := by
  rw [qParam_def, Complex.ofReal_exp]
  congr 1; push_cast; linear_combination (2 * (Real.pi : ℂ)) * Complex.I_sq

private lemma exp_neg_two_pi_lt : Real.exp (-2 * Real.pi) < 1 / 400 := by
  have hpi : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp6 : (400 : ℝ) < Real.exp 6 := by
    calc (400 : ℝ) < (2.7182818283 : ℝ) ^ 6 := by norm_num
      _ < (Real.exp 1) ^ 6 := by gcongr
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp2pi : (400 : ℝ) < Real.exp (2 * Real.pi) :=
    hexp6.trans (Real.exp_lt_exp.mpr hpi)
  rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using hexp2pi)

private lemma inv_one_sub_exp_neg_two_pi_le :
    (1 - Real.exp (-2 * Real.pi))⁻¹ ≤ 2 :=
  inv_le_of_inv_le₀ (by norm_num) (by linarith [exp_neg_two_pi_lt])

private lemma norm_sign_jacobi_real (k : ℕ) (a : ℤ) (b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖(-1 : ℂ) ^ k * (jacobiSym a b : ℂ) * (x : ℂ)‖ ≤ x := by
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hx]
  exact mul_le_of_le_one_left hx (norm_jacobiSym_le_one a b)

private lemma tail_add_two_bound {d : ℕ → ℂ} {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1 / 2) (hsd : Summable fun n : ℕ ↦ ‖d n‖)
    (hbd : ∀ m : ℕ, ‖d (m + 2)‖ ≤ A * (((m : ℝ) + 2) * r ^ m)) :
    (∑' m : ℕ, ‖d (m + 2)‖) ≤ 8 * A := by
  have hrlt : r < 1 := by linarith
  have hnr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hrlt
  have hsm : Summable fun m : ℕ ↦ (m : ℝ) * r ^ m := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnr
  have hsg : Summable fun m : ℕ ↦ (2 : ℝ) * r ^ m :=
    (summable_geometric_of_lt_one hr0 hrlt).mul_left 2
  have hrew : (fun m : ℕ ↦ ((m : ℝ) + 2) * r ^ m) =
      fun m : ℕ ↦ (m : ℝ) * r ^ m + 2 * r ^ m := by ext m; ring
  have hmaj : Summable fun m : ℕ ↦ A * (((m : ℝ) + 2) * r ^ m) :=
    ((hsm.add hsg).congr fun m : ℕ ↦ by ring).mul_left A
  have hle := Summable.tsum_le_tsum hbd ((summable_nat_add_iff 2).mpr hsd) hmaj
  rw [tsum_mul_left, hrew, hsm.tsum_add hsg, tsum_mul_left,
    tsum_geometric_of_lt_one hr0 hrlt,
    (hasSum_coe_mul_geometric_of_norm_lt_one hnr).tsum_eq] at hle
  have hden : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  have hsq : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
  have h1 : r / (1 - r) ^ 2 ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2 : 2 * (1 - r)⁻¹ ≤ 4 := by
    have : (1 - r)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  exact hle.trans (by nlinarith)

private lemma contr_tsum_diff_dom {a b d : ℕ → ℂ} {C0 C1 : ℝ}
    (hab : ∀ n, a n + d n = b n) (hsa : Summable a) (hsd : Summable fun n ↦ ‖d n‖)
    (hd0 : d 0 = 0) (heq : 1 + ∑' n, b n = 1 + ∑' n, a n)
    (h1 : C0 ≤ ‖d 1‖) (htail : (∑' m : ℕ, ‖d (m + 2)‖) ≤ C1) (hlt : C1 < C0) : False := by
  have hsd' : Summable d := hsd.of_norm
  have hsb : Summable b := (hsa.add hsd').congr hab
  have hdiff : (∑' n : ℕ, d n) = 0 := by
    have hba : (fun n ↦ b n - a n) = d := by ext n; rw [← hab n]; ring
    rw [← hba, hsb.tsum_sub hsa, add_left_cancel heq, sub_self]
  have hsplit := hsd'.tsum_eq_zero_add
  rw [hdiff, hd0, zero_add, ((summable_nat_add_iff 1).mpr hsd').tsum_eq_zero_add] at hsplit
  have hd1 : d 1 = -∑' m : ℕ, d (m + 2) := eq_neg_of_add_eq_zero_left hsplit.symm
  have hle : ‖d 1‖ ≤ ∑' m : ℕ, ‖d (m + 2)‖ := by
    rw [hd1, norm_neg]
    exact norm_tsum_le_tsum_norm ((summable_nat_add_iff 2).mpr hsd)
  linarith

/-- Counterexample at $\tau = i$ showing that the printed modulo-$15$ Lambert series with the
extraneous factor $n+1$ inside the summand does not equal the $\eta$-quotient. -/
theorem kiepert_eqn13_source_counterexample :
    0 < Complex.I.im ∧
      1 + ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
            (((n + 1 : ℕ) : ℂ) * qParam Complex.I ^ (n + 1) /
              (1 - qParam Complex.I ^ (n + 1))) ≠
        ModularForm.eta Complex.I * ModularForm.eta (6 * Complex.I) *
            ModularForm.eta (10 * Complex.I) * ModularForm.eta (15 * Complex.I) /
          (ModularForm.eta (2 * Complex.I) * ModularForm.eta (30 * Complex.I)) := by
  have hI : 0 < Complex.I.im := by simp
  refine ⟨hI, fun heq ↦ ?_⟩
  set qR : ℝ := Real.exp (-2 * Real.pi)
  have hqI : qParam Complex.I = (qR : ℂ) := qParam_I_eq_ofReal
  have hqR_pos : 0 < qR := Real.exp_pos _
  have hqR_lt : qR < 1 / 400 := exp_neg_two_pi_lt
  have hqR_lt1 : qR < 1 := hqR_lt.trans (by norm_num)
  have hden_pos : 0 < 1 - qR := sub_pos.mpr hqR_lt1
  let a : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
    (qParam Complex.I ^ (n + 1) / (1 - qParam Complex.I ^ (n + 1)))
  let b : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
    (((n + 1 : ℕ) : ℂ) * qParam Complex.I ^ (n + 1) / (1 - qParam Complex.I ^ (n + 1)))
  let d : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
    ((n : ℂ) * qParam Complex.I ^ (n + 1) / (1 - qParam Complex.I ^ (n + 1)))
  have hnorm_d : ∀ n : ℕ, ‖d n‖ ≤ (n : ℝ) * qR ^ (n + 1) / (1 - qR) := fun n ↦ by
    have hden_le : 1 - qR ≤ 1 - qR ^ (n + 1) := by
      have : qR ^ (n + 1) ≤ qR := pow_le_of_le_one hqR_pos.le hqR_lt1.le (Nat.succ_ne_zero n)
      linarith
    have hd_eq : d n = (-1 : ℂ) ^ (n + 1) * (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
        (((n : ℝ) * qR ^ (n + 1) / (1 - qR ^ (n + 1)) : ℝ) : ℂ) := by
      dsimp only [d]; rw [hqI]; push_cast; rfl
    rw [hd_eq]
    have hnn : 0 ≤ (n : ℝ) * qR ^ (n + 1) / (1 - qR ^ (n + 1)) :=
      div_nonneg (by positivity) (sub_nonneg.mpr (by linarith))
    exact (norm_sign_jacobi_real _ _ _ hnn).trans
      (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
  have hsum_d_norm : Summable fun n : ℕ ↦ ‖d n‖ := by
    have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * qR ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_of_nonneg hqR_pos.le]; exact hqR_lt1)
    exact ((hs1.mul_left (qR / (1 - qR))).congr fun n ↦ by
      rw [pow_succ']; ring).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_d
  have hsum_a : Summable a := by
    refine ((summable_geometric_of_lt_one hqR_pos.le hqR_lt1).mul_left
      (qR / (1 - qR))).of_norm_bounded fun n ↦ ?_
    have ha_eq : ‖a n‖ = ‖(jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
        (qParam Complex.I ^ (n + 1) / (1 - qParam Complex.I ^ (n + 1)))‖ := by
      dsimp only [a]; rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [ha_eq]
    refine (norm_jacobi_quot_le hI ((n + 1 : ℕ) : ℤ) 15 (Nat.succ_pos n)).trans_eq ?_
    rw [hqI, Complex.norm_real, Real.norm_of_nonneg hqR_pos.le, pow_succ']; ring
  have hd1_norm : qR ^ 2 ≤ ‖d 1‖ := by
    have hj2 : jacobiSym ((2 : ℕ) : ℤ) 15 = 1 := by norm_num
    have hd1 : d 1 = ((qR ^ 2 / (1 - qR ^ 2) : ℝ) : ℂ) := by
      dsimp only [d]
      rw [show (1 + 1 : ℕ) = 2 by rfl, hj2, Int.cast_one, Nat.cast_one,
        show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul, one_mul, hqI]; push_cast; ring
    have hden2 : 0 < 1 - qR ^ 2 := sub_pos.mpr (pow_lt_one₀ hqR_pos.le hqR_lt1 two_ne_zero)
    rw [hd1, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg qR) hden2.le)]
    exact le_div_self (sq_nonneg qR) hden2 (by linarith [sq_nonneg qR])
  have htail_bound : (∑' m : ℕ, ‖d (m + 2)‖) ≤ 16 * qR ^ 3 := by
    have hbd := tail_add_two_bound (A := qR ^ 3 / (1 - qR))
      (div_nonneg (pow_nonneg hqR_pos.le 3) hden_pos.le) hqR_pos.le (by linarith) hsum_d_norm
      fun m ↦ (hnorm_d (m + 2)).trans_eq (by
        push_cast; rw [show m + 2 + 1 = m + 3 by ring, pow_add]; ring)
    have hfac : qR ^ 3 / (1 - qR) ≤ 2 * qR ^ 3 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left inv_one_sub_exp_neg_two_pi_le (by positivity)).trans_eq
        (by ring)
    linarith
  have hlt : 16 * qR ^ 3 < qR ^ 2 := by
    have : 16 * qR < 1 := by linarith
    nlinarith [sq_pos_of_pos hqR_pos]
  exact contr_tsum_diff_dom (fun n ↦ by dsimp only [a, b, d]; push_cast; ring)
    hsum_a hsum_d_norm (by simp [d]) (heq.trans (ramanujan_lambert_eta_quotient_fifteen hI).symm)
    hd1_norm htail_bound hlt

/-- Counterexample at $\tau = i$ showing that the printed odd-index modulo-$5$ Lambert series with
the extraneous factor $2n+1$ inside the summand does not equal the $\eta$-quotient. -/
theorem kiepert_eqn14_source_counterexample :
    0 < Complex.I.im ∧
      1 + ∑' n : ℕ, (-1 : ℂ) ^ n * (jacobiSym ((2 * n + 1 : ℕ) : ℤ) 5 : ℂ) *
            (((2 * n + 1 : ℕ) : ℂ) * qParam Complex.I ^ (2 * n + 1) /
              (1 - qParam Complex.I ^ (2 * n + 1))) ≠
        ModularForm.eta (2 * Complex.I) * ModularForm.eta (4 * Complex.I) *
            ModularForm.eta (5 * Complex.I) * ModularForm.eta (10 * Complex.I) /
          (ModularForm.eta Complex.I * ModularForm.eta (20 * Complex.I)) := by
  have hI : 0 < Complex.I.im := by simp
  refine ⟨hI, fun heq ↦ ?_⟩
  set qR : ℝ := Real.exp (-2 * Real.pi)
  have hqI : qParam Complex.I = (qR : ℂ) := qParam_I_eq_ofReal
  have hqR_pos : 0 < qR := Real.exp_pos _
  have hqR_lt : qR < 1 / 400 := exp_neg_two_pi_lt
  have hqR_lt1 : qR < 1 := hqR_lt.trans (by norm_num)
  have hq2_lt1 : qR ^ 2 < 1 := pow_lt_one₀ hqR_pos.le hqR_lt1 two_ne_zero
  have hden_pos : 0 < 1 - qR := sub_pos.mpr hqR_lt1
  let a : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (jacobiSym ((2 * n + 1 : ℕ) : ℤ) 5 : ℂ) *
    (qParam Complex.I ^ (2 * n + 1) / (1 - qParam Complex.I ^ (2 * n + 1)))
  let b : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (jacobiSym ((2 * n + 1 : ℕ) : ℤ) 5 : ℂ) *
    (((2 * n + 1 : ℕ) : ℂ) * qParam Complex.I ^ (2 * n + 1) / (1 - qParam Complex.I ^ (2 * n + 1)))
  let d : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (jacobiSym ((2 * n + 1 : ℕ) : ℤ) 5 : ℂ) *
    (((2 * n : ℕ) : ℂ) * qParam Complex.I ^ (2 * n + 1) / (1 - qParam Complex.I ^ (2 * n + 1)))
  have hnorm_d : ∀ n : ℕ, ‖d n‖ ≤ 2 * (n : ℝ) * qR ^ (2 * n + 1) / (1 - qR) := fun n ↦ by
    have hden_le : 1 - qR ≤ 1 - qR ^ (2 * n + 1) := by
      have : qR ^ (2 * n + 1) ≤ qR := pow_le_of_le_one hqR_pos.le hqR_lt1.le (by omega)
      linarith
    have hd_eq : d n = (-1 : ℂ) ^ n * (jacobiSym ((2 * n + 1 : ℕ) : ℤ) 5 : ℂ) *
        ((2 * (n : ℝ) * qR ^ (2 * n + 1) / (1 - qR ^ (2 * n + 1)) : ℝ) : ℂ) := by
      dsimp only [d]; rw [hqI]; push_cast; rfl
    rw [hd_eq]
    have hnn : 0 ≤ 2 * (n : ℝ) * qR ^ (2 * n + 1) / (1 - qR ^ (2 * n + 1)) :=
      div_nonneg (by positivity) (sub_nonneg.mpr (by linarith))
    exact (norm_sign_jacobi_real _ _ _ hnn).trans
      (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
  have hsum_d_norm : Summable fun n : ℕ ↦ ‖d n‖ := by
    have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * (qR ^ 2) ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_of_nonneg (sq_nonneg qR)]; exact hq2_lt1)
    exact ((hs1.mul_left (2 * qR / (1 - qR))).congr fun n ↦ by
      rw [← pow_mul, pow_succ]; ring).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_d
  have hsum_a : Summable a := by
    refine ((summable_geometric_of_lt_one (sq_nonneg qR) hq2_lt1).mul_left
      (qR / (1 - qR))).of_norm_bounded fun n ↦ ?_
    have ha_eq : ‖a n‖ = ‖(jacobiSym ((2 * n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam Complex.I ^ (2 * n + 1) / (1 - qParam Complex.I ^ (2 * n + 1)))‖ := by
      dsimp only [a]; rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [ha_eq]
    refine (norm_jacobi_quot_le hI ((2 * n + 1 : ℕ) : ℤ) 5 (Nat.succ_pos (2 * n))).trans_eq ?_
    rw [hqI, Complex.norm_real, Real.norm_of_nonneg hqR_pos.le, pow_succ, ← pow_mul, mul_comm 2 n]
    ring
  have hd1_norm : 2 * qR ^ 3 ≤ ‖d 1‖ := by
    have hj3 : jacobiSym ((3 : ℕ) : ℤ) 5 = -1 := by norm_num
    have hd1 : d 1 = ((2 * qR ^ 3 / (1 - qR ^ 3) : ℝ) : ℂ) := by
      dsimp only [d]; rw [show 2 * 1 + 1 = 3 by rfl, show 2 * 1 = 2 by rfl]
      simp only [hj3, Int.cast_neg, Int.cast_one, pow_one, neg_mul, one_mul, neg_neg]
      rw [hqI]; push_cast; ring
    have hden3 : 0 < 1 - qR ^ 3 := sub_pos.mpr (pow_lt_one₀ hqR_pos.le hqR_lt1 (by norm_num))
    rw [hd1, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) hden3.le)]
    exact le_div_self (by positivity) hden3 (by linarith [pow_nonneg hqR_pos.le 3])
  have htail_bound : (∑' m : ℕ, ‖d (m + 2)‖) ≤ 32 * qR ^ 5 := by
    have hbd := tail_add_two_bound (A := 2 * qR ^ 5 / (1 - qR))
      (div_nonneg (by positivity) hden_pos.le) (sq_nonneg qR) (by nlinarith) hsum_d_norm
      fun m ↦ (hnorm_d (m + 2)).trans_eq (by
        push_cast; rw [show 2 * (m + 2) + 1 = 2 * m + 5 by ring, pow_add, ← pow_mul, mul_comm 2 m]
        ring)
    have hfac : 2 * qR ^ 5 / (1 - qR) ≤ 4 * qR ^ 5 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left inv_one_sub_exp_neg_two_pi_le (by positivity)).trans_eq
        (by ring)
    linarith
  have hlt : 32 * qR ^ 5 < 2 * qR ^ 3 := by
    have : 16 * qR ^ 2 < 1 := by nlinarith
    have hq3 : 0 < qR ^ 3 := pow_pos hqR_pos 3
    nlinarith
  exact contr_tsum_diff_dom (fun n ↦ by dsimp only [a, b, d]; push_cast; ring)
    hsum_a hsum_d_norm (by simp [d]) (heq.trans (ramanujan_lambert_eta_quotient_twenty hI).symm)
    hd1_norm htail_bound hlt

/-- Counterexample at $\tau = i$ showing that the printed right-hand numerator $\eta(2\tau)^3$
does not equal the alternating $5\tau$ Lambert series. -/
theorem kiepert_eqn17_source_counterexample :
    0 < Complex.I.im ∧
      (∑' n : ℕ, (-1 : ℂ) ^ n * ((n + 1 : ℕ) : ℂ) *
          ((qParam Complex.I ^ (n + 1) - qParam Complex.I ^ (2 * (n + 1)) -
              qParam Complex.I ^ (3 * (n + 1)) + qParam Complex.I ^ (4 * (n + 1))) /
            (1 - qParam Complex.I ^ (5 * (n + 1))))) ≠
        ModularForm.eta (2 * Complex.I) ^ 3 * ModularForm.eta (5 * Complex.I) *
            ModularForm.eta (10 * Complex.I) ^ 2 /
          ModularForm.eta (2 * Complex.I) ^ 2 := by
  have hI : 0 < Complex.I.im := by simp
  have h2I : 0 < (2 * Complex.I).im := im_nat_mul (by norm_num) hI
  have heta1 : ModularForm.eta Complex.I ≠ 0 := eta_ne_zero hI
  refine ⟨hI, fun heq ↦ ?_⟩
  have hcube : ModularForm.eta Complex.I ^ 3 = ModularForm.eta (2 * Complex.I) ^ 3 := by
    set e1 := ModularForm.eta Complex.I; set e2 := ModularForm.eta (2 * Complex.I)
    set e5 := ModularForm.eta (5 * Complex.I); set e10 := ModularForm.eta (10 * Complex.I)
    have he2 : e2 ≠ 0 := eta_ne_zero h2I
    have he5 : e5 ≠ 0 := eta_ne_zero_nat_mul (k := 5) (by norm_num) hI
    have he10 : e10 ≠ 0 := eta_ne_zero_nat_mul (k := 10) (by norm_num) hI
    have h0 : e1 ^ 3 * e5 * e10 ^ 2 / e2 ^ 2 = e2 ^ 3 * e5 * e10 ^ 2 / e2 ^ 2 :=
      (ramanujan_lambert_mod5_eta_cube hI).symm.trans heq
    calc e1 ^ 3 = (e1 ^ 3 * e5 * e10 ^ 2 / e2 ^ 2) * (e2 ^ 2 / (e5 * e10 ^ 2)) := by
          field_simp [he2, he5, he10]
      _ = (e2 ^ 3 * e5 * e10 ^ 2 / e2 ^ 2) * (e2 ^ 2 / (e5 * e10 ^ 2)) := by rw [h0]
      _ = e2 ^ 3 := by field_simp [he2, he5, he10]
  have hq : ‖qParam Complex.I‖ < 1 := norm_qParam_lt_one hI
  have hqI : qParam Complex.I = ((Real.exp (-2 * Real.pi) : ℝ) : ℂ) := qParam_I_eq_ofReal
  set qR : ℝ := Real.exp (-2 * Real.pi)
  have hqR_pos : 0 < qR := Real.exp_pos _
  have hqR_lt : qR < 1 / 400 := exp_neg_two_pi_lt
  have hqR_lt1 : qR < 1 := hqR_lt.trans (by norm_num)
  have heuler : (∏' n : ℕ, (1 - (qParam Complex.I ^ 2) ^ (n + 1))) =
      (∏' n : ℕ, (1 + qParam Complex.I ^ (n + 1))) *
        (∏' n : ℕ, (1 - qParam Complex.I ^ (n + 1))) := by
    have hm1 := TauCeti.multipliable_one_add_pow hq
    have hm2 : Multipliable fun n : ℕ ↦ 1 - qParam Complex.I ^ (n + 1) := by
      simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
    rw [← hm1.tprod_mul hm2]
    exact tprod_congr fun n ↦ by ring
  have hq2I : qParam (2 * Complex.I) = qParam Complex.I ^ 2 := by
    rw [qParam_def, qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have heta_ratio : ModularForm.eta (2 * Complex.I) =
      ModularForm.eta Complex.I *
        (qPow Complex.I (1 / 24) * ∏' n : ℕ, (1 + qParam Complex.I ^ (n + 1))) := by
    rw [eta_eq_qPow_mul_tprod h2I, eta_eq_qPow_mul_tprod hI, qPow_mul_tau,
      show (2 : ℂ) * (1 / 24) = 1 / 24 + 1 / 24 by norm_num, qPow_add, hq2I, heuler]; ring
  have hprod_bd : ‖∏' n : ℕ, (1 + qParam Complex.I ^ (n + 1))‖ ≤ Real.exp (qR / (1 - qR)) := by
    have hm := TauCeti.multipliable_one_add_pow hq
    refine le_of_tendsto hm.hasProd.tendsto_prod_nat.norm (Filter.Eventually.of_forall fun N ↦ ?_)
    rw [norm_prod]
    calc ∏ n ∈ Finset.range N, ‖1 + qParam Complex.I ^ (n + 1)‖
        ≤ ∏ n ∈ Finset.range N, (1 + qR ^ (n + 1)) := by
          gcongr with n _
          rw [hqI, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∏ n ∈ Finset.range N, Real.exp (qR ^ (n + 1)) := by
          gcongr with n _
          simpa [add_comm] using Real.add_one_le_exp (qR ^ (n + 1))
      _ = Real.exp (∑ n ∈ Finset.range N, qR ^ (n + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' n : ℕ, qR ^ (n + 1)) := by
          refine Real.exp_le_exp.mpr ?_
          have hs : Summable fun n : ℕ ↦ qR ^ (n + 1) :=
            (summable_geometric_of_lt_one hqR_pos.le hqR_lt1).comp_injective Nat.succ_injective
          exact hs.sum_le_tsum (Finset.range N) fun n _ ↦ pow_nonneg hqR_pos.le _
      _ = Real.exp (qR / (1 - qR)) := by
          congr 1
          rw [show (fun n : ℕ ↦ qR ^ (n + 1)) = fun n : ℕ ↦ qR * qR ^ n by ext n; rw [pow_succ'],
            tsum_mul_left, tsum_geometric_of_lt_one hqR_pos.le hqR_lt1, div_eq_mul_inv]
  have hpow_norm : ‖qPow Complex.I (1 / 24)‖ = Real.exp (-Real.pi / 12) := by
    rw [show (1 / 24 : ℂ) = ((1 / 24 : ℝ) : ℂ) by norm_num, norm_qPow_ofReal]
    simp only [Complex.I_im, mul_one]; congr 1; ring
  have hfac_lt : ‖qPow Complex.I (1 / 24) * ∏' n : ℕ, (1 + qParam Complex.I ^ (n + 1))‖ < 1 := by
    rw [norm_mul, hpow_norm]
    have hexp_le : Real.exp (-Real.pi / 12) * ‖∏' n : ℕ, (1 + qParam Complex.I ^ (n + 1))‖ ≤
        Real.exp (-Real.pi / 12 + qR / (1 - qR)) := by
      rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left hprod_bd (Real.exp_pos _).le
    have hneg : -Real.pi / 12 + qR / (1 - qR) < 0 := by
      have hpi : -Real.pi / 12 < -1 / 4 := by linarith [Real.pi_gt_three]
      have hq_bd : qR / (1 - qR) < 1 / 4 := by
        rw [div_eq_mul_inv]; nlinarith [inv_one_sub_exp_neg_two_pi_le]
      linarith
    exact hexp_le.trans_lt (Real.exp_lt_one_iff.mpr hneg)
  have hnorm_lt : ‖ModularForm.eta (2 * Complex.I)‖ < ‖ModularForm.eta Complex.I‖ := by
    rw [heta_ratio, norm_mul]; exact mul_lt_of_lt_one_right (norm_pos_iff.mpr heta1) hfac_lt
  have hpow_lt : ‖ModularForm.eta (2 * Complex.I)‖ ^ 3 < ‖ModularForm.eta Complex.I‖ ^ 3 :=
    pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) (by norm_num)
  have hnorm_eq : ‖ModularForm.eta Complex.I‖ ^ 3 = ‖ModularForm.eta (2 * Complex.I)‖ ^ 3 := by
    simpa only [norm_pow] using congrArg norm hcube
  linarith

end Papers.arxiv_2012_01670
