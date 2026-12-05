module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Dheyab Khalaf, Xiangjun Wang,
   "Stochastic Volterra integral equations with jumps and non-Lipschitz coefficients",
   arXiv:2009.06449v1, https://arxiv.org/abs/2009.06449. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2009_06449.PicardIterate

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform $L^2$ Bounds and Picard Difference Estimates (Lemmas 3.2 and 3.3)

Formalizes Lemma 3.2 (Eq. (3), `main.tex` lines 305–371) and the repaired fixed-time $L^2(P)$
Volterra difference estimate for Lemma 3.3 (`main.tex` lines 373–410) of Anas Dheyab Khalaf and
Xiangjun Wang, *Stochastic Volterra integral equations with jumps and non-Lipschitz coefficients*
(`arXiv:2009.06449v1`).

## Main declarations

* `Papers.arxiv_2009_06449.picardIterate_norm_sq_series_le`,
  `Papers.arxiv_2009_06449.lemma_3_2_uniform_l2_bound`,
  `Papers.arxiv_2009_06449.lemma_3_2_uniform_l2_bound_of_norm_mono`:
  Lemma 3.2 and Eq. (3) uniform second-moment bound `E‖x^k(t)‖² ≤ C₁` for all `k : ℕ` and
  `t ∈ [0, T]`, with `C₁ = (1 + 4 * max Mφ 0) * exp(12 * C * T̃²)` (and `4 * (1 + E‖φ(T)‖²) *
  exp(12 * C * T̃²)` when `t ↦ ‖φ(t, ω)‖` is nondecreasing).
* `Papers.arxiv_2009_06449.volterra_diff_l2_le`,
  `Papers.arxiv_2009_06449.picardStep_diff_l2_le`,
  `Papers.arxiv_2009_06449.picardIterate_diff_l2_le`,
  `Papers.arxiv_2009_06449.solution_diff_l2_le`:
  repaired Lemma 3.3 fixed-time `L²(P)` Volterra difference estimate via Cauchy–Schwarz, exact
  Brownian and compensated Poisson Itô isometries, Fubini's theorem, and concave Jensen's
  inequality.

## Source correspondence

* `main.tex` (`arXiv:2009.06449v1`):
  * Lemma 3.2 & Eq. (3) (lines 305–371): `picardIterate_norm_sq_series_le`,
    `lemma_3_2_uniform_l2_bound`, `lemma_3_2_uniform_l2_bound_of_norm_mono`.
  * Lemma 3.3 (lines 373–410): `volterra_diff_l2_le`, `picardStep_diff_l2_le`,
    `picardIterate_diff_l2_le`, `solution_diff_l2_le`.

## Formalization notes

* Lemma 3.2 lines 313, 341, 354 (`4 C T̃` vs. `4 C (t + 2) ≤ 12 C T̃`) and lines 338–343, 362
  (`E|φ(t)|² ≤ E|φ(T)|²` requires norm monotonicity or `sup_{t ≤ T} E‖φ(t)‖² ≤ Mφ`): repaired with
  `12 C T̃` and
  `C₁ = (1 + 4 * max Mφ 0) * exp(12 * C * T̃²) ≤ 4 * (1 + max Mφ 0) * exp(12 * C * T̃²)`.
* Lemma 3.3 lines 380–408 applies Doob's martingale inequality to parametric Volterra integrals
  `t ↦ ∫_0^t g(t, s, x(s)) dW_s` (not martingales in `t`; see
  `Papers.arxiv_2009_06449.erratum_lemma_3_3_volterra_ito_not_martingale`) and defines
  `C₂ := 12 T̃ λ(t)` (line 408) as a constant despite the `t`-dependence of `λ ∈ L²([0, T])`:
  repaired by proving the exact fixed-time `L²(P)` Itô isometry difference bound on `[0, T]` with
  explicit outer factor `9 T̃ max(λ(t), 0)`.
See `README.md` (`## Formalization Notes`) for full details.
-/

namespace Papers.arxiv_2009_06449

public section

noncomputable section

open Filter Function MeasureTheory ODE ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Measure pushforward between `timeMeasure t` and `volume.restrict (Ioc 0 t)` -/

/-- Pushforward of `TauCeti.Probability.timeMeasure t` along `(↑) : ℝ≥0 → ℝ` equals Lebesgue measure
restricted to `Set.Ioc 0 (t : ℝ)`. -/
lemma map_coe_timeMeasure (t : ℝ≥0) :
    (TauCeti.Probability.timeMeasure t).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
  have hm_emb : MeasurableEmbedding NNReal.toReal :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  ext A hA
  rw [show (fun s : ℝ≥0 ↦ (s : ℝ)) = NNReal.toReal from rfl,
    Measure.map_apply hm_emb.measurable hA, timeMeasure_def,
    Measure.restrict_apply (hm_emb.measurable hA),
    Measure.comap_apply NNReal.toReal Subtype.coe_injective
      (fun _ hs ↦ hm_emb.measurableSet_image.mpr hs) volume
      ((hm_emb.measurable hA).inter measurableSet_Ioc),
    Measure.restrict_apply hA]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
  constructor
  · rintro ⟨s, ⟨hxA, hs0, hst⟩, rfl⟩
    exact ⟨hxA, NNReal.coe_pos.mpr hs0, NNReal.coe_le_coe.mpr hst⟩
  · rintro ⟨hxA, hx0, hxt⟩
    exact ⟨⟨x, hx0.le⟩, ⟨hxA, NNReal.coe_pos.mp hx0, NNReal.coe_le_coe.mp hxt⟩, rfl⟩

/-- Changing variables from `TauCeti.Probability.timeMeasure t` on `ℝ≥0` to `intervalIntegral` on
`(0 : ℝ)..(t : ℝ)`. -/
lemma integral_timeMeasure_eq_intervalIntegral (t : ℝ≥0) (u : ℝ → ℝ) :
    (∫ s : ℝ≥0, u (s : ℝ) ∂TauCeti.Probability.timeMeasure t) =
      ∫ r in (0 : ℝ)..(t : ℝ), u r := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← map_coe_timeMeasure t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]

/-- Exact monomial integration on `timeMeasure t`:
`∫ s ∈ (0, t], (s : ℝ)^j / j! ds = (t : ℝ)^(j + 1) / (j + 1)!`. -/
lemma integral_pow_div_factorial_timeMeasure (t : ℝ≥0) (j : ℕ) :
    (∫ s : ℝ≥0, (s : ℝ) ^ j / (j.factorial : ℝ) ∂TauCeti.Probability.timeMeasure t) =
      (t : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  rw [integral_timeMeasure_eq_intervalIntegral t (fun r : ℝ ↦ r ^ j / (j.factorial : ℝ))]
  simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_pow, zero_pow
    (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj1, hjf]

/-! ### Lemma 3.2 & Eq. (3): Uniform $L^2(P)$ bound (`main.tex` lines 305–371) -/

section UniformL2Bound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
  {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}

/-- **Recursive series bound Eq. (3)** (`main.tex` lines 312–314, 348–364, with `12 C T̃`):
for every `k : ℕ` and `t ∈ [0, T]`,
`1 + E‖x^k(t)‖² ≤ (1 + 4 * max Mφ 0) * ∑_{j=0}^k (12 C T̃)^j t^j / j!`. -/
theorem picardIterate_norm_sq_series_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ t ≤ T, ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ Mφ) :
    ∀ (k : ℕ) {t : ℝ≥0}, t ≤ T →
      1 + ∫ ω, ‖picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k t ω‖ ^ 2 ∂P ≤
        (1 + 4 * max Mφ 0) *
          ∑ j ∈ Finset.range (k + 1),
            (12 * C * tildeT T) ^ j * ((t : ℝ) ^ j / (j.factorial : ℝ)) := by
  have := hN.isProbabilityMeasure
  let A : ℝ := 12 * C * tildeT T
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) hH1.C_pos.le) (tildeT_pos T).le
  let K₀ : ℝ := 1 + 4 * max Mφ 0
  have hK₀_nn : 0 ≤ K₀ := by positivity
  intro k
  induction k with
  | zero =>
    intro t ht
    rw [zero_add, Finset.range_one, Finset.sum_singleton]
    simp only [picardIterate_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    have h1 : ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ max Mφ 0 := (hφ_bdd t ht).trans (le_max_left Mφ 0)
    linarith [le_max_right Mφ 0]
  | succ k ih =>
    intro t ht
    let xk := picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k
    have hxk_prog := isStronglyProgressive_picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k
    obtain ⟨vk, hvk_pred, hvk_ae⟩ :=
      hxk_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)
    have hstep := (picardIterate_succ_ae_eq hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k
      hvk_pred (hvk_ae T) ht).2
    have hφ_t_le : ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ max Mφ 0 := (hφ_bdd t ht).trans (le_max_left Mφ 0)
    have hxk_prod := (memLp_prod_picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k).mono_measure
      (timeMeasure_prod_mono P ht)
    have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ 1 + ‖xk p.1 p.2‖ ^ 2)
        ((TauCeti.Probability.timeMeasure t).prod P) :=
      (integrable_const (1 : ℝ)).add hxk_prod.norm.integrable_sq
    have hpow_int (j : ℕ) : Integrable (fun s : ℝ≥0 ↦ (s : ℝ) ^ j / (j.factorial : ℝ))
        (TauCeti.Probability.timeMeasure t) := by
      refine Integrable.mono' (integrable_const ((t : ℝ) ^ j / (j.factorial : ℝ)))
        (((NNReal.continuous_coe.pow j).div_const _).measurable.aestronglyMeasurable) ?_
      have hs_le : ∀ᵐ (s : ℝ≥0) ∂(TauCeti.Probability.timeMeasure t), s ≤ t := by
        rw [timeMeasure_def]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hs.2
      filter_upwards [hs_le] with s hst
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (NNReal.coe_nonneg s) (NNReal.coe_le_coe.mpr hst) j)
        (Nat.cast_nonneg _)
    have hsum_int : Integrable (fun s : ℝ≥0 ↦ ∑ j ∈ Finset.range (k + 1),
        A ^ j * ((s : ℝ) ^ j / (j.factorial : ℝ))) (TauCeti.Probability.timeMeasure t) :=
      integrable_finsetSum (Finset.range (k + 1)) fun j _ ↦ (hpow_int j).const_mul (A ^ j)
    have hs_le : ∀ᵐ (s : ℝ≥0) ∂(TauCeti.Probability.timeMeasure t), s ≤ t := by
      rw [timeMeasure_def]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hs.2
    have hprod_le : ∫ p, (1 + ‖xk p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure t).prod P) ≤
        K₀ * ∑ j ∈ Finset.range (k + 1),
          A ^ j * ((t : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
      rw [integral_prod _ hprod_int]
      have h1 : (∫ s, (∫ ω, (1 + ‖xk s ω‖ ^ 2) ∂P) ∂TauCeti.Probability.timeMeasure t) ≤
          ∫ s, K₀ * (∑ j ∈ Finset.range (k + 1),
            A ^ j * ((s : ℝ) ^ j / (j.factorial : ℝ))) ∂TauCeti.Probability.timeMeasure t := by
        refine integral_mono_ae hprod_int.integral_prod_left (hsum_int.const_mul K₀) ?_
        filter_upwards [hs_le] with s hst
        have hsT : s ≤ T := hst.trans ht
        rw [integral_add (integrable_const (1 : ℝ))
          (memLp_picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k hsT).norm.integrable_sq,
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        exact ih hsT
      rw [integral_const_mul,
        integral_finsetSum (Finset.range (k + 1)) fun j _ ↦ (hpow_int j).const_mul (A ^ j)] at h1
      refine h1.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, integral_pow_div_factorial_timeMeasure]
    have hmul_A := mul_le_mul_of_nonneg_left hprod_le hA_nn
    have hshift : K₀ + A * (K₀ * ∑ j ∈ Finset.range (k + 1),
        A ^ j * ((t : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ))) =
        K₀ * ∑ j ∈ Finset.range (k + 2),
          A ^ j * ((t : ℝ) ^ j / (j.factorial : ℝ)) := by
      have hmul_in : A * (K₀ * ∑ j ∈ Finset.range (k + 1),
          A ^ j * ((t : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ))) =
          K₀ * ∑ j ∈ Finset.range (k + 1),
            A ^ (j + 1) * ((t : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
        rw [← mul_assoc, mul_comm A K₀, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']; ring
      have hrhs_expand : K₀ * ∑ j ∈ Finset.range (k + 2),
          A ^ j * ((t : ℝ) ^ j / (j.factorial : ℝ)) =
          K₀ + K₀ * ∑ j ∈ Finset.range (k + 1),
            A ^ (j + 1) * ((t : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ']
        have h0 : A ^ 0 * ((t : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ)) = 1 := by norm_num
        rw [h0, mul_add, mul_one, add_comm]
      rw [hmul_in, hrhs_expand]
    dsimp [A, K₀] at hmul_A hshift
    linarith [hstep, hφ_t_le, hmul_A, hshift]

/-- **Lemma 3.2 (Uniform $L^2$ bound of Picard iterates)** (`main.tex` lines 305–371):
under Assumption $H_1$ and `sup_{t ≤ T} E‖φ(t)‖² ≤ Mφ`, for every `k : ℕ` and `t ∈ [0, T]`,
`E‖x^k(t)‖² ≤ C₁` with `C₁ = 4 (1 + max Mφ 0) exp(12 C T̃²)`. -/
theorem lemma_3_2_uniform_l2_bound (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ t ≤ T, ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ Mφ)
    (k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k t ω‖ ^ 2 ∂P ≤
      4 * (1 + max Mφ 0) * Real.exp (12 * C * tildeT T ^ 2) := by
  have hser := picardIterate_norm_sq_series_le hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k ht
  let x : ℝ := 12 * C * tildeT T * (t : ℝ)
  have hx_nn : 0 ≤ x :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH1.C_pos.le) (tildeT_pos T).le)
      (NNReal.coe_nonneg t)
  have hx_le : x ≤ 12 * C * tildeT T ^ 2 := by
    dsimp [x]
    have ht_le : (t : ℝ) ≤ tildeT T := (NNReal.coe_le_coe.mpr ht).trans (coe_le_tildeT T)
    have hpos : 0 ≤ 12 * C * tildeT T :=
      mul_nonneg (mul_nonneg (by norm_num) hH1.C_pos.le) (tildeT_pos T).le
    calc
      12 * C * tildeT T * (t : ℝ) ≤ 12 * C * tildeT T * tildeT T :=
        mul_le_mul_of_nonneg_left ht_le hpos
      _ = 12 * C * tildeT T ^ 2 := by ring
  have hsum_eq : (∑ j ∈ Finset.range (k + 1),
      (12 * C * tildeT T) ^ j * ((t : ℝ) ^ j / (j.factorial : ℝ))) =
      ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp [x]; rw [mul_pow]; ring
  have hsum_exp : (∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ)) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx_nn (k + 1)
  have hexp_le : Real.exp x ≤ Real.exp (12 * C * tildeT T ^ 2) := Real.exp_le_exp.mpr hx_le
  have hK_le : 1 + 4 * max Mφ 0 ≤ 4 * (1 + max Mφ 0) := by linarith
  have hexp_pos : 0 ≤ Real.exp (12 * C * tildeT T ^ 2) := (Real.exp_pos _).le
  have h1 : (1 + 4 * max Mφ 0) *
      (∑ j ∈ Finset.range (k + 1),
        (12 * C * tildeT T) ^ j * ((t : ℝ) ^ j / (j.factorial : ℝ))) ≤
      4 * (1 + max Mφ 0) * Real.exp (12 * C * tildeT T ^ 2) := by
    rw [hsum_eq]
    exact (mul_le_mul_of_nonneg_left (hsum_exp.trans hexp_le) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hK_le hexp_pos)
  linarith [hser, h1]

/-- Specialization of `lemma_3_2_uniform_l2_bound` when `t ↦ ‖φ(t, ω)‖` is `P`-a.s. nondecreasing on
`[0, T]` (correcting the paper's `φ(t)` vs. `‖φ(t)‖` monotonicity hypothesis on lines 297, 305,
338–343, 362): `E‖x^k(t)‖² ≤ 4 (1 + E‖φ(T)‖²) exp(12 C T̃²)`. -/
theorem lemma_3_2_uniform_l2_bound_of_norm_mono (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_T_lp : MemLp (φ T) 2 P)
    (hφ_mono : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ ‖φ t ω‖) (Set.Icc 0 T)) :
    ∃ (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P),
      ∀ (k : ℕ) {t : ℝ≥0}, t ≤ T →
        ∫ ω, ‖picardIterate hW hc hN hH1 φ hφ_prog hφ_lp
            (Mφ := ∫ ω', ‖φ T ω'‖ ^ 2 ∂P)
            (fun t' ht' ↦ integral_mono_ae (hφ_lp t' ht').norm.integrable_sq
              hφ_T_lp.norm.integrable_sq (hφ_mono.mono fun _ hω ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  (hω ⟨bot_le, ht'⟩ ⟨bot_le, le_rfl⟩ ht') 2)) k t ω‖ ^ 2 ∂P ≤
          4 * (1 + ∫ ω, ‖φ T ω‖ ^ 2 ∂P) * Real.exp (12 * C * tildeT T ^ 2) := by
  have := hN.isProbabilityMeasure
  have hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P := fun t ht ↦ by
    have hsm : StronglyMeasurable (φ t) := (hφ_prog.stronglyAdapted t).mono (ℱ.le t)
    rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
    refine Integrable.mono' hφ_T_lp.norm.integrable_sq (hsm.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hφ_mono] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hω ⟨bot_le, ht⟩ ⟨bot_le, le_rfl⟩ ht) 2
  refine ⟨hφ_lp, fun k {t} ht ↦ ?_⟩
  have h1 := lemma_3_2_uniform_l2_bound hW hc hN hH1 φ hφ_prog hφ_lp
    (Mφ := ∫ ω', ‖φ T ω'‖ ^ 2 ∂P)
    (fun t' ht' ↦ integral_mono_ae (hφ_lp t' ht').norm.integrable_sq
      hφ_T_lp.norm.integrable_sq (hφ_mono.mono fun _ hω ↦
        pow_le_pow_left₀ (norm_nonneg _) (hω ⟨bot_le, ht'⟩ ⟨bot_le, le_rfl⟩ ht') 2)) k ht
  have hnn : 0 ≤ ∫ ω', ‖φ T ω'‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rwa [max_eq_left hnn] at h1

end UniformL2Bound

/-! ### Repaired Lemma 3.3: Pointwise $L^2(P)$ Volterra difference (`main.tex` lines 373–410) -/

section DifferenceEstimates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
  {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}

/-- Concave Osgood linear-growth bound `κ(r) ≤ (1 + r) * κ(1)` for `r ≥ 0`. -/
lemma osgood_apply_le_one_add_mul {κ : ℝ → ℝ} (hκ : IsOsgoodModulus κ)
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) κ) {r : ℝ} (hr : 0 ≤ r) :
    κ r ≤ (1 + r) * κ 1 := by
  have h1 : κ (r * 1) ≤ max r 1 * κ 1 :=
    ODE.concave_mul_le_max_mul_one hconc hκ.2.1 hκ.2.2.1.ge hr zero_le_one
  rw [mul_one] at h1
  have hκ1_nn : 0 ≤ κ 1 := by
    rw [← hκ.2.2.1]
    exact hκ.2.1 self_mem_Ici zero_le_one zero_le_one
  have hmax : max r 1 ≤ 1 + r := max_le (by linarith) (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_right hmax hκ1_nn)

/-- Integrability of `x ↦ κ(u x)` on any finite measure space whenever `u ≥ 0` is integrable and `κ`
is a concave Osgood modulus. -/
lemma integrable_osgood_comp_of_integrable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {κ : ℝ → ℝ} (hκ : IsOsgoodModulus κ)
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) κ) {u : α → ℝ}
    (hu_int : Integrable u μ) (hu_nn : ∀ x, 0 ≤ u x) :
    Integrable (fun x ↦ κ (u x)) μ := by
  have hκ_cont_max : Continuous (fun r ↦ κ (max r 0)) :=
    continuousOn_univ.mp <|
      hκ.1.comp (continuous_id.max continuous_const).continuousOn fun r _ ↦ le_max_right r 0
  have hmeas_max : AEStronglyMeasurable (fun x ↦ κ (max (u x) 0)) μ :=
    hκ_cont_max.comp_aestronglyMeasurable hu_int.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x ↦ κ (u x)) μ :=
    hmeas_max.congr (.of_forall fun x ↦ by dsimp only; rw [max_eq_left (hu_nn x)])
  have hdom : Integrable (fun x ↦ (1 + u x) * κ 1) μ :=
    ((integrable_const (1 : ℝ)).add hu_int).mul_const (κ 1)
  refine Integrable.mono' hdom hmeas (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ κ (u x) := by
    rw [← hκ.2.2.1]
    exact hκ.2.1 self_mem_Ici (hu_nn x) (hu_nn x)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact osgood_apply_le_one_add_mul hκ hconc (hu_nn x)

/-- Core fixed-time `L²(P)` Volterra difference estimate under Assumptions $H_1$–$H_2$:
if `Z₁(t)` and `Z₂(t)` are `P`-a.s. given by the Volterra operator with the same free term `φ(t)`
applied to strongly progressive `X, Y ∈ L²((timeMeasure T).prod P)` (and predictable versions
`vX, vY`), then
`E‖Z₁(t) - Z₂(t)‖² ≤ 9 T̃ max(λ(t), 0) ∫_0^t κ(E‖X(s) - Y(s)‖²) ds`. -/
theorem volterra_diff_l2_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    {φ X Y vX vY : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {Z₁ Z₂ : Ω → EuclideanSpace ℝ (Fin n)} {t : ℝ≥0} (ht : t ≤ T)
    (hX_lp : MemLp (Function.uncurry X) 2 ((TauCeti.Probability.timeMeasure T).prod P))
    (hY_lp : MemLp (Function.uncurry Y) 2 ((TauCeti.Probability.timeMeasure T).prod P))
    (hvX_pred : IsStronglyPredictable ℱ vX)
    (hvY_pred : IsStronglyPredictable ℱ vY)
    (hvX_ae : Function.uncurry vX =ᵐ[(TauCeti.Probability.timeMeasure T).prod P] Function.uncurry X)
    (hvY_ae : Function.uncurry vY =ᵐ[(TauCeti.Probability.timeMeasure T).prod P] Function.uncurry Y)
    (hZ₁_lp : MemLp Z₁ 2 P) (hZ₂_lp : MemLp Z₂ 2 P)
    (hZ₁_ae : Z₁ =ᵐ[P] fun ω ↦
      φ t ω +
        (∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (vX s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (vX s ω') ξ else 0) t ω)
    (hZ₂_ae : Z₂ =ᵐ[P] fun ω ↦
      φ t ω +
        (∫ s in Set.Ioc 0 t, coef.f t s (Y s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (vY s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (vY s ω') ξ else 0) t ω) :
    ∫ ω, ‖Z₁ ω - Z₂ ω‖ ^ 2 ∂P ≤
      9 * tildeT T * max (lam (t : ℝ)) 0 *
        ∫ r in (0 : ℝ)..(t : ℝ),
          κ (∫ ω, ‖X (Real.toNNReal r) ω - Y (Real.toNNReal r) ω‖ ^ 2 ∂P) := by
  have := hN.isProbabilityMeasure
  have hH1 := hH.h1
  have hH2 := hH.h2
  let lam_pos : ℝ := max (lam (t : ℝ)) 0
  have hlam_nn : 0 ≤ lam_pos := le_max_right _ _
  have hle_meas := timeMeasure_prod_mono P ht
  have hs_le := ae_fst_le_timeMeasure_prod (P := P) t
  have hX_t : MemLp (Function.uncurry X) 2 ((TauCeti.Probability.timeMeasure t).prod P) :=
    hX_lp.mono_measure hle_meas
  have hY_t : MemLp (Function.uncurry Y) 2 ((TauCeti.Probability.timeMeasure t).prod P) :=
    hY_lp.mono_measure hle_meas
  have hvX_lp : MemLp (Function.uncurry vX) 2 ((TauCeti.Probability.timeMeasure T).prod P) :=
    hX_lp.ae_eq hvX_ae.symm
  have hvY_lp : MemLp (Function.uncurry vY) 2 ((TauCeti.Probability.timeMeasure T).prod P) :=
    hY_lp.ae_eq hvY_ae.symm
  have hbi_X := euclideanBrownianIntegrable_brownianKernel hH1 hvX_pred hvX_lp t
  have hbi_Y := euclideanBrownianIntegrable_brownianKernel hH1 hvY_pred hvY_lp t
  have hpi_X := isEuclideanCompensatedPoissonIntegrable_poissonKernel hH1 hvX_pred hvX_lp t
  have hpi_Y := isEuclideanCompensatedPoissonIntegrable_poissonKernel hH1 hvY_pred hvY_lp t
  simp only [brownianKernel_of_le coef ht] at hbi_X hbi_Y
  simp only [poissonKernel_of_le coef ht] at hpi_X hpi_Y
  have hito_sub := (euclideanItoIntegral_sub_indist hW hc hbi_X hbi_Y).ae_eq_eval t
  have hpois_sub := (euclideanCompensatedPoissonIntegral_sub_indist hN hpi_X hpi_Y).ae_eq_eval t
  have hf_meas_of (U vU : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
      (hU_t : MemLp (Function.uncurry U) 2 ((TauCeti.Probability.timeMeasure t).prod P))
      (hvU_pred : IsStronglyPredictable ℱ vU)
      (hvU_ae : Function.uncurry vU =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
        Function.uncurry U) :
      Integrable (fun p : ℝ≥0 × Ω ↦ ‖coef.f t p.1 (U p.1 p.2)‖ ^ 2)
        ((TauCeti.Probability.timeMeasure t).prod P) ∧
      AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ coef.f t p.1 (U p.1 p.2))
        ((TauCeti.Probability.timeMeasure t).prod P) := by
    have hvU_sm : StronglyMeasurable (Function.uncurry vU) := hvU_pred.mono ℱ.predictable_le_prod
    have hfv_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ coef.f t p.1 (vU p.1 p.2)) :=
      coef.measurable_f.comp_measurable
        ((@measurable_const ℝ≥0 (ℝ≥0 × Ω) inferInstance inferInstance t).prodMk
          (measurable_fst.prodMk hvU_sm.measurable))
    have hvU_ae_t : Function.uncurry vU =ᵐ[(TauCeti.Probability.timeMeasure t).prod P]
        Function.uncurry U := ae_mono hle_meas hvU_ae
    have hasm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ coef.f t p.1 (U p.1 p.2))
        ((TauCeti.Probability.timeMeasure t).prod P) :=
      hfv_sm.aestronglyMeasurable.congr (hvU_ae_t.mono fun ⟨s, ω⟩ h ↦ by
        simp only [Function.uncurry_apply_pair] at h; simp [h])
    refine ⟨Integrable.mono'
      (((integrable_const (1 : ℝ)).add hU_t.norm.integrable_sq).const_mul C)
      (hasm.norm.pow 2) ?_, hasm⟩
    filter_upwards [hs_le] with ⟨s, ω⟩ hst
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hH1.norm_f_sq_le hst ht (U s ω)
  obtain ⟨hfX_sq_int, hfX_asm⟩ := hf_meas_of X vX hX_t hvX_pred hvX_ae
  obtain ⟨hfY_sq_int, hfY_asm⟩ := hf_meas_of Y vY hY_t hvY_pred hvY_ae
  have hf_sub_asm : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ coef.f t p.1 (X p.1 p.2) - coef.f t p.1 (Y p.1 p.2))
      ((TauCeti.Probability.timeMeasure t).prod P) := hfX_asm.sub hfY_asm
  have hf_sub_sq_int : Integrable
      (fun p : ℝ≥0 × Ω ↦ ‖coef.f t p.1 (X p.1 p.2) - coef.f t p.1 (Y p.1 p.2)‖ ^ 2)
      ((TauCeti.Probability.timeMeasure t).prod P) := by
    refine Integrable.mono' ((hfX_sq_int.add hfY_sq_int).const_mul 2)
      (hf_sub_asm.norm.pow 2) (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htr : ‖coef.f t s (X s ω) - coef.f t s (Y s ω)‖ ≤
        ‖coef.f t s (X s ω)‖ + ‖coef.f t s (Y s ω)‖ := norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖coef.f t s (X s ω)‖ - ‖coef.f t s (Y s ω)‖)]
  have hfX_slice : ∀ᵐ ω ∂P,
      Integrable (fun s ↦ coef.f t s (X s ω)) (TauCeti.Probability.timeMeasure t) := by
    have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ 1 + ‖coef.f t p.1 (X p.1 p.2)‖ ^ 2)
        ((TauCeti.Probability.timeMeasure t).prod P) :=
      (integrable_const (1 : ℝ)).add hfX_sq_int
    have hfX_int : Integrable (fun p : ℝ≥0 × Ω ↦ coef.f t p.1 (X p.1 p.2))
        ((TauCeti.Probability.timeMeasure t).prod P) :=
      Integrable.mono' hdom hfX_asm (.of_forall fun p ↦ by
        nlinarith [sq_nonneg (‖coef.f t p.1 (X p.1 p.2)‖ - 1)])
    exact hfX_int.prod_left_ae
  have hfY_slice : ∀ᵐ ω ∂P,
      Integrable (fun s ↦ coef.f t s (Y s ω)) (TauCeti.Probability.timeMeasure t) := by
    have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ 1 + ‖coef.f t p.1 (Y p.1 p.2)‖ ^ 2)
        ((TauCeti.Probability.timeMeasure t).prod P) :=
      (integrable_const (1 : ℝ)).add hfY_sq_int
    have hfY_int : Integrable (fun p : ℝ≥0 × Ω ↦ coef.f t p.1 (Y p.1 p.2))
        ((TauCeti.Probability.timeMeasure t).prod P) :=
      Integrable.mono' hdom hfY_asm (.of_forall fun p ↦ by
        nlinarith [sq_nonneg (‖coef.f t p.1 (Y p.1 p.2)‖ - 1)])
    exact hfY_int.prod_left_ae
  let gDiff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) :=
    (fun s ω' ↦ if s ≤ t then coef.g t s (vX s ω') else 0) -
      (fun s ω' ↦ if s ≤ t then coef.g t s (vY s ω') else 0)
  let hDiff : ℝ≥0 → Ω → JumpSpace n → EuclideanSpace ℝ (Fin n) :=
    (fun s ω' ξ ↦ if s ≤ t then coef.h t s (vX s ω') ξ else 0) -
      (fun s ω' ξ ↦ if s ≤ t then coef.h t s (vY s ω') ξ else 0)
  have hdiff_ae : (fun ω ↦ Z₁ ω - Z₂ ω) =ᵐ[P] fun ω ↦
      (∫ s in Set.Ioc 0 t, (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW gDiff t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t ω := by
    have htm_eq : TauCeti.nnvolume.restrict (Set.Ioc 0 t) = TauCeti.Probability.timeMeasure t := by
      rw [TauCeti.nnvolume_def, timeMeasure_def]
    filter_upwards [hZ₁_ae, hZ₂_ae, hito_sub, hpois_sub, hfX_slice, hfY_slice]
      with ω h1 h2 hi hp hx hy
    have h1' : Z₁ ω = φ t ω + (∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW (fun s ω' ↦ if s ≤ t then coef.g t s (vX s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (vX s ω') ξ else 0) t ω := h1
    have h2' : Z₂ ω = φ t ω + (∫ s in Set.Ioc 0 t, coef.f t s (Y s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW (fun s ω' ↦ if s ≤ t then coef.g t s (vY s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (vY s ω') ξ else 0) t ω := h2
    change Z₁ ω - Z₂ ω = _
    rw [h1', h2']
    have hdr_sub : (∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume) -
        (∫ s in Set.Ioc 0 t, coef.f t s (Y s ω) ∂TauCeti.nnvolume) =
        ∫ s in Set.Ioc 0 t, (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume := by
      rw [htm_eq]
      exact (integral_sub hx hy).symm
    have hi' : euclideanItoIntegral hW (fun s ω' ↦ if s ≤ t then coef.g t s (vX s ω') else 0) t ω -
        euclideanItoIntegral hW (fun s ω' ↦ if s ≤ t then coef.g t s (vY s ω') else 0) t ω =
        euclideanItoIntegral hW gDiff t ω := hi.symm
    have hp' : euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (vX s ω') ξ else 0) t ω -
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (vY s ω') ξ else 0) t ω =
        euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t ω := hp.symm
    have halg : ∀ a b₁ c₁ d₁ b₂ c₂ d₂ : EuclideanSpace ℝ (Fin n),
        (a + b₁ + c₁ + d₁) - (a + b₂ + c₂ + d₂) = (b₁ - b₂) + (c₁ - c₂) + (d₁ - d₂) := by
      intros; abel
    rw [halg, hdr_sub, hi', hp']
  have hZ_sub_lp : MemLp (fun ω ↦ Z₁ ω - Z₂ ω) 2 P := hZ₁_lp.sub hZ₂_lp
  have hito_diff_lp : MemLp (euclideanItoIntegral hW gDiff t) 2 P :=
    memLp_euclideanItoIntegral hW hc (hbi_X.sub hbi_Y) t
  have hpois_diff_lp : MemLp (euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t) 2 P :=
    memLp_euclideanCompensatedPoissonIntegral hN (hpi_X.sub hpi_Y) t
  have hdr_diff_lp : MemLp (fun ω ↦
      ∫ s in Set.Ioc 0 t, (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume) 2 P := by
    have heq_dr : (fun ω ↦
        ∫ s in Set.Ioc 0 t, (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume) =ᵐ[P]
        fun ω ↦ (Z₁ ω - Z₂ ω) - euclideanItoIntegral hW gDiff t ω -
          euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t ω :=
      hdiff_ae.mono fun ω hω ↦ by
        dsimp only at hω ⊢
        rw [hω]
        abel
    exact ((hZ_sub_lp.sub hito_diff_lp).sub hpois_diff_lp).ae_eq heq_dr.symm
  have hdr_int : Integrable (fun ω ↦
      ‖∫ s in Set.Ioc 0 t, (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume‖ ^ 2) P :=
    hdr_diff_lp.norm.integrable_sq
  have hito_int : Integrable (fun ω ↦ ‖euclideanItoIntegral hW gDiff t ω‖ ^ 2) P :=
    hito_diff_lp.norm.integrable_sq
  have hpois_int : Integrable
      (fun ω ↦ ‖euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t ω‖ ^ 2) P :=
    hpois_diff_lp.norm.integrable_sq
  have h3_le : ∫ ω, ‖Z₁ ω - Z₂ ω‖ ^ 2 ∂P ≤
      3 * (∫ ω, ‖∫ s in Set.Ioc 0 t,
          (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume‖ ^ 2 ∂P +
        ∫ ω, ‖euclideanItoIntegral hW gDiff t ω‖ ^ 2 ∂P +
        ∫ ω, ‖euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t ω‖ ^ 2 ∂P) := by
    have hcongr : ∫ ω, ‖Z₁ ω - Z₂ ω‖ ^ 2 ∂P =
        ∫ ω, ‖(∫ s in Set.Ioc 0 t, (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume) +
          euclideanItoIntegral hW gDiff t ω +
          euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t ω‖ ^ 2 ∂P :=
      integral_congr_ae (hdiff_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
    rw [hcongr]
    have h12 : Integrable (fun ω ↦
        ‖∫ s in Set.Ioc 0 t, (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume‖ ^ 2 +
        ‖euclideanItoIntegral hW gDiff t ω‖ ^ 2) P := hdr_int.add hito_int
    have h123 : Integrable (fun ω ↦
        ‖∫ s in Set.Ioc 0 t, (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume‖ ^ 2 +
        ‖euclideanItoIntegral hW gDiff t ω‖ ^ 2 +
        ‖euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t ω‖ ^ 2) P := h12.add hpois_int
    have hsum_lp : MemLp (fun ω ↦
        (∫ s in Set.Ioc 0 t, (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW gDiff t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t ω) 2 P :=
      (hdr_diff_lp.add hito_diff_lp).add hpois_diff_lp
    have hle := integral_mono hsum_lp.norm.integrable_sq (h123.const_mul 3)
      fun ω ↦ norm_add_three_sq_le _ _ _
    rw [integral_const_mul, integral_add h12 hpois_int, integral_add hdr_int hito_int] at hle
    exact hle
  have hXY_t : MemLp (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 - Y p.1 p.2) 2
      ((TauCeti.Probability.timeMeasure t).prod P) := hX_t.sub hY_t
  have hκ_prod_int : Integrable (fun p : ℝ≥0 × Ω ↦ κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2))
      ((TauCeti.Probability.timeMeasure t).prod P) :=
    integrable_osgood_comp_of_integrable hH2.osgood_κ hH2.concave_κ
      hXY_t.norm.integrable_sq (fun _ ↦ sq_nonneg _)
  have hdom_κ : Integrable (fun p : ℝ≥0 × Ω ↦ lam_pos * κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2))
      ((TauCeti.Probability.timeMeasure t).prod P) := hκ_prod_int.const_mul lam_pos
  have hκ_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ κ r := by
    rw [← hH2.osgood_κ.2.2.1]
    exact hH2.osgood_κ.2.1 self_mem_Ici hr hr
  have hvX_ae_t : Function.uncurry vX =ᵐ[(TauCeti.Probability.timeMeasure t).prod P]
      Function.uncurry X := ae_mono hle_meas hvX_ae
  have hvY_ae_t : Function.uncurry vY =ᵐ[(TauCeti.Probability.timeMeasure t).prod P]
      Function.uncurry Y := ae_mono hle_meas hvY_ae
  have hv_ae_t : (fun p : ℝ≥0 × Ω ↦ κ (‖vX p.1 p.2 - vY p.1 p.2‖ ^ 2)) =ᵐ[
      (TauCeti.Probability.timeMeasure t).prod P]
      fun p : ℝ≥0 × Ω ↦ κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2) := by
    filter_upwards [hvX_ae_t, hvY_ae_t] with ⟨s, ω⟩ hx hy
    simp only [Function.uncurry_apply_pair] at hx hy
    simp [hx, hy]
  have hdom_κ_v : Integrable (fun p : ℝ≥0 × Ω ↦ lam_pos * κ (‖vX p.1 p.2 - vY p.1 p.2‖ ^ 2))
      ((TauCeti.Probability.timeMeasure t).prod P) :=
    hdom_κ.congr (hv_ae_t.symm.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
  have hdom_v_eq : ∫ p, lam_pos * κ (‖vX p.1 p.2 - vY p.1 p.2‖ ^ 2)
      ∂((TauCeti.Probability.timeMeasure t).prod P) =
      lam_pos * ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2)
        ∂((TauCeti.Probability.timeMeasure t).prod P) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hv_ae_t.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
  have hκ_int_nn : 0 ≤ lam_pos * ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2)
      ∂((TauCeti.Probability.timeMeasure t).prod P) :=
    mul_nonneg hlam_nn (integral_nonneg fun p ↦ hκ_nn _ (sq_nonneg _))
  have hdr_le : ∫ ω, ‖∫ s in Set.Ioc 0 t,
        (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume‖ ^ 2 ∂P ≤
      tildeT T * (lam_pos * ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2)
        ∂((TauCeti.Probability.timeMeasure t).prod P)) := by
    have hcs : ∫ ω, ‖∫ s in Set.Ioc 0 t,
          (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume‖ ^ 2 ∂P ≤
        (t : ℝ) * ∫ p, ‖coef.f t p.1 (X p.1 p.2) - coef.f t p.1 (Y p.1 p.2)‖ ^ 2
          ∂((TauCeti.Probability.timeMeasure t).prod P) := by
      have h1 := integral_mono_ae hdr_int (hf_sub_sq_int.integral_prod_right.const_mul (t : ℝ))
        (hf_sub_sq_int.prod_left_ae.mono fun ω hω ↦ norm_integral_Ioc_sq_le hω)
      rwa [integral_const_mul, ← integral_prod_symm _ hf_sub_sq_int] at h1
    have hf_le : ∫ p, ‖coef.f t p.1 (X p.1 p.2) - coef.f t p.1 (Y p.1 p.2)‖ ^ 2
        ∂((TauCeti.Probability.timeMeasure t).prod P) ≤
        lam_pos * ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2)
          ∂((TauCeti.Probability.timeMeasure t).prod P) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hf_sub_sq_int hdom_κ (hs_le.mono fun ⟨s, ω⟩ hst ↦ ?_)
      exact (hH2.norm_f_sub_sq_le hst ht (X s ω) (Y s ω)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hκ_nn _ (sq_nonneg _)))
    exact hcs.trans ((mul_le_mul_of_nonneg_left hf_le (NNReal.coe_nonneg t)).trans
      (mul_le_mul_of_nonneg_right ((NNReal.coe_le_coe.mpr ht).trans (coe_le_tildeT T)) hκ_int_nn))
  have hito_le : ∫ ω, ‖euclideanItoIntegral hW gDiff t ω‖ ^ 2 ∂P ≤
      tildeT T * (lam_pos * ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2)
        ∂((TauCeti.Probability.timeMeasure t).prod P)) := by
    rw [integral_norm_sq_euclideanItoIntegral hW hc (hbi_X.sub hbi_Y) t]
    have h1 : ∫ p, ‖gDiff p.1 p.2‖ ^ 2 ∂((TauCeti.Probability.timeMeasure t).prod P) ≤
        lam_pos * ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2)
          ∂((TauCeti.Probability.timeMeasure t).prod P) := by
      rw [← hdom_v_eq]
      refine integral_mono_ae
        (((euclideanBrownianIntegrable_iff_memLp.mp (hbi_X.sub hbi_Y)).2 t).norm.integrable_sq)
        hdom_κ_v (hs_le.mono fun ⟨s, ω⟩ hst ↦ ?_)
      dsimp only [gDiff, Pi.sub_apply]
      simp only [hst, ↓reduceIte]
      exact (hH2.norm_g_sub_sq_le hst ht (vX s ω) (vY s ω)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hκ_nn _ (sq_nonneg _)))
    exact h1.trans (le_mul_of_one_le_left hκ_int_nn (one_le_tildeT T))
  have hpois_le : ∫ ω, ‖euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t ω‖ ^ 2 ∂P ≤
      tildeT T * (lam_pos * ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2)
        ∂((TauCeti.Probability.timeMeasure t).prod P)) := by
    rw [integral_norm_sq_euclideanCompensatedPoissonIntegral hN (hpi_X.sub hpi_Y) t]
    have hp_int : Integrable (fun p : (ℝ≥0 × Ω) × JumpSpace n ↦ ‖hDiff p.1.1 p.1.2 p.2‖ ^ 2)
        (((TauCeti.Probability.timeMeasure t).prod P).prod ν) :=
      ((isEuclideanCompensatedPoissonIntegrable_iff_memLp.mp
        (hpi_X.sub hpi_Y)).2 t).norm.integrable_sq
    have h1 : ∫ p : (ℝ≥0 × Ω) × JumpSpace n, ‖hDiff p.1.1 p.1.2 p.2‖ ^ 2
        ∂(((TauCeti.Probability.timeMeasure t).prod P).prod ν) ≤
        lam_pos * ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2)
          ∂((TauCeti.Probability.timeMeasure t).prod P) := by
      rw [integral_prod _ hp_int, ← hdom_v_eq]
      refine integral_mono_ae hp_int.integral_prod_left hdom_κ_v (hs_le.mono fun ⟨s, ω⟩ hst ↦ ?_)
      dsimp only [hDiff, Pi.sub_apply]
      simp only [hst, ↓reduceIte]
      exact (hH2.integral_h_sub_sq_le hst ht (vX s ω) (vY s ω)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hκ_nn _ (sq_nonneg _)))
    exact h1.trans (le_mul_of_one_le_left hκ_int_nn (one_le_tildeT T))
  have hjensen_int : ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2)
      ∂((TauCeti.Probability.timeMeasure t).prod P) ≤
      ∫ r in (0 : ℝ)..(t : ℝ),
        κ (∫ ω, ‖X (Real.toNNReal r) ω - Y (Real.toNNReal r) ω‖ ^ 2 ∂P) := by
    rw [integral_prod _ hκ_prod_int]
    let uReal (r : ℝ) : ℝ := κ (∫ ω, ‖X (Real.toNNReal r) ω - Y (Real.toNNReal r) ω‖ ^ 2 ∂P)
    have hreal_eq : ∀ s : ℝ≥0, uReal (s : ℝ) = κ (∫ ω, ‖X s ω - Y s ω‖ ^ 2 ∂P) := fun s ↦ by
      simp [uReal, Real.toNNReal_coe]
    have hu_int_tm : Integrable (fun s : ℝ≥0 ↦ uReal (s : ℝ))
        (TauCeti.Probability.timeMeasure t) := by
      have hexp_int : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ‖X s ω - Y s ω‖ ^ 2 ∂P)
          (TauCeti.Probability.timeMeasure t) :=
        hXY_t.norm.integrable_sq.integral_prod_left
      have hcomp := integrable_osgood_comp_of_integrable hH2.osgood_κ hH2.concave_κ hexp_int
        (fun s ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      exact hcomp.congr (.of_forall fun s ↦ (hreal_eq s).symm)
    have hslice_le : ∀ᵐ (s : ℝ≥0) ∂(TauCeti.Probability.timeMeasure t),
        (∫ ω, κ (‖X s ω - Y s ω‖ ^ 2) ∂P) ≤ uReal (s : ℝ) := by
      filter_upwards [hXY_t.norm.integrable_sq.prod_right_ae] with s hdiff_s_int
      rw [hreal_eq s]
      have hκ_s_int : Integrable (κ ∘ fun ω ↦ ‖X s ω - Y s ω‖ ^ 2) P :=
        integrable_osgood_comp_of_integrable hH2.osgood_κ hH2.concave_κ hdiff_s_int
          (fun _ ↦ sq_nonneg _)
      exact hH2.concave_κ.le_map_integral hH2.osgood_κ.1 isClosed_Ici
        (.of_forall fun _ ↦ sq_nonneg _) hdiff_s_int hκ_s_int
    exact (integral_mono_ae hκ_prod_int.integral_prod_left hu_int_tm hslice_le).trans_eq
      (integral_timeMeasure_eq_intervalIntegral t uReal)
  have hfac_nn : 0 ≤ 9 * tildeT T * lam_pos :=
    mul_nonneg (mul_nonneg (by norm_num) (tildeT_pos T).le) hlam_nn
  have hcomb1 : ∫ ω, ‖Z₁ ω - Z₂ ω‖ ^ 2 ∂P ≤
      9 * tildeT T * lam_pos *
        ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure t).prod P) := by
    let Iκ : ℝ := ∫ p, κ (‖X p.1 p.2 - Y p.1 p.2‖ ^ 2)
      ∂((TauCeti.Probability.timeMeasure t).prod P)
    have hsum3 : ∫ ω, ‖∫ s in Set.Ioc 0 t,
          (coef.f t s (X s ω) - coef.f t s (Y s ω)) ∂TauCeti.nnvolume‖ ^ 2 ∂P +
        ∫ ω, ‖euclideanItoIntegral hW gDiff t ω‖ ^ 2 ∂P +
        ∫ ω, ‖euclideanCompensatedPoissonIntegral ℱ N ν P hDiff t ω‖ ^ 2 ∂P ≤
        3 * (tildeT T * (lam_pos * Iκ)) := by
      dsimp [Iκ]
      linarith [hdr_le, hito_le, hpois_le]
    have hmul3 := h3_le.trans (mul_le_mul_of_nonneg_left hsum3 (by norm_num : (0 : ℝ) ≤ 3))
    have heq_rhs : 3 * (3 * (tildeT T * (lam_pos * Iκ))) = 9 * tildeT T * lam_pos * Iκ := by ring
    rwa [heq_rhs] at hmul3
  exact hcomb1.trans (mul_le_mul_of_nonneg_left hjensen_int hfac_nn)

/-- Fixed-time `L²(P)` difference estimate for `picardStep` on `[0, T]` under $H_1$–$H_2$. -/
theorem picardStep_diff_l2_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    {φ X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hφ_lp : ∀ s ≤ T, MemLp (φ s) 2 P)
    (hX_prog : IsStronglyProgressive ℱ X) (hY_prog : IsStronglyProgressive ℱ Y)
    (hX_lp : MemLp (Function.uncurry X) 2 ((TauCeti.Probability.timeMeasure T).prod P))
    (hY_lp : MemLp (Function.uncurry Y) 2 ((TauCeti.Probability.timeMeasure T).prod P))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖picardStep hW hc hN hH.h1 φ X hX_prog hX_lp t ω -
          picardStep hW hc hN hH.h1 φ Y hY_prog hY_lp t ω‖ ^ 2 ∂P ≤
      9 * tildeT T * max (lam (t : ℝ)) 0 *
        ∫ r in (0 : ℝ)..(t : ℝ),
          κ (∫ ω, ‖X (Real.toNNReal r) ω - Y (Real.toNNReal r) ω‖ ^ 2 ∂P) := by
  have := hN.isProbabilityMeasure
  obtain ⟨vX, hvX_pred, hvX_ae⟩ :=
    hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)
  obtain ⟨vY, hvY_pred, hvY_ae⟩ :=
    hY_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)
  have h1 := picardStep_ae_eq_and_memLp hW hc hN hH.h1 hφ_lp hX_prog hX_lp hvX_pred (hvX_ae T) ht
  have h2 := picardStep_ae_eq_and_memLp hW hc hN hH.h1 hφ_lp hY_prog hY_lp hvY_pred (hvY_ae T) ht
  exact volterra_diff_l2_le hW hc hN hH ht hX_lp hY_lp
    hvX_pred hvY_pred (hvX_ae T) (hvY_ae T) h1.2.1 h2.2.1 h1.1 h2.1

/-- **Repaired Lemma 3.3 (Picard iterate $L^2$ difference recursion)** (`main.tex` lines 373–410):
under Assumptions $H_1$–$H_2$, for all `k, m : ℕ` and `t ∈ [0, T]`,
`E‖x^{k+1+m}(t) - x^{k+1}(t)‖² ≤ 9 T̃ max(λ(t), 0) ∫_0^t κ(E‖x^{k+m}(s) - x^k(s)‖²) ds`. -/
theorem picardIterate_diff_l2_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ s ≤ T, MemLp (φ s) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ s ≤ T, ∫ ω, ‖φ s ω‖ ^ 2 ∂P ≤ Mφ)
    (k m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (k + m + 1) t ω -
          picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (k + 1) t ω‖ ^ 2 ∂P ≤
      9 * tildeT T * max (lam (t : ℝ)) 0 *
        ∫ r in (0 : ℝ)..(t : ℝ),
          κ (∫ ω,
            ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd
                (k + m) (Real.toNNReal r) ω -
              picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd
                k (Real.toNNReal r) ω‖ ^ 2 ∂P) := by
  rw [picardIterate_succ, picardIterate_succ]
  exact picardStep_diff_l2_le hW hc hN hH hφ_lp
    (isStronglyProgressive_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (k + m))
    (isStronglyProgressive_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k)
    (memLp_prod_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (k + m))
    (memLp_prod_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k) ht

/-- Fixed-time `L²(P)` difference estimate for any two strong solutions `x, y` of the jump SVIE
Eq. (1) on `[0, T]` (`main.tex` lines 513–530):
`E‖x(t) - y(t)‖² ≤ 9 T̃ max(λ(t), 0) ∫_0^t κ(E‖x(s) - y(s)‖²) ds`. -/
theorem solution_diff_l2_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    {φ x y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsVolterraJumpSDESolution hW hc hN coef T φ x)
    (hy : IsVolterraJumpSDESolution hW hc hN coef T φ y)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖x t ω - y t ω‖ ^ 2 ∂P ≤
      9 * tildeT T * max (lam (t : ℝ)) 0 *
        ∫ r in (0 : ℝ)..(t : ℝ),
          κ (∫ ω, ‖x (Real.toNNReal r) ω - y (Real.toNNReal r) ω‖ ^ 2 ∂P) := by
  have := hN.isProbabilityMeasure
  obtain ⟨Mx, -, hMx⟩ := hx.bdd_norm_sq
  obtain ⟨My, -, hMy⟩ := hy.bdd_norm_sq
  have hx_prod := memLp_prod_of_progressive_bdd hx.progressive hx.memLp_eval hMx
  have hy_prod := memLp_prod_of_progressive_bdd hy.progressive hy.memLp_eval hMy
  obtain ⟨vx, hvx_pred, hvx_ae⟩ :=
    hx.progressive.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)
  obtain ⟨vy, hvy_pred, hvy_ae⟩ :=
    hy.progressive.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)
  exact volterra_diff_l2_le hW hc hN hH ht hx_prod hy_prod
    hvx_pred hvy_pred (hvx_ae T) (hvy_ae T) (hx.memLp_eval t ht) (hy.memLp_eval t ht)
    (hx.eq_ae vx hvx_pred (hvx_ae T) t ht).2.2 (hy.eq_ae vy hvy_pred (hvy_ae T) t ht).2.2

end DifferenceEstimates

end

end

end arxiv_2009_06449

end Papers
