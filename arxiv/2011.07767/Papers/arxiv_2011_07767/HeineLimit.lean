module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07767.FiniteQSeries
public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Confluent Limit of Heine's Second Transformation and Complex-Analytic Helpers

This module establishes the confluent limit of Heine's second ${}_2\phi_1$ transformation from
Section 4.3 of `arXiv:2011.07767` together with reusable complex-analytic, pole-clearing, and
$q$-Pochhammer lower-bound helpers under standard Lean axioms:

- **Pole-clearing and holomorphic continuation helpers**:
  Proves `qPochhammerInf_div_qPochhammer` (and its shifted companion
  `qPochhammerInf_mul_div_qPochhammer`) from `TauCeti.qPochhammerInf_eq_qPochhammer_mul`, together
  with `differentiableOn_tsum_of_dominated` and the disk identity principle
  `eqOn_ball_of_eqOn_small_ball`.
- **Uniform $q$-Pochhammer and product estimates**:
  Exposes `exists_pos_le_norm_qPochhammer`, `exists_pos_le_norm_qPochhammer_of_norm_le_half`,
  `prod_sub_pow_bound`, `qPochhammer_div_mul_pow`, and `prod_neg_mul_pow` for dominated
  convergence arguments on finite and infinite $q$-products.
- **Confluent Heine II limit (`madhya_heine_limit`, `(4.5)`)**:
  Proves `\eqref{madhya}` for all $\lVert q \rVert < 1$, $r \in \mathbb{N}$, and
  $c q^{r + 1 + k} \ne 1$ ($k \in \mathbb{N}$) by applying `QCalculus.phi21_heine_second`
  along a sequence $u_n \to 0^+$ and passing to the limit via dominated convergence.

## Main declarations

- `Papers.«arxiv-2011.07767».qPochhammerInf_div_qPochhammer_of_ne_zero`
- `Papers.«arxiv-2011.07767».qPochhammerInf_div_qPochhammer`
- `Papers.«arxiv-2011.07767».qPochhammerInf_mul_div_qPochhammer`
- `Papers.«arxiv-2011.07767».differentiableOn_tsum_of_dominated`
- `Papers.«arxiv-2011.07767».eqOn_ball_of_eqOn_small_ball`
- `Papers.«arxiv-2011.07767».exists_pos_le_norm_qPochhammer`
- `Papers.«arxiv-2011.07767».exists_pos_le_norm_qPochhammer_of_norm_le_half`
- `Papers.«arxiv-2011.07767».prod_sub_pow_bound`
- `Papers.«arxiv-2011.07767».qPochhammer_div_mul_pow`
- `Papers.«arxiv-2011.07767».prod_neg_mul_pow`
- `Papers.«arxiv-2011.07767».madhya_heine_limit`

## Source correspondence

Source file: `main.tex`:
- Section 4.3 (`L714–742`): eq. `\eqref{madhya}` (`(4.5)`).
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Pole-clearing and complex-analytic continuation helpers -/

/-- Quotients of infinite by finite $q$-Pochhammer symbols when the finite denominator is
nonzero: `(a; q)_\infty / (a; q)_n = (a q^n; q)_\infty`. -/
theorem qPochhammerInf_div_qPochhammer_of_ne_zero {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {a q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ)
    (ha : TauCeti.qPochhammer a q n ≠ 0) :
    TauCeti.qPochhammerInf a q / TauCeti.qPochhammer a q n =
      TauCeti.qPochhammerInf (a * q ^ n) q := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n, mul_div_cancel_left₀ _ ha]

/-- Quotients of infinite by finite $q$-Pochhammer symbols: for `‖q‖ < 1` and
`∀ k < n, a * q ^ k ≠ 1`, `(a; q)_\infty / (a; q)_n = (a q^n; q)_\infty`. -/
theorem qPochhammerInf_div_qPochhammer {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) (ha : ∀ k < n, a * q ^ k ≠ 1) :
    TauCeti.qPochhammerInf a q / TauCeti.qPochhammer a q n =
      TauCeti.qPochhammerInf (a * q ^ n) q :=
  qPochhammerInf_div_qPochhammer_of_ne_zero hq n (TauCeti.qPochhammer_ne_zero_iff.mpr ha)

/-- Shifted quotient of infinite by finite $q$-Pochhammer symbols: for `‖q‖ < 1` and
`∀ k < n, a * q ^ (k + 1) ≠ 1`, `(a q; q)_\infty / (a q; q)_n = (a q^{n + 1}; q)_\infty`. -/
theorem qPochhammerInf_mul_div_qPochhammer {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) (ha : ∀ k < n, a * q ^ (k + 1) ≠ 1) :
    TauCeti.qPochhammerInf (a * q) q / TauCeti.qPochhammer (a * q) q n =
      TauCeti.qPochhammerInf (a * q ^ (n + 1)) q := by
  have ha' : ∀ k < n, a * q * q ^ k ≠ 1 := fun k hk ↦ by
    rw [mul_assoc, ← pow_succ']
    exact ha k hk
  simpa [mul_assoc, ← pow_succ'] using qPochhammerInf_div_qPochhammer hq n ha'

/-- Weierstrass M-test holomorphicity: if `U ⊆ ℂ` is open, each `f n : ℂ → ℂ` is holomorphic
on `U`, and `‖f n z‖ ≤ M n` for all `z ∈ U` with `Summable M`, then `z ↦ ∑' n, f n z` is
holomorphic on `U`. -/
theorem differentiableOn_tsum_of_dominated {f : ℕ → ℂ → ℂ} {M : ℕ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hM : Summable M) (hf : ∀ n : ℕ, DifferentiableOn ℂ (f n) U)
    (hle : ∀ n : ℕ, ∀ z ∈ U, ‖f n z‖ ≤ M n) :
    DifferentiableOn ℂ (fun z ↦ ∑' n : ℕ, f n z) U :=
  Complex.differentiableOn_tsum_of_summable_norm hM hf hU hle

/-- Identity theorem on centered open disks: if `f, g : ℂ → ℂ` are holomorphic on
`Metric.ball 0 R` with `0 < r ≤ R` and agree on `Metric.ball 0 r`, then they agree on all of
`Metric.ball 0 R`. -/
theorem eqOn_ball_of_eqOn_small_ball {f g : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hfg : ∀ z ∈ Metric.ball 0 r, f z = g z) :
    ∀ z ∈ Metric.ball 0 R, f z = g z := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 R) := hf.analyticOnNhd hopen
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R) := hg.analyticOnNhd hopen
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self (hr.trans_le hrR)
  have hev : f =ᶠ[nhds (0 : ℂ)] g :=
    Filter.Eventually.mono (Metric.ball_mem_nhds 0 hr) fun z hz ↦ hfg z hz
  exact fun z hz ↦ hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hpre h0 hev hz

/-! ### Uniform lower bounds and product estimates -/

/-- For `‖q‖ < 1` and `a : ℂ` with `a * q ^ k ≠ 1` for all `k : ℕ`, the norms `‖(a; q)_t‖` are
bounded below by a uniform strictly positive constant. -/
theorem exists_pos_le_norm_qPochhammer {q a : ℂ} (hq : ‖q‖ < 1)
    (ha : ∀ k : ℕ, a * q ^ k ≠ 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℕ, L ≤ ‖TauCeti.qPochhammer a q t‖ := by
  have hp_ne : TauCeti.qPochhammerInf a q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq ha
  have hp_pos : 0 < ‖TauCeti.qPochhammerInf a q‖ := norm_pos_iff.mpr hp_ne
  have htend : Filter.Tendsto (fun t : ℕ ↦ ‖TauCeti.qPochhammer a q t‖)
      Filter.atTop (nhds ‖TauCeti.qPochhammerInf a q‖) :=
    (TauCeti.tendsto_qPochhammer hq a).norm
  have hev : ∀ᶠ t : ℕ in Filter.atTop,
      ‖TauCeti.qPochhammerInf a q‖ / 2 ≤ ‖TauCeti.qPochhammer a q t‖ :=
    htend.eventually (le_mem_nhds (half_lt_self hp_pos))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
  have hfin : ∀ m : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ t < m, L ≤ ‖TauCeti.qPochhammer a q t‖ := by
    intro m
    induction m with
    | zero => exact ⟨1, one_pos, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨L, hLpos, hL⟩ := ih
      have hm_pos : 0 < ‖TauCeti.qPochhammer a q m‖ :=
        norm_pos_iff.mpr ((TauCeti.qPochhammer_ne_zero_iff).mpr fun k _ ↦ ha k)
      refine ⟨min L ‖TauCeti.qPochhammer a q m‖, lt_min hLpos hm_pos, fun t ht ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact (min_le_left _ _).trans (hL t hlt)
      · exact min_le_right _ _
  obtain ⟨L0, hL0pos, hL0⟩ := hfin T
  refine ⟨min (‖TauCeti.qPochhammerInf a q‖ / 2) L0, lt_min (half_pos hp_pos) hL0pos, fun t ↦ ?_⟩
  by_cases ht : T ≤ t
  · exact (min_le_left _ _).trans (hT t ht)
  · exact (min_le_right _ _).trans (hL0 t (Nat.lt_of_not_ge ht))

/-- Uniform positive lower bound on `‖(w; q)_t‖` for all `‖w‖ ≤ 1 / 2` and `t : ℕ` when
`‖q‖ < 1`. -/
theorem exists_pos_le_norm_qPochhammer_of_norm_le_half {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (w : ℂ), ‖w‖ ≤ 1 / 2 → ∀ t : ℕ, L ≤ ‖TauCeti.qPochhammer w q t‖ := by
  have hqR : ‖(‖q‖ : ℂ)‖ < 1 := by simpa using hq
  have hhalf : ∀ k : ℕ, ((1 / 2 : ℝ) : ℂ) * (‖q‖ : ℂ) ^ k ≠ 1 := by
    intro k hk
    have hnorm := congrArg norm hk
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q),
      norm_one] at hnorm
    have hle : ‖(1 / 2 : ℝ)‖ * ‖q‖ ^ k ≤ 1 / 2 := by
      have h1 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      have h2 : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      nlinarith
    linarith
  obtain ⟨L, hLpos, hL⟩ := exists_pos_le_norm_qPochhammer hqR hhalf
  refine ⟨L, hLpos, fun w hw t ↦ ?_⟩
  have hle : ‖TauCeti.qPochhammer ((1 / 2 : ℝ) : ℂ) (‖q‖ : ℂ) t‖ ≤
      ‖TauCeti.qPochhammer w q t‖ := by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    have hqj : ‖q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hsub_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) * ‖q‖ ^ j := by nlinarith
    have hlhs :
        ‖(1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * (‖q‖ : ℂ) ^ j‖ = 1 - (1 / 2 : ℝ) * ‖q‖ ^ j := by
      rw [show (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * (‖q‖ : ℂ) ^ j =
          ((1 - (1 / 2 : ℝ) * ‖q‖ ^ j : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hsub_nonneg]
    rw [hlhs]
    have htri : 1 - ‖w * q ^ j‖ ≤ ‖(1 : ℂ) - w * q ^ j‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (w * q ^ j)
      simpa using h1
    have hmul : ‖w * q ^ j‖ ≤ (1 / 2 : ℝ) * ‖q‖ ^ j := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg q) j)
    linarith
  exact (hL t).trans hle

/-- Geometric decay bound on `∏_{j < t} (u - x q^j)` for small `u` and `‖x‖ ≤ 1`. -/
theorem prod_sub_pow_bound {q : ℂ} (hq : ‖q‖ < 1) {B : ℝ} (hB : 0 < B) (hB1 : B ≤ 1) :
    ∃ (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
      ∀ {u x : ℂ}, ‖u‖ ≤ δ → ‖x‖ ≤ 1 → ∀ t : ℕ,
        ‖∏ j ∈ Finset.range t, (u - x * q ^ j)‖ ≤ C * B ^ t := by
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (ge_mem_nhds (half_pos hB)))
  refine ⟨(2 / B) ^ M, B / 2, by positivity, half_pos hB, fun {u x} hu hx t ↦ ?_⟩
  rw [norm_prod]
  have h1B : 1 ≤ 2 / B := (one_le_div hB).mpr (by linarith)
  have hstep :
      (∏ j ∈ Finset.range t, ‖u - x * q ^ j‖) ≤
        ∏ j ∈ Finset.range t, (B * if j < M then 2 / B else 1) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    have htri : ‖u - x * q ^ j‖ ≤ ‖u‖ + ‖x‖ * ‖q‖ ^ j := by
      calc ‖u - x * q ^ j‖ ≤ ‖u‖ + ‖x * q ^ j‖ := norm_sub_le _ _
        _ = ‖u‖ + ‖x‖ * ‖q‖ ^ j := by rw [norm_mul, norm_pow]
    split_ifs with hj
    · rw [mul_div_cancel₀ _ hB.ne']
      have hqj : ‖q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      have hmul : ‖x‖ * ‖q‖ ^ j ≤ 1 := by
        calc ‖x‖ * ‖q‖ ^ j ≤ 1 * 1 :=
              mul_le_mul hx hqj (pow_nonneg (norm_nonneg q) j) zero_le_one
          _ = 1 := one_mul 1
      linarith
    · rw [mul_one]
      have hqj : ‖q‖ ^ j ≤ B / 2 := hM j (Nat.le_of_not_lt hj)
      have hmul : ‖x‖ * ‖q‖ ^ j ≤ B / 2 := by
        calc ‖x‖ * ‖q‖ ^ j ≤ 1 * (B / 2) :=
              mul_le_mul hx hqj (pow_nonneg (norm_nonneg q) j) zero_le_one
          _ = B / 2 := one_mul _
      linarith
  refine hstep.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB.le t)
  calc (∏ j ∈ Finset.range t, if j < M then 2 / B else 1)
      = ∏ _j ∈ (Finset.range t).filter (· < M), (2 / B) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = (2 / B) ^ ((Finset.range t).filter (· < M)).card := by rw [Finset.prod_const]
    _ ≤ (2 / B) ^ M := by
          refine pow_le_pow_right₀ h1B ?_
          have hsub : (Finset.range t).filter (· < M) ⊆ Finset.range M := fun j hj ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          exact (Finset.card_le_card hsub).trans (by simp)

/-- Scaling identity `(x / u; q)_t * u^t = ∏_{j < t} (u - x q^j)` for `u ≠ 0`. -/
theorem qPochhammer_div_mul_pow {K : Type*} [Field K] {x u q : K} (hu : u ≠ 0) (t : ℕ) :
    TauCeti.qPochhammer (x / u) q t * u ^ t = ∏ j ∈ Finset.range t, (u - x * q ^ j) := by
  have hpow : u ^ t = ∏ _j ∈ Finset.range t, u := by simp
  rw [TauCeti.qPochhammer_def, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  field_simp [hu]

/-- Evaluation of the confluent product `∏_{j < t} (0 - x q^j) = (-x)^t q^{\binom{t}{2}}`. -/
theorem prod_neg_mul_pow {R : Type*} [CommRing R] (x q : R) (t : ℕ) :
    (∏ j ∈ Finset.range t, (0 - x * q ^ j)) = (-x) ^ t * q ^ (t.choose 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right,
      pow_succ, pow_add]
    ring

/-! ### Confluent limit of Heine's second transformation -/

/-- Confluent limit of Heine's second ${}_2\phi_1$ transformation: for $\lVert q \rVert < 1$,
$r \in \mathbb{N}$, and $c q^{r + 1 + k} \ne 1$ for all $k \in \mathbb{N}$,
$\sum_{t = 0}^\infty \frac{q^{t^2} (c q^{2 r})^t}{(c q^{r + 1}; q)_t (q; q)_t} =
\frac{1}{(c q^{r + 1}; q)_\infty}
\sum_{t = 0}^\infty \frac{(q^r; q)_t (-c)^t q^{r t + t(t + 1)/2}}{(q; q)_t}$. -/
theorem madhya_heine_limit {c q : ℂ} (hq : ‖q‖ < 1) (r : ℕ)
    (hc : ∀ k : ℕ, c * q ^ (r + 1 + k) ≠ 1) :
    (∑' t : ℕ, q ^ (t ^ 2) * (c * q ^ (2 * r)) ^ t /
        (TauCeti.qPochhammer (c * q ^ (r + 1)) q t * TauCeti.qPochhammer q q t)) =
      (TauCeti.qPochhammerInf (c * q ^ (r + 1)) q)⁻¹ *
        ∑' t : ℕ, TauCeti.qPochhammer (q ^ r) q t * (-c) ^ t *
          q ^ (r * t + t * (t + 1) / 2) / TauCeti.qPochhammer q q t := by
  by_cases hc0 : c = 0
  · subst hc0
    have hL : (∑' t : ℕ, q ^ (t ^ 2) * ((0 : ℂ) * q ^ (2 * r)) ^ t /
        (TauCeti.qPochhammer (0 * q ^ (r + 1)) q t * TauCeti.qPochhammer q q t)) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro t ht; simp [zero_pow ht]
    have hR : (∑' t : ℕ, TauCeti.qPochhammer (q ^ r) q t * (-(0 : ℂ)) ^ t *
        q ^ (r * t + t * (t + 1) / 2) / TauCeti.qPochhammer q q t) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro t ht; simp [zero_pow ht]
    rw [hL, hR]; simp
  by_cases hq0 : q = 0
  · subst hq0
    have hL : (∑' t : ℕ, (0 : ℂ) ^ (t ^ 2) * (c * (0 : ℂ) ^ (2 * r)) ^ t /
        (TauCeti.qPochhammer (c * (0 : ℂ) ^ (r + 1)) 0 t *
          TauCeti.qPochhammer 0 0 t)) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro t ht
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
        simp [zero_pow ht2]
    have hR : (∑' t : ℕ, TauCeti.qPochhammer ((0 : ℂ) ^ r) 0 t * (-c) ^ t *
        (0 : ℂ) ^ (r * t + t * (t + 1) / 2) / TauCeti.qPochhammer 0 0 t) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro t ht
        have hpos : r * t + t * (t + 1) / 2 ≠ 0 := by
          cases t with
          | zero => contradiction
          | succ m =>
            have htri : 1 ≤ (m + 1) * (m + 1 + 1) / 2 :=
              Nat.div_pos (by nlinarith) (by norm_num)
            omega
        simp [zero_pow hpos]
    rw [hL, hR]
    simp [zero_pow (Nat.succ_ne_zero r)]
  set c' : ℂ := c * q ^ (r + 1)
  have hc'0 : c' ≠ 0 := mul_ne_zero hc0 (pow_ne_zero (r + 1) hq0)
  have hc'_ne : ∀ k : ℕ, c' * q ^ k ≠ 1 := fun k ↦ by
    dsimp only [c']; rw [mul_assoc, ← pow_add]; exact hc k
  have hc'_inf_ne : TauCeti.qPochhammerInf c' q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq hc'_ne
  have hq_self_ne : ∀ k : ℕ, q * q ^ k ≠ 1 := fun k hk ↦ by
    have h1 := congrArg norm hk
    rw [norm_mul, norm_pow, norm_one] at h1
    have h2 : ‖q‖ * ‖q‖ ^ k < 1 := by
      calc ‖q‖ * ‖q‖ ^ k ≤ ‖q‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg q)
        _ = ‖q‖ := mul_one _
        _ < 1 := hq
    linarith
  obtain ⟨Lq, hLq_pos, hLq⟩ := exists_pos_le_norm_qPochhammer hq hq_self_ne
  obtain ⟨Lc', hLc'_pos, hLc'⟩ := exists_pos_le_norm_qPochhammer hq hc'_ne
  obtain ⟨Lw, hLw_pos, hLw⟩ := exists_pos_le_norm_qPochhammer_of_norm_le_half hq
  set B : ℝ := 1 / (2 * (‖c‖ + 1))
  have hB_pos : 0 < B := by positivity
  have hB_le_one : B ≤ 1 := by
    dsimp only [B]
    rw [div_le_one (by positivity)]
    linarith [norm_nonneg c]
  have hBc_le : B * ‖c‖ ≤ 1 / 2 := by
    dsimp only [B]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [norm_nonneg c]
  obtain ⟨C0, δ0, hC0_nonneg, hδ0_pos, hprod_bd⟩ := prod_sub_pow_bound hq hB_pos hB_le_one
  set δ : ℝ := min δ0 (1 / (2 * (‖c‖ + 1)))
  have hδ_pos : 0 < δ := lt_min hδ0_pos (by positivity)
  have hδ_le_δ0 : δ ≤ δ0 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 :=
    (min_le_right _ _).trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [norm_nonneg c])
  have hδc_le : δ * ‖c‖ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (‖c‖ + 1)) := min_le_right _ _
    calc δ * ‖c‖ ≤ 1 / (2 * (‖c‖ + 1)) * ‖c‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg c)
      _ ≤ 1 / 2 := hBc_le
  set u : ℕ → ℂ := fun n ↦ Complex.ofReal (δ / (n + 1 : ℝ))
  have hu_pos : ∀ n : ℕ, 0 < δ / (n + 1 : ℝ) := fun n ↦ div_pos hδ_pos (by positivity)
  have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n ↦ by
    dsimp only [u]; exact Complex.ofReal_ne_zero.mpr (hu_pos n).ne'
  have hu_norm_le : ∀ n : ℕ, ‖u n‖ ≤ δ := fun n ↦ by
    dsimp only [u]
    rw [Complex.norm_real, Real.norm_of_nonneg (hu_pos n).le]
    exact div_le_self hδ_pos.le (by linarith)
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun n : ℕ ↦ δ / (n + 1 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa only [u, Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  set Lterm : ℕ → ℕ → ℂ := fun n t ↦
    (∏ j ∈ Finset.range t, (u n - q * q ^ j)) *
      (∏ j ∈ Finset.range t, (u n - 1 * q ^ j)) * (c * q ^ (2 * r)) ^ t /
      (TauCeti.qPochhammer c' q t * TauCeti.qPochhammer q q t)
  set Rterm : ℕ → ℕ → ℂ := fun n t ↦
    TauCeti.qPochhammer (q ^ r) q t * (∏ j ∈ Finset.range t, (u n - 1 * q ^ j)) *
      (c * q ^ (r + 1)) ^ t /
      (TauCeti.qPochhammer q q t * TauCeti.qPochhammer (u n * c * q ^ (2 * r)) q t)
  set pref : ℕ → ℂ := fun n ↦
    (TauCeti.qPochhammerInf (c' * u n) q * TauCeti.qPochhammerInf (u n * c * q ^ (2 * r)) q) /
      (TauCeti.qPochhammerInf c' q * TauCeti.qPochhammerInf ((u n) ^ 2 * c * q ^ (2 * r)) q)
  have hheine : ∀ n : ℕ, (∑' t : ℕ, Lterm n t) = pref n * ∑' t : ℕ, Rterm n t := by
    intro n
    have hun := hu_ne n
    have hun_le := hu_norm_le n
    have hzn : ‖(u n) ^ 2 * c * q ^ (2 * r)‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc ‖u n‖ ^ 2 * ‖c‖ * ‖q‖ ^ (2 * r)
          ≤ δ ^ 2 * ‖c‖ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
        _ = δ * (δ * ‖c‖) := by ring
        _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hδ_le_half hδc_le (by positivity) (by norm_num)
        _ < 1 := by norm_num
    have hcbn : ‖c' / (1 / u n)‖ < 1 := by
      rw [div_div_eq_mul_div, div_one, norm_mul]
      calc ‖c'‖ * ‖u n‖ = ‖c‖ * ‖q‖ ^ (r + 1) * ‖u n‖ := by
            dsimp only [c']; rw [norm_mul, norm_pow]
        _ ≤ ‖c‖ * 1 * δ := by
            gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
        _ = δ * ‖c‖ := by ring
        _ ≤ 1 / 2 := hδc_le
        _ < 1 := by norm_num
    have hbzn_norm : ‖(1 / u n) * ((u n) ^ 2 * c * q ^ (2 * r))‖ ≤ 1 / 2 := by
      rw [show (1 / u n) * ((u n) ^ 2 * c * q ^ (2 * r)) = u n * c * q ^ (2 * r) by
        field_simp [hun], norm_mul, norm_mul, norm_pow]
      calc ‖u n‖ * ‖c‖ * ‖q‖ ^ (2 * r)
          ≤ δ * ‖c‖ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
        _ = δ * ‖c‖ := mul_one _
        _ ≤ 1 / 2 := hδc_le
    have hbzn : ∀ k : ℕ, (1 / u n) * ((u n) ^ 2 * c * q ^ (2 * r)) * q ^ k ≠ 1 := by
      intro k hk
      have h1 := congrArg norm hk
      rw [norm_mul, norm_pow, norm_one] at h1
      have h2 : ‖(1 / u n) * ((u n) ^ 2 * c * q ^ (2 * r))‖ * ‖q‖ ^ k ≤ 1 / 2 := by
        calc _ ≤ (1 / 2) * 1 := mul_le_mul hbzn_norm (pow_le_one₀ (norm_nonneg q) hq.le)
              (pow_nonneg (norm_nonneg q) k) (by norm_num)
          _ = 1 / 2 := mul_one _
      linarith
    have hH := QCalculus.phi21_heine_second (q / u n) hq hzn hcbn
      (one_div_ne_zero hun) hc'0 hc'_ne hbzn
    rw [QCalculus.phi21_eq_tsum, QCalculus.phi21_eq_tsum] at hH
    have habzc : (q / u n) * (1 / u n) * ((u n) ^ 2 * c * q ^ (2 * r)) / c' = q ^ r := by
      dsimp only [c']
      have hpow : q * q ^ (2 * r) = q ^ r * q ^ (r + 1) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      field_simp [hun, hc0, pow_ne_zero (r + 1) hq0]
      linear_combination c * hpow
    have hbz_eq : (1 / u n) * ((u n) ^ 2 * c * q ^ (2 * r)) = u n * c * q ^ (2 * r) := by
      field_simp [hun]
    have hcb_eq : c' / (1 / u n) = c' * u n := by rw [div_div_eq_mul_div, div_one]
    rw [habzc, hbz_eq, hcb_eq] at hH
    convert hH using 1
    · refine tsum_congr fun t ↦ ?_
      dsimp only [Lterm]
      rw [← qPochhammer_div_mul_pow hun t, ← qPochhammer_div_mul_pow hun t]
      have hpow :
          ((u n) ^ 2 * c * q ^ (2 * r)) ^ t =
            (u n) ^ t * (u n) ^ t * (c * q ^ (2 * r)) ^ t := by
        rw [show (u n) ^ 2 * c * q ^ (2 * r) = u n * u n * (c * q ^ (2 * r)) by ring,
          mul_pow, mul_pow]
      rw [hpow]; ring
    · congr 1
      refine tsum_congr fun t ↦ ?_
      dsimp only [Rterm, c']
      rw [← qPochhammer_div_mul_pow hun t]
      rw [mul_pow]; ring
  have hL_tend :
      Filter.Tendsto (fun n : ℕ ↦ ∑' t : ℕ, Lterm n t) Filter.atTop
        (nhds (∑' t : ℕ, q ^ (t ^ 2) * (c * q ^ (2 * r)) ^ t /
          (TauCeti.qPochhammer c' q t * TauCeti.qPochhammer q q t))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun t : ℕ ↦ (C0 ^ 2 / (Lc' * Lq)) * (1 / 2 : ℝ) ^ t)
      ((summable_geometric_two).mul_left _) (fun t ↦ ?_)
      (Filter.Eventually.of_forall fun n t ↦ ?_)
    · have hp1 : Filter.Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range t, (u n - q * q ^ j))
          Filter.atTop (nhds ((-q) ^ t * q ^ (t.choose 2))) := by
        rw [← prod_neg_mul_pow q q t]
        exact tendsto_finsetProd _ fun j _ ↦ hu_tend.sub tendsto_const_nhds
      have hp2 : Filter.Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range t, (u n - 1 * q ^ j))
          Filter.atTop (nhds ((-1 : ℂ) ^ t * q ^ (t.choose 2))) := by
        rw [← prod_neg_mul_pow 1 q t]
        exact tendsto_finsetProd _ fun j _ ↦ hu_tend.sub tendsto_const_nhds
      have hlim_eq :
          ((-q) ^ t * q ^ (t.choose 2)) * ((-1 : ℂ) ^ t * q ^ (t.choose 2)) = q ^ (t ^ 2) := by
        rw [neg_eq_neg_one_mul q, mul_pow]
        calc (-1 : ℂ) ^ t * q ^ t * q ^ (t.choose 2) * ((-1 : ℂ) ^ t * q ^ (t.choose 2))
            = ((-1 : ℂ) * (-1 : ℂ)) ^ t * q ^ (2 * t.choose 2 + t) := by
              rw [mul_pow, two_mul, pow_add, pow_add]; ring
          _ = q ^ (t ^ 2) := by rw [two_mul_choose_two_add_self]; norm_num
      have hcomp :=
        ((hp1.mul hp2).mul (tendsto_const_nhds (x := (c * q ^ (2 * r)) ^ t))).div_const
          (TauCeti.qPochhammer c' q t * TauCeti.qPochhammer q q t)
      simpa [Lterm, hlim_eq] using hcomp
    · dsimp only [Lterm]
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, norm_pow]
      have h1 := hprod_bd (hu_norm_le n |>.trans hδ_le_δ0) (x := q) hq.le t
      have h2 := hprod_bd (hu_norm_le n |>.trans hδ_le_δ0) (x := 1) (by simp) t
      have hden : Lc' * Lq ≤ ‖TauCeti.qPochhammer c' q t‖ * ‖TauCeti.qPochhammer q q t‖ :=
        mul_le_mul (hLc' t) (hLq t) hLq_pos.le (norm_nonneg _)
      have hnum :
          ‖∏ j ∈ Finset.range t, (u n - q * q ^ j)‖ *
              ‖∏ j ∈ Finset.range t, (u n - 1 * q ^ j)‖ * (‖c‖ * ‖q‖ ^ (2 * r)) ^ t ≤
            C0 ^ 2 * (1 / 2 : ℝ) ^ t := by
        have hbase : B * B * (‖c‖ * ‖q‖ ^ (2 * r)) ≤ 1 / 2 := by
          calc B * B * (‖c‖ * ‖q‖ ^ (2 * r))
              ≤ 1 * B * (‖c‖ * 1) := by
                gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
            _ = B * ‖c‖ := by ring
            _ ≤ 1 / 2 := hBc_le
        calc _ ≤ (C0 * B ^ t) * (C0 * B ^ t) * (‖c‖ * ‖q‖ ^ (2 * r)) ^ t := by gcongr
          _ = C0 ^ 2 * (B * B * (‖c‖ * ‖q‖ ^ (2 * r))) ^ t := by
              rw [mul_pow, mul_pow]; ring
          _ ≤ C0 ^ 2 * (1 / 2 : ℝ) ^ t := by gcongr
      calc _ ≤ (C0 ^ 2 * (1 / 2 : ℝ) ^ t) / (Lc' * Lq) :=
            div_le_div₀ (by positivity) hnum (mul_pos hLc'_pos hLq_pos) hden
        _ = C0 ^ 2 / (Lc' * Lq) * (1 / 2 : ℝ) ^ t := by ring
  have hR_sum_tend :
      Filter.Tendsto (fun n : ℕ ↦ ∑' t : ℕ, Rterm n t) Filter.atTop
        (nhds (∑' t : ℕ, TauCeti.qPochhammer (q ^ r) q t * (-c) ^ t *
          q ^ (r * t + t * (t + 1) / 2) / TauCeti.qPochhammer q q t)) := by
    set E : ℝ := Real.exp (‖q ^ r‖ / (1 - ‖q‖))
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun t : ℕ ↦ (E * C0 / (Lq * Lw)) * (1 / 2 : ℝ) ^ t)
      ((summable_geometric_two).mul_left _) (fun t ↦ ?_)
      (Filter.Eventually.of_forall fun n t ↦ ?_)
    · have hp : Filter.Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range t, (u n - 1 * q ^ j))
          Filter.atTop (nhds ((-1 : ℂ) ^ t * q ^ (t.choose 2))) := by
        rw [← prod_neg_mul_pow 1 q t]
        exact tendsto_finsetProd _ fun j _ ↦ hu_tend.sub tendsto_const_nhds
      have harg : Filter.Tendsto (fun n : ℕ ↦ u n * c * q ^ (2 * r)) Filter.atTop (nhds 0) := by
        simpa using (hu_tend.mul tendsto_const_nhds).mul tendsto_const_nhds
      have hden : Filter.Tendsto
          (fun n : ℕ ↦ TauCeti.qPochhammer (u n * c * q ^ (2 * r)) q t)
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto
            (fun n : ℕ ↦ ∏ j ∈ Finset.range t, (1 - (u n * c * q ^ (2 * r)) * q ^ j))
            Filter.atTop (nhds (∏ _j ∈ Finset.range t, (1 : ℂ))) :=
          tendsto_finsetProd _ fun j _ ↦ by
            simpa using tendsto_const_nhds.sub (harg.mul tendsto_const_nhds)
        simpa [TauCeti.qPochhammer_def] using h1
      have hnum_eq :
          TauCeti.qPochhammer (q ^ r) q t * ((-1 : ℂ) ^ t * q ^ (t.choose 2)) *
              (c * q ^ (r + 1)) ^ t =
            TauCeti.qPochhammer (q ^ r) q t * (-c) ^ t * q ^ (r * t + t * (t + 1) / 2) := by
        rw [mul_pow, ← pow_mul, neg_eq_neg_one_mul c, mul_pow, ← choose_two_add_self t,
          show (r + 1) * t = r * t + t by ring,
          show r * t + (t.choose 2 + t) = t.choose 2 + (r * t + t) by omega, pow_add]
        ring
      have hden_ne : TauCeti.qPochhammer q q t * 1 ≠ 0 := by
        rw [mul_one]
        exact (TauCeti.qPochhammer_ne_zero_iff).mpr fun k _ ↦ hq_self_ne k
      have hcomp :=
        (((tendsto_const_nhds (x := TauCeti.qPochhammer (q ^ r) q t)).mul hp).mul
          (tendsto_const_nhds (x := (c * q ^ (r + 1)) ^ t))).div
          ((tendsto_const_nhds (x := TauCeti.qPochhammer q q t)).mul hden) hden_ne
      simpa [Rterm, hnum_eq] using hcomp.congr fun n ↦ Pi.div_apply _ _ n
    · dsimp only [Rterm]
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, norm_pow]
      have h1 : ‖TauCeti.qPochhammer (q ^ r) q t‖ ≤ E :=
        QCalculus.norm_qPochhammer_le_exp _ hq t
      have h2 := hprod_bd (hu_norm_le n |>.trans hδ_le_δ0) (x := 1) (by simp) t
      have hwnorm : ‖u n * c * q ^ (2 * r)‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_mul, norm_pow]
        calc ‖u n‖ * ‖c‖ * ‖q‖ ^ (2 * r)
            ≤ δ * ‖c‖ * 1 := by
              gcongr
              · exact hu_norm_le n
              · exact pow_le_one₀ (norm_nonneg q) hq.le
          _ = δ * ‖c‖ := mul_one _
          _ ≤ 1 / 2 := hδc_le
      have hden :
          Lq * Lw ≤ ‖TauCeti.qPochhammer q q t‖ *
            ‖TauCeti.qPochhammer (u n * c * q ^ (2 * r)) q t‖ :=
        mul_le_mul (hLq t) (hLw _ hwnorm t) hLw_pos.le (norm_nonneg _)
      have hnum :
          ‖TauCeti.qPochhammer (q ^ r) q t‖ * ‖∏ j ∈ Finset.range t, (u n - 1 * q ^ j)‖ *
              (‖c‖ * ‖q‖ ^ (r + 1)) ^ t ≤
            E * C0 * (1 / 2 : ℝ) ^ t := by
        have hbase : B * (‖c‖ * ‖q‖ ^ (r + 1)) ≤ 1 / 2 := by
          calc B * (‖c‖ * ‖q‖ ^ (r + 1))
              ≤ B * (‖c‖ * 1) := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
            _ = B * ‖c‖ := by ring
            _ ≤ 1 / 2 := hBc_le
        calc _ ≤ E * (C0 * B ^ t) * (‖c‖ * ‖q‖ ^ (r + 1)) ^ t := by gcongr
          _ = E * C0 * (B * (‖c‖ * ‖q‖ ^ (r + 1))) ^ t := by rw [mul_pow]; ring
          _ ≤ E * C0 * (1 / 2 : ℝ) ^ t := by gcongr
      calc _ ≤ (E * C0 * (1 / 2 : ℝ) ^ t) / (Lq * Lw) :=
            div_le_div₀ (by positivity) hnum (mul_pos hLq_pos hLw_pos) hden
        _ = E * C0 / (Lq * Lw) * (1 / 2 : ℝ) ^ t := by ring
  have hpref_tend : Filter.Tendsto pref Filter.atTop (nhds (TauCeti.qPochhammerInf c' q)⁻¹) := by
    have h1 := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq
      (show Filter.Tendsto (fun n : ℕ ↦ c' * u n) Filter.atTop (nhds 0) by
        simpa using tendsto_const_nhds.mul hu_tend)
    have h2 := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq
      (show Filter.Tendsto (fun n : ℕ ↦ u n * c * q ^ (2 * r)) Filter.atTop (nhds 0) by
        simpa using (hu_tend.mul tendsto_const_nhds).mul tendsto_const_nhds)
    have h3 := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq
      (show Filter.Tendsto (fun n : ℕ ↦ (u n) ^ 2 * c * q ^ (2 * r)) Filter.atTop (nhds 0) by
        simpa using ((hu_tend.pow 2).mul tendsto_const_nhds).mul tendsto_const_nhds)
    have hcomp := (h1.mul h2).div (tendsto_const_nhds.mul h3) (by simpa using hc'_inf_ne)
    simpa [pref] using hcomp.congr fun n ↦ Pi.div_apply _ _ n
  exact tendsto_nhds_unique (hL_tend.congr fun n ↦ hheine n) (hpref_tend.mul hR_sum_tend)

end Papers.arxiv_2011_07767
