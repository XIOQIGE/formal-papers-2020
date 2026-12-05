module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman, Conall Kelly, and Alexandra Rodkina, "Stabilization of cycles with stochastic
prediction-based and target-oriented control", arXiv:2012.11086 (v1),
https://arxiv.org/abs/2012.11086. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2012_11086.General
public import Papers.arxiv_2012_11086.Cycles

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulsed Stochastic Target-Oriented Control (TOC)

This module formalizes pulsed stochastic target-oriented control (TOC) for scalar difference
equations around both point equilibria and periodic `d`-cycles, establishing local and global
almost-sure and deterministic stabilization results by reduction to the general pulsed control
framework and cycle iterate estimates.

## Main declarations

- `Papers.arxiv_2012_11086.tocG`, `Papers.arxiv_2012_11086.tocModulus`: TOC control map
  `(1 - α - l * v) * g z` and local multiplicative modulus `|1 - α - l * v| * L`.
- `Papers.arxiv_2012_11086.IsTocPointSol`, `Papers.arxiv_2012_11086.tocPointSol`,
  `Papers.arxiv_2012_11086.isTocPointSol_iff_isPulsedControlSol`: pulsed point-equilibrium TOC
  recurrence, canonical recursive solution, and equivalence with shifted pulsed control around `0`.
- `Papers.arxiv_2012_11086.toc_point_local_stab`, `Papers.arxiv_2012_11086.toc_point_sure_stab`:
  local stochastic and deterministic stabilization of a point equilibrium `K`.
- `Papers.arxiv_2012_11086.IsTocCycleSol`, `Papers.arxiv_2012_11086.tocCycleSol`,
  `Papers.arxiv_2012_11086.IsTocCycleSol.subseq_isTocPointSol`: `m * d`-pulsed cycle TOC
  recurrence targeting `K₁` and its exact subsequence reduction at multiples of `m * d`.
- `Papers.arxiv_2012_11086.tocCycle_between_bound`,
  `Papers.arxiv_2012_11086.tocCycle_between_bound_of_ge_one`,
  `Papers.arxiv_2012_11086.tocCycle_eventually_between_bound`,
  `Papers.arxiv_2012_11086.toc_cycle_local_stab`,
  `Papers.arxiv_2012_11086.toc_cycle_sure_stab`: intermediate cycle bounds and local stabilization
  of all phases of a `d`-cycle.
- `Papers.arxiv_2012_11086.toc_point_global_stab`,
  `Papers.arxiv_2012_11086.toc_point_global_sure_stab`,
  `Papers.arxiv_2012_11086.toc_cycle_global_stab`,
  `Papers.arxiv_2012_11086.toc_cycle_global_sure_stab`: global stochastic and deterministic TOC
  stabilization of point equilibria and `d`-cycles.

## Source correspondence

Formalizes Section II.A and its Appendix proofs from `arXiv:2012.11086v1`:
- Eqs. (20)–(21): `tocG`, `tocModulus`, `isTocPointSol_iff_isPulsedControlSol`
- Eq. (19): `IsTocPointSol`, `tocPointSol`
- Theorem II.11: `toc_point_local_stab`, `toc_point_sure_stab`
- Eqs. (26) and (28): `IsTocCycleSol`, `tocCycleSol`, `IsTocCycleSol.subseq_isTocPointSol`
- Lemma II.13: `tocCycle_between_bound`, `tocCycle_between_bound_of_ge_one`,
  `tocCycle_eventually_between_bound`
- Theorem II.14: `toc_cycle_local_stab`, `toc_cycle_sure_stab`
- Theorem II.15: `toc_point_global_stab`, `toc_point_global_sure_stab`,
  `toc_cycle_global_stab`, `toc_cycle_global_sure_stab`

## Formalization notes

In `arXiv:2012.11086v1` (see `Papers/arxiv-2012.11086/README.md`, `## Formalization Notes`):
- Theorem II.11 (line 579) prints `\lim_{n \to \infty} x_n(\omega) = 0` instead of `= K`;
  `toc_point_local_stab` and `toc_point_sure_stab` prove convergence to `K`.
- Eq. (28) defines `y_s := x_{(s-1)md}` and `\bar{\xi}_s := \xi_{(s-1)md}` for `s \in \mathbb{N}`,
  referencing `\xi_0` at `s = 1`; we use the 0-indexed subsequence `s ↦ x (s * (m * d))` driven
  by the 1-indexed noise `s ↦ ξ (s * (m * d))`.
- Lemma II.13 (lines 654–666) inserts an extra factor `|1 - α + l|^{m-1}` as if control were
  applied every `d`-th step instead of every `md`-th step (Eq. (26)), which does not hold when
  `m ≥ 2` and `|1 - α + l| < 1`. `tocCycle_between_bound` gives the sharp bound with `L(d)^m`, and
  `tocCycle_between_bound_of_ge_one` recovers the stated formula when `1 ≤ |1 - α + l|` or `m = 1`.
- Theorem II.14 writes `K_{\bar{j}}` instead of `K_{\bar{j}+1}` (`cyclePt hd K j`) for `0 ≤ j < d`.
-/

public section

namespace Papers.«arxiv_2012_11086»

open MeasureTheory ProbabilityTheory Filter Topology Function

/-! ### Private Auxiliary Lemmas -/

private lemma not_dvd_mul_add_succ_toc {k m j : ℕ} (hj : j + 1 < k) :
    ¬ k ∣ m * k + j + 1 := by
  intro hdvd
  have h1 : k ∣ j + 1 := by
    have h2 : k ∣ m * k := dvd_mul_left k m
    have h3 : m * k + (j + 1) = m * k + j + 1 := by omega
    rw [← h3] at hdvd
    exact (Nat.dvd_add_right h2).mp hdvd
  have hle := Nat.le_of_dvd (Nat.succ_pos j) h1
  omega

private lemma abs_toc_coef_le (α l v : ℝ) (hv : |v| ≤ 1) :
    |1 - α - l * v| ≤ |1 - α| + |l| := by
  calc |1 - α - l * v|
      ≤ |1 - α| + |l * v| := abs_sub _ _
    _ = |1 - α| + |l| * |v| := by rw [abs_mul]
    _ ≤ |1 - α| + |l| * 1 := by gcongr
    _ = |1 - α| + |l| := by rw [mul_one]

private lemma toc_sure_mul_lt {k : ℕ} {L α l : ℝ} (hk : 1 ≤ k)
    (hML : (|1 - α| + |l|) * L ^ k < 1) :
    ((|1 - α| + |l|) * L) * L ^ (k - 1) < 1 := by
  have hk_eq : 1 + (k - 1) = k := Nat.add_sub_of_le hk
  have hmul : ((|1 - α| + |l|) * L) * L ^ (k - 1) = (|1 - α| + |l|) * L ^ k := by
    calc ((|1 - α| + |l|) * L) * L ^ (k - 1)
        = (|1 - α| + |l|) * (L ^ 1 * L ^ (k - 1)) := by ring
      _ = (|1 - α| + |l|) * L ^ (1 + (k - 1)) := by rw [← pow_add]
      _ = (|1 - α| + |l|) * L ^ k := by rw [hk_eq]
  rwa [hmul]

private lemma nat_mul_add_div_mod (n d m j : ℕ) :
    n * d + j = (n / m) * (m * d) + ((n % m) * d + j) := by
  have hdm : (n / m) * m + n % m = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n m
  calc n * d + j
      = ((n / m) * m + n % m) * d + j := by rw [hdm]
    _ = (n / m) * (m * d) + ((n % m) * d + j) := by ring

private lemma subseq_mul_ae_nz_and_log_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : IsBoundedIID μ ξ) {k : ℕ} (hk : 1 ≤ k) {α l : ℝ}
    (hae_nz : ∀ᵐ ω ∂μ, 1 - α - l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - α - l * ξ 1 ω|) μ) :
    (∀ᵐ ω ∂μ, 1 - α - l * ξ (1 * k) ω ≠ 0) ∧
      Integrable (fun ω ↦ Real.log |1 - α - l * ξ (1 * k) ω|) μ ∧
      ∫ ω, Real.log |1 - α - l * ξ (1 * k) ω| ∂μ =
        ∫ ω, Real.log |1 - α - l * ξ 1 ω| ∂μ := by
  have hident : IdentDistrib (ξ (1 * k)) (ξ 1) μ μ :=
    hξ.identDistrib (by omega : 1 ≤ 1 * k)
  have hset : MeasurableSet ((fun v : ℝ ↦ 1 - α - l * v) ⁻¹' {0}) :=
    (measurableSet_singleton (0 : ℝ)).preimage (by fun_prop : Measurable fun v : ℝ ↦ 1 - α - l * v)
  have hae_k : ∀ᵐ ω ∂μ, 1 - α - l * ξ (1 * k) ω ≠ 0 := by
    have h0 : μ (ξ 1 ⁻¹' ((fun v : ℝ ↦ 1 - α - l * v) ⁻¹' {0})) = 0 := by
      change μ {ω | 1 - α - l * ξ 1 ω = 0} = 0
      simpa [ae_iff] using hae_nz
    have hk0 : μ (ξ (1 * k) ⁻¹' ((fun v : ℝ ↦ 1 - α - l * v) ⁻¹' {0})) = 0 := by
      rw [← Measure.map_apply (hξ.measurable (by omega : 1 ≤ 1 * k)) hset, hident.map_eq,
        Measure.map_apply (hξ.measurable le_rfl) hset]
      exact h0
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact hk0
  have hφ_meas : Measurable (fun v : ℝ ↦ Real.log |1 - α - l * v|) :=
    Real.measurable_log.comp (continuous_abs.measurable.comp (by fun_prop))
  have hlog_ident : IdentDistrib (fun ω ↦ Real.log |1 - α - l * ξ (1 * k) ω|)
      (fun ω ↦ Real.log |1 - α - l * ξ 1 ω|) μ μ :=
    hident.comp hφ_meas
  exact ⟨hae_k, hlog_ident.integrable_iff.mpr hint, hlog_ident.integral_eq⟩

private lemma squeeze_cycle_phase {Ω : Type*} {d m j : ℕ} (hm : 1 ≤ m)
    {K : Fin d → ℝ} {hd : 0 < d} (C : ℝ) {x : ℕ → Ω → ℝ} {ω : Ω}
    (htend : Tendsto (fun s ↦ x (s * (m * d)) ω) atTop (𝓝 (K ⟨0, hd⟩)))
    (hbdd : ∀ᶠ n in atTop,
      |x (n * d + j) ω - cyclePt hd K j| ≤
        C * |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩|) :
    Tendsto (fun n ↦ x (n * d + j) ω) atTop (𝓝 (cyclePt hd K j)) := by
  have hdiv : Tendsto (fun n ↦ n / m) atTop atTop :=
    Nat.tendsto_div_const_atTop (by omega)
  have hsub : Tendsto (fun n ↦ C * |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩|) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun s ↦ |x (s * (m * d)) ω - K ⟨0, hd⟩|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp htend
    simpa [mul_zero] using (hnorm.comp hdiv).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hsub
  filter_upwards [hbdd] with n hn
  simpa [Real.norm_eq_abs] using hn

/-! ### 1. Point Equilibrium Target-Oriented Control -/

/-- The shifted TOC controlled map `G(z, α, l, v) = (1 - α - l * v) * g z`. -/
@[expose] def tocG (g : ℝ → ℝ) (z α l v : ℝ) : ℝ :=
  (1 - α - l * v) * g z

/-- Unfolding lemma for `tocG`. -/
@[simp]
theorem tocG_def (g : ℝ → ℝ) (z α l v : ℝ) :
    tocG g z α l v = (1 - α - l * v) * g z :=
  rfl

/-- Local multiplicative modulus `|1 - α - l * v| * L` for TOC control. -/
@[expose] def tocModulus (L α l v : ℝ) : ℝ :=
  |1 - α - l * v| * L

/-- Unfolding lemma for `tocModulus`. -/
@[simp]
theorem tocModulus_def (L α l v : ℝ) :
    tocModulus L α l v = |1 - α - l * v| * L :=
  rfl

/-- Predicate stating that `x` solves the pulsed stochastic TOC recurrence targeting `K` at
every `k`-th step. -/
def IsTocPointSol {Ω : Type*} (f : ℝ → ℝ) (K : ℝ) (k : ℕ) (α l : ℝ)
    (ξ : ℕ → Ω → ℝ) (x : ℕ → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (ω : Ω),
    x (n + 1) ω =
      if k ∣ (n + 1) then
        (1 - α - l * ξ (n + 1) ω) * f (x n ω) + (α + l * ξ (n + 1) ω) * K
      else f (x n ω)

/-- Unfolding lemma for `IsTocPointSol`. -/
theorem isTocPointSol_def {Ω : Type*} {f : ℝ → ℝ} {K : ℝ} {k : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} :
    IsTocPointSol f K k α l ξ x ↔
      ∀ (n : ℕ) (ω : Ω),
        x (n + 1) ω =
          if k ∣ (n + 1) then
            (1 - α - l * ξ (n + 1) ω) * f (x n ω) + (α + l * ξ (n + 1) ω) * K
          else f (x n ω) :=
  Iff.rfl

/-- Control-step identity for a solution of `IsTocPointSol`. -/
theorem IsTocPointSol.step_dvd {Ω : Type*} {f : ℝ → ℝ} {K : ℝ} {k : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsTocPointSol f K k α l ξ x) {n : ℕ} (hdvd : k ∣ n + 1) (ω : Ω) :
    x (n + 1) ω = (1 - α - l * ξ (n + 1) ω) * f (x n ω) + (α + l * ξ (n + 1) ω) * K := by
  simpa [hdvd] using hx n ω

/-- Uncontrolled-step identity for a solution of `IsTocPointSol`. -/
theorem IsTocPointSol.step_not_dvd {Ω : Type*} {f : ℝ → ℝ} {K : ℝ} {k : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsTocPointSol f K k α l ξ x) {n : ℕ} (hndvd : ¬ k ∣ n + 1)
    (ω : Ω) :
    x (n + 1) ω = f (x n ω) := by
  simpa [hndvd] using hx n ω

/-- Equivalence between `IsTocPointSol` around `K` and `IsPulsedControlSol` around `0` for the
shifted map `z ↦ f (z + K) - K` and shifted trajectory `n ω ↦ x n ω - K`. -/
theorem isTocPointSol_iff_isPulsedControlSol {Ω : Type*} {f : ℝ → ℝ} {K : ℝ} {k : ℕ}
    {α l : ℝ} {ξ x : ℕ → Ω → ℝ} :
    IsTocPointSol f K k α l ξ x ↔
      IsPulsedControlSol (fun z ↦ f (z + K) - K) (tocG (fun z ↦ f (z + K) - K))
        k α l ξ (fun n ω ↦ x n ω - K) := by
  rw [isTocPointSol_def, isPulsedControlSol_def]
  constructor
  · intro hx n ω
    by_cases hdvd : k ∣ n + 1
    · simp only [hdvd, ↓reduceIte, tocG_def, sub_add_cancel]
      rw [hx n ω]
      simp only [hdvd, ↓reduceIte]
      ring
    · simp only [hdvd, ↓reduceIte, sub_add_cancel]
      rw [hx n ω]
      simp only [hdvd, ↓reduceIte]
  · intro hz n ω
    by_cases hdvd : k ∣ n + 1
    · have h1 := hz n ω
      simp only [hdvd, ↓reduceIte, tocG_def, sub_add_cancel] at h1
      simp only [hdvd, ↓reduceIte]
      linarith
    · have h1 := hz n ω
      simp only [hdvd, ↓reduceIte, sub_add_cancel] at h1
      simp only [hdvd, ↓reduceIte]
      linarith

/-- Canonical recursive solution to the pulsed stochastic TOC recurrence starting from `x₀`. -/
@[expose] def tocPointSol {Ω : Type*} (f : ℝ → ℝ) (K : ℝ) (k : ℕ) (α l : ℝ)
    (ξ : ℕ → Ω → ℝ) (x₀ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, ω => x₀ ω
  | n + 1, ω =>
    if k ∣ (n + 1) then
      (1 - α - l * ξ (n + 1) ω) * f (tocPointSol f K k α l ξ x₀ n ω) +
        (α + l * ξ (n + 1) ω) * K
    else f (tocPointSol f K k α l ξ x₀ n ω)

/-- Initial value of `tocPointSol`. -/
@[simp]
theorem tocPointSol_zero {Ω : Type*} (f : ℝ → ℝ) (K : ℝ) (k : ℕ) (α l : ℝ)
    (ξ : ℕ → Ω → ℝ) (x₀ : Ω → ℝ) (ω : Ω) :
    tocPointSol f K k α l ξ x₀ 0 ω = x₀ ω :=
  rfl

/-- Recursive step of `tocPointSol`. -/
@[simp]
theorem tocPointSol_succ {Ω : Type*} (f : ℝ → ℝ) (K : ℝ) (k : ℕ) (α l : ℝ)
    (ξ : ℕ → Ω → ℝ) (x₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    tocPointSol f K k α l ξ x₀ (n + 1) ω =
      if k ∣ (n + 1) then
        (1 - α - l * ξ (n + 1) ω) * f (tocPointSol f K k α l ξ x₀ n ω) +
          (α + l * ξ (n + 1) ω) * K
      else f (tocPointSol f K k α l ξ x₀ n ω) :=
  rfl

/-- `tocPointSol` satisfies `IsTocPointSol`. -/
theorem isTocPointSol_tocPointSol {Ω : Type*} (f : ℝ → ℝ) (K : ℝ) (k : ℕ) (α l : ℝ)
    (ξ : ℕ → Ω → ℝ) (x₀ : Ω → ℝ) :
    IsTocPointSol f K k α l ξ (tocPointSol f K k α l ξ x₀) :=
  fun _ _ ↦ rfl

/-- Any solution to `IsTocPointSol` agrees with `tocPointSol` started from `x 0`. -/
theorem IsTocPointSol.eq_tocPointSol {Ω : Type*} {f : ℝ → ℝ} {K : ℝ} {k : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsTocPointSol f K k α l ξ x) :
    x = tocPointSol f K k α l ξ (x 0) := by
  funext n ω
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hx n ω, tocPointSol_succ, ih]

/-- Between control pulses (`j < k`), a solution of `IsTocPointSol` evolves by uncontrolled
iteration of `f`. -/
theorem IsTocPointSol.iterate_add_eq {Ω : Type*} {f : ℝ → ℝ} {K : ℝ} {k : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsTocPointSol f K k α l ξ x) (s : ℕ) {j : ℕ} (hj : j < k)
    (ω : Ω) :
    x (s * k + j) ω = f^[j] (x (s * k) ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := hx.step_not_dvd (not_dvd_mul_add_succ_toc (m := s) hj) ω
    rw [← Nat.add_assoc, hstep, ih (Nat.lt_of_succ_lt hj), Function.iterate_succ_apply']

private lemma tocModulus_setup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} {L α l : ℝ} {k : ℕ}
    (hL : 1 ≤ L) (hae_nz : ∀ᵐ ω ∂μ, 1 - α - l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - α - l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |1 - α - l * ξ 1 ω| ∂μ) > (k : ℝ) * Real.log L) :
    Measurable (tocModulus L α l) ∧
      (∀ v, |v| ≤ 1 → 0 ≤ tocModulus L α l v ∧ tocModulus L α l v ≤ (|1 - α| + |l|) * L) ∧
      (∀ᵐ ω ∂μ, 0 < tocModulus L α l (ξ 1 ω)) ∧
      Integrable (fun ω ↦ Real.log (tocModulus L α l (ξ 1 ω))) μ ∧
      -(∫ ω, Real.log (tocModulus L α l (ξ 1 ω)) ∂μ) > ((k : ℝ) - 1) * Real.log L := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hmeas : Measurable (tocModulus L α l) := by
    have hcont : Continuous (fun v ↦ tocModulus L α l v) := by
      simp only [tocModulus_def]
      fun_prop
    exact hcont.measurable
  have hbounds : ∀ v, |v| ≤ 1 →
      0 ≤ tocModulus L α l v ∧ tocModulus L α l v ≤ (|1 - α| + |l|) * L := by
    intro v hv
    rw [tocModulus_def]
    exact ⟨mul_nonneg (abs_nonneg _) hL_pos.le,
      mul_le_mul_of_nonneg_right (abs_toc_coef_le α l v hv) hL_pos.le⟩
  have hpos_ae : ∀ᵐ ω ∂μ, 0 < tocModulus L α l (ξ 1 ω) := by
    filter_upwards [hae_nz] with ω hω
    rw [tocModulus_def]
    exact mul_pos (abs_pos.mpr hω) hL_pos
  have hae_log : (fun ω ↦ Real.log (tocModulus L α l (ξ 1 ω))) =ᵐ[μ]
      fun ω ↦ Real.log |1 - α - l * ξ 1 ω| + Real.log L := by
    filter_upwards [hae_nz] with ω hω
    rw [tocModulus_def, Real.log_mul (abs_ne_zero.mpr hω) hL_pos.ne']
  have hint_mod : Integrable (fun ω ↦ Real.log (tocModulus L α l (ξ 1 ω))) μ :=
    (hint.add (integrable_const (Real.log L))).congr hae_log.symm
  have hint_eq : ∫ ω, Real.log (tocModulus L α l (ξ 1 ω)) ∂μ =
      (∫ ω, Real.log |1 - α - l * ξ 1 ω| ∂μ) + Real.log L := by
    rw [integral_congr_ae hae_log, integral_add hint (integrable_const (Real.log L)),
      integral_const, probReal_univ, one_smul]
  refine ⟨hmeas, hbounds, hpos_ae, hint_mod, ?_⟩
  linarith

/-- Local stochastic stabilization of a point equilibrium `K` under pulsed TOC: if
`|f (z + K) - K| ≤ L * |z|` for `|z| ≤ u₀`, `1 - α - l * ξ 1 ≠ 0` a.s., `ln |1 - α - l * ξ 1|`
is integrable, and `-𝔼[ln |1 - α - l * ξ 1|] > k * ln L`, then for every `γ ∈ (0, 1)` there exist
`δ₀ > 0` and a measurable event `Ω_γ` of probability exceeding `1 - γ` on which every solution
with `|x 0 ω - K| ≤ δ₀` converges to `K`. -/
theorem toc_point_local_stab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {K : ℝ} {k : ℕ} {u₀ L α l γ : ℝ} {ξ : ℕ → Ω → ℝ}
    (hk : 1 ≤ k) (hu₀ : 0 < u₀) (hL : 1 ≤ L)
    (hLip : ∀ z, |z| ≤ u₀ → |f (z + K) - K| ≤ L * |z|)
    (hξ : IsBoundedIID μ ξ)
    (hae_nz : ∀ᵐ ω ∂μ, 1 - α - l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - α - l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |1 - α - l * ξ 1 ω| ∂μ) > (k : ℝ) * Real.log L)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ x, IsTocPointSol f K k α l ξ x → (∀ ω, |x 0 ω - K| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ x n ω) atTop (𝓝 K) := by
  let g : ℝ → ℝ := fun z ↦ f (z + K) - K
  have hg : LocalLipAtZero g u₀ L := localLipAtZero_def.mpr ⟨hu₀, hL, hLip⟩
  obtain ⟨hmeas, hbounds, hpos_ae, hint_mod, hlog_mod⟩ :=
    tocModulus_setup hL hae_nz hint hlog
  have hG_bound : ∀ z v, |v| ≤ 1 → |z| ≤ u₀ →
      |tocG g z α l v| ≤ tocModulus L α l v * |z| := by
    intro z v _ hz
    rw [tocG_def, tocModulus_def, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip z hz) (abs_nonneg _)
  obtain ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, hconv⟩ :=
    pulsedControl_local_stab_of_nonneg_modulus hk hg hξ hu₀ le_rfl (tocModulus L α l) hmeas
      hbounds hG_bound hpos_ae hint_mod hlog_mod hγ
  refine ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, ?_⟩
  intro x hx hx₀ ω hω
  have hz : IsPulsedControlSol g (tocG g) k α l ξ (fun n ω ↦ x n ω - K) :=
    isTocPointSol_iff_isPulsedControlSol.mp hx
  have ht := hconv (fun n ω ↦ x n ω - K) hz hx₀ ω hω
  simpa [sub_add_cancel] using ht.const_add K

/-- Sure local stabilization of a point equilibrium `K` under pulsed TOC: when
`(|1 - α| + |l|) * L ^ k < 1` (in particular `(1 - α + l) * L ^ k < 1` for `α < 1` and `0 ≤ l`)
and `|x 0 ω - K| ≤ u₀ / L ^ (k - 1)`, every sample path converges to `K`. -/
theorem toc_point_sure_stab
    {Ω : Type*} {f : ℝ → ℝ} {K : ℝ} {k : ℕ} {u₀ L α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hk : 1 ≤ k) (hu₀ : 0 < u₀) (hL : 1 ≤ L)
    (hLip : ∀ z, |z| ≤ u₀ → |f (z + K) - K| ≤ L * |z|)
    (hξ : ∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1)
    (hML : (|1 - α| + |l|) * L ^ k < 1)
    (hx : IsTocPointSol f K k α l ξ x)
    (hx₀ : ∀ ω, |x 0 ω - K| ≤ u₀ / L ^ (k - 1)) :
    ∀ ω, Tendsto (fun n ↦ x n ω) atTop (𝓝 K) := by
  let g : ℝ → ℝ := fun z ↦ f (z + K) - K
  let M : ℝ := (|1 - α| + |l|) * L
  have hg : LocalLipAtZero g u₀ L := localLipAtZero_def.mpr ⟨hu₀, hL, hLip⟩
  have hM : 0 ≤ M := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith)
  have hML' : M * L ^ (k - 1) < 1 := toc_sure_mul_lt hk hML
  have hG_bound : ∀ z v, |v| ≤ 1 → |z| ≤ u₀ → |tocG g z α l v| ≤ M * |z| := by
    intro z v hv hz
    rw [tocG_def, abs_mul]
    calc |1 - α - l * v| * |g z|
        ≤ (|1 - α| + |l|) * (L * |z|) :=
          mul_le_mul (abs_toc_coef_le α l v hv) (hLip z hz) (abs_nonneg _)
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = M * |z| := by dsimp only [M]; ring
  have hz : IsPulsedControlSol g (tocG g) k α l ξ (fun n ω ↦ x n ω - K) :=
    isTocPointSol_iff_isPulsedControlSol.mp hx
  have ht := pulsedControl_sure_stab_of_bound hk hg hu₀ le_rfl hM hML' hξ hG_bound hz hx₀
  intro ω
  simpa [sub_add_cancel] using (ht ω).const_add K

/-! ### 2. Cycle Target-Oriented Control -/

/-- Predicate stating that `x` solves the `m * d`-pulsed stochastic TOC recurrence targeting
`K₁` at every `(m * d)`-th step. -/
def IsTocCycleSol {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) (m d : ℕ) (α l : ℝ)
    (ξ : ℕ → Ω → ℝ) (x : ℕ → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (ω : Ω),
    x (n + 1) ω =
      if (m * d) ∣ (n + 1) then
        (1 - α - l * ξ (n + 1) ω) * f (x n ω) + (α + l * ξ (n + 1) ω) * K₁
      else f (x n ω)

/-- Unfolding lemma for `IsTocCycleSol`. -/
theorem isTocCycleSol_def {Ω : Type*} {f : ℝ → ℝ} {K₁ : ℝ} {m d : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} :
    IsTocCycleSol f K₁ m d α l ξ x ↔
      ∀ (n : ℕ) (ω : Ω),
        x (n + 1) ω =
          if (m * d) ∣ (n + 1) then
            (1 - α - l * ξ (n + 1) ω) * f (x n ω) + (α + l * ξ (n + 1) ω) * K₁
          else f (x n ω) :=
  Iff.rfl

/-- Equivalence between `IsTocCycleSol` and `IsTocPointSol` with period `m * d`. -/
theorem isTocCycleSol_iff_isTocPointSol {Ω : Type*} {f : ℝ → ℝ} {K₁ : ℝ} {m d : ℕ}
    {α l : ℝ} {ξ x : ℕ → Ω → ℝ} :
    IsTocCycleSol f K₁ m d α l ξ x ↔ IsTocPointSol f K₁ (m * d) α l ξ x :=
  Iff.rfl

/-- Control-step identity for a solution of `IsTocCycleSol`. -/
theorem IsTocCycleSol.step_dvd {Ω : Type*} {f : ℝ → ℝ} {K₁ : ℝ} {m d : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsTocCycleSol f K₁ m d α l ξ x) {n : ℕ}
    (hdvd : m * d ∣ n + 1) (ω : Ω) :
    x (n + 1) ω = (1 - α - l * ξ (n + 1) ω) * f (x n ω) + (α + l * ξ (n + 1) ω) * K₁ :=
  (isTocCycleSol_iff_isTocPointSol.mp hx).step_dvd hdvd ω

/-- Uncontrolled-step identity for a solution of `IsTocCycleSol`. -/
theorem IsTocCycleSol.step_not_dvd {Ω : Type*} {f : ℝ → ℝ} {K₁ : ℝ} {m d : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsTocCycleSol f K₁ m d α l ξ x) {n : ℕ}
    (hndvd : ¬ m * d ∣ n + 1) (ω : Ω) :
    x (n + 1) ω = f (x n ω) :=
  (isTocCycleSol_iff_isTocPointSol.mp hx).step_not_dvd hndvd ω

/-- Canonical recursive solution to the `m * d`-pulsed stochastic TOC cycle recurrence starting
from `x₀`. -/
@[expose] def tocCycleSol {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) (m d : ℕ) (α l : ℝ)
    (ξ : ℕ → Ω → ℝ) (x₀ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, ω => x₀ ω
  | n + 1, ω =>
    if (m * d) ∣ (n + 1) then
      (1 - α - l * ξ (n + 1) ω) * f (tocCycleSol f K₁ m d α l ξ x₀ n ω) +
        (α + l * ξ (n + 1) ω) * K₁
    else f (tocCycleSol f K₁ m d α l ξ x₀ n ω)

/-- Initial value of `tocCycleSol`. -/
@[simp]
theorem tocCycleSol_zero {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) (m d : ℕ) (α l : ℝ)
    (ξ : ℕ → Ω → ℝ) (x₀ : Ω → ℝ) (ω : Ω) :
    tocCycleSol f K₁ m d α l ξ x₀ 0 ω = x₀ ω :=
  rfl

/-- Recursive step of `tocCycleSol`. -/
@[simp]
theorem tocCycleSol_succ {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) (m d : ℕ) (α l : ℝ)
    (ξ : ℕ → Ω → ℝ) (x₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    tocCycleSol f K₁ m d α l ξ x₀ (n + 1) ω =
      if (m * d) ∣ (n + 1) then
        (1 - α - l * ξ (n + 1) ω) * f (tocCycleSol f K₁ m d α l ξ x₀ n ω) +
          (α + l * ξ (n + 1) ω) * K₁
      else f (tocCycleSol f K₁ m d α l ξ x₀ n ω) :=
  rfl

/-- `tocCycleSol` satisfies `IsTocCycleSol`. -/
theorem isTocCycleSol_tocCycleSol {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) (m d : ℕ) (α l : ℝ)
    (ξ : ℕ → Ω → ℝ) (x₀ : Ω → ℝ) :
    IsTocCycleSol f K₁ m d α l ξ (tocCycleSol f K₁ m d α l ξ x₀) :=
  fun _ _ ↦ rfl

/-- Any solution to `IsTocCycleSol` agrees with `tocCycleSol` started from `x 0`. -/
theorem IsTocCycleSol.eq_tocCycleSol {Ω : Type*} {f : ℝ → ℝ} {K₁ : ℝ} {m d : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsTocCycleSol f K₁ m d α l ξ x) :
    x = tocCycleSol f K₁ m d α l ξ (x 0) := by
  funext n ω
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hx n ω, tocCycleSol_succ, ih]

/-- Between control pulses (`j < m * d`), a solution of `IsTocCycleSol` evolves by uncontrolled
iteration of `f`. -/
theorem IsTocCycleSol.iterate_add_eq {Ω : Type*} {f : ℝ → ℝ} {K₁ : ℝ} {m d : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsTocCycleSol f K₁ m d α l ξ x) (s : ℕ) {j : ℕ}
    (hj : j < m * d) (ω : Ω) :
    x (s * (m * d) + j) ω = f^[j] (x (s * (m * d)) ω) :=
  (isTocCycleSol_iff_isTocPointSol.mp hx).iterate_add_eq s hj ω

/-- Exact subsequence reduction for `IsTocCycleSol`: for `1 ≤ m` and `0 < d`,
`s ↦ x (s * (m * d))` solves the `1`-step pulsed TOC recurrence for `f^[m * d]` driven by the
subsampled noise `s ↦ ξ (s * (m * d))`. -/
theorem IsTocCycleSol.subseq_isTocPointSol {Ω : Type*} {f : ℝ → ℝ} {K₁ : ℝ} {m d : ℕ}
    (hm : 1 ≤ m) (hd : 0 < d) {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsTocCycleSol f K₁ m d α l ξ x) :
    IsTocPointSol (f^[m * d]) K₁ 1 α l (fun s ω ↦ ξ (s * (m * d)) ω)
      (fun s ω ↦ x (s * (m * d)) ω) := by
  rw [isTocPointSol_def]
  intro s ω
  have hmd : 1 ≤ m * d := Nat.mul_pos hm hd
  have hend : s * (m * d) + (m * d - 1) + 1 = (s + 1) * (m * d) := by
    rw [Nat.succ_mul]
    omega
  have hdvd : m * d ∣ s * (m * d) + (m * d - 1) + 1 := by
    rw [hend]
    exact dvd_mul_left (m * d) (s + 1)
  have hstep := hx.step_dvd hdvd ω
  have hpre : x (s * (m * d) + (m * d - 1)) ω = f^[m * d - 1] (x (s * (m * d)) ω) :=
    hx.iterate_add_eq s (Nat.sub_lt hmd Nat.zero_lt_one) ω
  have hf_iter : f (f^[m * d - 1] (x (s * (m * d)) ω)) = f^[m * d] (x (s * (m * d)) ω) := by
    rw [← Function.iterate_succ_apply' f (m * d - 1), Nat.succ_eq_add_one, Nat.sub_add_cancel hmd]
  rw [hend] at hstep
  rw [hpre, hf_iter] at hstep
  simpa only [one_dvd, ↓reduceIte] using hstep

/-- Sharp intermediate-phase bound for `IsTocCycleSol` under `CycleLocalLip`: whenever
`|x (s * (m * d)) ω - K₁| ≤ u₀ / L(d)^m`, for every `q < m` and `j < d`,
`|x (s * (m * d) + (q * d + j)) ω - K ⟨j, hj⟩| ≤ L(d)^m * |x (s * (m * d)) ω - K₁|`. -/
theorem tocCycle_between_bound {Ω : Type*} {f : ℝ → ℝ} {d m s q j : ℕ}
    {hd : 0 < d} {K : Fin d → ℝ} {u₀ : ℝ} {L : Fin d → ℝ}
    (hLip : CycleLocalLip f hd K u₀ L) {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsTocCycleSol f (K ⟨0, hd⟩) m d α l ξ x)
    {ω : Ω} (hs : |x (s * (m * d)) ω - K ⟨0, hd⟩| ≤ u₀ / (cycleLipConst L) ^ m)
    (hq : q < m) (hj : j < d) :
    |x (s * (m * d) + (q * d + j)) ω - K ⟨j, hj⟩| ≤
      (cycleLipConst L) ^ m * |x (s * (m * d)) ω - K ⟨0, hd⟩| := by
  have hC_one : 1 ≤ cycleLipConst L := one_le_cycleLipConst L
  have hC_pos : 0 < cycleLipConst L := cycleLipConst_pos L
  have hj_lt : q * d + j < m * d := by
    have hqd : q * d + d ≤ m * d := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right d hq
    omega
  rw [hx.iterate_add_eq s hj_lt ω, Nat.add_comm (q * d) j, Function.iterate_add_apply]
  have hpow_q : (cycleLipConst L) ^ q ≤ (cycleLipConst L) ^ m :=
    pow_le_pow_right₀ hC_one hq.le
  have hpow_q1 : (cycleLipConst L) ^ (q + 1) ≤ (cycleLipConst L) ^ m :=
    pow_le_pow_right₀ hC_one hq
  have hq_rad : |x (s * (m * d)) ω - K ⟨0, hd⟩| ≤ u₀ / (cycleLipConst L) ^ q :=
    hs.trans (div_le_div_of_nonneg_left hLip.u0_pos.le (pow_pos hC_pos q) hpow_q)
  have hfq := iter_mul_lip_of_cycleLocalLip hLip ⟨0, hd⟩ q hq_rad
  have hfq_rad : |f^[q * d] (x (s * (m * d)) ω) - K ⟨0, hd⟩| ≤ u₀ / cycleLipConst L := by
    calc |f^[q * d] (x (s * (m * d)) ω) - K ⟨0, hd⟩|
        ≤ (cycleLipConst L) ^ q * |x (s * (m * d)) ω - K ⟨0, hd⟩| := hfq
      _ ≤ (cycleLipConst L) ^ q * (u₀ / (cycleLipConst L) ^ m) :=
          mul_le_mul_of_nonneg_left hs (pow_nonneg hC_pos.le q)
      _ = u₀ * (cycleLipConst L) ^ q / (cycleLipConst L) ^ m := by ring
      _ ≤ u₀ * (cycleLipConst L) ^ q / (cycleLipConst L) ^ (q + 1) :=
          div_le_div_of_nonneg_left (mul_nonneg hLip.u0_pos.le (pow_nonneg hC_pos.le q))
            (pow_pos hC_pos (q + 1)) hpow_q1
      _ = u₀ / cycleLipConst L := by
          rw [pow_succ]
          field_simp [hC_pos.ne']
  have hstep := (iter_step_lip_of_cycleLocalLip hLip ⟨0, hd⟩ hfq_rad hj.le).1
  simp only [Nat.zero_add] at hstep
  have hprod : (∏ r ∈ Finset.range j,
      max 1 (L ⟨(0 + r) % d, Nat.mod_lt (0 + r) hd⟩)) ≤ cycleLipConst L :=
    prod_range_le_cycleLipConst hd L ⟨0, hd⟩ hj.le
  simp only [Nat.zero_add] at hprod
  rw [← cyclePt_fin hd K ⟨j, hj⟩]
  calc |f^[j] (f^[q * d] (x (s * (m * d)) ω)) - cyclePt hd K j|
      ≤ (∏ r ∈ Finset.range j, max 1 (L ⟨r % d, Nat.mod_lt r hd⟩)) *
          |f^[q * d] (x (s * (m * d)) ω) - K ⟨0, hd⟩| := hstep
    _ ≤ cycleLipConst L * ((cycleLipConst L) ^ q * |x (s * (m * d)) ω - K ⟨0, hd⟩|) :=
        mul_le_mul hprod hfq (abs_nonneg _) hC_pos.le
    _ = (cycleLipConst L) ^ (q + 1) * |x (s * (m * d)) ω - K ⟨0, hd⟩| := by
        rw [pow_succ']; ring
    _ ≤ (cycleLipConst L) ^ m * |x (s * (m * d)) ω - K ⟨0, hd⟩| :=
        mul_le_mul_of_nonneg_right hpow_q1 (abs_nonneg _)

/-- When `1 ≤ |1 - α + l|` or `m = 1`, the intermediate-phase inequality with the extra factor
`|1 - α + l| ^ (m - 1)` holds from `tocCycle_between_bound`. -/
theorem tocCycle_between_bound_of_ge_one {Ω : Type*} {f : ℝ → ℝ} {d m s q j : ℕ}
    {hd : 0 < d} {K : Fin d → ℝ} {u₀ : ℝ} {L : Fin d → ℝ}
    (hLip : CycleLocalLip f hd K u₀ L) {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsTocCycleSol f (K ⟨0, hd⟩) m d α l ξ x)
    (hreg : 1 ≤ |1 - α + l| ∨ m = 1) {ω : Ω}
    (hs : |x (s * (m * d)) ω - K ⟨0, hd⟩| ≤
      u₀ / ((cycleLipConst L) ^ m * |1 - α + l| ^ (m - 1)))
    (hq : q < m) (hj : j < d) :
    |x (s * (m * d) + (q * d + j)) ω - K ⟨j, hj⟩| ≤
      |1 - α + l| ^ (m - 1) * (cycleLipConst L) ^ m * |x (s * (m * d)) ω - K ⟨0, hd⟩| := by
  have hC_pos : 0 < cycleLipConst L := cycleLipConst_pos L
  have hfactor : 1 ≤ |1 - α + l| ^ (m - 1) := by
    rcases hreg with h1 | rfl
    · exact one_le_pow₀ h1
    · simp
  have hs' : |x (s * (m * d)) ω - K ⟨0, hd⟩| ≤ u₀ / (cycleLipConst L) ^ m := by
    refine hs.trans (div_le_div_of_nonneg_left hLip.u0_pos.le (pow_pos hC_pos m) ?_)
    exact le_mul_of_one_le_right (pow_nonneg hC_pos.le m) hfactor
  have hsharp := tocCycle_between_bound hLip hx hs' hq hj
  refine hsharp.trans ?_
  have hmul : (cycleLipConst L) ^ m ≤ |1 - α + l| ^ (m - 1) * (cycleLipConst L) ^ m :=
    le_mul_of_one_le_left (pow_nonneg hC_pos.le m) hfactor
  exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)

/-- Global intermediate-phase bound for `IsTocCycleSol` under `CycleGlobalLip`: for every
`q < m` and `j < d`,
`|x (s * (m * d) + (q * d + j)) ω - cyclePt hd K j| ≤ L(d)^m * |x (s * (m * d)) ω - K₁|`. -/
theorem tocCycle_between_bound_global {Ω : Type*} {f : ℝ → ℝ} {d m s q j : ℕ}
    {hd : 0 < d} {K : Fin d → ℝ} {L : Fin d → ℝ}
    (hLip : CycleGlobalLip f hd K L) {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsTocCycleSol f (K ⟨0, hd⟩) m d α l ξ x)
    (ω : Ω) (hq : q < m) (hj : j < d) :
    |x (s * (m * d) + (q * d + j)) ω - cyclePt hd K j| ≤
      (cycleLipConst L) ^ m * |x (s * (m * d)) ω - K ⟨0, hd⟩| := by
  have hC_one : 1 ≤ cycleLipConst L := one_le_cycleLipConst L
  have hC_pos : 0 < cycleLipConst L := cycleLipConst_pos L
  have hj_lt : q * d + j < m * d := by
    have hqd : q * d + d ≤ m * d := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right d hq
    omega
  rw [hx.iterate_add_eq s hj_lt ω, Nat.add_comm (q * d) j, Function.iterate_add_apply]
  have hfq := iter_mul_globalLip_of_cycleGlobalLip hLip ⟨0, hd⟩ q (x (s * (m * d)) ω)
  have hstep := iter_step_globalLip_of_cycleGlobalLip hLip ⟨0, hd⟩
    (f^[q * d] (x (s * (m * d)) ω)) j
  simp only [Nat.zero_add] at hstep
  have hprod_le : (∏ r ∈ Finset.range j, L ⟨r % d, Nat.mod_lt r hd⟩) ≤ cycleLipConst L := by
    calc (∏ r ∈ Finset.range j, L ⟨r % d, Nat.mod_lt r hd⟩)
        ≤ ∏ r ∈ Finset.range j, max 1 (L ⟨r % d, Nat.mod_lt r hd⟩) :=
          Finset.prod_le_prod₀ (fun r _ ↦ (hLip.L_pos _).le) (fun r _ ↦ le_max_right 1 _)
      _ ≤ cycleLipConst L := by
          simpa only [Nat.zero_add] using prod_range_le_cycleLipConst hd L ⟨0, hd⟩ hj.le
  have hpow_q1 : (cycleLipConst L) ^ (q + 1) ≤ (cycleLipConst L) ^ m :=
    pow_le_pow_right₀ hC_one hq
  calc |f^[j] (f^[q * d] (x (s * (m * d)) ω)) - cyclePt hd K j|
      ≤ (∏ r ∈ Finset.range j, L ⟨r % d, Nat.mod_lt r hd⟩) *
          |f^[q * d] (x (s * (m * d)) ω) - K ⟨0, hd⟩| := hstep
    _ ≤ cycleLipConst L * ((cycleLipConst L) ^ q * |x (s * (m * d)) ω - K ⟨0, hd⟩|) :=
        mul_le_mul hprod_le hfq (abs_nonneg _) hC_pos.le
    _ = (cycleLipConst L) ^ (q + 1) * |x (s * (m * d)) ω - K ⟨0, hd⟩| := by
        rw [pow_succ']; ring
    _ ≤ (cycleLipConst L) ^ m * |x (s * (m * d)) ω - K ⟨0, hd⟩| :=
        mul_le_mul_of_nonneg_right hpow_q1 (abs_nonneg _)

private lemma toc_cycle_subseq_local_stab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {d m : ℕ} {hd : 0 < d} (hm : 1 ≤ m)
    {K : Fin d → ℝ} {u₀ : ℝ} {L : Fin d → ℝ} {ξ : ℕ → Ω → ℝ}
    (hLip : CycleLocalLip f hd K u₀ L) (hξ : IsBoundedIID μ ξ)
    {α l γ : ℝ}
    (hae_nz : ∀ᵐ ω ∂μ, 1 - α - l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - α - l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |1 - α - l * ξ 1 ω| ∂μ) > (m : ℝ) * Real.log (cycleLipConst L))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ x, IsTocCycleSol f (K ⟨0, hd⟩) m d α l ξ x →
        (∀ ω, |x 0 ω - K ⟨0, hd⟩| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, Tendsto (fun s ↦ x (s * (m * d)) ω) atTop (𝓝 (K ⟨0, hd⟩)) := by
  have hmd : 1 ≤ m * d := Nat.mul_pos hm hd
  have hC_pos : 0 < cycleLipConst L := cycleLipConst_pos L
  have hC_one : 1 ≤ cycleLipConst L := one_le_cycleLipConst L
  have hu₀' : 0 < u₀ / (cycleLipConst L) ^ m := div_pos hLip.u0_pos (pow_pos hC_pos m)
  have hL' : 1 ≤ (cycleLipConst L) ^ m := one_le_pow₀ hC_one
  have hLip' : ∀ z, |z| ≤ u₀ / (cycleLipConst L) ^ m →
      |f^[m * d] (z + K ⟨0, hd⟩) - K ⟨0, hd⟩| ≤ (cycleLipConst L) ^ m * |z| := by
    intro z hz
    have h1 := iter_mul_lip_of_cycleLocalLip hLip ⟨0, hd⟩ m (x := z + K ⟨0, hd⟩)
      (by rwa [add_sub_cancel_right])
    rwa [add_sub_cancel_right] at h1
  obtain ⟨hae_k, hint_k, hint_eq⟩ := subseq_mul_ae_nz_and_log_int hξ hmd hae_nz hint
  have hlog' : -(∫ ω, Real.log |1 - α - l * ξ (1 * (m * d)) ω| ∂μ) >
      ((1 : ℕ) : ℝ) * Real.log ((cycleLipConst L) ^ m) := by
    rw [hint_eq, Nat.cast_one, one_mul, Real.log_pow]
    exact hlog
  obtain ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, hconv⟩ :=
    toc_point_local_stab le_rfl hu₀' hL' hLip' (hξ.subseq_mul hmd) hae_k hint_k hlog' hγ
  refine ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, ?_⟩
  intro x hx hx₀ ω hω
  exact hconv (fun s ω ↦ x (s * (m * d)) ω) (hx.subseq_isTocPointSol hm hd)
    (by simpa only [zero_mul] using hx₀) ω hω

/-- Stochastic intermediate-phase event for `IsTocCycleSol`: for every `γ ∈ (0, 1)`, there exist
`δ₀ > 0` and `Ω_γ` of probability exceeding `1 - γ` such that whenever `|x 0 ω - K₁| ≤ δ₀` and
`ω ∈ Ω_γ`, eventually `|x (s * (m * d)) ω - K₁| < u₀ / L(d)^m` and all intermediate phases
`j = q * d + r` satisfy the `L(d)^m` bound of `tocCycle_between_bound`. -/
theorem tocCycle_eventually_between_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {d m : ℕ} {hd : 0 < d} (hm : 1 ≤ m)
    {K : Fin d → ℝ} {u₀ : ℝ} {L : Fin d → ℝ} {ξ : ℕ → Ω → ℝ}
    (hLip : CycleLocalLip f hd K u₀ L) (hξ : IsBoundedIID μ ξ)
    {α l γ : ℝ}
    (hae_nz : ∀ᵐ ω ∂μ, 1 - α - l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - α - l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |1 - α - l * ξ 1 ω| ∂μ) > (m : ℝ) * Real.log (cycleLipConst L))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ x, IsTocCycleSol f (K ⟨0, hd⟩) m d α l ξ x →
        (∀ ω, |x 0 ω - K ⟨0, hd⟩| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, ∃ s₀ : ℕ, ∀ s ≥ s₀,
          |x (s * (m * d)) ω - K ⟨0, hd⟩| < u₀ / (cycleLipConst L) ^ m ∧
            ∀ q < m, ∀ j (hj : j < d),
              |x (s * (m * d) + (q * d + j)) ω - K ⟨j, hj⟩| ≤
                (cycleLipConst L) ^ m * |x (s * (m * d)) ω - K ⟨0, hd⟩| := by
  obtain ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, hconv⟩ :=
    toc_cycle_subseq_local_stab hm hLip hξ hae_nz hint hlog hγ
  refine ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, ?_⟩
  intro x hx hx₀ ω hω
  have hrad_pos : 0 < u₀ / (cycleLipConst L) ^ m :=
    div_pos hLip.u0_pos (pow_pos (cycleLipConst_pos L) m)
  have hnorm : Tendsto (fun s ↦ |x (s * (m * d)) ω - K ⟨0, hd⟩|) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp (hconv x hx hx₀ ω hω)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hnorm.eventually (gt_mem_nhds hrad_pos))
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hlt := hs₀ s hs
  exact ⟨hlt, fun q hq j hj ↦ tocCycle_between_bound hLip hx hlt.le hq hj⟩

/-- Local stochastic stabilization of all phases of a `d`-cycle `K` under `m * d`-pulsed TOC:
under `CycleLocalLip` and `-𝔼[ln |1 - α - l * ξ 1|] > m * ln L(d)`, for every `γ ∈ (0, 1)`
there exist `δ₀ > 0` and an event `Ω_γ` of probability exceeding `1 - γ` on which every solution
with `|x 0 ω - K₁| ≤ δ₀` satisfies `x (n * d + j) ω → cyclePt hd K j` for all `j < d`. -/
theorem toc_cycle_local_stab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {d m : ℕ} {hd : 0 < d} (hm : 1 ≤ m)
    {K : Fin d → ℝ} {u₀ : ℝ} {L : Fin d → ℝ} {ξ : ℕ → Ω → ℝ}
    (hLip : CycleLocalLip f hd K u₀ L) (hξ : IsBoundedIID μ ξ)
    {α l γ : ℝ}
    (hae_nz : ∀ᵐ ω ∂μ, 1 - α - l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - α - l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |1 - α - l * ξ 1 ω| ∂μ) > (m : ℝ) * Real.log (cycleLipConst L))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ x, IsTocCycleSol f (K ⟨0, hd⟩) m d α l ξ x →
        (∀ ω, |x 0 ω - K ⟨0, hd⟩| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, ∀ j < d, Tendsto (fun n ↦ x (n * d + j) ω) atTop (𝓝 (cyclePt hd K j)) := by
  obtain ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, hconv⟩ :=
    toc_cycle_subseq_local_stab hm hLip hξ hae_nz hint hlog hγ
  refine ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, ?_⟩
  intro x hx hx₀ ω hω j hj
  have htend := hconv x hx hx₀ ω hω
  have hrad_pos : 0 < u₀ / (cycleLipConst L) ^ m :=
    div_pos hLip.u0_pos (pow_pos (cycleLipConst_pos L) m)
  have hdiv : Tendsto (fun n ↦ n / m) atTop atTop :=
    Nat.tendsto_div_const_atTop (by omega)
  have hnorm : Tendsto (fun s ↦ |x (s * (m * d)) ω - K ⟨0, hd⟩|) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp htend
  have hrad_ev : ∀ᶠ n in atTop,
      |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩| ≤ u₀ / (cycleLipConst L) ^ m :=
    ((hnorm.comp hdiv).eventually (gt_mem_nhds hrad_pos)).mono fun _ h ↦ h.le
  refine squeeze_cycle_phase hm ((cycleLipConst L) ^ m) htend ?_
  filter_upwards [hrad_ev] with n hn
  have hbound := tocCycle_between_bound hLip hx hn (Nat.mod_lt n hm) hj
  rw [← nat_mul_add_div_mod n d m j, ← cyclePt_fin hd K ⟨j, hj⟩] at hbound
  exact hbound

/-- Sure local stabilization of all phases of a `d`-cycle `K` under `m * d`-pulsed TOC when
`(|1 - α| + |l|) * L(d)^m < 1` and `|x 0 ω - K₁| ≤ u₀ / L(d)^m`. -/
theorem toc_cycle_sure_stab
    {Ω : Type*} {f : ℝ → ℝ} {d m : ℕ} {hd : 0 < d} (hm : 1 ≤ m)
    {K : Fin d → ℝ} {u₀ : ℝ} {L : Fin d → ℝ} {ξ : ℕ → Ω → ℝ}
    (hLip : CycleLocalLip f hd K u₀ L) (hξ : ∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1)
    {α l : ℝ} (hML : (|1 - α| + |l|) * (cycleLipConst L) ^ m < 1)
    {x : ℕ → Ω → ℝ} (hx : IsTocCycleSol f (K ⟨0, hd⟩) m d α l ξ x)
    (hx₀ : ∀ ω, |x 0 ω - K ⟨0, hd⟩| ≤ u₀ / (cycleLipConst L) ^ m) :
    ∀ ω, ∀ j < d, Tendsto (fun n ↦ x (n * d + j) ω) atTop (𝓝 (cyclePt hd K j)) := by
  have hmd : 1 ≤ m * d := Nat.mul_pos hm hd
  have hC_pos : 0 < cycleLipConst L := cycleLipConst_pos L
  have hC_one : 1 ≤ cycleLipConst L := one_le_cycleLipConst L
  have hu₀' : 0 < u₀ / (cycleLipConst L) ^ m := div_pos hLip.u0_pos (pow_pos hC_pos m)
  have hL' : 1 ≤ (cycleLipConst L) ^ m := one_le_pow₀ hC_one
  have hLip' : ∀ z, |z| ≤ u₀ / (cycleLipConst L) ^ m →
      |f^[m * d] (z + K ⟨0, hd⟩) - K ⟨0, hd⟩| ≤ (cycleLipConst L) ^ m * |z| := by
    intro z hz
    have h1 := iter_mul_lip_of_cycleLocalLip hLip ⟨0, hd⟩ m (x := z + K ⟨0, hd⟩)
      (by rwa [add_sub_cancel_right])
    rwa [add_sub_cancel_right] at h1
  have hξ' : ∀ n ω, 1 ≤ n → |ξ (n * (m * d)) ω| ≤ 1 :=
    fun n ω hn ↦ hξ (n * (m * d)) ω (Nat.mul_pos hn hmd)
  have hML' : (|1 - α| + |l|) * ((cycleLipConst L) ^ m) ^ 1 < 1 := by simpa using hML
  have hx₀' : ∀ ω, |x (0 * (m * d)) ω - K ⟨0, hd⟩| ≤ u₀ / (cycleLipConst L) ^ m /
      ((cycleLipConst L) ^ m) ^ (1 - 1) := by
    simpa using hx₀
  have hsub := toc_point_sure_stab le_rfl hu₀' hL' hLip' hξ' hML'
    (hx.subseq_isTocPointSol hm hd) hx₀'
  intro ω j hj
  have htend := hsub ω
  have hdiv : Tendsto (fun n ↦ n / m) atTop atTop :=
    Nat.tendsto_div_const_atTop (by omega)
  have hnorm : Tendsto (fun s ↦ |x (s * (m * d)) ω - K ⟨0, hd⟩|) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp htend
  have hrad_ev : ∀ᶠ n in atTop,
      |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩| ≤ u₀ / (cycleLipConst L) ^ m :=
    ((hnorm.comp hdiv).eventually (gt_mem_nhds hu₀')).mono fun _ h ↦ h.le
  refine squeeze_cycle_phase hm ((cycleLipConst L) ^ m) htend ?_
  filter_upwards [hrad_ev] with n hn
  have hbound := tocCycle_between_bound hLip hx hn (Nat.mod_lt n hm) hj
  rw [← nat_mul_add_div_mod n d m j, ← cyclePt_fin hd K ⟨j, hj⟩] at hbound
  exact hbound

/-! ### 3. Global Stabilization by Stochastic TOC -/

/-- Global stochastic stabilization of a point equilibrium `K` under pulsed TOC: when
`|f (z + K) - K| ≤ L * |z|` holds globally on `ℝ` and `-𝔼[ln |1 - α - l * ξ 1|] > k * ln L`,
for every `γ ∈ (0, 1)` there exists a measurable event `Ω_γ` of probability exceeding `1 - γ` on
which every solution converges to `K` regardless of its initial condition. -/
theorem toc_point_global_stab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {K : ℝ} {k : ℕ} {L α l γ : ℝ} {ξ : ℕ → Ω → ℝ}
    (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hLip : ∀ z, |f (z + K) - K| ≤ L * |z|)
    (hξ : IsBoundedIID μ ξ)
    (hae_nz : ∀ᵐ ω ∂μ, 1 - α - l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - α - l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |1 - α - l * ξ 1 ω| ∂μ) > (k : ℝ) * Real.log L)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ x, IsTocPointSol f K k α l ξ x →
        ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ x n ω) atTop (𝓝 K) := by
  let g : ℝ → ℝ := fun z ↦ f (z + K) - K
  obtain ⟨hmeas, hbounds, hpos_ae, hint_mod, hlog_mod⟩ :=
    tocModulus_setup hL hae_nz hint hlog
  have hG_bound : ∀ z v, |v| ≤ 1 → |tocG g z α l v| ≤ tocModulus L α l v * |z| := by
    intro z v _
    rw [tocG_def, tocModulus_def, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip z) (abs_nonneg _)
  obtain ⟨Ω_γ, hΩ_meas, hΩ_prob, hconv⟩ :=
    pulsedControl_global_stab_of_nonneg_modulus hk hL hLip hξ (tocModulus L α l) hmeas
      hbounds hG_bound hpos_ae hint_mod hlog_mod hγ
  refine ⟨Ω_γ, hΩ_meas, hΩ_prob, ?_⟩
  intro x hx ω hω
  have hz : IsPulsedControlSol g (tocG g) k α l ξ (fun n ω ↦ x n ω - K) :=
    isTocPointSol_iff_isPulsedControlSol.mp hx
  have ht := hconv (fun n ω ↦ x n ω - K) hz ω hω
  simpa [sub_add_cancel] using ht.const_add K

/-- Global sure stabilization of a point equilibrium `K` under pulsed TOC when
`(|1 - α| + |l|) * L ^ k < 1` and `|f (z + K) - K| ≤ L * |z|` holds globally on `ℝ`, holding for
every sample path and every initial value. -/
theorem toc_point_global_sure_stab
    {Ω : Type*} {f : ℝ → ℝ} {K : ℝ} {k : ℕ} {L α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hLip : ∀ z, |f (z + K) - K| ≤ L * |z|)
    (hξ : ∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1)
    (hML : (|1 - α| + |l|) * L ^ k < 1)
    (hx : IsTocPointSol f K k α l ξ x) :
    ∀ ω, Tendsto (fun n ↦ x n ω) atTop (𝓝 K) := by
  let g : ℝ → ℝ := fun z ↦ f (z + K) - K
  let M : ℝ := (|1 - α| + |l|) * L
  have hM : 0 ≤ M := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith)
  have hML' : M * L ^ (k - 1) < 1 := toc_sure_mul_lt hk hML
  have hG_bound : ∀ z v, |v| ≤ 1 → |tocG g z α l v| ≤ M * |z| := by
    intro z v hv
    rw [tocG_def, abs_mul]
    calc |1 - α - l * v| * |g z|
        ≤ (|1 - α| + |l|) * (L * |z|) :=
          mul_le_mul (abs_toc_coef_le α l v hv) (hLip z) (abs_nonneg _)
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = M * |z| := by dsimp only [M]; ring
  have hz : IsPulsedControlSol g (tocG g) k α l ξ (fun n ω ↦ x n ω - K) :=
    isTocPointSol_iff_isPulsedControlSol.mp hx
  have ht := pulsedControl_global_sure_stab_of_bound hk hL hLip hM hML' hξ hG_bound hz
  intro ω
  simpa [sub_add_cancel] using (ht ω).const_add K

/-- Global stochastic stabilization of all phases of a `d`-cycle `K` under `m * d`-pulsed TOC
when `CycleGlobalLip` holds and `-𝔼[ln |1 - α - l * ξ 1|] > m * ln L(d)`: for every `γ ∈ (0, 1)`,
there exists an event `Ω_γ` of probability exceeding `1 - γ` on which every solution satisfies
`x (n * d + j) ω → cyclePt hd K j` for all `j < d` regardless of its initial condition. -/
theorem toc_cycle_global_stab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {d m : ℕ} {hd : 0 < d} (hm : 1 ≤ m)
    {K : Fin d → ℝ} {L : Fin d → ℝ} {ξ : ℕ → Ω → ℝ}
    (hLip : CycleGlobalLip f hd K L) (hξ : IsBoundedIID μ ξ)
    {α l γ : ℝ}
    (hae_nz : ∀ᵐ ω ∂μ, 1 - α - l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - α - l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |1 - α - l * ξ 1 ω| ∂μ) > (m : ℝ) * Real.log (cycleLipConst L))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ x, IsTocCycleSol f (K ⟨0, hd⟩) m d α l ξ x →
        ∀ ω ∈ Ω_γ, ∀ j < d, Tendsto (fun n ↦ x (n * d + j) ω) atTop (𝓝 (cyclePt hd K j)) := by
  have hmd : 1 ≤ m * d := Nat.mul_pos hm hd
  have hL' : 1 ≤ (cycleLipConst L) ^ m := one_le_pow₀ (one_le_cycleLipConst L)
  have hLip' : ∀ z, |f^[m * d] (z + K ⟨0, hd⟩) - K ⟨0, hd⟩| ≤ (cycleLipConst L) ^ m * |z| := by
    intro z
    simpa [add_sub_cancel_right] using
      iter_mul_globalLip_of_cycleGlobalLip hLip ⟨0, hd⟩ m (z + K ⟨0, hd⟩)
  obtain ⟨hae_k, hint_k, hint_eq⟩ := subseq_mul_ae_nz_and_log_int hξ hmd hae_nz hint
  have hlog' : -(∫ ω, Real.log |1 - α - l * ξ (1 * (m * d)) ω| ∂μ) >
      ((1 : ℕ) : ℝ) * Real.log ((cycleLipConst L) ^ m) := by
    rw [hint_eq, Nat.cast_one, one_mul, Real.log_pow]
    exact hlog
  obtain ⟨Ω_γ, hΩ_meas, hΩ_prob, hconv⟩ :=
    toc_point_global_stab le_rfl hL' hLip' (hξ.subseq_mul hmd) hae_k hint_k hlog' hγ
  refine ⟨Ω_γ, hΩ_meas, hΩ_prob, ?_⟩
  intro x hx ω hω j hj
  have htend := hconv (fun s ω ↦ x (s * (m * d)) ω) (hx.subseq_isTocPointSol hm hd) ω hω
  refine squeeze_cycle_phase hm ((cycleLipConst L) ^ m) htend ?_
  refine Eventually.of_forall fun n ↦ ?_
  rw [nat_mul_add_div_mod n d m j]
  exact tocCycle_between_bound_global hLip hx ω (Nat.mod_lt n hm) hj

/-- Global sure stabilization of all phases of a `d`-cycle `K` under `m * d`-pulsed TOC when
`CycleGlobalLip` holds and `(|1 - α| + |l|) * L(d)^m < 1`, holding for every sample path and
every initial condition. -/
theorem toc_cycle_global_sure_stab
    {Ω : Type*} {f : ℝ → ℝ} {d m : ℕ} {hd : 0 < d} (hm : 1 ≤ m)
    {K : Fin d → ℝ} {L : Fin d → ℝ} {ξ : ℕ → Ω → ℝ}
    (hLip : CycleGlobalLip f hd K L) (hξ : ∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1)
    {α l : ℝ} (hML : (|1 - α| + |l|) * (cycleLipConst L) ^ m < 1)
    {x : ℕ → Ω → ℝ} (hx : IsTocCycleSol f (K ⟨0, hd⟩) m d α l ξ x) :
    ∀ ω, ∀ j < d, Tendsto (fun n ↦ x (n * d + j) ω) atTop (𝓝 (cyclePt hd K j)) := by
  have hmd : 1 ≤ m * d := Nat.mul_pos hm hd
  have hL' : 1 ≤ (cycleLipConst L) ^ m := one_le_pow₀ (one_le_cycleLipConst L)
  have hLip' : ∀ z, |f^[m * d] (z + K ⟨0, hd⟩) - K ⟨0, hd⟩| ≤ (cycleLipConst L) ^ m * |z| := by
    intro z
    simpa [add_sub_cancel_right] using
      iter_mul_globalLip_of_cycleGlobalLip hLip ⟨0, hd⟩ m (z + K ⟨0, hd⟩)
  have hξ' : ∀ n ω, 1 ≤ n → |ξ (n * (m * d)) ω| ≤ 1 :=
    fun n ω hn ↦ hξ (n * (m * d)) ω (Nat.mul_pos hn hmd)
  have hML' : (|1 - α| + |l|) * ((cycleLipConst L) ^ m) ^ 1 < 1 := by simpa using hML
  have hsub := toc_point_global_sure_stab le_rfl hL' hLip' hξ' hML'
    (hx.subseq_isTocPointSol hm hd)
  intro ω j hj
  refine squeeze_cycle_phase hm ((cycleLipConst L) ^ m) (hsub ω) ?_
  refine Eventually.of_forall fun n ↦ ?_
  rw [nat_mul_add_div_mod n d m j]
  exact tocCycle_between_bound_global hLip hx ω (Nat.mod_lt n hm) hj

end Papers.«arxiv_2012_11086»

end
