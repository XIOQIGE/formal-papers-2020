module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman, Conall Kelly, and Alexandra Rodkina, "Stabilization of cycles with stochastic
prediction-based and target-oriented control", arXiv:2012.11086 (v1),
https://arxiv.org/abs/2012.11086. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2012_11086.General
public import Papers.arxiv_2012_11086.Cycles

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulsed Stochastic Prediction-Based Control (PBC)

This module formalizes the pulsed stochastic prediction-based control (PBC) stabilization results
from Sections II.B.1 and II.B.2 of `arXiv:2012.11086v1`: local stabilization of equilibria under
first-order linear expansion, sure and stochastic stabilization of non-differentiable sign-changing
maps around an equilibrium, and local stabilization of `d`-cycles.

## Main declarations

* `Papers.arxiv_2012_11086.pbcG`: shifted prediction-based control map
  `G(z, α, l, v) = (1 - α - l v) g(z) + (α + l v) z`.
* `Papers.arxiv_2012_11086.IsPbcPointSol`, `Papers.arxiv_2012_11086.pbcPointSol`,
  `Papers.arxiv_2012_11086.isPbcPointSol_iff_isPulsedControlSol`: pulsed stochastic PBC recurrence
  around a point equilibrium, its canonical recursive solution, and its reduction to
  `IsPulsedControlSol`.
* `Papers.arxiv_2012_11086.pbc_point_linear_local_stab`: local stochastic stabilization of an
  equilibrium under `CycleLinearExp` with `d = 1` and the logarithmic expectation criterion.
* `Papers.arxiv_2012_11086.pbc_signChange_sure_stab_of_bound`,
  `Papers.arxiv_2012_11086.pbc_signChange_sure_stab`,
  `Papers.arxiv_2012_11086.pbc_signChange_local_stab`: deterministic sure stabilization and
  stochastic local stabilization for sign-changing locally Lipschitz maps around `K`.
* `Papers.arxiv_2012_11086.IsPbcCycleSol`, `Papers.arxiv_2012_11086.pbcCycleSol`: pulsed
  stochastic PBC recurrence for a `d`-cycle and its canonical recursive solution.
* `Papers.arxiv_2012_11086.pbc_cycle_linear_local_stab`: local stochastic stabilization of all `d`
  phases of a `d`-cycle under `CycleLinearExp` and the `m`-step logarithmic expectation criterion.

## Source correspondence

Formalizes material from Sections II.B.1 and II.B.2 (and the Appendix proof of Theorem II.18) of
`BravKellRodk_for_arxiv.tex` (`arXiv:2012.11086v1`):

* Eq. (31): `Papers.arxiv_2012_11086.pbcG`
* Eq. (30): `Papers.arxiv_2012_11086.IsPbcPointSol`, `Papers.arxiv_2012_11086.pbcPointSol`,
  `Papers.arxiv_2012_11086.isPbcPointSol_iff_isPulsedControlSol`
* Eq. (32), Theorem II.16: `Papers.arxiv_2012_11086.pbc_point_linear_local_stab`
* Eq. (22), Eqs. (33)–(35), Theorem II.18:
  `Papers.arxiv_2012_11086.pbc_signChange_sure_stab_of_bound`,
  `Papers.arxiv_2012_11086.pbc_signChange_sure_stab`,
  `Papers.arxiv_2012_11086.pbc_signChange_local_stab`
* Eqs. (36)–(37), Theorem II.21: `Papers.arxiv_2012_11086.IsPbcCycleSol`,
  `Papers.arxiv_2012_11086.pbcCycleSol`, `Papers.arxiv_2012_11086.pbc_cycle_linear_local_stab`

## Formalization notes

In `arXiv:2012.11086v1` (see `Papers/arxiv-2012.11086/README.md`, `## Formalization Notes`):

* In Theorem II.16 (line 754), the limit is printed as `lim_{n → ∞} x_n(ω) = 0`; the intended
  equilibrium limit is `K`, proved in `Papers.arxiv_2012_11086.pbc_point_linear_local_stab`.
* In Theorem II.18, the sign hypotheses are stated as strict inequalities on the closed intervals
  `[K - u₀, K]` and `[K, K + u₀]`, which cannot both hold at `x = K` where `f(K) = K`; the
  non-strict bounds `K ≤ f x` on `[K - u₀, K]` and `f x ≤ K` on `[K, K + u₀]` suffice. Also, in
  the Appendix proof of Theorem II.18, the displayed expression `-𝔼 ln |1 + α|` omits the noise
  term `l ξ`, whereas the theorem statement uses Eq. (35).
* In Theorem II.21, the limit is printed as `K_{\bar j}` for `0 ≤ \bar j ≤ d - 1`, whereas the
  1-based cycle indexing has `x_{nd + \bar j} → K_{\bar j + 1}`, formalized via `cyclePt hd K j`.
-/

public section

namespace Papers.«arxiv_2012_11086»

open MeasureTheory ProbabilityTheory Filter Topology Function

/-! ### 1. Pulsed Stochastic PBC for a Point Equilibrium -/

/-- Prediction-based control map `G(z, α, l, v) = (1 - α - l * v) * g z + (α + l * v) * z`
for the shifted coordinate `z = x - K`. -/
def pbcG (g : ℝ → ℝ) (z α l v : ℝ) : ℝ :=
  (1 - α - l * v) * g z + (α + l * v) * z

/-- Unfolding lemma for `pbcG`. -/
theorem pbcG_def (g : ℝ → ℝ) (z α l v : ℝ) :
    pbcG g z α l v = (1 - α - l * v) * g z + (α + l * v) * z := by
  rfl

/-- Predicate stating that `x` solves the pulsed stochastic PBC recurrence around a fixed point,
applying PBC at every `k`-th step (`k ∣ n + 1`) and `f (x n ω)` otherwise. -/
def IsPbcPointSol {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (x : ℕ → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (ω : Ω),
    x (n + 1) ω =
      if k ∣ (n + 1) then
        (1 - α - l * ξ (n + 1) ω) * f (x n ω) + (α + l * ξ (n + 1) ω) * x n ω
      else f (x n ω)

theorem isPbcPointSol_def {Ω : Type*} {f : ℝ → ℝ} {k : ℕ} {α l : ℝ} {ξ x : ℕ → Ω → ℝ} :
    IsPbcPointSol f k α l ξ x ↔
      ∀ (n : ℕ) (ω : Ω),
        x (n + 1) ω =
          if k ∣ (n + 1) then
            (1 - α - l * ξ (n + 1) ω) * f (x n ω) + (α + l * ξ (n + 1) ω) * x n ω
          else f (x n ω) :=
  Iff.rfl

/-- Canonical recursive solution to the pulsed stochastic PBC point-equilibrium recurrence with
initial condition `x₀`. -/
@[expose] def pbcPointSol {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (x₀ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, ω => x₀ ω
  | n + 1, ω =>
    if k ∣ (n + 1) then
      (1 - α - l * ξ (n + 1) ω) * f (pbcPointSol f k α l ξ x₀ n ω) +
        (α + l * ξ (n + 1) ω) * pbcPointSol f k α l ξ x₀ n ω
    else f (pbcPointSol f k α l ξ x₀ n ω)

@[simp]
theorem pbcPointSol_zero {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (x₀ : Ω → ℝ) (ω : Ω) :
    pbcPointSol f k α l ξ x₀ 0 ω = x₀ ω :=
  rfl

@[simp]
theorem pbcPointSol_succ {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (x₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    pbcPointSol f k α l ξ x₀ (n + 1) ω =
      if k ∣ (n + 1) then
        (1 - α - l * ξ (n + 1) ω) * f (pbcPointSol f k α l ξ x₀ n ω) +
          (α + l * ξ (n + 1) ω) * pbcPointSol f k α l ξ x₀ n ω
      else f (pbcPointSol f k α l ξ x₀ n ω) :=
  rfl

/-- `pbcPointSol` satisfies `IsPbcPointSol`. -/
theorem isPbcPointSol_pbcPointSol {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (x₀ : Ω → ℝ) :
    IsPbcPointSol f k α l ξ (pbcPointSol f k α l ξ x₀) :=
  fun _ _ ↦ rfl

theorem IsPbcPointSol.step_dvd {Ω : Type*} {f : ℝ → ℝ} {k : ℕ} {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsPbcPointSol f k α l ξ x) {n : ℕ} (hdvd : k ∣ n + 1) (ω : Ω) :
    x (n + 1) ω = (1 - α - l * ξ (n + 1) ω) * f (x n ω) + (α + l * ξ (n + 1) ω) * x n ω := by
  simpa [hdvd] using hx n ω

theorem IsPbcPointSol.step_not_dvd {Ω : Type*} {f : ℝ → ℝ} {k : ℕ} {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsPbcPointSol f k α l ξ x) {n : ℕ} (hndvd : ¬ k ∣ n + 1) (ω : Ω) :
    x (n + 1) ω = f (x n ω) := by
  simpa [hndvd] using hx n ω

/-- Any solution of `IsPbcPointSol` agrees with `pbcPointSol` started from `x 0`. -/
theorem IsPbcPointSol.eq_pbcPointSol {Ω : Type*} {f : ℝ → ℝ} {k : ℕ} {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsPbcPointSol f k α l ξ x) :
    x = pbcPointSol f k α l ξ (x 0) := by
  funext n ω
  induction n with
  | zero => rfl
  | succ n ih => rw [hx n ω, pbcPointSol_succ, ih]

/-- Equivalence between `IsPbcPointSol` for `x` and `IsPulsedControlSol` for the shifted
coordinate `z n ω = x n ω - K` with map `g z = f (z + K) - K` and `pbcG g`. -/
theorem isPbcPointSol_iff_isPulsedControlSol {Ω : Type*} {f : ℝ → ℝ} {K α l : ℝ} {k : ℕ}
    {ξ x : ℕ → Ω → ℝ} :
    IsPbcPointSol f k α l ξ x ↔
      IsPulsedControlSol (fun z ↦ f (z + K) - K) (pbcG (fun z ↦ f (z + K) - K)) k α l ξ
        (fun n ω ↦ x n ω - K) := by
  rw [isPbcPointSol_def, isPulsedControlSol_def]
  refine forall₂_congr fun n ω ↦ ?_
  split_ifs
  · rw [pbcG_def, sub_add_cancel]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [sub_add_cancel]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma integrable_log_comp_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) (hξ_bdd : ∀ ω, |ξ ω| ≤ 1)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {lo hi : ℝ} (hlo : 0 < lo)
    (hbd : ∀ v, |v| ≤ 1 → lo ≤ φ v ∧ φ v ≤ hi) :
    Integrable (fun ω ↦ Real.log (φ (ξ ω))) μ := by
  refine Integrable.of_bound
    (Real.measurable_log.comp (hφ_meas.comp hξ_meas)).aestronglyMeasurable
    (max |Real.log lo| |Real.log hi|) (Eventually.of_forall fun ω ↦ ?_)
  have hmem := hbd (ξ ω) (hξ_bdd ω)
  have h1 : Real.log lo ≤ Real.log (φ (ξ ω)) := Real.log_le_log hlo hmem.1
  have h2 : Real.log (φ (ξ ω)) ≤ Real.log hi :=
    Real.log_le_log (lt_of_lt_of_le hlo hmem.1) hmem.2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) h1),
    le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩

private lemma pbc_affine_modulus_props (a b c : ℝ) (hc : 0 < c) :
    Continuous (fun v : ℝ ↦ |a + b * v| + c) ∧
    (∀ v, 0 < |a + b * v| + c) ∧
    (∀ v, |v| ≤ 1 → c ≤ |a + b * v| + c ∧ |a + b * v| + c ≤ |a| + |b| + c) := by
  refine ⟨(continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id))).add
      continuous_const,
    fun v ↦ by linarith [abs_nonneg (a + b * v)],
    fun v hv ↦ ⟨by linarith [abs_nonneg (a + b * v)], ?_⟩⟩
  calc |a + b * v| + c
      ≤ |a| + |b * v| + c := by linarith [abs_add_le a (b * v)]
    _ = |a| + |b| * |v| + c := by rw [abs_mul]
    _ ≤ |a| + |b| * 1 + c := by gcongr
    _ = |a| + |b| + c := by ring

/-! ### 2. Local Stabilization of a Point Equilibrium under Linear Expansion -/

private lemma exists_common_delta_one {ψ : ℝ → ℝ}
    (hψ : Tendsto ψ (nhdsWithin 0 (Set.Ici 0)) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → |ψ t| < ε := by
  obtain ⟨δ, hδ, hspec⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hψ) ε hε
  refine ⟨δ, hδ, fun t ht0 htδ ↦ ?_⟩
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    exact htδ
  simpa [Real.dist_eq] using hspec ht0 hdist

private lemma pbcG_linearExp_bound {f : ℝ → ℝ} {K u₀ A : ℝ} {φ ψ : Fin 1 → ℝ → ℝ}
    (hf : CycleLinearExp f Nat.zero_lt_one (fun _ ↦ K) u₀ (fun _ ↦ A) φ ψ)
    (α l : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ ∈ Set.Ioc (0 : ℝ) u₀, ∀ z v, |z| ≤ u₁ → |v| ≤ 1 →
      |f (z + K) - K| ≤ (|A| + ε) * |z| ∧
      |pbcG (fun w ↦ f (w + K) - K) z α l v| ≤
        (|(1 - α) * A + α + (1 - A) * l * v| + (|1 - α| + |l| + 1) * ε) * |z| := by
  obtain ⟨δ, hδ, hspec⟩ := exists_common_delta_one (hf.psi_tendsto 0) hε
  let u₁ : ℝ := min (u₀ / 2) (δ / 2)
  have hu₁_pos : 0 < u₁ := lt_min (half_pos hf.u0_pos) (half_pos hδ)
  have hu₁_lt_u₀ : u₁ < u₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hf.u0_pos)
  have hu₁_lt_δ : u₁ < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  refine ⟨u₁, ⟨hu₁_pos, hu₁_lt_u₀.le⟩, fun z v hz hv ↦ ?_⟩
  have hzx : |(z + K) - K| < u₀ := by simpa [add_sub_cancel_right] using lt_of_le_of_lt hz hu₁_lt_u₀
  have hlin := hf.eq_linear_add 0 hzx
  have hphi := hf.abs_phi_le 0 hzx
  simp only [Fin.val_zero, zero_add, add_sub_cancel_right] at hlin hphi
  rw [cyclePt_def] at hlin
  have hψ_lt : ψ 0 |z| < ε := by
    have h1 := hspec |z| (abs_nonneg z) (lt_of_le_of_lt hz hu₁_lt_δ)
    rwa [abs_of_nonneg (hf.psi_nonneg 0 _)] at h1
  have hphi_le : |φ 0 (z + K)| ≤ ε * |z| :=
    hphi.trans (mul_le_mul_of_nonneg_right hψ_lt.le (abs_nonneg z))
  constructor
  · have hfg : f (z + K) - K = A * z + φ 0 (z + K) := by linarith
    rw [hfg]
    calc |A * z + φ 0 (z + K)|
        ≤ |A * z| + |φ 0 (z + K)| := abs_add_le _ _
      _ ≤ |A| * |z| + ε * |z| := by rw [abs_mul]; linarith
      _ = (|A| + ε) * |z| := by ring
  · have hGeq : pbcG (fun w ↦ f (w + K) - K) z α l v =
        ((1 - α) * A + α + (1 - A) * l * v) * z + (1 - α - l * v) * φ 0 (z + K) := by
      rw [pbcG, hlin]
      ring
    have hcoef : |1 - α - l * v| ≤ |1 - α| + |l| + 1 := by
      calc |1 - α - l * v|
          ≤ |1 - α| + |l * v| := abs_sub _ _
        _ = |1 - α| + |l| * |v| := by rw [abs_mul]
        _ ≤ |1 - α| + |l| * 1 := by gcongr
        _ ≤ |1 - α| + |l| + 1 := by linarith
    rw [hGeq]
    calc |((1 - α) * A + α + (1 - A) * l * v) * z + (1 - α - l * v) * φ 0 (z + K)|
        ≤ |((1 - α) * A + α + (1 - A) * l * v) * z| + |(1 - α - l * v) * φ 0 (z + K)| :=
          abs_add_le _ _
      _ = |(1 - α) * A + α + (1 - A) * l * v| * |z| + |1 - α - l * v| * |φ 0 (z + K)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |(1 - α) * A + α + (1 - A) * l * v| * |z| + (|1 - α| + |l| + 1) * (ε * |z|) :=
          add_le_add_right (mul_le_mul hcoef hphi_le (abs_nonneg _) (by positivity)) _
      _ = (|(1 - α) * A + α + (1 - A) * l * v| + (|1 - α| + |l| + 1) * ε) * |z| := by ring

private lemma exists_eps_pbc_log_gt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {A α l : ℝ} {ξ : ℕ → Ω → ℝ}
    (hA : A ≠ 0 ∨ k = 1) (hξ : IsBoundedIID μ ξ)
    (hnonzero : ∀ᵐ ω ∂μ, (1 - α) * A + α + (1 - A) * l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |(1 - α) * A + α + (1 - A) * l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |(1 - α) * A + α + (1 - A) * l * ξ 1 ω| ∂μ) >
      ((k : ℝ) - 1) * Real.log |A|)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε > 0, ε < ε₀ ∧
      -(∫ ω, Real.log (|(1 - α) * A + α + (1 - A) * l * ξ 1 ω| +
        (|1 - α| + |l| + 1) * ε) ∂μ) > ((k : ℝ) - 1) * Real.log (|A| + ε) := by
  let C : ℝ := |1 - α| + |l| + 1
  let M₀ : ℝ := |(1 - α) * A + α| + |(1 - A) * l|
  let f₀ : ℝ → ℝ := fun v ↦ |(1 - α) * A + α + (1 - A) * l * v|
  let seq : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 1)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hseq_pos : ∀ r, 0 < seq r := fun r ↦ by dsimp only [seq]; positivity
  have hseq_le : ∀ r, seq r ≤ 1 := fun r ↦ by
    dsimp only [seq]; rw [div_le_one (by positivity)]; linarith
  have hseq_tend : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf₀_meas : Measurable f₀ := by
    dsimp only [f₀]
    exact (continuous_abs.comp
      (continuous_const.add (continuous_const.mul continuous_id))).measurable
  have hdom_int : Integrable (fun ω ↦ |Real.log (f₀ (ξ 1 ω))| + |Real.log (M₀ + C)|) μ :=
    hint.abs.add (integrable_const _)
  have hint_conv : Tendsto (fun r : ℕ ↦ ∫ ω, Real.log (f₀ (ξ 1 ω) + C * seq r) ∂μ) atTop
      (𝓝 (∫ ω, Real.log (f₀ (ξ 1 ω)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ |Real.log (f₀ (ξ 1 ω))| + |Real.log (M₀ + C)|) ?_ hdom_int ?_ ?_
    · intro r
      exact (Real.measurable_log.comp
        ((hf₀_meas.comp (hξ.measurable le_rfl)).add measurable_const)).aestronglyMeasurable
    · intro r
      filter_upwards [hnonzero] with ω hω
      have hf₀_pos : 0 < f₀ (ξ 1 ω) := abs_pos.mpr hω
      have hf₀_le : f₀ (ξ 1 ω) ≤ M₀ := by
        dsimp only [f₀, M₀]
        calc |(1 - α) * A + α + (1 - A) * l * ξ 1 ω|
            ≤ |(1 - α) * A + α| + |(1 - A) * l * ξ 1 ω| := abs_add_le _ _
          _ = |(1 - α) * A + α| + |(1 - A) * l| * |ξ 1 ω| := by rw [abs_mul]
          _ ≤ |(1 - α) * A + α| + |(1 - A) * l| * 1 := by
              gcongr; exact hξ.abs_le_one le_rfl ω
          _ = |(1 - α) * A + α| + |(1 - A) * l| := by ring
      have hhi_val : f₀ (ξ 1 ω) + C * seq r ≤ M₀ + C := by
        have hCseq : C * seq r ≤ C * 1 := mul_le_mul_of_nonneg_left (hseq_le r) hC_pos.le
        linarith
      have hlo : Real.log (f₀ (ξ 1 ω)) ≤ Real.log (f₀ (ξ 1 ω) + C * seq r) :=
        Real.log_le_log hf₀_pos (by linarith [mul_pos hC_pos (hseq_pos r)])
      have hhi : Real.log (f₀ (ξ 1 ω) + C * seq r) ≤ Real.log (M₀ + C) :=
        Real.log_le_log (by linarith [mul_pos hC_pos (hseq_pos r)]) hhi_val
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log (f₀ (ξ 1 ω))), abs_nonneg (Real.log (M₀ + C))],
        by linarith [le_abs_self (Real.log (M₀ + C)), abs_nonneg (Real.log (f₀ (ξ 1 ω)))]⟩
    · filter_upwards [hnonzero] with ω hω
      have hadd : Tendsto (fun r : ℕ ↦ f₀ (ξ 1 ω) + C * seq r) atTop (𝓝 (f₀ (ξ 1 ω))) := by
        simpa [mul_zero, add_zero] using (hseq_tend.const_mul C).const_add (f₀ (ξ 1 ω))
      exact (Real.continuousAt_log (abs_pos.mpr hω).ne').tendsto.comp hadd
  have hrhs_conv : Tendsto (fun r : ℕ ↦ ((k : ℝ) - 1) * Real.log (|A| + seq r)) atTop
      (𝓝 (((k : ℝ) - 1) * Real.log |A|)) := by
    rcases hA with hAne | rfl
    · have hadd : Tendsto (fun r : ℕ ↦ |A| + seq r) atTop (𝓝 |A|) := by
        simpa [add_zero] using hseq_tend.const_add |A|
      exact ((Real.continuousAt_log (abs_ne_zero.mpr hAne)).tendsto.comp hadd).const_mul _
    · simp
  have hdiff : Tendsto (fun r : ℕ ↦
      -(∫ ω, Real.log (f₀ (ξ 1 ω) + C * seq r) ∂μ) -
        ((k : ℝ) - 1) * Real.log (|A| + seq r)) atTop
      (𝓝 (-(∫ ω, Real.log (f₀ (ξ 1 ω)) ∂μ) - ((k : ℝ) - 1) * Real.log |A|)) :=
    hint_conv.neg.sub hrhs_conv
  have hpos_lim : 0 < -(∫ ω, Real.log (f₀ (ξ 1 ω)) ∂μ) - ((k : ℝ) - 1) * Real.log |A| := by
    dsimp only [f₀]; linarith
  have hev := (hdiff.eventually (lt_mem_nhds hpos_lim)).and (hseq_tend.eventually (gt_mem_nhds hε₀))
  obtain ⟨r, hr1, hr2⟩ := hev.exists
  exact ⟨seq r, hseq_pos r, hr2, by linarith⟩

private lemma pbc_point_linear_local_stab_one_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {K u₀ A : ℝ} {φ ψ : Fin 1 → ℝ → ℝ} {k : ℕ} {α l γ : ℝ} {ξ : ℕ → Ω → ℝ}
    (hk : 1 ≤ k) (hA : 1 ≤ |A|)
    (hf : CycleLinearExp f Nat.zero_lt_one (fun _ ↦ K) u₀ (fun _ ↦ A) φ ψ)
    (hξ : IsBoundedIID μ ξ)
    (hnonzero : ∀ᵐ ω ∂μ, (1 - α) * A + α + (1 - A) * l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |(1 - α) * A + α + (1 - A) * l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |(1 - α) * A + α + (1 - A) * l * ξ 1 ω| ∂μ) >
      ((k : ℝ) - 1) * Real.log |A|)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ z, IsPulsedControlSol (fun w ↦ f (w + K) - K)
        (pbcG (fun w ↦ f (w + K) - K)) k α l ξ z →
        (∀ ω, |z 0 ω| ≤ δ₀) → ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) := by
  have hAne : A ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hA; linarith
  obtain ⟨ε, hε, -, hlog_eps⟩ :=
    exists_eps_pbc_log_gt (Or.inl hAne) hξ hnonzero hint hlog zero_lt_one
  obtain ⟨u₁, ⟨hu₁_pos, hu₁_le⟩, hbound⟩ := pbcG_linearExp_bound hf α l hε
  let g : ℝ → ℝ := fun w ↦ f (w + K) - K
  let C : ℝ := |1 - α| + |l| + 1
  let M₀ : ℝ := |(1 - α) * A + α| + |(1 - A) * l|
  let φ₁ : ℝ → ℝ := fun v ↦ |(1 - α) * A + α + (1 - A) * l * v| + C * ε
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨hφ₁_cont, hφ₁_pos, hφ₁_strict⟩ :=
    pbc_affine_modulus_props ((1 - α) * A + α) ((1 - A) * l) (C * ε) (mul_pos hC_pos hε)
  have hg_lip : LocalLipAtZero g u₁ (|A| + ε) := by
    rw [localLipAtZero_def]
    exact ⟨hu₁_pos, by linarith, fun z hz ↦ (hbound z 0 hz (by simp)).1⟩
  have hφ₁_bds : ∀ v, |v| ≤ 1 → 0 ≤ φ₁ v ∧ φ₁ v ≤ M₀ + C * ε := fun v hv ↦
    ⟨(hφ₁_pos v).le, (hφ₁_strict v hv).2⟩
  have hφ₁_int : Integrable (fun ω ↦ Real.log (φ₁ (ξ 1 ω))) μ :=
    integrable_log_comp_of_bounded (hξ.measurable le_rfl) (hξ.abs_le_one le_rfl)
      hφ₁_cont.measurable (mul_pos hC_pos hε) hφ₁_strict
  exact pulsedControl_local_stab_of_nonneg_modulus hk hg_lip hξ hu₁_pos le_rfl
    φ₁ hφ₁_cont.measurable hφ₁_bds (fun z v hv hz ↦ (hbound z v hz hv).2)
    (Eventually.of_forall fun ω ↦ hφ₁_pos _) hφ₁_int hlog_eps hγ

private lemma not_dvd_mul_add_succ_pbc {k m j : ℕ} (hj : j + 1 < k) : ¬ k ∣ m * k + j + 1 := by
  intro hdvd
  have h1 : k ∣ j + 1 := by
    have h2 : k ∣ m * k := dvd_mul_left k m
    have h3 : m * k + (j + 1) = m * k + j + 1 := by omega
    rw [← h3] at hdvd
    exact (Nat.dvd_add_right h2).mp hdvd
  have hle := Nat.le_of_dvd (Nat.succ_pos j) h1
  omega

private lemma pulsedControl_block_iterate_eq {Ω : Type*} {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℕ} {α l : ℝ} {ξ z : ℕ → Ω → ℝ} (hz : IsPulsedControlSol g G k α l ξ z)
    (s : ℕ) (ω : Ω) :
    ∀ {j : ℕ}, j < k → z (s * k + j) ω = g^[j] (z (s * k) ω)
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := pulsedControl_block_iterate_eq hz s ω (by omega : j < k)
    rw [← Nat.add_assoc, hz.step_not_dvd (not_dvd_mul_add_succ_pbc hj) ω, ih,
      Function.iterate_succ_apply']

private lemma pulsedControl_block_step {Ω : Type*} {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℕ} (hk : 1 ≤ k) {α l : ℝ} {ξ z : ℕ → Ω → ℝ}
    (hz : IsPulsedControlSol g G k α l ξ z) :
    IsPulsedControlSol id (fun y a b v ↦ G (g^[k - 1] y) a b v) 1 α l
      (fun s ω ↦ ξ (s * k) ω) (fun s ω ↦ z (s * k) ω) := by
  rw [isPulsedControlSol_def]
  intro s ω
  simp only [Nat.one_dvd, ↓reduceIte]
  have hend : s * k + (k - 1) + 1 = (s + 1) * k := by
    have : (s + 1) * k = s * k + k := Nat.succ_mul s k
    omega
  have hdvd : k ∣ s * k + (k - 1) + 1 := by
    rw [hend]; exact dvd_mul_left k (s + 1)
  have hstep := hz.step_dvd hdvd ω
  rw [hend] at hstep
  rw [hstep, pulsedControl_block_iterate_eq hz s ω (by omega : k - 1 < k)]

private lemma iterate_contractive_bound {g : ℝ → ℝ} {u₁ L₁ : ℝ} (hL0 : 0 ≤ L₁) (hL1 : L₁ ≤ 1)
    (hg : ∀ z, |z| ≤ u₁ → |g z| ≤ L₁ * |z|) :
    ∀ j : ℕ, ∀ y, |y| ≤ u₁ → |g^[j] y| ≤ L₁ ^ j * |y| ∧ |g^[j] y| ≤ u₁
  | 0, y, hy => by simp [hy]
  | j + 1, y, hy => by
    obtain ⟨ih1, ih2⟩ := iterate_contractive_bound hL0 hL1 hg j y hy
    rw [Function.iterate_succ_apply']
    have hstep := hg (g^[j] y) ih2
    have hpow : |g (g^[j] y)| ≤ L₁ ^ (j + 1) * |y| := by
      calc |g (g^[j] y)|
          ≤ L₁ * |g^[j] y| := hstep
        _ ≤ L₁ * (L₁ ^ j * |y|) := mul_le_mul_of_nonneg_left ih1 hL0
        _ = L₁ ^ (j + 1) * |y| := by rw [pow_succ']; ring
    have hu : |g (g^[j] y)| ≤ u₁ := by
      calc |g (g^[j] y)| ≤ L₁ * |g^[j] y| := hstep
        _ ≤ 1 * u₁ := mul_le_mul hL1 ih2 (abs_nonneg _) zero_le_one
        _ = u₁ := one_mul u₁
    exact ⟨hpow, hu⟩

private lemma pbc_point_linear_local_stab_lt_one_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {K u₀ A : ℝ} {φ ψ : Fin 1 → ℝ → ℝ} {k : ℕ} {α l γ : ℝ} {ξ : ℕ → Ω → ℝ}
    (hk : 1 ≤ k) (hA0 : 0 < |A|) (hA1 : |A| < 1)
    (hf : CycleLinearExp f Nat.zero_lt_one (fun _ ↦ K) u₀ (fun _ ↦ A) φ ψ)
    (hξ : IsBoundedIID μ ξ)
    (hnonzero : ∀ᵐ ω ∂μ, (1 - α) * A + α + (1 - A) * l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |(1 - α) * A + α + (1 - A) * l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |(1 - α) * A + α + (1 - A) * l * ξ 1 ω| ∂μ) >
      ((k : ℝ) - 1) * Real.log |A|)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ z, IsPulsedControlSol (fun w ↦ f (w + K) - K)
        (pbcG (fun w ↦ f (w + K) - K)) k α l ξ z →
        (∀ ω, |z 0 ω| ≤ δ₀) → ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) := by
  have hAne : A ≠ 0 := abs_pos.mp hA0
  obtain ⟨ε, hε, hε_lt, hlog_eps⟩ := exists_eps_pbc_log_gt (Or.inl hAne) hξ hnonzero hint hlog
    (half_pos (sub_pos.mpr hA1))
  let L₁ : ℝ := |A| + ε
  have hL₁_pos : 0 < L₁ := by dsimp only [L₁]; linarith
  have hL₁_lt : L₁ < 1 := by dsimp only [L₁]; linarith
  obtain ⟨u₁, ⟨hu₁_pos, -⟩, hbound⟩ := pbcG_linearExp_bound hf α l hε
  let g : ℝ → ℝ := fun w ↦ f (w + K) - K
  let C : ℝ := |1 - α| + |l| + 1
  let M₀ : ℝ := |(1 - α) * A + α| + |(1 - A) * l|
  let φ₁ : ℝ → ℝ := fun v ↦ |(1 - α) * A + α + (1 - A) * l * v| + C * ε
  let φ_eff : ℝ → ℝ := fun v ↦ φ₁ v * L₁ ^ (k - 1)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨hφ₁_cont, hφ₁_pos, hφ₁_strict⟩ :=
    pbc_affine_modulus_props ((1 - α) * A + α) ((1 - A) * l) (C * ε) (mul_pos hC_pos hε)
  have hφ_eff_meas : Measurable φ_eff := (hφ₁_cont.measurable).mul measurable_const
  have hφ_eff_bds_strict : ∀ v, |v| ≤ 1 →
      C * ε * L₁ ^ (k - 1) ≤ φ_eff v ∧ φ_eff v ≤ (M₀ + C * ε) * L₁ ^ (k - 1) := by
    intro v hv
    have hb := hφ₁_strict v hv
    exact ⟨mul_le_mul_of_nonneg_right hb.1 (pow_nonneg hL₁_pos.le _),
      mul_le_mul_of_nonneg_right hb.2 (pow_nonneg hL₁_pos.le _)⟩
  have hφ_eff_bds : ∀ v, |v| ≤ 1 → 0 ≤ φ_eff v ∧ φ_eff v ≤ (M₀ + C * ε) * L₁ ^ (k - 1) :=
    fun v hv ↦ ⟨le_trans (by positivity) (hφ_eff_bds_strict v hv).1,
      (hφ_eff_bds_strict v hv).2⟩
  have hg_u₁ : ∀ x, |x| ≤ u₁ → |g x| ≤ L₁ * |x| := fun x hx ↦ (hbound x 0 hx (by simp)).1
  have hG_eff_bound : ∀ y v, |v| ≤ 1 → |y| ≤ u₁ →
      |pbcG g (g^[k - 1] y) α l v| ≤ φ_eff v * |y| := by
    intro y v hv hy
    obtain ⟨hiter_pow, hiter_u₁⟩ :=
      iterate_contractive_bound hL₁_pos.le hL₁_lt.le hg_u₁ (k - 1) y hy
    have hstep := (hbound (g^[k - 1] y) v hiter_u₁ hv).2
    calc |pbcG g (g^[k - 1] y) α l v|
        ≤ φ₁ v * |g^[k - 1] y| := hstep
      _ ≤ φ₁ v * (L₁ ^ (k - 1) * |y|) := mul_le_mul_of_nonneg_left hiter_pow (hφ₁_pos v).le
      _ = φ_eff v * |y| := by dsimp only [φ_eff]; ring
  let ξ_eff : ℕ → Ω → ℝ := fun s ω ↦ ξ (s * k) ω
  have hξ_eff : IsBoundedIID μ ξ_eff := hξ.subseq_mul hk
  have hφ_eff_pos : ∀ v, 0 < φ_eff v := fun v ↦ mul_pos (hφ₁_pos v) (pow_pos hL₁_pos _)
  have hid : IdentDistrib (ξ_eff 1) (ξ 1) μ μ := by
    simpa [ξ_eff] using hξ.identDistrib hk
  have hφ_eff_int : Integrable (fun ω ↦ Real.log (φ_eff (ξ_eff 1 ω))) μ :=
    integrable_log_comp_of_bounded (hξ_eff.measurable le_rfl) (hξ_eff.abs_le_one le_rfl)
      hφ_eff_meas (mul_pos (mul_pos hC_pos hε) (pow_pos hL₁_pos _)) hφ_eff_bds_strict
  have hlog_eff : -(∫ ω, Real.log (φ_eff (ξ_eff 1 ω)) ∂μ) > (((1 : ℕ) : ℝ) - 1) * Real.log 1 := by
    have hid_log : IdentDistrib (fun ω ↦ Real.log (φ_eff (ξ_eff 1 ω)))
        (fun ω ↦ Real.log (φ_eff (ξ 1 ω))) μ μ :=
      hid.comp (Real.measurable_log.comp hφ_eff_meas)
    rw [hid_log.integral_eq]
    have hpow_ne : L₁ ^ (k - 1) ≠ 0 := (pow_pos hL₁_pos _).ne'
    have hsplit : ∀ ω, Real.log (φ_eff (ξ 1 ω)) =
        Real.log (φ₁ (ξ 1 ω)) + ((k : ℝ) - 1) * Real.log L₁ := fun ω ↦ by
      dsimp only [φ_eff]
      rw [Real.log_mul (hφ₁_pos _).ne' hpow_ne, Real.log_pow, Nat.cast_sub hk, Nat.cast_one]
    have hφ₁_int : Integrable (fun ω ↦ Real.log (φ₁ (ξ 1 ω))) μ := by
      have h_int_eq : (fun ω ↦ Real.log (φ₁ (ξ 1 ω))) =
          fun ω ↦ Real.log (φ_eff (ξ 1 ω)) - ((k : ℝ) - 1) * Real.log L₁ := by
        funext ω; rw [hsplit ω]; ring
      rw [h_int_eq]
      exact (hid_log.integrable_iff.mp hφ_eff_int).sub (integrable_const _)
    simp_rw [hsplit]
    rw [integral_add hφ₁_int (integrable_const _), integral_const, probReal_univ, one_smul]
    simp only [Real.log_one, mul_zero]
    linarith [hlog_eps]
  have hid_lip : LocalLipAtZero id u₁ 1 := by
    rw [localLipAtZero_def]
    exact ⟨hu₁_pos, le_rfl, fun z _ ↦ by simp⟩
  obtain ⟨δ₀, hδ₀_pos, Ω_γ, hΩ_meas, hΩ_prob, hstab⟩ :=
    pulsedControl_local_stab_of_nonneg_modulus (le_refl 1) hid_lip hξ_eff hu₁_pos le_rfl
      φ_eff hφ_eff_meas hφ_eff_bds hG_eff_bound (Eventually.of_forall fun ω ↦ hφ_eff_pos _)
      hφ_eff_int hlog_eff hγ
  refine ⟨δ₀, hδ₀_pos, Ω_γ, hΩ_meas, hΩ_prob, fun z hz hz₀ ω hω ↦ ?_⟩
  have hblock_tend : Tendsto (fun s ↦ z (s * k) ω) atTop (𝓝 0) :=
    hstab (fun s ω' ↦ z (s * k) ω') (pulsedControl_block_step hk hz) (by simpa using hz₀) ω hω
  have hev_u₁ : ∀ᶠ s in atTop, |z (s * k) ω| ≤ u₁ :=
    hblock_tend.eventually (Metric.closedBall_mem_nhds 0 hu₁_pos) |>.mono fun s hs ↦ by
      simpa [Real.dist_eq] using hs
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hev_u₁
  have hcomp_tend : Tendsto (fun n : ℕ ↦ |z ((n / k) * k) ω|) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ n / k) atTop atTop :=
      Nat.tendsto_div_const_atTop (by omega)
    simpa using (hblock_tend.comp hdiv).abs
  refine squeeze_zero_norm' ?_ hcomp_tend
  filter_upwards [eventually_ge_atTop (S₀ * k)] with n hn
  have hs_ge : S₀ ≤ n / k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr hn
  have hrem_lt : n % k < k := Nat.mod_lt n (by omega)
  have hn_eq : (n / k) * k + n % k = n := by rw [mul_comm]; exact Nat.div_add_mod n k
  have hzn : z n ω = g^[n % k] (z ((n / k) * k) ω) := by
    conv_lhs => rw [← hn_eq]
    exact pulsedControl_block_iterate_eq hz (n / k) ω hrem_lt
  rw [Real.norm_eq_abs, hzn]
  have hiter_bd := (iterate_contractive_bound hL₁_pos.le hL₁_lt.le hg_u₁ (n % k)
    (z ((n / k) * k) ω) (hS₀ (n / k) hs_ge)).1
  exact hiter_bd.trans (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ hL₁_pos.le hL₁_lt.le))

private lemma pbc_point_linear_local_stab_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {K u₀ : ℝ} {φ ψ : Fin 1 → ℝ → ℝ} {k : ℕ} {α l γ : ℝ} {ξ : ℕ → Ω → ℝ}
    (hk : 1 ≤ k)
    (hf : CycleLinearExp f Nat.zero_lt_one (fun _ ↦ K) u₀ (fun _ ↦ 0) φ ψ)
    (hξ : IsBoundedIID μ ξ)
    (hnonzero : ∀ᵐ ω ∂μ, (1 - α) * 0 + α + (1 - 0) * l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |(1 - α) * 0 + α + (1 - 0) * l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |(1 - α) * 0 + α + (1 - 0) * l * ξ 1 ω| ∂μ) >
      ((k : ℝ) - 1) * Real.log |(0 : ℝ)|)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ z, IsPulsedControlSol (fun w ↦ f (w + K) - K)
        (pbcG (fun w ↦ f (w + K) - K)) k α l ξ z →
        (∀ ω, |z 0 ω| ≤ δ₀) → ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) := by
  by_cases hk1 : k = 1
  · subst hk1
    obtain ⟨ε, hε, hε_lt, hlog_eps⟩ :=
      exists_eps_pbc_log_gt (Or.inr rfl) hξ hnonzero hint hlog (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨u₁, ⟨hu₁_pos, -⟩, hbound⟩ := pbcG_linearExp_bound hf α l hε
    let g : ℝ → ℝ := fun w ↦ f (w + K) - K
    let C : ℝ := |1 - α| + |l| + 1
    let M₀ : ℝ := |α| + |l|
    let φ₁ : ℝ → ℝ := fun v ↦ |α + l * v| + C * ε
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    obtain ⟨hφ₁_cont, hφ₁_pos, hφ₁_strict⟩ :=
      pbc_affine_modulus_props α l (C * ε) (mul_pos hC_pos hε)
    have hg_lip : LocalLipAtZero g u₁ 1 := by
      rw [localLipAtZero_def]
      refine ⟨hu₁_pos, le_rfl, fun z hz ↦ ?_⟩
      have h1 := (hbound z 0 hz (by simp)).1
      simp only [abs_zero, zero_add] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg z))
    have hφ₁_bds : ∀ v, |v| ≤ 1 → 0 ≤ φ₁ v ∧ φ₁ v ≤ M₀ + C * ε := fun v hv ↦
      ⟨(hφ₁_pos v).le, (hφ₁_strict v hv).2⟩
    have hφ₁_int : Integrable (fun ω ↦ Real.log (φ₁ (ξ 1 ω))) μ :=
      integrable_log_comp_of_bounded (hξ.measurable le_rfl) (hξ.abs_le_one le_rfl)
        hφ₁_cont.measurable (mul_pos hC_pos hε) hφ₁_strict
    have hG_bd : ∀ z v, |v| ≤ 1 → |z| ≤ u₁ → |pbcG g z α l v| ≤ φ₁ v * |z| := fun z v hv hz ↦ by
      have h1 := (hbound z v hz hv).2
      simpa [φ₁, C] using h1
    have hlog_eps' : -(∫ ω, Real.log (φ₁ (ξ 1 ω)) ∂μ) > (((1 : ℕ) : ℝ) - 1) * Real.log 1 := by
      simpa [φ₁, C] using hlog_eps
    exact pulsedControl_local_stab_of_nonneg_modulus le_rfl hg_lip hξ hu₁_pos le_rfl
      φ₁ hφ₁_cont.measurable hφ₁_bds hG_bd
      (Eventually.of_forall fun ω ↦ hφ₁_pos _) hφ₁_int hlog_eps' hγ
  · have hk2 : 2 ≤ k := by omega
    let C : ℝ := |1 - α| + |l| + 1
    let M₀ : ℝ := |α| + |l|
    let M₁ : ℝ := M₀ + C
    have hC_ge : 1 ≤ C := by dsimp only [C]; linarith [abs_nonneg (1 - α), abs_nonneg l]
    have hM₁_ge : 1 ≤ M₁ := by dsimp only [M₁, M₀]; linarith [abs_nonneg α, abs_nonneg l]
    let ε : ℝ := min (1 / 2) (1 / (2 * M₁))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_one : ε ≤ 1 := hε_le_half.trans (by norm_num)
    have hM₁_eps : M₁ * ε ≤ 1 / 2 := by
      calc M₁ * ε ≤ M₁ * (1 / (2 * M₁)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = 1 / 2 := by field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hM₁_ge)]
    obtain ⟨u₁, ⟨hu₁_pos, -⟩, hbound⟩ := pbcG_linearExp_bound hf α l hε_pos
    let g : ℝ → ℝ := fun w ↦ f (w + K) - K
    have hg_u₁ : ∀ x, |x| ≤ u₁ → |g x| ≤ ε * |x| := fun x hx ↦ by
      have h1 := (hbound x 0 hx (by simp)).1
      simpa using h1
    have hG_eff_bd : ∀ y v, |v| ≤ 1 → |y| ≤ u₁ →
        |pbcG g (g^[k - 1] y) α l v| ≤ (1 / 2 : ℝ) * |y| := by
      intro y v hv hy
      obtain ⟨hiter_pow, hiter_u₁⟩ :=
        iterate_contractive_bound hε_pos.le hε_le_one hg_u₁ (k - 1) y hy
      have hstep := (hbound (g^[k - 1] y) v hiter_u₁ hv).2
      have hcoef : |(1 - α) * 0 + α + (1 - 0) * l * v| + C * ε ≤ M₁ := by
        have h1 : |α + l * v| ≤ M₀ := by
          calc |α + l * v| ≤ |α| + |l * v| := abs_add_le _ _
            _ = |α| + |l| * |v| := by rw [abs_mul]
            _ ≤ |α| + |l| * 1 := by gcongr
            _ = M₀ := by dsimp only [M₀]; ring
        have h2 : C * ε ≤ C := mul_le_of_le_one_right (by positivity) hε_le_one
        simpa [C, M₁] using add_le_add h1 h2
      have hpow_le : ε ^ (k - 1) ≤ ε := by
        have hksub : 1 ≤ k - 1 := by omega
        calc ε ^ (k - 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le hε_le_one hksub
          _ = ε := pow_one ε
      calc |pbcG g (g^[k - 1] y) α l v|
          ≤ (|(1 - α) * 0 + α + (1 - 0) * l * v| + C * ε) * |g^[k - 1] y| := hstep
        _ ≤ M₁ * |g^[k - 1] y| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        _ ≤ M₁ * (ε ^ (k - 1) * |y|) := mul_le_mul_of_nonneg_left hiter_pow (by linarith)
        _ ≤ M₁ * (ε * |y|) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg y)) (by linarith)
        _ = (M₁ * ε) * |y| := by ring
        _ ≤ (1 / 2) * |y| := mul_le_mul_of_nonneg_right hM₁_eps (abs_nonneg y)
    have hid_lip : LocalLipAtZero id u₁ 1 := by
      rw [localLipAtZero_def]
      exact ⟨hu₁_pos, le_rfl, fun z _ ↦ by simp⟩
    have hsure := fun z (hz : IsPulsedControlSol g (pbcG g) k α l ξ z) (hz₀ : ∀ ω, |z 0 ω| ≤ u₁) ω ↦
      pulsedControl_sure_stab_of_bound (le_refl 1) hid_lip hu₁_pos le_rfl
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) * 1 ^ (1 - 1) < 1)
        (fun s ω' hs ↦ hξ.abs_le_one (Nat.mul_pos hs hk) ω')
        hG_eff_bd (pulsedControl_block_step hk hz) (by simpa using hz₀) ω
    refine ⟨u₁, hu₁_pos, Set.univ, MeasurableSet.univ, ?_, fun z hz hz₀ ω _ ↦ ?_⟩
    · rw [probReal_univ]
      linarith [hγ.1]
    · have hblock_tend : Tendsto (fun s ↦ z (s * k) ω) atTop (𝓝 0) := hsure z hz hz₀ ω
      have hcomp_tend : Tendsto (fun n : ℕ ↦ |z ((n / k) * k) ω|) atTop (𝓝 0) := by
        simpa using (hblock_tend.comp (Nat.tendsto_div_const_atTop (by omega))).abs
      have hblock_u₁ : ∀ s, |z (s * k) ω| ≤ u₁ := by
        intro s
        induction s with
        | zero => simpa using hz₀ ω
        | succ s ih =>
          have hstep := (pulsedControl_block_step hk hz).step_dvd (Nat.one_dvd (s + 1)) ω
          calc |z ((s + 1) * k) ω|
              = |pbcG g (g^[k - 1] (z (s * k) ω)) α l (ξ ((s + 1) * k) ω)| := by rw [hstep]
            _ ≤ (1 / 2) * |z (s * k) ω| :=
                hG_eff_bd _ _ (hξ.abs_le_one (Nat.mul_pos (Nat.succ_pos s) hk) ω) ih
            _ ≤ 1 * u₁ := mul_le_mul (by norm_num) ih (abs_nonneg _) zero_le_one
            _ = u₁ := one_mul u₁
      refine squeeze_zero_norm (fun n ↦ ?_) hcomp_tend
      have hrem_lt : n % k < k := Nat.mod_lt n (by omega)
      have hn_eq : (n / k) * k + n % k = n := by rw [mul_comm]; exact Nat.div_add_mod n k
      have hzn : z n ω = g^[n % k] (z ((n / k) * k) ω) := by
        conv_lhs => rw [← hn_eq]
        exact pulsedControl_block_iterate_eq hz (n / k) ω hrem_lt
      rw [Real.norm_eq_abs, hzn]
      have hiter_bd := (iterate_contractive_bound hε_pos.le hε_le_one hg_u₁ (n % k)
        (z ((n / k) * k) ω) (hblock_u₁ (n / k))).1
      exact hiter_bd.trans (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ hε_pos.le hε_le_one))

/-- Local stochastic stabilization of a point equilibrium `K` under pulsed stochastic PBC when `f`
satisfies the first-order expansion `CycleLinearExp` with `d = 1` around `K` and
`-𝔼[ln |(1 - α) A + α + (1 - A) l ξ₁|] > (k - 1) ln |A|`. -/
theorem pbc_point_linear_local_stab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {K u₀ A : ℝ} {φ ψ : Fin 1 → ℝ → ℝ} {k : ℕ} {α l γ : ℝ} {ξ : ℕ → Ω → ℝ}
    (hk : 1 ≤ k)
    (hf : CycleLinearExp f Nat.zero_lt_one (fun _ ↦ K) u₀ (fun _ ↦ A) φ ψ)
    (hξ : IsBoundedIID μ ξ)
    (hnonzero : ∀ᵐ ω ∂μ, (1 - α) * A + α + (1 - A) * l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |(1 - α) * A + α + (1 - A) * l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |(1 - α) * A + α + (1 - A) * l * ξ 1 ω| ∂μ) >
      ((k : ℝ) - 1) * Real.log |A|)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ x, IsPbcPointSol f k α l ξ x → (∀ ω, |x 0 ω - K| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ x n ω) atTop (𝓝 K) := by
  have hshift : ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ z, IsPulsedControlSol (fun w ↦ f (w + K) - K)
        (pbcG (fun w ↦ f (w + K) - K)) k α l ξ z →
        (∀ ω, |z 0 ω| ≤ δ₀) → ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) := by
    by_cases h1 : 1 ≤ |A|
    · exact pbc_point_linear_local_stab_one_le hk h1 hf hξ hnonzero hint hlog hγ
    · push Not at h1
      by_cases h0 : A = 0
      · subst h0
        exact pbc_point_linear_local_stab_zero hk hf hξ hnonzero hint hlog hγ
      · exact pbc_point_linear_local_stab_lt_one_ne_zero hk (abs_pos.mpr h0) h1 hf hξ hnonzero
          hint hlog hγ
  rcases hshift with ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, hstab⟩
  refine ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, fun x hx hx₀ ω hω ↦ ?_⟩
  have hz : IsPulsedControlSol (fun w ↦ f (w + K) - K) (pbcG (fun w ↦ f (w + K) - K)) k α l ξ
      (fun n ω ↦ x n ω - K) :=
    isPbcPointSol_iff_isPulsedControlSol.mp hx
  have htend := hstab (fun n ω ↦ x n ω - K) hz hx₀ ω hω
  simpa using htend.add_const K

/-! ### 3. Non-Differentiable Sign-Changing PBC Around a Point Equilibrium -/

private lemma pbcG_signChange_abs_le {f : ℝ → ℝ} {K u₀ L α l v z : ℝ}
    (hf : LocalLipAtZero (fun w ↦ f (w + K) - K) u₀ L)
    (hleft : ∀ x ∈ Set.Icc (K - u₀) K, K ≤ f x)
    (hright : ∀ x ∈ Set.Icc K (K + u₀), f x ≤ K)
    (hl0 : 0 ≤ l) (hl_lt : l < min α (1 - α)) (hv : |v| ≤ 1) (hz : |z| ≤ u₀) :
    0 < α + l * v ∧ 0 < 1 - α - l * v ∧
      |pbcG (fun w ↦ f (w + K) - K) z α l v| ≤
        max (α + l * v) ((1 - α - l * v) * L) * |z| := by
  rcases lt_min_iff.mp hl_lt with ⟨hl_lt_α, hl_lt_1α⟩
  rcases abs_le.mp hv with ⟨hv_lo, hv_hi⟩
  have hlv_lo : -l ≤ l * v := by nlinarith
  have hlv_hi : l * v ≤ l := by nlinarith
  have hpos1 : 0 < α + l * v := by linarith
  have hpos2 : 0 < 1 - α - l * v := by linarith
  refine ⟨hpos1, hpos2, ?_⟩
  let g : ℝ → ℝ := fun w ↦ f (w + K) - K
  have hgz : |g z| ≤ L * |z| := hf.bound hz
  have habs_sandwich : ∀ a b c : ℝ, -a ≤ c → c ≤ b → |c| ≤ max a b := by
    intro a b c hac hcb
    rw [abs_le]
    exact ⟨by linarith [le_max_left a b], hcb.trans (le_max_right a b)⟩
  rcases le_total z 0 with hz0 | hz0
  · have hmem : z + K ∈ Set.Icc (K - u₀) K := by
      rcases abs_le.mp hz with ⟨hz_lo, _⟩
      exact ⟨by linarith, by linarith⟩
    have hg_nn : 0 ≤ g z := by dsimp only [g]; linarith [hleft (z + K) hmem]
    have hgz_le : g z ≤ L * |z| := (abs_le.mp hgz).2
    rw [abs_of_nonpos hz0] at hgz_le
    have hlo : -((α + l * v) * |z|) ≤ pbcG g z α l v := by
      rw [pbcG, abs_of_nonpos hz0]
      nlinarith
    have hhi : pbcG g z α l v ≤ (1 - α - l * v) * L * |z| := by
      rw [pbcG, abs_of_nonpos hz0]
      nlinarith
    have hmax := habs_sandwich ((α + l * v) * |z|) ((1 - α - l * v) * L * |z|)
      (pbcG g z α l v) hlo hhi
    rw [← max_mul_of_nonneg _ _ (abs_nonneg z)] at hmax
    exact hmax
  · have hmem : z + K ∈ Set.Icc K (K + u₀) := by
      rcases abs_le.mp hz with ⟨_, hz_hi⟩
      exact ⟨by linarith, by linarith⟩
    have hg_np : g z ≤ 0 := by dsimp only [g]; linarith [hright (z + K) hmem]
    have hgz_ge : -(L * |z|) ≤ g z := (abs_le.mp hgz).1
    rw [abs_of_nonneg hz0] at hgz_ge
    have hlo : -((1 - α - l * v) * L * |z|) ≤ pbcG g z α l v := by
      rw [pbcG, abs_of_nonneg hz0]
      nlinarith
    have hhi : pbcG g z α l v ≤ (α + l * v) * |z| := by
      rw [pbcG, abs_of_nonneg hz0]
      nlinarith
    have hmax := habs_sandwich ((1 - α - l * v) * L * |z|) ((α + l * v) * |z|)
      (pbcG g z α l v) hlo hhi
    rw [max_comm, ← max_mul_of_nonneg _ _ (abs_nonneg z)] at hmax
    exact hmax

/-- Interval nonemptiness equivalence for the multi-step (`k > 1`) sign-changing deterministic
PBC regime: for `0 < L`, `1 - L^(-k) < L^(-k + 1)` if and only if `L^k < L + 1`. -/
theorem one_sub_zpow_neg_lt_zpow_neg_succ_iff {L : ℝ} {k : ℕ} (hL : 0 < L) :
    1 - L ^ (-(k : ℤ)) < L ^ (-(k : ℤ) + 1) ↔ L ^ k < L + 1 := by
  have hLk_pos : 0 < L ^ k := pow_pos hL k
  have h1 : (1 - L ^ (-(k : ℤ))) * L ^ k = L ^ k - 1 := by
    rw [sub_mul, one_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ hLk_pos.ne']
  have h2 : L ^ (-(k : ℤ) + 1) * L ^ k = L := by
    have hk_eq : (-(k : ℤ) + 1) + (k : ℤ) = 1 := by ring
    rw [← zpow_natCast L k, ← zpow_add₀ hL.ne', hk_eq, zpow_one]
  rw [← mul_lt_mul_iff_left₀ hLk_pos, h1, h2]
  constructor <;> intro h <;> linarith

/-- Sure stabilization under pulsed stochastic PBC for a non-differentiable locally Lipschitz
sign-changing map around `K`, under the unified parameter bound
`l < min (L^(-k) - 1 + α) (L^(-k + 1) - α)`. -/
theorem pbc_signChange_sure_stab_of_bound
    {Ω : Type*} {f : ℝ → ℝ} {K u₀ L : ℝ} {k : ℕ} {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hk : 1 ≤ k) (hf : LocalLipAtZero (fun w ↦ f (w + K) - K) u₀ L)
    (hleft : ∀ x ∈ Set.Icc (K - u₀) K, K ≤ f x)
    (hright : ∀ x ∈ Set.Icc K (K + u₀), f x ≤ K)
    (hl0 : 0 ≤ l) (hl_lt : l < min α (1 - α))
    (hl_bound : l < min (L ^ (-(k : ℤ)) - 1 + α) (L ^ (-(k : ℤ) + 1) - α))
    (hξ : ∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1)
    (hx : IsPbcPointSol f k α l ξ x)
    (hx₀ : ∀ ω, |x 0 ω - K| ≤ u₀ / L ^ k) :
    ∀ ω, Tendsto (fun n ↦ x n ω) atTop (𝓝 K) := by
  let M : ℝ := max (α + l) ((1 - α + l) * L)
  have hM_nn : 0 ≤ M := by
    rcases lt_min_iff.mp hl_lt with ⟨hl_α, _⟩
    exact le_trans (by linarith) (le_max_left _ _)
  have hL_pos : 0 < L := hf.L_pos
  have hLk_pos : 0 < L ^ k := pow_pos hL_pos k
  have hLk1_pos : 0 < L ^ (k - 1) := pow_pos hL_pos (k - 1)
  rcases lt_min_iff.mp hl_bound with ⟨hl_b1, hl_b2⟩
  have hML : M * L ^ (k - 1) < 1 := by
    rw [max_mul_of_nonneg _ _ hLk1_pos.le]
    refine max_lt ?_ ?_
    · have hmul : (α + l) * L ^ (k - 1) < L ^ (-(k : ℤ) + 1) * L ^ (k - 1) :=
        mul_lt_mul_of_pos_right (by linarith) hLk1_pos
      have heq : L ^ (-(k : ℤ) + 1) * L ^ (k - 1) = 1 := by
        have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [← zpow_natCast L (k - 1), hcast, ← zpow_add₀ hL_pos.ne']
        simp
      linarith
    · have hpow_eq : L * L ^ (k - 1) = L ^ k := by
        have hk_eq : 1 + (k - 1) = k := Nat.add_sub_of_le hk
        calc L * L ^ (k - 1) = L ^ 1 * L ^ (k - 1) := by rw [pow_one]
          _ = L ^ (1 + (k - 1)) := (pow_add L 1 (k - 1)).symm
          _ = L ^ k := by rw [hk_eq]
      have hmul : (1 - α + l) * L ^ k < L ^ (-(k : ℤ)) * L ^ k :=
        mul_lt_mul_of_pos_right (by linarith) hLk_pos
      have heq : L ^ (-(k : ℤ)) * L ^ k = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ hLk_pos.ne']
      calc (1 - α + l) * L * L ^ (k - 1) = (1 - α + l) * (L * L ^ (k - 1)) := by ring
        _ = (1 - α + l) * L ^ k := by rw [hpow_eq]
        _ < L ^ (-(k : ℤ)) * L ^ k := hmul
        _ = 1 := heq
  have hG_bd : ∀ z v, |v| ≤ 1 → |z| ≤ u₀ →
      |pbcG (fun w ↦ f (w + K) - K) z α l v| ≤ M * |z| := by
    intro z v hv hz
    have h1 := (pbcG_signChange_abs_le hf hleft hright hl0 hl_lt hv hz).2.2
    have hv_le := (abs_le.mp hv).2
    have hv_ge := (abs_le.mp hv).1
    have hmax_le : max (α + l * v) ((1 - α - l * v) * L) ≤ M :=
      max_le (le_trans (by nlinarith) (le_max_left _ _))
        (le_trans (mul_le_mul_of_nonneg_right (by nlinarith) hL_pos.le) (le_max_right _ _))
    exact h1.trans (mul_le_mul_of_nonneg_right hmax_le (abs_nonneg z))
  have hz₀ : ∀ ω, |x 0 ω - K| ≤ u₀ / L ^ (k - 1) := fun ω ↦ by
    have hpow_le : L ^ (k - 1) ≤ L ^ k := pow_le_pow_right₀ hf.one_le_L (Nat.sub_le k 1)
    exact (hx₀ ω).trans (div_le_div_of_nonneg_left hf.u0_pos.le hLk1_pos hpow_le)
  have hz_tend := pulsedControl_sure_stab_of_bound hk hf hf.u0_pos le_rfl hM_nn hML hξ hG_bd
    (isPbcPointSol_iff_isPulsedControlSol.mp hx) hz₀
  intro ω
  simpa using (hz_tend ω).add_const K

/-- Sure stabilization for a non-differentiable locally Lipschitz sign-changing map around `K`
under the deterministic-control regimes for `k = 1` or `k > 1`. -/
theorem pbc_signChange_sure_stab
    {Ω : Type*} {f : ℝ → ℝ} {K u₀ L : ℝ} {k : ℕ} {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hf : LocalLipAtZero (fun w ↦ f (w + K) - K) u₀ L)
    (hleft : ∀ x ∈ Set.Icc (K - u₀) K, K ≤ f x)
    (hright : ∀ x ∈ Set.Icc K (K + u₀), f x ≤ K)
    (hl0 : 0 ≤ l) (hl_lt : l < min α (1 - α))
    (hcond : (k = 1 ∧ 1 - L⁻¹ < α ∧ l < L⁻¹ - 1 + α) ∨
      (1 < k ∧ 1 < L ^ k ∧ L ^ k < L + 1 ∧
        α ∈ Set.Ioo (1 - L ^ (-(k : ℤ))) (L ^ (-(k : ℤ) + 1)) ∧
        l < min (L ^ (-(k : ℤ)) - 1 + α) (L ^ (-(k : ℤ) + 1) - α)))
    (hξ : ∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1)
    (hx : IsPbcPointSol f k α l ξ x)
    (hx₀ : ∀ ω, |x 0 ω - K| ≤ u₀ / L ^ k) :
    ∀ ω, Tendsto (fun n ↦ x n ω) atTop (𝓝 K) := by
  rcases hcond with ⟨rfl, -, hl1⟩ | ⟨hk, -, -, -, hlb⟩
  · have hl_bd : l < min (L ^ (-(1 : ℤ)) - 1 + α) (L ^ (-(1 : ℤ) + 1) - α) := by
      have hl_1α : l < 1 - α := (lt_min_iff.mp hl_lt).2
      simpa [zpow_neg_one] using lt_min hl1 hl_1α
    exact pbc_signChange_sure_stab_of_bound le_rfl hf hleft hright hl0 hl_lt hl_bd hξ hx hx₀
  · exact pbc_signChange_sure_stab_of_bound (Nat.le_of_lt hk) hf hleft hright hl0 hl_lt hlb hξ
      hx hx₀

/-- Local stochastic stabilization under pulsed stochastic PBC for a non-differentiable locally
Lipschitz sign-changing map around `K` when
`-𝔼[max (ln |α + l ξ₁|) (ln (|1 - α - l ξ₁| L))] > (k - 1) ln L`. -/
theorem pbc_signChange_local_stab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {K u₀ L : ℝ} {k : ℕ} {α l γ : ℝ} {ξ : ℕ → Ω → ℝ}
    (hk : 1 ≤ k) (hf : LocalLipAtZero (fun w ↦ f (w + K) - K) u₀ L)
    (hleft : ∀ x ∈ Set.Icc (K - u₀) K, K ≤ f x)
    (hright : ∀ x ∈ Set.Icc K (K + u₀), f x ≤ K)
    (hl0 : 0 ≤ l) (hl_lt : l < min α (1 - α))
    (hξ : IsBoundedIID μ ξ)
    (hlog : -(∫ ω, max (Real.log |α + l * ξ 1 ω|)
        (Real.log (|1 - α - l * ξ 1 ω| * L)) ∂μ) > ((k : ℝ) - 1) * Real.log L)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ x, IsPbcPointSol f k α l ξ x → (∀ ω, |x 0 ω - K| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ x n ω) atTop (𝓝 K) := by
  let φ : ℝ → ℝ := fun v ↦ max (α + l * v) ((1 - α - l * v) * L)
  let lo : ℝ := min (α - l) ((1 - α - l) * L)
  let M : ℝ := max (α + l) ((1 - α + l) * L)
  rcases lt_min_iff.mp hl_lt with ⟨hl_α, hl_1α⟩
  have hlo_pos : 0 < lo := lt_min (by linarith) (mul_pos (by linarith) hf.L_pos)
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    exact (continuous_const.add (continuous_const.mul continuous_id)).max
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const)
  have hφ_bds : ∀ v, |v| ≤ 1 → lo ≤ φ v ∧ φ v ≤ M := fun v hv ↦ by
    rcases abs_le.mp hv with ⟨hv1, hv2⟩
    have hlv_lo : -l ≤ l * v := by nlinarith
    have hlv_hi : l * v ≤ l := by nlinarith
    refine ⟨?_, ?_⟩
    · exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_left _ _))
    · exact max_le (le_trans (by linarith) (le_max_left _ _))
        (le_trans (mul_le_mul_of_nonneg_right (by linarith) hf.L_pos.le) (le_max_right _ _))
  have hφ_nn_bds : ∀ v, |v| ≤ 1 → 0 ≤ φ v ∧ φ v ≤ M := fun v hv ↦
    ⟨hlo_pos.le.trans (hφ_bds v hv).1, (hφ_bds v hv).2⟩
  have hG_bd : ∀ z v, |v| ≤ 1 → |z| ≤ u₀ →
      |pbcG (fun w ↦ f (w + K) - K) z α l v| ≤ φ v * |z| := fun z v hv hz ↦
    (pbcG_signChange_abs_le hf hleft hright hl0 hl_lt hv hz).2.2
  have hφ_pos_ae : ∀ᵐ ω ∂μ, 0 < φ (ξ 1 ω) :=
    Eventually.of_forall fun ω ↦ lt_of_lt_of_le hlo_pos (hφ_bds _ (hξ.abs_le_one le_rfl ω)).1
  have hφ_int : Integrable (fun ω ↦ Real.log (φ (ξ 1 ω))) μ :=
    integrable_log_comp_of_bounded (hξ.measurable le_rfl) (fun ω ↦ hξ.abs_le_one le_rfl ω)
      hφ_cont.measurable hlo_pos hφ_bds
  have hlog_eq : (fun ω ↦ Real.log (φ (ξ 1 ω))) = fun ω ↦
      max (Real.log |α + l * ξ 1 ω|) (Real.log (|1 - α - l * ξ 1 ω| * L)) := by
    funext ω
    rcases abs_le.mp (hξ.abs_le_one le_rfl ω) with ⟨hv1, hv2⟩
    have hlv_lo : -l ≤ l * ξ 1 ω := by nlinarith
    have hlv_hi : l * ξ 1 ω ≤ l := by nlinarith
    have h1 : 0 < α + l * ξ 1 ω := by linarith
    have h2 : 0 < 1 - α - l * ξ 1 ω := by linarith
    have h2L : 0 < (1 - α - l * ξ 1 ω) * L := mul_pos h2 hf.L_pos
    rw [abs_of_pos h1, abs_of_pos h2]
    dsimp only [φ]
    rcases le_total (α + l * ξ 1 ω) ((1 - α - l * ξ 1 ω) * L) with hle | hle
    · rw [max_eq_right hle, max_eq_right (Real.log_le_log h1 hle)]
    · rw [max_eq_left hle, max_eq_left (Real.log_le_log h2L hle)]
  have hlog' : -(∫ ω, Real.log (φ (ξ 1 ω)) ∂μ) > ((k : ℝ) - 1) * Real.log L := by
    simpa [hlog_eq] using hlog
  obtain ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, hstab⟩ :=
    pulsedControl_local_stab_of_nonneg_modulus hk hf hξ hf.u0_pos le_rfl φ
      hφ_cont.measurable hφ_nn_bds hG_bd hφ_pos_ae hφ_int hlog' hγ
  refine ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, fun x hx hx₀ ω hω ↦ ?_⟩
  have htend := hstab (fun n ω ↦ x n ω - K) (isPbcPointSol_iff_isPulsedControlSol.mp hx)
    hx₀ ω hω
  simpa using htend.add_const K

/-! ### 4. Pulsed Stochastic PBC for a `d`-Cycle -/

/-- Predicate stating that `x` solves the pulsed stochastic PBC recurrence for a `d`-cycle,
applying `(1 - α - l ξ_{n+1}) f(x_n) + (α + l ξ_{n+1}) x_{n + 1 - m * d}` when
`(m * d) ∣ (n + 1)` and `f (x n ω)` otherwise. -/
def IsPbcCycleSol {Ω : Type*} (f : ℝ → ℝ) (m d : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (x : ℕ → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (ω : Ω),
    x (n + 1) ω =
      if (m * d) ∣ (n + 1) then
        (1 - α - l * ξ (n + 1) ω) * f (x n ω) +
          (α + l * ξ (n + 1) ω) * x (n + 1 - m * d) ω
      else f (x n ω)

theorem isPbcCycleSol_def {Ω : Type*} {f : ℝ → ℝ} {m d : ℕ} {α l : ℝ} {ξ x : ℕ → Ω → ℝ} :
    IsPbcCycleSol f m d α l ξ x ↔
      ∀ (n : ℕ) (ω : Ω),
        x (n + 1) ω =
          if (m * d) ∣ (n + 1) then
            (1 - α - l * ξ (n + 1) ω) * f (x n ω) +
              (α + l * ξ (n + 1) ω) * x (n + 1 - m * d) ω
          else f (x n ω) :=
  Iff.rfl

/-- Canonical recursive solution to the pulsed stochastic PBC `d`-cycle recurrence with initial
condition `x₀`. -/
@[expose] def pbcCycleSol {Ω : Type*} (f : ℝ → ℝ) (m d : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (x₀ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, ω => x₀ ω
  | n + 1, ω =>
    if h : (m * d) ∣ (n + 1) then
      (1 - α - l * ξ (n + 1) ω) * f (pbcCycleSol f m d α l ξ x₀ n ω) +
        (α + l * ξ (n + 1) ω) * pbcCycleSol f m d α l ξ x₀ (n + 1 - m * d) ω
    else f (pbcCycleSol f m d α l ξ x₀ n ω)
termination_by n _ => n
decreasing_by
  · exact Nat.lt_succ_self n
  · have hpos : 0 < m * d := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_dvd_iff] at h
      exact Nat.succ_ne_zero n h
    omega
  · exact Nat.lt_succ_self n

@[simp]
theorem pbcCycleSol_zero {Ω : Type*} (f : ℝ → ℝ) (m d : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (x₀ : Ω → ℝ) (ω : Ω) :
    pbcCycleSol f m d α l ξ x₀ 0 ω = x₀ ω := by
  rw [pbcCycleSol]

@[simp]
theorem pbcCycleSol_succ {Ω : Type*} (f : ℝ → ℝ) (m d : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (x₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    pbcCycleSol f m d α l ξ x₀ (n + 1) ω =
      if (m * d) ∣ (n + 1) then
        (1 - α - l * ξ (n + 1) ω) * f (pbcCycleSol f m d α l ξ x₀ n ω) +
          (α + l * ξ (n + 1) ω) * pbcCycleSol f m d α l ξ x₀ (n + 1 - m * d) ω
      else f (pbcCycleSol f m d α l ξ x₀ n ω) := by
  conv_lhs => rw [pbcCycleSol]
  simp only [dite_eq_ite]

/-- `pbcCycleSol` satisfies `IsPbcCycleSol`. -/
theorem isPbcCycleSol_pbcCycleSol {Ω : Type*} (f : ℝ → ℝ) (m d : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (x₀ : Ω → ℝ) :
    IsPbcCycleSol f m d α l ξ (pbcCycleSol f m d α l ξ x₀) :=
  fun n ω ↦ pbcCycleSol_succ f m d α l ξ x₀ n ω

theorem IsPbcCycleSol.step_dvd {Ω : Type*} {f : ℝ → ℝ} {m d : ℕ} {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsPbcCycleSol f m d α l ξ x) {n : ℕ} (hdvd : (m * d) ∣ n + 1) (ω : Ω) :
    x (n + 1) ω =
      (1 - α - l * ξ (n + 1) ω) * f (x n ω) + (α + l * ξ (n + 1) ω) * x (n + 1 - m * d) ω := by
  simpa [hdvd] using hx n ω

theorem IsPbcCycleSol.step_not_dvd {Ω : Type*} {f : ℝ → ℝ} {m d : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsPbcCycleSol f m d α l ξ x) {n : ℕ}
    (hndvd : ¬ (m * d) ∣ n + 1) (ω : Ω) :
    x (n + 1) ω = f (x n ω) := by
  simpa [hndvd] using hx n ω

/-- Any solution of `IsPbcCycleSol` agrees with `pbcCycleSol` started from `x 0`. -/
theorem IsPbcCycleSol.eq_pbcCycleSol {Ω : Type*} {f : ℝ → ℝ} {m d : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsPbcCycleSol f m d α l ξ x) :
    x = pbcCycleSol f m d α l ξ (x 0) := by
  funext n ω
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [hx n ω, pbcCycleSol_succ]
      split_ifs with hdvd
      · have hpos : 0 < m * d := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, zero_dvd_iff] at hdvd
          exact Nat.succ_ne_zero n hdvd
        rw [ih n (Nat.lt_succ_self n), ih (n + 1 - m * d) (by omega)]
      · rw [ih n (Nat.lt_succ_self n)]

/-- Between consecutive control pulses, a solution `x` to `IsPbcCycleSol` evolves by unforced
iteration of `f`. -/
theorem IsPbcCycleSol.block_eq_iterate {Ω : Type*} {f : ℝ → ℝ} {m d : ℕ} {α l : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsPbcCycleSol f m d α l ξ x) (s : ℕ) (ω : Ω) :
    ∀ {j : ℕ}, j < m * d → x (s * (m * d) + j) ω = f^[j] (x (s * (m * d)) ω)
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := hx.block_eq_iterate s ω (by omega : j < m * d)
    rw [← Nat.add_assoc, hx.step_not_dvd (not_dvd_mul_add_succ_pbc hj) ω, ih,
      Function.iterate_succ_apply']

/-- Sampling a `d`-cycle PBC solution at multiples of `m * d` yields a `k = 1` point-equilibrium
PBC solution for the iterate `f^[m * d]`. -/
theorem IsPbcCycleSol.isPbcPointSol_block {Ω : Type*} {f : ℝ → ℝ} {m d : ℕ}
    (hm : 1 ≤ m) (hd : 0 < d) {α l : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsPbcCycleSol f m d α l ξ x) :
    IsPbcPointSol (f^[m * d]) 1 α l (fun s ω ↦ ξ (s * (m * d)) ω)
      (fun s ω ↦ x (s * (m * d)) ω) := by
  have hk : 1 ≤ m * d := Nat.mul_pos hm hd
  rw [isPbcPointSol_def]
  intro s ω
  simp only [Nat.one_dvd, ↓reduceIte]
  have hend : s * (m * d) + (m * d - 1) + 1 = (s + 1) * (m * d) := by
    have : (s + 1) * (m * d) = s * (m * d) + m * d := Nat.succ_mul s (m * d)
    omega
  have hdvd : (m * d) ∣ s * (m * d) + (m * d - 1) + 1 := by
    rw [hend]; exact dvd_mul_left (m * d) (s + 1)
  have hstep := hx.step_dvd hdvd ω
  rw [hend] at hstep
  have hsub : (s + 1) * (m * d) - m * d = s * (m * d) := by
    rw [Nat.succ_mul, Nat.add_sub_cancel]
  have hiter : f (x (s * (m * d) + (m * d - 1)) ω) = (f^[m * d]) (x (s * (m * d)) ω) := by
    rw [hx.block_eq_iterate s ω (by omega : m * d - 1 < m * d)]
    have h1 : f (f^[m * d - 1] (x (s * (m * d)) ω)) =
        f^[m * d - 1 + 1] (x (s * (m * d)) ω) :=
      (Function.iterate_succ_apply' f (m * d - 1) (x (s * (m * d)) ω)).symm
    rw [h1, Nat.sub_add_cancel hk]
  rw [hstep, hsub, hiter]

/-- Local stochastic stabilization of all `d` phases of a `d`-cycle under pulsed stochastic PBC
applied every `m * d` steps when `f` satisfies `CycleLinearExp` and
`-𝔼[ln |(1 - α) A(d)^m + α + (1 - A(d)^m) l ξ₁|] > 0`. -/
theorem pbc_cycle_linear_local_stab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {m d : ℕ} (hm : 1 ≤ m) (hd : 0 < d)
    {K : Fin d → ℝ} {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    {α l γ : ℝ} {ξ : ℕ → Ω → ℝ}
    (hf : CycleLinearExp f hd K u₀ A φ ψ)
    (hξ : IsBoundedIID μ ξ)
    (hnonzero : ∀ᵐ ω ∂μ,
      (1 - α) * (cycleDerivProd A) ^ m + α + (1 - (cycleDerivProd A) ^ m) * l * ξ 1 ω ≠ 0)
    (hint : Integrable (fun ω ↦
      Real.log |(1 - α) * (cycleDerivProd A) ^ m + α +
        (1 - (cycleDerivProd A) ^ m) * l * ξ 1 ω|) μ)
    (hlog : -(∫ ω, Real.log |(1 - α) * (cycleDerivProd A) ^ m + α +
      (1 - (cycleDerivProd A) ^ m) * l * ξ 1 ω| ∂μ) > 0)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ x, IsPbcCycleSol f m d α l ξ x →
        (∀ ω, |x 0 ω - K ⟨0, hd⟩| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, ∀ j < d, Tendsto (fun n ↦ x (n * d + j) ω) atTop (𝓝 (cyclePt hd K j)) := by
  have hmd : 1 ≤ m * d := Nat.mul_pos hm hd
  obtain ⟨φm, ψm, hfm⟩ := iter_mul_linearExp_of_cycleLinearExp hf m
  let ξbar : ℕ → Ω → ℝ := fun s ω ↦ ξ (s * (m * d)) ω
  have hξbar : IsBoundedIID μ ξbar := hξ.subseq_mul hmd
  have hid : IdentDistrib (ξbar 1) (ξ 1) μ μ := by
    simpa [ξbar] using hξ.identDistrib hmd
  let Am : ℝ := (cycleDerivProd A) ^ m
  let F : ℝ → ℝ := fun v ↦ (1 - α) * Am + α + (1 - Am) * l * v
  have hF_cont : Continuous F := by
    dsimp only [F]; exact continuous_const.add (continuous_const.mul continuous_id)
  have hnonzero_bar : ∀ᵐ ω ∂μ, F (ξbar 1 ω) ≠ 0 := by
    rw [ae_iff] at hnonzero ⊢
    have hset : ∀ (g : Ω → ℝ), {ω | ¬ F (g ω) ≠ 0} = g ⁻¹' {v | F v = 0} := by
      intro g; ext ω; simp
    have hm_set : MeasurableSet ({v : ℝ | F v = 0}) :=
      isClosed_eq hF_cont continuous_const |>.measurableSet
    rw [hset (ξbar 1), ← Measure.map_apply (hξbar.measurable le_rfl) hm_set,
      hid.map_eq, Measure.map_apply (hξ.measurable le_rfl) hm_set, ← hset (ξ 1)]
    exact hnonzero
  have hlogF_meas : Measurable (fun v : ℝ ↦ Real.log |F v|) :=
    Real.measurable_log.comp (continuous_abs.comp hF_cont).measurable
  have hid_log : IdentDistrib (fun ω ↦ Real.log |F (ξbar 1 ω)|)
      (fun ω ↦ Real.log |F (ξ 1 ω)|) μ μ :=
    hid.comp hlogF_meas
  have hint_bar : Integrable (fun ω ↦ Real.log |F (ξbar 1 ω)|) μ :=
    hid_log.integrable_iff.mpr hint
  have hlog_bar : -(∫ ω, Real.log |F (ξbar 1 ω)| ∂μ) > (((1 : ℕ) : ℝ) - 1) * Real.log |Am| := by
    rw [hid_log.integral_eq]
    simpa [F, Am] using hlog
  obtain ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, hstab⟩ :=
    pbc_point_linear_local_stab le_rfl hfm hξbar hnonzero_bar hint_bar hlog_bar hγ
  obtain ⟨u₁, ⟨hu₁_pos, -⟩, hLip⟩ := hf.exists_cycleLocalLip zero_lt_one
  let C : ℝ := cycleLipConst (fun i ↦ |A i| + 1)
  have hC_ge : 1 ≤ C := one_le_cycleLipConst _
  have hC_pos : 0 < C := cycleLipConst_pos _
  refine ⟨δ₀, hδ₀, Ω_γ, hΩ_meas, hΩ_prob, fun x hx hx₀ ω hω j hj ↦ ?_⟩
  have hblock_tend : Tendsto (fun s ↦ x (s * (m * d)) ω) atTop (𝓝 (K ⟨0, hd⟩)) :=
    hstab (fun s ω' ↦ x (s * (m * d)) ω') (hx.isPbcPointSol_block hm hd)
      (fun ω' ↦ by simpa using hx₀ ω') ω hω
  have hrad_pos : 0 < u₁ / C ^ m := div_pos hu₁_pos (pow_pos hC_pos m)
  have hev_rad : ∀ᶠ s in atTop, |x (s * (m * d)) ω - K ⟨0, hd⟩| ≤ u₁ / C ^ m :=
    (hblock_tend.eventually (Metric.closedBall_mem_nhds (K ⟨0, hd⟩) hrad_pos)).mono
      fun s hs ↦ by simpa [Real.dist_eq] using hs
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hev_rad
  have hcomp_tend : Tendsto (fun n : ℕ ↦ C ^ m * |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩|) atTop
      (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ n / m) atTop atTop :=
      Nat.tendsto_div_const_atTop (by omega)
    have hsub := ((hblock_tend.comp hdiv).sub_const (K ⟨0, hd⟩)).abs.const_mul (C ^ m)
    simpa [sub_self, abs_zero, mul_zero] using hsub
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hcomp_tend
  filter_upwards [eventually_ge_atTop (S₀ * m)] with n hn
  have hs_ge : S₀ ≤ n / m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hn
  have hq_lt : n % m < m := Nat.mod_lt n (by omega)
  have hn_eq : (n / m) * m + n % m = n := by rw [mul_comm]; exact Nat.div_add_mod n m
  have hind_eq : n * d + j = (n / m) * (m * d) + ((n % m) * d + j) := by
    calc n * d + j = ((n / m) * m + n % m) * d + j := by rw [hn_eq]
      _ = (n / m) * (m * d) + ((n % m) * d + j) := by ring
  have hrem_lt : (n % m) * d + j < m * d := by
    have h1 : (n % m) * d + d ≤ m * d := by
      have : n % m + 1 ≤ m := hq_lt
      calc (n % m) * d + d = (n % m + 1) * d := by ring
        _ ≤ m * d := Nat.mul_le_mul_right d this
    omega
  rw [Real.norm_eq_abs, hind_eq, hx.block_eq_iterate (n / m) ω hrem_lt, add_comm ((n % m) * d) j,
    Function.iterate_add_apply]
  have hy_rad : |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩| ≤ u₁ / C ^ m := hS₀ (n / m) hs_ge
  have hy_q : |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩| ≤ u₁ / C ^ (n % m) :=
    hy_rad.trans (div_le_div_of_nonneg_left hu₁_pos.le (pow_pos hC_pos _)
      (pow_le_pow_right₀ hC_ge hq_lt.le))
  have hmul_lip := iter_mul_lip_of_cycleLocalLip hLip ⟨0, hd⟩ (n % m) hy_q
  have hqd_rad : |f^[(n % m) * d] (x ((n / m) * (m * d)) ω) - K ⟨0, hd⟩| ≤ u₁ / C := by
    calc |f^[(n % m) * d] (x ((n / m) * (m * d)) ω) - K ⟨0, hd⟩|
        ≤ C ^ (n % m) * |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩| := hmul_lip
      _ ≤ C ^ (n % m) * (u₁ / C ^ m) :=
          mul_le_mul_of_nonneg_left hy_rad (pow_nonneg hC_pos.le _)
      _ ≤ u₁ / C := by
          have hq1 : C ^ (n % m) * C ≤ C ^ m := by
            rw [← pow_succ]
            exact pow_le_pow_right₀ hC_ge hq_lt
          rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hC_pos m) hC_pos]
          nlinarith [hu₁_pos]
  have hstep := (iter_step_lip_of_cycleLocalLip hLip ⟨0, hd⟩ hqd_rad hj.le).1
  simp only [zero_add] at hstep
  have hP_le : (∏ s ∈ Finset.range j,
      max 1 ((fun i ↦ |A i| + 1) ⟨(0 + s) % d, Nat.mod_lt _ hd⟩)) ≤ C :=
    prod_range_le_cycleLipConst hd (fun i ↦ |A i| + 1) ⟨0, hd⟩ hj.le
  simp only [zero_add] at hP_le
  calc |f^[j] (f^[(n % m) * d] (x ((n / m) * (m * d)) ω)) - cyclePt hd K j|
      ≤ (∏ s ∈ Finset.range j,
          max 1 ((fun i ↦ |A i| + 1) ⟨s % d, Nat.mod_lt s hd⟩)) *
          |f^[(n % m) * d] (x ((n / m) * (m * d)) ω) - K ⟨0, hd⟩| := hstep
    _ ≤ C * |f^[(n % m) * d] (x ((n / m) * (m * d)) ω) - K ⟨0, hd⟩| :=
        mul_le_mul_of_nonneg_right hP_le (abs_nonneg _)
    _ ≤ C * (C ^ (n % m) * |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩|) :=
        mul_le_mul_of_nonneg_left hmul_lip hC_pos.le
    _ = C ^ (n % m + 1) * |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩| := by rw [pow_succ']; ring
    _ ≤ C ^ m * |x ((n / m) * (m * d)) ω - K ⟨0, hd⟩| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC_ge hq_lt) (abs_nonneg _)

end Papers.«arxiv_2012_11086»
