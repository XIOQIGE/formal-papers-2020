module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Dasso, Ana Funes, Daniel Riesco,
   Germán Montejano, "Computing Power, Key Length and Cryptanalysis. An Unending Battle?",
   arXiv:2011.00985, https://arxiv.org/abs/2011.00985. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_00985.GNFSComplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moore's Law, GNFS Effort Scaling, and Combined Key-Lifetime Estimation

Formalizes the mathematical estimation models in Sections 1, 4, 5, and 6 of
Aristides Dasso, Ana Funes, Daniel Riesco, and Germán Montejano,
"Computing Power, Key Length and Cryptanalysis. An Unending Battle?" (`arXiv:2011.00985`).

## Main definitions

* `Papers.arxiv_2011_00985.mooreTime`:
  factoring time under Moore's law `T(t) = T₀ * 2^(-(t / P))` with doubling period `P`
  (Section 4.2, Table 4).
* `Papers.arxiv_2011_00985.impliedDoublingPeriod`:
  empirical doubling period `P = Δt / log₂(T₀ / T₁)` inferred from two factoring records
  (Section 4.2).
* `Papers.arxiv_2011_00985.effortRatio`, `estimatedFactorTime`, `combinedFactorTime`:
  GNFS relative hardness `L[n₁] / L[n₀]`, static scaled time `T₀ * L[n₁] / L[n₀]`, and
  combined Moore–GNFS key-lifetime estimate (Sections 4.3, 5, 6).

## Main results

* `mooreTime_add_period`, `mooreTime_add`, `mooreTime_strictAnti`, `mooreTime_eq_iff_period_eq`:
  exact algebraic, monotonicity, and doubling-period inversion laws for Moore's law.
* `combinedFactorTime_ge_iff`: exact security-threshold criterion for a key modulus `n₁` to
  resist attack over time horizon `Δt`.
* `tendsto_combinedFactorTime_zero`, `exists_time_combinedFactorTime_lt`:
  every fixed key length is eventually broken under ongoing exponential growth of computing power.
* `exists_bitLength_combinedFactorTime_ge`, `tendsto_combinedFactorTime_cubic_bitLength`:
  any desired finite time horizon can be secured by sufficiently large bit length, and cubic
  key-length growth `b(Δt) = C * Δt³` outpaces Moore's law asymptotically.
* `polyTime_breakthrough_forces_exponential_bitLength`:
  by contrast, a polynomial-time factoring breakthrough forces exponential key-length growth
  under Moore's law (Section 6).
-/

public section

namespace Papers.arxiv_2011_00985

open Filter
open scoped Topology

/-! ### Section 4.2: Moore's Law Exponential Factoring-Time Model -/

/-- Estimated factoring time `T(t) = T₀ * 2^(-(t / P))` after elapsed time `t` when computing
power doubles every `P` time units (Section 4.2). -/
@[expose] noncomputable def mooreTime (T₀ P t : ℝ) : ℝ :=
  T₀ * (2 : ℝ) ^ (-(t / P))

/-- Empirical doubling period `P = Δt / log₂(T₀ / T₁)` inferred from a baseline factoring time
`T₀` falling to `T₁` after elapsed time `Δt` (Section 4.2). -/
@[expose] noncomputable def impliedDoublingPeriod (T₀ T₁ Δt : ℝ) : ℝ :=
  Δt / Real.logb 2 (T₀ / T₁)

/-- `mooreTime` is strictly positive whenever the baseline time `T₀` is positive. -/
theorem mooreTime_pos {T₀ : ℝ} (hT₀ : 0 < T₀) (P t : ℝ) : 0 < mooreTime T₀ P t := by
  unfold mooreTime
  positivity

/-- At `t = 0`, `mooreTime` returns the baseline factoring time `T₀`. -/
@[simp] theorem mooreTime_zero (T₀ P : ℝ) : mooreTime T₀ P 0 = T₀ := by
  simp [mooreTime]

/-- Division form of Moore's law: `mooreTime T₀ P t = T₀ / 2^(t / P)`. -/
theorem mooreTime_eq_div_two_rpow (T₀ P t : ℝ) :
    mooreTime T₀ P t = T₀ / (2 : ℝ) ^ (t / P) := by
  unfold mooreTime
  rw [Real.rpow_neg (by norm_num)]
  ring

/-- Time required for Moore's law decay to reduce `T₀ > 0` down to `1`:
`mooreTime T₀ P (P * log₂ T₀) = 1`. -/
theorem mooreTime_logb_eq_one {T₀ P : ℝ} (hT₀ : 0 < T₀) (hP : P ≠ 0) :
    mooreTime T₀ P (P * Real.logb 2 T₀) = 1 := by
  rw [mooreTime_eq_div_two_rpow, mul_div_cancel_left₀ _ hP,
    Real.rpow_logb (by norm_num) (by norm_num) hT₀, div_self hT₀.ne']

/-- Natural-logarithm expression for the empirical doubling period:
`impliedDoublingPeriod T₀ T₁ Δt = Δt * ln 2 / ln (T₀ / T₁)`. -/
theorem impliedDoublingPeriod_eq_mul_log_div (T₀ T₁ Δt : ℝ) :
    impliedDoublingPeriod T₀ T₁ Δt = Δt * Real.log 2 / Real.log (T₀ / T₁) := by
  unfold impliedDoublingPeriod
  rw [Real.logb, div_div_eq_mul_div]

/-- Advancing by one doubling period `P > 0` halves the factoring time. -/
theorem mooreTime_add_period (T₀ : ℝ) {P : ℝ} (hP : P ≠ 0) (t : ℝ) :
    mooreTime T₀ P (t + P) = mooreTime T₀ P t / 2 := by
  unfold mooreTime
  have hdiv : -((t + P) / P) = -(t / P) + (-1) := by
    field_simp
    ring
  rw [hdiv, Real.rpow_add (show (0 : ℝ) < 2 by norm_num), Real.rpow_neg_one]
  ring

/-- Semigroup composition law: advancing by `t₁` and then `t₂` equals advancing by `t₁ + t₂`. -/
theorem mooreTime_add (T₀ P t₁ t₂ : ℝ) :
    mooreTime (mooreTime T₀ P t₁) P t₂ = mooreTime T₀ P (t₁ + t₂) := by
  unfold mooreTime
  rw [mul_assoc, ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
  congr 2
  ring

/-- Stepping `k` doubling periods reduces factoring time by a factor of `2^k`. -/
theorem mooreTime_nat_mul_period (T₀ : ℝ) {P : ℝ} (hP : P ≠ 0) (k : ℕ) :
    mooreTime T₀ P (P * k) = T₀ / (2 : ℝ) ^ k := by
  unfold mooreTime
  have hdiv : -(P * (k : ℝ) / P) = -(k : ℝ) := by field_simp
  rw [hdiv, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv]

/-- `mooreTime` is strictly decreasing in elapsed time `t` when `T₀ > 0` and `P > 0`. -/
theorem mooreTime_strictAnti {T₀ P t₁ t₂ : ℝ} (hT₀ : 0 < T₀) (hP : 0 < P) (h12 : t₁ < t₂) :
    mooreTime T₀ P t₂ < mooreTime T₀ P t₁ := by
  unfold mooreTime
  apply mul_lt_mul_of_pos_left _ hT₀
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  exact neg_lt_neg (div_lt_div_of_pos_right h12 hP)

/-- Under Moore's law with `P > 0`, factoring time tends to `0` as `t → ∞`. -/
theorem mooreTime_tendsto_zero (T₀ : ℝ) {P : ℝ} (hP : 0 < P) :
    Tendsto (fun t : ℝ ↦ mooreTime T₀ P t) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hneg : -(Real.log 2 / P) < 0 := neg_lt_zero.mpr (div_pos hlog2 hP)
  have hlin : Tendsto (fun t : ℝ ↦ (-(Real.log 2 / P)) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg hneg tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ T₀ * Real.exp ((-(Real.log 2 / P)) * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul T₀
  refine hexp.congr fun t ↦ ?_
  unfold mooreTime
  rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
  congr 2
  ring

/-- **Exact doubling-period inversion (Section 4.2)**:
for `0 < T₁ < T₀`, `0 < P`, and `0 < Δt`, the Moore's law equation `T₀ * 2^(-(Δt / P)) = T₁`
holds if and only if `P = Δt / log₂(T₀ / T₁)`. -/
theorem mooreTime_eq_iff_period_eq {T₀ T₁ P Δt : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₀)
    (hP : 0 < P) (hΔt : 0 < Δt) :
    mooreTime T₀ P Δt = T₁ ↔ P = impliedDoublingPeriod T₀ T₁ Δt := by
  have hT₀ : 0 < T₀ := lt_trans hT₁ hT
  have hratio : 1 < T₀ / T₁ := (one_lt_div hT₁).mpr hT
  have hlogb_pos : 0 < Real.logb 2 (T₀ / T₁) := Real.logb_pos (by norm_num) hratio
  unfold mooreTime impliedDoublingPeriod
  constructor
  · intro h
    have hpow : (2 : ℝ) ^ (Δt / P) = T₀ / T₁ := by
      have h1 : (2 : ℝ) ^ (-(Δt / P)) = T₁ / T₀ := (eq_div_iff hT₀.ne').mpr (by linarith)
      rw [Real.rpow_neg (by norm_num)] at h1
      have h2 := congrArg Inv.inv h1
      simpa only [inv_inv, inv_div] using h2
    have hlogb : Δt / P = Real.logb 2 (T₀ / T₁) := by
      rw [← hpow, Real.logb_rpow (by norm_num) (by norm_num)]
    exact (eq_div_iff hlogb_pos.ne').mpr (by rw [← hlogb]; field_simp)
  · intro h
    have hdiv : Δt / P = Real.logb 2 (T₀ / T₁) := by
      rw [h]
      field_simp [hΔt.ne', hlogb_pos.ne']
    rw [hdiv, Real.rpow_neg (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (div_pos hT₀ hT₁)]
    field_simp

/-! ### Sections 4.3, 5 & 6: GNFS Effort Ratio and Combined Key-Lifetime Model -/

/-- Relative GNFS factoring hardness `L[n₁] / L[n₀]` ("Times harder" in Table 5). -/
@[expose] noncomputable def effortRatio (n₀ n₁ : ℝ) : ℝ :=
  gnfsEffort n₁ / gnfsEffort n₀

/-- Static factoring time estimate `T₀ * (L[n₁] / L[n₀])` obtained by scaling a baseline factoring
time `T₀` for modulus `n₀` to modulus `n₁` (Section 4.3, Tables 6 & 8). -/
@[expose] noncomputable def estimatedFactorTime (T₀ n₀ n₁ : ℝ) : ℝ :=
  T₀ * effortRatio n₀ n₁

/-- Combined Moore's law and GNFS key-lifetime estimate: expected time to factor modulus `n₁`
after elapsed time `Δt` when computing power doubles every `P` time units, calibrated from a
baseline factoring time `T₀` for modulus `n₀` (Abstract & Sections 1, 4, 6). -/
@[expose] noncomputable def combinedFactorTime (T₀ n₀ n₁ P Δt : ℝ) : ℝ :=
  mooreTime (estimatedFactorTime T₀ n₀ n₁) P Δt

/-- Relative GNFS effort ratio is strictly positive. -/
theorem effortRatio_pos (n₀ n₁ : ℝ) : 0 < effortRatio n₀ n₁ :=
  div_pos (gnfsEffort_pos n₁) (gnfsEffort_pos n₀)

/-- Relative GNFS effort ratio of a modulus to itself equals `1`. -/
@[simp] theorem effortRatio_self (n₀ : ℝ) : effortRatio n₀ n₀ = 1 :=
  div_self (gnfsEffort_pos n₀).ne'

/-- Relative GNFS effort ratios compose multiplicatively across three moduli. -/
theorem effortRatio_mul (n₀ n₁ n₂ : ℝ) :
    effortRatio n₀ n₁ * effortRatio n₁ n₂ = effortRatio n₀ n₂ := by
  unfold effortRatio
  field_simp [(gnfsEffort_pos n₁).ne']

/-- Relative GNFS effort ratio is strictly increasing in the target modulus `n₁ > e`. -/
theorem effortRatio_strictMono (n₀ : ℝ) {n₁ n₂ : ℝ} (hn₁ : Real.exp 1 < n₁) (h12 : n₁ < n₂) :
    effortRatio n₀ n₁ < effortRatio n₀ n₂ := by
  unfold effortRatio
  exact div_lt_div_of_pos_right (gnfsEffort_strictMono hn₁ h12) (gnfsEffort_pos n₀)

/-- Lower-bound equivalence for `effortRatio`: `x < L[n₁] / L[n₀] ↔ x * L[n₀] < L[n₁]`. -/
theorem lt_effortRatio_iff {x n₀ n₁ : ℝ} :
    x < effortRatio n₀ n₁ ↔ x * gnfsEffort n₀ < gnfsEffort n₁ := by
  unfold effortRatio
  exact lt_div_iff₀ (gnfsEffort_pos n₀)

/-- Upper-bound equivalence for `effortRatio`: `L[n₁] / L[n₀] < x ↔ L[n₁] < x * L[n₀]`. -/
theorem effortRatio_lt_iff {x n₀ n₁ : ℝ} :
    effortRatio n₀ n₁ < x ↔ gnfsEffort n₁ < x * gnfsEffort n₀ := by
  unfold effortRatio
  exact div_lt_iff₀ (gnfsEffort_pos n₀)

/-- Static estimated factoring time is strictly positive when `T₀ > 0`. -/
theorem estimatedFactorTime_pos {T₀ : ℝ} (hT₀ : 0 < T₀) (n₀ n₁ : ℝ) :
    0 < estimatedFactorTime T₀ n₀ n₁ :=
  mul_pos hT₀ (effortRatio_pos n₀ n₁)

/-- With unit baseline time `T₀ = 1`, `estimatedFactorTime` equals the effort ratio. -/
@[simp] theorem estimatedFactorTime_one (n₀ n₁ : ℝ) :
    estimatedFactorTime 1 n₀ n₁ = effortRatio n₀ n₁ := by
  simp [estimatedFactorTime]

/-- Scaling the baseline factoring time scales `estimatedFactorTime` linearly. -/
theorem estimatedFactorTime_scale (c T₀ n₀ n₁ : ℝ) :
    estimatedFactorTime (c * T₀) n₀ n₁ = c * estimatedFactorTime T₀ n₀ n₁ := by
  unfold estimatedFactorTime
  ring

/-- Combined Moore–GNFS factoring time is strictly positive when `T₀ > 0`. -/
theorem combinedFactorTime_pos {T₀ : ℝ} (hT₀ : 0 < T₀) (n₀ n₁ P Δt : ℝ) :
    0 < combinedFactorTime T₀ n₀ n₁ P Δt :=
  mooreTime_pos (estimatedFactorTime_pos hT₀ n₀ n₁) P Δt

/-- At `Δt = 0`, `combinedFactorTime` reduces to the static `estimatedFactorTime`. -/
@[simp] theorem combinedFactorTime_zero (T₀ n₀ n₁ P : ℝ) :
    combinedFactorTime T₀ n₀ n₁ P 0 = estimatedFactorTime T₀ n₀ n₁ :=
  mooreTime_zero _ _

/-- `combinedFactorTime` is strictly increasing in the key modulus `n₁ > e`. -/
theorem combinedFactorTime_strictMono_modulus {T₀ : ℝ} (hT₀ : 0 < T₀) (n₀ P Δt : ℝ)
    {n₁ n₂ : ℝ} (hn₁ : Real.exp 1 < n₁) (h12 : n₁ < n₂) :
    combinedFactorTime T₀ n₀ n₁ P Δt < combinedFactorTime T₀ n₀ n₂ P Δt := by
  unfold combinedFactorTime mooreTime estimatedFactorTime
  apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos (by norm_num) _)
  exact mul_lt_mul_of_pos_left (effortRatio_strictMono n₀ hn₁ h12) hT₀

/-- `combinedFactorTime` is strictly decreasing in elapsed time `Δt` when `T₀ > 0` and `P > 0`. -/
theorem combinedFactorTime_strictAnti_time {T₀ P : ℝ} (hT₀ : 0 < T₀) (hP : 0 < P)
    (n₀ n₁ : ℝ) {t₁ t₂ : ℝ} (h12 : t₁ < t₂) :
    combinedFactorTime T₀ n₀ n₁ P t₂ < combinedFactorTime T₀ n₀ n₁ P t₁ :=
  mooreTime_strictAnti (estimatedFactorTime_pos hT₀ n₀ n₁) hP h12

/-- **Exact security-threshold criterion (Sections 1 & 4)**:
a key modulus `n₁` remains secure for at least breaking time `T_req` after lifespan `Δt` if and
only if its GNFS effort satisfies `L[n₁] ≥ L[n₀] * (T_req / T₀) * 2^(Δt / P)`. -/
theorem combinedFactorTime_ge_iff {T₀ : ℝ} (hT₀ : 0 < T₀) (n₀ n₁ P Δt T_req : ℝ) :
    T_req ≤ combinedFactorTime T₀ n₀ n₁ P Δt ↔
      gnfsEffort n₀ * (T_req / T₀) * (2 : ℝ) ^ (Δt / P) ≤ gnfsEffort n₁ := by
  unfold combinedFactorTime mooreTime estimatedFactorTime effortRatio
  have hL₀ : 0 < gnfsEffort n₀ := gnfsEffort_pos n₀
  have h2pos : 0 < (2 : ℝ) ^ (Δt / P) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_neg (by norm_num)]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h h2pos.le
    have h2 : T₀ * (gnfsEffort n₁ / gnfsEffort n₀) * ((2 : ℝ) ^ (Δt / P))⁻¹ *
        (2 : ℝ) ^ (Δt / P) = T₀ * (gnfsEffort n₁ / gnfsEffort n₀) := by
      field_simp [h2pos.ne']
    rw [h2] at h1
    have h3 : T_req * (2 : ℝ) ^ (Δt / P) / T₀ ≤ gnfsEffort n₁ / gnfsEffort n₀ :=
      (div_le_iff₀ hT₀).mpr (by linarith)
    have h4 := (le_div_iff₀ hL₀).mp h3
    calc gnfsEffort n₀ * (T_req / T₀) * (2 : ℝ) ^ (Δt / P)
        = T_req * (2 : ℝ) ^ (Δt / P) / T₀ * gnfsEffort n₀ := by ring
      _ ≤ gnfsEffort n₁ := h4
  · intro h
    have h1 : T_req * (2 : ℝ) ^ (Δt / P) ≤ T₀ * (gnfsEffort n₁ / gnfsEffort n₀) := by
      have hdiv : T_req / T₀ * (2 : ℝ) ^ (Δt / P) ≤ gnfsEffort n₁ / gnfsEffort n₀ :=
        (le_div_iff₀ hL₀).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv hT₀.le
      calc T_req * (2 : ℝ) ^ (Δt / P)
          = T₀ * (T_req / T₀ * (2 : ℝ) ^ (Δt / P)) := by field_simp [hT₀.ne']
        _ ≤ T₀ * (gnfsEffort n₁ / gnfsEffort n₀) := hmul
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr h2pos).le
    have hlhs : T_req * (2 : ℝ) ^ (Δt / P) * ((2 : ℝ) ^ (Δt / P))⁻¹ = T_req := by
      field_simp [h2pos.ne']
    linarith

/-! ### The "Unending Battle" Horizon Theorems (Sections 1 & 6) -/

/-- For any fixed key modulus `n₁`, the combined estimated breaking time tends to `0` as time
`Δt → ∞` under Moore's law (`P > 0`). -/
theorem tendsto_combinedFactorTime_zero (T₀ n₀ n₁ : ℝ) {P : ℝ} (hP : 0 < P) :
    Tendsto (fun Δt : ℝ ↦ combinedFactorTime T₀ n₀ n₁ P Δt) atTop (𝓝 0) :=
  mooreTime_tendsto_zero (estimatedFactorTime T₀ n₀ n₁) hP

/-- **Eventual obsolescence of any fixed key length (Section 1)**:
for any fixed key modulus `n₁` and any security threshold `ε > 0`, there is a finite time
horizon `Δt > 0` after which the estimated breaking time falls strictly below `ε`. -/
theorem exists_time_combinedFactorTime_lt {T₀ P ε : ℝ} (hT₀ : 0 < T₀) (hP : 0 < P) (hε : 0 < ε)
    (n₀ n₁ : ℝ) :
    ∃ Δt > 0, combinedFactorTime T₀ n₀ n₁ P Δt < ε := by
  have htend := tendsto_combinedFactorTime_zero T₀ n₀ n₁ hP
  have hev := (Metric.tendsto_atTop.mp htend) ε hε
  rcases hev with ⟨N, hN⟩
  refine ⟨max N 1, by positivity, ?_⟩
  have hdist := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_pos (combinedFactorTime_pos hT₀ n₀ n₁ P _)] at hdist
  exact hdist

/-- GNFS effort `L[2^b]` diverges to `+∞` as bit length `b → ∞`. -/
theorem tendsto_gnfsEffortBitLength_atTop :
    Tendsto gnfsEffortBitLength atTop atTop := by
  have hsuper := gnfsEffortBitLength_superpolynomial 1
  have hbd := hsuper.bound (show (0 : ℝ) < 1 by norm_num)
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with b hb hb_pos
  rw [Real.rpow_one, Real.norm_of_nonneg hb_pos.le,
    Real.norm_of_nonneg (gnfsEffortBitLength_pos _).le, one_mul] at hb
  exact hb

/-- **Arbitrary finite-horizon security via key length (Sections 1 & 6)**:
for any positive baseline `(T₀, n₀)`, doubling period `P > 0`, finite lifespan `Δt`, and
target security time `T_req`, there exists a bit length `b ≥ 2` such that **every** `b`-bit
modulus `n₁ ≥ 2^(b - 1)` meets or exceeds `T_req` over the full lifespan `Δt`. -/
theorem exists_bitLength_combinedFactorTime_ge {T₀ : ℝ} (hT₀ : 0 < T₀) (n₀ P Δt T_req : ℝ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ n₁ : ℝ, (2 : ℝ) ^ (b - 1 : ℕ) ≤ n₁ →
      T_req ≤ combinedFactorTime T₀ n₀ n₁ P Δt := by
  set target : ℝ := gnfsEffort n₀ * (T_req / T₀) * (2 : ℝ) ^ (Δt / P)
  have hev := tendsto_gnfsEffortBitLength_atTop.eventually (eventually_ge_atTop target)
  rcases (hev.and (eventually_ge_atTop (2 : ℝ))).exists with ⟨x, hx_ge, hx2⟩
  refine ⟨Nat.ceil x + 1, ?_, fun n₁ hn₁ ↦ ?_⟩
  · have : 2 ≤ Nat.ceil x := by exact_mod_cast le_trans hx2 (Nat.le_ceil x)
    omega
  · rw [combinedFactorTime_ge_iff hT₀]
    have hx_le : x ≤ ((Nat.ceil x : ℕ) : ℝ) := Nat.le_ceil x
    have hpow_le : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ ((Nat.ceil x + 1 - 1 : ℕ) : ℕ) := by
      rw [Nat.add_sub_cancel, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hx_le
    have he1 : Real.exp 1 < (2 : ℝ) ^ x := by
      calc Real.exp 1 < 3 := Real.exp_one_lt_three
        _ < (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx2
    have hL_mono : gnfsEffort ((2 : ℝ) ^ x) ≤ gnfsEffort n₁ :=
      gnfsEffort_mono he1 (le_trans hpow_le hn₁)
    exact le_trans hx_ge hL_mono

/-- **Cubic bit-length growth outpaces Moore's law under GNFS (Section 1)**:
for any constant `C > 0`, growing the key bit length cubically as `b(Δt) = C * Δt³` drives the
combined Moore–GNFS breaking time to `+∞` as `Δt → ∞`. -/
theorem tendsto_combinedFactorTime_cubic_bitLength {T₀ C : ℝ} (hT₀ : 0 < T₀)
    (hC : 0 < C) (n₀ P : ℝ) :
    Tendsto (fun Δt : ℝ ↦ combinedFactorTime T₀ n₀ ((2 : ℝ) ^ (C * Δt ^ 3)) P Δt) atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < gnfsConstant * (C * Real.log 2) ^ ((1 : ℝ) / 3) :=
    mul_pos gnfsConstant_pos (Real.rpow_pos_of_pos (mul_pos hC hlog2) _)
  set A : ℝ := gnfsConstant * (C * Real.log 2) ^ ((1 : ℝ) / 3)
  set B : ℝ := Real.log 2 / P
  have hcoef_pos : 0 < T₀ / gnfsEffort n₀ := div_pos hT₀ (gnfsEffort_pos n₀)
  -- The inner log-log factor `(log (C * Δt^3 * log 2))^(2/3)` tends to `+∞`.
  have hinner_top : Tendsto (fun Δt : ℝ ↦ C * Δt ^ 3 * Real.log 2) atTop atTop := by
    have hpow : Tendsto (fun Δt : ℝ ↦ Δt ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
    have h1 : Tendsto (fun Δt : ℝ ↦ (C * Real.log 2) * Δt ^ 3) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hC hlog2) hpow
    exact h1.congr fun Δt ↦ by ring
  have hll_top : Tendsto (fun Δt : ℝ ↦ (Real.log (C * Δt ^ 3 * Real.log 2)) ^ ((2 : ℝ) / 3))
      atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp hinner_top)
  have hge_exp : ∀ᶠ Δt : ℝ in atTop,
      (T₀ / gnfsEffort n₀) * Real.exp Δt ≤
        combinedFactorTime T₀ n₀ ((2 : ℝ) ^ (C * Δt ^ 3)) P Δt := by
    filter_upwards [hll_top.eventually (eventually_ge_atTop ((B + 1) / A)),
      eventually_gt_atTop (0 : ℝ)] with Δt hll hΔt
    have hmul_ll : B + 1 ≤ A * (Real.log (C * Δt ^ 3 * Real.log 2)) ^ ((2 : ℝ) / 3) := by
      have := (div_le_iff₀ hA).mp hll
      linarith
    have hlog_eq : Real.log ((2 : ℝ) ^ (C * Δt ^ 3)) = C * Δt ^ 3 * Real.log 2 :=
      Real.log_rpow (by norm_num) _
    have hcube : (C * Δt ^ 3 * Real.log 2) ^ ((1 : ℝ) / 3) =
        (C * Real.log 2) ^ ((1 : ℝ) / 3) * Δt := by
      rw [show C * Δt ^ 3 * Real.log 2 = (C * Real.log 2) * Δt ^ 3 by ring,
        Real.mul_rpow (mul_pos hC hlog2).le (pow_nonneg hΔt.le 3),
        ← Real.rpow_natCast Δt 3, ← Real.rpow_mul hΔt.le]
      norm_num
    have hexp_ge : Δt ≤
        gnfsConstant * (Real.log ((2 : ℝ) ^ (C * Δt ^ 3))) ^ ((1 : ℝ) / 3) *
          (Real.log (Real.log ((2 : ℝ) ^ (C * Δt ^ 3)))) ^ ((2 : ℝ) / 3) -
        Real.log 2 * (Δt / P) := by
      rw [hlog_eq, hcube]
      have h1 : gnfsConstant * ((C * Real.log 2) ^ ((1 : ℝ) / 3) * Δt) *
          (Real.log (C * Δt ^ 3 * Real.log 2)) ^ ((2 : ℝ) / 3) =
          (A * (Real.log (C * Δt ^ 3 * Real.log 2)) ^ ((2 : ℝ) / 3)) * Δt := by
        simp only [A]; ring
      have h2 : Real.log 2 * (Δt / P) = B * Δt := by simp only [B]; ring
      rw [h1, h2]
      nlinarith
    have h2exp : (2 : ℝ) ^ (-(Δt / P)) = Real.exp (-(Real.log 2 * (Δt / P))) := by
      rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num), mul_neg]
    unfold combinedFactorTime mooreTime estimatedFactorTime effortRatio
    rw [h2exp, gnfsEffort_eq_exp ((2 : ℝ) ^ (C * Δt ^ 3))]
    calc (T₀ / gnfsEffort n₀) * Real.exp Δt
        ≤ (T₀ / gnfsEffort n₀) *
          Real.exp (gnfsConstant * (Real.log ((2 : ℝ) ^ (C * Δt ^ 3))) ^ ((1 : ℝ) / 3) *
            (Real.log (Real.log ((2 : ℝ) ^ (C * Δt ^ 3)))) ^ ((2 : ℝ) / 3) -
            Real.log 2 * (Δt / P)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge) hcoef_pos.le
      _ = T₀ * (Real.exp (gnfsConstant * (Real.log ((2 : ℝ) ^ (C * Δt ^ 3))) ^ ((1 : ℝ) / 3) *
            (Real.log (Real.log ((2 : ℝ) ^ (C * Δt ^ 3)))) ^ ((2 : ℝ) / 3)) /
            gnfsEffort n₀) * Real.exp (-(Real.log 2 * (Δt / P))) := by
          rw [Real.exp_sub, Real.exp_neg]
          ring
  exact tendsto_atTop_mono' atTop hge_exp
    (Tendsto.const_mul_atTop hcoef_pos Real.tendsto_exp_atTop)

/-- **Polynomial-time breakthrough forces exponential key-length growth (Section 6)**:
if a polynomial-time factoring algorithm achieves complexity `A * b^k` (`A > 0`,
`k > 0`) in bit length `b`, then maintaining breaking time `≥ T_req` over lifespan `Δt` under
Moore's law with doubling period `P` forces bit length
`b ≥ (T_req / A)^(1 / k) * 2^(Δt / (k * P))`. -/
theorem polyTime_breakthrough_forces_exponential_bitLength
    {A k P T_req b Δt : ℝ} (hA : 0 < A) (hk : 0 < k) (hT : 0 < T_req) (hb : 0 ≤ b)
    (hsec : T_req ≤ mooreTime (A * b ^ k) P Δt) :
    (T_req / A) ^ (1 / k) * (2 : ℝ) ^ (Δt / (k * P)) ≤ b := by
  unfold mooreTime at hsec
  have h2pos : 0 < (2 : ℝ) ^ (Δt / P) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_neg (by norm_num)] at hsec
  have h1 : T_req * (2 : ℝ) ^ (Δt / P) ≤ A * b ^ k := by
    have hm := mul_le_mul_of_nonneg_right hsec h2pos.le
    have hrhs : A * b ^ k * ((2 : ℝ) ^ (Δt / P))⁻¹ * (2 : ℝ) ^ (Δt / P) = A * b ^ k := by
      field_simp [h2pos.ne']
    linarith
  have h2 : (T_req / A) * (2 : ℝ) ^ (Δt / P) ≤ b ^ k := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    linarith
  have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ 1 / k by positivity)
  rw [Real.mul_rpow (div_pos hT hA).le h2pos.le,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hb,
    mul_one_div_cancel hk.ne', Real.rpow_one] at h3
  have hexp : Δt / P * (1 / k) = Δt / (k * P) := by ring
  rwa [hexp] at h3

end Papers.arxiv_2011_00985
