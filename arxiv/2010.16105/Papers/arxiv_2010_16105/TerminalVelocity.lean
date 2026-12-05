module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Jiawei Wang, Qing Xu,
   Jianqiang Wang, Keqiang Li, "Mixed platoon control of automated and human-driven vehicles at
   a signalized intersection: dynamical analysis and optimal control", arXiv:2010.16105,
   https://arxiv.org/abs/2010.16105. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2010_16105.PlatoonModel
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Equilibrium Velocity and Green-Phase Platoon Throughput

This module formalizes under standard Lean axioms the equilibrium green-phase passing vehicle
count, the optimal equilibrium (terminal) velocity problem for a $1 + n$ mixed platoon at a
signalized intersection, its signal-phase-time invariance and first-order stationarity law, the
inverse-hyperbolic-tangent equilibrium headway relation for the Optimal Velocity Model (OVM)
together with the disproof of the literal inverse-trigonometric formula, and the existence,
uniqueness, and global unimodality of the optimal OVM equilibrium velocity:

1. **Equilibrium passing throughput and optimal equilibrium velocity**: steady-state passing HDV
   count $n = v^* T_{\mathrm{Green}} / d^*$ (`equilibriumPassingCount`), constrained optimal
   equilibrium velocity predicate (`IsOptimalEquilibriumVelocity`), and parameterized velocity
   throughput functional (`throughputOfHeadway`).
2. **Independence from green-phase duration and first-order optimality**: equivalence of maximizing
   $v T_{\mathrm{Green}} / d(v)$ and maximizing $v / d(v)$ for every $T_{\mathrm{Green}} > 0$
   (`isMaxOn_throughputOfHeadway_iff`), exact quotient derivative
   (`hasDerivAt_throughputOfHeadway`), and interior Fermat stationarity $d(v^*) - d'(v^*) v^* = 0$
   (`equilibrium_headway_stationarity`).
3. **OVM inverse equilibrium headway and inverse-trigonometric discrepancy**: literal `arctan`
   headway formula (`ovmHeadwayArctan`), proof that it satisfies the OVM equilibrium condition only
   at $v = V_1$ (`isCarFollowingEquilibrium_ovmHeadwayArctan_iff`) and diverges in throughput as
   $v \to +\infty$ (`tendsto_throughputOfHeadway_ovmHeadwayArctan_atTop`), and the exact `artanh`
   equilibrium headway (`ovmEquilibriumHeadway`) with bidirectional equilibrium characterization
   (`isCarFollowingEquilibrium_ovm_iff`), strict monotonicity, derivative, positivity, and boundary
   blow-up as $v \to (V_1 + V_2)^-$.
4. **Existence, uniqueness, and unimodality of the optimal OVM velocity**: stationarity numerator
   functional (`ovmStationarityGap`), strict monotonicity of throughput below $v^*$ and strict
   antitonicity above $v^*$, unique global maximizer (`ovmOptimalVelocity`), and unconditional
   specialization to the calibrated empirical OVM parameter setup (`table2OptimalVelocity`),
   establishing the tight enclosure $v^* \in (12, 13)$ and strict suboptimality of higher
   equilibrium speeds.

## Main declarations

- `Papers.arxiv_2010_16105.equilibriumPassingCount`,
  `Papers.arxiv_2010_16105.IsOptimalEquilibriumVelocity`,
  `Papers.arxiv_2010_16105.throughputOfHeadway`.
- `Papers.arxiv_2010_16105.isMaxOn_throughputOfHeadway_iff`,
  `Papers.arxiv_2010_16105.hasDerivAt_throughputOfHeadway`,
  `Papers.arxiv_2010_16105.equilibrium_headway_stationarity`.
- `Papers.arxiv_2010_16105.ovmHeadwayArctan`,
  `Papers.arxiv_2010_16105.isCarFollowingEquilibrium_ovmHeadwayArctan_iff`,
  `Papers.arxiv_2010_16105.not_isCarFollowingEquilibrium_table2_ovmHeadwayArctan_ten`,
  `Papers.arxiv_2010_16105.tendsto_throughputOfHeadway_ovmHeadwayArctan_atTop`.
- `Papers.arxiv_2010_16105.ovmEquilibriumHeadway`,
  `Papers.arxiv_2010_16105.isCarFollowingEquilibrium_ovm_iff`,
  `Papers.arxiv_2010_16105.strictMonoOn_ovmEquilibriumHeadway`,
  `Papers.arxiv_2010_16105.hasDerivAt_ovmEquilibriumHeadway`,
  `Papers.arxiv_2010_16105.tendsto_ovmEquilibriumHeadway_atTop`.
- `Papers.arxiv_2010_16105.ovmStationarityGap`,
  `Papers.arxiv_2010_16105.ovmOptimalVelocity`,
  `Papers.arxiv_2010_16105.isMaxOn_throughputOfHeadway_ovm_iff`,
  `Papers.arxiv_2010_16105.isOptimalEquilibriumVelocity_ovm_nonneg_iff`,
  `Papers.arxiv_2010_16105.table2OptimalVelocity`,
  `Papers.arxiv_2010_16105.table2OptimalVelocity_mem_Ioo_twelve_thirteen`,
  `Papers.arxiv_2010_16105.throughputOfHeadway_table2_lt_of_gt`.

## Source correspondence

- `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`):
  - Section 3.3.2:
    - Definition 3:
      `equilibriumPassingCount`, `IsOptimalEquilibriumVelocity`, `throughputOfHeadway`
    - Equation (25): `ovmHeadwayArctan` (literal statement) and
      `ovmEquilibriumHeadway`, `isCarFollowingEquilibrium_ovm_iff` (repaired inverse OVM headway)
    - Figure 3: `strictMonoOn_ovmEquilibriumHeadway`,
      `ovmOptimalVelocity`, `isMaxOn_throughputOfHeadway_ovm_iff`, `table2OptimalVelocity`
    - Remark 4: `isMaxOn_throughputOfHeadway_iff`,
      `hasDerivAt_throughputOfHeadway`, `equilibrium_headway_stationarity`
    - Remark 5: `throughputOfHeadway_ovm_lt_of_gt`,
      `throughputOfHeadway_table2_lt_of_gt`

## Formalization Notes

Equation (25) writes the inverse of the hyperbolic-tangent OVM
desired-velocity relation $v_i = V_1 + V_2 \tanh(C_1(d_i - L_{\mathrm{veh}}) - C_2)$ using the
inverse circular tangent $\arctan$ instead of the inverse hyperbolic tangent $\mathrm{artanh}$.
Because $\tanh(\arctan x) = x$ holds if and only if $x = 0$, the literal $\arctan$ expression
satisfies $F(d_i, 0, v_i) = 0$ only at $v_i = V_1$
(`isCarFollowingEquilibrium_ovmHeadwayArctan_iff`,
`not_isCarFollowingEquilibrium_table2_ovmHeadwayArctan_ten`), and its resulting passing count
$v T_{\mathrm{Green}} / d(v)$ diverges to $+\infty$ as $v \to +\infty$ rather than admitting a
finite maximizer (`tendsto_throughputOfHeadway_ovmHeadwayArctan_atTop`). Replacing $\arctan$ by
$\mathrm{artanh}$ on $(V_1 - V_2, V_1 + V_2)$ gives the exact OVM equilibrium headway
(`isCarFollowingEquilibrium_ovm_iff`) and yields a unique global throughput maximizer
(`isMaxOn_throughputOfHeadway_ovm_iff`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2010_16105

/-! ### 1. Equilibrium passing count and optimal equilibrium velocity -/

/-- Steady-state passing HDV count $n = v^* T_{\mathrm{Green}} / d^*$ during a constant green-phase
duration $T_{\mathrm{Green}}$ at equilibrium headway $d^*$ and equilibrium velocity $v^*$. -/
noncomputable def equilibriumPassingCount (T_green d_star v_star : ℝ) : ℝ :=
  v_star * T_green / d_star

/-- Function-level unfolding of `equilibriumPassingCount`. -/
theorem equilibriumPassingCount_def (T_green : ℝ) :
    equilibriumPassingCount T_green = fun d_star v_star ↦ v_star * T_green / d_star := by rfl

@[simp, grind =]
theorem equilibriumPassingCount_apply (T_green d_star v_star : ℝ) :
    equilibriumPassingCount T_green d_star v_star = v_star * T_green / d_star := by rfl

/-- Factorization $v^* T_{\mathrm{Green}} / d^* = T_{\mathrm{Green}} (v^* / d^*)$ separating the
green-phase duration from the spatial equilibrium flow rate $v^* / d^*$. -/
theorem equilibriumPassingCount_eq_mul_div (T_green d_star v_star : ℝ) :
    equilibriumPassingCount T_green d_star v_star = T_green * (v_star / d_star) := by
  simp only [equilibriumPassingCount_apply]
  ring

/-- At zero equilibrium speed, the steady-state passing vehicle count vanishes. -/
theorem equilibriumPassingCount_zero_velocity (T_green d_star : ℝ) :
    equilibriumPassingCount T_green d_star 0 = 0 := by
  simp

/-- Guarded nonnegativity of `equilibriumPassingCount` for $T_{\mathrm{Green}} \ge 0$,
$d^* > 0$, and $v^* \ge 0$. -/
theorem equilibriumPassingCount_nonneg {T_green d_star v_star : ℝ}
    (hT : 0 ≤ T_green) (hd : 0 < d_star) (hv : 0 ≤ v_star) :
    0 ≤ equilibriumPassingCount T_green d_star v_star := by
  rw [equilibriumPassingCount_apply]
  exact div_nonneg (mul_nonneg hv hT) hd.le

/-- Guarded strict positivity of `equilibriumPassingCount` for $T_{\mathrm{Green}} > 0$,
$d^* > 0$, and $v^* > 0$. -/
theorem equilibriumPassingCount_pos {T_green d_star v_star : ℝ}
    (hT : 0 < T_green) (hd : 0 < d_star) (hv : 0 < v_star) :
    0 < equilibriumPassingCount T_green d_star v_star := by
  rw [equilibriumPassingCount_apply]
  exact div_pos (mul_pos hv hT) hd

/-- Optimal equilibrium state $(d^*, v^*)$ within an admissible headway-velocity set `adm`:
$(d^*, v^*)$ belongs to `adm`, satisfies the uniform-flow car-following equilibrium equation
$F(d^*, 0, v^*) = 0$, and maximizes `equilibriumPassingCount T_green` over all car-following
equilibria in `adm`. -/
def IsOptimalEquilibriumVelocity (F : ℝ → ℝ → ℝ → ℝ) (T_green : ℝ)
    (adm : Set (ℝ × ℝ)) (d_star v_star : ℝ) : Prop :=
  (d_star, v_star) ∈ adm ∧
    IsCarFollowingEquilibrium F d_star v_star ∧
    ∀ p ∈ adm, IsCarFollowingEquilibrium F p.1 p.2 →
      equilibriumPassingCount T_green p.1 p.2 ≤
        equilibriumPassingCount T_green d_star v_star

/-- Definitional unfolding of `IsOptimalEquilibriumVelocity`. -/
theorem isOptimalEquilibriumVelocity_def (F : ℝ → ℝ → ℝ → ℝ) (T_green : ℝ)
    (adm : Set (ℝ × ℝ)) (d_star v_star : ℝ) :
    IsOptimalEquilibriumVelocity F T_green adm d_star v_star =
      ((d_star, v_star) ∈ adm ∧
        IsCarFollowingEquilibrium F d_star v_star ∧
        ∀ p ∈ adm, IsCarFollowingEquilibrium F p.1 p.2 →
          equilibriumPassingCount T_green p.1 p.2 ≤
            equilibriumPassingCount T_green d_star v_star) := by rfl

@[simp, grind =]
theorem isOptimalEquilibriumVelocity_iff (F : ℝ → ℝ → ℝ → ℝ) (T_green : ℝ)
    (adm : Set (ℝ × ℝ)) (d_star v_star : ℝ) :
    IsOptimalEquilibriumVelocity F T_green adm d_star v_star ↔
      (d_star, v_star) ∈ adm ∧
        IsCarFollowingEquilibrium F d_star v_star ∧
        ∀ p ∈ adm, IsCarFollowingEquilibrium F p.1 p.2 →
          equilibriumPassingCount T_green p.1 p.2 ≤
            equilibriumPassingCount T_green d_star v_star := by rfl

/-- Invariance of `IsOptimalEquilibriumVelocity` across any two strictly positive green-phase
durations $T_1, T_2 > 0$. -/
theorem isOptimalEquilibriumVelocity_congr_T_green {F : ℝ → ℝ → ℝ → ℝ} {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (adm : Set (ℝ × ℝ)) (d_star v_star : ℝ) :
    IsOptimalEquilibriumVelocity F T₁ adm d_star v_star ↔
      IsOptimalEquilibriumVelocity F T₂ adm d_star v_star := by
  simp only [isOptimalEquilibriumVelocity_iff, equilibriumPassingCount_eq_mul_div,
    mul_le_mul_iff_right₀ hT₁, mul_le_mul_iff_right₀ hT₂]

/-- Parameterized green-phase passing count $v \mapsto v T_{\mathrm{Green}} / d_{\mathrm{eq}}(v)$
when the equilibrium headway distance is expressed as an explicit function
$d^* = d_{\mathrm{eq}}(v)$ of equilibrium velocity $v$. -/
noncomputable def throughputOfHeadway (T_green : ℝ) (d_eq : ℝ → ℝ) (v : ℝ) : ℝ :=
  equilibriumPassingCount T_green (d_eq v) v

/-- Function-level unfolding of `throughputOfHeadway` via `equilibriumPassingCount`. -/
theorem throughputOfHeadway_def (T_green : ℝ) (d_eq : ℝ → ℝ) :
    throughputOfHeadway T_green d_eq = fun v ↦ equilibriumPassingCount T_green (d_eq v) v := by rfl

@[simp, grind =]
theorem throughputOfHeadway_apply (T_green : ℝ) (d_eq : ℝ → ℝ) (v : ℝ) :
    throughputOfHeadway T_green d_eq v = v * T_green / d_eq v := by rfl

/-- Pointwise relation between `throughputOfHeadway` and `equilibriumPassingCount`. -/
theorem throughputOfHeadway_eq_equilibriumPassingCount (T_green : ℝ) (d_eq : ℝ → ℝ) (v : ℝ) :
    throughputOfHeadway T_green d_eq v = equilibriumPassingCount T_green (d_eq v) v := by rfl

/-- Linear scaling of `throughputOfHeadway` with respect to $T_{\mathrm{Green}}$. -/
theorem throughputOfHeadway_eq_mul_div (T_green : ℝ) (d_eq : ℝ → ℝ) (v : ℝ) :
    throughputOfHeadway T_green d_eq v = T_green * (v / d_eq v) :=
  equilibriumPassingCount_eq_mul_div T_green (d_eq v) v

/-! ### 2. Independence from green-phase time and first-order stationarity -/

/-- For every $T_{\mathrm{Green}} > 0$, maximizing `throughputOfHeadway T_green d_eq` on a velocity
set $S$ is equivalent to maximizing the steady-state spatial flow rate
$v \mapsto v / d_{\mathrm{eq}}(v)$ on $S$, independent of $T_{\mathrm{Green}}$. -/
theorem isMaxOn_throughputOfHeadway_iff {T_green : ℝ} (hT : 0 < T_green)
    (S : Set ℝ) (d_eq : ℝ → ℝ) (v_star : ℝ) :
    IsMaxOn (throughputOfHeadway T_green d_eq) S v_star ↔
      IsMaxOn (fun v ↦ v / d_eq v) S v_star := by
  simp only [isMaxOn_iff, throughputOfHeadway_eq_mul_div, mul_le_mul_iff_right₀ hT]

/-- Maximizers of `throughputOfHeadway` on $S$ are identical for all positive green-phase durations
$T_1, T_2 > 0$. -/
theorem isMaxOn_throughputOfHeadway_congr_T_green {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (S : Set ℝ) (d_eq : ℝ → ℝ) (v_star : ℝ) :
    IsMaxOn (throughputOfHeadway T₁ d_eq) S v_star ↔
      IsMaxOn (throughputOfHeadway T₂ d_eq) S v_star := by
  rw [isMaxOn_throughputOfHeadway_iff hT₁, isMaxOn_throughputOfHeadway_iff hT₂]

/-- Exact derivative of `throughputOfHeadway T_green d_eq` at any velocity $v$ where
$d_{\mathrm{eq}}$ has derivative $d'$ and $d_{\mathrm{eq}}(v) \neq 0$:
$$\frac{\mathrm{d}}{\mathrm{d}v}\!\left(\frac{v T_{\mathrm{Green}}}{d_{\mathrm{eq}}(v)}\right) =
  \frac{T_{\mathrm{Green}} (d_{\mathrm{eq}}(v) - d' v)}{d_{\mathrm{eq}}(v)^2}.$$ -/
theorem hasDerivAt_throughputOfHeadway (T_green : ℝ) {d_eq : ℝ → ℝ} {d' v : ℝ}
    (hd : HasDerivAt d_eq d' v) (hne : d_eq v ≠ 0) :
    HasDerivAt (throughputOfHeadway T_green d_eq)
      (T_green * (d_eq v - d' * v) / d_eq v ^ 2) v := by
  have hfun : throughputOfHeadway T_green d_eq = fun w ↦ w * T_green / d_eq w :=
    funext (throughputOfHeadway_apply T_green d_eq)
  rw [hfun]
  have hnum : HasDerivAt (fun w : ℝ ↦ w * T_green) (1 * T_green) v :=
    (hasDerivAt_id v).mul_const T_green
  convert hnum.fun_div hd hne using 1
  ring

/-- `deriv` form of `hasDerivAt_throughputOfHeadway` when $d_{\mathrm{eq}}$ is differentiable at $v$
and $d_{\mathrm{eq}}(v) \neq 0$. -/
theorem deriv_throughputOfHeadway (T_green : ℝ) {d_eq : ℝ → ℝ} {v : ℝ}
    (hd : DifferentiableAt ℝ d_eq v) (hne : d_eq v ≠ 0) :
    deriv (throughputOfHeadway T_green d_eq) v =
      T_green * (d_eq v - deriv d_eq v * v) / d_eq v ^ 2 :=
  (hasDerivAt_throughputOfHeadway T_green hd.hasDerivAt hne).deriv

/-- First-order stationarity condition for optimal equilibrium velocity: if
$T_{\mathrm{Green}} > 0$, $S$ is a neighborhood of $v^*$, `throughputOfHeadway T_green d_eq`
attains a maximum on $S$ at $v^*$, and $d_{\mathrm{eq}}$ is differentiable at $v^*$ with
$d_{\mathrm{eq}}(v^*) \neq 0$, then $d_{\mathrm{eq}}(v^*) - d_{\mathrm{eq}}'(v^*) v^* = 0$,
independent of $T_{\mathrm{Green}}$. -/
theorem equilibrium_headway_stationarity {T_green : ℝ} {S : Set ℝ} {d_eq : ℝ → ℝ} {v_star : ℝ}
    (hT : 0 < T_green) (hS : S ∈ nhds v_star)
    (hmax : IsMaxOn (throughputOfHeadway T_green d_eq) S v_star)
    (hd : DifferentiableAt ℝ d_eq v_star) (hne : d_eq v_star ≠ 0) :
    d_eq v_star - deriv d_eq v_star * v_star = 0 := by
  have hloc : IsLocalMax (throughputOfHeadway T_green d_eq) v_star :=
    hmax.isLocalMaxOn.isLocalMax hS
  have hzero : T_green * (d_eq v_star - deriv d_eq v_star * v_star) / d_eq v_star ^ 2 = 0 :=
    hloc.hasDerivAt_eq_zero (hasDerivAt_throughputOfHeadway T_green hd.hasDerivAt hne)
  rw [div_eq_zero_iff] at hzero
  rcases hzero with hmul | hpow
  · rcases mul_eq_zero.mp hmul with hT₀ | hstat
    · exact absurd hT₀ hT.ne'
    · exact hstat
  · exact absurd hpow (pow_ne_zero 2 hne)

/-! ### 3. Literal `arctan` headway disproof and repaired `artanh` OVM equilibrium headway -/

/-- Literal inverse-circular-tangent headway expression
$d_{\arctan}(v) = \frac{1}{C_1}(\arctan(\frac{v - V_1}{V_2}) + C_2) + L_{\mathrm{veh}}$. -/
noncomputable def ovmHeadwayArctan (V₁ V₂ C₁ C₂ L_veh v : ℝ) : ℝ :=
  (Real.arctan ((v - V₁) / V₂) + C₂) / C₁ + L_veh

/-- Function-level unfolding of `ovmHeadwayArctan`. -/
theorem ovmHeadwayArctan_def (V₁ V₂ C₁ C₂ L_veh : ℝ) :
    ovmHeadwayArctan V₁ V₂ C₁ C₂ L_veh =
      fun v ↦ (Real.arctan ((v - V₁) / V₂) + C₂) / C₁ + L_veh := by rfl

@[simp, grind =]
theorem ovmHeadwayArctan_apply (V₁ V₂ C₁ C₂ L_veh v : ℝ) :
    ovmHeadwayArctan V₁ V₂ C₁ C₂ L_veh v =
      (Real.arctan ((v - V₁) / V₂) + C₂) / C₁ + L_veh := by rfl

private lemma arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope Real.arctan (fun t ↦ 1 / (1 + t ^ 2)) hx
      Real.differentiable_arctan.continuous.continuousOn (fun t _ ↦ Real.hasDerivAt_arctan t)
  rw [Real.arctan_zero, sub_zero, sub_zero] at hslope
  have hden : 1 < 1 + c ^ 2 := by nlinarith [hc.1]
  have hlt : 1 / (1 + c ^ 2) < 1 := (div_lt_one (by positivity)).mpr hden
  rw [hslope, div_lt_one hx] at hlt
  exact hlt

/-- Exact fixed-point characterization $\tanh(\arctan x) = x \iff x = 0$ on $\mathbb{R}$. -/
theorem tanh_arctan_eq_self_iff (x : ℝ) :
    Real.tanh (Real.arctan x) = x ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have h1 : Real.tanh (Real.arctan (-x)) ≤ Real.arctan (-x) :=
      Real.tanh_le_self (Real.arctan_nonneg.mpr hpos.le)
    have h2 : Real.arctan (-x) < -x := arctan_lt_self_of_pos hpos
    rw [Real.arctan_neg, Real.tanh_neg] at h1
    rw [Real.arctan_neg] at h2
    linarith
  · rfl
  · have h1 : Real.tanh (Real.arctan x) ≤ Real.arctan x :=
      Real.tanh_le_self (Real.arctan_nonneg.mpr hx.le)
    have h2 : Real.arctan x < x := arctan_lt_self_of_pos hx
    linarith

/-- For $\kappa \neq 0$, $V_2 > 0$, and $C_1 \neq 0$, the literal `ovmHeadwayArctan` formula
satisfies the OVM uniform-flow equilibrium equation $F_{\mathrm{OVM}}(d_{\arctan}(v), 0, v) = 0$ if
and only if $v = V_1$. -/
theorem isCarFollowingEquilibrium_ovmHeadwayArctan_iff {κ V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hκ : κ ≠ 0) (hV₂ : 0 < V₂) (hC₁ : C₁ ≠ 0) :
    IsCarFollowingEquilibrium (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh)
      (ovmHeadwayArctan V₁ V₂ C₁ C₂ L_veh v) v ↔ v = V₁ := by
  rw [isCarFollowingEquilibrium_ovmCarFollowing_iff hκ, ovmDesiredVelocity_apply,
    ovmHeadwayArctan_apply]
  have harg : C₁ * ((Real.arctan ((v - V₁) / V₂) + C₂) / C₁ + L_veh - L_veh) - C₂ =
      Real.arctan ((v - V₁) / V₂) := by
    field_simp
    ring
  rw [harg]
  have hV₂' : V₂ ≠ 0 := hV₂.ne'
  constructor
  · intro h
    have htanh : Real.tanh (Real.arctan ((v - V₁) / V₂)) = (v - V₁) / V₂ := by
      apply eq_div_of_mul_eq hV₂'
      linarith
    have hzero : (v - V₁) / V₂ = 0 := (tanh_arctan_eq_self_iff _).mp htanh
    rw [div_eq_zero_iff] at hzero
    rcases hzero with hv | hv₂
    · linarith
    · exact absurd hv₂ hV₂'
  · rintro rfl
    simp

/-- Concrete counterexample on the calibrated empirical OVM parameter setup at speed
$v = 10\,\mathrm{m/s}$: `ovmHeadwayArctan` fails to satisfy `IsCarFollowingEquilibrium`. -/
theorem not_isCarFollowingEquilibrium_table2_ovmHeadwayArctan_ten :
    ¬ IsCarFollowingEquilibrium
        (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
        (ovmHeadwayArctan table2V1 table2V2 table2C1 table2C2 table2Lveh 10) 10 := by
  rw [isCarFollowingEquilibrium_ovmHeadwayArctan_iff
    table2Kappa_pos.ne' table2V2_pos table2C1_pos.ne', table2V1_def]
  norm_num

/-- Whenever $T_{\mathrm{Green}} > 0$, $V_2 > 0$, $C_1 > 0$, and $C_2 / C_1 + L_{\mathrm{veh}} > 0$,
`ovmHeadwayArctan` remains bounded above by $(\pi / 2 + C_2) / C_1 + L_{\mathrm{veh}}$, so the
associated passing count `throughputOfHeadway` diverges to $+\infty$ as $v \to +\infty$. -/
theorem tendsto_throughputOfHeadway_ovmHeadwayArctan_atTop
    {T_green V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hT : 0 < T_green) (hV₂ : 0 < V₂) (hC₁ : 0 < C₁) (hbase : 0 < C₂ / C₁ + L_veh) :
    Filter.Tendsto
      (throughputOfHeadway T_green (ovmHeadwayArctan V₁ V₂ C₁ C₂ L_veh))
      Filter.atTop Filter.atTop := by
  let M : ℝ := (Real.pi / 2 + C₂) / C₁ + L_veh
  have hpi : 0 < (Real.pi / 2) / C₁ := div_pos (half_pos Real.pi_pos) hC₁
  have hM : 0 < M := by
    have hsplit : M = (Real.pi / 2) / C₁ + (C₂ / C₁ + L_veh) := by
      simp only [M]
      ring
    linarith
  have hlin : Filter.Tendsto (fun v : ℝ ↦ v * (T_green / M)) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_mul_const (div_pos hT hM)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop (max V₁ 0)] with v hv
  have hvV₁ : V₁ ≤ v := le_trans (le_max_left V₁ 0) hv
  have hv0 : 0 ≤ v := le_trans (le_max_right V₁ 0) hv
  have harc_nonneg : 0 ≤ Real.arctan ((v - V₁) / V₂) :=
    Real.arctan_nonneg.mpr (div_nonneg (sub_nonneg.mpr hvV₁) hV₂.le)
  have harc_lt : Real.arctan ((v - V₁) / V₂) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hd_pos : 0 < ovmHeadwayArctan V₁ V₂ C₁ C₂ L_veh v := by
    have h1 : 0 ≤ Real.arctan ((v - V₁) / V₂) / C₁ := div_nonneg harc_nonneg hC₁.le
    have h2 : ovmHeadwayArctan V₁ V₂ C₁ C₂ L_veh v =
        Real.arctan ((v - V₁) / V₂) / C₁ + (C₂ / C₁ + L_veh) := by
      rw [ovmHeadwayArctan_apply]
      ring
    linarith
  have hd_le : ovmHeadwayArctan V₁ V₂ C₁ C₂ L_veh v ≤ M := by
    rw [ovmHeadwayArctan_apply]
    have hdiv : (Real.arctan ((v - V₁) / V₂) + C₂) / C₁ ≤ (Real.pi / 2 + C₂) / C₁ :=
      div_le_div_of_nonneg_right (by linarith) hC₁.le
    linarith
  rw [throughputOfHeadway_apply, show v * (T_green / M) = v * T_green / M by ring]
  exact div_le_div_of_nonneg_left (mul_nonneg hv0 hT.le) hd_pos hd_le

/-- Under the calibrated empirical OVM parameter setup and any $T_{\mathrm{Green}} > 0$, the passing
count computed from the literal `ovmHeadwayArctan` formula diverges to $+\infty$ as
$v \to +\infty$. -/
theorem tendsto_throughputOfHeadway_table2_ovmHeadwayArctan_atTop {T_green : ℝ}
    (hT : 0 < T_green) :
    Filter.Tendsto
      (throughputOfHeadway T_green
        (ovmHeadwayArctan table2V1 table2V2 table2C1 table2C2 table2Lveh))
      Filter.atTop Filter.atTop :=
  tendsto_throughputOfHeadway_ovmHeadwayArctan_atTop hT table2V2_pos table2C1_pos
    (add_pos (div_pos table2C2_pos table2C1_pos) table2Lveh_pos)

/-- Because `throughputOfHeadway` under `ovmHeadwayArctan` diverges to $+\infty$, it admits no
global maximizer on $[0, \infty)$ under the calibrated empirical OVM parameters for
$T_{\mathrm{Green}} > 0$. -/
theorem not_isMaxOn_throughputOfHeadway_table2_ovmHeadwayArctan {T_green : ℝ}
    (hT : 0 < T_green) (v_star : ℝ) :
    ¬ IsMaxOn
        (throughputOfHeadway T_green
          (ovmHeadwayArctan table2V1 table2V2 table2C1 table2C2 table2Lveh))
        (Set.Ici 0) v_star := by
  intro hmax
  let f := throughputOfHeadway T_green
    (ovmHeadwayArctan table2V1 table2V2 table2C1 table2C2 table2Lveh)
  have htend := tendsto_throughputOfHeadway_table2_ovmHeadwayArctan_atTop hT
  have hev : ∀ᶠ v in Filter.atTop, (0 : ℝ) ≤ v ∧ f v_star < f v :=
    (Filter.eventually_ge_atTop 0).and (htend.eventually (Filter.eventually_gt_atTop (f v_star)))
  obtain ⟨v, hv0, hgt⟩ := hev.exists
  exact (not_le_of_gt hgt) (isMaxOn_iff.mp hmax v hv0)

/-- Exact inverse-hyperbolic-tangent OVM equilibrium headway
$d_{\mathrm{eq}}(v) = \frac{1}{C_1}(\mathrm{artanh}(\frac{v - V_1}{V_2}) + C_2) + L_{\mathrm{veh}}$
for equilibrium velocities $v \in (V_1 - V_2, V_1 + V_2)$. -/
noncomputable def ovmEquilibriumHeadway (V₁ V₂ C₁ C₂ L_veh v : ℝ) : ℝ :=
  (Real.artanh ((v - V₁) / V₂) + C₂) / C₁ + L_veh

/-- Function-level unfolding of `ovmEquilibriumHeadway`. -/
theorem ovmEquilibriumHeadway_def (V₁ V₂ C₁ C₂ L_veh : ℝ) :
    ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh =
      fun v ↦ (Real.artanh ((v - V₁) / V₂) + C₂) / C₁ + L_veh := by rfl

@[simp, grind =]
theorem ovmEquilibriumHeadway_apply (V₁ V₂ C₁ C₂ L_veh v : ℝ) :
    ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v =
      (Real.artanh ((v - V₁) / V₂) + C₂) / C₁ + L_veh := by rfl

/-- For $V_2 > 0$, the normalized velocity $(v - V_1) / V_2$ lies in $(-1, 1)$ if and only if
$v \in (V_1 - V_2, V_1 + V_2)$. -/
theorem sub_div_mem_Ioo_neg_one_one_iff {V₁ V₂ v : ℝ} (hV₂ : 0 < V₂) :
    (v - V₁) / V₂ ∈ Set.Ioo (-1 : ℝ) 1 ↔ v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂) := by
  simp only [Set.mem_Ioo, lt_div_iff₀ hV₂, div_lt_iff₀ hV₂]
  constructor <;> intro h <;> constructor <;> linarith

/-- Exact bidirectional characterization of uniform-flow OVM equilibria: for $\kappa \neq 0$,
$V_2 > 0$, and $C_1 \neq 0$, a pair $(d, v) \in \mathbb{R}^2$ satisfies
`IsCarFollowingEquilibrium (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) d v` if and only if
$v \in (V_1 - V_2, V_1 + V_2)$ and $d = \mathrm{ovmEquilibriumHeadway}(v)$. -/
theorem isCarFollowingEquilibrium_ovm_iff {κ V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hκ : κ ≠ 0) (hV₂ : 0 < V₂) (hC₁ : C₁ ≠ 0) (d v : ℝ) :
    IsCarFollowingEquilibrium (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) d v ↔
      v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂) ∧ d = ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v := by
  rw [isCarFollowingEquilibrium_ovmCarFollowing_iff hκ]
  have hV₂' : V₂ ≠ 0 := hV₂.ne'
  constructor
  · intro hv_eq
    have hv_mem : v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂) := by
      rw [← hv_eq]
      exact ovmDesiredVelocity_mem_Ioo hV₂ C₁ C₂ L_veh d
    refine ⟨hv_mem, ?_⟩
    rw [ovmDesiredVelocity_apply] at hv_eq
    have htanh : Real.tanh (C₁ * (d - L_veh) - C₂) = (v - V₁) / V₂ := by
      apply eq_div_of_mul_eq hV₂'
      linarith
    have hartanh : C₁ * (d - L_veh) - C₂ = Real.artanh ((v - V₁) / V₂) := by
      rw [← htanh, Real.artanh_tanh]
    rw [ovmEquilibriumHeadway_apply]
    have hd_sub : d - L_veh = (Real.artanh ((v - V₁) / V₂) + C₂) / C₁ := by
      apply eq_div_of_mul_eq hC₁
      linarith
    linarith
  · rintro ⟨hv_mem, rfl⟩
    have hu : (v - V₁) / V₂ ∈ Set.Ioo (-1 : ℝ) 1 :=
      (sub_div_mem_Ioo_neg_one_one_iff hV₂).mpr hv_mem
    rw [ovmDesiredVelocity_apply, ovmEquilibriumHeadway_apply]
    have harg : C₁ * ((Real.artanh ((v - V₁) / V₂) + C₂) / C₁ + L_veh - L_veh) - C₂ =
        Real.artanh ((v - V₁) / V₂) := by
      field_simp
      ring
    rw [harg, Real.tanh_artanh hu]
    field_simp
    ring

/-- Strict monotonicity of `ovmEquilibriumHeadway` on $(V_1 - V_2, V_1 + V_2)$ when $V_2 > 0$ and
$C_1 > 0$. -/
theorem strictMonoOn_ovmEquilibriumHeadway {V₁ V₂ C₁ : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : 0 < C₁) (C₂ L_veh : ℝ) :
    StrictMonoOn (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh) (Set.Ioo (V₁ - V₂) (V₁ + V₂)) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  rw [ovmEquilibriumHeadway_apply, ovmEquilibriumHeadway_apply]
  have hu₁ : (v₁ - V₁) / V₂ ∈ Set.Ioo (-1 : ℝ) 1 :=
    (sub_div_mem_Ioo_neg_one_one_iff hV₂).mpr hv₁
  have hu₂ : (v₂ - V₁) / V₂ ∈ Set.Ioo (-1 : ℝ) 1 :=
    (sub_div_mem_Ioo_neg_one_one_iff hV₂).mpr hv₂
  have hdiv : (v₁ - V₁) / V₂ < (v₂ - V₁) / V₂ :=
    div_lt_div_of_pos_right (by linarith) hV₂
  have hartanh : Real.artanh ((v₁ - V₁) / V₂) < Real.artanh ((v₂ - V₁) / V₂) :=
    Real.strictMonoOn_artanh hu₁ hu₂ hdiv
  have hscaled : (Real.artanh ((v₁ - V₁) / V₂) + C₂) / C₁ <
      (Real.artanh ((v₂ - V₁) / V₂) + C₂) / C₁ :=
    div_lt_div_of_pos_right (by linarith) hC₁
  linarith

/-- Exact derivative of `ovmEquilibriumHeadway` at any velocity $v \in (V_1 - V_2, V_1 + V_2)$ when
$V_2 > 0$ and $C_1 \neq 0$:
$$d_{\mathrm{eq}}'(v) = \frac{1}{C_1 V_2 (1 - ((v - V_1)/V_2)^2)}.$$ -/
theorem hasDerivAt_ovmEquilibriumHeadway {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : C₁ ≠ 0) (hv : v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂)) :
    HasDerivAt (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh)
      (1 / (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2))) v := by
  rw [ovmEquilibriumHeadway_def]
  have hu : (v - V₁) / V₂ ∈ Set.Ioo (-1 : ℝ) 1 :=
    (sub_div_mem_Ioo_neg_one_one_iff hV₂).mpr hv
  have hV₂' : V₂ ≠ 0 := hV₂.ne'
  have hsech_pos : 0 < 1 - ((v - V₁) / V₂) ^ 2 := by nlinarith [hu.1, hu.2]
  have hsech : 1 - ((v - V₁) / V₂) ^ 2 ≠ 0 := hsech_pos.ne'
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - V₁) / V₂) (1 / V₂) v := by
    simpa using ((hasDerivAt_id v).sub_const V₁).div_const V₂
  have hart : HasDerivAt (fun y : ℝ ↦ Real.artanh ((y - V₁) / V₂))
      ((1 - ((v - V₁) / V₂) ^ 2)⁻¹ * (1 / V₂)) v :=
    hlin.artanh hu
  have htot : HasDerivAt (fun y : ℝ ↦ (Real.artanh ((y - V₁) / V₂) + C₂) / C₁ + L_veh)
      (((1 - ((v - V₁) / V₂) ^ 2)⁻¹ * (1 / V₂)) / C₁) v := by
    simpa using ((hart.add_const C₂).div_const C₁).add_const L_veh
  convert htot using 1
  field_simp

/-- `deriv` form of `hasDerivAt_ovmEquilibriumHeadway` on $(V_1 - V_2, V_1 + V_2)$. -/
theorem deriv_ovmEquilibriumHeadway {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : C₁ ≠ 0) (hv : v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂)) :
    deriv (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh) v =
      1 / (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2)) :=
  (hasDerivAt_ovmEquilibriumHeadway hV₂ hC₁ hv).deriv

/-- Differentiability of `ovmEquilibriumHeadway` at every $v \in (V_1 - V_2, V_1 + V_2)$ when
$V_2 > 0$ and $C_1 \neq 0$. -/
theorem differentiableAt_ovmEquilibriumHeadway {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : C₁ ≠ 0) (hv : v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂)) :
    DifferentiableAt ℝ (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh) v :=
  (hasDerivAt_ovmEquilibriumHeadway hV₂ hC₁ hv).differentiableAt

/-- Continuity of `ovmEquilibriumHeadway` on $(V_1 - V_2, V_1 + V_2)$ when $V_2 > 0$ and
$C_1 \neq 0$. -/
theorem continuousOn_ovmEquilibriumHeadway {V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : C₁ ≠ 0) :
    ContinuousOn (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh) (Set.Ioo (V₁ - V₂) (V₁ + V₂)) :=
  fun _ hv ↦ (differentiableAt_ovmEquilibriumHeadway hV₂ hC₁ hv).continuousAt.continuousWithinAt

/-- Strict positivity of `ovmEquilibriumHeadway` across the entire nonnegative equilibrium speed
domain $[0, V_1 + V_2)$ when $0 \le V_1 < V_2$, $C_1 > 0$, and the standstill equilibrium headway
$(\mathrm{artanh}(-V_1 / V_2) + C_2) / C_1 + L_{\mathrm{veh}}$ is strictly positive. -/
theorem ovmEquilibriumHeadway_pos {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₁ : 0 ≤ V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh)
    (hv : v ∈ Set.Ico 0 (V₁ + V₂)) :
    0 < ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v := by
  have hV₂ : 0 < V₂ := lt_of_le_of_lt hV₁ hV₁₂
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂) := ⟨by linarith, by linarith⟩
  have hv_mem : v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂) := ⟨by linarith [hv.1], hv.2⟩
  have h0_eq : ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh 0 =
      (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh := by
    rw [ovmEquilibriumHeadway_apply, zero_sub]
  have hle : ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh 0 ≤
      ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v :=
    (strictMonoOn_ovmEquilibriumHeadway hV₂ hC₁ C₂ L_veh).monotoneOn h0_mem hv_mem hv.1
  linarith

private lemma tendsto_artanh_nhdsLT_one :
    Filter.Tendsto Real.artanh (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hsub : Filter.Tendsto (fun x : ℝ ↦ 1 - x)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun x : ℝ ↦ (1 : ℝ) - x) := by fun_prop
      have ht : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) - x)
          (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 : ℝ) - 1)) :=
        (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      rwa [sub_self] at ht
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
      simpa using hx
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (1 - x)⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hquot : Filter.Tendsto (fun x : ℝ ↦ (1 + x) / (1 - x))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    rw [div_eq_mul_inv]
    nlinarith [hx.1, inv_pos.mpr h1x]
  have hlog : Filter.Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_log_atTop.comp hquot)
  refine hlog.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
  exact (Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx)).symm

/-- As $v \to (V_1 + V_2)^-$, the OVM equilibrium headway `ovmEquilibriumHeadway` diverges to
$+\infty$ whenever $V_2 > 0$ and $C_1 > 0$. -/
theorem tendsto_ovmEquilibriumHeadway_atTop {V₁ V₂ C₁ : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : 0 < C₁) (C₂ L_veh : ℝ) :
    Filter.Tendsto (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh)
      (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) Filter.atTop := by
  have harg : Filter.Tendsto (fun v : ℝ ↦ (v - V₁) / V₂)
      (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun v : ℝ ↦ (v - V₁) / V₂) := by fun_prop
      have ht : Filter.Tendsto (fun v : ℝ ↦ (v - V₁) / V₂)
          (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) (nhds ((V₁ + V₂ - V₁) / V₂)) :=
        (hcont.tendsto (V₁ + V₂)).mono_left nhdsWithin_le_nhds
      rwa [add_sub_cancel_left, div_self hV₂.ne'] at ht
    · filter_upwards [self_mem_nhdsWithin] with v (hv : v < V₁ + V₂)
      rw [Set.mem_Iio, div_lt_one hV₂]
      linarith
  have hart : Filter.Tendsto (fun v : ℝ ↦ Real.artanh ((v - V₁) / V₂))
      (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) Filter.atTop :=
    tendsto_artanh_nhdsLT_one.comp harg
  have hdiv : Filter.Tendsto (fun v : ℝ ↦ (Real.artanh ((v - V₁) / V₂) + C₂) / C₁)
      (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) Filter.atTop :=
    (hart.atTop_add tendsto_const_nhds).atTop_div_const hC₁
  rw [ovmEquilibriumHeadway_def]
  exact hdiv.atTop_add tendsto_const_nhds

/-! ### 4. Existence, uniqueness, and unimodality of the optimal OVM velocity -/

/-- First-order stationarity numerator $g(v) = d_{\mathrm{eq}}(v) - d_{\mathrm{eq}}'(v) v$ for OVM:
$$g(v) = d_{\mathrm{eq}}(v) - \frac{v}{C_1 V_2 (1 - ((v - V_1)/V_2)^2)}.$$ -/
noncomputable def ovmStationarityGap (V₁ V₂ C₁ C₂ L_veh v : ℝ) : ℝ :=
  ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v -
    v / (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2))

/-- Definitional unfolding of `ovmStationarityGap` in terms of `ovmEquilibriumHeadway`. -/
theorem ovmStationarityGap_def (V₁ V₂ C₁ C₂ L_veh v : ℝ) :
    ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v =
      ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v -
        v / (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2)) := by rfl

@[simp, grind =]
theorem ovmStationarityGap_apply (V₁ V₂ C₁ C₂ L_veh v : ℝ) :
    ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v =
      (Real.artanh ((v - V₁) / V₂) + C₂) / C₁ + L_veh -
        v / (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2)) := by rfl

/-- On $(V_1 - V_2, V_1 + V_2)$, `ovmStationarityGap` coincides with the stationarity expression
$d_{\mathrm{eq}}(v) - d_{\mathrm{eq}}'(v) v$. -/
theorem ovmStationarityGap_eq_sub_deriv {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : C₁ ≠ 0) (hv : v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂)) :
    ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v =
      ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v -
        deriv (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh) v * v := by
  rw [ovmStationarityGap_def, deriv_ovmEquilibriumHeadway hV₂ hC₁ hv]
  ring

/-- At $v = V_1$, `ovmStationarityGap` simplifies to
$C_2 / C_1 + L_{\mathrm{veh}} - V_1 / (C_1 V_2)$. -/
theorem ovmStationarityGap_at_V1 (V₁ V₂ C₁ C₂ L_veh : ℝ) :
    ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁ =
      C₂ / C₁ + L_veh - V₁ / (C₁ * V₂) := by
  simp only [ovmStationarityGap_apply, sub_self, zero_div, Real.artanh_zero, zero_add,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one]

/-- Exact derivative of `throughputOfHeadway` for `ovmEquilibriumHeadway` expressed directly via
`ovmStationarityGap`. -/
theorem hasDerivAt_throughputOfHeadway_ovm (T_green : ℝ) {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : C₁ ≠ 0) (hv : v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂))
    (hne : ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v ≠ 0) :
    HasDerivAt
      (throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh))
      (T_green * ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v /
        ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v ^ 2) v := by
  have hd := hasDerivAt_ovmEquilibriumHeadway (C₂ := C₂) (L_veh := L_veh) hV₂ hC₁ hv
  convert hasDerivAt_throughputOfHeadway T_green hd hne using 1
  rw [ovmStationarityGap_def]
  ring

/-- Exact derivative of `ovmStationarityGap` on $(V_1 - V_2, V_1 + V_2)$:
$$g'(v) = -v d_{\mathrm{eq}}''(v) =
  \frac{-2 v (v - V_1)}{C_1 V_2^3 (1 - ((v - V_1)/V_2)^2)^2}.$$ -/
theorem hasDerivAt_ovmStationarityGap {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : C₁ ≠ 0) (hv : v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂)) :
    HasDerivAt (ovmStationarityGap V₁ V₂ C₁ C₂ L_veh)
      (-2 * v * (v - V₁) / (C₁ * V₂ ^ 3 * (1 - ((v - V₁) / V₂) ^ 2) ^ 2)) v := by
  have hu : (v - V₁) / V₂ ∈ Set.Ioo (-1 : ℝ) 1 :=
    (sub_div_mem_Ioo_neg_one_one_iff hV₂).mpr hv
  have hV₂' : V₂ ≠ 0 := hV₂.ne'
  have hsech_pos : 0 < 1 - ((v - V₁) / V₂) ^ 2 := by nlinarith [hu.1, hu.2]
  have hsech : 1 - ((v - V₁) / V₂) ^ 2 ≠ 0 := hsech_pos.ne'
  have hd_eq := hasDerivAt_ovmEquilibriumHeadway (C₂ := C₂) (L_veh := L_veh) hV₂ hC₁ hv
  have hlin : HasDerivAt (fun w : ℝ ↦ (w - V₁) / V₂) (1 / V₂) v := by
    simpa using ((hasDerivAt_id v).sub_const V₁).div_const V₂
  have hsq := (hasDerivAt_pow 2 ((v - V₁) / V₂)).comp v hlin
  have hden := ((hasDerivAt_const v (1 : ℝ)).sub hsq).const_mul (C₁ * V₂)
  have hden_ne : C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hC₁ hV₂') hsech
  have hquot := (hasDerivAt_id v).fun_div hden (by dsimp; exact hden_ne)
  have hraw := (hd_eq.sub hquot).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (ovmStationarityGap_def V₁ V₂ C₁ C₂ L_veh))
  convert hraw using 1
  simp only [Pi.sub_apply, Function.comp_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Continuity of `ovmStationarityGap` on $(V_1 - V_2, V_1 + V_2)$ when $V_2 > 0$ and
$C_1 \neq 0$. -/
theorem continuousOn_ovmStationarityGap {V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : C₁ ≠ 0) :
    ContinuousOn (ovmStationarityGap V₁ V₂ C₁ C₂ L_veh) (Set.Ioo (V₁ - V₂) (V₁ + V₂)) :=
  fun _ hv ↦ (hasDerivAt_ovmStationarityGap hV₂ hC₁ hv).continuousAt.continuousWithinAt

/-- On $[0, V_1]$ (where $d_{\mathrm{eq}}'' < 0$ on $(0, V_1)$), `ovmStationarityGap` is strictly
increasing when $0 < V_1 < V_2$ and $C_1 > 0$. -/
theorem strictMonoOn_ovmStationarityGap_Icc {V₁ V₂ C₁ : ℝ}
    (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁) (C₂ L_veh : ℝ) :
    StrictMonoOn (ovmStationarityGap V₁ V₂ C₁ C₂ L_veh) (Set.Icc 0 V₁) := by
  have hV₂ : 0 < V₂ := lt_trans hV₁ hV₁₂
  have hsub : Set.Icc 0 V₁ ⊆ Set.Ioo (V₁ - V₂) (V₁ + V₂) :=
    fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 V₁)
    ((continuousOn_ovmStationarityGap hV₂ hC₁.ne').mono hsub) ?_
  rw [interior_Icc]
  intro v hv
  have hv_mem : v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂) := hsub (Set.Ioo_subset_Icc_self hv)
  have hu : (v - V₁) / V₂ ∈ Set.Ioo (-1 : ℝ) 1 :=
    (sub_div_mem_Ioo_neg_one_one_iff hV₂).mpr hv_mem
  rw [(hasDerivAt_ovmStationarityGap hV₂ hC₁.ne' hv_mem).deriv]
  have hnum : 0 < -2 * v * (v - V₁) := by nlinarith [hv.1, hv.2]
  have hsech : 0 < 1 - ((v - V₁) / V₂) ^ 2 := by nlinarith [hu.1, hu.2]
  have hden : 0 < C₁ * V₂ ^ 3 * (1 - ((v - V₁) / V₂) ^ 2) ^ 2 := by positivity
  exact div_pos hnum hden

/-- Strict positivity of `ovmStationarityGap` on $[0, V_1]$ whenever $0 < V_1 < V_2$, $C_1 > 0$,
and the standstill equilibrium headway
$(\mathrm{artanh}(-V_1 / V_2) + C_2) / C_1 + L_{\mathrm{veh}}$ is strictly positive. -/
theorem ovmStationarityGap_pos_of_mem_Icc {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh)
    (hv : v ∈ Set.Icc 0 V₁) :
    0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v := by
  have hg₀ : ovmStationarityGap V₁ V₂ C₁ C₂ L_veh 0 =
      (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh := by
    simp [ovmStationarityGap_apply]
  have hle : ovmStationarityGap V₁ V₂ C₁ C₂ L_veh 0 ≤
      ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v :=
    (strictMonoOn_ovmStationarityGap_Icc hV₁ hV₁₂ hC₁ C₂ L_veh).monotoneOn
      ⟨le_rfl, hV₁.le⟩ hv hv.1
  linarith

/-- In particular, positivity of the standstill OVM headway with $0 < V_1 < V_2$ and $C_1 > 0$
automatically forces $0 < \mathrm{ovmStationarityGap}(V_1)$, i.e.
$V_1 / (C_1 V_2) < C_2 / C_1 + L_{\mathrm{veh}}$. -/
theorem ovmStationarityGap_V1_pos {V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh) :
    0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁ :=
  ovmStationarityGap_pos_of_mem_Icc hV₁ hV₁₂ hC₁ hd₀ ⟨hV₁.le, le_rfl⟩

/-- On $[V_1, V_1 + V_2)$, `ovmStationarityGap` is strictly decreasing when $V_1 \ge 0$, $V_2 > 0$,
and $C_1 > 0$. -/
theorem strictAntiOn_ovmStationarityGap_Ico {V₁ V₂ C₁ : ℝ}
    (hV₁ : 0 ≤ V₁) (hV₂ : 0 < V₂) (hC₁ : 0 < C₁) (C₂ L_veh : ℝ) :
    StrictAntiOn (ovmStationarityGap V₁ V₂ C₁ C₂ L_veh) (Set.Ico V₁ (V₁ + V₂)) := by
  have hsub : Set.Ico V₁ (V₁ + V₂) ⊆ Set.Ioo (V₁ - V₂) (V₁ + V₂) :=
    fun v hv ↦ ⟨by linarith [hv.1], hv.2⟩
  refine strictAntiOn_of_deriv_neg (convex_Ico V₁ (V₁ + V₂))
    ((continuousOn_ovmStationarityGap hV₂ hC₁.ne').mono hsub) ?_
  rw [interior_Ico]
  intro v hv
  have hv_mem : v ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂) := hsub (Set.Ioo_subset_Ico_self hv)
  have hu : (v - V₁) / V₂ ∈ Set.Ioo (-1 : ℝ) 1 :=
    (sub_div_mem_Ioo_neg_one_one_iff hV₂).mpr hv_mem
  rw [(hasDerivAt_ovmStationarityGap hV₂ hC₁.ne' hv_mem).deriv]
  have hnum : -2 * v * (v - V₁) < 0 := by nlinarith [hV₁, hv.1]
  have hsech : 0 < 1 - ((v - V₁) / V₂) ^ 2 := by nlinarith [hu.1, hu.2]
  have hden : 0 < C₁ * V₂ ^ 3 * (1 - ((v - V₁) / V₂) ^ 2) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- Rational upper bound on `ovmStationarityGap` across $[V_1, V_1 + V_2)$ derived from
$\mathrm{artanh}(u) \le u / (1 - u^2)$:
$$g(v) \le \frac{C_2}{C_1} + L_{\mathrm{veh}} - \frac{V_1}{C_1 V_2 (1 - ((v - V_1)/V_2)^2)}.$$ -/
theorem ovmStationarityGap_le_of_mem_Ico {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : 0 < C₁) (hv : v ∈ Set.Ico V₁ (V₁ + V₂)) :
    ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v ≤
      C₂ / C₁ + L_veh - V₁ / (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2)) := by
  let u : ℝ := (v - V₁) / V₂
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hv.1) hV₂.le
  have hu1 : u < 1 := (div_lt_one hV₂).mpr (by linarith [hv.2])
  have hsech : 0 < 1 - u ^ 2 := by nlinarith
  have hart : Real.artanh u ≤ u / (1 - u ^ 2) :=
    Real.artanh_le_self_div_one_sub_sq hu0 hu1
  have hdiv : (Real.artanh u + C₂) / C₁ ≤ (u / (1 - u ^ 2) + C₂) / C₁ :=
    div_le_div_of_nonneg_right (by linarith) hC₁.le
  have halg : (u / (1 - u ^ 2) + C₂) / C₁ + L_veh - v / (C₁ * V₂ * (1 - u ^ 2)) =
      C₂ / C₁ + L_veh - V₁ / (C₁ * V₂ * (1 - u ^ 2)) := by
    have hV₂' : V₂ ≠ 0 := hV₂.ne'
    have hC₁' : C₁ ≠ 0 := hC₁.ne'
    have hsech' : 1 - u ^ 2 ≠ 0 := hsech.ne'
    simp only [u] at hsech' ⊢
    field_simp
    ring
  rw [ovmStationarityGap_apply]
  change (Real.artanh u + C₂) / C₁ + L_veh - v / (C₁ * V₂ * (1 - u ^ 2)) ≤
    C₂ / C₁ + L_veh - V₁ / (C₁ * V₂ * (1 - u ^ 2))
  linarith

/-- Rational lower bound on `ovmStationarityGap` across $[V_1, V_1 + V_2)$ derived from
$u \le \mathrm{artanh}(u)$:
$$\frac{(v - V_1)/V_2 + C_2}{C_1} + L_{\mathrm{veh}} -
  \frac{v}{C_1 V_2 (1 - ((v - V_1)/V_2)^2)} \le g(v).$$ -/
theorem le_ovmStationarityGap_of_mem_Ico {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : 0 < C₁) (hv : v ∈ Set.Ico V₁ (V₁ + V₂)) :
    ((v - V₁) / V₂ + C₂) / C₁ + L_veh - v / (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2)) ≤
      ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v := by
  have hu0 : 0 ≤ (v - V₁) / V₂ := div_nonneg (sub_nonneg.mpr hv.1) hV₂.le
  have hu1 : (v - V₁) / V₂ < 1 := (div_lt_one hV₂).mpr (by linarith [hv.2])
  have hart : (v - V₁) / V₂ ≤ Real.artanh ((v - V₁) / V₂) :=
    Real.self_le_artanh hu0 hu1
  have hdiv : ((v - V₁) / V₂ + C₂) / C₁ ≤ (Real.artanh ((v - V₁) / V₂) + C₂) / C₁ :=
    div_le_div_of_nonneg_right (by linarith) hC₁.le
  rw [ovmStationarityGap_apply]
  linarith

/-- As $v \to (V_1 + V_2)^-$, `ovmStationarityGap` diverges to $-\infty$ whenever $V_1 > 0$,
$V_2 > 0$, and $C_1 > 0$. -/
theorem tendsto_ovmStationarityGap_atBot {V₁ V₂ C₁ : ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hC₁ : 0 < C₁) (C₂ L_veh : ℝ) :
    Filter.Tendsto (ovmStationarityGap V₁ V₂ C₁ C₂ L_veh)
      (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) Filter.atBot := by
  have hden : Filter.Tendsto (fun v : ℝ ↦ C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2))
      (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun v : ℝ ↦ C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2)) := by fun_prop
      have ht : Filter.Tendsto (fun v : ℝ ↦ C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2))
          (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂)))
          (nhds (C₁ * V₂ * (1 - ((V₁ + V₂ - V₁) / V₂) ^ 2))) :=
        (hcont.tendsto (V₁ + V₂)).mono_left nhdsWithin_le_nhds
      rwa [add_sub_cancel_left, div_self hV₂.ne', one_pow, sub_self, mul_zero] at ht
    · filter_upwards [Ioo_mem_nhdsLT (by linarith : V₁ - V₂ < V₁ + V₂)] with v hv
      have hu : (v - V₁) / V₂ ∈ Set.Ioo (-1 : ℝ) 1 :=
        (sub_div_mem_Ioo_neg_one_one_iff hV₂).mpr hv
      have hsech : 0 < 1 - ((v - V₁) / V₂) ^ 2 := by nlinarith [hu.1, hu.2]
      exact Set.mem_Ioi.mpr (by positivity)
  have hinv : Filter.Tendsto (fun v : ℝ ↦ (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2))⁻¹)
      (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hpole : Filter.Tendsto (fun v : ℝ ↦ V₁ / (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2)))
      (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) Filter.atTop := by
    simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hV₁ hinv
  have hneg : Filter.Tendsto (fun v : ℝ ↦ -(V₁ / (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2))))
      (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hpole
  have hmaj : Filter.Tendsto
      (fun v : ℝ ↦ C₂ / C₁ + L_veh - V₁ / (C₁ * V₂ * (1 - ((v - V₁) / V₂) ^ 2)))
      (nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂))) Filter.atBot := by
    simpa only [sub_eq_add_neg] using
      (tendsto_const_nhds (x := C₂ / C₁ + L_veh)).add_atBot hneg
  refine Filter.tendsto_atBot_mono' _ ?_ hmaj
  filter_upwards [Ioo_mem_nhdsLT (by linarith : V₁ < V₁ + V₂)] with v hv
  exact ovmStationarityGap_le_of_mem_Ico hV₂ hC₁ (Set.Ioo_subset_Ico_self hv)

/-- Existence and uniqueness of the root $v^* \in (V_1, V_1 + V_2)$ of `ovmStationarityGap` when
$V_1 > 0$, $V_2 > 0$, $C_1 > 0$, and `0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁`. -/
theorem existsUnique_ovmStationarityGap_eq_zero {V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hC₁ : 0 < C₁)
    (hgV₁ : 0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁) :
    ∃! v_star : ℝ, v_star ∈ Set.Ioo V₁ (V₁ + V₂) ∧
      ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v_star = 0 := by
  let g := ovmStationarityGap V₁ V₂ C₁ C₂ L_veh
  have htend := tendsto_ovmStationarityGap_atBot hV₁ hV₂ hC₁ C₂ L_veh
  have hev : ∀ᶠ v in nhdsWithin (V₁ + V₂) (Set.Iio (V₁ + V₂)),
      v ∈ Set.Ioo V₁ (V₁ + V₂) ∧ g v < 0 := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : V₁ < V₁ + V₂),
      htend.eventually (Filter.eventually_lt_atBot 0)] with v hv₁ hv₂
    exact ⟨hv₁, hv₂⟩
  obtain ⟨v₁, hv₁_mem, hv₁_neg⟩ := hev.exists
  have hsub : Set.Icc V₁ v₁ ⊆ Set.Ioo (V₁ - V₂) (V₁ + V₂) :=
    fun v hv ↦ ⟨by linarith [hv.1], lt_of_le_of_lt hv.2 hv₁_mem.2⟩
  have hcont : ContinuousOn g (Set.Icc V₁ v₁) :=
    (continuousOn_ovmStationarityGap hV₂ hC₁.ne').mono hsub
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (g v₁) (g V₁) := ⟨hv₁_neg, hgV₁⟩
  obtain ⟨v_star, hv_star_Ioo, hv_star_eq⟩ :=
    intermediate_value_Ioo' hv₁_mem.1.le hcont h0_mem
  have hv_star_mem : v_star ∈ Set.Ioo V₁ (V₁ + V₂) :=
    ⟨hv_star_Ioo.1, lt_trans hv_star_Ioo.2 hv₁_mem.2⟩
  refine ⟨v_star, ⟨hv_star_mem, hv_star_eq⟩, ?_⟩
  rintro w ⟨hw_mem, hw_eq⟩
  exact (strictAntiOn_ovmStationarityGap_Ico hV₁.le hV₂ hC₁ C₂ L_veh).injOn
    (Set.Ioo_subset_Ico_self hw_mem) (Set.Ioo_subset_Ico_self hv_star_mem)
    (hw_eq.trans hv_star_eq.symm)

/-- Optimal OVM equilibrium velocity $v^*$: the unique root of `ovmStationarityGap` in
$(V_1, V_1 + V_2)$ when such a unique root exists, and $V_1$ otherwise. -/
noncomputable def ovmOptimalVelocity (V₁ V₂ C₁ C₂ L_veh : ℝ) : ℝ :=
  let d := Classical.propDecidable
    (∃! v_star : ℝ, v_star ∈ Set.Ioo V₁ (V₁ + V₂) ∧
      ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v_star = 0)
  @dite ℝ _ d (fun h ↦ h.choose) (fun _ ↦ V₁)

/-- Definitional unfolding of `ovmOptimalVelocity`. -/
theorem ovmOptimalVelocity_def (V₁ V₂ C₁ C₂ L_veh : ℝ) :
    ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh =
      @dite ℝ _ (Classical.propDecidable
        (∃! v_star : ℝ, v_star ∈ Set.Ioo V₁ (V₁ + V₂) ∧
          ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v_star = 0))
        (fun h ↦ h.choose) (fun _ ↦ V₁) := by rfl

/-- Fallback value of `ovmOptimalVelocity` when $(V_1, V_1 + V_2)$ admits no unique stationarity
root. -/
theorem ovmOptimalVelocity_of_not_existsUnique {V₁ V₂ C₁ C₂ L_veh : ℝ}
    (h : ¬ ∃! v_star : ℝ, v_star ∈ Set.Ioo V₁ (V₁ + V₂) ∧
      ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v_star = 0) :
    ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh = V₁ := by
  rw [ovmOptimalVelocity_def]
  cases Classical.propDecidable
      (∃! v_star : ℝ, v_star ∈ Set.Ioo V₁ (V₁ + V₂) ∧
        ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v_star = 0) with
  | isFalse _ => rfl
  | isTrue hex => exact absurd hex h

/-- Specification of `ovmOptimalVelocity`: when $V_1 > 0$, $V_2 > 0$, $C_1 > 0$, and
`0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁`, `ovmOptimalVelocity` lies in $(V_1, V_1 + V_2)$ and
annihilates `ovmStationarityGap`. -/
theorem ovmOptimalVelocity_spec {V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hC₁ : 0 < C₁)
    (hgV₁ : 0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁) :
    ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh ∈ Set.Ioo V₁ (V₁ + V₂) ∧
      ovmStationarityGap V₁ V₂ C₁ C₂ L_veh (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh) = 0 := by
  have hex := existsUnique_ovmStationarityGap_eq_zero hV₁ hV₂ hC₁ hgV₁
  rw [ovmOptimalVelocity_def]
  cases Classical.propDecidable
      (∃! v_star : ℝ, v_star ∈ Set.Ioo V₁ (V₁ + V₂) ∧
        ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v_star = 0) with
  | isFalse hnot => exact absurd hex hnot
  | isTrue h => exact h.choose_spec.1

/-- Membership `ovmOptimalVelocity ∈ (V₁, V₁ + V₂)` under $V_1 > 0$, $V_2 > 0$, $C_1 > 0$, and
positive stationarity gap at $V_1$. -/
theorem ovmOptimalVelocity_mem_Ioo {V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hC₁ : 0 < C₁)
    (hgV₁ : 0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁) :
    ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh ∈ Set.Ioo V₁ (V₁ + V₂) :=
  (ovmOptimalVelocity_spec hV₁ hV₂ hC₁ hgV₁).1

/-- Stationarity equation `ovmStationarityGap ... (ovmOptimalVelocity ...) = 0` under $V_1 > 0$,
$V_2 > 0$, $C_1 > 0$, and positive stationarity gap at $V_1$. -/
theorem ovmStationarityGap_ovmOptimalVelocity {V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hC₁ : 0 < C₁)
    (hgV₁ : 0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁) :
    ovmStationarityGap V₁ V₂ C₁ C₂ L_veh (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh) = 0 :=
  (ovmOptimalVelocity_spec hV₁ hV₂ hC₁ hgV₁).2

/-- Uniqueness characterization of `ovmOptimalVelocity` on $[V_1, V_1 + V_2)$: for $V_1 > 0$,
$V_2 > 0$, $C_1 > 0$, and positive stationarity gap at $V_1$, a point $v \in [V_1, V_1 + V_2)$
annihilates `ovmStationarityGap` if and only if $v = \mathrm{ovmOptimalVelocity}$. -/
theorem ovmStationarityGap_eq_zero_iff_on_Ico {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hC₁ : 0 < C₁)
    (hgV₁ : 0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁)
    (hv : v ∈ Set.Ico V₁ (V₁ + V₂)) :
    ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v = 0 ↔
      v = ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh := by
  have hmem := ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁
  have hzero := ovmStationarityGap_ovmOptimalVelocity hV₁ hV₂ hC₁ hgV₁
  refine ⟨fun hv0 ↦ ?_, fun hveq ↦ hveq ▸ hzero⟩
  exact (strictAntiOn_ovmStationarityGap_Ico hV₁.le hV₂ hC₁ C₂ L_veh).injOn
    hv (Set.Ioo_subset_Ico_self hmem) (hv0.trans hzero.symm)

/-- Monotone sign comparison on $[V_1, V_1 + V_2)$: if $v \in [V_1, V_1 + V_2)$ satisfies
`0 < ovmStationarityGap ... v`, then $v < \mathrm{ovmOptimalVelocity}$; if
`ovmStationarityGap ... v < 0`, then $\mathrm{ovmOptimalVelocity} < v$. -/
theorem lt_ovmOptimalVelocity_iff_ovmStationarityGap_pos {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hC₁ : 0 < C₁)
    (hgV₁ : 0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁)
    (hv : v ∈ Set.Ico V₁ (V₁ + V₂)) :
    v < ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh ↔
      0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v := by
  have hmem : ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh ∈ Set.Ico V₁ (V₁ + V₂) :=
    Set.Ioo_subset_Ico_self (ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁)
  have hzero := ovmStationarityGap_ovmOptimalVelocity hV₁ hV₂ hC₁ hgV₁
  have hanti := strictAntiOn_ovmStationarityGap_Ico hV₁.le hV₂ hC₁ C₂ L_veh
  rw [← hzero]
  exact ⟨fun hlt ↦ hanti hv hmem hlt, fun hgt ↦ by
    by_contra hle
    have hge : ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v ≤
        ovmStationarityGap V₁ V₂ C₁ C₂ L_veh (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh) :=
      hanti.antitoneOn hmem hv (not_lt.mp hle)
    linarith⟩

/-- Symmetric upper bound criterion: for $v \in [V_1, V_1 + V_2)$,
$\mathrm{ovmOptimalVelocity} < v \iff \mathrm{ovmStationarityGap}(v) < 0$. -/
theorem ovmOptimalVelocity_lt_iff_ovmStationarityGap_neg {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hC₁ : 0 < C₁)
    (hgV₁ : 0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh V₁)
    (hv : v ∈ Set.Ico V₁ (V₁ + V₂)) :
    ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh < v ↔
      ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v < 0 := by
  have hmem : ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh ∈ Set.Ico V₁ (V₁ + V₂) :=
    Set.Ioo_subset_Ico_self (ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁)
  have hzero := ovmStationarityGap_ovmOptimalVelocity hV₁ hV₂ hC₁ hgV₁
  have hanti := strictAntiOn_ovmStationarityGap_Ico hV₁.le hV₂ hC₁ C₂ L_veh
  rw [← hzero]
  exact ⟨fun hlt ↦ hanti hmem hv hlt, fun hlt ↦ by
    by_contra hle
    have hge : ovmStationarityGap V₁ V₂ C₁ C₂ L_veh (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh) ≤
        ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v :=
      hanti.antitoneOn hv hmem (not_lt.mp hle)
    linarith⟩

/-- Sign of `ovmStationarityGap` below `ovmOptimalVelocity`: on $[0, v^*)$,
`0 < ovmStationarityGap ... v` whenever $0 < V_1 < V_2$, $C_1 > 0$, and standstill headway is
positive. -/
theorem ovmStationarityGap_pos_of_mem_Ico_ovmOptimalVelocity {V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh)
    (hv : v ∈ Set.Ico 0 (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh)) :
    0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v := by
  rcases le_or_gt v V₁ with hvV₁ | hvV₁
  · exact ovmStationarityGap_pos_of_mem_Icc hV₁ hV₁₂ hC₁ hd₀ ⟨hv.1, hvV₁⟩
  · have hV₂ : 0 < V₂ := lt_trans hV₁ hV₁₂
    have hgV₁ := ovmStationarityGap_V1_pos hV₁ hV₁₂ hC₁ hd₀
    have hvstar := ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁
    have hv_Ico : v ∈ Set.Ico V₁ (V₁ + V₂) := ⟨hvV₁.le, lt_trans hv.2 hvstar.2⟩
    exact (lt_ovmOptimalVelocity_iff_ovmStationarityGap_pos hV₁ hV₂ hC₁ hgV₁ hv_Ico).mp hv.2

/-- Strict monotonicity of OVM green-phase throughput on $[0, v^*]$ for every
$T_{\mathrm{Green}} > 0$ when $0 < V_1 < V_2$, $C_1 > 0$, and standstill equilibrium headway is
strictly positive. -/
theorem strictMonoOn_throughputOfHeadway_ovm_Icc {T_green V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hT : 0 < T_green) (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh) :
    StrictMonoOn
      (throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh))
      (Set.Icc 0 (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh)) := by
  let v_star := ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh
  have hV₂ : 0 < V₂ := lt_trans hV₁ hV₁₂
  have hgV₁ := ovmStationarityGap_V1_pos hV₁ hV₁₂ hC₁ hd₀
  have hv_star : v_star ∈ Set.Ioo V₁ (V₁ + V₂) := ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁
  have hsub_Ico : Set.Icc 0 v_star ⊆ Set.Ico 0 (V₁ + V₂) :=
    fun v hv ↦ ⟨hv.1, lt_of_le_of_lt hv.2 hv_star.2⟩
  have hsub_Ioo : Set.Icc 0 v_star ⊆ Set.Ioo (V₁ - V₂) (V₁ + V₂) :=
    fun v hv ↦ ⟨by linarith [hv.1], lt_of_le_of_lt hv.2 hv_star.2⟩
  have hcont_d : ContinuousOn (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh) (Set.Icc 0 v_star) :=
    (continuousOn_ovmEquilibriumHeadway hV₂ hC₁.ne').mono hsub_Ioo
  have hcont : ContinuousOn
      (throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh))
      (Set.Icc 0 v_star) := by
    rw [throughputOfHeadway_def]
    exact (continuousOn_id.mul continuousOn_const).div hcont_d fun v hv ↦
      (ovmEquilibriumHeadway_pos hV₁.le hV₁₂ hC₁ hd₀ (hsub_Ico hv)).ne'
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 v_star) hcont ?_
  rw [interior_Icc]
  intro v hv
  have hd_pos : 0 < ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v :=
    ovmEquilibriumHeadway_pos hV₁.le hV₁₂ hC₁ hd₀ (hsub_Ico (Set.Ioo_subset_Icc_self hv))
  have hg_pos : 0 < ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v :=
    ovmStationarityGap_pos_of_mem_Ico_ovmOptimalVelocity hV₁ hV₁₂ hC₁ hd₀
      (Set.Ioo_subset_Ico_self hv)
  have hder := hasDerivAt_throughputOfHeadway_ovm T_green hV₂ hC₁.ne'
    (hsub_Ioo (Set.Ioo_subset_Icc_self hv)) hd_pos.ne'
  rw [hder.deriv]
  exact div_pos (mul_pos hT hg_pos) (sq_pos_of_pos hd_pos)

/-- In particular, OVM green-phase throughput is strictly increasing on $[0, V_1]$ for every
$T_{\mathrm{Green}} > 0$. -/
theorem strictMonoOn_throughputOfHeadway_ovm_Icc_V1 {T_green V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hT : 0 < T_green) (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh) :
    StrictMonoOn
      (throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh))
      (Set.Icc 0 V₁) := by
  have hV₂ : 0 < V₂ := lt_trans hV₁ hV₁₂
  have hgV₁ := ovmStationarityGap_V1_pos hV₁ hV₁₂ hC₁ hd₀
  have hv_star := ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁
  exact (strictMonoOn_throughputOfHeadway_ovm_Icc hT hV₁ hV₁₂ hC₁ hd₀).mono
    fun v hv ↦ ⟨hv.1, le_trans hv.2 hv_star.1.le⟩

/-- Strict antitonicity of OVM green-phase throughput on $[v^*, V_1 + V_2)$ for every
$T_{\mathrm{Green}} > 0$ when $0 < V_1 < V_2$, $C_1 > 0$, and standstill equilibrium headway is
strictly positive. -/
theorem strictAntiOn_throughputOfHeadway_ovm_Ico {T_green V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hT : 0 < T_green) (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh) :
    StrictAntiOn
      (throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh))
      (Set.Ico (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh) (V₁ + V₂)) := by
  let v_star := ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh
  have hV₂ : 0 < V₂ := lt_trans hV₁ hV₁₂
  have hgV₁ := ovmStationarityGap_V1_pos hV₁ hV₁₂ hC₁ hd₀
  have hv_star : v_star ∈ Set.Ioo V₁ (V₁ + V₂) := ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁
  have hsub_Ico : Set.Ico v_star (V₁ + V₂) ⊆ Set.Ico 0 (V₁ + V₂) :=
    fun v hv ↦ ⟨by linarith [hv.1, hv_star.1], hv.2⟩
  have hsub_Ioo : Set.Ico v_star (V₁ + V₂) ⊆ Set.Ioo (V₁ - V₂) (V₁ + V₂) :=
    fun v hv ↦ ⟨by linarith [hv.1, hv_star.1], hv.2⟩
  have hcont_d : ContinuousOn (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh)
      (Set.Ico v_star (V₁ + V₂)) :=
    (continuousOn_ovmEquilibriumHeadway hV₂ hC₁.ne').mono hsub_Ioo
  have hcont : ContinuousOn
      (throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh))
      (Set.Ico v_star (V₁ + V₂)) := by
    rw [throughputOfHeadway_def]
    exact (continuousOn_id.mul continuousOn_const).div hcont_d fun v hv ↦
      (ovmEquilibriumHeadway_pos hV₁.le hV₁₂ hC₁ hd₀ (hsub_Ico hv)).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ico v_star (V₁ + V₂)) hcont ?_
  rw [interior_Ico]
  intro v hv
  have hd_pos : 0 < ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh v :=
    ovmEquilibriumHeadway_pos hV₁.le hV₁₂ hC₁ hd₀ (hsub_Ico (Set.Ioo_subset_Ico_self hv))
  have hv_V1 : v ∈ Set.Ico V₁ (V₁ + V₂) := ⟨by linarith [hv.1, hv_star.1], hv.2⟩
  have hg_neg : ovmStationarityGap V₁ V₂ C₁ C₂ L_veh v < 0 :=
    (ovmOptimalVelocity_lt_iff_ovmStationarityGap_neg hV₁ hV₂ hC₁ hgV₁ hv_V1).mp hv.1
  have hder := hasDerivAt_throughputOfHeadway_ovm T_green hV₂ hC₁.ne'
    (hsub_Ioo (Set.Ioo_subset_Ico_self hv)) hd_pos.ne'
  rw [hder.deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hT hg_neg) (sq_pos_of_pos hd_pos)

/-- Strict global optimality of `ovmOptimalVelocity` on $[0, V_1 + V_2)$: every other nonnegative
equilibrium velocity $v \neq v^*$ achieves strictly fewer passing HDVs during
$T_{\mathrm{Green}} > 0$. -/
theorem throughputOfHeadway_ovm_lt_of_ne {T_green V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hT : 0 < T_green) (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh)
    (hv : v ∈ Set.Ico 0 (V₁ + V₂))
    (hne : v ≠ ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh) :
    throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh) v <
      throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh)
        (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh) := by
  let v_star := ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh
  have hV₂ : 0 < V₂ := lt_trans hV₁ hV₁₂
  have hgV₁ := ovmStationarityGap_V1_pos hV₁ hV₁₂ hC₁ hd₀
  have hv_star : v_star ∈ Set.Ioo V₁ (V₁ + V₂) := ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_throughputOfHeadway_ovm_Icc hT hV₁ hV₁₂ hC₁ hd₀
      ⟨hv.1, hlt.le⟩ ⟨by linarith [hv_star.1], le_rfl⟩ hlt
  · exact strictAntiOn_throughputOfHeadway_ovm_Ico hT hV₁ hV₁₂ hC₁ hd₀
      ⟨le_rfl, hv_star.2⟩ ⟨hgt.le, hv.2⟩ hgt

/-- Suboptimality of higher target speeds ("not the higher, the better"): for every
$T_{\mathrm{Green}} > 0$ and every equilibrium velocity $v \in (v^*, V_1 + V_2)$, the steady-state
passing count at $v$ is strictly smaller than at `ovmOptimalVelocity`. -/
theorem throughputOfHeadway_ovm_lt_of_gt {T_green V₁ V₂ C₁ C₂ L_veh v : ℝ}
    (hT : 0 < T_green) (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh)
    (hv : v ∈ Set.Ioo (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh) (V₁ + V₂)) :
    throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh) v <
      throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh)
        (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh) := by
  have hV₂ : 0 < V₂ := lt_trans hV₁ hV₁₂
  have hgV₁ := ovmStationarityGap_V1_pos hV₁ hV₁₂ hC₁ hd₀
  have hv_star := ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁
  exact throughputOfHeadway_ovm_lt_of_ne hT hV₁ hV₁₂ hC₁ hd₀
    ⟨by linarith [hv.1, hv_star.1], hv.2⟩ hv.1.ne'

/-- Unique global maximizer theorem for OVM green-phase throughput on $[0, V_1 + V_2)$: for every
$T_{\mathrm{Green}} > 0$ and $w \in [0, V_1 + V_2)$, $w$ maximizes `throughputOfHeadway` on
$[0, V_1 + V_2)$ if and only if $w = \mathrm{ovmOptimalVelocity}$. -/
theorem isMaxOn_throughputOfHeadway_ovm_iff {T_green V₁ V₂ C₁ C₂ L_veh w : ℝ}
    (hT : 0 < T_green) (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh)
    (hw : w ∈ Set.Ico 0 (V₁ + V₂)) :
    IsMaxOn (throughputOfHeadway T_green (ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh))
      (Set.Ico 0 (V₁ + V₂)) w ↔
      w = ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh := by
  let v_star := ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh
  have hV₂ : 0 < V₂ := lt_trans hV₁ hV₁₂
  have hgV₁ := ovmStationarityGap_V1_pos hV₁ hV₁₂ hC₁ hd₀
  have hv_star_Ioo := ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁
  have hv_star_mem : v_star ∈ Set.Ico 0 (V₁ + V₂) :=
    ⟨by linarith [hv_star_Ioo.1], hv_star_Ioo.2⟩
  refine ⟨fun hmax ↦ ?_, fun hweq ↦ ?_⟩
  · by_contra hne
    have hlt := throughputOfHeadway_ovm_lt_of_ne hT hV₁ hV₁₂ hC₁ hd₀ hw hne
    exact (not_le_of_gt hlt) (isMaxOn_iff.mp hmax v_star hv_star_mem)
  · subst hweq
    rw [isMaxOn_iff]
    intro v hv
    rcases eq_or_ne v v_star with rfl | hne
    · exact le_rfl
    · exact (throughputOfHeadway_ovm_lt_of_ne hT hV₁ hV₁₂ hC₁ hd₀ hv hne).le

/-- Exact existence and uniqueness of `IsOptimalEquilibriumVelocity` over all nonnegative-speed OVM
equilibria $\{(d, v) \mid v \ge 0\}$: for $\kappa \neq 0$, $0 < V_1 < V_2$, $C_1 > 0$, positive
standstill headway, and $T_{\mathrm{Green}} > 0$, $(d, w)$ is an optimal OVM equilibrium if and
only if $w = \mathrm{ovmOptimalVelocity}$ and $d = \mathrm{ovmEquilibriumHeadway}(w)$. -/
theorem isOptimalEquilibriumVelocity_ovm_nonneg_iff
    {κ V₁ V₂ C₁ C₂ L_veh T_green : ℝ}
    (hκ : κ ≠ 0) (hV₁ : 0 < V₁) (hV₁₂ : V₁ < V₂) (hC₁ : 0 < C₁)
    (hd₀ : 0 < (Real.artanh (-V₁ / V₂) + C₂) / C₁ + L_veh)
    (hT : 0 < T_green) (d w : ℝ) :
    IsOptimalEquilibriumVelocity (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) T_green
      {p : ℝ × ℝ | 0 ≤ p.2} d w ↔
      d = ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh (ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh) ∧
        w = ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh := by
  let v_star := ovmOptimalVelocity V₁ V₂ C₁ C₂ L_veh
  let d_eq := ovmEquilibriumHeadway V₁ V₂ C₁ C₂ L_veh
  have hV₂ : 0 < V₂ := lt_trans hV₁ hV₁₂
  have hgV₁ := ovmStationarityGap_V1_pos hV₁ hV₁₂ hC₁ hd₀
  have hv_star_Ioo : v_star ∈ Set.Ioo V₁ (V₁ + V₂) := ovmOptimalVelocity_mem_Ioo hV₁ hV₂ hC₁ hgV₁
  have hv_star_Ioo_full : v_star ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂) :=
    ⟨by linarith [hv_star_Ioo.1], hv_star_Ioo.2⟩
  constructor
  · intro hopt
    rw [isOptimalEquilibriumVelocity_iff] at hopt
    rcases hopt with ⟨hw_nonneg, heq_w, hmax_p⟩
    have hw_nonneg' : 0 ≤ w := hw_nonneg
    rw [isCarFollowingEquilibrium_ovm_iff hκ hV₂ hC₁.ne'] at heq_w
    rcases heq_w with ⟨hw_Ioo, rfl⟩
    have hw_Ico : w ∈ Set.Ico 0 (V₁ + V₂) := ⟨hw_nonneg', hw_Ioo.2⟩
    have hmax_w : IsMaxOn (throughputOfHeadway T_green d_eq) (Set.Ico 0 (V₁ + V₂)) w := by
      rw [isMaxOn_iff]
      intro v hv
      have hv_eq : IsCarFollowingEquilibrium (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) (d_eq v) v :=
        (isCarFollowingEquilibrium_ovm_iff hκ hV₂ hC₁.ne' (d_eq v) v).mpr
          ⟨⟨by linarith [hv.1], hv.2⟩, rfl⟩
      exact hmax_p (d_eq v, v) hv.1 hv_eq
    have hw_eq : w = v_star :=
      (isMaxOn_throughputOfHeadway_ovm_iff hT hV₁ hV₁₂ hC₁ hd₀ hw_Ico).mp hmax_w
    exact ⟨congrArg d_eq hw_eq, hw_eq⟩
  · rintro ⟨rfl, rfl⟩
    rw [isOptimalEquilibriumVelocity_iff]
    refine ⟨show (0 : ℝ) ≤ v_star by linarith [hv_star_Ioo.1],
      (isCarFollowingEquilibrium_ovm_iff hκ hV₂ hC₁.ne' (d_eq v_star) v_star).mpr
        ⟨hv_star_Ioo_full, rfl⟩, ?_⟩
    rintro ⟨d_p, v_p⟩ hv_p_nonneg heq_p
    have hv_p_nonneg' : 0 ≤ v_p := hv_p_nonneg
    dsimp only at heq_p ⊢
    rw [isCarFollowingEquilibrium_ovm_iff hκ hV₂ hC₁.ne'] at heq_p
    rcases heq_p with ⟨hv_p_Ioo, rfl⟩
    have hv_p_Ico : v_p ∈ Set.Ico 0 (V₁ + V₂) := ⟨hv_p_nonneg', hv_p_Ioo.2⟩
    have hmax_vstar : IsMaxOn (throughputOfHeadway T_green d_eq)
        (Set.Ico 0 (V₁ + V₂)) v_star :=
      (isMaxOn_throughputOfHeadway_ovm_iff hT hV₁ hV₁₂ hC₁ hd₀
        ⟨by linarith [hv_star_Ioo.1], hv_star_Ioo.2⟩).mpr rfl
    exact isMaxOn_iff.mp hmax_vstar v_p hv_p_Ico

/-! ### 5. Unconditional specialization to calibrated empirical OVM parameters -/

/-- Optimal OVM equilibrium velocity $v^*$ under the calibrated empirical OVM parameter setup
($V_1 = 6.75$, $V_2 = 7.91$, $C_1 = 0.13$, $C_2 = 1.57$, $L_{\mathrm{veh}} = 5$). -/
noncomputable def table2OptimalVelocity : ℝ :=
  ovmOptimalVelocity table2V1 table2V2 table2C1 table2C2 table2Lveh

/-- Definitional unfolding of `table2OptimalVelocity`. -/
theorem table2OptimalVelocity_def :
    table2OptimalVelocity =
      ovmOptimalVelocity table2V1 table2V2 table2C1 table2C2 table2Lveh := by rfl

/-- Elementary rational-addition proof that $\mathrm{artanh}(-V_1 / V_2) + C_2 > 0$ under the
calibrated empirical OVM parameters, via $\mathrm{artanh}(1/3) \le 3/8$ and Möbius doubling
$4\,\mathrm{artanh}(1/3) = \mathrm{artanh}(15/17) > \mathrm{artanh}(675/791)$. -/
theorem table2_artanh_neg_v1_div_v2_add_c2_pos :
    0 < Real.artanh (-table2V1 / table2V2) + table2C2 := by
  have h13_mem : (1 / 3 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have h35_mem : (3 / 5 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have h13_le : Real.artanh (1 / 3 : ℝ) ≤ 3 / 8 := by
    have h := Real.artanh_le_self_div_one_sub_sq (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
    linarith [show (1 / 3 : ℝ) / (1 - (1 / 3 : ℝ) ^ 2) = 3 / 8 by norm_num]
  have h_double1 : Real.artanh (1 / 3 : ℝ) + Real.artanh (1 / 3 : ℝ) = Real.artanh (3 / 5) := by
    rw [Real.artanh_add h13_mem h13_mem]
    congr 1
    norm_num
  have h_double2 : Real.artanh (3 / 5 : ℝ) + Real.artanh (3 / 5 : ℝ) = Real.artanh (15 / 17) := by
    rw [Real.artanh_add h35_mem h35_mem]
    congr 1
    norm_num
  have h1517_le : Real.artanh (15 / 17 : ℝ) ≤ 3 / 2 := by
    linarith
  have hratio : table2V1 / table2V2 = 675 / 791 := by
    rw [table2V1_def, table2V2_def]
    norm_num
  have hlt : Real.artanh (675 / 791 : ℝ) < Real.artanh (15 / 17 : ℝ) :=
    Real.artanh_lt_artanh (by norm_num) (by norm_num) (by norm_num)
  have hneg : Real.artanh (-table2V1 / table2V2) = -Real.artanh (675 / 791 : ℝ) := by
    rw [neg_div, hratio, Real.artanh_neg_eq_neg_artanh]
  rw [hneg, table2C2_def]
  linarith

/-- Standstill equilibrium headway positivity under the calibrated empirical OVM parameters. -/
theorem table2_ovmEquilibriumHeadway_zero_pos :
    0 < (Real.artanh (-table2V1 / table2V2) + table2C2) / table2C1 + table2Lveh := by
  have hnum := table2_artanh_neg_v1_div_v2_add_c2_pos
  have hc1 := table2C1_pos
  have hl := table2Lveh_pos
  positivity

/-- Strict positivity of `ovmEquilibriumHeadway` on $[0, V_1 + V_2)$ under the calibrated empirical
OVM parameters. -/
theorem table2_ovmEquilibriumHeadway_pos {v : ℝ}
    (hv : v ∈ Set.Ico 0 (table2V1 + table2V2)) :
    0 < ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh v :=
  ovmEquilibriumHeadway_pos table2V1_pos.le table2V1_lt_table2V2 table2C1_pos
    table2_ovmEquilibriumHeadway_zero_pos hv

/-- `table2OptimalVelocity` lies strictly inside $(V_1, V_1 + V_2) = (6.75, 14.66)$. -/
theorem table2OptimalVelocity_mem_Ioo :
    table2OptimalVelocity ∈ Set.Ioo table2V1 (table2V1 + table2V2) := by
  rw [table2OptimalVelocity_def]
  exact ovmOptimalVelocity_mem_Ioo table2V1_pos table2V2_pos table2C1_pos
    (ovmStationarityGap_V1_pos table2V1_pos table2V1_lt_table2V2 table2C1_pos
      table2_ovmEquilibriumHeadway_zero_pos)

/-- Strict positivity of `table2OptimalVelocity`. -/
@[simp]
theorem table2OptimalVelocity_pos : 0 < table2OptimalVelocity :=
  lt_trans table2V1_pos table2OptimalVelocity_mem_Ioo.1

/-- Strict positivity of the optimal equilibrium headway
`ovmEquilibriumHeadway ... table2OptimalVelocity` under the calibrated empirical OVM parameters. -/
theorem ovmEquilibriumHeadway_table2OptimalVelocity_pos :
    0 < ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh
      table2OptimalVelocity :=
  table2_ovmEquilibriumHeadway_pos ⟨table2OptimalVelocity_pos.le, table2OptimalVelocity_mem_Ioo.2⟩

/-- Exact stationarity of `table2OptimalVelocity` under `ovmStationarityGap`. -/
theorem ovmStationarityGap_table2OptimalVelocity :
    ovmStationarityGap table2V1 table2V2 table2C1 table2C2 table2Lveh
      table2OptimalVelocity = 0 := by
  rw [table2OptimalVelocity_def]
  exact ovmStationarityGap_ovmOptimalVelocity table2V1_pos table2V2_pos table2C1_pos
    (ovmStationarityGap_V1_pos table2V1_pos table2V1_lt_table2V2 table2C1_pos
      table2_ovmEquilibriumHeadway_zero_pos)

/-- Tight numerical enclosure $12 < v^* < 13$ (`table2OptimalVelocity ∈ Set.Ioo 12 13`) for the
calibrated empirical OVM parameter setup. -/
theorem table2OptimalVelocity_mem_Ioo_twelve_thirteen :
    table2OptimalVelocity ∈ Set.Ioo (12 : ℝ) 13 := by
  have hgV₁ := ovmStationarityGap_V1_pos table2V1_pos table2V1_lt_table2V2 table2C1_pos
    table2_ovmEquilibriumHeadway_zero_pos
  have h12_mem : (12 : ℝ) ∈ Set.Ico table2V1 (table2V1 + table2V2) := by
    rw [table2V1_def, table2V2_def]
    constructor <;> norm_num
  have h13_mem : (13 : ℝ) ∈ Set.Ico table2V1 (table2V1 + table2V2) := by
    rw [table2V1_def, table2V2_def]
    constructor <;> norm_num
  have hg12_pos : 0 < ovmStationarityGap table2V1 table2V2 table2C1 table2C2 table2Lveh 12 := by
    have hlow := le_ovmStationarityGap_of_mem_Ico (C₂ := table2C2) (L_veh := table2Lveh)
      table2V2_pos table2C1_pos h12_mem
    have hrat : 0 < ((12 - table2V1) / table2V2 + table2C2) / table2C1 + table2Lveh -
        12 / (table2C1 * table2V2 * (1 - ((12 - table2V1) / table2V2) ^ 2)) := by
      rw [table2V1_def, table2V2_def, table2C1_def, table2C2_def, table2Lveh_def]
      norm_num
    linarith
  have hg13_neg : ovmStationarityGap table2V1 table2V2 table2C1 table2C2 table2Lveh 13 < 0 := by
    have hhigh := ovmStationarityGap_le_of_mem_Ico (C₂ := table2C2) (L_veh := table2Lveh)
      table2V2_pos table2C1_pos h13_mem
    have hrat : table2C2 / table2C1 + table2Lveh -
        table2V1 / (table2C1 * table2V2 * (1 - ((13 - table2V1) / table2V2) ^ 2)) < 0 := by
      rw [table2V1_def, table2V2_def, table2C1_def, table2C2_def, table2Lveh_def]
      norm_num
    linarith
  rw [Set.mem_Ioo, table2OptimalVelocity_def]
  exact ⟨(lt_ovmOptimalVelocity_iff_ovmStationarityGap_pos
      table2V1_pos table2V2_pos table2C1_pos hgV₁ h12_mem).mpr hg12_pos,
    (ovmOptimalVelocity_lt_iff_ovmStationarityGap_neg
      table2V1_pos table2V2_pos table2C1_pos hgV₁ h13_mem).mpr hg13_neg⟩

/-- Under the calibrated empirical OVM parameter setup, `table2OptimalVelocity` is the unique global
maximizer of `throughputOfHeadway` on $[0, V_1 + V_2)$ for every $T_{\mathrm{Green}} > 0$. -/
theorem isMaxOn_throughputOfHeadway_table2_iff {T_green w : ℝ}
    (hT : 0 < T_green) (hw : w ∈ Set.Ico 0 (table2V1 + table2V2)) :
    IsMaxOn
      (throughputOfHeadway T_green
        (ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh))
      (Set.Ico 0 (table2V1 + table2V2)) w ↔
      w = table2OptimalVelocity := by
  rw [table2OptimalVelocity_def]
  exact isMaxOn_throughputOfHeadway_ovm_iff hT table2V1_pos table2V1_lt_table2V2 table2C1_pos
    table2_ovmEquilibriumHeadway_zero_pos hw

/-- Under the calibrated empirical OVM parameter setup and any $T_{\mathrm{Green}} > 0$,
`table2OptimalVelocity` and its equilibrium headway uniquely solve `IsOptimalEquilibriumVelocity`
over all nonnegative-speed OVM equilibria $\{(d, v) \mid v \ge 0\}$. -/
theorem isOptimalEquilibriumVelocity_table2_nonneg_iff {T_green : ℝ}
    (hT : 0 < T_green) (d w : ℝ) :
    IsOptimalEquilibriumVelocity
      (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
      T_green {p : ℝ × ℝ | 0 ≤ p.2} d w ↔
      d = ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh
          table2OptimalVelocity ∧
        w = table2OptimalVelocity := by
  rw [table2OptimalVelocity_def]
  exact isOptimalEquilibriumVelocity_ovm_nonneg_iff table2Kappa_pos.ne' table2V1_pos
    table2V1_lt_table2V2 table2C1_pos table2_ovmEquilibriumHeadway_zero_pos hT d w

/-- Direct optimality witness for `table2OptimalVelocity` over all nonnegative-speed OVM equilibria
for every $T_{\mathrm{Green}} > 0$. -/
theorem isOptimalEquilibriumVelocity_table2_nonneg {T_green : ℝ} (hT : 0 < T_green) :
    IsOptimalEquilibriumVelocity
      (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
      T_green {p : ℝ × ℝ | 0 ≤ p.2}
      (ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh table2OptimalVelocity)
      table2OptimalVelocity :=
  (isOptimalEquilibriumVelocity_table2_nonneg_iff hT _ _).mpr ⟨rfl, rfl⟩

/-- Suboptimality of higher target velocities ("not the higher, the better") under the calibrated
empirical OVM parameter setup: for every $T_{\mathrm{Green}} > 0$ and every equilibrium velocity
$v \in (\mathrm{table2OptimalVelocity}, V_1 + V_2)$, the green-phase passing count at $v$ is
strictly less than at `table2OptimalVelocity`. -/
theorem throughputOfHeadway_table2_lt_of_gt {T_green v : ℝ}
    (hT : 0 < T_green)
    (hv : v ∈ Set.Ioo table2OptimalVelocity (table2V1 + table2V2)) :
    throughputOfHeadway T_green
        (ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh) v <
      throughputOfHeadway T_green
        (ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh)
        table2OptimalVelocity := by
  rw [table2OptimalVelocity_def] at hv ⊢
  exact throughputOfHeadway_ovm_lt_of_gt hT table2V1_pos table2V1_lt_table2V2 table2C1_pos
    table2_ovmEquilibriumHeadway_zero_pos hv

end Papers.arxiv_2010_16105
