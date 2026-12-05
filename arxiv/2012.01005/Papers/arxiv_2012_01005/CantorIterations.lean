/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Rodríguez-Cuadrado, Jesús San
   Martín, "The Takagi Curve and the $\beta$-Cantor Function from Mechanical Laws",
   arXiv:2012.01005, https://arxiv.org/abs/2012.01005. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01005.HorizontalAsymptotics
public import Papers.arxiv_2012_01005.Vertical
public import TauCeti.Analysis.SpecialFunctions.CantorFunction


/-!
# The $\beta$-Cantor Function and Intermediate-Level Fractal Iterations

This module formalizes Section 4.4 (`horizontal.tex`,
Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]) and Section 5
(`iteraciones.tex`) of Rodríguez-Cuadrado and San Martín
(`arXiv:2012.01005v1`):

1. **Section 4.4 — $\beta$-Cantor staircase inversion
   (Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`])**:
   - Identification of `t = (1 - β) / 2` and `β = 1 - 2 t` (`betaFromRatio`), coded elements of
     `Real.betaCantorSet β` (`cantorInverseScaling_eq_betaCantorCoding`,
     `cantorInverseScaling_mem_betaCantorSet`), and the exact inverse identity
     `f_β (((1 - t) / t) * C_t(σ(x))) = σ(x)` (`betaCantorFn_inv_relation`) alongside explicit
     functional-inverse notation via `Set.LeftInvOn` on `[0, 1]`
     (`betaCantorFn_leftInverse_on_Icc`).
   - Decomposition of the infinite-level horizontal displacement `horizontalDisplacementInf T x` as
     a linear combination of `betaCantorRightInverse` across the full convergent regime
     `1 < a < 16`, `1 < u < 4`, `1 < v < 4`
     (`horizontalDisplacementInf_eq_rightInverse_combination`), and genuine `f_β(·) = σ(x)`
     recovery in the subcritical range `1 < a < 8`, `1 < u < 2`, `1 < v < 2`
     (`horizontalDisplacementInf_eq_betaCantor_combination`), plus Cancellation Cases 2 and 3
     (`horizontalDisplacement_cancel_au_eq_betaCantor`,
     `horizontalDisplacement_cancel_uv_eq_betaCantor`,
     `horizontalDisplacement_cancel_uv_eq_eight_betaCantor`). Together with the classic Cantor
     set / Devil's staircase bridge at `β = 1 / 3` (`cantorSet_one_third_bridge`,
     `cantorFunction_one_third_bridge`) and global diagonal staircase convergence at `x = 1/2`
     (`tendsto_horizontalDisplacement_betaCantor_at_half`).
2. **Section 5 — Displacements at intermediate level $i \le P$ (`iteraciones.tex`)**:
   - Sublevel-$i$ equilibrium mechanics for a $P$-level structure: each level-$i$ node receives
     tributary load $2^{-i}$ from its $2^{P-i}$ descendant end nodes, matching an $i$-level truss
     under unit total load (`sublevelRealEndNodeLoad_eq`, `sublevelRealBendingMoment_eq`,
     `sublevelRealAxialStress_eq`, `sublevelRealShearStress_eq`).
   - Exact equality of intermediate-level node displacements $V\delta_{i,n}^R$ and $H\delta_{i,n}^R$
     with the end-node displacements of the truncated $i$-level truss `T.withLevels i`
     (`sublevelVerticalDisplacement_eq`, `sublevelHorizontalDisplacement_eq`), convergence to the
     infinite-level Takagi and $\beta$-Cantor fractals as $i \to \infty$
     (`tendsto_sublevelVerticalDisplacement_approxNodeIndex`,
     `tendsto_sublevelHorizontalDisplacement_rightDyadic`), and benchmark truss witnesses
     (`benchmarkTruss_iterations_summary`).

## Main declarations

- `betaFromRatio`, `cantorInverseScaling_eq_betaCantorCoding`,
  `cantorInverseScaling_mem_betaCantorSet`, `betaCantorFn_inv_relation`,
  `betaCantorFn_leftInverse_on_Icc`, `betaCantorRightInverse`, `betaCantorRightInverse_spec`,
  `horizontalDisplacementInf_eq_betaCantor_combination`,
  `horizontalDisplacementInf_eq_rightInverse_combination`,
  `horizontalDisplacement_cancel_au_eq_betaCantor`,
  `horizontalDisplacement_cancel_uv_eq_betaCantor`,
  `horizontalDisplacement_cancel_uv_eq_eight_betaCantor`, `cantorSet_one_third_bridge`,
  `cantorFunction_one_third_bridge`, `tendsto_horizontalDisplacement_betaCantor_at_half`
- `sublevelVerticalVirtualMomentBase`, `sublevelVerticalVirtualBendingMoment`,
  `sublevelVerticalVirtualAxialStress`, `sublevelVerticalVirtualShearStress`,
  `sublevelVerticalDisplacement`, `sublevelVerticalDisplacement_eq`
- `sublevelHorizontalVirtualMomentBase`, `sublevelHorizontalVirtualBendingMoment`,
  `sublevelHorizontalVirtualAxialStress`, `sublevelHorizontalVirtualShearStress`,
  `sublevelHorizontalDisplacement`, `sublevelHorizontalDisplacement_eq`
- `tendsto_sublevelVerticalDisplacement_approxNodeIndex`,
  `tendsto_sublevelHorizontalDisplacement_rightDyadic`, `benchmarkTruss_iterations_summary`

## Source correspondence

- `horizontal.tex`
  (Section 4.4, Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]).
- `iteraciones.tex`
  (Section 5, Figs. 8–9 [TeX `\label{fig:vdespinc}`, `\label{fig:hdespinc}`]).

## Formalization Notes

In `horizontal.tex`:
- **Section 4.4 (Eq. (61) [TeX `\label{eq:67}`] and midpoint limit at $x = 1/2$)**:
  $\beta = 1 - 2t$ lies in $(0, 1)$ (defining a monotone staircase $f_\beta$ whose left inverse on
  $[0, 1]$ is $\frac{1-t}{t} C_t$) only for $0 < t < 1/2$ (i.e. $1 < a < 8$, $1 < u < 2$,
  $1 < v < 2$), whereas Eq. (58a) [TeX `\label{eq:64a}`] converges for $1 < a < 16, 1 < u < 4,
  1 < v < 4$. In the supercritical range $8 < a < 16$ ($\beta < 0$), `betaCantorRightInverse`
  remains expressible via $\frac{1-t}{t} C_t$
  (`horizontalDisplacementInf_eq_rightInverse_combination`) but loses injectivity on $[0, 1]$
  (e.g. at $a = 8(\sqrt{5} - 1)$, see `erratum_supercritical_betaCantor_not_invertible`), so no
  left inverse exists on $[0, 1]$. Moreover, at $x = 1/2$ ($\sigma(1/2) = 1/2$), the odd
  denominators $2^P - 1$ of $z_P^*(w)$ force $\sigma(z_P^*(w_P)) < 1/2$, so
  $\frac{1-t}{t} C_{P,t}(\sigma(z_P^*(w_P))) \to t$ (the left endpoint of the central gap plateau
  $[t, 1-t]$ of $f_\beta$) rather than $\frac{1-t}{t} C_t(1/2) = 1 - t$ (see
  `tendsto_horizontalDisplacement_betaCantor_at_half`,
  `tendsto_betaCantorFn_dyadicPowerSeriesPartial_sawtooth_rightDyadic`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2012_01005

/-! ### Section 1: The $\beta$-Cantor Staircase and Its Inverse
(Section 4.4, Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]) -/

section BetaCantorInverse

/-- Effective Cantor parameter $\beta(t) = 1 - 2 t$ satisfying $t = (1 - \beta) / 2$. -/
noncomputable def betaFromRatio (t : ℝ) : ℝ := 1 - 2 * t

/-- Definitional unfolding of `betaFromRatio`. -/
theorem betaFromRatio_def (t : ℝ) : betaFromRatio t = 1 - 2 * t := rfl

/-- Recovery identity $t = (1 - \beta(t)) / 2$. -/
theorem one_sub_betaFromRatio_div_two (t : ℝ) : (1 - betaFromRatio t) / 2 = t := by
  rw [betaFromRatio_def]; ring

/-- Scaling factor $(1 + \beta(t)) / (1 - \beta(t)) = (1 - t) / t$ for $t \ne 0$. -/
theorem one_add_sub_betaFromRatio_eq (t : ℝ) :
    (1 + betaFromRatio t) / (1 - betaFromRatio t) = (1 - t) / t := by
  rw [betaFromRatio_def]
  by_cases ht : t = 0
  · subst ht; norm_num
  · field_simp [ht]; ring

/-- For $0 < t < 1/2$, $\beta(t) = 1 - 2 t$ lies strictly in $(0, 1)$. -/
theorem betaFromRatio_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht12 : t < 1 / 2) :
    betaFromRatio t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by rw [betaFromRatio_def]; linarith, by rw [betaFromRatio_def]; linarith⟩

/-- For any $\beta \in (0, 1)$, $t = (1 - \beta) / 2$, and $y \in [0, 1]$, the rescaled dyadic power
series $\frac{1-t}{t} C_t(y) = \frac{1+\beta}{1-\beta} \sum_{k=1}^\infty \rho_k(y) t^k$ coincides
with the canonical Cantor coding `Real.betaCantorCoding β` (Eq. (60) [TeX `\label{eq:66}`]). -/
theorem cantorInverseScaling_eq_betaCantorCoding {t : ℝ} (ht0 : 0 < t) (ht12 : t < 1 / 2)
    (y : ℝ) :
    (1 - t) / t * Real.dyadicPowerSeries t y =
      Real.betaCantorCoding (betaFromRatio t)
        (fun i ↦ decide (Real.dyadicDigit y (i + 1) = 1)) := by
  have hβ := betaFromRatio_mem_Ioo ht0 ht12
  simpa only [one_sub_betaFromRatio_div_two] using
    Real.mul_dyadicPowerSeries_eq_betaCantorCoding hβ y

/-- Every rescaled dyadic power series value $\frac{1-t}{t} C_t(y)$ lies in `Real.betaCantorSet
(betaFromRatio t)` when $0 < t < 1 / 2$ (Eq. (60) [TeX `\label{eq:66}`]). -/
theorem cantorInverseScaling_mem_betaCantorSet {t : ℝ} (ht0 : 0 < t) (ht12 : t < 1 / 2)
    (y : ℝ) :
    (1 - t) / t * Real.dyadicPowerSeries t y ∈ Real.betaCantorSet (betaFromRatio t) := by
  have hβ := betaFromRatio_mem_Ioo ht0 ht12
  simpa only [one_sub_betaFromRatio_div_two] using
    Real.mul_dyadicPowerSeries_mem_betaCantorSet hβ y

/-- **Section 4.4 inverse $\beta$-Cantor identity**: for $0 < t < 1/2$ ($\beta = 1 - 2t \in (0, 1)$)
and every $x \in [0, 1]$,
$$f_\beta\!\left(\frac{1 - t}{t} C_t(\sigma(x))\right) = \sigma(x)$$
(Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]). -/
theorem betaCantorFn_inv_relation {t : ℝ} (ht0 : 0 < t) (ht12 : t < 1 / 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.betaCantorFn (betaFromRatio t) ((1 - t) / t * Real.dyadicPowerSeries t (sawtooth x)) =
      sawtooth x := by
  have hβ := betaFromRatio_mem_Ioo ht0 ht12
  have hsaw : sawtooth x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.distToNat_nonneg x, (Real.distToNat_le_half_of_nonneg hx.1).trans (by norm_num)⟩
  exact Real.betaCantorFn_div_mul_dyadicPowerSeries hβ
    (one_sub_betaFromRatio_div_two t).symm hsaw

/-- Functional inverse property: `Set.LeftInvOn` asserts that
`Real.betaCantorFn (betaFromRatio t)` is a left inverse to `y ↦ ((1 - t) / t) * C_t(y)` on
`[0, 1]` (equivalently, `betaCantorRightInverse t` is a right inverse on `[0, 1]`) whenever
$0 < t < 1/2$ (Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]). -/
theorem betaCantorFn_leftInverse_on_Icc {t : ℝ} (ht0 : 0 < t) (ht12 : t < 1 / 2) :
    Set.LeftInvOn (Real.betaCantorFn (betaFromRatio t))
      (fun y : ℝ ↦ (1 - t) / t * Real.dyadicPowerSeries t y) (Set.Icc (0 : ℝ) 1) :=
  fun _ hy ↦
    Real.betaCantorFn_div_mul_dyadicPowerSeries (betaFromRatio_mem_Ioo ht0 ht12)
      (one_sub_betaFromRatio_div_two t).symm hy

/-- Explicit inversion on the coded image `f_β⁻¹`: for every `y ∈ [0, 1]`, the unique point
`x₀ = ((1 - t)/t) * C_t(y) ∈ Ω_{1 - 2t}` satisfies both `f_{1-2t}(x₀) = y` and its
Eq. (61) [TeX `\label{eq:67}`] series formula (expressed via
`betaCantorRightInverse t y = ((1 - t)/t) * C_t(y)` so no arbitrary plateau choice is needed). -/
noncomputable def betaCantorRightInverse (t y : ℝ) : ℝ :=
  (1 - t) / t * Real.dyadicPowerSeries t y

/-- Definitional unfolding of `betaCantorRightInverse`. -/
theorem betaCantorRightInverse_def (t y : ℝ) :
    betaCantorRightInverse t y = (1 - t) / t * Real.dyadicPowerSeries t y := rfl

/-- On `[0, 1]`, `betaCantorRightInverse t y` solves `f_{1-2t}(·) = y` inside `Ω_{1-2t}` and equals
$\frac{1+\beta}{1-\beta} \sum_{k=1}^\infty \rho_k(y) ((1-\beta)/2)^k$
(Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]). -/
theorem betaCantorRightInverse_spec {t : ℝ} (ht0 : 0 < t) (ht12 : t < 1 / 2)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    betaCantorRightInverse t y ∈ Real.betaCantorSet (betaFromRatio t) ∧
      Real.betaCantorFn (betaFromRatio t) (betaCantorRightInverse t y) = y ∧
      betaCantorRightInverse t y =
        (1 + betaFromRatio t) / (1 - betaFromRatio t) *
          Real.dyadicPowerSeries ((1 - betaFromRatio t) / 2) y := by
  refine ⟨cantorInverseScaling_mem_betaCantorSet ht0 ht12 y,
    Real.betaCantorFn_div_mul_dyadicPowerSeries (betaFromRatio_mem_Ioo ht0 ht12)
      (one_sub_betaFromRatio_div_two t).symm hy, ?_⟩
  rw [betaCantorRightInverse_def, one_add_sub_betaFromRatio_eq, one_sub_betaFromRatio_div_two]

/-- Bridge to Mathlib's middle-thirds `cantorSet`: at `t = 1 / 3` (`β = 1 / 3`),
`betaCantorRightInverse (1 / 3) y = 2 * C_{1/3}(y)` lies in `cantorSet`. -/
theorem cantorSet_one_third_bridge (y : ℝ) :
    betaFromRatio (1 / 3) = 1 / 3 ∧
      betaCantorRightInverse (1 / 3) y ∈ cantorSet := by
  have hβ : betaFromRatio (1 / 3) = 1 / 3 := by rw [betaFromRatio_def]; norm_num
  refine ⟨hβ, ?_⟩
  have hmem := cantorInverseScaling_mem_betaCantorSet (t := (1 / 3 : ℝ)) (by norm_num)
    (by norm_num) y
  rw [hβ, Real.betaCantorSet_one_third] at hmem
  exact hmem

/-- Bridge to `TauCeti.cantorFunction` (Devil's staircase at `β = 1 / 3`):
for every $y \in [0, 1]$, `TauCeti.cantorFunction (2 * C_{1/3}(y)) = y` and
`Real.betaCantorFn (1/3)` agrees with `TauCeti.cantorFunction` everywhere on `ℝ`. -/
theorem cantorFunction_one_third_bridge {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∀ z : ℝ, Real.betaCantorFn (1 / 3) z = TauCeti.cantorFunction z) ∧
      TauCeti.cantorFunction (betaCantorRightInverse (1 / 3) y) = y := by
  refine ⟨Real.betaCantorFn_one_third_eq, ?_⟩
  rw [← Real.betaCantorFn_one_third_eq, betaCantorRightInverse_def]
  have hβ : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := Real.betaCantorFn_div_mul_dyadicPowerSeries hβ
    (by norm_num : (1 / 3 : ℝ) = (1 - 1 / 3) / 2) hy
  simpa using h

/-- **Linear combination of three inverse $\beta$-Cantor functions**: in the range
$1 < a < 8$, $1 < u < 2$, $1 < v < 2$ (where $t_a = a/16$, $t_u = u/4$, $t_v = v/4$ all lie in
$(0, 1/2)$ with corresponding $\beta_a = 1 - a/8$, $\beta_u = 1 - u/2$, $\beta_v = 1 - v/2$
in $(0, 1)$), the infinite-level horizontal displacement `horizontalDisplacementInf T x` is an
exact linear combination of the three right-inverse $\beta$-Cantor functions
`betaCantorRightInverse t_a (σ x)`, `betaCantorRightInverse t_u (σ x)`, and
`betaCantorRightInverse t_v (σ x)`, each satisfying `f_{β}(·) = σ(x)`
(Eq. (58a) [TeX `\label{eq:64a}`] + Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]). -/
theorem horizontalDisplacementInf_eq_betaCantor_combination (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha8 : T.inertiaRatio < 8) (hu2 : T.areaRatio < 2)
    (hv2 : T.shearAreaRatio < 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let ta : ℝ := T.inertiaRatio / 16
    let tu : ℝ := T.areaRatio / 4
    let tv : ℝ := T.shearAreaRatio / 4
    let Ia : ℝ := betaCantorRightInverse ta (sawtooth x)
    let Iu : ℝ := betaCantorRightInverse tu (sawtooth x)
    let Iv : ℝ := betaCantorRightInverse tv (sawtooth x)
    horizontalDisplacementInf T x =
      2 * T.cosAngle * T.sinAngle * T.barLength * (
        (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) -
        (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) * Ia +
        2 / (T.youngModulus * T.area * (4 - T.areaRatio)) * Iu -
        1 / (T.youngModulus * T.area * (4 - T.areaRatio)) +
        1 / (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) -
        2 / (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) * Iv) ∧
      Real.betaCantorFn (betaFromRatio ta) Ia = sawtooth x ∧
      Real.betaCantorFn (betaFromRatio tu) Iu = sawtooth x ∧
      Real.betaCantorFn (betaFromRatio tv) Iv = sawtooth x := by
  intro ta tu tv Ia Iu Iv
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  have hu_pos := IsPhysicalTruss.areaRatio_pos T
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  have hta0 : 0 < ta := by dsimp [ta]; positivity
  have hta12 : ta < 1 / 2 := by dsimp [ta]; linarith
  have htu0 : 0 < tu := by dsimp [tu]; positivity
  have htu12 : tu < 1 / 2 := by dsimp [tu]; linarith
  have htv0 : 0 < tv := by dsimp [tv]; positivity
  have htv12 : tv < 1 / 2 := by dsimp [tv]; linarith
  refine ⟨?_, betaCantorFn_inv_relation hta0 hta12 hx,
    betaCantorFn_inv_relation htu0 htu12 hx, betaCantorFn_inv_relation htv0 htv12 hx⟩
  rw [horizontalDisplacementInf_def]
  dsimp only [Ia, Iu, Iv, betaCantorRightInverse_def, ta, tu, tv]
  have ha_eq : (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) *
      ((1 - T.inertiaRatio / 16) / (T.inertiaRatio / 16) *
        Real.dyadicPowerSeries (T.inertiaRatio / 16) (sawtooth x)) =
      (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeries (T.inertiaRatio / 16) (sawtooth x) := by
    field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', ha_pos.ne',
      (by linarith : 16 - T.inertiaRatio ≠ 0)]
  have hu_eq : 2 / (T.youngModulus * T.area * (4 - T.areaRatio)) *
      ((1 - T.areaRatio / 4) / (T.areaRatio / 4) *
        Real.dyadicPowerSeries (T.areaRatio / 4) (sawtooth x)) =
      2 / (T.youngModulus * T.area * T.areaRatio) *
        Real.dyadicPowerSeries (T.areaRatio / 4) (sawtooth x) := by
    field_simp [hT.youngModulus_pos.ne', hT.area_pos.ne', hu_pos.ne',
      (by linarith : 4 - T.areaRatio ≠ 0)]
  have hv_eq : 2 / (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) *
      ((1 - T.shearAreaRatio / 4) / (T.shearAreaRatio / 4) *
        Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth x)) =
      2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth x) := by
    field_simp [hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv_pos.ne',
      (by linarith : 4 - T.shearAreaRatio ≠ 0)]
  rw [ha_eq, hu_eq, hv_eq]

/-- **Full convergent-regime combination via `betaCantorRightInverse`**: across the entire
convergent regime $1 < a < 16$, $1 < u < 4$, $1 < v < 4$ (`Eq. (58a)` [TeX `\label{eq:64a}`] +
`Eqs. (60)–(61)` [TeX `\label{eq:66}`–`\label{eq:67}`]), `horizontalDisplacementInf T x` equals
the exact linear combination of `betaCantorRightInverse ta (sawtooth x)`,
`betaCantorRightInverse tu (sawtooth x)`, and `betaCantorRightInverse tv (sawtooth x)`. Genuine
left-inverse recovery $f_\beta(\cdot) = \sigma(x)$ holds on the subcritical subrange
$1 < a < 8, 1 < u < 2, 1 < v < 2$ (`horizontalDisplacementInf_eq_betaCantor_combination`),
whereas for $t \ge 1/2$ ($\beta \le 0$) `betaCantorRightInverse t` remains defined as
$\frac{1-t}{t} C_t$ but loses injectivity for $t > 1/2$. -/
theorem horizontalDisplacementInf_eq_rightInverse_combination (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio < 16) (hu4 : T.areaRatio < 4)
    (hv4 : T.shearAreaRatio < 4) (x : ℝ) :
    let ta : ℝ := T.inertiaRatio / 16
    let tu : ℝ := T.areaRatio / 4
    let tv : ℝ := T.shearAreaRatio / 4
    let Ia : ℝ := betaCantorRightInverse ta (sawtooth x)
    let Iu : ℝ := betaCantorRightInverse tu (sawtooth x)
    let Iv : ℝ := betaCantorRightInverse tv (sawtooth x)
    horizontalDisplacementInf T x =
      2 * T.cosAngle * T.sinAngle * T.barLength * (
        (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) -
        (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) * Ia +
        2 / (T.youngModulus * T.area * (4 - T.areaRatio)) * Iu -
        1 / (T.youngModulus * T.area * (4 - T.areaRatio)) +
        1 / (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) -
        2 / (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) * Iv) := by
  intro ta tu tv Ia Iu Iv
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  have hu_pos := IsPhysicalTruss.areaRatio_pos T
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  rw [horizontalDisplacementInf_def]
  dsimp only [Ia, Iu, Iv, betaCantorRightInverse_def, ta, tu, tv]
  have ha_eq : (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) *
      ((1 - T.inertiaRatio / 16) / (T.inertiaRatio / 16) *
        Real.dyadicPowerSeries (T.inertiaRatio / 16) (sawtooth x)) =
      (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeries (T.inertiaRatio / 16) (sawtooth x) := by
    field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', ha_pos.ne',
      (by linarith : 16 - T.inertiaRatio ≠ 0)]
  have hu_eq : 2 / (T.youngModulus * T.area * (4 - T.areaRatio)) *
      ((1 - T.areaRatio / 4) / (T.areaRatio / 4) *
        Real.dyadicPowerSeries (T.areaRatio / 4) (sawtooth x)) =
      2 / (T.youngModulus * T.area * T.areaRatio) *
        Real.dyadicPowerSeries (T.areaRatio / 4) (sawtooth x) := by
    field_simp [hT.youngModulus_pos.ne', hT.area_pos.ne', hu_pos.ne',
      (by linarith : 4 - T.areaRatio ≠ 0)]
  have hv_eq : 2 / (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) *
      ((1 - T.shearAreaRatio / 4) / (T.shearAreaRatio / 4) *
        Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth x)) =
      2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth x) := by
    field_simp [hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv_pos.ne',
      (by linarith : 4 - T.shearAreaRatio ≠ 0)]
  rw [ha_eq, hu_eq, hv_eq]

/-- Cancellation Case 2 ($a = 4u$, $A = \frac{6 I}{5 L^2}$, $1 < a < 16$, $1 < v < 2$) in terms
of the single inverse $\beta$-Cantor staircase `betaCantorRightInverse (v / 4) (sawtooth x)`
(Eq. (56a) [TeX `\label{eq:62a}`] + Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]). -/
theorem horizontalDisplacement_cancel_au_eq_betaCantor (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio < 16) (hv2 : T.shearAreaRatio < 2)
    (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_half : x ≠ 1 / 2) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P)) atTop
      (𝓝 ((2 * T.cosAngle * T.sinAngle * T.barLength) /
          (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) *
        (1 - 2 * betaCantorRightInverse (T.shearAreaRatio / 4) (sawtooth x)))) ∧
      Real.betaCantorFn (betaFromRatio (T.shearAreaRatio / 4))
        (betaCantorRightInverse (T.shearAreaRatio / 4) (sawtooth x)) = sawtooth x := by
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  refine ⟨?_, betaCantorFn_inv_relation (by positivity) (by linarith) hx⟩
  have ht := tendsto_horizontalDisplacement_cancel_au T ha16 (by linarith) hau hA hx hx_half
  convert ht using 2
  dsimp only [betaCantorRightInverse_def]
  field_simp [hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv_pos.ne',
    (by linarith : 4 - T.shearAreaRatio ≠ 0)]

/-- Cancellation Case 3 (`u = v`, `E A u = G A^* v`) in terms of the single inverse
$\beta$-Cantor staircase `betaCantorRightInverse (a / 16) (sawtooth x)` for `1 < a < 8`
(Eq. (57a) [TeX `\label{eq:63a}`] + Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]). -/
theorem horizontalDisplacement_cancel_uv_eq_betaCantor (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha8 : T.inertiaRatio < 8)
    (huv : T.areaRatio = T.shearAreaRatio)
    (hEA : T.youngModulus * T.area * T.areaRatio =
      T.shearModulus * T.shearArea * T.shearAreaRatio)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_half : x ≠ 1 / 2) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P)) atTop
      (𝓝 ((20 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
          (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) *
        (1 - 2 * betaCantorRightInverse (T.inertiaRatio / 16) (sawtooth x)))) ∧
      Real.betaCantorFn (betaFromRatio (T.inertiaRatio / 16))
        (betaCantorRightInverse (T.inertiaRatio / 16) (sawtooth x)) = sawtooth x := by
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  refine ⟨?_, betaCantorFn_inv_relation (by positivity) (by linarith) hx⟩
  have ht := tendsto_horizontalDisplacement_cancel_uv_of_ne_eight T (by linarith) huv hEA
    hx hx_half
  convert ht using 2
  dsimp only [betaCantorRightInverse_def]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', ha_pos.ne',
    (by linarith : 16 - T.inertiaRatio ≠ 0)]

private lemma betaCantorFn_zero_eq_self {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.betaCantorFn 0 y = y := by
  have hcoding : ∀ s : ℕ → Bool,
      Real.betaCantorCoding 0 s = Real.ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0 := fun s ↦ by
    rw [Real.betaCantorCoding_def, Real.ofDigits]
    refine tsum_congr fun n ↦ ?_
    simp only [Real.ofDigitsTerm, inv_pow, add_zero, sub_zero, one_div]
    cases s n
    · simp
    · simp only [Bool.cond_true, mul_one, Fin.val_one, Nat.cast_one, one_mul, pow_succ']
      ring
  have hne : ((fun s : ℕ → Bool ↦ Real.ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0) ''
      {s : ℕ → Bool | Real.betaCantorCoding 0 s ≤ y}).Nonempty := by
    refine ⟨Real.ofDigits fun _ ↦ 0, fun _ ↦ false, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, Real.betaCantorCoding_def, Bool.cond_false, mul_zero,
      zero_mul, tsum_zero]
    exact hy.1
  have hbdd : BddAbove ((fun s : ℕ → Bool ↦ Real.ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0) ''
      {s : ℕ → Bool | Real.betaCantorCoding 0 s ≤ y}) :=
    ⟨1, Set.forall_mem_image.2 fun _ _ ↦ Real.ofDigits_le_one _⟩
  refine le_antisymm ?_ ?_
  · rw [Real.betaCantorFn_def]
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [← hcoding s]
    exact hs
  · let s : ℕ → Bool := fun i ↦ decide (Real.dyadicDigit y (i + 1) = 1)
    have hs_eq : Real.betaCantorCoding 0 s = y := by
      rw [Real.betaCantorCoding_def, ← Real.tsum_dyadicDigit_eq hy]
      refine tsum_congr fun n ↦ ?_
      have hcond : cond (s n) (1 : ℝ) 0 = Real.dyadicDigit y (n + 1) := by
        rcases Real.dyadicDigit_mem_zero_one y (n + 1) with h0 | h1
        · simp [s, h0]
        · simp [s, h1]
      rw [hcond, add_zero, sub_zero, one_div, pow_succ']
      ring
    rw [Real.betaCantorFn_def]
    have hval : Real.ofDigits (fun i ↦ cond (s i) (1 : Fin 2) 0) = y := by
      rw [← hcoding s, hs_eq]
    calc
      y = Real.ofDigits (fun i ↦ cond (s i) (1 : Fin 2) 0) := hval.symm
      _ ≤ sSup ((fun s : ℕ → Bool ↦ Real.ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0) ''
            {s : ℕ → Bool | Real.betaCantorCoding 0 s ≤ y}) :=
        le_csSup hbdd (Set.mem_image_of_mem _ (le_of_eq hs_eq))

/-- Cancellation Case 3 at $a = 8$ ($\beta = 0$, $t = 1/2$): convergence along
`rightDyadicNodeIndex x P` holds for **all** $x \in [0, 1]$ (including $x = 1/2$), where
`betaCantorRightInverse (1 / 2) (sawtooth x) = sawtooth x` and
`Real.betaCantorFn 0 (sawtooth x) = sawtooth x`
(Eq. (57b) [TeX `\label{eq:63b}`] + Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]). -/
theorem horizontalDisplacement_cancel_uv_eq_eight_betaCantor (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha8 : T.inertiaRatio = 8)
    (huv : T.areaRatio = T.shearAreaRatio)
    (hEA : T.youngModulus * T.area * T.areaRatio =
      T.shearModulus * T.shearArea * T.shearAreaRatio)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P)) atTop
      (𝓝 ((5 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (3 * T.youngModulus * T.inertia) *
        (1 / 2 - betaCantorRightInverse (1 / 2) (sawtooth x)))) ∧
      betaCantorRightInverse (1 / 2) (sawtooth x) = sawtooth x ∧
      Real.betaCantorFn (betaFromRatio (1 / 2))
        (betaCantorRightInverse (1 / 2) (sawtooth x)) = sawtooth x := by
  have hsaw_mem : sawtooth x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.distToNat_nonneg x, (Real.distToNat_le_half_of_nonneg hx.1).trans (by norm_num)⟩
  have hri : betaCantorRightInverse (1 / 2) (sawtooth x) = sawtooth x := by
    rw [betaCantorRightInverse_def, Real.dyadicPowerSeries_half hsaw_mem]
    norm_num
  have hdy : Real.dyadicPowerSeries (1 / 2) (sawtooth x) =
      betaCantorRightInverse (1 / 2) (sawtooth x) := by
    rw [hri, Real.dyadicPowerSeries_half hsaw_mem]
  refine ⟨?_, hri, ?_⟩
  · rw [← hdy]
    exact tendsto_horizontalDisplacement_cancel_uv_of_eq_eight T ha8 huv hEA hx
  · rw [hri, show betaFromRatio (1 / 2) = 0 by rw [betaFromRatio_def]; norm_num]
    exact betaCantorFn_zero_eq_self hsaw_mem

/-- Sharp behavior at the midpoint $x = 1/2$ in Cancellation Case 3 for $1 < a < 8$:
along $w_P = \mathrm{rightDyadicNodeIndex}\;(1/2)\;P = 2^{P-1}$, the horizontal displacement
converges to the left-limit point on the central plateau of $f_{1 - a/8}$, corresponding to
replacing $C_{a/16}(1/2) = a/16$ by its left limit $\frac{(a/16)^2}{1 - a/16}$, so applying
$f_{1 - a/8}$ after rescaling still recovers $\sigma(1/2) = 1/2$. -/
theorem tendsto_horizontalDisplacement_betaCantor_at_half (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha8 : T.inertiaRatio < 8)
    (huv : T.areaRatio = T.shearAreaRatio)
    (hEA : T.youngModulus * T.area * T.areaRatio =
      T.shearModulus * T.shearArea * T.shearAreaRatio) :
    let t : ℝ := T.inertiaRatio / 16
    let leftVal : ℝ := t ^ 2 / (1 - t)
    Tendsto
      (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex (1 / 2) P))
      atTop
      (𝓝 ((20 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
          (3 * T.youngModulus * T.inertia) * (1 / (16 - T.inertiaRatio) -
            (2 / T.inertiaRatio) * leftVal))) ∧
      Real.betaCantorFn (betaFromRatio t) ((1 - t) / t * leftVal) = sawtooth (1 / 2) := by
  intro t leftVal
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht12 : t < 1 / 2 := by dsimp [t]; linarith
  have ht1 : |t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hβ := betaFromRatio_mem_Ioo ht0 ht12
  refine ⟨?_, ?_⟩
  · have heq : ∀ᶠ P : ℕ in atTop,
        horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex (1 / 2) P) =
          (2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
            (T.youngModulus * T.inertia * T.inertiaRatio) *
            ((10 : ℝ) / 3 * (t / (1 - t) - 2 * Real.dyadicPowerSeriesPartial P t
                (sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex (1 / 2) P)))) +
              (-(10 : ℝ) / 3 * (t / (1 - t) - geomSumIcc t P) -
                (1 / (2 : ℝ) ^ (P - 1)) * ∑ i ∈ Finset.Icc 1 P,
                  horizontalOrientationSign P (rightDyadicNodeIndex (1 / 2) P) i *
                    (T.inertiaRatio / 8) ^ i)) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      have : IsPhysicalTruss (T.withLevels P) := isPhysicalTruss_withLevels T hP
      rw [horizontalDisplacement_cancel_uv_eq (T.withLevels P) huv hEA
          (rightDyadicNodeIndex_mem_Icc (1 / 2) P).1
          (rightDyadicNodeIndex_mem_Icc (1 / 2) P).2]
      simp only [BinaryTreeTruss.withLevels_levels, BinaryTreeTruss.withLevels_barLength,
        BinaryTreeTruss.withLevels_angle,
        BinaryTreeTruss.withLevels_youngModulus, BinaryTreeTruss.withLevels_inertia,
        BinaryTreeTruss.withLevels_inertiaRatio, BinaryTreeTruss.cosAngle_def,
        BinaryTreeTruss.sinAngle_def]
      rw [show ∑ i ∈ Finset.Icc 1 P,
            horizontalOrientationSign P (rightDyadicNodeIndex (1 / 2) P) i *
            ((10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
                (T.inertiaRatio / 16) ^ i -
              T.barLength ^ 2 /
                ((2 : ℝ) ^ (P - 1) * T.youngModulus * T.inertia * T.inertiaRatio) *
                (T.inertiaRatio / 8) ^ i) =
          (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)) *
            ((10 : ℝ) / 3 * ∑ i ∈ Finset.Icc 1 P,
                horizontalOrientationSign P (rightDyadicNodeIndex (1 / 2) P) i * t ^ i -
              (1 / (2 : ℝ) ^ (P - 1)) * ∑ i ∈ Finset.Icc 1 P,
                horizontalOrientationSign P (rightDyadicNodeIndex (1 / 2) P) i *
                  (T.inertiaRatio / 8) ^ i) by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
        · dsimp [t]; ring
        · ring]
      rw [sum_orientationSign_mul_pow]
      ring
    have h1 := ((tendsto_const_nhds (x := t / (1 - t))).sub
      ((tendsto_dyadicPowerSeriesPartial_sawtooth_rightDyadic_at_half ht1).const_mul 2)).const_mul
      ((10 : ℝ) / 3)
    have hgeom : Tendsto (fun P : ℕ ↦ t / (1 - t) - geomSumIcc t P) atTop (𝓝 0) := by
      have heq_g : ∀ P : ℕ, t / (1 - t) - geomSumIcc t P = t / (1 - t) * t ^ P := fun P ↦ by
        rw [geomSumIcc_eq_of_ne (by linarith : t ≠ 1)]
        field_simp [(by linarith : 1 - t ≠ 0)]; ring
      simp_rw [heq_g]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le (by linarith)).const_mul
        (t / (1 - t))
    have hinv2 :
        Tendsto (fun P : ℕ ↦
          (1 / (2 : ℝ) ^ (P - 1)) * ∑ i ∈ Finset.Icc 1 P,
            horizontalOrientationSign P (rightDyadicNodeIndex (1 / 2) P) i *
              (T.inertiaRatio / 8) ^ i) atTop (𝓝 0) :=
      tendsto_inv_two_pow_mul_signed ha_pos (by linarith) (rightDyadicNodeIndex (1 / 2))
    have hrem := (hgeom.const_mul (-(10 : ℝ) / 3)).sub hinv2
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    convert (h1.add hrem).const_mul
      ((2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
        (T.youngModulus * T.inertia * T.inertiaRatio)) using 2
    simp only [mul_zero, sub_zero, add_zero]
    dsimp [t, leftVal]
    field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', ha_pos.ne',
      (by linarith : 16 - T.inertiaRatio ≠ 0), (by linarith : 1 - T.inertiaRatio / 16 ≠ 0)]; ring
  · have harg : (1 - t) / t * leftVal = t := by
      dsimp [leftVal]; field_simp [ht0.ne', (by linarith : 1 - t ≠ 0)]
    have hmem : t ∈ Set.Icc ((1 - betaFromRatio t) / 2) ((1 + betaFromRatio t) / 2) := by
      rw [one_sub_betaFromRatio_div_two]
      exact ⟨le_rfl, by rw [betaFromRatio_def]; linarith⟩
    rw [harg, Real.betaCantorFn_middle_gap hβ hmem, sawtooth_def, Real.distToNat_half]

end BetaCantorInverse

/-! ### Section 2: Intermediate-Level Displacements and Fractal Iterations (Section 5) -/

section IntermediateIterations

/-- Sublevel real vertical force $2^{-i}$ acting on each node at level $i \le P$ from the
$2^{P-i}$ descendant end nodes of a $P$-level truss (identical to an $i$-level truss under total
load $1$). -/
theorem sublevelRealEndNodeLoad_eq {P i : ℕ} (hi : i ≤ P) :
    (2 ^ (P - i) : ℝ) * realEndNodeLoad P = realEndNodeLoad i := by
  rw [realVerticalForceAtLevel_eq_mul hi, realVerticalForceAtLevel_def, realEndNodeLoad_def,
    zpow_neg, zpow_natCast, one_div]

/-- In a $P$-level truss `T`, the real bending moment along any bar at level $k \le i$ equals
the real bending moment in the truncated $i$-level truss `T.withLevels i`. -/
theorem sublevelRealBendingMoment_eq (T : BinaryTreeTruss) (k j : ℕ) (x : ℝ) (i : ℕ) :
    T.realBendingMoment k j x = (T.withLevels i).realBendingMoment k j x := rfl

/-- In a $P$-level truss `T`, the real axial stress along any bar at level $k \le i$ equals
the real axial stress in the truncated $i$-level truss `T.withLevels i`. -/
theorem sublevelRealAxialStress_eq (T : BinaryTreeTruss) (k j : ℕ) (i : ℕ) :
    T.realAxialStress k j = (T.withLevels i).realAxialStress k j := rfl

/-- In a $P$-level truss `T`, the real shear stress along any bar at level $k \le i$ equals
the real shear stress in the truncated $i$-level truss `T.withLevels i`. -/
theorem sublevelRealShearStress_eq (T : BinaryTreeTruss) (k j : ℕ) (i : ℕ) :
    T.realShearStress k j = (T.withLevels i).realShearStress k j := rfl

/-- Virtual bending moment at the bottom end of level-$k$ loaded bar ($1 \le k \le i$) under a unit
downward vertical virtual load at intermediate node $n \in \{1, \dots, 2^i\}$ of level $i$. -/
noncomputable def sublevelVerticalVirtualMomentBase (T : BinaryTreeTruss) (i k n : ℕ) : ℝ :=
  verticalVirtualMomentBase (T.withLevels i) k n

/-- Virtual bending moment along bar $j$ at level $k$ of the full $P$-level truss `T` for a unit
downward vertical virtual load at intermediate node $n$ of level $i \le T.\mathrm{levels}$
(vanishes for levels $k > i$). -/
noncomputable def sublevelVerticalVirtualBendingMoment (T : BinaryTreeTruss) (i n k j : ℕ)
    (x : ℝ) : ℝ :=
  if k ≤ i then verticalVirtualBendingMoment (T.withLevels i) n k j x else 0

/-- Virtual axial stress along bar $j$ at level $k$ of `T` for a unit downward vertical virtual
load at intermediate node $n$ of level $i$ (vanishes for levels $k > i$). -/
noncomputable def sublevelVerticalVirtualAxialStress (T : BinaryTreeTruss) (i n k j : ℕ) : ℝ :=
  if k ≤ i then verticalVirtualAxialStress (T.withLevels i) n k j else 0

/-- Virtual shear stress along bar $j$ at level $k$ of `T` for a unit downward vertical virtual
load at intermediate node $n$ of level $i$ (vanishes for levels $k > i$). -/
noncomputable def sublevelVerticalVirtualShearStress (T : BinaryTreeTruss) (i n k j : ℕ) : ℝ :=
  if k ≤ i then verticalVirtualShearStress (T.withLevels i) n k j else 0

/-- Vertical displacement $V\delta_{i,n}^R$ of intermediate node $n \in \{1, \dots, 2^i\}$ at level
$i \le T.\mathrm{levels}$ via the Principle of Virtual Work on the full $P$-level truss `T`. -/
noncomputable def sublevelVerticalDisplacement (T : BinaryTreeTruss) (i n : ℕ) : ℝ :=
  T.pvwTotal (sublevelVerticalVirtualBendingMoment T i n) T.realBendingMoment
    (sublevelVerticalVirtualAxialStress T i n) T.realAxialStress
    (sublevelVerticalVirtualShearStress T i n) T.realShearStress

/-- Exact Section 5 equivalence for vertical displacements: for any intermediate level
$i \le T.\mathrm{levels}$ and any node $n$ at level $i$, $V\delta_{i,n}^R$ equals
`verticalDisplacement (T.withLevels i) n` (so Eqs. (20)–(27)
[TeX `\label{eq:24}`–`\label{eq:31}`] hold with $w = n$ and $P = i$). -/
theorem sublevelVerticalDisplacement_eq (T : BinaryTreeTruss) {i : ℕ} (hiP : i ≤ T.levels)
    (n : ℕ) :
    sublevelVerticalDisplacement T i n = verticalDisplacement (T.withLevels i) n := by
  have hbend :
      T.pvwBendingTerm (sublevelVerticalVirtualBendingMoment T i n) T.realBendingMoment =
        verticalBendingTerm (T.withLevels i) n := by
    rw [verticalBendingTerm_def, BinaryTreeTruss.pvwBendingTerm_def,
      BinaryTreeTruss.pvwBendingTerm_def, BinaryTreeTruss.withLevels_levels]
    have hsplit := Finset.sum_Ico_consecutive (fun k ↦ ∑ j ∈ Finset.Icc 1 (2 ^ k),
      ∫ x in (0 : ℝ)..T.barLengthAt k,
        sublevelVerticalVirtualBendingMoment T i n k j x * T.realBendingMoment k j x /
          (T.youngModulus * T.inertiaAt k)) (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ T.levels + 1)
    have h_eq : ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        ∫ x in (0 : ℝ)..T.barLengthAt k,
          sublevelVerticalVirtualBendingMoment T i n k j x * T.realBendingMoment k j x /
            (T.youngModulus * T.inertiaAt k) =
        ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
          ∫ x in (0 : ℝ)..(T.withLevels i).barLengthAt k,
            verticalVirtualBendingMoment (T.withLevels i) n k j x *
              (T.withLevels i).realBendingMoment k j x /
              ((T.withLevels i).youngModulus * (T.withLevels i).inertiaAt k) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hk_le : k ≤ i := (Finset.mem_Icc.mp hk).2
      simp [sublevelVerticalVirtualBendingMoment, hk_le]
    have h_zero : ∑ k ∈ Finset.Ico (i + 1) (T.levels + 1), ∑ j ∈ Finset.Icc 1 (2 ^ k),
        ∫ x in (0 : ℝ)..T.barLengthAt k,
          sublevelVerticalVirtualBendingMoment T i n k j x * T.realBendingMoment k j x /
            (T.youngModulus * T.inertiaAt k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hk_gt : ¬ k ≤ i := by rw [Finset.mem_Ico] at hk; omega
      simp [sublevelVerticalVirtualBendingMoment, hk_gt]
    have hIccP : Finset.Icc 1 T.levels = Finset.Ico 1 (T.levels + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 T.levels).symm.trans (by rw [Order.succ_eq_add_one])
    have hIcci : Finset.Icc 1 i = Finset.Ico 1 (i + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 i).symm.trans (by rw [Order.succ_eq_add_one])
    rw [hIcci] at h_eq
    rw [hIccP, hIcci, ← hsplit, h_eq, h_zero, add_zero]
  have hax :
      T.pvwAxialTerm (sublevelVerticalVirtualAxialStress T i n) T.realAxialStress =
        verticalAxialTerm (T.withLevels i) n := by
    rw [verticalAxialTerm_def, BinaryTreeTruss.pvwAxialTerm_def, BinaryTreeTruss.pvwAxialTerm_def,
      BinaryTreeTruss.withLevels_levels]
    have hsplit := Finset.sum_Ico_consecutive (fun k ↦ ∑ j ∈ Finset.Icc 1 (2 ^ k),
      sublevelVerticalVirtualAxialStress T i n k j * T.realAxialStress k j * T.barLengthAt k /
        (T.youngModulus * T.areaAt k)) (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ T.levels + 1)
    have h_eq : ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        sublevelVerticalVirtualAxialStress T i n k j * T.realAxialStress k j * T.barLengthAt k /
          (T.youngModulus * T.areaAt k) =
        ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
          verticalVirtualAxialStress (T.withLevels i) n k j *
            (T.withLevels i).realAxialStress k j * (T.withLevels i).barLengthAt k /
            ((T.withLevels i).youngModulus * (T.withLevels i).areaAt k) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hk_le : k ≤ i := (Finset.mem_Icc.mp hk).2
      simp [sublevelVerticalVirtualAxialStress, hk_le]
    have h_zero : ∑ k ∈ Finset.Ico (i + 1) (T.levels + 1), ∑ j ∈ Finset.Icc 1 (2 ^ k),
        sublevelVerticalVirtualAxialStress T i n k j * T.realAxialStress k j * T.barLengthAt k /
          (T.youngModulus * T.areaAt k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hk_gt : ¬ k ≤ i := by rw [Finset.mem_Ico] at hk; omega
      simp [sublevelVerticalVirtualAxialStress, hk_gt]
    have hIccP : Finset.Icc 1 T.levels = Finset.Ico 1 (T.levels + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 T.levels).symm.trans (by rw [Order.succ_eq_add_one])
    have hIcci : Finset.Icc 1 i = Finset.Ico 1 (i + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 i).symm.trans (by rw [Order.succ_eq_add_one])
    rw [hIcci] at h_eq
    rw [hIccP, hIcci, ← hsplit, h_eq, h_zero, add_zero]
  have hsh :
      T.pvwShearTerm (sublevelVerticalVirtualShearStress T i n) T.realShearStress =
        verticalShearTerm (T.withLevels i) n := by
    rw [verticalShearTerm_def, BinaryTreeTruss.pvwShearTerm_def, BinaryTreeTruss.pvwShearTerm_def,
      BinaryTreeTruss.withLevels_levels]
    have hsplit := Finset.sum_Ico_consecutive (fun k ↦ ∑ j ∈ Finset.Icc 1 (2 ^ k),
      sublevelVerticalVirtualShearStress T i n k j * T.realShearStress k j * T.barLengthAt k /
        (T.shearModulus * T.shearAreaAt k)) (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ T.levels + 1)
    have h_eq : ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        sublevelVerticalVirtualShearStress T i n k j * T.realShearStress k j * T.barLengthAt k /
          (T.shearModulus * T.shearAreaAt k) =
        ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
          verticalVirtualShearStress (T.withLevels i) n k j *
            (T.withLevels i).realShearStress k j * (T.withLevels i).barLengthAt k /
            ((T.withLevels i).shearModulus * (T.withLevels i).shearAreaAt k) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hk_le : k ≤ i := (Finset.mem_Icc.mp hk).2
      simp [sublevelVerticalVirtualShearStress, hk_le]
    have h_zero : ∑ k ∈ Finset.Ico (i + 1) (T.levels + 1), ∑ j ∈ Finset.Icc 1 (2 ^ k),
        sublevelVerticalVirtualShearStress T i n k j * T.realShearStress k j * T.barLengthAt k /
          (T.shearModulus * T.shearAreaAt k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hk_gt : ¬ k ≤ i := by rw [Finset.mem_Ico] at hk; omega
      simp [sublevelVerticalVirtualShearStress, hk_gt]
    have hIccP : Finset.Icc 1 T.levels = Finset.Ico 1 (T.levels + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 T.levels).symm.trans (by rw [Order.succ_eq_add_one])
    have hIcci : Finset.Icc 1 i = Finset.Ico 1 (i + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 i).symm.trans (by rw [Order.succ_eq_add_one])
    rw [hIcci] at h_eq
    rw [hIccP, hIcci, ← hsplit, h_eq, h_zero, add_zero]
  rw [sublevelVerticalDisplacement, BinaryTreeTruss.pvwTotal_def, hbend, hax, hsh,
    ← verticalDisplacement_eq_add]

/-- Virtual bending moment at the bottom end of level-$k$ loaded bar ($1 \le k \le i$) for
intermediate node $n \in \{1, \dots, 2^i\}$ of level $i$ (corresponding to a unit leftward virtual
load on the left half $1 \le n \le 2^{i-1}$ via `horizontalOrientationSign_eq_barSign`, and the
outward-symmetric magnitude on the right half $2^{i-1} < n \le 2^i$ via
`horizontalDisplacement_mirror`). -/
noncomputable def sublevelHorizontalVirtualMomentBase (T : BinaryTreeTruss) (i k : ℕ) : ℝ :=
  horizontalVirtualMomentBase (T.withLevels i) k

/-- Virtual bending moment along bar $j$ at level $k$ of `T` for intermediate node $n$ of level
$i$ (vanishes for $k > i$); uses the left-half (`1 ≤ n ≤ 2^(i-1)`, unit leftward virtual load via
`horizontalOrientationSign_eq_barSign`) vs right-half (`2^(i-1) < n ≤ 2^i`, outward symmetric
sign matching `horizontalDisplacement_mirror`) convention. -/
noncomputable def sublevelHorizontalVirtualBendingMoment (T : BinaryTreeTruss) (i n k j : ℕ)
    (x : ℝ) : ℝ :=
  if k ≤ i then horizontalVirtualBendingMoment (T.withLevels i) n k j x else 0

/-- Virtual axial stress along bar $j$ at level $k$ of `T` for intermediate node $n$ of level $i$
(vanishes for $k > i$); uses the left-half (`1 ≤ n ≤ 2^(i-1)`, unit leftward virtual load via
`horizontalOrientationSign_eq_barSign`) vs right-half (`2^(i-1) < n ≤ 2^i`, outward symmetric
sign matching `horizontalDisplacement_mirror`) convention. -/
noncomputable def sublevelHorizontalVirtualAxialStress (T : BinaryTreeTruss) (i n k j : ℕ) : ℝ :=
  if k ≤ i then horizontalVirtualAxialStress (T.withLevels i) n k j else 0

/-- Virtual shear stress along bar $j$ at level $k$ of `T` for intermediate node $n$ of level $i$
(vanishes for $k > i$); uses the left-half (`1 ≤ n ≤ 2^(i-1)`, unit leftward virtual load via
`horizontalOrientationSign_eq_barSign`) vs right-half (`2^(i-1) < n ≤ 2^i`, outward symmetric
sign matching `horizontalDisplacement_mirror`) convention. -/
noncomputable def sublevelHorizontalVirtualShearStress (T : BinaryTreeTruss) (i n k j : ℕ) : ℝ :=
  if k ≤ i then horizontalVirtualShearStress (T.withLevels i) n k j else 0

/-- Horizontal displacement $H\delta_{i,n}^R$ of intermediate node $n \in \{1, \dots, 2^i\}$ at
level $i \le T.\mathrm{levels}$ via the Principle of Virtual Work on `T`: leftward displacement
under a unit leftward load on the left half (`1 ≤ n ≤ 2^(i-1)`,
`horizontalOrientationSign_eq_barSign`) and outward symmetric horizontal displacement magnitude on
the right half (`2^(i-1) < n ≤ 2^i`, `horizontalDisplacement_mirror`). -/
noncomputable def sublevelHorizontalDisplacement (T : BinaryTreeTruss) (i n : ℕ) : ℝ :=
  T.pvwTotal (sublevelHorizontalVirtualBendingMoment T i n) T.realBendingMoment
    (sublevelHorizontalVirtualAxialStress T i n) T.realAxialStress
    (sublevelHorizontalVirtualShearStress T i n) T.realShearStress

/-- Exact Section 5 equivalence for horizontal displacements: for any intermediate level
$i \le T.\mathrm{levels}$ and any node $n$ at level $i$, $H\delta_{i,n}^R$ equals
`horizontalDisplacement (T.withLevels i) n` (matching the left-half leftward virtual load for
`1 ≤ n ≤ 2^(i-1)` via `horizontalOrientationSign_eq_barSign` and outward symmetric magnitude for
`2^(i-1) < n ≤ 2^i` via `horizontalDisplacement_mirror`, so Eqs. (43)–(54)
[TeX `\label{eq:49}`–`\label{eq:60}`] hold with $w = n$ and $P = i$). -/
theorem sublevelHorizontalDisplacement_eq (T : BinaryTreeTruss) {i : ℕ} (hiP : i ≤ T.levels)
    (n : ℕ) :
    sublevelHorizontalDisplacement T i n = horizontalDisplacement (T.withLevels i) n := by
  have hbend :
      T.pvwBendingTerm (sublevelHorizontalVirtualBendingMoment T i n) T.realBendingMoment =
        horizontalBendingTerm (T.withLevels i) n := by
    rw [horizontalBendingTerm_def, BinaryTreeTruss.pvwBendingTerm_def,
      BinaryTreeTruss.pvwBendingTerm_def, BinaryTreeTruss.withLevels_levels]
    have hsplit := Finset.sum_Ico_consecutive (fun k ↦ ∑ j ∈ Finset.Icc 1 (2 ^ k),
      ∫ x in (0 : ℝ)..T.barLengthAt k,
        sublevelHorizontalVirtualBendingMoment T i n k j x * T.realBendingMoment k j x /
          (T.youngModulus * T.inertiaAt k)) (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ T.levels + 1)
    have h_eq : ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        ∫ x in (0 : ℝ)..T.barLengthAt k,
          sublevelHorizontalVirtualBendingMoment T i n k j x * T.realBendingMoment k j x /
            (T.youngModulus * T.inertiaAt k) =
        ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
          ∫ x in (0 : ℝ)..(T.withLevels i).barLengthAt k,
            horizontalVirtualBendingMoment (T.withLevels i) n k j x *
              (T.withLevels i).realBendingMoment k j x /
              ((T.withLevels i).youngModulus * (T.withLevels i).inertiaAt k) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hk_le : k ≤ i := (Finset.mem_Icc.mp hk).2
      simp [sublevelHorizontalVirtualBendingMoment, hk_le]
    have h_zero : ∑ k ∈ Finset.Ico (i + 1) (T.levels + 1), ∑ j ∈ Finset.Icc 1 (2 ^ k),
        ∫ x in (0 : ℝ)..T.barLengthAt k,
          sublevelHorizontalVirtualBendingMoment T i n k j x * T.realBendingMoment k j x /
            (T.youngModulus * T.inertiaAt k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hk_gt : ¬ k ≤ i := by rw [Finset.mem_Ico] at hk; omega
      simp [sublevelHorizontalVirtualBendingMoment, hk_gt]
    have hIccP : Finset.Icc 1 T.levels = Finset.Ico 1 (T.levels + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 T.levels).symm.trans (by rw [Order.succ_eq_add_one])
    have hIcci : Finset.Icc 1 i = Finset.Ico 1 (i + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 i).symm.trans (by rw [Order.succ_eq_add_one])
    rw [hIcci] at h_eq
    rw [hIccP, hIcci, ← hsplit, h_eq, h_zero, add_zero]
  have hax :
      T.pvwAxialTerm (sublevelHorizontalVirtualAxialStress T i n) T.realAxialStress =
        horizontalAxialTerm (T.withLevels i) n := by
    rw [horizontalAxialTerm_def, BinaryTreeTruss.pvwAxialTerm_def, BinaryTreeTruss.pvwAxialTerm_def,
      BinaryTreeTruss.withLevels_levels]
    have hsplit := Finset.sum_Ico_consecutive (fun k ↦ ∑ j ∈ Finset.Icc 1 (2 ^ k),
      sublevelHorizontalVirtualAxialStress T i n k j * T.realAxialStress k j * T.barLengthAt k /
        (T.youngModulus * T.areaAt k)) (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ T.levels + 1)
    have h_eq : ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        sublevelHorizontalVirtualAxialStress T i n k j * T.realAxialStress k j * T.barLengthAt k /
          (T.youngModulus * T.areaAt k) =
        ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
          horizontalVirtualAxialStress (T.withLevels i) n k j *
            (T.withLevels i).realAxialStress k j * (T.withLevels i).barLengthAt k /
            ((T.withLevels i).youngModulus * (T.withLevels i).areaAt k) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hk_le : k ≤ i := (Finset.mem_Icc.mp hk).2
      simp [sublevelHorizontalVirtualAxialStress, hk_le]
    have h_zero : ∑ k ∈ Finset.Ico (i + 1) (T.levels + 1), ∑ j ∈ Finset.Icc 1 (2 ^ k),
        sublevelHorizontalVirtualAxialStress T i n k j * T.realAxialStress k j * T.barLengthAt k /
          (T.youngModulus * T.areaAt k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hk_gt : ¬ k ≤ i := by rw [Finset.mem_Ico] at hk; omega
      simp [sublevelHorizontalVirtualAxialStress, hk_gt]
    have hIccP : Finset.Icc 1 T.levels = Finset.Ico 1 (T.levels + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 T.levels).symm.trans (by rw [Order.succ_eq_add_one])
    have hIcci : Finset.Icc 1 i = Finset.Ico 1 (i + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 i).symm.trans (by rw [Order.succ_eq_add_one])
    rw [hIcci] at h_eq
    rw [hIccP, hIcci, ← hsplit, h_eq, h_zero, add_zero]
  have hsh :
      T.pvwShearTerm (sublevelHorizontalVirtualShearStress T i n) T.realShearStress =
        horizontalShearTerm (T.withLevels i) n := by
    rw [horizontalShearTerm_def, BinaryTreeTruss.pvwShearTerm_def, BinaryTreeTruss.pvwShearTerm_def,
      BinaryTreeTruss.withLevels_levels]
    have hsplit := Finset.sum_Ico_consecutive (fun k ↦ ∑ j ∈ Finset.Icc 1 (2 ^ k),
      sublevelHorizontalVirtualShearStress T i n k j * T.realShearStress k j * T.barLengthAt k /
        (T.shearModulus * T.shearAreaAt k)) (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ T.levels + 1)
    have h_eq : ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        sublevelHorizontalVirtualShearStress T i n k j * T.realShearStress k j * T.barLengthAt k /
          (T.shearModulus * T.shearAreaAt k) =
        ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc 1 (2 ^ k),
          horizontalVirtualShearStress (T.withLevels i) n k j *
            (T.withLevels i).realShearStress k j * (T.withLevels i).barLengthAt k /
            ((T.withLevels i).shearModulus * (T.withLevels i).shearAreaAt k) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hk_le : k ≤ i := (Finset.mem_Icc.mp hk).2
      simp [sublevelHorizontalVirtualShearStress, hk_le]
    have h_zero : ∑ k ∈ Finset.Ico (i + 1) (T.levels + 1), ∑ j ∈ Finset.Icc 1 (2 ^ k),
        sublevelHorizontalVirtualShearStress T i n k j * T.realShearStress k j * T.barLengthAt k /
          (T.shearModulus * T.shearAreaAt k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hk_gt : ¬ k ≤ i := by rw [Finset.mem_Ico] at hk; omega
      simp [sublevelHorizontalVirtualShearStress, hk_gt]
    have hIccP : Finset.Icc 1 T.levels = Finset.Ico 1 (T.levels + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 T.levels).symm.trans (by rw [Order.succ_eq_add_one])
    have hIcci : Finset.Icc 1 i = Finset.Ico 1 (i + 1) :=
      (Finset.Ico_succ_right_eq_Icc 1 i).symm.trans (by rw [Order.succ_eq_add_one])
    rw [hIcci] at h_eq
    rw [hIccP, hIcci, ← hsplit, h_eq, h_zero, add_zero]
  rw [sublevelHorizontalDisplacement, BinaryTreeTruss.pvwTotal_def, hbend, hax, hsh,
    ← horizontalDisplacement_eq_add]

/-- Convergence of the vertical intermediate-level iterations $V\delta_{i, n_i}^R$ inside any
$P$-level truss with $P \ge i$ to `verticalDisplacementInf T x` as $i \to \infty$ (Section 5,
Fig. 8 [TeX `\label{fig:vdespinc}`]). -/
theorem tendsto_sublevelVerticalDisplacement_approxNodeIndex (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha : T.inertiaRatio < 16) (hu : T.areaRatio < 4)
    (hv : T.shearAreaRatio < 4) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {P : ℕ → ℕ} (hPi : ∀ i : ℕ, i ≤ P i) :
    Tendsto (fun i : ℕ ↦
      sublevelVerticalDisplacement (T.withLevels (P i)) i (approxNodeIndex x i))
      atTop (𝓝 (verticalDisplacementInf T x)) := by
  have heq : ∀ i : ℕ,
      sublevelVerticalDisplacement (T.withLevels (P i)) i (approxNodeIndex x i) =
        verticalDisplacement (T.withLevels i) (approxNodeIndex x i) := fun i ↦ by
    rw [sublevelVerticalDisplacement_eq (T.withLevels (P i)) (hPi i)]
    rfl
  simp_rw [heq]
  exact tendsto_verticalDisplacement_approxNodeIndex T ha hu hv hx

/-- Convergence of the horizontal intermediate-level iterations $H\delta_{i, n_i}^R$ inside any
$P$-level truss with $P \ge i$ to `horizontalDisplacementInf T x` as $i \to \infty$ for all
$x \in [0, 1] \setminus \{1 / 2\}$ (Section 5, Fig. 9 [TeX `\label{fig:hdespinc}`]). -/
theorem tendsto_sublevelHorizontalDisplacement_rightDyadic (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha : T.inertiaRatio < 16) (hu : T.areaRatio < 4)
    (hv : T.shearAreaRatio < 4) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_half : x ≠ 1 / 2)
    {P : ℕ → ℕ} (hPi : ∀ i : ℕ, i ≤ P i) :
    Tendsto (fun i : ℕ ↦
      sublevelHorizontalDisplacement (T.withLevels (P i)) i (rightDyadicNodeIndex x i))
      atTop (𝓝 (horizontalDisplacementInf T x)) := by
  have heq : ∀ i : ℕ,
      sublevelHorizontalDisplacement (T.withLevels (P i)) i (rightDyadicNodeIndex x i) =
        horizontalDisplacement (T.withLevels i) (rightDyadicNodeIndex x i) := fun i ↦ by
    rw [sublevelHorizontalDisplacement_eq (T.withLevels (P i)) (hPi i)]
    rfl
  simp_rw [heq]
  exact tendsto_horizontalDisplacement_rightDyadic T ha hu hv hx hx_half

/-- Benchmark non-vacuity and Section 5 summary on `benchmarkTruss P` ($a = 9$, $u = 3$, $v = 3$):
for every $i \le P$, sublevel displacements match `benchmarkTruss i`, and as $i \to \infty$
inside $P$-level trusses ($P \ge i$) the vertical iterations converge to the Takagi profile on all
of $[0, 1]$ while the horizontal iterations converge to `horizontalDisplacementInf` on
$[0, 1] \setminus \{1/2\}$. -/
theorem benchmarkTruss_iterations_summary :
    (∀ P i n : ℕ, i ≤ P →
      sublevelVerticalDisplacement (benchmarkTruss P) i n =
        verticalDisplacement (benchmarkTruss i) n ∧
      sublevelHorizontalDisplacement (benchmarkTruss P) i n =
        horizontalDisplacement (benchmarkTruss i) n) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun i : ℕ ↦
        sublevelVerticalDisplacement (benchmarkTruss i) i (approxNodeIndex x i))
        atTop (𝓝 (verticalDisplacementInf (benchmarkTruss 1) x))) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ 1 / 2 →
      Tendsto (fun i : ℕ ↦
        sublevelHorizontalDisplacement (benchmarkTruss i) i (rightDyadicNodeIndex x i))
        atTop (𝓝 (horizontalDisplacementInf (benchmarkTruss 1) x))) := by
  have : IsPhysicalTruss (benchmarkTruss 1) := isPhysicalTruss_benchmarkTruss one_pos
  have ha : (benchmarkTruss 1).inertiaRatio < 16 := by rw [benchmarkTruss_def]; norm_num
  have hu : (benchmarkTruss 1).areaRatio < 4 := by rw [benchmarkTruss_def]; norm_num
  have hv : (benchmarkTruss 1).shearAreaRatio < 4 := by rw [benchmarkTruss_def]; norm_num
  have htruss : ∀ k : ℕ, (benchmarkTruss 1).withLevels k = benchmarkTruss k := fun _ ↦ by
    ext <;> rfl
  refine ⟨fun P i n hiP ↦ ?_, fun x hx ↦ ?_, fun x hx hx_half ↦ ?_⟩
  · have hP : (benchmarkTruss P).levels = P := rfl
    exact ⟨sublevelVerticalDisplacement_eq (benchmarkTruss P) (hP ▸ hiP) n,
      sublevelHorizontalDisplacement_eq (benchmarkTruss P) (hP ▸ hiP) n⟩
  · simpa only [htruss] using
      tendsto_sublevelVerticalDisplacement_approxNodeIndex (benchmarkTruss 1) ha hu hv hx
        (fun i ↦ le_rfl)
  · simpa only [htruss] using
      tendsto_sublevelHorizontalDisplacement_rightDyadic (benchmarkTruss 1) ha hu hv hx hx_half
        (fun i ↦ le_rfl)

end IntermediateIterations

end Papers.arxiv_2012_01005
