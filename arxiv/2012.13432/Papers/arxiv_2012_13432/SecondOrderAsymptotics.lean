module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali, "The multi-dimensional Stochastic
Stefan Financial Model for a portfolio of assets", arXiv:2012.13432 (v1),
https://arxiv.org/abs/2012.13432v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
public import Papers.arxiv_2012_13432.StochasticDynamics

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import TauCeti.Probability.BrownianMotion.QuadraticVariation

/-!
# Second-Order Stochastic Stefan Asymptotics and Brownian Increment Quotients

Open-domain Itô formula for `1 / R_t`, second-order boundary-integral and mean-field drift
functionals, substitution repair and two-sphere benchmark counterexample, second-order stochastic
`(I + 1)`-SDE predicates, and Brownian finite-difference increment quotients of
`arXiv:2012.13432v1`, proved under standard Lean axioms.

## Main declarations & source correspondence
* Section 4.3 & Section 4.4.1: `ito_inv_pos_radius`, `inv_add_sub_inv_expansion`, `imp1BoundarySum`,
  `paperSecondOrderDrift`, `repairedSecondOrderDrift`, `repairedSecondOrderDrift_eq_sub_imp1`,
  `repairedSecondOrderDrift_sub_paperSecondOrderDrift`,
  `fineq22cor_substitution_discrepancy_twoSphere`, `SolvesPaperSecondOrderSDE`,
  `SolvesRepairedSecondOrderSDE`, `brownianDiffQuot`,
  `tendsto_integral_sq_brownianDiffQuot_atTop`.
* **Erratum (`\eqref{fineq22cor}`, `\eqref{fineq33cor}`)**: substituting `Rdot_i = (v_∞ - 1 / R_i)
  / R_i` into `(Rdot_i / R_i)(v_∞ - 1 / R_i)` yields `(1 / R_i²)(v_∞ - 1 / R_i)²`, whereas the
  displayed formulas omit the factor `1 / R_i²` whenever `R_i ≠ 1` and `v_∞ ≠ 1 / R_i`.
-/

public section
noncomputable section
namespace Papers.arxiv_2012_13432

open Filter Function MeasureTheory Measure Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Open-Domain Itô Formula and Finite-Increment Identity for Reciprocal Radii -/

private lemma deriv_inv_pos {x : ℝ} (hx : 0 < x) :
    deriv Inv.inv x = -1 / x ^ 2 ∧ deriv (deriv Inv.inv) x = 2 / x ^ 3 := by
  have hd1 : ∀ y : ℝ, 0 < y → deriv Inv.inv y = -(y ^ 2)⁻¹ := fun y hy ↦
    (hasDerivAt_inv hy.ne').deriv
  have hd2_ev : deriv Inv.inv =ᶠ[𝓝 x] fun y : ℝ ↦ -(y ^ 2)⁻¹ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hd1 y hy
  have hd2 : HasDerivAt (deriv Inv.inv) (2 / x ^ 3) x := by
    refine (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne')).neg.congr_deriv ?_)
      |>.congr_of_eventuallyEq hd2_ev
    have hx_ne := hx.ne'; field_simp; ring
  refine ⟨?_, hd2.deriv⟩
  rw [hd1 x hx]; ring

/-- **Open-domain Itô formula for reciprocal positive radius `1 / R_t`** on `Set.Ioi 0`: for any
adapted continuous semimartingale `R` remaining strictly positive on `[0, T]`, `1 / R_t` satisfies
the exact Itô decomposition with drift `-bR / R² + σR² / R³` (reducing to `-bR / R²` when
`σR = 0`). -/
theorem ito_inv_pos_radius {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {R bR σR : ℝ≥0 → Ω → ℝ}
    (hR_ad : Adapted ℱ R) (hR_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω))
    (hR_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < R t ω) (hσ : LocallyBrownianIntegrable ℱ P σR)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bR s ω) (Set.Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T, R t ω = R 0 ω + hW.localItoIntegral σR t ω +
      ∫ s in Set.Iic t, bR s ω ∂nnvolume) :
    LocallyBrownianIntegrable ℱ P (fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun x ↦ -1 / x ^ 2) (predictableLeftSample R s ω') *
        σR s ω') s) ∧
    ∀ᵐ ω ∂P, ∀ t ≤ T, 1 / R t ω - 1 / R 0 ω =
      hW.localItoIntegral (fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦
        (Set.Ioi (0 : ℝ)).indicator (fun x ↦ -1 / x ^ 2) (predictableLeftSample R s ω') *
          σR s ω') s) t ω +
      ∫ s in Set.Iic t, (-bR s ω / (R s ω) ^ 2 + (σR s ω) ^ 2 / (R s ω) ^ 3) ∂nnvolume := by
  have hf : ContDiffOn ℝ 2 Inv.inv (Set.Ioi (0 : ℝ)) :=
    contDiffOn_id.inv fun _ (hx : 0 < _) ↦ hx.ne'
  have hind_eq : (Set.Ioi (0 : ℝ)).indicator (deriv Inv.inv) =
      (Set.Ioi (0 : ℝ)).indicator (fun x ↦ -1 / x ^ 2) :=
    Set.indicator_congr fun x (hx : 0 < x) ↦ (deriv_inv_pos hx).1
  have hloc := locallyBrownianIntegrable_deriv_comp_mul_on isOpen_Ioi hf hR_ad hR_cont hR_pos hσ
  have hito := hW.ito_formula_contDiffOn hc isOpen_Ioi hf hR_ad hR_cont hR_pos hσ hb hR
  simp_rw [hind_eq] at hloc hito
  refine ⟨hloc, ?_⟩
  filter_upwards [hito, hR_pos] with ω hω hpos_ω t ht
  rw [one_div, one_div, hω t ht]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iic fun s (hs : s ≤ t) ↦ ?_
  obtain ⟨hd1, hd2⟩ := deriv_inv_pos (hpos_ω s (hs.trans ht))
  rw [hd1, hd2]; ring

/-- **Finite-increment identity for `1 / (r + dr) - 1 / r`**, relating the exact difference ratio
`-dr / (r * (r + dr))` to its Taylor expansion `-dr / r ^ 2 + dr ^ 2 / r ^ 3 - ...`. -/
theorem inv_add_sub_inv_expansion {r dr : ℝ} (hr : r ≠ 0) (hrdr : r + dr ≠ 0) :
    1 / (r + dr) - 1 / r = -dr / (r * (r + dr)) ∧
      -dr / (r * (r + dr)) = -dr / r ^ 2 + dr ^ 2 / r ^ 3 - dr ^ 3 / (r ^ 3 * (r + dr)) := by
  constructor <;> { field_simp; ring }

/-! ### Second-Order Boundary Functional, Drift Correction, and Two-Sphere Counterexample -/

/-- Second-order spherical boundary correction sum before substituting `Rdot_i = radiiDrift`. -/
def imp1BoundarySum {I : ℕ} (R Rdot : Fin I → ℝ) (vInf : ℝ) : ℝ :=
  4 * Real.pi * (∑ i, (1 + Rdot i / R i) * (vInf - 1 / R i)) +
    2 * Real.pi * (∑ i, (1 / R i) * (vInf - 1 / R i) ^ 3) -
    4 * Real.pi * ∑ i, (1 / (R i * (R i + Rdot i))) * (vInf - 1 / R i) ^ 2

theorem imp1BoundarySum_def {I : ℕ} (R Rdot : Fin I → ℝ) (vInf : ℝ) :
    imp1BoundarySum R Rdot vInf =
      4 * Real.pi * (∑ i, (1 + Rdot i / R i) * (vInf - 1 / R i)) +
        2 * Real.pi * (∑ i, (1 / R i) * (vInf - 1 / R i) ^ 3) -
        4 * Real.pi * ∑ i, (1 / (R i * (R i + Rdot i))) * (vInf - 1 / R i) ^ 2 := (rfl)

@[simp, grind =]
theorem imp1BoundarySum_zero (R Rdot : Fin 0 → ℝ) (vInf : ℝ) :
    imp1BoundarySum R Rdot vInf = 0 := by
  simp [imp1BoundarySum_def]

/-- Displayed second-order mean-field drift functional on a cubic domain of side length `cs`
(`|Ω| = cs ^ 3`), omitting the `1 / (R i) ^ 2` factor on `(vInf - 1 / R i) ^ 2`. -/
def paperSecondOrderDrift {I : ℕ} (α cs : ℝ) (R : Fin I → ℝ) (vInf : ℝ) : ℝ :=
  4 * Real.pi * (α / cs ^ 3) * (∑ i, (1 - R i * vInf)) -
    4 * Real.pi * (1 / cs ^ 3) * (∑ i, (vInf - 1 / R i)) -
    4 * Real.pi * (1 / cs ^ 3) * (∑ i, (vInf - 1 / R i) ^ 2) -
    2 * Real.pi * (1 / cs ^ 3) * (∑ i, (1 / R i) * (vInf - 1 / R i) ^ 3) +
    4 * Real.pi * (1 / cs ^ 3) * ∑ i, (1 / (vInf - 1 / R i + (R i) ^ 2)) * (vInf - 1 / R i) ^ 2

theorem paperSecondOrderDrift_def {I : ℕ} (α cs : ℝ) (R : Fin I → ℝ) (vInf : ℝ) :
    paperSecondOrderDrift α cs R vInf =
      4 * Real.pi * (α / cs ^ 3) * (∑ i, (1 - R i * vInf)) -
        4 * Real.pi * (1 / cs ^ 3) * (∑ i, (vInf - 1 / R i)) -
        4 * Real.pi * (1 / cs ^ 3) * (∑ i, (vInf - 1 / R i) ^ 2) -
        2 * Real.pi * (1 / cs ^ 3) * (∑ i, (1 / R i) * (vInf - 1 / R i) ^ 3) +
        4 * Real.pi * (1 / cs ^ 3) *
          ∑ i, (1 / (vInf - 1 / R i + (R i) ^ 2)) * (vInf - 1 / R i) ^ 2 := (rfl)

@[simp, grind =]
theorem paperSecondOrderDrift_zero (α cs : ℝ) (R : Fin 0 → ℝ) (vInf : ℝ) :
    paperSecondOrderDrift α cs R vInf = 0 := by
  simp [paperSecondOrderDrift_def]

/-- Repaired second-order mean-field drift functional retaining the exact `(1 / (R i) ^ 2)` factor
from substituting `Rdot i = radiiDrift vInf (R i)` into `imp1BoundarySum`. -/
def repairedSecondOrderDrift {I : ℕ} (α cs : ℝ) (R : Fin I → ℝ) (vInf : ℝ) : ℝ :=
  4 * Real.pi * (α / cs ^ 3) * (∑ i, (1 - R i * vInf)) -
    4 * Real.pi * (1 / cs ^ 3) * (∑ i, (vInf - 1 / R i)) -
    4 * Real.pi * (1 / cs ^ 3) * (∑ i, (1 / (R i) ^ 2) * (vInf - 1 / R i) ^ 2) -
    2 * Real.pi * (1 / cs ^ 3) * (∑ i, (1 / R i) * (vInf - 1 / R i) ^ 3) +
    4 * Real.pi * (1 / cs ^ 3) * ∑ i, (1 / (vInf - 1 / R i + (R i) ^ 2)) * (vInf - 1 / R i) ^ 2

theorem repairedSecondOrderDrift_def {I : ℕ} (α cs : ℝ) (R : Fin I → ℝ) (vInf : ℝ) :
    repairedSecondOrderDrift α cs R vInf =
      4 * Real.pi * (α / cs ^ 3) * (∑ i, (1 - R i * vInf)) -
        4 * Real.pi * (1 / cs ^ 3) * (∑ i, (vInf - 1 / R i)) -
        4 * Real.pi * (1 / cs ^ 3) * (∑ i, (1 / (R i) ^ 2) * (vInf - 1 / R i) ^ 2) -
        2 * Real.pi * (1 / cs ^ 3) * (∑ i, (1 / R i) * (vInf - 1 / R i) ^ 3) +
        4 * Real.pi * (1 / cs ^ 3) *
          ∑ i, (1 / (vInf - 1 / R i + (R i) ^ 2)) * (vInf - 1 / R i) ^ 2 := (rfl)

@[simp, grind =]
theorem repairedSecondOrderDrift_zero (α cs : ℝ) (R : Fin 0 → ℝ) (vInf : ℝ) :
    repairedSecondOrderDrift α cs R vInf = 0 := by
  simp [repairedSecondOrderDrift_def]

private lemma radius_add_radiiDrift_ne_zero {r vInf : ℝ} (hr : 0 < r)
    (hden : vInf - 1 / r + r ^ 2 ≠ 0) :
    r * (r + radiiDrift vInf r) = vInf - 1 / r + r ^ 2 ∧ r + radiiDrift vInf r ≠ 0 := by
  have hr_ne := hr.ne'
  have hmul : r * (r + radiiDrift vInf r) = vInf - 1 / r + r ^ 2 := by
    rw [radiiDrift_def]; field_simp; ring
  exact ⟨hmul, fun h0 ↦ hden (by rw [← hmul, h0, mul_zero])⟩

/-- **Exact substitution identity** for `repairedSecondOrderDrift` when `0 < cs`, `0 < R i`, and
`vInf - 1 / R i + (R i) ^ 2 ≠ 0`: every physical denominator (`cs ^ 3`, `R i`, and
`R i + radiiDrift vInf (R i)`) is non-zero, and substituting `Rdot i = radiiDrift vInf (R i)` into
`imp1BoundarySum` yields `repairedSecondOrderDrift`. -/
theorem repairedSecondOrderDrift_eq_sub_imp1 {I : ℕ} (α : ℝ) {cs : ℝ} (hcs : 0 < cs)
    {R : Fin I → ℝ} (hR : ∀ i, 0 < R i) {vInf : ℝ}
    (hden : ∀ i, vInf - 1 / R i + (R i) ^ 2 ≠ 0) :
    0 < 1 / cs ^ 3 ∧ (∀ i, R i + radiiDrift vInf (R i) ≠ 0) ∧
      repairedSecondOrderDrift α cs R vInf =
        4 * Real.pi * (α / cs ^ 3) * (∑ i, (1 - R i * vInf)) -
          (1 / cs ^ 3) * imp1BoundarySum R (fun i ↦ radiiDrift vInf (R i)) vInf := by
  refine ⟨one_div_pos.mpr (pow_pos hcs 3),
    fun i ↦ (radius_add_radiiDrift_ne_zero (hR i) (hden i)).2, ?_⟩
  have hsum1 : (∑ i, (1 + radiiDrift vInf (R i) / R i) * (vInf - 1 / R i)) =
      (∑ i, (vInf - 1 / R i)) + ∑ i, (1 / (R i) ^ 2) * (vInf - 1 / R i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr_ne := (hR i).ne'
    rw [radiiDrift_def]; field_simp
  have hsum3 : (∑ i, (1 / (R i * (R i + radiiDrift vInf (R i)))) * (vInf - 1 / R i) ^ 2) =
      ∑ i, (1 / (vInf - 1 / R i + (R i) ^ 2)) * (vInf - 1 / R i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [(radius_add_radiiDrift_ne_zero (hR i) (hden i)).1]
  rw [repairedSecondOrderDrift_def, imp1BoundarySum_def, hsum1, hsum3]
  ring

/-- **Denominator-guarded drift discrepancy** between `repairedSecondOrderDrift` and
`paperSecondOrderDrift`, isolating the missing `1 / (R i) ^ 2` factor on `(vInf - 1 / R i) ^ 2`. -/
theorem repairedSecondOrderDrift_sub_paperSecondOrderDrift {I : ℕ} (α : ℝ) {cs : ℝ} (hcs : 0 < cs)
    {R : Fin I → ℝ} (hR : ∀ i, 0 < R i) {vInf : ℝ}
    (hden : ∀ i, vInf - 1 / R i + (R i) ^ 2 ≠ 0) :
    0 < 1 / cs ^ 3 ∧ (∀ i, 0 < 1 / R i ∧ R i + radiiDrift vInf (R i) ≠ 0) ∧
      repairedSecondOrderDrift α cs R vInf - paperSecondOrderDrift α cs R vInf =
        4 * Real.pi * (1 / cs ^ 3) * ∑ i, (1 - 1 / (R i) ^ 2) * (vInf - 1 / R i) ^ 2 := by
  refine ⟨one_div_pos.mpr (pow_pos hcs 3),
    fun i ↦ ⟨one_div_pos.mpr (hR i), (radius_add_radiiDrift_ne_zero (hR i) (hden i)).2⟩, ?_⟩
  rw [repairedSecondOrderDrift_def, paperSecondOrderDrift_def]
  have hdiff : (∑ i, (vInf - 1 / R i) ^ 2) - (∑ i, (1 / (R i) ^ 2) * (vInf - 1 / R i) ^ 2) =
      ∑ i, (1 - 1 / (R i) ^ 2) * (vInf - 1 / R i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [congrArg (fun x ↦ 4 * Real.pi * (1 / cs ^ 3) * x) hdiff]

/-- **Unit-radius agreement**: when every sphere has unit radius `R i = 1` (`0 < cs`, `vInf ≠ 0`),
`1 / (R i) ^ 2 = 1` and `repairedSecondOrderDrift` coincides with `paperSecondOrderDrift`. -/
theorem repairedSecondOrderDrift_eq_of_forall_eq_one {I : ℕ} (α : ℝ) {cs : ℝ} (hcs : 0 < cs)
    {R : Fin I → ℝ} (hR : ∀ i, R i = 1) {vInf : ℝ} (hvInf : vInf ≠ 0) :
    0 < 1 / cs ^ 3 ∧ (∀ i, R i + radiiDrift vInf (R i) ≠ 0) ∧
      repairedSecondOrderDrift α cs R vInf = paperSecondOrderDrift α cs R vInf := by
  have hR_pos : ∀ i, 0 < R i := fun i ↦ hR i ▸ zero_lt_one
  have hden : ∀ i, vInf - 1 / R i + (R i) ^ 2 ≠ 0 := fun i ↦ by rw [hR i]; simpa using hvInf
  obtain ⟨hcs_pos, hguard, hsub⟩ := repairedSecondOrderDrift_sub_paperSecondOrderDrift α hcs hR_pos
    hden
  refine ⟨hcs_pos, fun i ↦ (hguard i).2, sub_eq_zero.mp (hsub.trans ?_)⟩
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by rw [hR i]; norm_num)

/-- **Mean-field cube scaling** `cs = α ^ (4 / 9)`: the domain volume is `cs ^ 3 = α ^ (4 / 3)`,
with `1 / cs ^ 3 = α ^ (-4 / 3)` and `α / cs ^ 3 = α ^ (-1 / 3)`. -/
theorem paperSecondOrderDrift_alpha_scaling {α cs : ℝ} (hα : 0 < α) (hcs : cs = α ^ (4 / 9 : ℝ)) :
    cs ^ 3 = α ^ (4 / 3 : ℝ) ∧ 1 / cs ^ 3 = α ^ (-4 / 3 : ℝ) ∧ α / cs ^ 3 = α ^ (-1 / 3 : ℝ) := by
  have hcub : cs ^ 3 = α ^ (4 / 3 : ℝ) := by
    rw [hcs, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hα.le]; norm_num
  refine ⟨hcub, ?_, ?_⟩
  · rw [hcub, one_div, ← Real.rpow_neg hα.le]; norm_num
  · calc α / cs ^ 3 = α ^ (1 : ℝ) / α ^ (4 / 3 : ℝ) := by rw [Real.rpow_one, hcub]
      _ = α ^ (-1 / 3 : ℝ) := by rw [← Real.rpow_sub hα]; norm_num

/-- **Two-sphere benchmark counterexample** (`I = 2`, `R₀ = ![5 / 2, 3 / 2]`, `α = 1000`,
`cs = 1000 ^ (4 / 9)`): the initial configuration satisfies `IsMeanFieldScaled 1000 R₀` and has
strictly positive denominators `vInf₀ - 1 / R₀ i + (R₀ i) ^ 2 > 0`, yet `paperSecondOrderDrift`
strictly disagrees with the exact substitution of `radiiDrift` into `imp1BoundarySum`. -/
theorem fineq22cor_substitution_discrepancy_twoSphere :
    let R₀ : Fin 2 → ℝ := ![(5 / 2 : ℝ), 3 / 2]
    let cs : ℝ := (1000 : ℝ) ^ (4 / 9 : ℝ)
    let vInf₀ : ℝ := initialMeanField R₀
    IsMeanFieldScaled 1000 R₀ ∧ (∀ i, 0 < vInf₀ - 1 / R₀ i + (R₀ i) ^ 2) ∧
      paperSecondOrderDrift 1000 cs R₀ vInf₀ ≠
        4 * Real.pi * (1000 / cs ^ 3) * (∑ i, (1 - R₀ i * vInf₀)) -
          (1 / cs ^ 3) * imp1BoundarySum R₀ (fun i ↦ radiiDrift vInf₀ (R₀ i)) vInf₀ := by
  intro R₀ cs vInf₀
  have hcs : 0 < cs := Real.rpow_pos_of_pos (by norm_num) _
  have hR₀ : ∀ i, 0 < R₀ i := fun i ↦ by fin_cases i <;> norm_num [R₀]
  have hv₀ : vInf₀ = 1 / 2 := by
    dsimp only [vInf₀, R₀]; rw [initialMeanField_def, Fin.sum_univ_two]; norm_num
  have hden_pos : ∀ i, 0 < vInf₀ - 1 / R₀ i + (R₀ i) ^ 2 := fun i ↦ by
    rw [hv₀]; fin_cases i <;> norm_num [R₀]
  have hden : ∀ i, vInf₀ - 1 / R₀ i + (R₀ i) ^ 2 ≠ 0 := fun i ↦ (hden_pos i).ne'
  refine ⟨isMeanFieldScaled_twoSphere, hden_pos, ?_⟩
  rw [← (repairedSecondOrderDrift_eq_sub_imp1 1000 hcs hR₀ hden).2.2]
  intro heq
  have hdiff := (repairedSecondOrderDrift_sub_paperSecondOrderDrift 1000 hcs hR₀ hden).2.2
  rw [heq, sub_self] at hdiff
  have hsum_pos : 0 < ∑ i, (1 - 1 / (R₀ i) ^ 2) * (vInf₀ - 1 / R₀ i) ^ 2 := by
    rw [Fin.sum_univ_two, hv₀]; norm_num [R₀]
  have hrhs_pos : 0 < 4 * Real.pi * (1 / cs ^ 3) *
      ∑ i, (1 - 1 / (R₀ i) ^ 2) * (vInf₀ - 1 / R₀ i) ^ 2 :=
    mul_pos (mul_pos (by positivity) (one_div_pos.mpr (pow_pos hcs 3))) hsum_pos
  linarith

/-! ### Second-Order Stochastic Approximating SDE Predicates and Inhabitation -/

section SecondOrderSDE
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Solution predicate on `[0, T]` (`0 < α`, `0 < cs`, `0 < T`) for the displayed second-order
stochastic `(I + 1)`-SDE system with drift `paperSecondOrderDrift` and non-zero denominators. -/
def SolvesPaperSecondOrderSDE {I : ℕ} (hW : IsFilteredPreBrownianReal ℱ W P) (α cs : ℝ)
    (σ : ℝ → ℝ) (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : ℝ≥0 → Ω → Fin I → ℝ)
    (vInf : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Prop :=
  0 < α ∧ 0 < cs ∧ 0 < T ∧ Adapted ℱ vInf ∧ (∀ i, Adapted ℱ (fun t ω ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ vInf t ω)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 < R t ω i) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, vInf t ω - 1 / R t ω i + (R t ω i) ^ 2 ≠ 0) ∧
  LocallyBrownianIntegrable ℱ P (fun s ω ↦
    (Set.Iic T).indicator (fun _ ↦ (1 / cs ^ 3) * exteriorVolatilityIntegral σ xc (R s ω)) s) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, R t ω i = R 0 ω i + ∫ s in Set.Iic t, radiiDrift (vInf s ω) (R s ω i)
    ∂nnvolume) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, vInf t ω = vInf 0 ω + hW.localItoIntegral (fun s ω' ↦
      (Set.Iic T).indicator (fun _ ↦ (1 / cs ^ 3) * exteriorVolatilityIntegral σ xc (R s ω')) s)
      t ω + ∫ s in Set.Iic t, paperSecondOrderDrift α cs (R s ω) (vInf s ω) ∂nnvolume)

@[simp, grind =]
theorem solvesPaperSecondOrderSDE_iff {I : ℕ} {hW : IsFilteredPreBrownianReal ℱ W P} {α cs : ℝ}
    {σ : ℝ → ℝ} {xc : Fin I → EuclideanSpace ℝ (Fin 3)} {R : ℝ≥0 → Ω → Fin I → ℝ}
    {vInf : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} : SolvesPaperSecondOrderSDE hW α cs σ xc R vInf T ↔
  0 < α ∧ 0 < cs ∧ 0 < T ∧ Adapted ℱ vInf ∧ (∀ i, Adapted ℱ (fun t ω ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ vInf t ω)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 < R t ω i) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, vInf t ω - 1 / R t ω i + (R t ω i) ^ 2 ≠ 0) ∧
  LocallyBrownianIntegrable ℱ P (fun s ω ↦
    (Set.Iic T).indicator (fun _ ↦ (1 / cs ^ 3) * exteriorVolatilityIntegral σ xc (R s ω)) s) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, R t ω i = R 0 ω i + ∫ s in Set.Iic t, radiiDrift (vInf s ω) (R s ω i)
    ∂nnvolume) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, vInf t ω = vInf 0 ω + hW.localItoIntegral (fun s ω' ↦
      (Set.Iic T).indicator (fun _ ↦ (1 / cs ^ 3) * exteriorVolatilityIntegral σ xc (R s ω')) s)
      t ω + ∫ s in Set.Iic t, paperSecondOrderDrift α cs (R s ω) (vInf s ω) ∂nnvolume) := (Iff.rfl)

/-- Solution predicate on `[0, T]` (`0 < α`, `0 < cs`, `0 < T`) for the repaired second-order
stochastic `(I + 1)`-SDE system with drift `repairedSecondOrderDrift` and non-zero denominators. -/
def SolvesRepairedSecondOrderSDE {I : ℕ} (hW : IsFilteredPreBrownianReal ℱ W P) (α cs : ℝ)
    (σ : ℝ → ℝ) (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : ℝ≥0 → Ω → Fin I → ℝ)
    (vInf : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Prop :=
  0 < α ∧ 0 < cs ∧ 0 < T ∧ Adapted ℱ vInf ∧ (∀ i, Adapted ℱ (fun t ω ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ vInf t ω)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 < R t ω i) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, vInf t ω - 1 / R t ω i + (R t ω i) ^ 2 ≠ 0) ∧
  LocallyBrownianIntegrable ℱ P (fun s ω ↦
    (Set.Iic T).indicator (fun _ ↦ (1 / cs ^ 3) * exteriorVolatilityIntegral σ xc (R s ω)) s) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, R t ω i = R 0 ω i + ∫ s in Set.Iic t, radiiDrift (vInf s ω) (R s ω i)
    ∂nnvolume) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, vInf t ω = vInf 0 ω + hW.localItoIntegral (fun s ω' ↦
      (Set.Iic T).indicator (fun _ ↦ (1 / cs ^ 3) * exteriorVolatilityIntegral σ xc (R s ω')) s)
      t ω + ∫ s in Set.Iic t, repairedSecondOrderDrift α cs (R s ω) (vInf s ω) ∂nnvolume)

@[simp, grind =]
theorem solvesRepairedSecondOrderSDE_iff {I : ℕ} {hW : IsFilteredPreBrownianReal ℱ W P} {α cs : ℝ}
    {σ : ℝ → ℝ} {xc : Fin I → EuclideanSpace ℝ (Fin 3)} {R : ℝ≥0 → Ω → Fin I → ℝ}
    {vInf : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} : SolvesRepairedSecondOrderSDE hW α cs σ xc R vInf T ↔
  0 < α ∧ 0 < cs ∧ 0 < T ∧ Adapted ℱ vInf ∧ (∀ i, Adapted ℱ (fun t ω ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ vInf t ω)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 < R t ω i) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, vInf t ω - 1 / R t ω i + (R t ω i) ^ 2 ≠ 0) ∧
  LocallyBrownianIntegrable ℱ P (fun s ω ↦
    (Set.Iic T).indicator (fun _ ↦ (1 / cs ^ 3) * exteriorVolatilityIntegral σ xc (R s ω)) s) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, R t ω i = R 0 ω i + ∫ s in Set.Iic t, radiiDrift (vInf s ω) (R s ω i)
    ∂nnvolume) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, vInf t ω = vInf 0 ω + hW.localItoIntegral (fun s ω' ↦
      (Set.Iic T).indicator (fun _ ↦ (1 / cs ^ 3) * exteriorVolatilityIntegral σ xc (R s ω')) s)
      t ω + ∫ s in Set.Iic t, repairedSecondOrderDrift α cs (R s ω) (vInf s ω) ∂nnvolume) :=
  (Iff.rfl)

/-- **Unit-radius SDE equivalence**: along trajectories where `R t ω i = 1` on `[0, T]` (`I > 0`),
`SolvesRepairedSecondOrderSDE` and `SolvesPaperSecondOrderSDE` are equivalent. -/
theorem solvesRepairedSecondOrderSDE_iff_of_forall_eq_one {I : ℕ} [NeZero I]
    {hW : IsFilteredPreBrownianReal ℱ W P} {α cs : ℝ} {σ : ℝ → ℝ}
    {xc : Fin I → EuclideanSpace ℝ (Fin 3)} {R : ℝ≥0 → Ω → Fin I → ℝ} {vInf : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} (hR1 : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, R t ω i = 1) :
    SolvesRepairedSecondOrderSDE hW α cs σ xc R vInf T ↔
      SolvesPaperSecondOrderSDE hW α cs σ xc R vInf T := by
  have i₀ : Fin I := ⟨0, NeZero.pos I⟩
  rw [solvesRepairedSecondOrderSDE_iff, solvesPaperSecondOrderSDE_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hcs ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hden ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩ <;>
  filter_upwards [hv, hR1, hden] with ω hv_ω hR1_ω hden_ω t ht
  · rw [hv_ω t ht]; congr 1
    refine setIntegral_congr_fun measurableSet_Iic fun s (hs : s ≤ t) ↦ ?_
    have hv_ne : vInf s ω ≠ 0 := by
      have hd := hden_ω s (hs.trans ht) i₀; rw [hR1_ω s (hs.trans ht) i₀] at hd; simpa using hd
    exact (repairedSecondOrderDrift_eq_of_forall_eq_one α hcs (hR1_ω s (hs.trans ht)) hv_ne).2.2
  · rw [hv_ω t ht]; congr 1
    refine setIntegral_congr_fun measurableSet_Iic fun s (hs : s ≤ t) ↦ ?_
    have hv_ne : vInf s ω ≠ 0 := by
      have hd := hden_ω s (hs.trans ht) i₀; rw [hR1_ω s (hs.trans ht) i₀] at hd; simpa using hd
    exact (repairedSecondOrderDrift_eq_of_forall_eq_one α hcs (hR1_ω s (hs.trans ht))
      hv_ne).2.2.symm

/-- **Zero-volatility stationary inhabitation** of `SolvesPaperSecondOrderSDE` at `(r₀, 1 / r₀)`. -/
theorem solvesPaperSecondOrderSDE_const_zero_volatility {I : ℕ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {α cs : ℝ}
    (hα : 0 < α) (hcs : 0 < cs) (xc : Fin I → EuclideanSpace ℝ (Fin 3)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {T : ℝ≥0} (hT : 0 < T) :
    SolvesPaperSecondOrderSDE hW α cs 0 xc (fun _ _ _ ↦ r₀) (fun _ _ ↦ 1 / r₀) T := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hzero_fn : (fun s (_ : Ω) ↦ (Set.Iic T).indicator
      (fun _ ↦ (1 / cs ^ 3) * exteriorVolatilityIntegral (0 : ℝ → ℝ) xc (fun _ ↦ r₀)) s) = 0 := by
    ext s ω; simp [exteriorVolatilityIntegral_def]
  have hden_ne : 1 / r₀ - 1 / r₀ + r₀ ^ 2 ≠ 0 := by
    rw [sub_self, zero_add]; exact pow_ne_zero 2 hr₀.ne'
  refine solvesPaperSecondOrderSDE_iff.mpr ⟨hα, hcs, hT,
    fun _ ↦ stronglyMeasurable_const.measurable, fun _ _ ↦ stronglyMeasurable_const.measurable,
    Filter.Eventually.of_forall fun _ ↦ continuous_const,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ continuous_const,
    Filter.Eventually.of_forall fun _ _ _ _ ↦ hr₀,
    Filter.Eventually.of_forall fun _ _ _ _ ↦ hden_ne, ?_,
    Filter.Eventually.of_forall fun _ _ _ _ ↦ by
      rw [one_div, radiiDrift_inv_self hr₀.ne', integral_zero, add_zero], ?_⟩
  · rw [hzero_fn]; exact ((brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const 0⟩).locallyBrownianIntegrable
  · filter_upwards [hW.localItoIntegral_zero_indist hc] with ω hω t _
    have h0 : hW.localItoIntegral 0 t ω = 0 := hω t
    have hdrift : paperSecondOrderDrift α cs (fun _ : Fin I ↦ r₀) (1 / r₀) = 0 := by
      rw [paperSecondOrderDrift_def]; simp [hr₀.ne']
    rw [hzero_fn, h0, hdrift, integral_zero, add_zero, add_zero]

/-- **Zero-volatility stationary inhabitation** of `SolvesRepairedSecondOrderSDE` at
`(r₀, 1 / r₀)`. -/
theorem solvesRepairedSecondOrderSDE_const_zero_volatility {I : ℕ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {α cs : ℝ}
    (hα : 0 < α) (hcs : 0 < cs) (xc : Fin I → EuclideanSpace ℝ (Fin 3)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {T : ℝ≥0} (hT : 0 < T) :
    SolvesRepairedSecondOrderSDE hW α cs 0 xc (fun _ _ _ ↦ r₀) (fun _ _ ↦ 1 / r₀) T := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hzero_fn : (fun s (_ : Ω) ↦ (Set.Iic T).indicator
      (fun _ ↦ (1 / cs ^ 3) * exteriorVolatilityIntegral (0 : ℝ → ℝ) xc (fun _ ↦ r₀)) s) = 0 := by
    ext s ω; simp [exteriorVolatilityIntegral_def]
  have hden_ne : 1 / r₀ - 1 / r₀ + r₀ ^ 2 ≠ 0 := by
    rw [sub_self, zero_add]; exact pow_ne_zero 2 hr₀.ne'
  refine solvesRepairedSecondOrderSDE_iff.mpr ⟨hα, hcs, hT,
    fun _ ↦ stronglyMeasurable_const.measurable, fun _ _ ↦ stronglyMeasurable_const.measurable,
    Filter.Eventually.of_forall fun _ ↦ continuous_const,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ continuous_const,
    Filter.Eventually.of_forall fun _ _ _ _ ↦ hr₀,
    Filter.Eventually.of_forall fun _ _ _ _ ↦ hden_ne, ?_,
    Filter.Eventually.of_forall fun _ _ _ _ ↦ by
      rw [one_div, radiiDrift_inv_self hr₀.ne', integral_zero, add_zero], ?_⟩
  · rw [hzero_fn]; exact ((brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const 0⟩).locallyBrownianIntegrable
  · filter_upwards [hW.localItoIntegral_zero_indist hc] with ω hω t _
    have h0 : hW.localItoIntegral 0 t ω = 0 := hω t
    have hdrift : repairedSecondOrderDrift α cs (fun _ : Fin I ↦ r₀) (1 / r₀) = 0 := by
      rw [repairedSecondOrderDrift_def]; simp [hr₀.ne']
    rw [hzero_fn, h0, hdrift, integral_zero, add_zero, add_zero]

end SecondOrderSDE

/-! ### Brownian Finite-Difference Increment Quotients and Variance Blowup -/

/-- Brownian finite-difference increment quotient `(W t₂ ω - W t₁ ω) / ((t₂ : ℝ) - t₁)`. -/
def brownianDiffQuot {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t₁ t₂ : ℝ≥0) (ω : Ω) : ℝ :=
  (W t₂ ω - W t₁ ω) / ((t₂ : ℝ) - t₁)

theorem brownianDiffQuot_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t₁ t₂ : ℝ≥0) (ω : Ω) :
    brownianDiffQuot W t₁ t₂ ω = (W t₂ ω - W t₁ ω) / ((t₂ : ℝ) - t₁) := (rfl)

/-- Multiplying `brownianDiffQuot` by a positive time step `(t₂ : ℝ) - t₁` (`t₁ < t₂`) recovers the
exact Brownian increment `W t₂ ω - W t₁ ω`. -/
theorem mul_brownianDiffQuot_eq_sub {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {t₁ t₂ : ℝ≥0} (ht : t₁ < t₂)
    (ω : Ω) : ((t₂ : ℝ) - t₁) * brownianDiffQuot W t₁ t₂ ω = W t₂ ω - W t₁ ω := by
  rw [brownianDiffQuot_def, mul_div_cancel₀ _ (sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr ht).ne')]

/-- **Zero mean and integrability** of `brownianDiffQuot` on a positive time step `t₁ < t₂`. -/
theorem integral_brownianDiffQuot_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {t₁ t₂ : ℝ≥0} (ht : t₁ < t₂) :
    0 < (t₂ : ℝ) - t₁ ∧ Integrable (brownianDiffQuot W t₁ t₂) P ∧
      ∫ ω, brownianDiffQuot W t₁ t₂ ω ∂P = 0 := by
  have hdt : 0 < (t₂ : ℝ) - t₁ := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  have hint_sub : Integrable (fun ω ↦ W t₂ ω - W t₁ ω) P :=
    (hW.integrable_eval t₂).sub (hW.integrable_eval t₁)
  have heq : brownianDiffQuot W t₁ t₂ = fun ω ↦ ((t₂ : ℝ) - t₁)⁻¹ * (W t₂ ω - W t₁ ω) := by
    ext ω; rw [brownianDiffQuot_def, div_eq_inv_mul]
  refine ⟨hdt, heq ▸ hint_sub.const_mul _, ?_⟩
  rw [heq, integral_const_mul, integral_sub (hW.integrable_eval t₂) (hW.integrable_eval t₁),
    hW.integral_eval, hW.integral_eval, sub_self, mul_zero]

/-- **Exact `1 / Δt` second moment** of `brownianDiffQuot` for `t₁ < t₂`. -/
theorem integral_sq_brownianDiffQuot_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {t₁ t₂ : ℝ≥0} (ht : t₁ < t₂) :
    0 < 1 / ((t₂ : ℝ) - t₁) ∧
      ∫ ω, (brownianDiffQuot W t₁ t₂ ω) ^ 2 ∂P = 1 / ((t₂ : ℝ) - t₁) := by
  have hdt : 0 < (t₂ : ℝ) - t₁ := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  refine ⟨one_div_pos.mpr hdt, ?_⟩
  have hsq : (fun ω ↦ (brownianDiffQuot W t₁ t₂ ω) ^ 2) =
      fun ω ↦ (((t₂ : ℝ) - t₁) ^ 2)⁻¹ * (W t₂ ω - W t₁ ω) ^ 2 := by
    ext ω; rw [brownianDiffQuot_def, div_pow, div_eq_inv_mul]
  rw [hsq, integral_const_mul, hW.integral_sq_sub_of_le ht.le]
  have hne := hdt.ne'; field_simp

/-- **Mean-square divergence (`1 / Δt → +∞`)** of `brownianDiffQuot` as `t₂ → t₁⁺`, showing that
raw finite-difference quotients blow up in `L²(P)` without multiplying by the time step `Δt`. -/
theorem tendsto_integral_sq_brownianDiffQuot_atTop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (t₁ : ℝ≥0) :
    Tendsto (fun t₂ : ℝ≥0 ↦ ∫ ω, (brownianDiffQuot W t₁ t₂ ω) ^ 2 ∂P)
      (𝓝[Set.Ioi t₁] t₁) atTop := by
  have heq : (fun t₂ : ℝ≥0 ↦ ∫ ω, (brownianDiffQuot W t₁ t₂ ω) ^ 2 ∂P) =ᶠ[𝓝[Set.Ioi t₁] t₁]
      fun t₂ : ℝ≥0 ↦ ((t₂ : ℝ) - t₁)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t₂ (ht : t₁ < t₂)
    rw [(integral_sq_brownianDiffQuot_eq hW ht).2, one_div]
  refine Tendsto.congr' heq.symm
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩))
  · have hsub : Tendsto (fun t₂ : ℝ≥0 ↦ (t₂ : ℝ) - (t₁ : ℝ)) (𝓝 t₁) (𝓝 ((t₁ : ℝ) - (t₁ : ℝ))) :=
      (NNReal.continuous_coe.tendsto t₁).sub (tendsto_const_nhds (x := (t₁ : ℝ)))
    rw [sub_self] at hsub
    exact hsub.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t₂ (ht : t₁ < t₂) using
      sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)

end Papers.arxiv_2012_13432
end
