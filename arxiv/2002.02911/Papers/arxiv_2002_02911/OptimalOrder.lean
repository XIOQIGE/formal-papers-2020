module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Andrea Serio, "Concrete
   method for recovering the Euler characteristic of quantum graphs", arXiv:2002.02911,
   https://arxiv.org/abs/2002.02911v2, DOI: https://doi.org/10.1088/1751-8121/ab95c1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2002_02911.CosinePowerFamily

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tail Error Function, Lambert-$W$ Unimodality, and Existence of Optimal Order

Section 4.1 analytic optimization machinery from `arXiv:2002.02911v2`
(`main.tex`, lines 504--579): the continuous remainder bound
$\varepsilon(\mu, \gamma, \alpha, \beta)$, Robbins--Stirling comparison, inversion curve
$\beta(\overline{\varepsilon}, M, \rho, \alpha)$, critical order
$\alpha^*(\overline{\varepsilon}, \rho)$ via $W_0(1)$, strict unimodality of $\beta$, and
existence of minimal feasible $(J^*, d^*)$.

## Main declarations

- `Papers.arxiv_2002_02911.remUpperBound`, `Papers.arxiv_2002_02911.optBeta`,
  `Papers.arxiv_2002_02911.alphaStar`, `Papers.arxiv_2002_02911.IsFeasibleOrder`
- `Papers.arxiv_2002_02911.stirling_robbins_weak`,
  `Papers.arxiv_2002_02911.integral_cosPowMajorant_eq`,
  `Papers.arxiv_2002_02911.tailIntegral_cosPowTestFun_le_remUpperBound`
- `Papers.arxiv_2002_02911.remUpperBound_optBeta_eq`,
  `Papers.arxiv_2002_02911.isFeasibleOrder_iff_ceil_optBeta_le`,
  `Papers.arxiv_2002_02911.deriv_optBeta_eq_zero_iff`,
  `Papers.arxiv_2002_02911.strictAntiOn_optBeta`,
  `Papers.arxiv_2002_02911.strictMonoOn_optBeta`,
  `Papers.arxiv_2002_02911.exists_optJ_optD`

## Source correspondence

- `main.tex`: lines 516--526, lines 541--575.

## Formalization Notes

None (`IsFeasibleOrder` incorporates Section 4.1's standing domain condition $M + \rho d < J$ from
lines 514 and 556).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2002_02911

/-! ### 1. Definitions and Basic API -/

section Defs

/-- Tail remainder upper bound $\varepsilon(\mu, \gamma, \alpha, \beta)$ from `main.tex`
Eq.  (lines 523--525). -/
noncomputable def remUpperBound (μ γ α β : ℝ) : ℝ :=
  α ^ (2 * α) * Real.exp (-2 * α + 1 / 6) * γ ^ (2 * α + 1) / (β - μ - γ * α) ^ (2 * α)

/-- Definitional unfolding of `remUpperBound`. -/
theorem remUpperBound_def (μ γ α β : ℝ) :
    remUpperBound μ γ α β =
      α ^ (2 * α) * Real.exp (-2 * α + 1 / 6) * γ ^ (2 * α + 1) /
        (β - μ - γ * α) ^ (2 * α) := by rfl

/-- Specialization of `remUpperBound` at $\alpha = 0$. -/
theorem remUpperBound_zero_alpha (μ γ β : ℝ) :
    remUpperBound μ γ 0 β = Real.exp (1 / 6) * γ := by
  rw [remUpperBound_def]
  simp

@[simp, grind =]
theorem remUpperBound_zero_gamma (μ : ℝ) {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    remUpperBound μ 0 α β = 0 := by
  rw [remUpperBound_def, Real.zero_rpow (by linarith)]
  simp

/-- Nonnegativity of `remUpperBound μ γ α β` for `0 ≤ α`, `0 ≤ γ`, and `μ + γ * α ≤ β`. -/
theorem remUpperBound_nonneg {μ γ α β : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hβ : μ + γ * α ≤ β) :
    0 ≤ remUpperBound μ γ α β := by
  rw [remUpperBound_def]
  have hdiff : 0 ≤ β - μ - γ * α := by linarith
  positivity

/-- Positivity of `remUpperBound μ γ α β` for `0 < α`, `0 < γ`, and `μ + γ * α < β`. -/
theorem remUpperBound_pos {μ γ α β : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hβ : μ + γ * α < β) :
    0 < remUpperBound μ γ α β := by
  rw [remUpperBound_def]
  have hdiff : 0 < β - μ - γ * α := by linarith
  positivity

/-- Optimal eigenvalue-count curve $\beta(\overline{\varepsilon}, M, \rho, \alpha)$ solving
$\varepsilon(M, \rho, \alpha, \beta) = \overline{\varepsilon}$ (`main.tex` Eq. ).
-/
noncomputable def optBeta (εBar M ρ α : ℝ) : ℝ :=
  M + ρ * α * (1 + Real.exp (-1) * (Real.exp (1 / 6) * ρ / εBar) ^ (1 / (2 * α)))

/-- Definitional unfolding of `optBeta`. -/
theorem optBeta_def (εBar M ρ α : ℝ) :
    optBeta εBar M ρ α =
      M + ρ * α * (1 + Real.exp (-1) * (Real.exp (1 / 6) * ρ / εBar) ^ (1 / (2 * α))) := by rfl

@[simp, grind =]
theorem optBeta_zero (εBar M ρ : ℝ) : optBeta εBar M ρ 0 = M := by
  simp [optBeta_def]

@[simp, grind =]
theorem optBeta_zero_rho (εBar M α : ℝ) : optBeta εBar M 0 α = M := by
  simp [optBeta_def]

/-- For `ρ > 0`, `εBar > 0`, and `α > 0`, `M + ρ * α < optBeta εBar M ρ α`. -/
theorem lt_optBeta_of_pos {εBar M ρ α : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar) (hα : 0 < α) :
    M + ρ * α < optBeta εBar M ρ α := by
  rw [optBeta_def]
  have hrpow : 0 < (Real.exp (1 / 6) * ρ / εBar) ^ (1 / (2 * α)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hadd : 0 < ρ * α * (Real.exp (-1) * (Real.exp (1 / 6) * ρ / εBar) ^ (1 / (2 * α))) := by
    positivity
  linarith

/-- Critical continuous order $\alpha^*(\overline{\varepsilon}, \rho)$ where
$\frac{d}{d\alpha}\beta(\overline{\varepsilon}, M, \rho, \alpha) = 0$ (`main.tex` lines 545, 572).
-/
noncomputable def alphaStar (εBar ρ : ℝ) : ℝ :=
  (1 / (2 * (1 + Real.lambertW 1))) * Real.log (Real.exp (1 / 6) * ρ / εBar)

/-- Definitional unfolding of `alphaStar`. -/
theorem alphaStar_def (εBar ρ : ℝ) :
    alphaStar εBar ρ =
      (1 / (2 * (1 + Real.lambertW 1))) * Real.log (Real.exp (1 / 6) * ρ / εBar) := by rfl

/-- Positivity characterization of `alphaStar εBar ρ` for `ρ > 0` and `εBar > 0`. -/
theorem alphaStar_pos_iff {εBar ρ : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar) :
    0 < alphaStar εBar ρ ↔ εBar < Real.exp (1 / 6) * ρ := by
  have hW : 0 < Real.lambertW 1 := Real.lambertW_pos one_pos
  have hc : 0 < 1 / (2 * (1 + Real.lambertW 1)) := by positivity
  rw [alphaStar_def, mul_pos_iff_of_pos_left hc, Real.log_pos_iff (by positivity), one_lt_div hε]

/-- Domain-guarded feasibility predicate for test-function order `d : ℕ+` and eigenvalue count
`J : ℕ`: requires $M + \rho d < J$ (matching `main.tex` lines 514, 556) and
$\varepsilon(M, \rho, d, J) \le \overline{\varepsilon}$. -/
def IsFeasibleOrder (M ρ εBar : ℝ) (d : ℕ+) (J : ℕ) : Prop :=
  M + ρ * (d : ℝ) < (J : ℝ) ∧ remUpperBound M ρ d J ≤ εBar

/-- Definitional unfolding of `IsFeasibleOrder`. -/
theorem isFeasibleOrder_def (M ρ εBar : ℝ) (d : ℕ+) (J : ℕ) :
    IsFeasibleOrder M ρ εBar d J ↔
      M + ρ * (d : ℝ) < (J : ℝ) ∧ remUpperBound M ρ d J ≤ εBar := Iff.rfl

@[simp, grind =]
theorem isFeasibleOrder_iff (M ρ εBar : ℝ) (d : ℕ+) (J : ℕ) :
    IsFeasibleOrder M ρ εBar d J ↔
      M + ρ * (d : ℝ) < (J : ℝ) ∧ remUpperBound M ρ d J ≤ εBar := Iff.rfl

end Defs

/-! ### 2. Robbins--Stirling Comparison and Tail-Majorant Integral Bound -/

section StirlingComparison

/-- Weakened Robbins--Stirling upper bound for `d!` (`1 ≤ d`) used in `main.tex` line 518:
$d! \le \sqrt{2\pi d}\, d^d e^{-d + 1/12}$. -/
theorem stirling_robbins_weak {d : ℕ} (hd : 1 ≤ d) :
    (d.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ d * Real.exp (-(d : ℝ) + 1 / 12) := by
  have hlt := Real.factorial_lt_stirling_robbins hd
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp_pow : ((d : ℝ) / Real.exp 1) ^ d = (d : ℝ) ^ d * Real.exp (-(d : ℝ)) := by
    rw [div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
  have hexp_le : Real.exp (1 / (12 * (d : ℝ))) ≤ Real.exp (1 / 12) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ d * Real.exp (-(d : ℝ)) := by
    positivity
  refine hlt.le.trans ?_
  calc
    Real.sqrt (2 * Real.pi * d) * ((d : ℝ) / Real.exp 1) ^ d * Real.exp (1 / (12 * (d : ℝ)))
        = Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ d * Real.exp (-(d : ℝ)) *
            Real.exp (1 / (12 * (d : ℝ))) := by rw [hexp_pow]; ring
    _ ≤ Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ d * Real.exp (-(d : ℝ)) * Real.exp (1 / 12) :=
          mul_le_mul_of_nonneg_left hexp_le hsqrt_nn
    _ = Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ d * Real.exp (-(d : ℝ) + 1 / 12) := by
          rw [Real.exp_add]; ring

/-- Algebraic comparison connecting `main.tex` line 516 to Eq. :
for $1 \le d$, $0 < \gamma$, and $\mu + \gamma d < \beta$,
$\frac{(d!)^2 \gamma^{2d+1}}{2\pi d (\beta - \mu - \gamma d)^{2d}} \le
\varepsilon(\mu, \gamma, d, \beta)$. -/
theorem tailMajorantBound_le_remUpperBound {μ γ β : ℝ} {d : ℕ} (hd : 1 ≤ d) (hγ : 0 < γ)
    (hβ : μ + γ * d < β) :
    ((d.factorial : ℝ) ^ 2 * γ ^ (2 * d + 1)) / (2 * Real.pi * d * (β - μ - γ * d) ^ (2 * d)) ≤
      remUpperBound μ γ d β := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiff_pos : 0 < β - μ - γ * d := by linarith
  have hsq : (d.factorial : ℝ) ^ 2 ≤
      (2 * Real.pi * d) * (d : ℝ) ^ (2 * d) * Real.exp (-2 * (d : ℝ) + 1 / 6) := by
    have hpow := pow_le_pow_left₀ (by positivity) (stirling_robbins_weak hd) 2
    refine hpow.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← Real.exp_nat_mul]
    congr 2
    · rw [mul_comm d 2]
    · push_cast; ring
  have hdiv : ((d.factorial : ℝ) ^ 2 * γ ^ (2 * d + 1)) /
        (2 * Real.pi * (d : ℝ) * (β - μ - γ * d) ^ (2 * d)) ≤
      ((2 * Real.pi * d) * (d : ℝ) ^ (2 * d) * Real.exp (-2 * (d : ℝ) + 1 / 6) *
        γ ^ (2 * d + 1)) / (2 * Real.pi * (d : ℝ) * (β - μ - γ * d) ^ (2 * d)) := by
    gcongr
  refine hdiv.trans_eq ?_
  rw [remUpperBound_def,
    show (d : ℝ) ^ (2 * (d : ℝ)) = (d : ℝ) ^ (2 * d) from by
      rw [show 2 * (d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
    show γ ^ (2 * (d : ℝ) + 1) = γ ^ (2 * d + 1) from by
      rw [show 2 * (d : ℝ) + 1 = ((2 * d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
    show (β - μ - γ * d) ^ (2 * (d : ℝ)) = (β - μ - γ * d) ^ (2 * d) from by
      rw [show 2 * (d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]]
  have hpi_d : (2 * Real.pi * (d : ℝ)) ≠ 0 := by positivity
  have hdiff_pow : (β - μ - γ * d) ^ (2 * d) ≠ 0 := pow_ne_zero _ hdiff_pos.ne'
  field_simp [hpi_d, hdiff_pow]

/-- Exact evaluation of the tail-majorant integral from `main.tex` line 516:
for $1 \le d$, $0 < \gamma$, and $\mu + \gamma d < \beta$, the improper integral
$\frac{\gamma}{\pi} \int_{2\pi(\beta - \mu)/\gamma}^{+\infty}
\frac{(d!)^2}{2\pi (k / (2\pi) - d)^{2d+1}}\,dk$ converges and equals
$\frac{(d!)^2 \gamma^{2d+1}}{2\pi d (\beta - \mu - \gamma d)^{2d}}$. -/
theorem integral_cosPowMajorant_eq {μ γ β : ℝ} {d : ℕ} (hd : 1 ≤ d) (hγ : 0 < γ)
    (hβ : μ + γ * d < β) :
    IntegrableOn
        (fun k : ℝ ↦ (d.factorial : ℝ) ^ 2 / (2 * Real.pi * (k / (2 * Real.pi) - d) ^ (2 * d + 1)))
        (Set.Ioi (2 * Real.pi * (β - μ) / γ)) ∧
      (γ / Real.pi) *
          ∫ k in Set.Ioi (2 * Real.pi * (β - μ) / γ),
            (d.factorial : ℝ) ^ 2 / (2 * Real.pi * (k / (2 * Real.pi) - d) ^ (2 * d + 1)) =
        ((d.factorial : ℝ) ^ 2 * γ ^ (2 * d + 1)) /
          (2 * Real.pi * d * (β - μ - γ * d) ^ (2 * d)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiff_pos : 0 < β - μ - γ * d := by linarith
  set a : ℝ := 2 * Real.pi * (β - μ) / γ
  set c : ℝ := 2 * Real.pi * (β - μ - γ * d) / γ
  have hc_pos : 0 < c := by positivity
  have ha_sub : a - 2 * Real.pi * d = c := by dsimp [a, c]; field_simp [hγ.ne']
  set C : ℝ := (d.factorial : ℝ) ^ 2 * (2 * Real.pi) ^ (2 * d)
  have hrew : ∀ k : ℝ, 2 * Real.pi * d < k →
      (d.factorial : ℝ) ^ 2 / (2 * Real.pi * (k / (2 * Real.pi) - d) ^ (2 * d + 1)) =
        C * (k - 2 * Real.pi * d) ^ (-(2 * (d : ℝ) + 1)) := by
    intro k hk
    have hkd : 0 < k - 2 * Real.pi * d := sub_pos.mpr hk
    have hdiv : k / (2 * Real.pi) - d = (k - 2 * Real.pi * d) / (2 * Real.pi) := by
      field_simp [Real.two_pi_pos.ne']
    rw [hdiv, div_pow, Real.rpow_neg hkd.le,
      show (2 * (d : ℝ) + 1) = ((2 * d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    dsimp [C]; field_simp [Real.pi_ne_zero, hkd.ne']; ring
  have hlt_neg1 : -(2 * (d : ℝ) + 1) < -1 := by linarith
  have hint_u : IntegrableOn (fun u : ℝ ↦ C * u ^ (-(2 * (d : ℝ) + 1))) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt hlt_neg1 hc_pos).const_mul C
  have hIoi_eq :
      (Set.Ioi a).indicator (fun k : ℝ ↦ C * (k - 2 * Real.pi * d) ^ (-(2 * (d : ℝ) + 1))) =
      fun k : ℝ ↦ ((Set.Ioi c).indicator (fun u : ℝ ↦ C * u ^ (-(2 * (d : ℝ) + 1))))
        (k - 2 * Real.pi * d) := by
    ext k; simp only [Set.indicator_apply, Set.mem_Ioi, ← ha_sub]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)
  have hint_shift : IntegrableOn (fun k : ℝ ↦ C * (k - 2 * Real.pi * d) ^ (-(2 * (d : ℝ) + 1)))
      (Set.Ioi a) := by
    rw [← integrable_indicator_iff measurableSet_Ioi, hIoi_eq]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hint_u).comp_sub_right (2 * Real.pi * d)
  have ha_gt : 2 * Real.pi * d < a := by rw [← sub_pos, ha_sub]; exact hc_pos
  have hint_orig : IntegrableOn
      (fun k : ℝ ↦ (d.factorial : ℝ) ^ 2 / (2 * Real.pi * (k / (2 * Real.pi) - d) ^ (2 * d + 1)))
      (Set.Ioi a) :=
    hint_shift.congr_fun (fun k hk ↦ (hrew k (ha_gt.trans hk)).symm) measurableSet_Ioi
  have hint_eq : ∫ k in Set.Ioi a,
        (d.factorial : ℝ) ^ 2 / (2 * Real.pi * (k / (2 * Real.pi) - d) ^ (2 * d + 1)) =
      ∫ u in Set.Ioi c, C * u ^ (-(2 * (d : ℝ) + 1)) := by
    calc
      ∫ k in Set.Ioi a,
          (d.factorial : ℝ) ^ 2 / (2 * Real.pi * (k / (2 * Real.pi) - d) ^ (2 * d + 1))
          = ∫ k in Set.Ioi a, C * (k - 2 * Real.pi * d) ^ (-(2 * (d : ℝ) + 1)) :=
            setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ hrew k (ha_gt.trans hk)
      _ = ∫ k : ℝ, (Set.Ioi a).indicator
            (fun k : ℝ ↦ C * (k - 2 * Real.pi * d) ^ (-(2 * (d : ℝ) + 1))) k :=
            (integral_indicator measurableSet_Ioi).symm
      _ = ∫ u : ℝ, (Set.Ioi c).indicator (fun u : ℝ ↦ C * u ^ (-(2 * (d : ℝ) + 1))) u := by
            rw [hIoi_eq]; exact integral_sub_right_eq_self _ (2 * Real.pi * d)
      _ = ∫ u in Set.Ioi c, C * u ^ (-(2 * (d : ℝ) + 1)) := integral_indicator measurableSet_Ioi
  refine ⟨hint_orig, ?_⟩
  rw [hint_eq, integral_const_mul, integral_Ioi_rpow_of_lt hlt_neg1 hc_pos]
  have hc_pow : c ^ (-(2 * (d : ℝ) + 1) + 1) = (c ^ (2 * d))⁻¹ := by
    rw [show -(2 * (d : ℝ) + 1) + 1 = -((2 * d : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hc_pos.le, Real.rpow_natCast]
  rw [hc_pow, show -(2 * (d : ℝ) + 1) + 1 = -(2 * (d : ℝ)) by ring]
  dsimp [C, c]
  rw [div_pow, mul_pow, mul_pow]
  field_simp [Real.pi_ne_zero, hd_pos.ne', hγ.ne', hdiff_pos.ne']
  ring

/-- Tail integral bound for `cosPowTestFun d` (`main.tex` lines 512--522, Eq. ):
for $1 \le d$, $t > 0$, $L > 0$, and $M + 2 t L d < J$,
$\frac{2 t L}{\pi} \int_{\frac{\pi}{t L}(J - M)}^{+\infty} F_{\varphi_d}(k)\,dk \le
\varepsilon(M, 2 t L, d, J)$. -/
theorem tailIntegral_cosPowTestFun_le_remUpperBound {M t L : ℝ} {d J : ℕ} (hd : 1 ≤ d)
    (ht : 0 < t) (hL : 0 < L) (hJ : M + 2 * t * L * d < (J : ℝ)) :
    (2 * t * L / Real.pi) *
        ∫ k in Set.Ioi (Real.pi / (t * L) * ((J : ℝ) - M)), testMajorant (cosPowTestFun d) k ≤
      remUpperBound M (2 * t * L) d J := by
  have hγ : 0 < 2 * t * L := by positivity
  have hJ' : M + (2 * t * L) * d < (J : ℝ) := by linarith
  have hlim : Real.pi / (t * L) * ((J : ℝ) - M) = 2 * Real.pi * ((J : ℝ) - M) / (2 * t * L) := by
    field_simp [ht.ne', hL.ne']
  rw [hlim]
  obtain ⟨hint_maj, heq_maj⟩ := integral_cosPowMajorant_eq hd hγ hJ'
  have ha_gt : 2 * Real.pi * d < 2 * Real.pi * ((J : ℝ) - M) / (2 * t * L) := by
    rw [lt_div_iff₀ hγ]; nlinarith [Real.pi_pos]
  have ha_pos : 0 < 2 * Real.pi * ((J : ℝ) - M) / (2 * t * L) :=
    lt_of_le_of_lt (by positivity) ha_gt
  have hint_F : IntegrableOn (testMajorant (cosPowTestFun d))
      (Set.Ioi (2 * Real.pi * ((J : ℝ) - M) / (2 * t * L))) :=
    (isAdmissibleTestFun_cosPowTestFun hd).integrableOn_testMajorant.mono_set
      (Set.Ioi_subset_Ioi ha_pos.le)
  have hmono : ∫ k in Set.Ioi (2 * Real.pi * ((J : ℝ) - M) / (2 * t * L)),
        testMajorant (cosPowTestFun d) k ≤
      ∫ k in Set.Ioi (2 * Real.pi * ((J : ℝ) - M) / (2 * t * L)),
        (d.factorial : ℝ) ^ 2 / (2 * Real.pi * (k / (2 * Real.pi) - d) ^ (2 * d + 1)) :=
    setIntegral_mono_on hint_F hint_maj measurableSet_Ioi fun k hk ↦
      testMajorant_cosPowTestFun_le (ha_gt.trans (Set.mem_Ioi.mp hk))
  have hscaled := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * t * L / Real.pi)
  exact hscaled.trans (heq_maj.trans_le (tailMajorantBound_le_remUpperBound hd hγ hJ'))

end StirlingComparison

/-! ### 3. Inversion and Monotonicity of `remUpperBound` and `optBeta` -/

section InversionAndMono

/-- Exact inversion identity (`main.tex` line 556, Eq. ): for $\rho > 0$,
$\overline{\varepsilon} > 0$, and $\alpha > 0$,
$\varepsilon(M, \rho, \alpha, \beta(\overline{\varepsilon}, M, \rho, \alpha)) =
\overline{\varepsilon}$. -/
@[simp, grind =]
theorem remUpperBound_optBeta_eq (M : ℝ) {ρ εBar α : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar)
    (hα : 0 < α) :
    remUpperBound M ρ α (optBeta εBar M ρ α) = εBar := by
  rw [remUpperBound_def, optBeta_def]
  set C : ℝ := Real.exp (1 / 6) * ρ / εBar
  have hC : 0 < C := by positivity
  rw [show M + ρ * α * (1 + Real.exp (-1) * C ^ (1 / (2 * α))) - M - ρ * α =
      ρ * α * Real.exp (-1) * C ^ (1 / (2 * α)) by ring]
  have hCrpow_pos : 0 < C ^ (1 / (2 * α)) := Real.rpow_pos_of_pos hC _
  have hden_rpow :
      (ρ * α * Real.exp (-1) * C ^ (1 / (2 * α))) ^ (2 * α) =
        ρ ^ (2 * α) * α ^ (2 * α) * Real.exp (-2 * α) * C := by
    rw [Real.mul_rpow (by positivity) hCrpow_pos.le,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow hρ.le hα.le,
      ← Real.rpow_mul hC.le, one_div_mul_cancel (by positivity), Real.rpow_one, ← Real.exp_mul,
      show (-1 : ℝ) * (2 * α) = -2 * α by ring]
  rw [hden_rpow, Real.rpow_add_one hρ.ne' (2 * α), Real.exp_add]
  dsimp [C]
  have h1 : α ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  have h2 : ρ ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  field_simp [h1, h2, Real.exp_ne_zero _, hρ.ne', hε.ne']

/-- On the open domain $\beta > M + \rho \alpha$ (with $\rho, \overline{\varepsilon}, \alpha > 0$),
$\varepsilon(M, \rho, \alpha, \beta) \le \overline{\varepsilon} \iff
\beta(\overline{\varepsilon}, M, \rho, \alpha) \le \beta$. -/
theorem remUpperBound_le_iff_optBeta_le {M ρ εBar α β : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar)
    (hα : 0 < α) (hβ : M + ρ * α < β) :
    remUpperBound M ρ α β ≤ εBar ↔ optBeta εBar M ρ α ≤ β := by
  have hnum : 0 < α ^ (2 * α) * Real.exp (-2 * α + 1 / 6) * ρ ^ (2 * α + 1) := by positivity
  have hu : 0 < β - M - ρ * α := by linarith
  have hustar : 0 < optBeta εBar M ρ α - M - ρ * α := by
    linarith [lt_optBeta_of_pos hρ hε hα (M := M)]
  conv_lhs => rw [← remUpperBound_optBeta_eq M hρ hε hα, remUpperBound_def, remUpperBound_def]
  rw [div_le_div_iff_of_pos_left hnum (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hustar _),
    Real.rpow_le_rpow_iff hustar.le hu.le (by positivity)]
  constructor <;> intro h <;> linarith

/-- Equivalence between `IsFeasibleOrder M ρ εBar d J` and `optBeta εBar M ρ d ≤ J`. -/
theorem isFeasibleOrder_iff_optBeta_le {M ρ εBar : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar)
    (d : ℕ+) (J : ℕ) :
    IsFeasibleOrder M ρ εBar d J ↔ optBeta εBar M ρ d ≤ (J : ℝ) := by
  have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
  rw [isFeasibleOrder_def]
  constructor
  · rintro ⟨hdom, hle⟩; exact (remUpperBound_le_iff_optBeta_le hρ hε hd hdom).mp hle
  · intro hle
    have hdom : M + ρ * (d : ℝ) < (J : ℝ) := (lt_optBeta_of_pos hρ hε hd).trans_le hle
    exact ⟨hdom, (remUpperBound_le_iff_optBeta_le hρ hε hd hdom).mpr hle⟩

/-- Characterization of the minimal feasible eigenvalue count (`main.tex` line 561): for
$\rho, \overline{\varepsilon} > 0$, $d \in \mathbb{N}^+$, and $J \in \mathbb{N}$,
`IsFeasibleOrder M ρ εBar d J` holds iff
$\lceil \beta(\overline{\varepsilon}, M, \rho, d) \rceil \le J$. -/
theorem isFeasibleOrder_iff_ceil_optBeta_le {M ρ εBar : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar)
    (d : ℕ+) (J : ℕ) :
    IsFeasibleOrder M ρ εBar d J ↔ Int.ceil (optBeta εBar M ρ d) ≤ (J : ℤ) := by
  rw [isFeasibleOrder_iff_optBeta_le hρ hε d J, Int.ceil_le]
  rfl

/-- Strict antitonicity of $\beta \mapsto \varepsilon(\mu, \gamma, \alpha, \beta)$ on
$(\mu + \gamma \alpha, +\infty)$ (`main.tex` Remark ). -/
theorem strictAntiOn_remUpperBound (μ : ℝ) {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    StrictAntiOn (remUpperBound μ γ α) (Set.Ioi (μ + γ * α)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  rw [remUpperBound_def, remUpperBound_def]
  have hnum : 0 < α ^ (2 * α) * Real.exp (-2 * α + 1 / 6) * γ ^ (2 * α + 1) := by positivity
  have hu₁ : 0 < β₁ - μ - γ * α := sub_pos.mpr (by linarith [Set.mem_Ioi.mp hβ₁])
  refine div_lt_div_of_pos_left hnum (Real.rpow_pos_of_pos hu₁ _) ?_
  exact Real.rpow_lt_rpow hu₁.le (by linarith) (by positivity)

/-- Decay $\varepsilon(\mu, \gamma, \alpha, \beta) \to 0$ as $\beta \to +\infty$
(`main.tex` Remark ). -/
theorem tendsto_remUpperBound_atTop_zero (μ : ℝ) {γ α : ℝ} (hα : 0 < α) :
    Tendsto (remUpperBound μ γ α) atTop (𝓝 0) := by
  have hsub : Tendsto (fun β : ℝ ↦ β - μ - γ * α) atTop atTop := by
    have heq : (fun β : ℝ ↦ β - μ - γ * α) = fun β ↦ β + (-(μ + γ * α)) := by ext β; ring
    rw [heq]
    exact tendsto_id.atTop_add tendsto_const_nhds
  have hrpow : Tendsto (fun β : ℝ ↦ (β - μ - γ * α) ^ (2 * α)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * α)).comp hsub
  have hdiv : Tendsto
      (fun β : ℝ ↦ (α ^ (2 * α) * Real.exp (-2 * α + 1 / 6) * γ ^ (2 * α + 1)) /
        (β - μ - γ * α) ^ (2 * α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hrpow
  exact hdiv.congr fun β ↦ (remUpperBound_def μ γ α β).symm

end InversionAndMono

/-! ### 4. Calculus and Unimodality of `optBeta` -/

section OptBetaCalculus

/-- Exact derivative of $\alpha \mapsto \beta(\overline{\varepsilon}, M, \rho, \alpha)$ on
$(0, \infty)$ (`main.tex` line 564). -/
theorem hasDerivAt_optBeta (εBar M : ℝ) {ρ α : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar) (hα : 0 < α) :
    HasDerivAt (optBeta εBar M ρ)
      (ρ * (1 + Real.exp (-1) * (Real.exp (1 / 6) * ρ / εBar) ^ (1 / (2 * α)) *
        (1 - 1 / (2 * α) * Real.log (Real.exp (1 / 6) * ρ / εBar)))) α := by
  set C : ℝ := Real.exp (1 / 6) * ρ / εBar
  have hC : 0 < C := by positivity
  set L : ℝ := Real.log C
  have h_inv : HasDerivAt (fun x : ℝ ↦ 1 / (2 * x)) (-(1 / (2 * α ^ 2))) α := by
    have hmul : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 α := by
      simpa using (hasDerivAt_id α).const_mul (2 : ℝ)
    refine ((hasDerivAt_const α (1 : ℝ)).div hmul (by positivity)).congr_deriv ?_
    field_simp [hα.ne']; ring
  have h_exp : HasDerivAt (fun x : ℝ ↦ C ^ (1 / (2 * x)))
      (C ^ (1 / (2 * α)) * (-(1 / (2 * α ^ 2)) * L)) α := by
    have hrpow : (fun x : ℝ ↦ C ^ (1 / (2 * x))) = fun x : ℝ ↦ Real.exp (L * (1 / (2 * x))) := by
      ext x; rw [Real.rpow_def_of_pos hC, mul_comm]
    rw [hrpow]
    refine ((h_inv.const_mul L).exp).congr_deriv ?_
    rw [← Real.rpow_def_of_pos hC]; ring
  have h_prod : HasDerivAt (fun x : ℝ ↦ x * C ^ (1 / (2 * x)))
      (C ^ (1 / (2 * α)) * (1 - 1 / (2 * α) * L)) α := by
    refine ((hasDerivAt_id α).mul h_exp).congr_deriv ?_
    simp only [id, one_mul]; field_simp [hα.ne']; ring
  have h_full : HasDerivAt
      (fun x : ℝ ↦ M + ρ * (x + Real.exp (-1) * (x * C ^ (1 / (2 * x)))))
      (ρ * (1 + Real.exp (-1) * C ^ (1 / (2 * α)) * (1 - 1 / (2 * α) * L))) α := by
    have h1 := (hasDerivAt_id α).add (h_prod.const_mul (Real.exp (-1)))
    refine ((hasDerivAt_const α M).add (h1.const_mul ρ)).congr_deriv ?_
    simp only [zero_add]; ring
  refine h_full.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [optBeta_def]; ring

/-- Value of `deriv (optBeta εBar M ρ) α` for `ρ, εBar, α > 0`. -/
theorem deriv_optBeta_eq (εBar M : ℝ) {ρ α : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar) (hα : 0 < α) :
    deriv (optBeta εBar M ρ) α =
      ρ * (1 + Real.exp (-1) * (Real.exp (1 / 6) * ρ / εBar) ^ (1 / (2 * α)) *
        (1 - 1 / (2 * α) * Real.log (Real.exp (1 / 6) * ρ / εBar))) :=
  (hasDerivAt_optBeta εBar M hρ hε hα).deriv

/-- Substitution $s := \frac{1}{2\alpha} \ln(e^{1/6}\rho/\overline{\varepsilon}) - 1$
(`main.tex` lines 566--570):
$\frac{d}{d\alpha}\beta(\overline{\varepsilon}, M, \rho, \alpha) = \rho (1 - s e^s)$. -/
theorem deriv_optBeta_eq_mul_sub (εBar M : ℝ) {ρ α : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar)
    (hα : 0 < α) :
    let s : ℝ := 1 / (2 * α) * Real.log (Real.exp (1 / 6) * ρ / εBar) - 1
    deriv (optBeta εBar M ρ) α = ρ * (1 - s * Real.exp s) := by
  intro s
  rw [deriv_optBeta_eq εBar M hρ hε hα]
  set C : ℝ := Real.exp (1 / 6) * ρ / εBar
  have hC : 0 < C := by positivity
  have hs : 1 / (2 * α) * Real.log C = s + 1 := by dsimp [s]; ring
  rw [show C ^ (1 / (2 * α)) = Real.exp (s + 1) from by rw [Real.rpow_def_of_pos hC, mul_comm, hs],
    Real.exp_add, hs]
  have hexp_cancel : Real.exp (-1) * (Real.exp s * Real.exp 1) = Real.exp s := by
    calc
      Real.exp (-1) * (Real.exp s * Real.exp 1) = (Real.exp (-1) * Real.exp 1) * Real.exp s := by
        ring
      _ = Real.exp s := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc
    ρ * (1 + Real.exp (-1) * (Real.exp s * Real.exp 1) * (1 - (s + 1)))
        = ρ * (1 + Real.exp s * (-s)) := by rw [hexp_cancel]; ring
    _ = ρ * (1 - s * Real.exp s) := by ring

/-- Characterizing properties of $W_0(1)$ (`main.tex` Remark ): $0 < W_0(1)$
and $W_0(1) e^{W_0(1)} = 1$. -/
theorem lambertW_one_spec :
    0 < Real.lambertW 1 ∧ Real.lambertW 1 * Real.exp (Real.lambertW 1) = 1 :=
  ⟨Real.lambertW_pos one_pos,
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)] : -Real.exp (-1) ≤ 1)⟩

/-- Uniqueness characterization of $W_0(1)$ (`main.tex` Remark ):
for $s \ge -1$ (in particular $s > 0$), $s e^s = 1 \iff s = W_0(1)$. -/
theorem mul_exp_eq_one_iff_eq_lambertW_one {s : ℝ} (hs : -1 ≤ s) :
    s * Real.exp s = 1 ↔ s = Real.lambertW 1 := by
  have hx : -Real.exp (-1) ≤ (1 : ℝ) := by linarith [Real.exp_pos (-1)]
  rw [← Real.lambertW_eq_iff hx hs, eq_comm]

private lemma one_sub_mul_exp_sign {s : ℝ} :
    (s = Real.lambertW 1 → 1 - s * Real.exp s = 0) ∧
    (s < Real.lambertW 1 → 0 < 1 - s * Real.exp s) ∧
    (Real.lambertW 1 < s → 1 - s * Real.exp s < 0) := by
  have hx : -Real.exp (-1) ≤ (1 : ℝ) := by linarith [Real.exp_pos (-1)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; linarith [lambertW_one_spec.2]
  · by_cases hs0 : s ≤ 0
    · have : s * Real.exp s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs0 (Real.exp_nonneg s)
      linarith
    · push Not at hs0
      have hs1 : -1 ≤ s := by linarith
      have hnot : ¬ (Real.lambertW 1 ≤ s) := not_le.mpr h
      rw [Real.lambertW_le_iff hx hs1] at hnot
      linarith [not_le.mp hnot]
  · have hW_pos : 0 < Real.lambertW 1 := Real.lambertW_pos one_pos
    have hs1 : -1 ≤ s := by linarith
    have hnot : ¬ (s ≤ Real.lambertW 1) := not_le.mpr h
    rw [Real.le_lambertW_iff hx hs1] at hnot
    linarith [not_le.mp hnot]

private lemma sub_lambertW_one_sign_iff {εBar ρ α : ℝ} (hα : 0 < α) :
    let L : ℝ := Real.log (Real.exp (1 / 6) * ρ / εBar)
    let s : ℝ := 1 / (2 * α) * L - 1
    (s = Real.lambertW 1 ↔ α = alphaStar εBar ρ) ∧
    (Real.lambertW 1 < s ↔ α < alphaStar εBar ρ) ∧
    (s < Real.lambertW 1 ↔ alphaStar εBar ρ < α) := by
  intro L s
  have hW_pos : 0 < Real.lambertW 1 := Real.lambertW_pos one_pos
  have h1W : 0 < 2 * (1 + Real.lambertW 1) := by positivity
  have hα_pos : 0 < 2 * α := by positivity
  have halpha_eq : alphaStar εBar ρ = L / (2 * (1 + Real.lambertW 1)) := by
    rw [alphaStar_def]; dsimp [L]; ring
  have hs_diff : s - Real.lambertW 1 =
      (2 * (1 + Real.lambertW 1)) * (alphaStar εBar ρ - α) / (2 * α) := by
    dsimp [s]; rw [halpha_eq]; field_simp [hα.ne', h1W.ne']; ring
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hzero : (2 * (1 + Real.lambertW 1)) * (alphaStar εBar ρ - α) / (2 * α) = 0 := by
        rw [← hs_diff, h, sub_self]
      have hmul := (div_eq_zero_iff.mp hzero).resolve_right hα_pos.ne'
      linarith [(mul_eq_zero.mp hmul).resolve_left h1W.ne']
    · intro h
      have hzero : s - Real.lambertW 1 = 0 := by rw [hs_diff, h, sub_self, mul_zero, zero_div]
      linarith
  · rw [← sub_pos, hs_diff, div_pos_iff_of_pos_right hα_pos, mul_pos_iff_of_pos_left h1W, sub_pos]
  · rw [← sub_lt_zero, hs_diff, div_lt_iff₀ hα_pos, zero_mul]
    constructor
    · intro hnum
      linarith [((mul_neg_iff.mp hnum).resolve_right fun h' ↦ by linarith).2]
    · intro h
      exact mul_neg_of_pos_of_neg h1W (sub_neg.mpr h)

/-- The derivative of `optBeta εBar M ρ` on `(0, ∞)` vanishes iff `s * exp s = 1`
where $s = \frac{1}{2\alpha}\ln(e^{1/6}\rho/\overline{\varepsilon}) - 1$. -/
theorem deriv_optBeta_eq_zero_iff_mul_exp (εBar M : ℝ) {ρ α : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar)
    (hα : 0 < α) :
    let s : ℝ := 1 / (2 * α) * Real.log (Real.exp (1 / 6) * ρ / εBar) - 1
    deriv (optBeta εBar M ρ) α = 0 ↔ s * Real.exp s = 1 := by
  intro s
  rw [deriv_optBeta_eq_mul_sub εBar M hρ hε hα, mul_eq_zero]
  constructor
  · rintro (h0 | h1)
    · linarith
    · linarith
  · intro h1
    exact Or.inr (sub_eq_zero.mpr h1.symm)

/-- The derivative of `optBeta εBar M ρ` on `(0, ∞)` vanishes iff `α = alphaStar εBar ρ`. -/
theorem deriv_optBeta_eq_zero_iff (εBar M : ℝ) {ρ α : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar)
    (hα : 0 < α) :
    deriv (optBeta εBar M ρ) α = 0 ↔ α = alphaStar εBar ρ := by
  rw [deriv_optBeta_eq_mul_sub εBar M hρ hε hα, mul_eq_zero]
  have hsub := sub_lambertW_one_sign_iff (εBar := εBar) (ρ := ρ) hα
  set s : ℝ := 1 / (2 * α) * Real.log (Real.exp (1 / 6) * ρ / εBar) - 1
  constructor
  · rintro (h0 | h1)
    · linarith
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [one_sub_mul_exp_sign.2.2 (hsub.2.1.mpr hlt)]
      · linarith [one_sub_mul_exp_sign.2.1 (hsub.2.2.mpr hgt)]
  · intro h; exact Or.inr (one_sub_mul_exp_sign.1 (hsub.1.mpr h))

/-- For `0 < α < alphaStar εBar ρ`, the derivative of `optBeta εBar M ρ` is strictly negative. -/
theorem deriv_optBeta_neg_of_lt_alphaStar (εBar M : ℝ) {ρ α : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar)
    (hα : 0 < α) (hlt : α < alphaStar εBar ρ) :
    deriv (optBeta εBar M ρ) α < 0 := by
  rw [deriv_optBeta_eq_mul_sub εBar M hρ hε hα]
  exact mul_neg_of_pos_of_neg hρ
    (one_sub_mul_exp_sign.2.2 ((sub_lambertW_one_sign_iff (εBar := εBar) (ρ := ρ) hα).2.1.mpr hlt))

/-- For `max 0 (alphaStar εBar ρ) < α`, the derivative of `optBeta εBar M ρ` is strictly positive.
-/
theorem deriv_optBeta_pos_of_alphaStar_lt (εBar M : ℝ) {ρ α : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar)
    (hα : 0 < α) (hlt : alphaStar εBar ρ < α) :
    0 < deriv (optBeta εBar M ρ) α := by
  rw [deriv_optBeta_eq_mul_sub εBar M hρ hε hα]
  exact mul_pos hρ
    (one_sub_mul_exp_sign.2.1 ((sub_lambertW_one_sign_iff (εBar := εBar) (ρ := ρ) hα).2.2.mpr hlt))

/-- Continuity of `optBeta εBar M ρ` on `(0, ∞)`. -/
theorem continuousOn_optBeta_Ioi (εBar M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar) :
    ContinuousOn (optBeta εBar M ρ) (Set.Ioi 0) := fun _ hx ↦
  (hasDerivAt_optBeta εBar M hρ hε hx).continuousAt.continuousWithinAt

/-- For `ρ, εBar > 0`, `optBeta εBar M ρ` is strictly decreasing on `(0, alphaStar εBar ρ]`
(in particular when `0 < alphaStar εBar ρ`). -/
theorem strictAntiOn_optBeta (εBar M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar) :
    StrictAntiOn (optBeta εBar M ρ) (Set.Ioc 0 (alphaStar εBar ρ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (alphaStar εBar ρ)) ?_ fun x hx ↦ ?_
  · exact (continuousOn_optBeta_Ioi εBar M hρ hε).mono Set.Ioc_subset_Ioi_self
  · rw [interior_Ioc] at hx
    exact deriv_optBeta_neg_of_lt_alphaStar εBar M hρ hε hx.1 hx.2

/-- Globally for `ρ, εBar > 0`, `optBeta εBar M ρ` is strictly increasing on
`[max 0 (alphaStar εBar ρ), +∞)`. -/
theorem strictMonoOn_optBeta (εBar M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hε : 0 < εBar) :
    StrictMonoOn (optBeta εBar M ρ) (Set.Ici (max 0 (alphaStar εBar ρ))) := by
  by_cases hpos : 0 < alphaStar εBar ρ
  · rw [max_eq_right hpos.le]
    refine strictMonoOn_of_deriv_pos (convex_Ici (alphaStar εBar ρ)) ?_ fun x hx ↦ ?_
    · exact (continuousOn_optBeta_Ioi εBar M hρ hε).mono
        fun _ hx' ↦ hpos.trans_le (Set.mem_Ici.mp hx')
    · rw [interior_Ici] at hx
      exact deriv_optBeta_pos_of_alphaStar_lt εBar M hρ hε (hpos.trans hx) hx
  · push Not at hpos
    rw [max_eq_left hpos]
    have hIoi : StrictMonoOn (optBeta εBar M ρ) (Set.Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (continuousOn_optBeta_Ioi εBar M hρ hε) fun x hx ↦ ?_
      rw [interior_Ioi] at hx
      exact deriv_optBeta_pos_of_alphaStar_lt εBar M hρ hε hx (hpos.trans_lt hx)
    intro x hx y hy hxy
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx0
    · rw [optBeta_zero]
      exact (lt_add_of_pos_right M (mul_pos hρ hxy)).trans (lt_optBeta_of_pos hρ hε hxy)
    · exact hIoi hx0 (hx0.trans hxy) hxy

end OptBetaCalculus

/-! ### 5. Existence, Errata Disproofs, Guarded and Repaired Theorems -/

section MainTheorems

/-- Existence of the minimal feasible eigenvalue count `JStar` and minimal realizing order
`dStar : ℕ+` for all $M > 0$, $\rho > 0$, and $\overline{\varepsilon} > 0$
(`main.tex`  and Remark ). -/
theorem exists_optJ_optD {M ρ εBar : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (hε : 0 < εBar) :
    ∃ JStar : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ εBar d JStar) ∧
      (∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ εBar d J) → JStar ≤ J) ∧
      ∃ dStar : ℕ+, IsFeasibleOrder M ρ εBar dStar JStar ∧
        ∀ d : ℕ+, IsFeasibleOrder M ρ εBar d JStar → dStar ≤ d := by
  classical
  have h1_lt : 0 < optBeta εBar M ρ 1 := by
    have := lt_optBeta_of_pos hρ hε one_pos (M := M)
    linarith
  set J₀ : ℕ := Nat.ceil (optBeta εBar M ρ 1)
  have hJ₀_feas : IsFeasibleOrder M ρ εBar 1 J₀ := by
    rw [isFeasibleOrder_iff_optBeta_le hρ hε, PNat.val_ofNat, Nat.cast_one]
    exact Nat.le_ceil _
  have hexJ : ∃ J : ℕ, ∃ d : ℕ+, IsFeasibleOrder M ρ εBar d J := ⟨J₀, 1, hJ₀_feas⟩
  let JStar : ℕ := Nat.find hexJ
  have hJStar_ex : ∃ d : ℕ+, IsFeasibleOrder M ρ εBar d JStar := Nat.find_spec hexJ
  have hJStar_min : ∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ εBar d J) → JStar ≤ J :=
    fun J hJ ↦ Nat.find_min' hexJ hJ
  have hexN : ∃ n : ℕ, 1 ≤ n ∧ ∃ hn : 0 < n, IsFeasibleOrder M ρ εBar ⟨n, hn⟩ JStar := by
    obtain ⟨d, hd⟩ := hJStar_ex
    exact ⟨d, d.pos, d.pos, hd⟩
  let nStar : ℕ := Nat.find hexN
  have hnStar_spec := Nat.find_spec hexN
  let dStar : ℕ+ := ⟨nStar, hnStar_spec.2.1⟩
  refine ⟨JStar, hJStar_ex, hJStar_min, dStar, hnStar_spec.2.2, fun d hd ↦ ?_⟩
  change nStar ≤ (d : ℕ)
  exact Nat.find_min' hexN ⟨d.pos, d.pos, hd⟩


end MainTheorems

end Papers.arxiv_2002_02911
