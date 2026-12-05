module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Grinevich, P M Santini, "The linear and
   nonlinear instability of the Akhmediev breather", arXiv:2011.11402,
   https://arxiv.org/abs/2011.11402, DOI: https://doi.org/10.1088/1361-6544/ac3143. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2011_11402.SymmetryAsymptotics
public import Papers.arxiv_2011_11402.SymmetryConstruction

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Linear Instability of the Akhmediev Breather (`arXiv:2011.11402`, §3 Headline Theorems)

Headline linear-instability theorems combining the Darboux/AKNS linearized NLS proofs from
`Papers.arxiv_2011_11402.SymmetryConstruction` with the exact bidirectional
$\Theta(e^{\sigma|t|})$ exponential asymptotics and global upper bounds from
`Papers.arxiv_2011_11402.SymmetryAsymptotics` (§3, lines 216–656 of P. G. Grinevich &
P. M. Santini, *"The linear and nonlinear instability of the Akhmediev breather"*,
`arXiv:2011.11402`). All results in this module are proved under the standard Lean axioms.

## Main declarations

- `linear_instability_abDarbouxProfile`: for every $0 < \phi < \pi / 2$, `abDarbouxProfile φ`
  solves the background-shifted focusing cubic NLS equation (and its `PDE.nlsPhaseGauge 2` solves
  the focusing cubic NLS equation), while `abSym1Closed φ` and `abSym2Closed φ` are spatially
  $(\pi / \cos\phi)$-periodic solutions of the linearized shifted NLS (and phase-gauged linearized
  NLS) with uniform $O(e^{\sigma(\phi)|t|})$ upper bounds and bidirectional blow-up as
  $t \to \pm\infty$.
- `linear_instability_abEvenProfile`: for every $0 < \phi < \pi / 2$, the spatially even Akhmediev
  breather `abEvenProfile φ` (`\eqref{AB2}`) admits spatially $(\pi / \cos\phi)$-periodic odd
  (`abOddSym1 φ`, `\eqref{Sym1bis}`) and even (`abEvenSym2 φ`, `\eqref{Sym2bis}`) linearized NLS
  symmetries with uniform $O(e^{\sigma(\phi)|t|})$ bounds and bidirectional blow-up as
  $t \to \pm\infty$.
- `linear_instability_saturation_regime`: in the single-unstable-mode saturation regime
  $\pi < L < 2\pi$ ($N = M = 1$), $\phi_1 = \arccos(\pi / L) \in (0, \pi / 3)$, `k_1 = 2\pi / L`
  is the unique unstable Stokes wavenumber, and the $L$-periodic Akhmediev breather
  `abEvenProfile φ₁` (both shifted and phase-gauged) is linearly unstable via the $L$-periodic odd
  symmetry `abOddSym1 φ₁` and even symmetry `abEvenSym2 φ₁`.
- `linear_instability_L6_witness`: non-vacuity witness at the Figure 1 domain length $L = 6$.

## Source correspondence

- `akhm_instability_last_03Dec.tex`, lines 543–656 (`\eqref{Sym1}`–`\eqref{Sym2bis}`,
  `\eqref{AB2}`, and Remark at lines 654–656).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for upstream source discrepancies.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_11402

open Filter Set PDE PaperLib.PDE TauCeti

/-- **Linear instability of the Darboux Akhmediev breather `\eqref{AB1}`**: for every
$0 < \phi < \pi / 2$, `abDarbouxProfile φ` solves the background-shifted focusing cubic NLS
equation (and its phase gauge solves the focusing cubic NLS equation), while the two Darboux
symmetries `abSym1Closed φ` (`\eqref{Sym1}`) and `abSym2Closed φ` (`\eqref{Sym2}`) are spatially
$(\pi / \cos\phi)$-periodic solutions of the linearized shifted NLS (and phase-gauged linearized
NLS) with uniform $O(e^{\sigma(\phi)|t|})$ bounds and bidirectional blow-up as $t \to \pm\infty$. -/
theorem linear_instability_abDarbouxProfile {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsNLSSolution 2 (fun s ↦ s - 1) (abDarbouxProfile φ) ∧
      IsNLSSolution 2 id (nlsPhaseGauge 2 (abDarbouxProfile φ)) ∧
      IsLinearizedShiftedNLS (abDarbouxProfile φ) (abSym1Closed φ) ∧
      IsLinearizedNLS (nlsPhaseGauge 2 (abDarbouxProfile φ)) (nlsPhaseGauge 2 (abSym1Closed φ)) ∧
      (∀ t : ℝ, Function.Periodic (abSym1Closed φ t) (Real.pi / Real.cos φ)) ∧
      (∃ C > 0, ∀ t x : ℝ, ‖abSym1Closed φ t x‖ ≤ C * Real.exp (akhmedievGrowth φ * |t|)) ∧
      Tendsto (fun t : ℝ ↦ ‖abSym1Closed φ t 0‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖abSym1Closed φ t 0‖) atBot atTop ∧
      IsLinearizedShiftedNLS (abDarbouxProfile φ) (abSym2Closed φ) ∧
      IsLinearizedNLS (nlsPhaseGauge 2 (abDarbouxProfile φ)) (nlsPhaseGauge 2 (abSym2Closed φ)) ∧
      (∀ t : ℝ, Function.Periodic (abSym2Closed φ t) (Real.pi / Real.cos φ)) ∧
      (∃ C > 0, ∀ t x : ℝ, ‖abSym2Closed φ t x‖ ≤ C * Real.exp (akhmedievGrowth φ * |t|)) ∧
      Tendsto (fun t : ℝ ↦ ‖abSym2Closed φ t (-(Real.pi / Real.cos φ) / 4)‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖abSym2Closed φ t (-(Real.pi / Real.cos φ) / 4)‖) atBot atTop := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  exact ⟨isNLSSolution_shifted_abDarbouxProfile hφ₀ hφ₁,
    isNLSSolution_shifted_iff.mp (isNLSSolution_shifted_abDarbouxProfile hφ₀ hφ₁),
    isLinearizedShiftedNLS_abSym1Closed hφ₀ hφ₁,
    isLinearizedNLS_nlsPhaseGauge_abSym1Closed hφ₀ hφ₁,
    periodic_abSym1Closed hcos,
    exists_norm_abSym1Closed_le_exp_abs hφ₀ hφ₁,
    tendsto_norm_abSym1Closed_atTop hφ₀ hφ₁,
    tendsto_norm_abSym1Closed_atBot hφ₀ hφ₁,
    isLinearizedShiftedNLS_abSym2Closed hφ₀ hφ₁,
    isLinearizedNLS_nlsPhaseGauge_abSym2Closed hφ₀ hφ₁,
    periodic_abSym2Closed hcos,
    exists_norm_abSym2Closed_le_exp_abs hφ₀ hφ₁,
    tendsto_norm_abSym2Closed_atTop hφ₀ hφ₁,
    tendsto_norm_abSym2Closed_atBot hφ₀ hφ₁⟩

/-- **Linear instability of the spatially even Akhmediev breather `\eqref{AB2}`**: for every
$0 < \phi < \pi / 2$, `abEvenProfile φ` is spatially even, $(\pi / \cos\phi)$-periodic, and solves
both the shifted and phase-gauged focusing cubic NLS equations, while the spatially odd symmetry
`abOddSym1 φ` (`\eqref{Sym1bis}`) and spatially even symmetry `abEvenSym2 φ` (`\eqref{Sym2bis}`)
are spatially $(\pi / \cos\phi)$-periodic solutions of the linearized shifted and phase-gauged NLS
equations with uniform $O(e^{\sigma(\phi)|t|})$ bounds and bidirectional blow-up as
$t \to \pm\infty$. -/
theorem linear_instability_abEvenProfile {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsNLSSolution 2 (fun s ↦ s - 1) (abEvenProfile φ) ∧
      IsNLSSolution 2 id (nlsPhaseGauge 2 (abEvenProfile φ)) ∧
      (∀ t : ℝ, Function.Periodic (abEvenProfile φ t) (Real.pi / Real.cos φ)) ∧
      IsLinearizedShiftedNLS (abEvenProfile φ) (abOddSym1 φ) ∧
      IsLinearizedNLS (nlsPhaseGauge 2 (abEvenProfile φ)) (nlsPhaseGauge 2 (abOddSym1 φ)) ∧
      (∀ t x : ℝ, abOddSym1 φ t (-x) = -abOddSym1 φ t x) ∧
      (∀ t : ℝ, Function.Periodic (abOddSym1 φ t) (Real.pi / Real.cos φ)) ∧
      (∃ C > 0, ∀ t x : ℝ, ‖abOddSym1 φ t x‖ ≤ C * Real.exp (akhmedievGrowth φ * |t|)) ∧
      Tendsto (fun t : ℝ ↦ ‖nlsPhaseGauge 2 (abOddSym1 φ) t
        (Real.pi / (2 * akhmedievWavenumber φ))‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖nlsPhaseGauge 2 (abOddSym1 φ) t
        (Real.pi / (2 * akhmedievWavenumber φ))‖) atBot atTop ∧
      IsLinearizedShiftedNLS (abEvenProfile φ) (abEvenSym2 φ) ∧
      IsLinearizedNLS (nlsPhaseGauge 2 (abEvenProfile φ)) (nlsPhaseGauge 2 (abEvenSym2 φ)) ∧
      (∀ t x : ℝ, abEvenSym2 φ t (-x) = abEvenSym2 φ t x) ∧
      (∀ t : ℝ, Function.Periodic (abEvenSym2 φ t) (Real.pi / Real.cos φ)) ∧
      (∃ C > 0, ∀ t x : ℝ, ‖abEvenSym2 φ t x‖ ≤ C * Real.exp (akhmedievGrowth φ * |t|)) ∧
      Tendsto (fun t : ℝ ↦ ‖nlsPhaseGauge 2 (abEvenSym2 φ) t 0‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖nlsPhaseGauge 2 (abEvenSym2 φ) t 0‖) atBot atTop := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  exact ⟨isNLSSolution_shifted_abEvenProfile hφ₀ hφ₁,
    isNLSSolution_nlsPhaseGauge_abEvenProfile hφ₀ hφ₁,
    periodic_abEvenProfile hcos,
    isLinearizedShiftedNLS_abOddSym1 hφ₀ hφ₁,
    isLinearizedNLS_nlsPhaseGauge_abOddSym1 hφ₀ hφ₁,
    abOddSym1_neg φ,
    periodic_abOddSym1 hcos,
    exists_norm_abOddSym1_le_exp_abs hφ₀ hφ₁,
    tendsto_norm_nlsPhaseGauge_abOddSym1_atTop hφ₀ hφ₁,
    tendsto_norm_nlsPhaseGauge_abOddSym1_atBot hφ₀ hφ₁,
    isLinearizedShiftedNLS_abEvenSym2 hφ₀ hφ₁,
    isLinearizedNLS_nlsPhaseGauge_abEvenSym2 hφ₀ hφ₁,
    abEvenSym2_neg φ,
    periodic_abEvenSym2 hcos,
    exists_norm_abEvenSym2_le_exp_abs hφ₀ hφ₁,
    tendsto_norm_nlsPhaseGauge_abEvenSym2_atTop hφ₀ hφ₁,
    tendsto_norm_nlsPhaseGauge_abEvenSym2_atBot hφ₀ hφ₁⟩

/-- **Single-mode saturation-regime linear instability ($\pi < L < 2\pi$, $N = M = 1$)**: on any
periodic domain of length $L \in (\pi, 2\pi)$, mode $j = 1$ is the unique modulationally unstable
Stokes wavenumber, $\phi_1 = \arccos(\pi / L) \in (0, \pi / 3)$, and the $L$-periodic Akhmediev
breather `abEvenProfile φ₁` (both shifted and phase-gauged) admits two linearly independent
(spatially odd and spatially even) $L$-periodic linearized NLS solutions (`abOddSym1 φ₁` and
`abEvenSym2 φ₁`) growing exponentially to $+\infty$ as $t \to \pm\infty$. -/
theorem linear_instability_saturation_regime {L : ℝ} (hL₁ : Real.pi < L) (hL₂ : L < 2 * Real.pi) :
    let φ₁ := abModalAngle L 1
    (0 < φ₁ ∧ φ₁ < Real.pi / 3) ∧
      (∀ j : ℕ, 0 < miGrowthRate (periodicWavenumber L j) ↔ j = 1) ∧
      (∀ t : ℝ, Function.Periodic (abEvenProfile φ₁ t) L) ∧
      IsNLSSolution 2 (fun s ↦ s - 1) (abEvenProfile φ₁) ∧
      IsNLSSolution 2 id (nlsPhaseGauge 2 (abEvenProfile φ₁)) ∧
      IsLinearizedShiftedNLS (abEvenProfile φ₁) (abOddSym1 φ₁) ∧
      IsLinearizedNLS (nlsPhaseGauge 2 (abEvenProfile φ₁)) (nlsPhaseGauge 2 (abOddSym1 φ₁)) ∧
      (∀ t : ℝ, Function.Periodic (abOddSym1 φ₁ t) L) ∧
      Tendsto (fun t : ℝ ↦ ‖abOddSym1 φ₁ t (L / 4)‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖abOddSym1 φ₁ t (L / 4)‖) atBot atTop ∧
      IsLinearizedShiftedNLS (abEvenProfile φ₁) (abEvenSym2 φ₁) ∧
      IsLinearizedNLS (nlsPhaseGauge 2 (abEvenProfile φ₁)) (nlsPhaseGauge 2 (abEvenSym2 φ₁)) ∧
      (∀ t : ℝ, Function.Periodic (abEvenSym2 φ₁ t) L) ∧
      Tendsto (fun t : ℝ ↦ ‖abEvenSym2 φ₁ t 0‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖abEvenSym2 φ₁ t 0‖) atBot atTop := by
  have hφ₀ := abModalAngle_one_pos hL₁
  have hφ₃ := abModalAngle_one_lt_pi_div_three hL₁ hL₂
  have hφ₁ : abModalAngle L 1 < Real.pi / 2 := hφ₃.trans (by linarith [Real.pi_pos])
  obtain ⟨hperU, hsolU⟩ := periodic_and_isNLSSolution_abEvenProfile_modal hL₁ hL₂
  obtain ⟨hper1, htop1, hbot1⟩ := periodic_and_blowup_abOddSym1_modal hL₁ hL₂
  obtain ⟨hper2, htop2, hbot2⟩ := periodic_and_blowup_abEvenSym2_modal hL₁ hL₂
  exact ⟨⟨hφ₀, hφ₃⟩, fun _ ↦ miGrowthRate_periodicWavenumber_pos_iff_eq_one hL₁ hL₂,
    hperU, hsolU, isNLSSolution_nlsPhaseGauge_abEvenProfile hφ₀ hφ₁,
    isLinearizedShiftedNLS_abOddSym1 hφ₀ hφ₁,
    isLinearizedNLS_nlsPhaseGauge_abOddSym1 hφ₀ hφ₁,
    hper1, htop1, hbot1,
    isLinearizedShiftedNLS_abEvenSym2 hφ₀ hφ₁,
    isLinearizedNLS_nlsPhaseGauge_abEvenSym2 hφ₀ hφ₁,
    hper2, htop2, hbot2⟩

/-- **Concrete Figure 1 non-vacuity witness ($L = 6 \in (\pi, 2\pi)$)**: verifies that all standing
hypotheses of `linear_instability_saturation_regime` hold jointly on the paper's benchmark domain
$L = 6$. -/
theorem linear_instability_L6_witness :
    let φ₁ := abModalAngle 6 1
    (0 < φ₁ ∧ φ₁ < Real.pi / 3) ∧
      (∀ j : ℕ, 0 < miGrowthRate (periodicWavenumber 6 j) ↔ j = 1) ∧
      IsNLSSolution 2 id (nlsPhaseGauge 2 (abEvenProfile φ₁)) ∧
      IsLinearizedNLS (nlsPhaseGauge 2 (abEvenProfile φ₁)) (nlsPhaseGauge 2 (abOddSym1 φ₁)) ∧
      (∀ t : ℝ, Function.Periodic (abOddSym1 φ₁ t) 6) ∧
      Tendsto (fun t : ℝ ↦ ‖abOddSym1 φ₁ t (6 / 4)‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖abOddSym1 φ₁ t (6 / 4)‖) atBot atTop ∧
      IsLinearizedNLS (nlsPhaseGauge 2 (abEvenProfile φ₁)) (nlsPhaseGauge 2 (abEvenSym2 φ₁)) ∧
      (∀ t : ℝ, Function.Periodic (abEvenSym2 φ₁ t) 6) ∧
      Tendsto (fun t : ℝ ↦ ‖abEvenSym2 φ₁ t 0‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖abEvenSym2 φ₁ t 0‖) atBot atTop := by
  have hL₁ : Real.pi < 6 := by linarith [Real.pi_lt_four]
  have hL₂ : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨hφ, hmi, _, _, hsol, _, hlin1, hper1, htop1, hbot1, _, hlin2, hper2, htop2, hbot2⟩ :=
    linear_instability_saturation_regime hL₁ hL₂
  exact ⟨hφ, hmi, hsol, hlin1, hper1, htop1, hbot1, hlin2, hper2, htop2, hbot2⟩

end Papers.arxiv_2011_11402

end
