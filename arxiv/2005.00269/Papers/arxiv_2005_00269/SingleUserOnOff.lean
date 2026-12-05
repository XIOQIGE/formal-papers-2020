module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Mingzhe Chen, Walid Saad, Wei
   Xu, Mohammad Shikh-Bahaei, H. Vincent Poor, Shuguang Cui, "Energy-Efficient Wireless
   Communications with Distributed Reconfigurable Intelligent Surfaces", arXiv:2005.00269 (v1),
   https://arxiv.org/abs/2005.00269. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.Dinkelbach
public import Papers.arxiv_2005_00269.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Single-User RIS On-Off Reformulation, Dinkelbach Equivalence, and Fortet/McCormick Linearization

This module formalizes the first half of Subsection III-B (RIS On-Off Optimization, up to the
linearized integer program and its continuous `[0, 1]` convex relaxation) of Yang et al.,
*Energy-Efficient Wireless Communications with Distributed Reconfigurable Intelligent Surfaces*
(`arXiv:2005.00269v1`).

All definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2005_00269.FeasibleOnOff`, `FeasibleOnOffAux`, `onOffAuxRate`, `onOffAuxEE`,
  `minChannelGainAux`, `eq_singleUserChannelGain_of_isMaxOn_onOffAuxEE`,
  `isMaxOn_singleUserEE_iff_isMaxOn_onOffAuxEE`: auxiliary-variable reformulation equivalence and
  tightness $y^\star = |\tilde{\boldsymbol{g}}_1|^2$ at every maximizer.
- `Papers.arxiv_2005_00269.onOffDinkelbachObj`, `onOffDinkelbachH`,
  `isMaxOn_onOffAuxEE_iff_dinkelbach`, `onOffDinkelbachH_eq_zero_iff`: parametric Dinkelbach
  reformulation wired to `PaperLib.Optimization.Dinkelbach.dinkelbachGap` and
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue`.
- `Papers.arxiv_2005_00269.RISPair`, `quadCoeffD0`, `quadCoeffDl`, `quadCoeffDlm`,
  `linearizedChannelGain`, `singleUserChannelGain_eq_quadExpansion`, `IsMcCormickPair`,
  `isMcCormickPair_iff_eq_mul`: binary quadratic channel expansion and Fortet/McCormick product
  linearization.
- `Papers.arxiv_2005_00269.FeasibleLinearizedOnOff`, `FeasibleRelaxedOnOff`,
  `isMaxOn_feasibleLinearizedOnOff_iff`, `sSup_feasibleLinearizedOnOff_eq_onOffDinkelbachH`,
  `convex_feasibleRelaxedOnOff`, `concaveOn_onOffDinkelbachObj_feasibleRelaxedOnOff`: linearized
  integer equivalence and concavity on the `[0, 1]` convex relaxation domain.

## Source correspondence
- Subsection III-B (`RIS_EE_version3.tex:633–713`): Eqs. (22)–(28).
-/

public section

namespace Papers.arxiv_2005_00269

open Finset

variable {L M : ℕ} {N : Fin L → ℕ}

/-! ### Part 1: Auxiliary Reformulation and Dinkelbach Parametric Equivalence -/

/-- Feasibility predicate for the single-user RIS on-off subproblem at fixed $(\theta, p_1)$. -/
def FeasibleOnOff (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) : Prop := net.R_req 0 ≤ singleUserRate net θ p₁ x ∧ BinaryOnOff x
theorem FeasibleOnOff_def :
    (FeasibleOnOff : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) → ℝ → (Fin L → ℝ) → Prop) =
      fun net θ p₁ x ↦ net.R_req 0 ≤ singleUserRate net θ p₁ x ∧ BinaryOnOff x := by
  ext net θ p₁ x; simp [FeasibleOnOff]
@[simp, grind =] theorem feasibleOnOff_iff (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) (x : Fin L → ℝ) :
    FeasibleOnOff net θ p₁ x ↔ net.R_req 0 ≤ singleUserRate net θ p₁ x ∧ BinaryOnOff x := by
  simp [FeasibleOnOff]

/-- Auxiliary single-user data rate $B \log_2(1 + p_1 y / \sigma^2)$ in auxiliary variable $y$. -/
noncomputable def onOffAuxRate (net : RISNetwork 1 L M N) (p₁ y : ℝ) : ℝ :=
  net.B * Real.logb 2 (1 + p₁ * y / net.σ ^ 2)
theorem onOffAuxRate_def : (onOffAuxRate : RISNetwork 1 L M N → ℝ → ℝ → ℝ) =
    fun net p₁ y ↦ net.B * Real.logb 2 (1 + p₁ * y / net.σ ^ 2) := by
  ext net p₁ y; simp [onOffAuxRate]
@[simp, grind =] theorem onOffAuxRate_apply (net : RISNetwork 1 L M N) (p₁ y : ℝ) :
    onOffAuxRate net p₁ y = net.B * Real.logb 2 (1 + p₁ * y / net.σ ^ 2) := by simp [onOffAuxRate]

/-- Auxiliary single-user energy efficiency objective in $(\boldsymbol{x}, y)$. -/
noncomputable def onOffAuxEE (net : RISNetwork 1 L M N) (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ) : ℝ :=
  onOffAuxRate net p₁ y / singleUserPower net p₁ x
theorem onOffAuxEE_def : (onOffAuxEE : RISNetwork 1 L M N → ℝ → (Fin L → ℝ) → ℝ → ℝ) =
    fun net p₁ x y ↦ onOffAuxRate net p₁ y / singleUserPower net p₁ x := by
  ext net p₁ x y; simp [onOffAuxEE]
@[simp, grind =] theorem onOffAuxEE_apply (net : RISNetwork 1 L M N)
    (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ) :
    onOffAuxEE net p₁ x y = onOffAuxRate net p₁ y / singleUserPower net p₁ x := by simp [onOffAuxEE]

/-- Minimum channel-gain threshold $(2^{R_1 / B} - 1) \sigma^2 / p_1$ for minimum rate demand. -/
noncomputable def minChannelGainAux (net : RISNetwork 1 L M N) (p₁ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (net.R_req 0 / net.B) - 1) * (net.σ ^ 2 / p₁)
theorem minChannelGainAux_def : (minChannelGainAux : RISNetwork 1 L M N → ℝ → ℝ) =
    fun net p₁ ↦ ((2 : ℝ) ^ (net.R_req 0 / net.B) - 1) * (net.σ ^ 2 / p₁) := by
  ext net p₁; simp [minChannelGainAux]
@[simp, grind =] theorem minChannelGainAux_apply (net : RISNetwork 1 L M N) (p₁ : ℝ) :
    minChannelGainAux net p₁ = ((2 : ℝ) ^ (net.R_req 0 / net.B) - 1) * (net.σ ^ 2 / p₁) := by
  simp [minChannelGainAux]

/-- Nonnegativity of `minChannelGainAux` for nonnegative bandwidth, rate demand, and power. -/
theorem minChannelGainAux_nonneg (net : RISNetwork 1 L M N) {p₁ : ℝ}
    (hB : 0 ≤ net.B) (hR : 0 ≤ net.R_req 0) (hp₁ : 0 ≤ p₁) : 0 ≤ minChannelGainAux net p₁ := by
  rw [minChannelGainAux_apply]
  exact mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hR hB)))
    (div_nonneg (sq_nonneg _) hp₁)

/-- Feasibility predicate for the auxiliary-variable RIS on-off problem in $(x, y)$. -/
def FeasibleOnOffAux (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ) : Prop :=
  y ≤ singleUserChannelGain net θ x ∧ minChannelGainAux net p₁ ≤ y ∧ BinaryOnOff x
theorem FeasibleOnOffAux_def :
    (FeasibleOnOffAux : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      ℝ → (Fin L → ℝ) → ℝ → Prop) = fun net θ p₁ x y ↦
        y ≤ singleUserChannelGain net θ x ∧ minChannelGainAux net p₁ ≤ y ∧ BinaryOnOff x := by
  ext net θ p₁ x y; simp [FeasibleOnOffAux]
@[simp, grind =] theorem feasibleOnOffAux_iff (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ) :
    FeasibleOnOffAux net θ p₁ x y ↔
      y ≤ singleUserChannelGain net θ x ∧ minChannelGainAux net p₁ ≤ y ∧ BinaryOnOff x := by
  simp [FeasibleOnOffAux]

/-- Evaluating `onOffAuxRate` at `singleUserChannelGain` recovers `singleUserRate`. -/
theorem onOffAuxRate_channelGain (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) (x : Fin L → ℝ) :
    onOffAuxRate net p₁ (singleUserChannelGain net θ x) = singleUserRate net θ p₁ x := by
  simp [onOffAuxRate_apply, singleUserRate_apply]

/-- Evaluating `onOffAuxEE` at `singleUserChannelGain` recovers `singleUserEE`. -/
theorem onOffAuxEE_channelGain (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) (x : Fin L → ℝ) :
    onOffAuxEE net p₁ x (singleUserChannelGain net θ x) = singleUserEE net θ p₁ x := by
  simp [onOffAuxEE_apply, singleUserEE_apply]

/-- Any $y$ above `minChannelGainAux net p₁` satisfies $1 + p_1 y / \sigma^2 > 0$. -/
theorem one_add_snr_pos_of_minChannelGainAux_le (net : RISNetwork 1 L M N) {p₁ y : ℝ}
    (hσ : 0 < net.σ) (hp₁ : 0 < p₁) (hy : minChannelGainAux net p₁ ≤ y) :
    0 < 1 + p₁ * y / net.σ ^ 2 := by
  have hσ2 : 0 < net.σ ^ 2 := sq_pos_of_pos hσ
  have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg hp₁.le hσ2.le)
  have hrew1 : (p₁ / net.σ ^ 2) * minChannelGainAux net p₁ =
      (2 : ℝ) ^ (net.R_req 0 / net.B) - 1 := by
    rw [minChannelGainAux_apply]; field_simp [hp₁.ne', hσ2.ne']
  rw [hrew1, show (p₁ / net.σ ^ 2) * y = p₁ * y / net.σ ^ 2 by ring] at hmul
  linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (net.R_req 0 / net.B)]

/-- Equivalence between the auxiliary channel-gain lower bound and the minimum data-rate demand. -/
theorem minChannelGainAux_le_iff_rate_le (net : RISNetwork 1 L M N) {p₁ y : ℝ}
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁) (hsnr : 0 < 1 + p₁ * y / net.σ ^ 2) :
    minChannelGainAux net p₁ ≤ y ↔ net.R_req 0 ≤ onOffAuxRate net p₁ y := by
  have hσ2 : 0 < net.σ ^ 2 := sq_pos_of_pos hσ
  rw [minChannelGainAux_apply, onOffAuxRate_apply]
  refine ⟨fun hy ↦ ?_, fun hrate ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg hp₁.le hσ2.le)
    have hle : (2 : ℝ) ^ (net.R_req 0 / net.B) ≤ 1 + p₁ * y / net.σ ^ 2 := by
      have h1 : (p₁ / net.σ ^ 2) * (((2 : ℝ) ^ (net.R_req 0 / net.B) - 1) * (net.σ ^ 2 / p₁)) =
          (2 : ℝ) ^ (net.R_req 0 / net.B) - 1 := by field_simp [hp₁.ne', hσ2.ne']
      linarith [show (p₁ / net.σ ^ 2) * y = p₁ * y / net.σ ^ 2 by ring]
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (Real.rpow_pos_of_pos (by norm_num) _) hle
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog; linarith [(div_le_iff₀ hB).mp hlog]
  · have hrpow := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      ((div_le_iff₀ hB).mpr (by linarith) : net.R_req 0 / net.B ≤ _)
    rw [Real.rpow_logb (by norm_num) (by norm_num) hsnr] at hrpow
    have hmul := mul_le_mul_of_nonneg_right (by linarith :
      (2 : ℝ) ^ (net.R_req 0 / net.B) - 1 ≤ p₁ * y / net.σ ^ 2) (div_nonneg hσ2.le hp₁.le)
    rwa [show (p₁ * y / net.σ ^ 2) * (net.σ ^ 2 / p₁) = y by field_simp [hp₁.ne', hσ2.ne']] at hmul

/-- Embedding $\boldsymbol{x} \mapsto (\boldsymbol{x}, |\tilde{\boldsymbol{g}}_1|^2)$ characterizes
feasibility between the original and auxiliary RIS on-off formulations. -/
theorem feasibleOnOff_iff_feasibleOnOffAux_channelGain (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) {p₁ : ℝ} (x : Fin L → ℝ)
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁) :
    FeasibleOnOff net θ p₁ x ↔ FeasibleOnOffAux net θ p₁ x (singleUserChannelGain net θ x) := by
  have hsnr : 0 < 1 + p₁ * singleUserChannelGain net θ x / net.σ ^ 2 := by
    linarith [div_nonneg (mul_nonneg hp₁.le (singleUserChannelGain_nonneg net θ x))
      (sq_nonneg net.σ)]
  rw [feasibleOnOff_iff, feasibleOnOffAux_iff,
    minChannelGainAux_le_iff_rate_le net hB hσ hp₁ hsnr, onOffAuxRate_channelGain]
  exact ⟨fun ⟨hr, hx⟩ ↦ ⟨le_rfl, hr, hx⟩, fun ⟨_, hr, hx⟩ ↦ ⟨hr, hx⟩⟩

/-- Projecting $(\boldsymbol{x}, y) \mapsto \boldsymbol{x}$ preserves feasibility and never
decreases the energy-efficiency objective. -/
theorem feasibleOnOff_and_le_of_feasibleOnOffAux (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) {p₁ : ℝ} {x : Fin L → ℝ} {y : ℝ}
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁)
    (hP : 0 < singleUserPower net p₁ x) (hfeas : FeasibleOnOffAux net θ p₁ x y) :
    FeasibleOnOff net θ p₁ x ∧ onOffAuxEE net p₁ x y ≤ singleUserEE net θ p₁ x := by
  rcases hfeas with ⟨hy_le, hy_min, hx⟩
  have hsnr_y := one_add_snr_pos_of_minChannelGainAux_le net hσ hp₁ hy_min
  have hsnr_le : 1 + p₁ * y / net.σ ^ 2 ≤ 1 + p₁ * singleUserChannelGain net θ x / net.σ ^ 2 := by
    linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le hp₁.le) (sq_nonneg net.σ)]
  have hrate_le : onOffAuxRate net p₁ y ≤ singleUserRate net θ p₁ x := by
    rw [onOffAuxRate_apply, singleUserRate_apply]
    exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hsnr_y hsnr_le) hB.le
  refine ⟨⟨((minChannelGainAux_le_iff_rate_le net hB hσ hp₁ hsnr_y).mp hy_min).trans hrate_le,
    hx⟩, ?_⟩
  rw [onOffAuxEE_apply, singleUserEE_apply]; exact div_le_div_of_nonneg_right hrate_le hP.le

/-- **Tightness at optimality**: every maximizer $(\boldsymbol{x}^\star, y^\star)$ of the auxiliary
RIS on-off problem satisfies $y^\star = |\tilde{\boldsymbol{g}}_1|^2$ at $\boldsymbol{x}^\star$. -/
theorem eq_singleUserChannelGain_of_isMaxOn_onOffAuxEE (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) {p₁ : ℝ} {xStar : Fin L → ℝ} {yStar : ℝ}
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁)
    (hP : 0 < singleUserPower net p₁ xStar) (hfeas : FeasibleOnOffAux net θ p₁ xStar yStar)
    (hmax : IsMaxOn (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxEE net p₁ q.1 q.2)
      {q | FeasibleOnOffAux net θ p₁ q.1 q.2} (xStar, yStar)) :
    yStar = singleUserChannelGain net θ xStar := by
  rcases hfeas with ⟨hy_le, hy_min, hx⟩
  by_contra hne
  have hlt : yStar < singleUserChannelGain net θ xStar := lt_of_le_of_ne hy_le hne
  have hfeas_top : (xStar, singleUserChannelGain net θ xStar) ∈
      {q : (Fin L → ℝ) × ℝ | FeasibleOnOffAux net θ p₁ q.1 q.2} := ⟨le_rfl, hy_min.trans hy_le, hx⟩
  have hmax_le : onOffAuxEE net p₁ xStar (singleUserChannelGain net θ xStar) ≤
      onOffAuxEE net p₁ xStar yStar := hmax hfeas_top
  have hsnr_y := one_add_snr_pos_of_minChannelGainAux_le net hσ hp₁ hy_min
  have hsnr_lt : 1 + p₁ * yStar / net.σ ^ 2 <
      1 + p₁ * singleUserChannelGain net θ xStar / net.σ ^ 2 := by
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hp₁) (sq_pos_of_pos hσ)]
  have hrate_lt : onOffAuxRate net p₁ yStar <
      onOffAuxRate net p₁ (singleUserChannelGain net θ xStar) := by
    rw [onOffAuxRate_apply, onOffAuxRate_apply]
    exact mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) hsnr_y hsnr_lt) hB
  have hee_lt : onOffAuxEE net p₁ xStar yStar <
      onOffAuxEE net p₁ xStar (singleUserChannelGain net θ xStar) := by
    rw [onOffAuxEE_apply, onOffAuxEE_apply]; exact div_lt_div_of_pos_right hrate_lt hP
  linarith

/-- **Equivalence of the binary and auxiliary RIS on-off problems**: maximizing `singleUserEE`
over `FeasibleOnOff` is equivalent to maximizing `onOffAuxEE` over `FeasibleOnOffAux`. -/
theorem isMaxOn_singleUserEE_iff_isMaxOn_onOffAuxEE (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) {p₁ : ℝ} {xStar : Fin L → ℝ}
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁)
    (hP : ∀ x, BinaryOnOff x → 0 < singleUserPower net p₁ x) :
    (FeasibleOnOff net θ p₁ xStar ∧
        IsMaxOn (singleUserEE net θ p₁) {x | FeasibleOnOff net θ p₁ x} xStar) ↔
      (FeasibleOnOffAux net θ p₁ xStar (singleUserChannelGain net θ xStar) ∧
        IsMaxOn (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxEE net p₁ q.1 q.2)
          {q | FeasibleOnOffAux net θ p₁ q.1 q.2} (xStar, singleUserChannelGain net θ xStar)) := by
  rw [feasibleOnOff_iff_feasibleOnOffAux_channelGain net θ xStar hB hσ hp₁]
  refine ⟨fun ⟨hfeas, hmax⟩ ↦ ⟨hfeas, ?_⟩, fun ⟨hfeas, hmax⟩ ↦ ⟨hfeas, ?_⟩⟩
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx_feas, hee_le⟩ :=
      feasibleOnOff_and_le_of_feasibleOnOffAux net θ hB hσ hp₁ (hP x hxy.2.2) hxy
    exact hee_le.trans ((hmax hx_feas).trans_eq (onOffAuxEE_channelGain net θ p₁ xStar).symm)
  · intro x hx
    have hx_aux : (x, singleUserChannelGain net θ x) ∈
        {q : (Fin L → ℝ) × ℝ | FeasibleOnOffAux net θ p₁ q.1 q.2} :=
      (feasibleOnOff_iff_feasibleOnOffAux_channelGain net θ x hB hσ hp₁).mp hx
    simpa [onOffAuxEE_channelGain] using (hmax hx_aux :
      onOffAuxEE net p₁ x (singleUserChannelGain net θ x) ≤
        onOffAuxEE net p₁ xStar (singleUserChannelGain net θ xStar))

/-- Projection of any maximizer $(\boldsymbol{x}^\star, y^\star)$ of `onOffAuxEE` solves the
original binary RIS on-off problem with the same optimal energy efficiency. -/
theorem isMaxOn_singleUserEE_of_isMaxOn_onOffAuxEE (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) {p₁ : ℝ} {xStar : Fin L → ℝ} {yStar : ℝ}
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁)
    (hP : ∀ x, BinaryOnOff x → 0 < singleUserPower net p₁ x)
    (hfeas : FeasibleOnOffAux net θ p₁ xStar yStar)
    (hmax : IsMaxOn (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxEE net p₁ q.1 q.2)
      {q | FeasibleOnOffAux net θ p₁ q.1 q.2} (xStar, yStar)) :
    yStar = singleUserChannelGain net θ xStar ∧ FeasibleOnOff net θ p₁ xStar ∧
      IsMaxOn (singleUserEE net θ p₁) {x | FeasibleOnOff net θ p₁ x} xStar ∧
      onOffAuxEE net p₁ xStar yStar = singleUserEE net θ p₁ xStar := by
  have hy_eq :=
    eq_singleUserChannelGain_of_isMaxOn_onOffAuxEE net θ hB hσ hp₁ (hP xStar hfeas.2.2) hfeas hmax
  subst hy_eq
  obtain ⟨hf, hm⟩ :=
    (isMaxOn_singleUserEE_iff_isMaxOn_onOffAuxEE net θ hB hσ hp₁ hP).mpr ⟨hfeas, hmax⟩
  exact ⟨rfl, hf, hm, onOffAuxEE_channelGain net θ p₁ xStar⟩

/-- Dinkelbach parametric objective wired to `PaperLib.Optimization.Dinkelbach.dinkelbachGap`. -/
noncomputable def onOffDinkelbachObj (net : RISNetwork 1 L M N) (p₁ lam : ℝ)
    (q : (Fin L → ℝ) × ℝ) : ℝ :=
  PaperLib.Optimization.Dinkelbach.dinkelbachGap
    (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxRate net p₁ q.2)
    (fun q : (Fin L → ℝ) × ℝ ↦ singleUserPower net p₁ q.1) lam q
theorem onOffDinkelbachObj_def :
    (onOffDinkelbachObj : RISNetwork 1 L M N → ℝ → ℝ → ((Fin L → ℝ) × ℝ) → ℝ) =
      fun net p₁ lam q ↦ PaperLib.Optimization.Dinkelbach.dinkelbachGap
        (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxRate net p₁ q.2)
        (fun q : (Fin L → ℝ) × ℝ ↦ singleUserPower net p₁ q.1) lam q := by
  ext net p₁ lam q; simp [onOffDinkelbachObj]
@[simp, grind =] theorem onOffDinkelbachObj_apply (net : RISNetwork 1 L M N) (p₁ lam : ℝ)
    (q : (Fin L → ℝ) × ℝ) : onOffDinkelbachObj net p₁ lam q =
      onOffAuxRate net p₁ q.2 - lam * singleUserPower net p₁ q.1 := by simp [onOffDinkelbachObj]

/-- Dinkelbach value function $H(\lambda)$ wired to
`PaperLib.Optimization.Dinkelbach.dinkelbachValue`. -/
noncomputable def onOffDinkelbachH (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ lam : ℝ) : ℝ :=
  PaperLib.Optimization.Dinkelbach.dinkelbachValue
    (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxRate net p₁ q.2)
    (fun q : (Fin L → ℝ) × ℝ ↦ singleUserPower net p₁ q.1)
    {q | FeasibleOnOffAux net θ p₁ q.1 q.2} lam
theorem onOffDinkelbachH_def :
    (onOffDinkelbachH : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) → ℝ → ℝ → ℝ) =
      fun net θ p₁ lam ↦ PaperLib.Optimization.Dinkelbach.dinkelbachValue
        (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxRate net p₁ q.2)
        (fun q : (Fin L → ℝ) × ℝ ↦ singleUserPower net p₁ q.1)
        {q | FeasibleOnOffAux net θ p₁ q.1 q.2} lam := by ext net θ p₁ lam; simp [onOffDinkelbachH]
@[simp, grind =] theorem onOffDinkelbachH_apply (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ lam : ℝ) : onOffDinkelbachH net θ p₁ lam =
      sSup (onOffDinkelbachObj net p₁ lam '' {q | FeasibleOnOffAux net θ p₁ q.1 q.2}) := by
  rw [onOffDinkelbachH, PaperLib.Optimization.Dinkelbach.dinkelbachValue_def]
  rfl

/-- **Dinkelbach pointwise optimality equivalence**: $(\boldsymbol{x}^\star, y^\star)$ solves the
fractional auxiliary RIS on-off problem with maximum value $\lambda^\star$ if and only if it
maximizes `onOffDinkelbachObj net p₁ lamStar` with optimal value `0`. -/
theorem isMaxOn_onOffAuxEE_iff_dinkelbach (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) {p₁ : ℝ}
    (hP : ∀ x, BinaryOnOff x → 0 < singleUserPower net p₁ x)
    {qStar : (Fin L → ℝ) × ℝ} (hqStar : FeasibleOnOffAux net θ p₁ qStar.1 qStar.2) (lamStar : ℝ) :
    (IsMaxOn (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxEE net p₁ q.1 q.2)
        {q | FeasibleOnOffAux net θ p₁ q.1 q.2} qStar ∧
      onOffAuxEE net p₁ qStar.1 qStar.2 = lamStar) ↔
    (IsMaxOn (onOffDinkelbachObj net p₁ lamStar)
        {q | FeasibleOnOffAux net θ p₁ q.1 q.2} qStar ∧
      onOffDinkelbachObj net p₁ lamStar qStar = 0) := by
  have hg : ∀ q ∈ {q : (Fin L → ℝ) × ℝ | FeasibleOnOffAux net θ p₁ q.1 q.2},
      0 < singleUserPower net p₁ q.1 := fun q hq ↦ hP q.1 hq.2.2
  have hfrac : (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxEE net p₁ q.1 q.2) =
      PaperLib.Optimization.Dinkelbach.fractionalRatio
        (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxRate net p₁ q.2)
        (fun q : (Fin L → ℝ) × ℝ ↦ singleUserPower net p₁ q.1) := by ext q; simp
  have hfrac_pt : onOffAuxEE net p₁ qStar.1 qStar.2 =
      PaperLib.Optimization.Dinkelbach.fractionalRatio
        (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxRate net p₁ q.2)
        (fun q : (Fin L → ℝ) × ℝ ↦ singleUserPower net p₁ q.1) qStar := by simp
  rw [hfrac, hfrac_pt, onOffDinkelbachObj_def]
  dsimp only
  exact PaperLib.Optimization.Dinkelbach.isMaxOn_fractionalRatio_iff_dinkelbachGap_eq
    hg hqStar lamStar

/-- **Dinkelbach root theorem (`H(λ⋆) = 0`)**: at any maximizer `qStar` of
`onOffDinkelbachObj net p₁ lamStar`, `onOffDinkelbachH net θ p₁ lamStar = 0` holds if and only if
`qStar` globally maximizes `onOffAuxEE` with optimal value `lamStar`. -/
theorem onOffDinkelbachH_eq_zero_iff (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) {p₁ : ℝ}
    (hP : ∀ x, BinaryOnOff x → 0 < singleUserPower net p₁ x)
    {qStar : (Fin L → ℝ) × ℝ} (hqStar : FeasibleOnOffAux net θ p₁ qStar.1 qStar.2) {lamStar : ℝ}
    (hmax : IsMaxOn (onOffDinkelbachObj net p₁ lamStar)
      {q | FeasibleOnOffAux net θ p₁ q.1 q.2} qStar) :
    onOffDinkelbachH net θ p₁ lamStar = 0 ↔
      (IsMaxOn (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxEE net p₁ q.1 q.2)
          {q | FeasibleOnOffAux net θ p₁ q.1 q.2} qStar ∧
        onOffAuxEE net p₁ qStar.1 qStar.2 = lamStar) := by
  have hg : ∀ q ∈ {q : (Fin L → ℝ) × ℝ | FeasibleOnOffAux net θ p₁ q.1 q.2},
      0 < singleUserPower net p₁ q.1 := fun q hq ↦ hP q.1 hq.2.2
  have hfrac : (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxEE net p₁ q.1 q.2) =
      PaperLib.Optimization.Dinkelbach.fractionalRatio
        (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxRate net p₁ q.2)
        (fun q : (Fin L → ℝ) × ℝ ↦ singleUserPower net p₁ q.1) := by ext q; simp
  have hfrac_pt : onOffAuxEE net p₁ qStar.1 qStar.2 =
      PaperLib.Optimization.Dinkelbach.fractionalRatio
        (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxRate net p₁ q.2)
        (fun q : (Fin L → ℝ) × ℝ ↦ singleUserPower net p₁ q.1) qStar := by simp
  rw [onOffDinkelbachH_def, hfrac, hfrac_pt]; rw [onOffDinkelbachObj_def] at hmax
  dsimp only at hmax ⊢
  exact PaperLib.Optimization.Dinkelbach.dinkelbachValue_eq_zero_iff hg hqStar hmax

/-! ### Part 2: Binary Quadratic Channel Expansion and Fortet/McCormick Linearization -/

/-- Strictly lower-triangular RIS pair index $(l, m)$ with $m < l$ in `Fin L`. -/
abbrev RISPair (L : ℕ) : Type := {p : Fin L × Fin L // p.2 < p.1}

/-- Direct-link quadratic channel coefficient $D_0 = \|\boldsymbol{g}_1\|_2^2$. -/
noncomputable def quadCoeffD0 (net : RISNetwork 1 L M N) : ℝ := ‖net.g 0‖ ^ 2
theorem quadCoeffD0_def : (quadCoeffD0 : RISNetwork 1 L M N → ℝ) = fun net ↦ ‖net.g 0‖ ^ 2 := by
  ext net; simp [quadCoeffD0]
@[simp, grind =] theorem quadCoeffD0_apply (net : RISNetwork 1 L M N) :
    quadCoeffD0 net = ‖net.g 0‖ ^ 2 := by simp [quadCoeffD0]

/-- Diagonal RIS quadratic channel coefficient $D_l$. -/
noncomputable def quadCoeffDl (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (l : Fin L) : ℝ :=
  ‖cascadedRISChannel net θ 0 l‖ ^ 2 +
    2 * Complex.re (@inner ℂ _ _ (net.g 0) (cascadedRISChannel net θ 0 l))
theorem quadCoeffDl_def :
    (quadCoeffDl : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) → Fin L → ℝ) = fun net θ l ↦
      ‖cascadedRISChannel net θ 0 l‖ ^ 2 +
        2 * Complex.re (@inner ℂ _ _ (net.g 0) (cascadedRISChannel net θ 0 l)) := by
  ext net θ l; simp [quadCoeffDl]
@[simp, grind =] theorem quadCoeffDl_apply (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (l : Fin L) :
    quadCoeffDl net θ l = ‖cascadedRISChannel net θ 0 l‖ ^ 2 +
      2 * Complex.re (@inner ℂ _ _ (net.g 0) (cascadedRISChannel net θ 0 l)) := by
  simp [quadCoeffDl]

/-- Cross-RIS quadratic channel coefficient $D_{lm} = 2 \mathrm{Re} \langle a_l, a_m \rangle$. -/
noncomputable def quadCoeffDlm (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (q : RISPair L) : ℝ :=
  2 * Complex.re (@inner ℂ _ _ (cascadedRISChannel net θ 0 q.1.1)
    (cascadedRISChannel net θ 0 q.1.2))
theorem quadCoeffDlm_def :
    (quadCoeffDlm : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) → RISPair L → ℝ) =
      fun net θ q ↦ 2 * Complex.re (@inner ℂ _ _ (cascadedRISChannel net θ 0 q.1.1)
        (cascadedRISChannel net θ 0 q.1.2)) := by ext net θ q; simp [quadCoeffDlm]
@[simp, grind =] theorem quadCoeffDlm_apply (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (q : RISPair L) :
    quadCoeffDlm net θ q = 2 * Complex.re (@inner ℂ _ _ (cascadedRISChannel net θ 0 q.1.1)
      (cascadedRISChannel net θ 0 q.1.2)) := by simp [quadCoeffDlm]

/-- Hermitian inner-product expansion of $D_0$, $D_l$, and $D_{lm}$ in $\mathbb{C}$. -/
theorem quadCoeff_complex_identities (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ) :
    ((quadCoeffD0 net : ℂ) = @inner ℂ _ _ (net.g 0) (net.g 0)) ∧
      (∀ l : Fin L, (quadCoeffDl net θ l : ℂ) =
        @inner ℂ _ _ (cascadedRISChannel net θ 0 l) (cascadedRISChannel net θ 0 l) +
          @inner ℂ _ _ (net.g 0) (cascadedRISChannel net θ 0 l) +
          @inner ℂ _ _ (cascadedRISChannel net θ 0 l) (net.g 0)) ∧
      (∀ q : RISPair L, (quadCoeffDlm net θ q : ℂ) =
        @inner ℂ _ _ (cascadedRISChannel net θ 0 q.1.1) (cascadedRISChannel net θ 0 q.1.2) +
          @inner ℂ _ _ (cascadedRISChannel net θ 0 q.1.2) (cascadedRISChannel net θ 0 q.1.1)) := by
  have h_add_conj : ∀ u v : EuclideanSpace ℂ (Fin M),
      @inner ℂ _ _ u v + @inner ℂ _ _ v u = (2 * Complex.re (@inner ℂ _ _ u v) : ℂ) := by
    intro u v; rw [← inner_conj_symm u v]; apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat] <;> ring
  refine ⟨?_, fun l ↦ ?_, fun q ↦ ?_⟩
  · rw [quadCoeffD0_apply, inner_self_eq_norm_sq_to_K]; norm_cast
  · rw [quadCoeffDl_apply, add_assoc, h_add_conj, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  · rw [quadCoeffDlm_apply, h_add_conj]; push_cast; rfl

/-- Linearized channel-gain expression $D_0 + \sum_l D_l x_l + \sum_{l > m} D_{lm} z_{lm}$. -/
noncomputable def linearizedChannelGain (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (x : Fin L → ℝ) (z : RISPair L → ℝ) : ℝ :=
  quadCoeffD0 net + (∑ l, quadCoeffDl net θ l * x l) + ∑ q : RISPair L, quadCoeffDlm net θ q * z q
theorem linearizedChannelGain_def :
    (linearizedChannelGain : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin L → ℝ) → (RISPair L → ℝ) → ℝ) = fun net θ x z ↦
        quadCoeffD0 net + (∑ l, quadCoeffDl net θ l * x l) +
          ∑ q : RISPair L, quadCoeffDlm net θ q * z q := by
  ext net θ x z; simp [linearizedChannelGain]
@[simp, grind =] theorem linearizedChannelGain_apply (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (x : Fin L → ℝ) (z : RISPair L → ℝ) :
    linearizedChannelGain net θ x z = quadCoeffD0 net + (∑ l, quadCoeffDl net θ l * x l) +
      ∑ q : RISPair L, quadCoeffDlm net θ q * z q := by simp [linearizedChannelGain]

private theorem sum_offDiag_symmetric (f : Fin L → Fin L → ℝ) (hsym : ∀ l m, f l m = f m l) :
    (∑ l : Fin L, ∑ m : Fin L, f l m) =
      (∑ l : Fin L, f l l) + 2 * ∑ q : RISPair L, f q.1.1 q.1.2 := by
  have hprod := (Fintype.sum_prod_type fun p : Fin L × Fin L ↦ f p.1 p.2).symm
  have hsplit1 : (∑ p : Fin L × Fin L, f p.1 p.2) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 = p.2), f p.1 p.2) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 ≠ p.2), f p.1 p.2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 = p.2), f p.1 p.2) =
      ∑ l : Fin L, f l l := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_
      (fun l _ ↦ ⟨(l, l), by simp, rfl⟩) ?_
    · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; rw [hp]
  have hoff : (∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 ≠ p.2), f p.1 p.2) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.2 < p.1), f p.1 p.2) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 < p.2), f p.1 p.2 := by
    rw [← Finset.sum_union]
    · congr 1; ext ⟨l, m⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt.trans or_comm
    · rw [Finset.disjoint_filter]; exact fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1 < p.2), f p.1 p.2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.2 < p.1), f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ (fun p _ ↦ hsym p.1 p.2)
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [hp], rfl⟩
  have hsub : (∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦ p.2 < p.1), f p.1 p.2) =
      ∑ q : RISPair L, f q.1.1 q.1.2 := by
    simpa [RISPair] using (Finset.sum_subtype
      (Finset.univ.filter (fun p : Fin L × Fin L ↦ p.2 < p.1)) (by simp) (fun p ↦ f p.1 p.2))
  rw [hprod, hsplit1, hdiag, hoff, hswap, hsub]; ring

/-- **Binary quadratic channel expansion**: for any binary RIS on-off vector $x \in \{0, 1\}^L$,
`singleUserChannelGain net θ x` equals `linearizedChannelGain` evaluated at $z_{lm} = x_l x_m$. -/
theorem singleUserChannelGain_eq_quadExpansion (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) {x : Fin L → ℝ} (hx : BinaryOnOff x) :
    singleUserChannelGain net θ x = linearizedChannelGain net θ x (fun q ↦ x q.1.1 * x q.1.2) := by
  let g₀ := net.g 0
  let a : Fin L → EuclideanSpace ℂ (Fin M) := fun l ↦ cascadedRISChannel net θ 0 l
  let S : EuclideanSpace ℂ (Fin M) := ∑ l, (x l : ℂ) • a l
  have hconj_re : ∀ u v : EuclideanSpace ℂ (Fin M),
      Complex.re (@inner ℂ _ _ v u) = Complex.re (@inner ℂ _ _ u v) := fun u v ↦ by
    rw [← inner_conj_symm u v]; exact Complex.conj_re _
  have hnorm_sum : ‖g₀ + S‖ ^ 2 = ‖g₀‖ ^ 2 + 2 * Complex.re (@inner ℂ _ _ g₀ S) + ‖S‖ ^ 2 := by
    have hself : Complex.re (@inner ℂ _ _ (g₀ + S) (g₀ + S)) = ‖g₀ + S‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (g₀ + S)
    rw [inner_add_left, inner_add_right, inner_add_right] at hself
    have h1 : Complex.re (@inner ℂ _ _ g₀ g₀) = ‖g₀‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g₀
    have h2 : Complex.re (@inner ℂ _ _ S S) = ‖S‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) S
    simp only [Complex.add_re] at hself; linarith [hconj_re g₀ S]
  have hcross : 2 * Complex.re (@inner ℂ _ _ g₀ S) =
      ∑ l, 2 * Complex.re (@inner ℂ _ _ g₀ (a l)) * x l := by
    simp only [S, inner_sum, inner_smul_right]; rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [Complex.mul_re]; ring
  have hS_sq : ‖S‖ ^ 2 =
      ∑ l : Fin L, ∑ m : Fin L, Complex.re (@inner ℂ _ _ (a l) (a m)) * (x l * x m) := by
    have hself : Complex.re (@inner ℂ _ _ S S) = ‖S‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) S
    rw [← hself]; simp only [S, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Complex.mul_re]; ring
  have hsym : ∀ l m : Fin L, Complex.re (@inner ℂ _ _ (a l) (a m)) * (x l * x m) =
      Complex.re (@inner ℂ _ _ (a m) (a l)) * (x m * x l) := fun l m ↦ by
    rw [hconj_re (a l) (a m), mul_comm (x m) (x l)]
  rw [singleUserChannelGain_apply, effectiveChannel_def]
  change ‖g₀ + S‖ ^ 2 = linearizedChannelGain net θ x (fun q ↦ x q.1.1 * x q.1.2)
  rw [hnorm_sum, hcross, hS_sq, sum_offDiag_symmetric _ hsym]
  have hdiag_x : ∀ l : Fin L,
      Complex.re (@inner ℂ _ _ (a l) (a l)) * (x l * x l) = ‖a l‖ ^ 2 * x l := fun l ↦ by
    rw [show Complex.re (@inner ℂ _ _ (a l) (a l)) = ‖a l‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) (a l), ← sq, hx.sq_eq_self l]
  simp only [hdiag_x, linearizedChannelGain_apply, quadCoeffD0_apply, quadCoeffDl_apply,
    quadCoeffDlm_apply, Finset.mul_sum]
  have hlin : (∑ l, 2 * Complex.re (@inner ℂ _ _ g₀ (a l)) * x l) + (∑ l, ‖a l‖ ^ 2 * x l) =
      ∑ l, (‖a l‖ ^ 2 + 2 * Complex.re (@inner ℂ _ _ g₀ (a l))) * x l := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpair : (∑ q : RISPair L, 2 * (Complex.re (@inner ℂ _ _ (a q.1.1) (a q.1.2)) *
        (x q.1.1 * x q.1.2))) =
      ∑ q : RISPair L, 2 * Complex.re (@inner ℂ _ _ (a q.1.1) (a q.1.2)) *
        (x q.1.1 * x q.1.2) := Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Fortet/McCormick linear envelope constraints on $(x, z)$ for all pairs $q = (l, m)$. -/
def IsMcCormickPair (x : Fin L → ℝ) (z : RISPair L → ℝ) : Prop := ∀ q : RISPair L,
  x q.1.1 + x q.1.2 - 1 ≤ z q ∧ z q ∈ Set.Icc 0 1 ∧ z q ≤ x q.1.1 ∧ z q ≤ x q.1.2
theorem IsMcCormickPair_def : (IsMcCormickPair : (Fin L → ℝ) → (RISPair L → ℝ) → Prop) =
    fun x z ↦ ∀ q : RISPair L,
      x q.1.1 + x q.1.2 - 1 ≤ z q ∧ z q ∈ Set.Icc 0 1 ∧ z q ≤ x q.1.1 ∧ z q ≤ x q.1.2 := by
  ext x z; simp [IsMcCormickPair]
@[simp, grind =] theorem isMcCormickPair_iff (x : Fin L → ℝ) (z : RISPair L → ℝ) :
    IsMcCormickPair x z ↔ ∀ q : RISPair L,
      x q.1.1 + x q.1.2 - 1 ≤ z q ∧ z q ∈ Set.Icc 0 1 ∧ z q ≤ x q.1.1 ∧ z q ≤ x q.1.2 := by
  simp [IsMcCormickPair]

/-- For any $x \in [0, 1]^L$, $z_{lm} = x_l x_m$ satisfies the McCormick inequalities. -/
theorem isMcCormickPair_mul_of_mem_Icc {x : Fin L → ℝ} (hx : ∀ l, x l ∈ Set.Icc 0 1) :
    IsMcCormickPair x (fun q ↦ x q.1.1 * x q.1.2) := fun q ↦ by
  obtain ⟨h10, h11⟩ := hx q.1.1; obtain ⟨h20, h21⟩ := hx q.1.2
  exact ⟨by nlinarith, ⟨mul_nonneg h10 h20, by nlinarith⟩, by nlinarith, by nlinarith⟩

/-- **Exactness of Fortet/McCormick linearization on $\{0, 1\}^L$**: when `BinaryOnOff x` holds,
`IsMcCormickPair x z` holds if and only if $z_{lm} = x_l x_m$ for every pair $q = (l, m)$. -/
theorem isMcCormickPair_iff_eq_mul {x : Fin L → ℝ} {z : RISPair L → ℝ} (hx : BinaryOnOff x) :
    IsMcCormickPair x z ↔ ∀ q : RISPair L, z q = x q.1.1 * x q.1.2 := by
  have hx' := (binaryOnOff_iff x).mp hx
  rw [isMcCormickPair_iff]
  refine ⟨fun hz q ↦ ?_, fun hz q ↦ ?_⟩
  · obtain ⟨hlo, ⟨hz0, _⟩, hzx1, hzx2⟩ := hz q
    rcases hx' q.1.1 with h1 | h1 <;> rcases hx' q.1.2 with h2 | h2 <;>
      (rw [h1] at hlo hzx1 ⊢; rw [h2] at hlo hzx2 ⊢; linarith)
  · rw [hz q]; exact isMcCormickPair_mul_of_mem_Icc (fun l ↦ ⟨hx.nonneg l, hx.le_one l⟩) q

/-- Feasibility predicate for the linearized mixed-integer RIS on-off problem. -/
def FeasibleLinearizedOnOff (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) : Prop :=
  y ≤ linearizedChannelGain net θ x z ∧ IsMcCormickPair x z ∧
    minChannelGainAux net p₁ ≤ y ∧ BinaryOnOff x
theorem FeasibleLinearizedOnOff_def :
    (FeasibleLinearizedOnOff : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      ℝ → (Fin L → ℝ) → ℝ → (RISPair L → ℝ) → Prop) = fun net θ p₁ x y z ↦
        y ≤ linearizedChannelGain net θ x z ∧ IsMcCormickPair x z ∧
          minChannelGainAux net p₁ ≤ y ∧ BinaryOnOff x := by
  ext net θ p₁ x y z; simp [FeasibleLinearizedOnOff]
@[simp, grind =] theorem feasibleLinearizedOnOff_iff (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) :
    FeasibleLinearizedOnOff net θ p₁ x y z ↔ y ≤ linearizedChannelGain net θ x z ∧
      IsMcCormickPair x z ∧ minChannelGainAux net p₁ ≤ y ∧ BinaryOnOff x := by
  simp [FeasibleLinearizedOnOff]

/-- Feasibility predicate for the `[0, 1]` convex relaxation of the linearized RIS problem. -/
def FeasibleRelaxedOnOff (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) : Prop :=
  y ≤ linearizedChannelGain net θ x z ∧ IsMcCormickPair x z ∧
    minChannelGainAux net p₁ ≤ y ∧ ∀ l, x l ∈ Set.Icc 0 1
theorem FeasibleRelaxedOnOff_def :
    (FeasibleRelaxedOnOff : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      ℝ → (Fin L → ℝ) → ℝ → (RISPair L → ℝ) → Prop) = fun net θ p₁ x y z ↦
        y ≤ linearizedChannelGain net θ x z ∧ IsMcCormickPair x z ∧
          minChannelGainAux net p₁ ≤ y ∧ ∀ l, x l ∈ Set.Icc 0 1 := by
  ext net θ p₁ x y z; simp [FeasibleRelaxedOnOff]
@[simp, grind =] theorem feasibleRelaxedOnOff_iff (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) :
    FeasibleRelaxedOnOff net θ p₁ x y z ↔ y ≤ linearizedChannelGain net θ x z ∧
      IsMcCormickPair x z ∧ minChannelGainAux net p₁ ≤ y ∧ ∀ l, x l ∈ Set.Icc 0 1 := by
  simp [FeasibleRelaxedOnOff]

/-- Inclusion of the integer feasible set `FeasibleLinearizedOnOff` in its `[0, 1]` convex
relaxation `FeasibleRelaxedOnOff`. -/
theorem feasibleRelaxedOnOff_of_feasibleLinearizedOnOff {net : RISNetwork 1 L M N}
    {θ : ∀ l : Fin L, Fin (N l) → ℝ} {p₁ : ℝ} {x : Fin L → ℝ} {y : ℝ} {z : RISPair L → ℝ}
    (h : FeasibleLinearizedOnOff net θ p₁ x y z) : FeasibleRelaxedOnOff net θ p₁ x y z :=
  ⟨h.1, h.2.1, h.2.2.1, fun l ↦ ⟨h.2.2.2.nonneg l, h.2.2.2.le_one l⟩⟩

/-- **Exact constraint equivalence between `FeasibleLinearizedOnOff` and `FeasibleOnOffAux`**. -/
theorem feasibleLinearizedOnOff_iff_feasibleOnOffAux (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) :
    FeasibleLinearizedOnOff net θ p₁ x y z ↔
      FeasibleOnOffAux net θ p₁ x y ∧ z = fun q ↦ x q.1.1 * x q.1.2 := by
  rw [feasibleLinearizedOnOff_iff, feasibleOnOffAux_iff]
  refine ⟨fun ⟨hy_lin, hmc, hy_min, hx⟩ ↦ ?_, fun ⟨⟨hy_ch, hy_min, hx⟩, hzeq⟩ ↦ ?_⟩
  · have hz : z = fun q ↦ x q.1.1 * x q.1.2 := funext ((isMcCormickPair_iff_eq_mul hx).mp hmc)
    subst hz; rw [← singleUserChannelGain_eq_quadExpansion net θ hx] at hy_lin
    exact ⟨⟨hy_lin, hy_min, hx⟩, rfl⟩
  · subst hzeq; rw [singleUserChannelGain_eq_quadExpansion net θ hx] at hy_ch
    exact ⟨hy_ch, (isMcCormickPair_iff_eq_mul hx).mpr fun _ ↦ rfl, hy_min, hx⟩

/-- Projection equivalence $(\exists z, \text{FeasibleLinearizedOnOff}) \leftrightarrow
\text{FeasibleOnOffAux}$. -/
theorem exists_feasibleLinearizedOnOff_iff (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ) :
    (∃ z, FeasibleLinearizedOnOff net θ p₁ x y z) ↔ FeasibleOnOffAux net θ p₁ x y := by
  simp_rw [feasibleLinearizedOnOff_iff_feasibleOnOffAux]; simp

/-- **Equivalence of the linearized integer problem and the Dinkelbach subproblem**. -/
theorem isMaxOn_feasibleLinearizedOnOff_iff (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ lam : ℝ)
    (xStar : Fin L → ℝ) (yStar : ℝ) (zStar : RISPair L → ℝ) :
    (FeasibleLinearizedOnOff net θ p₁ xStar yStar zStar ∧
        IsMaxOn (fun w : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) ↦
            onOffDinkelbachObj net p₁ lam (w.1, w.2.1))
          {w | FeasibleLinearizedOnOff net θ p₁ w.1 w.2.1 w.2.2} (xStar, yStar, zStar)) ↔
      (FeasibleOnOffAux net θ p₁ xStar yStar ∧ zStar = (fun q ↦ xStar q.1.1 * xStar q.1.2) ∧
        IsMaxOn (onOffDinkelbachObj net p₁ lam)
          {q | FeasibleOnOffAux net θ p₁ q.1 q.2} (xStar, yStar)) := by
  rw [feasibleLinearizedOnOff_iff_feasibleOnOffAux]
  refine ⟨fun ⟨⟨hf, hz⟩, hmax⟩ ↦ ⟨hf, hz, ?_⟩, fun ⟨hf, hz, hmax⟩ ↦ ⟨⟨hf, hz⟩, ?_⟩⟩
  · rintro ⟨x, y⟩ hxy
    have hw : (x, y, fun q : RISPair L ↦ x q.1.1 * x q.1.2) ∈
        {w | FeasibleLinearizedOnOff net θ p₁ w.1 w.2.1 w.2.2} :=
      (feasibleLinearizedOnOff_iff_feasibleOnOffAux net θ p₁ x y _).mpr ⟨hxy, rfl⟩
    exact hmax hw
  · rintro ⟨x, y, z⟩ hw
    exact hmax ((feasibleLinearizedOnOff_iff_feasibleOnOffAux net θ p₁ x y z).mp hw).1

/-- Equality between the supremum of `onOffDinkelbachObj` over `FeasibleLinearizedOnOff` and the
Dinkelbach value function `onOffDinkelbachH`. -/
theorem sSup_feasibleLinearizedOnOff_eq_onOffDinkelbachH (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ lam : ℝ) :
    sSup ((fun w : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) ↦
        onOffDinkelbachObj net p₁ lam (w.1, w.2.1)) ''
      {w | FeasibleLinearizedOnOff net θ p₁ w.1 w.2.1 w.2.2}) =
      onOffDinkelbachH net θ p₁ lam := by
  rw [onOffDinkelbachH_apply]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred, Prod.exists]
  exact ⟨fun ⟨x, y, z, hw, hv⟩ ↦
      ⟨x, y, ((feasibleLinearizedOnOff_iff_feasibleOnOffAux net θ p₁ x y z).mp hw).1, hv⟩,
    fun ⟨x, y, hxy, hv⟩ ↦ ⟨x, y, fun q ↦ x q.1.1 * x q.1.2,
      (feasibleLinearizedOnOff_iff_feasibleOnOffAux net θ p₁ x y _).mpr ⟨hxy, rfl⟩, hv⟩⟩

/-- **Convexity of the `[0, 1]` relaxed feasible domain** `FeasibleRelaxedOnOff`. -/
theorem convex_feasibleRelaxedOnOff (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) :
    Convex ℝ {w : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) |
      FeasibleRelaxedOnOff net θ p₁ w.1 w.2.1 w.2.2} := by
  rintro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ a b ha hb hab
  change FeasibleRelaxedOnOff net θ p₁ x₁ y₁ z₁ at h₁
  change FeasibleRelaxedOnOff net θ p₁ x₂ y₂ z₂ at h₂
  change FeasibleRelaxedOnOff net θ p₁ (a • x₁ + b • x₂) (a * y₁ + b * y₂) (a • z₁ + b • z₂)
  rcases h₁ with ⟨hy₁, hmc₁, hmin₁, hx₁⟩; rcases h₂ with ⟨hy₂, hmc₂, hmin₂, hx₂⟩
  refine ⟨?_, fun q ↦ ?_, ?_, fun l ↦ ?_⟩
  · have hlin : linearizedChannelGain net θ (a • x₁ + b • x₂) (a • z₁ + b • z₂) =
        a * linearizedChannelGain net θ x₁ z₁ + b * linearizedChannelGain net θ x₂ z₂ := by
      simp only [linearizedChannelGain_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib]
      have hsumx : (∑ l, quadCoeffDl net θ l * (a * x₁ l)) +
            (∑ l, quadCoeffDl net θ l * (b * x₂ l)) =
          a * (∑ l, quadCoeffDl net θ l * x₁ l) + b * (∑ l, quadCoeffDl net θ l * x₂ l) := by
        simp only [Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsumz : (∑ q : RISPair L, quadCoeffDlm net θ q * (a * z₁ q)) +
            (∑ q : RISPair L, quadCoeffDlm net θ q * (b * z₂ q)) =
          a * (∑ q : RISPair L, quadCoeffDlm net θ q * z₁ q) +
            b * (∑ q : RISPair L, quadCoeffDlm net θ q * z₂ q) := by
        simp only [Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [show quadCoeffD0 net = (a + b) * quadCoeffD0 net by rw [hab, one_mul]]
    rw [hlin]; nlinarith
  · obtain ⟨h1a, ⟨h1b, h1c⟩, h1d, h1e⟩ := hmc₁ q; obtain ⟨h2a, ⟨h2b, h2c⟩, h2d, h2e⟩ := hmc₂ q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨by nlinarith, ⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · calc minChannelGainAux net p₁ = (a + b) * minChannelGainAux net p₁ := by rw [hab, one_mul]
      _ ≤ a * y₁ + b * y₂ := by nlinarith
  · obtain ⟨hx10, hx11⟩ := hx₁ l; obtain ⟨hx20, hx21⟩ := hx₂ l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Concavity of the parametric Dinkelbach objective** on `FeasibleRelaxedOnOff`. -/
theorem concaveOn_onOffDinkelbachObj_feasibleRelaxedOnOff (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) {p₁ : ℝ} (lam : ℝ)
    (hB : 0 ≤ net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁) :
    ConcaveOn ℝ {w : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) |
        FeasibleRelaxedOnOff net θ p₁ w.1 w.2.1 w.2.2}
      (fun w ↦ onOffDinkelbachObj net p₁ lam (w.1, w.2.1)) := by
  refine ⟨convex_feasibleRelaxedOnOff net θ p₁, ?_⟩
  rintro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ a b ha hb hab
  change FeasibleRelaxedOnOff net θ p₁ x₁ y₁ z₁ at h₁
  change FeasibleRelaxedOnOff net θ p₁ x₂ y₂ z₂ at h₂
  have hu₁ := one_add_snr_pos_of_minChannelGainAux_le net hσ hp₁ h₁.2.2.1
  have hu₂ := one_add_snr_pos_of_minChannelGainAux_le net hσ hp₁ h₂.2.2.1
  have hlog_conc := strictConcaveOn_log_Ioi.concaveOn.2 hu₁ hu₂ ha hb hab
  simp only [smul_eq_mul] at hlog_conc
  have harg : a * (1 + p₁ * y₁ / net.σ ^ 2) + b * (1 + p₁ * y₂ / net.σ ^ 2) =
      1 + p₁ * (a * y₁ + b * y₂) / net.σ ^ 2 := by
    calc a * (1 + p₁ * y₁ / net.σ ^ 2) + b * (1 + p₁ * y₂ / net.σ ^ 2)
        = (a + b) + p₁ * (a * y₁ + b * y₂) / net.σ ^ 2 := by ring
      _ = 1 + p₁ * (a * y₁ + b * y₂) / net.σ ^ 2 := by rw [hab]
  rw [harg] at hlog_conc
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrate_conc : a * onOffAuxRate net p₁ y₁ + b * onOffAuxRate net p₁ y₂ ≤
      onOffAuxRate net p₁ (a * y₁ + b * y₂) := by
    simp only [onOffAuxRate_apply, Real.logb]
    have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_conc hln2.le) hB
    linarith [show net.B * ((a * Real.log (1 + p₁ * y₁ / net.σ ^ 2) +
          b * Real.log (1 + p₁ * y₂ / net.σ ^ 2)) / Real.log 2) =
        a * (net.B * (Real.log (1 + p₁ * y₁ / net.σ ^ 2) / Real.log 2)) +
          b * (net.B * (Real.log (1 + p₁ * y₂ / net.σ ^ 2) / Real.log 2)) by ring]
  have hpow_aff : singleUserPower net p₁ (a • x₁ + b • x₂) =
      a * singleUserPower net p₁ x₁ + b * singleUserPower net p₁ x₂ := by
    simp only [singleUserPower_apply, risPowerConsumption_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have hsum : (∑ l, a * x₁ l * (N l : ℝ) * net.P_R) + (∑ l, b * x₂ l * (N l : ℝ) * net.P_R) =
        a * (∑ l, x₁ l * (N l : ℝ) * net.P_R) + b * (∑ l, x₂ l * (N l : ℝ) * net.P_R) := by
      simp only [Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [show net.μ * p₁ + net.P_user 0 + net.P_B =
      (a + b) * (net.μ * p₁ + net.P_user 0 + net.P_B) by rw [hab, one_mul]]
  change a * onOffDinkelbachObj net p₁ lam (x₁, y₁) + b * onOffDinkelbachObj net p₁ lam (x₂, y₂) ≤
    onOffDinkelbachObj net p₁ lam (a • x₁ + b • x₂, a * y₁ + b * y₂)
  simp only [onOffDinkelbachObj_apply, hpow_aff]; linarith

end Papers.arxiv_2005_00269

end
