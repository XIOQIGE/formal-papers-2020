module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isam Al-Darabsah, Sue Ann Campbell,
   "M-current Induced Bogdanov-Takens Bifurcation and Switching of Neuron Excitability Class",
   arXiv:2008.01845 (v1), https://arxiv.org/abs/2008.01845. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2008_01845.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence of Equilibria and Algebraic Parameterizations of BT, Cusp, and BTC Points

Formalization of Section 2.1 (equilibrium existence), Section 4 (parameterizations `X_1`–`Z_2`,
BT/CP/BTC parameter existence, Remark 4.1), and leak-conductance monotonicity (Sections 5 and 7)
of `arXiv:2008.01845v1` (`AC_II__R1.tex`).

## Main declarations

- `ConductanceModel.channelH2`, `channelH1`, `U_func_channel_decomp`, `channelH2_nonneg`,
  `channelH2_le`, `abs_channelH1_le`, `tendsto_U_func_atTop`, `tendsto_U_func_atBot`,
  `exists_I_inf_eq_zero`, `exists_equilibrium`, `exists_equilibrium_positive_conductances`:
  Section 2.1 (Eqs. (3)–(4)).
- `ConductanceModel.deriv_I_inf_eq_param1`, `btConA1_iff_param1`, `deriv2_I_inf_eq_param3`,
  `deriv2_I_inf_eq_zero_iff_param3`, `partialDeriv_f1_wIdx`, `partialDeriv_f1_aIdx`,
  `partialDeriv_f2_vIdx`, `partialDeriv_f3_vIdx`, `btConA2_iff_param2`: exact derivatives
  (Eq. (8)) and linear parameterizations (Section 4, Eqs. (21)–(23)).
- `ConductanceModel.exists_bt_params`, `exists_cusp_params`, `exists_btc_params`,
  `exists_bt_params_zero_gL`, `exists_cusp_params_zero_gL`, `btCapacitance`,
  `exists_btc_params_vary_CM`: BT, CP, and BTC parameter existence (Eqs. (24)–(25),
  Remark 4.1).
- `ConductanceModel.gMCurve`, `X1_pos_of_noninactivating`, `gMCurve_strictAnti_in_gL`:
  general `g_L`-monotonicity of `g_M(V)`.

## Source correspondence

`AC_II__R1.tex` (`arXiv:2008.01845v1`): Section 2.1, Section 3 (Eqs. (5)–(8)), Section 4,
Section 5, and Section 7.

## Formalization notes

None. The display of `U(V^*)` in Section 2.1 (line 343) prints `g_M m_∞(V^*)` for
`g_M w_∞(V^*) V_K`, a minor typographical slip that does not affect the subsequent limits.
-/

namespace Papers.arxiv_2008_01845

universe u

public section

namespace ConductanceModel

variable {ι : Type u}

/-! ### Section 2.1: Channel Decomposition and Existence of Equilibria -/

section ChannelEquilibria

variable {κ : Type*} [Fintype κ]

/-- Conductance sum `h_2(V) = ∑ i, g_i ρ_i(V) ∏_{j ∈ φ_i} a_{j,∞}(V)^{p_{i,j}}` in `U(V)`. -/
def channelH2 (m : ConductanceModel ι) (ch : κ → IonicChannel ι) (V : ℝ) : ℝ :=
  ∑ i : κ, (ch i).g * (ch i).instFactor V * ∏ j ∈ (ch i).gates, m.a_inf j V ^ (ch i).power j

/-- Voltage-weighted offset sum `h_1(V) = ∑ i, g_i V_i ρ_i(V) ∏_{j ∈ φ_i} a_{j,∞}(V)^{p_{i,j}}`. -/
def channelH1 (m : ConductanceModel ι) (ch : κ → IonicChannel ι) (V : ℝ) : ℝ :=
  ∑ i : κ, (ch i).g * (ch i).V_rev * (ch i).instFactor V *
    ∏ j ∈ (ch i).gates, m.a_inf j V ^ (ch i).power j

lemma channelH2_def (m : ConductanceModel ι) (ch : κ → IonicChannel ι) (V : ℝ) :
    m.channelH2 ch V = ∑ i : κ, (ch i).g * (ch i).instFactor V *
      ∏ j ∈ (ch i).gates, m.a_inf j V ^ (ch i).power j := by rfl

lemma channelH1_def (m : ConductanceModel ι) (ch : κ → IonicChannel ι) (V : ℝ) :
    m.channelH1 ch V = ∑ i : κ, (ch i).g * (ch i).V_rev * (ch i).instFactor V *
      ∏ j ∈ (ch i).gates, m.a_inf j V ^ (ch i).power j := by rfl

/-- Decomposition of `U(V)` into linear-in-`V` conductance and bounded offset sums. -/
theorem U_func_channel_decomp (m : ConductanceModel ι) (ch : κ → IonicChannel ι)
    (hion : m.I_ion = ionicCurrentOfChannels ch) (V : ℝ) :
    m.U_func V = (m.g_L + m.g_M * m.w_inf V + m.channelH2 ch V) * V -
      (m.g_M * m.w_inf V * m.V_K + m.channelH1 ch V) - m.g_L * m.V_L := by
  rw [U_func_def, I_ion_inf_def, hion, ionicCurrentOfChannels_def, channelH2_def, channelH1_def]
  have hsum : (∑ i : κ, (ch i).g * (ch i).instFactor V *
        ∏ j ∈ (ch i).gates, m.a_inf j V ^ (ch i).power j) * V -
      (∑ i : κ, (ch i).g * (ch i).V_rev * (ch i).instFactor V *
        ∏ j ∈ (ch i).gates, m.a_inf j V ^ (ch i).power j) =
      -(∑ i : κ, (ch i).g * ((ch i).V_rev - V) * (ch i).instFactor V *
        ∏ j ∈ (ch i).gates, m.a_inf j V ^ (ch i).power j) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma channel_factor_bounds (m : ConductanceModel ι) (c : IonicChannel ι) {V : ℝ}
    (hinst : 0 ≤ c.instFactor V ∧ c.instFactor V ≤ 1)
    (ha : ∀ j, 0 ≤ m.a_inf j V ∧ m.a_inf j V ≤ 1) :
    0 ≤ c.instFactor V * ∏ j ∈ c.gates, m.a_inf j V ^ c.power j ∧
      c.instFactor V * ∏ j ∈ c.gates, m.a_inf j V ^ c.power j ≤ 1 := by
  have hp0 : 0 ≤ ∏ j ∈ c.gates, m.a_inf j V ^ c.power j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (ha j).1 _
  have hp1 : (∏ j ∈ c.gates, m.a_inf j V ^ c.power j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (ha j).1 _) (fun j _ ↦ pow_le_one₀ (ha j).1 (ha j).2)
  exact ⟨mul_nonneg hinst.1 hp0, by nlinarith [hinst.1, hinst.2, hp0, hp1]⟩

section PointwiseBounds

variable (m : ConductanceModel ι) (ch : κ → IonicChannel ι) {V : ℝ}
  (hg : ∀ i, 0 ≤ (ch i).g) (hinst : ∀ i, 0 ≤ (ch i).instFactor V ∧ (ch i).instFactor V ≤ 1)
  (ha : ∀ j, 0 ≤ m.a_inf j V ∧ m.a_inf j V ≤ 1)
include hg hinst ha

/-- Non-negativity of `h_2(V)` when `g_i ≥ 0` and activations lie in `[0, 1]`. -/
theorem channelH2_nonneg : 0 ≤ m.channelH2 ch V := by
  rw [channelH2_def]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (hg i) (channel_factor_bounds m (ch i) (hinst i) ha).1

/-- Upper bound `h_2(V) ≤ ∑ i, g_i` when `g_i ≥ 0` and activations lie in `[0, 1]`. -/
theorem channelH2_le : m.channelH2 ch V ≤ ∑ i : κ, (ch i).g := by
  rw [channelH2_def]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [mul_assoc]
    exact mul_le_of_le_one_right (hg i) (channel_factor_bounds m (ch i) (hinst i) ha).2

/-- Uniform bound `|h_1(V)| ≤ ∑ i, g_i |V_i|` on the channel offset sum. -/
theorem abs_channelH1_le : |m.channelH1 ch V| ≤ ∑ i : κ, (ch i).g * |(ch i).V_rev| := by
  rw [channelH1_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hfac := channel_factor_bounds m (ch i) (hinst i) ha
  rw [mul_assoc ((ch i).g * (ch i).V_rev), abs_mul, abs_mul, abs_of_nonneg (hg i),
    abs_of_nonneg hfac.1]
  exact mul_le_of_le_one_right (mul_nonneg (hg i) (abs_nonneg _)) hfac.2

private lemma abs_offset_le (hgM : 0 ≤ m.g_M) (hw : 0 ≤ m.w_inf V ∧ m.w_inf V ≤ 1) :
    |m.g_M * m.w_inf V * m.V_K + m.channelH1 ch V| ≤
      m.g_M * |m.V_K| + ∑ i : κ, (ch i).g * |(ch i).V_rev| := by
  have hwK : |m.g_M * m.w_inf V * m.V_K| ≤ m.g_M * |m.V_K| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hgM, abs_of_nonneg hw.1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hw.2) hgM
  exact (abs_add_le _ _).trans (add_le_add hwK (m.abs_channelH1_le ch hg hinst ha))

end PointwiseBounds

section GlobalBounds

variable (m : ConductanceModel ι) (ch : κ → IonicChannel ι)
  (hion : m.I_ion = ionicCurrentOfChannels ch) (hgL : 0 < m.g_L) (hgM : 0 ≤ m.g_M)
  (hg : ∀ i, 0 ≤ (ch i).g) (hw : ∀ V, 0 ≤ m.w_inf V ∧ m.w_inf V ≤ 1)
  (ha : ∀ j V, 0 ≤ m.a_inf j V ∧ m.a_inf j V ≤ 1)
  (hinst : ∀ i V, 0 ≤ (ch i).instFactor V ∧ (ch i).instFactor V ≤ 1)
include ch hion hgL hgM hg hw ha hinst

/-- Divergence `lim_{V → +∞} U(V) = +∞` for bounded channel-based conductance models. -/
theorem tendsto_U_func_atTop : Filter.Tendsto m.U_func Filter.atTop Filter.atTop := by
  let C : ℝ := m.g_M * |m.V_K| + (∑ i : κ, (ch i).g * |(ch i).V_rev|) + m.g_L * m.V_L
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (by
    simpa [sub_eq_add_neg] using
      (Filter.tendsto_id.const_mul_atTop hgL).atTop_add (tendsto_const_nhds (x := -C)))
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with V hV
  rw [m.U_func_channel_decomp ch hion V]
  have hh2 := m.channelH2_nonneg ch hg (fun i ↦ hinst i V) (fun j ↦ ha j V)
  have hoff := (abs_le.mp (abs_offset_le m ch hg (fun i ↦ hinst i V) (fun j ↦ ha j V)
    hgM (hw V))).2
  have hcond := mul_le_mul_of_nonneg_right
    (show m.g_L ≤ m.g_L + m.g_M * m.w_inf V + m.channelH2 ch V by
      linarith [mul_nonneg hgM (hw V).1]) hV
  dsimp only [C]; linarith

/-- Divergence `lim_{V → -∞} U(V) = -∞` for bounded channel-based conductance models. -/
theorem tendsto_U_func_atBot : Filter.Tendsto m.U_func Filter.atBot Filter.atBot := by
  let C : ℝ := m.g_M * |m.V_K| + (∑ i : κ, (ch i).g * |(ch i).V_rev|) - m.g_L * m.V_L
  refine Filter.tendsto_atBot_mono' Filter.atBot ?_
    ((Filter.tendsto_id.const_mul_atBot hgL).atBot_add (tendsto_const_nhds (x := C)))
  filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with V hV
  rw [m.U_func_channel_decomp ch hion V]
  have hh2 := m.channelH2_nonneg ch hg (fun i ↦ hinst i V) (fun j ↦ ha j V)
  have hoff := (abs_le.mp (abs_offset_le m ch hg (fun i ↦ hinst i V) (fun j ↦ ha j V)
    hgM (hw V))).1
  have hcond := mul_le_mul_of_nonpos_right
    (show m.g_L ≤ m.g_L + m.g_M * m.w_inf V + m.channelH2 ch V by
      linarith [mul_nonneg hgM (hw V).1]) hV
  dsimp only [C, id]; linarith

/-- Existence of at least one steady-state membrane potential `V^*` with `I_∞(V^*) = 0`. -/
theorem exists_I_inf_eq_zero (hw_cont : Continuous m.w_inf) (ha_cont : ∀ j, Continuous (m.a_inf j))
    (hinst_cont : ∀ i, Continuous (ch i).instFactor) : ∃ Vstar : ℝ, m.I_inf Vstar = 0 := by
  have hcont : Continuous m.U_func := by
    have hU : m.U_func = fun V ↦ m.g_L * (V - m.V_L) + m.g_M * m.w_inf V * (V - m.V_K) -
        ∑ i : κ, (ch i).g * ((ch i).V_rev - V) * (ch i).instFactor V *
          ∏ j ∈ (ch i).gates, m.a_inf j V ^ (ch i).power j :=
      funext fun V ↦ by rw [U_func_def, I_ion_inf_def, hion, ionicCurrentOfChannels_def]
    rw [hU]; fun_prop
  obtain ⟨V₁, hV₁⟩ := Filter.eventually_atBot.mp
    (Filter.tendsto_atBot.mp (m.tendsto_U_func_atBot ch hion hgL hgM hg hw ha hinst) m.I_app)
  obtain ⟨V₂, hV₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp (m.tendsto_U_func_atTop ch hion hgL hgM hg hw ha hinst) m.I_app)
  obtain ⟨Vstar, _, hU⟩ := intermediate_value_Icc (min_le_max : min V₁ V₂ ≤ max V₁ V₂)
    hcont.continuousOn ⟨hV₁ _ (min_le_left _ _), hV₂ _ (le_max_right _ _)⟩
  exact ⟨Vstar, (m.I_inf_eq_zero_iff_U_func_eq Vstar).mpr hU⟩

/-- Existence of an equilibrium `(V^*, w_∞(V^*), a_∞(V^*))` for any bounded continuous
channel-based conductance model with `g_L > 0` and non-negative conductances. -/
theorem exists_equilibrium (hw_cont : Continuous m.w_inf) (ha_cont : ∀ j, Continuous (m.a_inf j))
    (hinst_cont : ∀ i, Continuous (ch i).instFactor) :
    ∃ Vstar : ℝ, m.vectorField (m.equilibriumState Vstar) = 0 := by
  obtain ⟨Vstar, hI⟩ :=
    m.exists_I_inf_eq_zero ch hion hgL hgM hg hw ha hinst hw_cont ha_cont hinst_cont
  refine ⟨Vstar, ?_⟩
  rw [vectorField_equilibriumState, mkState_eq_zero_iff]
  exact ⟨hI, rfl, fun _ ↦ rfl⟩

end GlobalBounds

/-- Equilibrium existence under the positive-conductance, dynamic-gate standing assumptions
(`instFactor = 1`, `g_L > 0`, `g_M > 0`, `g_i > 0`). -/
theorem exists_equilibrium_positive_conductances (m : ConductanceModel ι) (ch : κ → IonicChannel ι)
    (hion : m.I_ion = ionicCurrentOfChannels ch) (hgL : 0 < m.g_L) (hgM : 0 < m.g_M)
    (hg : ∀ i, 0 < (ch i).g) (hinst : ∀ i, (ch i).instFactor = fun _ ↦ 1)
    (hw : ∀ V, 0 ≤ m.w_inf V ∧ m.w_inf V ≤ 1) (ha : ∀ j V, 0 ≤ m.a_inf j V ∧ m.a_inf j V ≤ 1)
    (hw_cont : Continuous m.w_inf) (ha_cont : ∀ j, Continuous (m.a_inf j)) :
    ∃ Vstar : ℝ, m.vectorField (m.equilibriumState Vstar) = 0 :=
  m.exists_equilibrium ch hion hgL hgM.le (fun i ↦ (hg i).le) hw ha
    (fun i V ↦ by rw [hinst i]; exact ⟨zero_le_one, le_rfl⟩)
    hw_cont ha_cont (fun i ↦ by rw [hinst i]; exact continuous_const)

end ChannelEquilibria

/-! ### Parameter Invariance of Steady-State Curves and Algebraic Coefficients -/

@[simp] lemma withGM_equilibriumState (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGM g).equilibriumState V = m.equilibriumState V := by simp [equilibriumState_def]
@[simp] lemma withGL_equilibriumState (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGL g).equilibriumState V = m.equilibriumState V := by simp [equilibriumState_def]
@[simp] lemma withCM_equilibriumState (m : ConductanceModel ι) (c V : ℝ) :
    (m.withCM c).equilibriumState V = m.equilibriumState V := by simp [equilibriumState_def]
@[simp] lemma withGM_I_ion_inf (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGM g).I_ion_inf V = m.I_ion_inf V := by simp [I_ion_inf_def]
@[simp] lemma withGL_I_ion_inf (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGL g).I_ion_inf V = m.I_ion_inf V := by simp [I_ion_inf_def]
@[simp] lemma withCM_I_ion_inf (m : ConductanceModel ι) (c V : ℝ) :
    (m.withCM c).I_ion_inf V = m.I_ion_inf V := by simp [I_ion_inf_def]
@[simp] lemma withCM_U_func (m : ConductanceModel ι) (c V : ℝ) :
    (m.withCM c).U_func V = m.U_func V := by simp [U_func_def]

@[simp] lemma X1_withAppCurrent (m : ConductanceModel ι) (I V : ℝ) :
    (m.withAppCurrent I).X1 V = m.X1 V := by simp [X1_def]
@[simp] lemma X2_withAppCurrent (m : ConductanceModel ι) (I V : ℝ) :
    (m.withAppCurrent I).X2 V = m.X2 V := by
  simp [X2_def, show (m.withAppCurrent I).I_ion_inf = m.I_ion_inf from funext (by simp)]
@[simp] lemma Y1_withAppCurrent (m : ConductanceModel ι) (I V : ℝ) :
    (m.withAppCurrent I).Y1 V = m.Y1 V := by simp [Y1_def]
@[simp] lemma Y2_withAppCurrent [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (I V : ℝ) :
    (m.withAppCurrent I).Y2 V = m.Y2 V := by simp [Y2_def]
@[simp] lemma Z1_withAppCurrent (m : ConductanceModel ι) (I V : ℝ) :
    (m.withAppCurrent I).Z1 V = m.Z1 V := by simp [Z1_def]
@[simp] lemma Z2_withAppCurrent (m : ConductanceModel ι) (I V : ℝ) :
    (m.withAppCurrent I).Z2 V = m.Z2 V := by
  simp [Z2_def, show (m.withAppCurrent I).I_ion_inf = m.I_ion_inf from funext (by simp)]

@[simp] lemma X1_withGM (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGM g).X1 V = m.X1 V := by simp [X1_def]
@[simp] lemma X2_withGM (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGM g).X2 V = m.X2 V := by
  simp [X2_def, show (m.withGM g).I_ion_inf = m.I_ion_inf from funext (by simp)]
@[simp] lemma Y1_withGM (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGM g).Y1 V = m.Y1 V := by simp [Y1_def]
@[simp] lemma Y2_withGM [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGM g).Y2 V = m.Y2 V := by simp [Y2_def]
@[simp] lemma Z1_withGM (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGM g).Z1 V = m.Z1 V := by simp [Z1_def]
@[simp] lemma Z2_withGM (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGM g).Z2 V = m.Z2 V := by
  simp [Z2_def, show (m.withGM g).I_ion_inf = m.I_ion_inf from funext (by simp)]

@[simp] lemma X1_withGL (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGL g).X1 V = m.X1 V := by simp [X1_def]
@[simp] lemma X2_withGL (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGL g).X2 V = m.X2 V := by
  simp [X2_def, show (m.withGL g).I_ion_inf = m.I_ion_inf from funext (by simp)]
@[simp] lemma Y1_withGL (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGL g).Y1 V = m.Y1 V := by simp [Y1_def]
@[simp] lemma Y2_withGL [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGL g).Y2 V = m.Y2 V := by simp [Y2_def]
@[simp] lemma Z1_withGL (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGL g).Z1 V = m.Z1 V := by simp [Z1_def]
@[simp] lemma Z2_withGL (m : ConductanceModel ι) (g V : ℝ) :
    (m.withGL g).Z2 V = m.Z2 V := by
  simp [Z2_def, show (m.withGL g).I_ion_inf = m.I_ion_inf from funext (by simp)]

@[simp] lemma X1_withCM (m : ConductanceModel ι) (c V : ℝ) :
    (m.withCM c).X1 V = m.X1 V := by simp [X1_def]
@[simp] lemma X2_withCM (m : ConductanceModel ι) (c V : ℝ) :
    (m.withCM c).X2 V = m.X2 V := by
  simp [X2_def, show (m.withCM c).I_ion_inf = m.I_ion_inf from funext (by simp)]
@[simp] lemma Z1_withCM (m : ConductanceModel ι) (c V : ℝ) :
    (m.withCM c).Z1 V = m.Z1 V := by simp [Z1_def]
@[simp] lemma Z2_withCM (m : ConductanceModel ι) (c V : ℝ) :
    (m.withCM c).Z2 V = m.Z2 V := by
  simp [Z2_def, show (m.withCM c).I_ion_inf = m.I_ion_inf from funext (by simp)]

/-! ### Section 4: Derivatives and Linear Parameterizations (`X_1`–`Z_2`) -/

/-- First derivative formula `I_∞'(V^*) = -g_M X_1(V^*) + X_2(V^*) - g_L`. -/
theorem deriv_I_inf_eq_param1 (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : DifferentiableAt ℝ m.w_inf Vstar) (hion : DifferentiableAt ℝ m.I_ion_inf Vstar) :
    deriv m.I_inf Vstar = -m.g_M * m.X1 Vstar + m.X2 Vstar - m.g_L := by
  have h1 : HasDerivAt (fun V ↦ m.g_L * (V - m.V_L)) (m.g_L * 1) Vstar :=
    ((hasDerivAt_id Vstar).sub_const m.V_L).const_mul m.g_L
  have h2 : HasDerivAt (fun V ↦ m.g_M * m.w_inf V * (V - m.V_K))
      ((m.g_M * deriv m.w_inf Vstar) * (Vstar - m.V_K) + (m.g_M * m.w_inf Vstar) * 1) Vstar :=
    (hw.hasDerivAt.const_mul m.g_M).mul ((hasDerivAt_id Vstar).sub_const m.V_K)
  have hfull : HasDerivAt m.I_inf (0 - m.g_L * 1 - ((m.g_M * deriv m.w_inf Vstar) *
      (Vstar - m.V_K) + (m.g_M * m.w_inf Vstar) * 1) + deriv m.I_ion_inf Vstar) Vstar := by
    convert (((hasDerivAt_const Vstar m.I_app).sub h1).sub h2).add hion.hasDerivAt using 1
    funext V; simp [I_inf_def]
  rw [hfull.deriv, X1_def, X2_def]; ring

/-- Equivalence of `I_∞'(V^*) = 0` with `-g_M X_1(V^*) + X_2(V^*) = g_L`. -/
theorem btConA1_iff_param1 (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : DifferentiableAt ℝ m.w_inf Vstar) (hion : DifferentiableAt ℝ m.I_ion_inf Vstar) :
    m.btConA1 Vstar ↔ -m.g_M * m.X1 Vstar + m.X2 Vstar = m.g_L := by
  rw [btConA1_iff, m.deriv_I_inf_eq_param1 hw hion, sub_eq_zero]

/-- Second derivative formula `I_∞''(V^*) = -g_M Z_1(V^*) + Z_2(V^*)`. -/
theorem deriv2_I_inf_eq_param3 (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : ContDiffAt ℝ 2 m.w_inf Vstar) (hion : ContDiffAt ℝ 2 m.I_ion_inf Vstar) :
    deriv (deriv m.I_inf) Vstar = -m.g_M * m.Z1 Vstar + m.Z2 Vstar := by
  have hev : deriv m.I_inf =ᶠ[nhds Vstar]
      fun V ↦ -m.g_M * (m.w_inf V + deriv m.w_inf V * (V - m.V_K)) +
        deriv m.I_ion_inf V - m.g_L := by
    filter_upwards [hw.eventually (by norm_num), hion.eventually (by norm_num)] with V hVw hVi
    rw [m.deriv_I_inf_eq_param1 (hVw.differentiableAt (by norm_num))
      (hVi.differentiableAt (by norm_num)), X1_def, X2_def]
  rw [hev.deriv_eq]
  have hw1 := hw.differentiableAt (by norm_num)
  have hdw1 := (hw.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdion1 := (hion.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hprod : HasDerivAt (fun V ↦ deriv m.w_inf V * (V - m.V_K))
      (deriv (deriv m.w_inf) Vstar * (Vstar - m.V_K) + deriv m.w_inf Vstar * 1) Vstar :=
    hdw1.hasDerivAt.mul ((hasDerivAt_id Vstar).sub_const m.V_K)
  have hfull : HasDerivAt (fun V ↦ -m.g_M * (m.w_inf V + deriv m.w_inf V * (V - m.V_K)) +
        deriv m.I_ion_inf V - m.g_L)
      (-m.g_M * (deriv m.w_inf Vstar + (deriv (deriv m.w_inf) Vstar * (Vstar - m.V_K) +
        deriv m.w_inf Vstar * 1)) + deriv (deriv m.I_ion_inf) Vstar) Vstar := by
    convert (((hw1.hasDerivAt.add hprod).const_mul (-m.g_M)).add hdion1.hasDerivAt).sub_const
      m.g_L using 1
  rw [hfull.deriv, Z1_def, Z2_def]; ring

/-- Equivalence of `I_∞''(V^*) = 0` with `-g_M Z_1(V^*) + Z_2(V^*) = 0`. -/
theorem deriv2_I_inf_eq_zero_iff_param3 (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : ContDiffAt ℝ 2 m.w_inf Vstar) (hion : ContDiffAt ℝ 2 m.I_ion_inf Vstar) :
    deriv (deriv m.I_inf) Vstar = 0 ↔ -m.g_M * m.Z1 Vstar + m.Z2 Vstar = 0 := by
  rw [m.deriv2_I_inf_eq_param3 hw hion]

private lemma hasFDerivAt_f1 [Finite ι] (m : ConductanceModel ι) {x : State ι}
    (hI : DifferentiableAt ℝ (fun y : State ι ↦ m.I_ion (stateV y) (stateA y)) x) :
    HasFDerivAt m.f1 (-(m.g_L • ContinuousLinearMap.proj (R := ℝ) vIdx) -
      ((m.g_M * stateW x) • ContinuousLinearMap.proj (R := ℝ) vIdx +
        (stateV x - m.V_K) • (m.g_M • ContinuousLinearMap.proj (R := ℝ) wIdx)) +
      fderiv ℝ (fun y : State ι ↦ m.I_ion (stateV y) (stateA y)) x) x := by
  have : Fintype ι := Fintype.ofFinite ι
  let pV : State ι →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) vIdx
  let pW : State ι →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) wIdx
  have hpV : HasFDerivAt stateV pV x := by
    rw [show stateV = ⇑pV from funext fun y ↦ stateV_def y]; exact pV.hasFDerivAt
  have hpW : HasFDerivAt stateW pW x := by
    rw [show stateW = ⇑pW from funext fun y ↦ stateW_def y]; exact pW.hasFDerivAt
  convert (((hasFDerivAt_const m.I_app x).sub ((hpV.sub_const m.V_L).const_mul m.g_L)).sub
    ((hpW.const_mul m.g_M).mul (hpV.sub_const m.V_K))).add hI.hasFDerivAt using 1
  · funext y; simp [f1_def]
  · simp [pV, pW]

/-- Exact partial derivative `∂f_1 / ∂w` at `E^*`. -/
theorem partialDeriv_f1_wIdx [Finite ι] [DecidableEq ι] (m : ConductanceModel ι) {Vstar : ℝ}
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    partialDeriv m.f1 wIdx (m.equilibriumState Vstar) = -m.g_M * (Vstar - m.V_K) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [partialDeriv_def, (m.hasFDerivAt_f1 hI).fderiv]
  have hIw : fderiv ℝ (fun y : State ι ↦ m.I_ion (stateV y) (stateA y))
      (m.equilibriumState Vstar) (Pi.single wIdx 1) = 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ m.equilibriumState Vstar + t • Pi.single wIdx (1 : ℝ))
        (Pi.single wIdx 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single (wIdx : StateIdx ι) 1)).const_add (m.equilibriumState Vstar)
    have hI' : HasFDerivAt (fun y : State ι ↦ m.I_ion (stateV y) (stateA y))
        (fderiv ℝ (fun y : State ι ↦ m.I_ion (stateV y) (stateA y)) (m.equilibriumState Vstar))
        (m.equilibriumState Vstar + (0 : ℝ) • Pi.single wIdx 1) := by simpa using hI.hasFDerivAt
    have hcomp := hI'.comp_hasDerivAt 0 hline
    have hconst : ((fun y : State ι ↦ m.I_ion (stateV y) (stateA y)) ∘
        fun t : ℝ ↦ m.equilibriumState Vstar + t • Pi.single wIdx (1 : ℝ)) =
        fun _ : ℝ ↦ m.I_ion Vstar (fun j ↦ m.a_inf j Vstar) := funext fun t ↦ by
      have hV : stateV (m.equilibriumState Vstar + t • Pi.single wIdx (1 : ℝ)) = Vstar := by
        simp [stateV_def, equilibriumState_def]
      have hA : stateA (m.equilibriumState Vstar + t • Pi.single wIdx (1 : ℝ)) =
          fun j ↦ m.a_inf j Vstar := funext fun j ↦ by simp [stateA_def, equilibriumState_def]
      simp [hV, hA]
    rw [hconst] at hcomp; exact hcomp.unique (hasDerivAt_const 0 _)
  simp [hIw]; ring

/-- Exact partial derivative `∂f_1 / ∂a_j` at `E^*`. -/
theorem partialDeriv_f1_aIdx [Finite ι] [DecidableEq ι] (m : ConductanceModel ι) {Vstar : ℝ}
    (j : ι) (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar) =
      partialDeriv (fun x : State ι ↦ m.I_ion (stateV x) (stateA x)) (aIdx j)
        (m.equilibriumState Vstar) := by
  rw [partialDeriv_def, partialDeriv_def, (m.hasFDerivAt_f1 hI).fderiv]; simp

private lemma partialDeriv_gate_vIdx [Finite ι] [DecidableEq ι] {C : ℝ} {τ g : ℝ → ℝ}
    {k : StateIdx ι} {x : State ι} (hk : k ≠ vIdx) (hx : x k = g (stateV x))
    (hg : DifferentiableAt ℝ g (stateV x)) (hτ : DifferentiableAt ℝ τ (stateV x))
    (hτ0 : τ (stateV x) ≠ 0) :
    partialDeriv (fun y : State ι ↦ C / τ (stateV y) * (g (stateV y) - y k)) vIdx x =
      C / τ (stateV x) * deriv g (stateV x) := by
  have : Fintype ι := Fintype.ofFinite ι
  let pV : State ι →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) vIdx
  let pK : State ι →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  have hpV : HasFDerivAt stateV pV x := by
    rw [show stateV = ⇑pV from funext fun y ↦ stateV_def y]; exact pV.hasFDerivAt
  have hmul : HasFDerivAt (fun y : State ι ↦ C / τ (stateV y) * (g (stateV y) - y k))
      ((C / τ (stateV x)) • (deriv g (stateV x) • pV - pK) +
        (g (stateV x) - x k) • (deriv (fun V ↦ C / τ V) (stateV x) • pV)) x :=
    (((differentiableAt_const C).div hτ hτ0).hasDerivAt.comp_hasFDerivAt x hpV).mul
      ((hg.hasDerivAt.comp_hasFDerivAt x hpV).sub (pK.hasFDerivAt (x := x)))
  rw [partialDeriv_def, hmul.fderiv]; simp [pV, pK, hx, Pi.single_eq_of_ne hk]

/-- Exact partial derivative `∂f_2 / ∂V = (C_M / r(V^*)) w_∞'(V^*)` at `E^*`. -/
theorem partialDeriv_f2_vIdx [Finite ι] [DecidableEq ι] (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : DifferentiableAt ℝ m.w_inf Vstar) (hr : DifferentiableAt ℝ m.r Vstar)
    (hr0 : m.r Vstar ≠ 0) :
    partialDeriv m.f2 vIdx (m.equilibriumState Vstar) =
      m.C_M / m.r Vstar * deriv m.w_inf Vstar := by
  rw [show m.f2 = fun y : State ι ↦ m.C_M / m.r (stateV y) * (m.w_inf (stateV y) - y wIdx) from
    funext fun y ↦ by rw [f2_def, stateW_def]]
  simpa using partialDeriv_gate_vIdx (x := m.equilibriumState Vstar) (k := wIdx) wIdx_ne_vIdx
    (by simp [equilibriumState_def]) (by simpa using hw) (by simpa using hr) (by simpa using hr0)

/-- Exact partial derivative `∂f_{3,j} / ∂V = (C_M / τ_j(V^*)) a_{j,∞}'(V^*)` at `E^*`. -/
theorem partialDeriv_f3_vIdx [Finite ι] [DecidableEq ι] (m : ConductanceModel ι) {Vstar : ℝ}
    (j : ι) (ha : DifferentiableAt ℝ (m.a_inf j) Vstar)
    (htau : DifferentiableAt ℝ (m.tau j) Vstar) (htau0 : m.tau j Vstar ≠ 0) :
    partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar) =
      m.C_M / m.tau j Vstar * deriv (m.a_inf j) Vstar := by
  rw [show m.f3 j = fun y : State ι ↦
      m.C_M / m.tau j (stateV y) * (m.a_inf j (stateV y) - y (aIdx j)) from
    funext fun y ↦ by rw [f3_def, stateA_def]]
  simpa using partialDeriv_gate_vIdx (x := m.equilibriumState Vstar) (k := aIdx j) (aIdx_ne_vIdx j)
    (by simp [equilibriumState_def]) (by simpa using ha) (by simpa using htau)
    (by simpa using htau0)

/-- Equivalence of the second Bogdanov–Takens condition with `-g_M Y_1(V^*) + Y_2(V^*) = -1`. -/
theorem btConA2_iff_param2 [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) {Vstar : ℝ}
    (hC : m.C_M ≠ 0) (hr0 : m.r Vstar ≠ 0) (htau0 : ∀ j, m.tau j Vstar ≠ 0)
    (hw : DifferentiableAt ℝ m.w_inf Vstar) (hr : DifferentiableAt ℝ m.r Vstar)
    (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
    (htau : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar)
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    m.btConA2 Vstar ↔ -m.g_M * m.Y1 Vstar + m.Y2 Vstar = -1 := by
  rw [btConA2_def, m.partialDeriv_f1_wIdx hI, m.partialDeriv_f2_vIdx hw hr hr0]
  have h1 : m.r Vstar ^ 2 / m.C_M ^ 2 * (-m.g_M * (Vstar - m.V_K)) *
      (m.C_M / m.r Vstar * deriv m.w_inf Vstar) = -m.g_M * m.Y1 Vstar := by
    rw [Y1_def]; field_simp [hC, hr0]
  have h2 : (1 / m.C_M ^ 2) * ∑ j : ι, partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar) *
      m.tau j Vstar ^ 2 * partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar) = m.Y2 Vstar := by
    rw [Y2_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [m.partialDeriv_f1_aIdx j hI, m.partialDeriv_f3_vIdx j (ha j) (htau j) (htau0 j)]
    have htj := htau0 j; field_simp [hC, htj]
  rw [h1, h2]; constructor <;> intro h <;> linarith

/-! ### Section 4: Existence and Uniqueness of BT, Cusp, and BTC Parameters -/

private lemma existsUnique_linear_pair {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (hcompat : (c₁ - b₁) * a₂ + a₁ * (b₂ - c₂) = 0) (hne : a₁ ≠ 0 ∨ a₂ ≠ 0) :
    ∃ g : ℝ, (-g * a₁ + b₁ = c₁ ∧ -g * a₂ + b₂ = c₂) ∧
      (a₁ ≠ 0 → g = (b₁ - c₁) / a₁) ∧ (a₂ ≠ 0 → g = (b₂ - c₂) / a₂) ∧
      ∀ g' : ℝ, -g' * a₁ + b₁ = c₁ → -g' * a₂ + b₂ = c₂ → g' = g := by
  rcases hne with ha₁ | ha₂
  · refine ⟨(b₁ - c₁) / a₁, ⟨by field_simp [ha₁]; ring, by
        have : ((b₁ - c₁) / a₁) * a₂ = b₂ - c₂ := by
          rw [div_mul_eq_mul_div, div_eq_iff ha₁]; linarith
        linarith⟩, fun _ ↦ rfl, fun ha₂ ↦ by
          rw [eq_div_iff ha₂, div_mul_eq_mul_div, div_eq_iff ha₁]; linarith,
      fun g' h1 _ ↦ by rw [eq_div_iff ha₁]; linarith⟩
  · refine ⟨(b₂ - c₂) / a₂, ⟨by
        have : ((b₂ - c₂) / a₂) * a₁ = b₁ - c₁ := by
          rw [div_mul_eq_mul_div, div_eq_iff ha₂]; linarith
        linarith, by field_simp [ha₂]; ring⟩,
      fun ha₁ ↦ by rw [eq_div_iff ha₁, div_mul_eq_mul_div, div_eq_iff ha₂]; linarith, fun _ ↦ rfl,
      fun g' _ h2 ↦ by rw [eq_div_iff ha₂]; linarith⟩

private lemma btConA1_param_iff (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : DifferentiableAt ℝ m.w_inf Vstar) (hion : DifferentiableAt ℝ m.I_ion_inf Vstar)
    (gM Iapp : ℝ) :
    ((m.withGM gM).withAppCurrent Iapp).btConA1 Vstar ↔ -gM * m.X1 Vstar + m.X2 Vstar = m.g_L := by
  have hi : ((m.withGM gM).withAppCurrent Iapp).I_ion_inf = m.I_ion_inf := funext fun _ ↦ by simp
  simpa using ((m.withGM gM).withAppCurrent Iapp).btConA1_iff_param1 (by simpa using hw)
    (by simpa [hi] using hion)

private lemma deriv2_param_iff (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : ContDiffAt ℝ 2 m.w_inf Vstar) (hion : ContDiffAt ℝ 2 m.I_ion_inf Vstar) (gM Iapp : ℝ) :
    deriv (deriv ((m.withGM gM).withAppCurrent Iapp).I_inf) Vstar = 0 ↔
      -gM * m.Z1 Vstar + m.Z2 Vstar = 0 := by
  have hi : ((m.withGM gM).withAppCurrent Iapp).I_ion_inf = m.I_ion_inf := funext fun _ ↦ by simp
  simpa using ((m.withGM gM).withAppCurrent Iapp).deriv2_I_inf_eq_zero_iff_param3
    (by simpa using hw) (by simpa [hi] using hion)

/-- Existence and uniqueness of cusp bifurcation parameters `(g_M^*, I_{app}^*)` for a voltage
`V^*` satisfying `(g_L - X_2(V^*)) Z_1(V^*) + X_1(V^*) Z_2(V^*) = 0`. -/
theorem exists_cusp_params (m : ConductanceModel ι) (Vstar : ℝ)
    (hw : ContDiffAt ℝ 2 m.w_inf Vstar) (hion : ContDiffAt ℝ 2 m.I_ion_inf Vstar)
    (hcompat : (m.g_L - m.X2 Vstar) * m.Z1 Vstar + m.X1 Vstar * m.Z2 Vstar = 0)
    (hne : m.X1 Vstar ≠ 0 ∨ m.Z1 Vstar ≠ 0) :
    ∃ gMstar Iappstar : ℝ, let m' := (m.withGM gMstar).withAppCurrent Iappstar
      Iappstar = (m.withGM gMstar).U_func Vstar ∧
      -gMstar * m.X1 Vstar + m.X2 Vstar = m.g_L ∧ -gMstar * m.Z1 Vstar + m.Z2 Vstar = 0 ∧
      m'.I_inf Vstar = 0 ∧ m'.btConA1 Vstar ∧ deriv (deriv m'.I_inf) Vstar = 0 ∧
      (m.X1 Vstar ≠ 0 → gMstar = (m.X2 Vstar - m.g_L) / m.X1 Vstar) ∧
      (m.Z1 Vstar ≠ 0 → gMstar = m.Z2 Vstar / m.Z1 Vstar) ∧
      ∀ gM Iapp : ℝ, let m'' := (m.withGM gM).withAppCurrent Iapp
        m''.I_inf Vstar = 0 → m''.btConA1 Vstar → deriv (deriv m''.I_inf) Vstar = 0 →
          gM = gMstar ∧ Iapp = Iappstar := by
  obtain ⟨gMstar, ⟨hlin1, hlin2⟩, hfrac1, hfrac2, huniq⟩ := existsUnique_linear_pair
    (by linarith : (m.g_L - m.X2 Vstar) * m.Z1 Vstar + m.X1 Vstar * (m.Z2 Vstar - 0) = 0) hne
  have hw1 := hw.differentiableAt (by norm_num); have hi1 := hion.differentiableAt (by norm_num)
  refine ⟨gMstar, (m.withGM gMstar).U_func Vstar, rfl, hlin1, hlin2,
    withAppCurrent_U_func_I_inf _ _,
    (btConA1_param_iff m hw1 hi1 _ _).mpr hlin1, (deriv2_param_iff m hw hion _ _).mpr hlin2,
    hfrac1, by simpa using hfrac2, fun gM Iapp hIinf h1 h2 ↦ ?_⟩
  have hgM : gM = gMstar := huniq gM ((btConA1_param_iff m hw1 hi1 _ _).mp h1)
    ((deriv2_param_iff m hw hion _ _).mp h2)
  subst gM; exact ⟨rfl, by rwa [withAppCurrent_I_inf, sub_eq_zero] at hIinf⟩

/-- Zero-leak (`g_L = 0`) specialization of cusp parameter existence. -/
theorem exists_cusp_params_zero_gL (m : ConductanceModel ι) (Vstar : ℝ)
    (hgL : m.g_L = 0) (hw : ContDiffAt ℝ 2 m.w_inf Vstar) (hion : ContDiffAt ℝ 2 m.I_ion_inf Vstar)
    (hcompat : -m.X2 Vstar * m.Z1 Vstar + m.X1 Vstar * m.Z2 Vstar = 0)
    (hne : m.X1 Vstar ≠ 0 ∨ m.Z1 Vstar ≠ 0) :
    ∃ gMstar Iappstar : ℝ, let m' := (m.withGM gMstar).withAppCurrent Iappstar
      Iappstar = (m.withGM gMstar).U_func Vstar ∧
      -gMstar * m.X1 Vstar + m.X2 Vstar = 0 ∧ -gMstar * m.Z1 Vstar + m.Z2 Vstar = 0 ∧
      m'.I_inf Vstar = 0 ∧ m'.btConA1 Vstar ∧ deriv (deriv m'.I_inf) Vstar = 0 ∧
      (m.X1 Vstar ≠ 0 → gMstar = m.X2 Vstar / m.X1 Vstar) ∧
      (m.Z1 Vstar ≠ 0 → gMstar = m.Z2 Vstar / m.Z1 Vstar) ∧
      ∀ gM Iapp : ℝ, let m'' := (m.withGM gM).withAppCurrent Iapp
        m''.I_inf Vstar = 0 → m''.btConA1 Vstar → deriv (deriv m''.I_inf) Vstar = 0 →
          gM = gMstar ∧ Iapp = Iappstar := by
  simpa [hgL] using m.exists_cusp_params Vstar hw hion (by rw [hgL]; linarith) hne

section BTBTCParams

variable [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (Vstar : ℝ)

/-- Membrane capacitance `C_M^*` solving the second Bogdanov–Takens condition at `(V^*, g_M)`. -/
noncomputable def btCapacitance (gM : ℝ) : ℝ :=
  gM * m.r Vstar * (Vstar - m.V_K) * deriv m.w_inf Vstar -
    ∑ j : ι, partialDeriv (fun x : State ι ↦ m.I_ion (stateV x) (stateA x)) (aIdx j)
      (m.equilibriumState Vstar) * m.tau j Vstar * deriv (m.a_inf j) Vstar

lemma btCapacitance_def (gM : ℝ) :
    m.btCapacitance Vstar gM = gM * m.r Vstar * (Vstar - m.V_K) * deriv m.w_inf Vstar -
      ∑ j : ι, partialDeriv (fun x : State ι ↦ m.I_ion (stateV x) (stateA x)) (aIdx j)
        (m.equilibriumState Vstar) * m.tau j Vstar * deriv (m.a_inf j) Vstar := by rfl

variable (hr0 : m.r Vstar ≠ 0) (htau0 : ∀ j, m.tau j Vstar ≠ 0)
  (hr : DifferentiableAt ℝ m.r Vstar) (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
  (htau : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar)
  (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
    (m.equilibriumState Vstar))
include hr0 htau0 hr ha htau hI

private lemma btConA2_param_iff (hC : m.C_M ≠ 0) (hw : DifferentiableAt ℝ m.w_inf Vstar)
    (gM Iapp : ℝ) :
    ((m.withGM gM).withAppCurrent Iapp).btConA2 Vstar ↔ -gM * m.Y1 Vstar + m.Y2 Vstar = -1 := by
  simpa using ((m.withGM gM).withAppCurrent Iapp).btConA2_iff_param2 (by simpa using hC)
    (by simpa using hr0) (by simpa using htau0) (by simpa using hw) (by simpa using hr)
    (by simpa using ha) (by simpa using htau) (by simpa using hI)

/-- Existence and uniqueness of Bogdanov–Takens bifurcation parameters `(g_M^*, I_{app}^*)` for a
voltage `V^*` satisfying `(g_L - X_2(V^*)) Y_1(V^*) + X_1(V^*) (Y_2(V^*) + 1) = 0`. -/
theorem exists_bt_params (hC : m.C_M ≠ 0) (hw : DifferentiableAt ℝ m.w_inf Vstar)
    (hion : DifferentiableAt ℝ m.I_ion_inf Vstar)
    (hcompat : (m.g_L - m.X2 Vstar) * m.Y1 Vstar + m.X1 Vstar * (m.Y2 Vstar + 1) = 0)
    (hne : m.X1 Vstar ≠ 0 ∨ m.Y1 Vstar ≠ 0) :
    ∃ gMstar Iappstar : ℝ, let m' := (m.withGM gMstar).withAppCurrent Iappstar
      Iappstar = (m.withGM gMstar).U_func Vstar ∧
      -gMstar * m.X1 Vstar + m.X2 Vstar = m.g_L ∧ -gMstar * m.Y1 Vstar + m.Y2 Vstar = -1 ∧
      m'.I_inf Vstar = 0 ∧ m'.btConA1 Vstar ∧ m'.btConA2 Vstar ∧
      (m.X1 Vstar ≠ 0 → gMstar = (m.X2 Vstar - m.g_L) / m.X1 Vstar) ∧
      (m.Y1 Vstar ≠ 0 → gMstar = (m.Y2 Vstar + 1) / m.Y1 Vstar) ∧
      ∀ gM Iapp : ℝ, let m'' := (m.withGM gM).withAppCurrent Iapp
        m''.I_inf Vstar = 0 → m''.btConA1 Vstar → m''.btConA2 Vstar →
          gM = gMstar ∧ Iapp = Iappstar := by
  obtain ⟨gMstar, ⟨hlin1, hlin2⟩, hfrac1, hfrac2, huniq⟩ := existsUnique_linear_pair
    (by linarith : (m.g_L - m.X2 Vstar) * m.Y1 Vstar + m.X1 Vstar * (m.Y2 Vstar - (-1)) = 0) hne
  refine ⟨gMstar, (m.withGM gMstar).U_func Vstar, rfl, hlin1, hlin2,
    withAppCurrent_U_func_I_inf _ _,
    (btConA1_param_iff m hw hion _ _).mpr hlin1,
    (btConA2_param_iff m Vstar hr0 htau0 hr ha htau hI hC hw _ _).mpr hlin2,
    hfrac1, by simpa [sub_neg_eq_add] using hfrac2, fun gM Iapp hIinf h1 h2 ↦ ?_⟩
  have hgM : gM = gMstar := huniq gM ((btConA1_param_iff m hw hion _ _).mp h1)
    ((btConA2_param_iff m Vstar hr0 htau0 hr ha htau hI hC hw _ _).mp h2)
  subst gM; exact ⟨rfl, by rwa [withAppCurrent_I_inf, sub_eq_zero] at hIinf⟩

/-- Zero-leak (`g_L = 0`) specialization of Bogdanov–Takens parameter existence. -/
theorem exists_bt_params_zero_gL (hgL : m.g_L = 0) (hC : m.C_M ≠ 0)
    (hw : DifferentiableAt ℝ m.w_inf Vstar) (hion : DifferentiableAt ℝ m.I_ion_inf Vstar)
    (hcompat : -m.X2 Vstar * m.Y1 Vstar + m.X1 Vstar * (m.Y2 Vstar + 1) = 0)
    (hne : m.X1 Vstar ≠ 0 ∨ m.Y1 Vstar ≠ 0) :
    ∃ gMstar Iappstar : ℝ, let m' := (m.withGM gMstar).withAppCurrent Iappstar
      Iappstar = (m.withGM gMstar).U_func Vstar ∧
      -gMstar * m.X1 Vstar + m.X2 Vstar = 0 ∧ -gMstar * m.Y1 Vstar + m.Y2 Vstar = -1 ∧
      m'.I_inf Vstar = 0 ∧ m'.btConA1 Vstar ∧ m'.btConA2 Vstar ∧
      (m.X1 Vstar ≠ 0 → gMstar = m.X2 Vstar / m.X1 Vstar) ∧
      (m.Y1 Vstar ≠ 0 → gMstar = (m.Y2 Vstar + 1) / m.Y1 Vstar) ∧
      ∀ gM Iapp : ℝ, let m'' := (m.withGM gM).withAppCurrent Iapp
        m''.I_inf Vstar = 0 → m''.btConA1 Vstar → m''.btConA2 Vstar →
          gM = gMstar ∧ Iapp = Iappstar := by
  simpa [hgL] using m.exists_bt_params Vstar hr0 htau0 hr ha htau hI hC hw hion
    (by rw [hgL]; linarith) hne

/-- Existence and uniqueness of Bogdanov–Takens–Cusp parameters `(g_M^*, g_L^*, I_{app}^*)` for a
voltage `V^*` satisfying `(Y_2(V^*) + 1) Z_1(V^*) - Y_1(V^*) Z_2(V^*) = 0`. -/
theorem exists_btc_params (hC : m.C_M ≠ 0) (hw : ContDiffAt ℝ 2 m.w_inf Vstar)
    (hion : ContDiffAt ℝ 2 m.I_ion_inf Vstar)
    (hcompat : (m.Y2 Vstar + 1) * m.Z1 Vstar - m.Y1 Vstar * m.Z2 Vstar = 0)
    (hne : m.Y1 Vstar ≠ 0 ∨ m.Z1 Vstar ≠ 0) :
    ∃ gMstar gLstar Iappstar : ℝ,
      let m' := ((m.withGL gLstar).withGM gMstar).withAppCurrent Iappstar
      gLstar = m.X2 Vstar - gMstar * m.X1 Vstar ∧
      Iappstar = ((m.withGL gLstar).withGM gMstar).U_func Vstar ∧
      m'.I_inf Vstar = 0 ∧ m'.btConA1 Vstar ∧ m'.btConA2 Vstar ∧
      deriv (deriv m'.I_inf) Vstar = 0 ∧
      (m.Y1 Vstar ≠ 0 → gMstar = (m.Y2 Vstar + 1) / m.Y1 Vstar) ∧
      (m.Z1 Vstar ≠ 0 → gMstar = m.Z2 Vstar / m.Z1 Vstar) ∧
      ∀ gM gL Iapp : ℝ, let m'' := ((m.withGL gL).withGM gM).withAppCurrent Iapp
        m''.I_inf Vstar = 0 → m''.btConA1 Vstar → m''.btConA2 Vstar →
          deriv (deriv m''.I_inf) Vstar = 0 →
          gM = gMstar ∧ gL = gLstar ∧ Iapp = Iappstar := by
  obtain ⟨gMstar, ⟨hlin1, hlin2⟩, hfrac1, hfrac2, huniq⟩ := existsUnique_linear_pair
    (by linarith : (-1 - m.Y2 Vstar) * m.Z1 Vstar + m.Y1 Vstar * (m.Z2 Vstar - 0) = 0) hne
  let gLstar : ℝ := m.X2 Vstar - gMstar * m.X1 Vstar
  have hw1 := hw.differentiableAt (by norm_num)
  have hi : ∀ gL : ℝ, (m.withGL gL).I_ion_inf = m.I_ion_inf := fun _ ↦ funext fun _ ↦ by simp
  have hA1 : ∀ gL gM Iapp : ℝ, (((m.withGL gL).withGM gM).withAppCurrent Iapp).btConA1 Vstar ↔
      -gM * m.X1 Vstar + m.X2 Vstar = gL := fun gL gM Iapp ↦ by
    simpa using btConA1_param_iff (m.withGL gL) (by simpa using hw1)
      (by simpa [hi] using hion.differentiableAt (by norm_num)) gM Iapp
  have hA2 : ∀ gL gM Iapp : ℝ, (((m.withGL gL).withGM gM).withAppCurrent Iapp).btConA2 Vstar ↔
      -gM * m.Y1 Vstar + m.Y2 Vstar = -1 := fun gL gM Iapp ↦ by
    simpa using btConA2_param_iff (m.withGL gL) Vstar (by simpa using hr0) (by simpa using htau0)
      (by simpa using hr) (by simpa using ha) (by simpa using htau) (by simpa using hI)
      (by simpa using hC) (by simpa using hw1) gM Iapp
  have hD2 : ∀ gL gM Iapp : ℝ,
      deriv (deriv (((m.withGL gL).withGM gM).withAppCurrent Iapp).I_inf) Vstar = 0 ↔
        -gM * m.Z1 Vstar + m.Z2 Vstar = 0 := fun gL gM Iapp ↦ by
    simpa using deriv2_param_iff (m.withGL gL) (by simpa using hw)
      (by simpa [hi] using hion) gM Iapp
  refine ⟨gMstar, gLstar, ((m.withGL gLstar).withGM gMstar).U_func Vstar, rfl, rfl,
    withAppCurrent_U_func_I_inf _ _, (hA1 _ _ _).mpr (by dsimp only [gLstar]; ring),
    (hA2 _ _ _).mpr hlin1, (hD2 _ _ _).mpr hlin2,
    by simpa [sub_neg_eq_add] using hfrac1, by simpa using hfrac2,
    fun gM gL Iapp hIinf h1 h2 h3 ↦ ?_⟩
  have hgM : gM = gMstar := huniq gM ((hA2 _ _ _).mp h2) ((hD2 _ _ _).mp h3)
  subst gM
  have hgL : gL = gLstar := by have := (hA1 _ _ _).mp h1; dsimp only [gLstar]; linarith
  subst gL; exact ⟨rfl, rfl, by rwa [withAppCurrent_I_inf, sub_eq_zero] at hIinf⟩

/-- Alternative BTC parameterization fixing `g_L` and varying `(g_M, C_M, I_{app})`. -/
theorem exists_btc_params_vary_CM (hw : ContDiffAt ℝ 2 m.w_inf Vstar)
    (hion : ContDiffAt ℝ 2 m.I_ion_inf Vstar)
    (hcompat : (m.g_L - m.X2 Vstar) * m.Z1 Vstar + m.X1 Vstar * m.Z2 Vstar = 0)
    (hne : m.X1 Vstar ≠ 0 ∨ m.Z1 Vstar ≠ 0)
    (hCM : ∀ gM : ℝ, -gM * m.X1 Vstar + m.X2 Vstar = m.g_L →
      -gM * m.Z1 Vstar + m.Z2 Vstar = 0 → m.btCapacitance Vstar gM ≠ 0) :
    ∃ gMstar CMstar Iappstar : ℝ,
      let m' := ((m.withCM CMstar).withGM gMstar).withAppCurrent Iappstar
      CMstar ≠ 0 ∧ CMstar = m.btCapacitance Vstar gMstar ∧
      Iappstar = (m.withGM gMstar).U_func Vstar ∧
      m'.I_inf Vstar = 0 ∧ m'.btConA1 Vstar ∧ m'.btConA2 Vstar ∧
      deriv (deriv m'.I_inf) Vstar = 0 ∧
      (m.X1 Vstar ≠ 0 → gMstar = (m.X2 Vstar - m.g_L) / m.X1 Vstar) ∧
      (m.Z1 Vstar ≠ 0 → gMstar = m.Z2 Vstar / m.Z1 Vstar) ∧
      ∀ gM CM Iapp : ℝ, CM ≠ 0 → let m'' := ((m.withCM CM).withGM gM).withAppCurrent Iapp
        m''.I_inf Vstar = 0 → m''.btConA1 Vstar → m''.btConA2 Vstar →
          deriv (deriv m''.I_inf) Vstar = 0 →
          gM = gMstar ∧ CM = CMstar ∧ Iapp = Iappstar := by
  obtain ⟨gMstar, ⟨hlin1, hlin2⟩, hfrac1, hfrac2, huniq⟩ := existsUnique_linear_pair
    (by linarith : (m.g_L - m.X2 Vstar) * m.Z1 Vstar + m.X1 Vstar * (m.Z2 Vstar - 0) = 0) hne
  let CMstar : ℝ := m.btCapacitance Vstar gMstar
  have hCMstar : CMstar ≠ 0 := hCM gMstar hlin1 hlin2
  have hw1 := hw.differentiableAt (by norm_num)
  have hi : ∀ CM : ℝ, (m.withCM CM).I_ion_inf = m.I_ion_inf := fun _ ↦ funext fun _ ↦ by simp
  have hA1 : ∀ CM gM Iapp : ℝ, (((m.withCM CM).withGM gM).withAppCurrent Iapp).btConA1 Vstar ↔
      -gM * m.X1 Vstar + m.X2 Vstar = m.g_L := fun CM gM Iapp ↦ by
    simpa using btConA1_param_iff (m.withCM CM) (by simpa using hw1)
      (by simpa [hi] using hion.differentiableAt (by norm_num)) gM Iapp
  have hD2 : ∀ CM gM Iapp : ℝ,
      deriv (deriv (((m.withCM CM).withGM gM).withAppCurrent Iapp).I_inf) Vstar = 0 ↔
        -gM * m.Z1 Vstar + m.Z2 Vstar = 0 := fun CM gM Iapp ↦ by
    simpa using deriv2_param_iff (m.withCM CM) (by simpa using hw)
      (by simpa [hi] using hion) gM Iapp
  have hA2 : ∀ CM gM Iapp : ℝ, CM ≠ 0 →
      ((((m.withCM CM).withGM gM).withAppCurrent Iapp).btConA2 Vstar ↔
        CM = m.btCapacitance Vstar gM) := fun CM gM Iapp hCM0 ↦ by
    rw [btConA2_param_iff (m.withCM CM) Vstar (by simpa using hr0) (by simpa using htau0)
      (by simpa using hr) (by simpa using ha) (by simpa using htau) (by simpa using hI)
      (by simpa using hCM0) (by simpa using hw1) gM Iapp]
    simp only [Y1_def, Y2_def, withCM_r, withCM_C_M, withCM_V_K, withCM_w_inf, withCM_I_ion,
      withCM_equilibriumState, withCM_tau, withCM_a_inf, btCapacitance_def]
    constructor <;> intro h
    · have := congrArg (· * CM) h; field_simp [hCM0] at this; linarith
    · field_simp [hCM0]; linarith
  have hU_eq : ∀ CM gM : ℝ, ((m.withCM CM).withGM gM).U_func Vstar = (m.withGM gM).U_func Vstar :=
    fun _ _ ↦ by simp [U_func_def]
  refine ⟨gMstar, CMstar, (m.withGM gMstar).U_func Vstar, hCMstar, rfl, rfl,
    by rw [withAppCurrent_I_inf, hU_eq, sub_self], (hA1 _ _ _).mpr hlin1,
    (hA2 _ _ _ hCMstar).mpr rfl, (hD2 _ _ _).mpr hlin2, hfrac1, by simpa using hfrac2,
    fun gM CM Iapp hCM0 hIinf h1 h2 h3 ↦ ?_⟩
  have hgM : gM = gMstar := huniq gM ((hA1 _ _ _).mp h1) ((hD2 _ _ _).mp h3)
  subst gM
  have hCMeq : CM = CMstar := (hA2 CM gMstar Iapp hCM0).mp h2
  subst CM; exact ⟨rfl, rfl, by rwa [withAppCurrent_I_inf, hU_eq, sub_eq_zero] at hIinf⟩

end BTBTCParams

/-! ### General Leak-Conductance Monotonicity -/

/-- Parameterization curve `g_M(V) = (X_2(V) - g_L) / X_1(V)` solving the first Bogdanov–Takens
condition `-g_M X_1(V) + X_2(V) = g_L`. -/
noncomputable def gMCurve (m : ConductanceModel ι) (V : ℝ) : ℝ :=
  (m.X2 V - m.g_L) / m.X1 V

lemma gMCurve_def (m : ConductanceModel ι) (V : ℝ) :
    m.gMCurve V = (m.X2 V - m.g_L) / m.X1 V := by rfl

/-- Positivity of `X_1(V) = w_∞(V) + w_∞'(V)(V - V_K)` for a non-inactivating M-current
(`w_∞ ≥ 0`, `w_∞' ≥ 0`, not both zero) above the potassium reversal potential `V_K`. -/
theorem X1_pos_of_noninactivating (m : ConductanceModel ι) {V : ℝ}
    (hw : 0 ≤ m.w_inf V) (hdw : 0 ≤ deriv m.w_inf V)
    (hpos : 0 < m.w_inf V ∨ 0 < deriv m.w_inf V) (hV : m.V_K < V) : 0 < m.X1 V := by
  rw [X1_def]
  have hdiff : 0 < V - m.V_K := sub_pos.mpr hV
  rcases hpos with hw' | hdw'
  · linarith [mul_nonneg hdw hdiff.le]
  · linarith [mul_pos hdw' hdiff]

/-- Increasing the leak conductance `g_L` strictly shifts the first-condition curve `g_M(V)`
downward wherever `X_1(V) > 0`. -/
theorem gMCurve_strictAnti_in_gL (m : ConductanceModel ι) {V gL₁ gL₂ : ℝ}
    (hX1 : 0 < m.X1 V) (hgL : gL₁ < gL₂) :
    (m.withGL gL₂).gMCurve V < (m.withGL gL₁).gMCurve V := by
  simp only [gMCurve_def, X1_withGL, X2_withGL, withGL_g_L]
  exact div_lt_div_of_pos_right (by linarith) hX1

end ConductanceModel

end

end Papers.arxiv_2008_01845
