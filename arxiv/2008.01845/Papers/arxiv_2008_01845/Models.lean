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
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2008_01845.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth Logistic Sigmoids, Biophysical Models, and Analytic Witnesses

Logistic sigmoid calculus API, the three biophysical neuron models from Section 5 and the Appendix
of `arXiv:2008.01845v1` (`AC_II__R1.tex`), and four closed-form
rational-parameter conductance-based models used as intended-domain witnesses and counterexamples.

## Main declarations

- `logisticSigmoid`: parametric smooth logistic activation `V ↦ (1 + c * exp (-k * V))⁻¹`, with
  bounds, strict monotonicity/antitonicity, `ContDiff ℝ ⊤`, exact first and second derivatives,
  evaluations at `0`, and asymptotic limits at `±∞`.
- `contDiff_ionicCurrentOfChannels`: `C^∞` regularity of `ionicCurrentOfChannels` on `State ι`
  whenever each channel's instantaneous factor is `C^∞`.
- `stiefelModel`, `wangBuzsakiModel`, `rtmModel`: the Stiefel (Example 2), Wang–Buzsáki
  (Example 1), and Reduced Traub–Miles (Example 3) models from Section 5 and the Appendix, with
  full standing-assumption proofs for `stiefelModel`.
- `tripleZeroModel`, `degenerateBTCModel`, `ordinaryBTModel`, `case1BTCModel`: closed-form
  analytic conductance-based models with verified positivity, smoothness, equilibria, and exact
  value/derivative evaluations at `V = 0`.

## Source correspondence

- `AC_II__R1.tex` (`arXiv:2008.01845v1`): Section 2 (L312–313 standing assumptions),
  Section 5 (Eqs. (26)–(28)), and Appendix (Tables 3–5).

## Formalization notes

None in this models file; `tripleZeroModel` and `degenerateBTCModel` supply the concrete
conductance-based models for the counterexamples to Theorems 3.1 and 3.2 in `README.md`.
-/

namespace Papers.arxiv_2008_01845

open Filter Topology

public section

/-! ### Smooth Logistic Sigmoid API -/

/-- Parametric logistic sigmoid `V ↦ (1 + c * exp (-k * V))⁻¹` with slope parameter `k` and
shift factor `c`. -/
noncomputable def logisticSigmoid (k c : ℝ) (V : ℝ) : ℝ :=
  (1 + c * Real.exp (-k * V))⁻¹

lemma logisticSigmoid_def (k c V : ℝ) :
    logisticSigmoid k c V = (1 + c * Real.exp (-k * V))⁻¹ := by rfl

/-- Shifted-center representation `1 / (exp (-k * (V - V0)) + 1)` as a `logisticSigmoid`. -/
lemma logisticSigmoid_eq_inv_exp_add_one (k V0 V : ℝ) :
    logisticSigmoid k (Real.exp (k * V0)) V = (Real.exp (-k * (V - V0)) + 1)⁻¹ := by
  rw [logisticSigmoid_def, ← Real.exp_add]; ring_nf

private lemma one_add_mul_exp_pos {k c : ℝ} (hc : 0 < c) (V : ℝ) :
    0 < 1 + c * Real.exp (-k * V) := by
  have h1 : 0 < c * Real.exp (-k * V) := mul_pos hc (Real.exp_pos _)
  linarith

lemma logisticSigmoid_pos {k c : ℝ} (hc : 0 < c) (V : ℝ) : 0 < logisticSigmoid k c V :=
  inv_pos.mpr (one_add_mul_exp_pos hc V)

lemma logisticSigmoid_nonneg {k c : ℝ} (hc : 0 < c) (V : ℝ) : 0 ≤ logisticSigmoid k c V :=
  (logisticSigmoid_pos hc V).le

lemma logisticSigmoid_lt_one {k c : ℝ} (hc : 0 < c) (V : ℝ) : logisticSigmoid k c V < 1 := by
  rw [logisticSigmoid_def, inv_lt_one_iff₀]; right
  have h1 : 0 < c * Real.exp (-k * V) := mul_pos hc (Real.exp_pos _)
  linarith

lemma logisticSigmoid_le_one {k c : ℝ} (hc : 0 < c) (V : ℝ) : logisticSigmoid k c V ≤ 1 :=
  (logisticSigmoid_lt_one hc V).le

lemma logisticSigmoid_mem_Ioo {k c : ℝ} (hc : 0 < c) (V : ℝ) :
    logisticSigmoid k c V ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨logisticSigmoid_pos hc V, logisticSigmoid_lt_one hc V⟩

/-- For `k > 0` and `c > 0`, `logisticSigmoid k c` is strictly increasing. -/
theorem logisticSigmoid_strictMono {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    StrictMono (logisticSigmoid k c) := by
  intro V₁ V₂ hV
  simp only [logisticSigmoid_def]
  rw [inv_lt_inv₀ (one_add_mul_exp_pos hc V₁) (one_add_mul_exp_pos hc V₂)]
  have hexp : Real.exp (-k * V₂) < Real.exp (-k * V₁) := Real.exp_lt_exp.mpr (by nlinarith)
  nlinarith

/-- For `k < 0` and `c > 0`, `logisticSigmoid k c` is strictly decreasing. -/
theorem logisticSigmoid_strictAnti {k c : ℝ} (hk : k < 0) (hc : 0 < c) :
    StrictAnti (logisticSigmoid k c) := by
  intro V₁ V₂ hV
  simp only [logisticSigmoid_def]
  rw [inv_lt_inv₀ (one_add_mul_exp_pos hc V₂) (one_add_mul_exp_pos hc V₁)]
  have hexp : Real.exp (-k * V₁) < Real.exp (-k * V₂) := Real.exp_lt_exp.mpr (by nlinarith)
  nlinarith

/-- For `c > 0`, `logisticSigmoid k c` is `C^∞` on `ℝ`. -/
theorem logisticSigmoid_contDiff {k c : ℝ} (hc : 0 < c) :
    ContDiff ℝ ⊤ (logisticSigmoid k c) := by
  have hlin : ContDiff ℝ ⊤ (fun V : ℝ ↦ -k * V) := contDiff_const.mul contDiff_id
  have hden : ContDiff ℝ ⊤ (fun V : ℝ ↦ 1 + c * Real.exp (-k * V)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp hlin))
  exact hden.inv fun V ↦ (one_add_mul_exp_pos hc V).ne'

lemma logisticSigmoid_contDiffAt {k c : ℝ} (hc : 0 < c) (n : WithTop ℕ∞) (V : ℝ) :
    ContDiffAt ℝ n (logisticSigmoid k c) V :=
  ((logisticSigmoid_contDiff hc).of_le le_top).contDiffAt

lemma logisticSigmoid_differentiableAt {k c : ℝ} (hc : 0 < c) (V : ℝ) :
    DifferentiableAt ℝ (logisticSigmoid k c) V :=
  ((logisticSigmoid_contDiff hc).differentiable (by simp)).differentiableAt

lemma logisticSigmoid_continuous {k c : ℝ} (hc : 0 < c) :
    Continuous (logisticSigmoid k c) := (logisticSigmoid_contDiff hc).continuous

/-- Exact first derivative `f'(V) = k * f(V) * (1 - f(V))` of `logisticSigmoid k c`. -/
theorem hasDerivAt_logisticSigmoid {k c : ℝ} (hc : 0 < c) (V : ℝ) :
    HasDerivAt (logisticSigmoid k c)
      (k * logisticSigmoid k c V * (1 - logisticSigmoid k c V)) V := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -k * x) (-k) V := by
    simpa using (hasDerivAt_id V).const_mul (-k)
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + c * Real.exp (-k * x))
      (c * (Real.exp (-k * V) * (-k))) V := by
    simpa using (hlin.exp.const_mul c).const_add 1
  have hpos : 1 + c * Real.exp (-k * V) ≠ 0 := (one_add_mul_exp_pos hc V).ne'
  have hinv := hden.inv hpos
  have heq : -(c * (Real.exp (-k * V) * -k)) / (1 + c * Real.exp (-k * V)) ^ 2 =
      k * logisticSigmoid k c V * (1 - logisticSigmoid k c V) := by
    rw [logisticSigmoid_def]; field_simp [hpos]; ring
  rwa [heq] at hinv

lemma deriv_logisticSigmoid {k c : ℝ} (hc : 0 < c) (V : ℝ) :
    deriv (logisticSigmoid k c) V = k * logisticSigmoid k c V * (1 - logisticSigmoid k c V) :=
  (hasDerivAt_logisticSigmoid hc V).deriv

/-- Exact second derivative `f''(V) = k^2 * f(V) * (1 - f(V)) * (1 - 2 * f(V))`. -/
theorem hasDerivAt_deriv_logisticSigmoid {k c : ℝ} (hc : 0 < c) (V : ℝ) :
    HasDerivAt (deriv (logisticSigmoid k c))
      (k ^ 2 * logisticSigmoid k c V * (1 - logisticSigmoid k c V) *
        (1 - 2 * logisticSigmoid k c V)) V := by
  rw [show deriv (logisticSigmoid k c) =
      fun x ↦ k * logisticSigmoid k c x * (1 - logisticSigmoid k c x) from
    funext (deriv_logisticSigmoid hc)]
  have hf := hasDerivAt_logisticSigmoid (k := k) hc V
  convert (hf.const_mul k).mul (by simpa using hf.const_sub 1) using 1
  ring

lemma deriv2_logisticSigmoid {k c : ℝ} (hc : 0 < c) (V : ℝ) :
    deriv (deriv (logisticSigmoid k c)) V =
      k ^ 2 * logisticSigmoid k c V * (1 - logisticSigmoid k c V) *
        (1 - 2 * logisticSigmoid k c V) :=
  (hasDerivAt_deriv_logisticSigmoid hc V).deriv

lemma logisticSigmoid_zero (k c : ℝ) : logisticSigmoid k c 0 = (1 + c)⁻¹ := by
  simp [logisticSigmoid_def]

lemma deriv_logisticSigmoid_zero {k c : ℝ} (hc : 0 < c) :
    deriv (logisticSigmoid k c) 0 = k * (1 + c)⁻¹ * (1 - (1 + c)⁻¹) := by
  rw [deriv_logisticSigmoid hc 0, logisticSigmoid_zero]

lemma deriv2_logisticSigmoid_zero {k c : ℝ} (hc : 0 < c) :
    deriv (deriv (logisticSigmoid k c)) 0 =
      k ^ 2 * (1 + c)⁻¹ * (1 - (1 + c)⁻¹) * (1 - 2 * (1 + c)⁻¹) := by
  rw [deriv2_logisticSigmoid hc 0, logisticSigmoid_zero]

/-- Asymptotic flatness as `V → +∞`: `logisticSigmoid k c V → 1` for `k > 0`. -/
theorem tendsto_logisticSigmoid_atTop {k c : ℝ} (hk : 0 < k) :
    Tendsto (logisticSigmoid k c) atTop (𝓝 1) := by
  have hmul : Tendsto (fun V : ℝ ↦ -k * V) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk) tendsto_id
  have hden : Tendsto (fun V : ℝ ↦ 1 + c * Real.exp (-k * V)) atTop (𝓝 1) := by
    simpa using ((Real.tendsto_exp_atBot.comp hmul).const_mul c).const_add 1
  have hinv : Tendsto (fun V : ℝ ↦ (1 + c * Real.exp (-k * V))⁻¹) atTop (𝓝 1) := by
    simpa using hden.inv₀ one_ne_zero
  exact hinv

/-- Asymptotic flatness as `V → -∞`: `logisticSigmoid k c V → 0` for `k > 0, c > 0`. -/
theorem tendsto_logisticSigmoid_atBot {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    Tendsto (logisticSigmoid k c) atBot (𝓝 0) := by
  have hmul : Tendsto (fun V : ℝ ↦ -k * V) atBot atTop :=
    Tendsto.const_mul_atBot_of_neg (neg_lt_zero.mpr hk) tendsto_id
  have hden : Tendsto (fun V : ℝ ↦ 1 + c * Real.exp (-k * V)) atBot atTop :=
    tendsto_atTop_add_const_left atBot 1
      (Tendsto.const_mul_atTop hc (Real.tendsto_exp_atTop.comp hmul))
  exact tendsto_inv_atTop_zero.comp hden

/-! ### Smoothness of Channel-Based Ionic Currents -/

/-- Any channel-based ionic current with `C^∞` instantaneous factors is `C^∞` on `State ι`. -/
theorem contDiff_ionicCurrentOfChannels {κ ι : Type*} [Fintype κ] [Fintype ι]
    (ch : κ → IonicChannel ι) (hinst : ∀ i, ContDiff ℝ ⊤ (ch i).instFactor) :
    ContDiff ℝ ⊤ (fun x : State ι ↦ ionicCurrentOfChannels ch (stateV x) (stateA x)) := by
  have hV : ContDiff ℝ ⊤ (stateV : State ι → ℝ) := by
    rw [show (stateV : State ι → ℝ) = fun x ↦ x vIdx from funext stateV_def]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx).contDiff
  have hA : ∀ j : ι, ContDiff ℝ ⊤ (fun x : State ι ↦ stateA x j) := fun j ↦ by
    rw [show (fun x : State ι ↦ stateA x j) = fun x ↦ x (aIdx j) from
      funext fun x ↦ by rw [stateA_def]]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) (aIdx j)).contDiff
  simp only [ionicCurrentOfChannels_def]
  refine ContDiff.sum fun i _ ↦ ?_
  exact ((contDiff_const.mul (contDiff_const.sub hV)).mul ((hinst i).comp hV)).mul
    (contDiff_prod fun j _ ↦ (hA j).pow ((ch i).power j))

/-! ### Example 2: Stiefel Model (Section 5 & Appendix) -/

/-- Instantaneous sodium activation `m_∞(V)` of the Stiefel model. -/
noncomputable def stiefelMInf (V : ℝ) : ℝ := logisticSigmoid (2 / 19) (Real.exp (-60 / 19)) V
/-- M-current steady-state activation `w_∞(V)` of the Stiefel model. -/
noncomputable def stiefelWInf (V : ℝ) : ℝ := logisticSigmoid (1 / 5) (Real.exp (-39 / 5)) V
/-- Sodium inactivation `h_∞(V)` of the Stiefel model. -/
noncomputable def stiefelHInf (V : ℝ) : ℝ := logisticSigmoid (-1 / 7) (Real.exp (53 / 7)) V
/-- Potassium activation `n_∞(V)` of the Stiefel model. -/
noncomputable def stiefelNInf (V : ℝ) : ℝ := logisticSigmoid (1 / 10) (Real.exp (-3)) V
/-- Sodium inactivation time constant `τ_h(V)` of the Stiefel model. -/
noncomputable def stiefelTauH (V : ℝ) : ℝ :=
  37 / 100 + (139 / 50) * logisticSigmoid (-1 / 6) (Real.exp (27 / 4)) V
/-- Potassium activation time constant `τ_n(V)` of the Stiefel model. -/
noncomputable def stiefelTauN (V : ℝ) : ℝ :=
  37 / 100 + (37 / 20) * logisticSigmoid (-1 / 15) (Real.exp (9 / 5)) V

private lemma logisticSigmoid_appendix_aux {k V0 a b V : ℝ}
    (h1 : k * V0 = a) (h2 : -k * (V - V0) = b) :
    logisticSigmoid k (Real.exp a) V = (Real.exp b + 1)⁻¹ := by
  rw [← h1, ← h2]; exact logisticSigmoid_eq_inv_exp_add_one k V0 V

lemma stiefelMInf_eq_appendix (V : ℝ) :
    stiefelMInf V = (Real.exp (-(V + 30) / (19 / 2)) + 1)⁻¹ :=
  logisticSigmoid_appendix_aux (V0 := -30) (by norm_num) (by ring)

lemma stiefelWInf_eq_appendix (V : ℝ) :
    stiefelWInf V = (Real.exp (-(V + 39) / 5) + 1)⁻¹ :=
  logisticSigmoid_appendix_aux (V0 := -39) (by norm_num) (by ring)

lemma stiefelHInf_eq_appendix (V : ℝ) :
    stiefelHInf V = (Real.exp ((V + 53) / 7) + 1)⁻¹ :=
  logisticSigmoid_appendix_aux (V0 := -53) (by norm_num) (by ring)

lemma stiefelNInf_eq_appendix (V : ℝ) :
    stiefelNInf V = (Real.exp (-(V + 30) / 10) + 1)⁻¹ :=
  logisticSigmoid_appendix_aux (V0 := -30) (by norm_num) (by ring)

lemma stiefelTauH_eq_appendix (V : ℝ) :
    stiefelTauH V = 37 / 100 + (139 / 50) / (Real.exp ((V + 81 / 2) / 6) + 1) := by
  have h := logisticSigmoid_appendix_aux (k := -1 / 6) (V0 := -81 / 2) (a := 27 / 4)
    (b := (V + 81 / 2) / 6) (V := V) (by norm_num) (by ring)
  rw [stiefelTauH, h]; ring

lemma stiefelTauN_eq_appendix (V : ℝ) :
    stiefelTauN V = 37 / 100 + (37 / 20) / (Real.exp ((V + 27) / 15) + 1) := by
  have h := logisticSigmoid_appendix_aux (k := -1 / 15) (V0 := -27) (a := 9 / 5)
    (b := (V + 27) / 15) (V := V) (by norm_num) (by ring)
  rw [stiefelTauN, h]; ring

/-- Ionic channel family (`0` = Na with instantaneous `m_∞^3` and dynamic `h`; `1` = K with
dynamic `n^4`) for the Stiefel model. -/
noncomputable def stiefelChannels : Fin 2 → IonicChannel (Fin 2)
  | ⟨0, _⟩ => { g := 24, V_rev := 55, gates := {0}, power := fun _ ↦ 1,
                instFactor := fun V ↦ (stiefelMInf V) ^ 3 }
  | ⟨1, _⟩ => { g := 3, V_rev := -90, gates := {1}, power := fun _ ↦ 4 }

/-- Stiefel single-compartment neuron model with M-current (Eq. (27), Table 4),
parameterized by `(I_app, g_M)` with default `g_L = 0.02`. -/
noncomputable def stiefelModel (I_app g_M : ℝ) : ConductanceModel (Fin 2) where
  C_M := 1
  I_app := I_app
  g_L := 1 / 50
  V_L := -60
  g_M := g_M
  V_K := -90
  I_ion := ionicCurrentOfChannels stiefelChannels
  w_inf := stiefelWInf
  r := fun _ ↦ 75
  a_inf := fun j ↦ match j with | ⟨0, _⟩ => stiefelHInf | ⟨1, _⟩ => stiefelNInf
  tau := fun j ↦ match j with | ⟨0, _⟩ => stiefelTauH | ⟨1, _⟩ => stiefelTauN

@[simp] lemma stiefelModel_C_M (I_app g_M : ℝ) : (stiefelModel I_app g_M).C_M = 1 := by rfl
@[simp] lemma stiefelModel_I_app (I_app g_M : ℝ) : (stiefelModel I_app g_M).I_app = I_app := by rfl
@[simp] lemma stiefelModel_g_L (I_app g_M : ℝ) : (stiefelModel I_app g_M).g_L = 1 / 50 := by rfl
@[simp] lemma stiefelModel_V_L (I_app g_M : ℝ) : (stiefelModel I_app g_M).V_L = -60 := by rfl
@[simp] lemma stiefelModel_g_M (I_app g_M : ℝ) : (stiefelModel I_app g_M).g_M = g_M := by rfl
@[simp] lemma stiefelModel_V_K (I_app g_M : ℝ) : (stiefelModel I_app g_M).V_K = -90 := by rfl
@[simp] lemma stiefelModel_w_inf (I_app g_M : ℝ) :
    (stiefelModel I_app g_M).w_inf = stiefelWInf := by rfl
@[simp] lemma stiefelModel_I_ion (I_app g_M : ℝ) :
    (stiefelModel I_app g_M).I_ion = ionicCurrentOfChannels stiefelChannels := by rfl

lemma stiefelMInf_contDiff : ContDiff ℝ ⊤ stiefelMInf := logisticSigmoid_contDiff (Real.exp_pos _)
lemma stiefelWInf_contDiff : ContDiff ℝ ⊤ stiefelWInf := logisticSigmoid_contDiff (Real.exp_pos _)
lemma stiefelHInf_contDiff : ContDiff ℝ ⊤ stiefelHInf := logisticSigmoid_contDiff (Real.exp_pos _)
lemma stiefelNInf_contDiff : ContDiff ℝ ⊤ stiefelNInf := logisticSigmoid_contDiff (Real.exp_pos _)
lemma stiefelTauH_contDiff : ContDiff ℝ ⊤ stiefelTauH :=
  contDiff_const.add (contDiff_const.mul (logisticSigmoid_contDiff (Real.exp_pos _)))
lemma stiefelTauN_contDiff : ContDiff ℝ ⊤ stiefelTauN :=
  contDiff_const.add (contDiff_const.mul (logisticSigmoid_contDiff (Real.exp_pos _)))

lemma stiefelMInf_mem_Ioo (V : ℝ) : stiefelMInf V ∈ Set.Ioo (0 : ℝ) 1 :=
  logisticSigmoid_mem_Ioo (Real.exp_pos _) V
lemma stiefelWInf_mem_Ioo (V : ℝ) : stiefelWInf V ∈ Set.Ioo (0 : ℝ) 1 :=
  logisticSigmoid_mem_Ioo (Real.exp_pos _) V
lemma stiefelHInf_mem_Ioo (V : ℝ) : stiefelHInf V ∈ Set.Ioo (0 : ℝ) 1 :=
  logisticSigmoid_mem_Ioo (Real.exp_pos _) V
lemma stiefelNInf_mem_Ioo (V : ℝ) : stiefelNInf V ∈ Set.Ioo (0 : ℝ) 1 :=
  logisticSigmoid_mem_Ioo (Real.exp_pos _) V

lemma stiefelMInf_strictMono : StrictMono stiefelMInf :=
  logisticSigmoid_strictMono (by norm_num) (Real.exp_pos _)
lemma stiefelWInf_strictMono : StrictMono stiefelWInf :=
  logisticSigmoid_strictMono (by norm_num) (Real.exp_pos _)
lemma stiefelHInf_strictAnti : StrictAnti stiefelHInf :=
  logisticSigmoid_strictAnti (by norm_num) (Real.exp_pos _)
lemma stiefelNInf_strictMono : StrictMono stiefelNInf :=
  logisticSigmoid_strictMono (by norm_num) (Real.exp_pos _)

lemma stiefelTauH_pos (V : ℝ) : 0 < stiefelTauH V := by
  have h := logisticSigmoid_pos (k := -1 / 6) (Real.exp_pos (27 / 4)) V
  unfold stiefelTauH; linarith

lemma stiefelTauN_pos (V : ℝ) : 0 < stiefelTauN V := by
  have h := logisticSigmoid_pos (k := -1 / 15) (Real.exp_pos (9 / 5)) V
  unfold stiefelTauN; linarith

lemma stiefelModel_r_contDiff (I_app g_M : ℝ) :
    ContDiff ℝ ⊤ (stiefelModel I_app g_M).r := contDiff_const

lemma stiefelModel_r_pos (I_app g_M V : ℝ) : 0 < (stiefelModel I_app g_M).r V := by
  change (0 : ℝ) < 75; norm_num

lemma stiefelModel_a_inf_contDiff (I_app g_M : ℝ) (j : Fin 2) :
    ContDiff ℝ ⊤ ((stiefelModel I_app g_M).a_inf j) := by
  fin_cases j <;> [exact stiefelHInf_contDiff; exact stiefelNInf_contDiff]

lemma stiefelModel_a_inf_mem_Ioo (I_app g_M : ℝ) (j : Fin 2) (V : ℝ) :
    (stiefelModel I_app g_M).a_inf j V ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases j <;> [exact stiefelHInf_mem_Ioo V; exact stiefelNInf_mem_Ioo V]

lemma stiefelModel_tau_contDiff (I_app g_M : ℝ) (j : Fin 2) :
    ContDiff ℝ ⊤ ((stiefelModel I_app g_M).tau j) := by
  fin_cases j <;> [exact stiefelTauH_contDiff; exact stiefelTauN_contDiff]

lemma stiefelModel_tau_pos (I_app g_M : ℝ) (j : Fin 2) (V : ℝ) :
    0 < (stiefelModel I_app g_M).tau j V := by
  fin_cases j <;> [exact stiefelTauH_pos V; exact stiefelTauN_pos V]

/-- The Stiefel ionic current `I_ion(V, h, n)` is `C^∞` on `State (Fin 2)`. -/
theorem stiefelModel_I_ion_contDiff (I_app g_M : ℝ) :
    ContDiff ℝ ⊤ (fun x : State (Fin 2) ↦
      (stiefelModel I_app g_M).I_ion (stateV x) (stateA x)) :=
  contDiff_ionicCurrentOfChannels _ fun i ↦ by
    fin_cases i <;> [exact stiefelMInf_contDiff.pow 3; exact contDiff_const]

lemma stiefelChannels_bounds :
    (∀ i, 0 < (stiefelChannels i).g) ∧
    (∀ i V, 0 ≤ (stiefelChannels i).instFactor V ∧ (stiefelChannels i).instFactor V ≤ 1) ∧
    (∀ i, Continuous (stiefelChannels i).instFactor) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [stiefelChannels], fun i V ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · have h := stiefelMInf_mem_Ioo V
      change 0 ≤ (stiefelMInf V) ^ 3 ∧ (stiefelMInf V) ^ 3 ≤ 1
      exact ⟨pow_nonneg h.1.le 3, pow_le_one₀ h.1.le h.2.le⟩
    · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1; norm_num
  · fin_cases i <;> [exact (stiefelMInf_contDiff.pow 3).continuous; exact continuous_const]

/-! ### Example 1: Wang–Buzsáki Model (Section 5 & Appendix) -/

/-- Rate function `α_m(V)` of the Wang–Buzsáki model, extended continuously at `V = -35`. -/
noncomputable def wbAlphaM (V : ℝ) : ℝ :=
  if V = -35 then 1 else -(1 / 10) * (V + 35) / (Real.exp (-(1 / 10) * (V + 35)) - 1)
/-- Rate function `β_m(V)` of the Wang–Buzsáki model. -/
noncomputable def wbBetaM (V : ℝ) : ℝ := 4 * Real.exp (-(V + 60) / 18)
/-- Rate function `α_h(V)` of the Wang–Buzsáki model. -/
noncomputable def wbAlphaH (V : ℝ) : ℝ := (7 / 100) * Real.exp (-(V + 58) / 20)
/-- Rate function `β_h(V)` of the Wang–Buzsáki model. -/
noncomputable def wbBetaH (V : ℝ) : ℝ := (Real.exp (-(1 / 10) * (V + 28)) + 1)⁻¹
/-- Rate function `α_n(V)` of the Wang–Buzsáki model, extended continuously at `V = -34`. -/
noncomputable def wbAlphaN (V : ℝ) : ℝ :=
  if V = -34 then 1 / 10 else -(1 / 100) * (V + 34) / (Real.exp (-(1 / 10) * (V + 34)) - 1)
/-- Rate function `β_n(V)` of the Wang–Buzsáki model. -/
noncomputable def wbBetaN (V : ℝ) : ℝ := (1 / 8) * Real.exp (-(V + 44) / 80)

/-- Instantaneous sodium activation `m_∞(V)` of the Wang–Buzsáki model. -/
noncomputable def wbMInf (V : ℝ) : ℝ := wbAlphaM V / (wbAlphaM V + wbBetaM V)
/-- Sodium inactivation `h_∞(V)` of the Wang–Buzsáki model. -/
noncomputable def wbHInf (V : ℝ) : ℝ := wbAlphaH V / (wbAlphaH V + wbBetaH V)
/-- Potassium activation `n_∞(V)` of the Wang–Buzsáki model. -/
noncomputable def wbNInf (V : ℝ) : ℝ := wbAlphaN V / (wbAlphaN V + wbBetaN V)
/-- M-current steady-state activation `w_∞(V)` of the Wang–Buzsáki model. -/
noncomputable def wbWInf (V : ℝ) : ℝ := (Real.exp (-(V + 27) / 7) + 1)⁻¹
/-- M-current time constant `τ_w(V)` of the Wang–Buzsáki model. -/
noncomputable def wbTauW (V : ℝ) : ℝ :=
  ((3 / 1000) * (Real.exp ((V + 63) / 15) + Real.exp (-(V + 63) / 15)))⁻¹
/-- Sodium inactivation time constant `τ_h(V)` of the Wang–Buzsáki model. -/
noncomputable def wbTauH (V : ℝ) : ℝ := (wbAlphaH V + wbBetaH V)⁻¹
/-- Potassium activation time constant `τ_n(V)` of the Wang–Buzsáki model. -/
noncomputable def wbTauN (V : ℝ) : ℝ := (wbAlphaN V + wbBetaN V)⁻¹

/-- Ionic channel family (`0` = Na with `m_∞^3 h`, `1` = K with `n^4`) for the Wang–Buzsáki
model (Eq. (26), Table 3). -/
noncomputable def wangBuzsakiChannels : Fin 2 → IonicChannel (Fin 2)
  | ⟨0, _⟩ => { g := 35, V_rev := 55, gates := {0}, power := fun _ ↦ 1,
                instFactor := fun V ↦ (wbMInf V) ^ 3 }
  | ⟨1, _⟩ => { g := 9, V_rev := -90, gates := {1}, power := fun _ ↦ 4 }

/-- Wang–Buzsáki model with M-current (Eq. (26), Table 3), with temperature factor
`φ = 5` absorbed into the gating time constants `τ_h / 5` and `τ_n / 5`. -/
noncomputable def wangBuzsakiModel (I_app g_M : ℝ) : ConductanceModel (Fin 2) where
  C_M := 1
  I_app := I_app
  g_L := 1 / 10
  V_L := -65
  g_M := g_M
  V_K := -90
  I_ion := ionicCurrentOfChannels wangBuzsakiChannels
  w_inf := wbWInf
  r := wbTauW
  a_inf := fun j ↦ match j with | ⟨0, _⟩ => wbHInf | ⟨1, _⟩ => wbNInf
  tau := fun j ↦ match j with | ⟨0, _⟩ => fun V ↦ wbTauH V / 5 | ⟨1, _⟩ => fun V ↦ wbTauN V / 5

@[simp] lemma wangBuzsakiModel_C_M (I_app g_M : ℝ) : (wangBuzsakiModel I_app g_M).C_M = 1 := by rfl
@[simp] lemma wangBuzsakiModel_g_L (I_app g_M : ℝ) :
    (wangBuzsakiModel I_app g_M).g_L = 1 / 10 := by rfl
@[simp] lemma wangBuzsakiModel_V_L (I_app g_M : ℝ) :
    (wangBuzsakiModel I_app g_M).V_L = -65 := by rfl
@[simp] lemma wangBuzsakiModel_V_K (I_app g_M : ℝ) :
    (wangBuzsakiModel I_app g_M).V_K = -90 := by rfl

/-! ### Example 3: Reduced Traub–Miles Model (Section 5 & Appendix) -/

/-- Rate function `α_m(V)` of the Reduced Traub–Miles model, extended continuously at `V = -54`. -/
noncomputable def rtmAlphaM (V : ℝ) : ℝ :=
  if V = -54 then 32 / 25 else (8 / 25) * (V + 54) / (1 - Real.exp (-(V + 54) / 4))
/-- Rate function `β_m(V)` of the Reduced Traub–Miles model, extended continuously at `V = -27`. -/
noncomputable def rtmBetaM (V : ℝ) : ℝ :=
  if V = -27 then 7 / 5 else (7 / 25) * (V + 27) / (Real.exp ((V + 27) / 5) - 1)
/-- Rate function `α_h(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmAlphaH (V : ℝ) : ℝ := (16 / 125) * Real.exp (-(V + 50) / 18)
/-- Rate function `β_h(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmBetaH (V : ℝ) : ℝ := 4 / (Real.exp (-(V + 27) / 5) + 1)
/-- Rate function `α_n(V)` of the Reduced Traub–Miles model, extended continuously at `V = -52`. -/
noncomputable def rtmAlphaN (V : ℝ) : ℝ :=
  if V = -52 then 4 / 25 else (4 / 125) * (V + 52) / (1 - Real.exp (-(V + 52) / 5))
/-- Rate function `β_n(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmBetaN (V : ℝ) : ℝ := (1 / 2) * Real.exp (-(V + 5) / 40)

/-- Sodium activation `m_∞(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmMInf (V : ℝ) : ℝ := rtmAlphaM V / (rtmAlphaM V + rtmBetaM V)
/-- Sodium inactivation `h_∞(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmHInf (V : ℝ) : ℝ := rtmAlphaH V / (rtmAlphaH V + rtmBetaH V)
/-- Potassium activation `n_∞(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmNInf (V : ℝ) : ℝ := rtmAlphaN V / (rtmAlphaN V + rtmBetaN V)
/-- M-current steady-state activation `w_∞(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmWInf (V : ℝ) : ℝ := (Real.exp (-(V + 35) / 10) + 1)⁻¹
/-- M-current time constant `τ_w(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmTauW (V : ℝ) : ℝ :=
  400 / ((33 / 10) * Real.exp ((V + 35) / 20) + Real.exp (-(V + 35) / 20))
/-- Sodium inactivation time constant `τ_h(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmTauH (V : ℝ) : ℝ := (rtmAlphaH V + rtmBetaH V)⁻¹
/-- Potassium activation time constant `τ_n(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmTauN (V : ℝ) : ℝ := (rtmAlphaN V + rtmBetaN V)⁻¹
/-- Sodium activation time constant `τ_m(V)` of the Reduced Traub–Miles model. -/
noncomputable def rtmTauM (V : ℝ) : ℝ := (rtmAlphaM V + rtmBetaM V)⁻¹

/-- Ionic channel family (`0` = Na with dynamic `m^3 h` on gates `0 = h, 2 = m`; `1` = K with
dynamic `n^4` on gate `1 = n`) for the Reduced Traub–Miles model. -/
def rtmChannels : Fin 2 → IonicChannel (Fin 3)
  | ⟨0, _⟩ => { g := 100, V_rev := 50, gates := {0, 2},
                power := fun j ↦ match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 }
  | ⟨1, _⟩ => { g := 80, V_rev := -100, gates := {1}, power := fun _ ↦ 4 }

/-- Reduced Traub–Miles model with M-current (Eq. (28), Table 5), with dynamic
gating variables `(h, n, m)` indexed by `Fin 3`. -/
noncomputable def rtmModel (I_app g_M : ℝ) : ConductanceModel (Fin 3) where
  C_M := 1
  I_app := I_app
  g_L := 1 / 10
  V_L := -67
  g_M := g_M
  V_K := -100
  I_ion := ionicCurrentOfChannels rtmChannels
  w_inf := rtmWInf
  r := rtmTauW
  a_inf := fun j ↦ match j with | ⟨0, _⟩ => rtmHInf | ⟨1, _⟩ => rtmNInf | ⟨2, _⟩ => rtmMInf
  tau := fun j ↦ match j with | ⟨0, _⟩ => rtmTauH | ⟨1, _⟩ => rtmTauN | ⟨2, _⟩ => rtmTauM

@[simp] lemma rtmModel_C_M (I_app g_M : ℝ) : (rtmModel I_app g_M).C_M = 1 := by rfl
@[simp] lemma rtmModel_g_L (I_app g_M : ℝ) : (rtmModel I_app g_M).g_L = 1 / 10 := by rfl
@[simp] lemma rtmModel_V_L (I_app g_M : ℝ) : (rtmModel I_app g_M).V_L = -67 := by rfl
@[simp] lemma rtmModel_V_K (I_app g_M : ℝ) : (rtmModel I_app g_M).V_K = -100 := by rfl

/-! ### Closed-Form Analytic Conductance-Based Witness and Counterexample Models -/

/-- Ionic channels for `tripleZeroModel` (`N = 4`): two unit-power channels with positive
conductances `1 / 4` and reversal potential `1`. -/
noncomputable def tripleZeroChannels : Fin 2 → IonicChannel (Fin 2)
  | ⟨0, _⟩ => { g := 1 / 4, V_rev := 1, gates := {0}, power := fun _ ↦ 1 }
  | ⟨1, _⟩ => { g := 1 / 4, V_rev := 1, gates := {1}, power := fun _ ↦ 1 }

/-- Four-dimensional logistic conductance-based model with `I_∞(0) = 0`, `btConA1 0`, `btConA2 0`,
and a triple zero eigenvalue (`charpoly = λ^3 (λ + 7)`). -/
noncomputable def tripleZeroModel : ConductanceModel (Fin 2) where
  C_M := 1
  I_app := -1 / 8
  g_L := 5 / 8
  V_L := 0
  g_M := 1 / 4
  V_K := -1
  I_ion := ionicCurrentOfChannels tripleZeroChannels
  w_inf := logisticSigmoid 320 1
  r := fun _ ↦ 1 / 2
  a_inf := fun j ↦ match j with | ⟨0, _⟩ => logisticSigmoid 288 1 | ⟨1, _⟩ => logisticSigmoid 48 1
  tau := fun j ↦ match j with | ⟨0, _⟩ => fun _ ↦ 1 / 3 | ⟨1, _⟩ => fun _ ↦ 1

lemma tripleZeroModel_params :
    tripleZeroModel.C_M = 1 ∧ tripleZeroModel.I_app = -1 / 8 ∧ tripleZeroModel.g_L = 5 / 8 ∧
    tripleZeroModel.V_L = 0 ∧ tripleZeroModel.g_M = 1 / 4 ∧ tripleZeroModel.V_K = -1 ∧
    (∀ V, tripleZeroModel.r V = 1 / 2) ∧ (∀ V, tripleZeroModel.tau 0 V = 1 / 3) ∧
    (∀ V, tripleZeroModel.tau 1 V = 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma tripleZeroModel_I_ion_eq (V : ℝ) (a : Fin 2 → ℝ) :
    tripleZeroModel.I_ion V a = (1 / 4) * (1 - V) * a 0 + (1 / 4) * (1 - V) * a 1 := by
  change ionicCurrentOfChannels tripleZeroChannels V a = _
  rw [ionicCurrentOfChannels_def, Fin.sum_univ_two]
  simp only [tripleZeroChannels, Finset.prod_singleton, pow_one, mul_one]

lemma tripleZeroModel_conductances_pos :
    0 < tripleZeroModel.C_M ∧ 0 < tripleZeroModel.g_L ∧ 0 < tripleZeroModel.g_M ∧
      ∀ i, 0 < (tripleZeroChannels i).g := by
  refine ⟨by norm_num [tripleZeroModel], by norm_num [tripleZeroModel],
    by norm_num [tripleZeroModel], fun i ↦ by fin_cases i <;> norm_num [tripleZeroChannels]⟩

lemma tripleZeroModel_smooth_and_pos :
    ContDiff ℝ ⊤ tripleZeroModel.w_inf ∧ (∀ j, ContDiff ℝ ⊤ (tripleZeroModel.a_inf j)) ∧
    ContDiff ℝ ⊤ tripleZeroModel.r ∧ (∀ j, ContDiff ℝ ⊤ (tripleZeroModel.tau j)) ∧
    (∀ V, 0 < tripleZeroModel.r V) ∧ (∀ j V, 0 < tripleZeroModel.tau j V) ∧
    ContDiff ℝ ⊤ (fun x : State (Fin 2) ↦ tripleZeroModel.I_ion (stateV x) (stateA x)) := by
  refine ⟨logisticSigmoid_contDiff zero_lt_one,
    fun j ↦ by fin_cases j <;> exact logisticSigmoid_contDiff zero_lt_one,
    contDiff_const, fun j ↦ by fin_cases j <;> exact contDiff_const,
    fun _ ↦ by change (0 : ℝ) < 1 / 2; norm_num, fun j _ ↦ ?_,
    contDiff_ionicCurrentOfChannels _ fun i ↦ by fin_cases i <;> exact contDiff_const⟩
  fin_cases j
  · change (0 : ℝ) < 1 / 3; norm_num
  · change (0 : ℝ) < 1; norm_num

lemma tripleZeroModel_eval_zero :
    tripleZeroModel.w_inf 0 = 1 / 2 ∧ deriv tripleZeroModel.w_inf 0 = 80 ∧
    tripleZeroModel.a_inf 0 0 = 1 / 2 ∧ tripleZeroModel.a_inf 1 0 = 1 / 2 ∧
    deriv (tripleZeroModel.a_inf 0) 0 = 72 ∧ deriv (tripleZeroModel.a_inf 1) 0 = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change logisticSigmoid 320 1 0 = 1 / 2; rw [logisticSigmoid_zero]; norm_num
  · change deriv (logisticSigmoid 320 1) 0 = 80
    rw [deriv_logisticSigmoid_zero zero_lt_one]; norm_num
  · change logisticSigmoid 288 1 0 = 1 / 2; rw [logisticSigmoid_zero]; norm_num
  · change logisticSigmoid 48 1 0 = 1 / 2; rw [logisticSigmoid_zero]; norm_num
  · change deriv (logisticSigmoid 288 1) 0 = 72
    rw [deriv_logisticSigmoid_zero zero_lt_one]; norm_num
  · change deriv (logisticSigmoid 48 1) 0 = 12
    rw [deriv_logisticSigmoid_zero zero_lt_one]; norm_num

lemma tripleZeroModel_I_inf_zero : tripleZeroModel.I_inf 0 = 0 := by
  obtain ⟨hw, _, ha0, ha1, _, _⟩ := tripleZeroModel_eval_zero
  rw [ConductanceModel.I_inf_def, ConductanceModel.I_ion_inf_def, tripleZeroModel_I_ion_eq]
  change -1 / 8 - 5 / 8 * (0 - 0) - 1 / 4 * tripleZeroModel.w_inf 0 * (0 - -1) +
    ((1 / 4) * (1 - 0) * tripleZeroModel.a_inf 0 0 +
      (1 / 4) * (1 - 0) * tripleZeroModel.a_inf 1 0) = 0
  rw [hw, ha0, ha1]; norm_num

/-- Shared builder for 1-channel, `N = 3` logistic conductance-based witness models with
`C_M = 1`, `V_L = 0`, `V_K = -1`, `V_rev = 1`, `r = 2`, and `τ_0 = 1`. -/
noncomputable def oneGateLogisticChannel (g0 : ℝ) : Fin 1 → IonicChannel (Fin 1)
  | _ => { g := g0, V_rev := 1, gates := {0}, power := fun _ ↦ 1 }

/-- Builder for 1-channel, `N = 3` logistic conductance-based witness models (`C_M = 1`,
`V_L = 0`, `V_K = -1`, `r = 2`, `τ_0 = 1`). -/
noncomputable def oneGateLogisticModel (I_app g_L g_M g0 kw cw ka ca : ℝ) :
    ConductanceModel (Fin 1) where
  C_M := 1
  I_app := I_app
  g_L := g_L
  V_L := 0
  g_M := g_M
  V_K := -1
  I_ion := ionicCurrentOfChannels (oneGateLogisticChannel g0)
  w_inf := logisticSigmoid kw cw
  r := fun _ ↦ 2
  a_inf := fun _ ↦ logisticSigmoid ka ca
  tau := fun _ _ ↦ 1

lemma oneGateLogisticModel_I_ion_eq (I_app g_L g_M g0 kw cw ka ca V : ℝ) (a : Fin 1 → ℝ) :
    (oneGateLogisticModel I_app g_L g_M g0 kw cw ka ca).I_ion V a = g0 * (1 - V) * a 0 := by
  change ionicCurrentOfChannels (oneGateLogisticChannel g0) V a = _
  rw [ionicCurrentOfChannels_def, Fin.sum_univ_one]
  simp only [oneGateLogisticChannel, Finset.prod_singleton, pow_one, mul_one]

lemma oneGateLogisticModel_smooth_and_pos {I_app g_L g_M g0 kw cw ka ca : ℝ}
    (hcw : 0 < cw) (hca : 0 < ca) :
    let m := oneGateLogisticModel I_app g_L g_M g0 kw cw ka ca
    ContDiff ℝ ⊤ m.w_inf ∧ (∀ j, ContDiff ℝ ⊤ (m.a_inf j)) ∧
    ContDiff ℝ ⊤ m.r ∧ (∀ j, ContDiff ℝ ⊤ (m.tau j)) ∧
    (∀ V, 0 < m.r V) ∧ (∀ j V, 0 < m.tau j V) ∧
    ContDiff ℝ ⊤ (fun x : State (Fin 1) ↦ m.I_ion (stateV x) (stateA x)) :=
  ⟨logisticSigmoid_contDiff hcw, fun _ ↦ logisticSigmoid_contDiff hca, contDiff_const,
    fun _ ↦ contDiff_const, fun _ ↦ by change (0 : ℝ) < 2; norm_num,
    fun _ _ ↦ by change (0 : ℝ) < 1; norm_num,
    contDiff_ionicCurrentOfChannels _ fun _ ↦ contDiff_const⟩

/-- Ionic channel for `degenerateBTCModel` (`N = 3`, `g = 15 / 26`). -/
noncomputable def degenerateBTCChannels : Fin 1 → IonicChannel (Fin 1) :=
  oneGateLogisticChannel (15 / 26)

/-- Three-dimensional logistic conductance-based model at an ordinary Bogdanov–Takens point with
`I_∞''(0) = 0` (`α_2 = 0`) and degenerate mixed coefficient `β_2 = 0`. -/
noncomputable def degenerateBTCModel : ConductanceModel (Fin 1) :=
  oneGateLogisticModel (7 / 195) (98 / 195) (3 / 5) (15 / 26) (27 / 2) (5 / 4) (65 / 3) (3 / 2)

/-- Ionic channel for `ordinaryBTModel` (`N = 3`, `g = 1 / 2`). -/
noncomputable def ordinaryBTChannels : Fin 1 → IonicChannel (Fin 1) :=
  oneGateLogisticChannel (1 / 2)

/-- Three-dimensional logistic conductance-based witness for a non-degenerate ordinary
Bogdanov–Takens point (`I_∞''(0) = -10 ≠ 0`, `α_2 ≠ 0`, `β_2 ≠ 0`). -/
noncomputable def ordinaryBTModel : ConductanceModel (Fin 1) :=
  oneGateLogisticModel 0 (1 / 2) (1 / 2) (1 / 2) 16 1 24 1

/-- Ionic channel for `case1BTCModel` (`N = 3`, `g = 3 / 4`). -/
noncomputable def case1BTCChannels : Fin 1 → IonicChannel (Fin 1) :=
  oneGateLogisticChannel (3 / 4)

/-- Three-dimensional logistic conductance-based witness for a genuine Case-1
Bogdanov–Takens–Cusp point (`I_∞''(0) = 0`, `α_2 = 0`, `β_2 ≠ 0`). -/
noncomputable def case1BTCModel : ConductanceModel (Fin 1) :=
  oneGateLogisticModel (-1 / 20) (9 / 20) (1 / 2) (3 / 4) 16 1 (50 / 3) (3 / 2)

lemma degenerateBTCModel_params :
    degenerateBTCModel.C_M = 1 ∧ degenerateBTCModel.I_app = 7 / 195 ∧
    degenerateBTCModel.g_L = 98 / 195 ∧ degenerateBTCModel.V_L = 0 ∧
    degenerateBTCModel.g_M = 3 / 5 ∧ degenerateBTCModel.V_K = -1 ∧
    (∀ V, degenerateBTCModel.r V = 2) ∧ (∀ V, degenerateBTCModel.tau 0 V = 1) ∧
    (∀ V a, degenerateBTCModel.I_ion V a = (15 / 26) * (1 - V) * a 0) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    oneGateLogisticModel_I_ion_eq _ _ _ _ _ _ _ _⟩

lemma degenerateBTCModel_conductances_pos :
    0 < degenerateBTCModel.C_M ∧ 0 < degenerateBTCModel.g_L ∧ 0 < degenerateBTCModel.g_M ∧
      ∀ i, 0 < (degenerateBTCChannels i).g := by
  refine ⟨?_, ?_, ?_, fun _ ↦ ?_⟩
  · change (0 : ℝ) < 1; norm_num
  · change (0 : ℝ) < 98 / 195; norm_num
  · change (0 : ℝ) < 3 / 5; norm_num
  · change (0 : ℝ) < 15 / 26; norm_num

lemma degenerateBTCModel_smooth_and_pos :
    ContDiff ℝ ⊤ degenerateBTCModel.w_inf ∧ (∀ j, ContDiff ℝ ⊤ (degenerateBTCModel.a_inf j)) ∧
    ContDiff ℝ ⊤ degenerateBTCModel.r ∧ (∀ j, ContDiff ℝ ⊤ (degenerateBTCModel.tau j)) ∧
    (∀ V, 0 < degenerateBTCModel.r V) ∧ (∀ j V, 0 < degenerateBTCModel.tau j V) ∧
    ContDiff ℝ ⊤ (fun x : State (Fin 1) ↦ degenerateBTCModel.I_ion (stateV x) (stateA x)) :=
  oneGateLogisticModel_smooth_and_pos (by norm_num) (by norm_num)

lemma degenerateBTCModel_eval_zero :
    degenerateBTCModel.w_inf 0 = 4 / 9 ∧ deriv degenerateBTCModel.w_inf 0 = 10 / 3 ∧
    deriv (deriv degenerateBTCModel.w_inf) 0 = 5 ∧ degenerateBTCModel.a_inf 0 0 = 2 / 5 ∧
    deriv (degenerateBTCModel.a_inf 0) 0 = 26 / 5 ∧
    deriv (deriv (degenerateBTCModel.a_inf 0)) 0 = 338 / 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change logisticSigmoid (27 / 2) (5 / 4) 0 = 4 / 9; rw [logisticSigmoid_zero]; norm_num
  · change deriv (logisticSigmoid (27 / 2) (5 / 4)) 0 = 10 / 3
    rw [deriv_logisticSigmoid_zero (by norm_num)]; norm_num
  · change deriv (deriv (logisticSigmoid (27 / 2) (5 / 4))) 0 = 5
    rw [deriv2_logisticSigmoid_zero (by norm_num)]; norm_num
  · change logisticSigmoid (65 / 3) (3 / 2) 0 = 2 / 5; rw [logisticSigmoid_zero]; norm_num
  · change deriv (logisticSigmoid (65 / 3) (3 / 2)) 0 = 26 / 5
    rw [deriv_logisticSigmoid_zero (by norm_num)]; norm_num
  · change deriv (deriv (logisticSigmoid (65 / 3) (3 / 2))) 0 = 338 / 15
    rw [deriv2_logisticSigmoid_zero (by norm_num)]; norm_num

lemma degenerateBTCModel_I_inf_zero : degenerateBTCModel.I_inf 0 = 0 := by
  obtain ⟨hw, _, _, ha, _, _⟩ := degenerateBTCModel_eval_zero
  obtain ⟨_, hI, hgL, hVL, hgM, hVK, _, _, hIon⟩ := degenerateBTCModel_params
  rw [ConductanceModel.I_inf_def, ConductanceModel.I_ion_inf_def, hI, hgL, hVL, hgM, hVK, hIon,
    hw, ha]; norm_num

lemma ordinaryBTModel_params :
    ordinaryBTModel.C_M = 1 ∧ ordinaryBTModel.I_app = 0 ∧ ordinaryBTModel.g_L = 1 / 2 ∧
    ordinaryBTModel.V_L = 0 ∧ ordinaryBTModel.g_M = 1 / 2 ∧ ordinaryBTModel.V_K = -1 ∧
    (∀ V, ordinaryBTModel.r V = 2) ∧ (∀ V, ordinaryBTModel.tau 0 V = 1) ∧
    (∀ V a, ordinaryBTModel.I_ion V a = (1 / 2) * (1 - V) * a 0) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    oneGateLogisticModel_I_ion_eq _ _ _ _ _ _ _ _⟩

lemma ordinaryBTModel_conductances_pos :
    0 < ordinaryBTModel.C_M ∧ 0 < ordinaryBTModel.g_L ∧ 0 < ordinaryBTModel.g_M ∧
      ∀ i, 0 < (ordinaryBTChannels i).g := by
  refine ⟨?_, ?_, ?_, fun _ ↦ ?_⟩
  · change (0 : ℝ) < 1; norm_num
  · change (0 : ℝ) < 1 / 2; norm_num
  · change (0 : ℝ) < 1 / 2; norm_num
  · change (0 : ℝ) < 1 / 2; norm_num

lemma ordinaryBTModel_smooth_and_pos :
    ContDiff ℝ ⊤ ordinaryBTModel.w_inf ∧ (∀ j, ContDiff ℝ ⊤ (ordinaryBTModel.a_inf j)) ∧
    ContDiff ℝ ⊤ ordinaryBTModel.r ∧ (∀ j, ContDiff ℝ ⊤ (ordinaryBTModel.tau j)) ∧
    (∀ V, 0 < ordinaryBTModel.r V) ∧ (∀ j V, 0 < ordinaryBTModel.tau j V) ∧
    ContDiff ℝ ⊤ (fun x : State (Fin 1) ↦ ordinaryBTModel.I_ion (stateV x) (stateA x)) :=
  oneGateLogisticModel_smooth_and_pos zero_lt_one zero_lt_one

lemma ordinaryBTModel_eval_zero :
    ordinaryBTModel.w_inf 0 = 1 / 2 ∧ deriv ordinaryBTModel.w_inf 0 = 4 ∧
    deriv (deriv ordinaryBTModel.w_inf) 0 = 0 ∧ ordinaryBTModel.a_inf 0 0 = 1 / 2 ∧
    deriv (ordinaryBTModel.a_inf 0) 0 = 6 ∧
    deriv (deriv (ordinaryBTModel.a_inf 0)) 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change logisticSigmoid 16 1 0 = 1 / 2; rw [logisticSigmoid_zero]; norm_num
  · change deriv (logisticSigmoid 16 1) 0 = 4
    rw [deriv_logisticSigmoid_zero zero_lt_one]; norm_num
  · change deriv (deriv (logisticSigmoid 16 1)) 0 = 0
    rw [deriv2_logisticSigmoid_zero zero_lt_one]; norm_num
  · change logisticSigmoid 24 1 0 = 1 / 2; rw [logisticSigmoid_zero]; norm_num
  · change deriv (logisticSigmoid 24 1) 0 = 6
    rw [deriv_logisticSigmoid_zero zero_lt_one]; norm_num
  · change deriv (deriv (logisticSigmoid 24 1)) 0 = 0
    rw [deriv2_logisticSigmoid_zero zero_lt_one]; norm_num

lemma ordinaryBTModel_I_inf_zero : ordinaryBTModel.I_inf 0 = 0 := by
  obtain ⟨hw, _, _, ha, _, _⟩ := ordinaryBTModel_eval_zero
  obtain ⟨_, hI, hgL, hVL, hgM, hVK, _, _, hIon⟩ := ordinaryBTModel_params
  rw [ConductanceModel.I_inf_def, ConductanceModel.I_ion_inf_def, hI, hgL, hVL, hgM, hVK, hIon,
    hw, ha]; norm_num

lemma case1BTCModel_params :
    case1BTCModel.C_M = 1 ∧ case1BTCModel.I_app = -1 / 20 ∧ case1BTCModel.g_L = 9 / 20 ∧
    case1BTCModel.V_L = 0 ∧ case1BTCModel.g_M = 1 / 2 ∧ case1BTCModel.V_K = -1 ∧
    (∀ V, case1BTCModel.r V = 2) ∧ (∀ V, case1BTCModel.tau 0 V = 1) ∧
    (∀ V a, case1BTCModel.I_ion V a = (3 / 4) * (1 - V) * a 0) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    oneGateLogisticModel_I_ion_eq _ _ _ _ _ _ _ _⟩

lemma case1BTCModel_conductances_pos :
    0 < case1BTCModel.C_M ∧ 0 < case1BTCModel.g_L ∧ 0 < case1BTCModel.g_M ∧
      ∀ i, 0 < (case1BTCChannels i).g := by
  refine ⟨?_, ?_, ?_, fun _ ↦ ?_⟩
  · change (0 : ℝ) < 1; norm_num
  · change (0 : ℝ) < 9 / 20; norm_num
  · change (0 : ℝ) < 1 / 2; norm_num
  · change (0 : ℝ) < 3 / 4; norm_num

lemma case1BTCModel_smooth_and_pos :
    ContDiff ℝ ⊤ case1BTCModel.w_inf ∧ (∀ j, ContDiff ℝ ⊤ (case1BTCModel.a_inf j)) ∧
    ContDiff ℝ ⊤ case1BTCModel.r ∧ (∀ j, ContDiff ℝ ⊤ (case1BTCModel.tau j)) ∧
    (∀ V, 0 < case1BTCModel.r V) ∧ (∀ j V, 0 < case1BTCModel.tau j V) ∧
    ContDiff ℝ ⊤ (fun x : State (Fin 1) ↦ case1BTCModel.I_ion (stateV x) (stateA x)) :=
  oneGateLogisticModel_smooth_and_pos zero_lt_one (by norm_num)

lemma case1BTCModel_eval_zero :
    case1BTCModel.w_inf 0 = 1 / 2 ∧ deriv case1BTCModel.w_inf 0 = 4 ∧
    deriv (deriv case1BTCModel.w_inf) 0 = 0 ∧ case1BTCModel.a_inf 0 0 = 2 / 5 ∧
    deriv (case1BTCModel.a_inf 0) 0 = 4 ∧
    deriv (deriv (case1BTCModel.a_inf 0)) 0 = 40 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change logisticSigmoid 16 1 0 = 1 / 2; rw [logisticSigmoid_zero]; norm_num
  · change deriv (logisticSigmoid 16 1) 0 = 4
    rw [deriv_logisticSigmoid_zero zero_lt_one]; norm_num
  · change deriv (deriv (logisticSigmoid 16 1)) 0 = 0
    rw [deriv2_logisticSigmoid_zero zero_lt_one]; norm_num
  · change logisticSigmoid (50 / 3) (3 / 2) 0 = 2 / 5; rw [logisticSigmoid_zero]; norm_num
  · change deriv (logisticSigmoid (50 / 3) (3 / 2)) 0 = 4
    rw [deriv_logisticSigmoid_zero (by norm_num)]; norm_num
  · change deriv (deriv (logisticSigmoid (50 / 3) (3 / 2))) 0 = 40 / 3
    rw [deriv2_logisticSigmoid_zero (by norm_num)]; norm_num

lemma case1BTCModel_I_inf_zero : case1BTCModel.I_inf 0 = 0 := by
  obtain ⟨hw, _, _, ha, _, _⟩ := case1BTCModel_eval_zero
  obtain ⟨_, hI, hgL, hVL, hgM, hVK, _, _, hIon⟩ := case1BTCModel_params
  rw [ConductanceModel.I_inf_def, ConductanceModel.I_ion_inf_def, hI, hgL, hVL, hgM, hVK, hIon,
    hw, ha]; norm_num

end

end Papers.arxiv_2008_01845
