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

public import Papers.arxiv_2008_01845.BiophysicalExamples
public import Papers.arxiv_2008_01845.BogdanovTakens
public import Papers.arxiv_2008_01845.BogdanovTakensCusp
public import Papers.arxiv_2008_01845.Defs
public import Papers.arxiv_2008_01845.Equilibria
public import Papers.arxiv_2008_01845.Models

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Normal Form Witnesses and Theorem 3.2 Counterexample

Evaluates the second-order bilinear form `G` and normal form coefficients `α₂, β₂` on the
three-dimensional single-gate positive-conductance logistic neuron models from `Models.lean`,
yielding:

## Main declarations

- `oneGate_quadraticMap_zero`, `oneGate_deriv2_I_inf_zero`, `oneGate_kuznetsov_beta2_zero`:
  closed-form second-order map `G(z₁, z₂)`, second derivative `I_∞''(0)`, and intrinsic `β₂`
  formula across all biorthogonal Jordan quadruples and `h₂₀` solutions.
- `ordinaryBTModel_deriv2_I_inf`, `ordinaryBTModel_nondegenerate_BT`:
  intended-domain witness for a non-degenerate ordinary BT point (`α₂ ≠ 0`, `β₂ ≠ 0`).
- `case1BTCModel_deriv2_I_inf`, `case1BTCModel_forall_case1_BTC`, `case1BTCModel_case1_BTC`:
  intended-domain witness for a genuine Case-1 BTC point (`α₂ = 0`, `β₂ ≠ 0`).
- `degenerateBTCModel_deriv2_I_inf`, `degenerateBTCModel_exists_biorthogonal_and_h20`,
  `degenerateBTCModel_alpha2_and_beta2_eq_zero`, `degenerateBTCModel_counterexample_BTCpoint`:
  compiling positive-conductance counterexample to the unpatched `β₂ ≠ 0` claim in Theorem 3.2
  (see `README.md`, Formalization Notes item 3).

## Source correspondence

- `AC_II__R1.tex` (`arXiv:2008.01845v1`): Section 3.1 (Eqs. (18)–(20), Theorem 3.2).

## Formalization notes

Provides the compiling conductance-based counterexample `degenerateBTCModel_counterexample_BTCpoint`
for Theorem 3.2; see `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2008_01845

open scoped Matrix

public section

/-! ### Part 1: Shared Second-Order Map and `β₂` Formula for 3D Single-Gate Models -/

private abbrev pV1 : State (Fin 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx (Fin 1) ↦ ℝ) vIdx

private abbrev pW1 : State (Fin 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx (Fin 1) ↦ ℝ) wIdx

private abbrev pA1 : State (Fin 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx (Fin 1) ↦ ℝ) (aIdx 0)

private lemma hasFDerivAt_stateV1 (x : State (Fin 1)) :
    HasFDerivAt (stateV : State (Fin 1) → ℝ) pV1 x := by
  have hfn : (stateV : State (Fin 1) → ℝ) = ⇑pV1 := by
    funext y; rw [stateV_def]; rfl
  rw [hfn]; exact pV1.hasFDerivAt

private lemma hasFDerivAt_stateW1 (x : State (Fin 1)) :
    HasFDerivAt (stateW : State (Fin 1) → ℝ) pW1 x := by
  have hfn : (stateW : State (Fin 1) → ℝ) = ⇑pW1 := by
    funext y; rw [stateW_def]; rfl
  rw [hfn]; exact pW1.hasFDerivAt

private lemma hasFDerivAt_stateA1 (x : State (Fin 1)) :
    HasFDerivAt (fun y : State (Fin 1) ↦ stateA y 0) pA1 x := by
  have hfn : (fun y : State (Fin 1) ↦ stateA y 0) = ⇑pA1 := by
    funext y; rw [stateA_def]; rfl
  rw [hfn]; exact pA1.hasFDerivAt

private lemma iteratedFDeriv_two_affine_gate {f : ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ⊤ f)
    (proj : State (Fin 1) →L[ℝ] ℝ) (E z₁ z₂ : State (Fin 1)) :
    iteratedFDeriv ℝ 2 (fun x : State (Fin 1) ↦ c * (f (stateV x) - proj x)) E ![z₁, z₂] =
      c * deriv (deriv f) (stateV E) * stateV z₁ * stateV z₂ := by
  have hfderiv : fderiv ℝ (fun x : State (Fin 1) ↦ c * (f (stateV x) - proj x)) =
      fun x ↦ (c * deriv f (stateV x)) • pV1 - c • proj := by
    funext x
    have hdf : HasDerivAt f (deriv f (stateV x)) (stateV x) :=
      (hf.differentiable (by simp)).differentiableAt.hasDerivAt
    have hcomp : HasFDerivAt (fun y : State (Fin 1) ↦ f (stateV y))
        (deriv f (stateV x) • pV1) x :=
      hdf.comp_hasFDerivAt x (hasFDerivAt_stateV1 x)
    have hmul : HasFDerivAt (fun y : State (Fin 1) ↦ c * (f (stateV y) - proj y))
        (c • (deriv f (stateV x) • pV1 - proj)) x :=
      (hcomp.sub proj.hasFDerivAt).const_mul c
    rw [hmul.fderiv]
    ext v
    simp [stateV_def]
    ring
  rw [iteratedFDeriv_two_apply, hfderiv]
  have hdf : Differentiable ℝ (deriv f) := (hf.of_le (by simp)).differentiable_deriv_two
  have hscalar : HasFDerivAt (fun x : State (Fin 1) ↦ c * deriv f (stateV x))
      ((c * deriv (deriv f) (stateV E)) • pV1) E := by
    have h1 : HasDerivAt (deriv f) (deriv (deriv f) (stateV E)) (stateV E) :=
      hdf.differentiableAt.hasDerivAt
    have h2 : HasFDerivAt (fun x : State (Fin 1) ↦ deriv f (stateV x))
        (deriv (deriv f) (stateV E) • pV1) E :=
      h1.comp_hasFDerivAt E (hasFDerivAt_stateV1 E)
    simpa [smul_smul] using h2.const_mul c
  have hclm : HasFDerivAt (fun x : State (Fin 1) ↦ (c * deriv f (stateV x)) • pV1 - c • proj)
      (((c * deriv (deriv f) (stateV E)) • pV1).smulRight pV1) E :=
    (hasFDerivAt_sub_const_iff (c • proj)).mpr (hscalar.smul_const pV1)
  rw [hclm.fderiv]
  simp [stateV_def]

private lemma iteratedFDeriv_two_f1_oneGate (m : ConductanceModel (Fin 1)) (g0 : ℝ)
    (hVL : m.V_L = 0) (hVK : m.V_K = -1)
    (hIon : ∀ V a, m.I_ion V a = g0 * (1 - V) * a 0) (E z₁ z₂ : State (Fin 1)) :
    iteratedFDeriv ℝ 2 m.f1 E ![z₁, z₂] =
      -m.g_M * (stateV z₁ * stateW z₂ + stateW z₁ * stateV z₂) -
        g0 * (stateV z₁ * stateA z₂ 0 + stateA z₁ 0 * stateV z₂) := by
  have hf1_eq : m.f1 = fun x : State (Fin 1) ↦
      m.I_app - m.g_L * stateV x - m.g_M * stateW x * (stateV x + 1) +
        g0 * (1 - stateV x) * stateA x 0 := by
    funext x; rw [ConductanceModel.f1_def, hVL, hVK, hIon]; ring
  let L : State (Fin 1) → (State (Fin 1) →L[ℝ] ℝ) := fun x ↦
    (-m.g_L - m.g_M * stateW x - g0 * stateA x 0) • pV1 +
    (-m.g_M * (stateV x + 1)) • pW1 +
    (g0 * (1 - stateV x)) • pA1
  have hfderiv : fderiv ℝ m.f1 = L := by
    funext x
    rw [hf1_eq]
    have h1 := hasFDerivAt_const (𝕜 := ℝ) m.I_app x
    have h2 := (hasFDerivAt_stateV1 x).const_mul m.g_L
    have h3a := (hasFDerivAt_stateW1 x).const_mul m.g_M
    have h3b := (hasFDerivAt_stateV1 x).add (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x)
    have h3 := h3a.mul h3b
    have h4a := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub (hasFDerivAt_stateV1 x)).const_mul g0
    have h4 := h4a.mul (hasFDerivAt_stateA1 x)
    have hall : HasFDerivAt
        (fun y : State (Fin 1) ↦ m.I_app - m.g_L * stateV y -
          m.g_M * stateW y * (stateV y + 1) + g0 * (1 - stateV y) * stateA y 0) _ x :=
      ((h1.sub h2).sub h3).add h4
    rw [hall.fderiv]
    ext v
    simp [L, stateV_def, stateW_def, stateA_def]
    ring
  rw [iteratedFDeriv_two_apply, hfderiv]
  have hA : HasFDerivAt (fun x : State (Fin 1) ↦ -m.g_L - m.g_M * stateW x - g0 * stateA x 0)
      ((-m.g_M) • pW1 - g0 • pA1) E := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) (-m.g_L) E).sub ((hasFDerivAt_stateW1 E).const_mul m.g_M)
    have h2 := h1.sub ((hasFDerivAt_stateA1 E).const_mul g0)
    convert h2 using 1
    ext v; simp
  have hB : HasFDerivAt (fun x : State (Fin 1) ↦ -m.g_M * (stateV x + 1))
      ((-m.g_M) • pV1) E := by
    have h1 := ((hasFDerivAt_stateV1 E).add (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) E)).const_mul
      (-m.g_M)
    convert h1 using 1
    ext v; simp
  have hC : HasFDerivAt (fun x : State (Fin 1) ↦ g0 * (1 - stateV x))
      ((-g0) • pV1) E := by
    have h1 := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) E).sub (hasFDerivAt_stateV1 E)).const_mul g0
    convert h1 using 1
    ext v; simp
  have hL : HasFDerivAt L
      (((-m.g_M) • pW1 - g0 • pA1).smulRight pV1 +
        ((-m.g_M) • pV1).smulRight pW1 + ((-g0) • pV1).smulRight pA1) E :=
    ((hA.smul_const pV1).add (hB.smul_const pW1)).add (hC.smul_const pA1)
  rw [hL.fderiv]
  simp [stateV_def, stateW_def, stateA_def]
  ring

/-- Exact componentwise evaluation of `G(z₁, z₂) = quadraticMap (E^*) z₁ z₂` at `V^* = 0` for
three-dimensional single-gate models with `C_M = 1`, `V_L = 0`, `V_K = -1`, `r ≡ 2`, `τ₀ ≡ 1`,
and `I_ion(V, a) = g₀ (1 - V) a₀`. -/
theorem oneGate_quadraticMap_zero (m : ConductanceModel (Fin 1)) (g0 : ℝ)
    (hCM : m.C_M = 1) (hVL : m.V_L = 0) (hVK : m.V_K = -1)
    (hr : ∀ V, m.r V = 2) (htau : ∀ V, m.tau 0 V = 1)
    (hIon : ∀ V a, m.I_ion V a = g0 * (1 - V) * a 0)
    (hwC : ContDiff ℝ ⊤ m.w_inf) (haC : ContDiff ℝ ⊤ (m.a_inf 0)) (z₁ z₂ : State (Fin 1)) :
    m.quadraticMap (m.equilibriumState 0) z₁ z₂ =
      mkState
        (-m.g_M * (stateV z₁ * stateW z₂ + stateW z₁ * stateV z₂) -
          g0 * (stateV z₁ * stateA z₂ 0 + stateA z₁ 0 * stateV z₂))
        ((1 / 2 : ℝ) * deriv (deriv m.w_inf) 0 * stateV z₁ * stateV z₂)
        (fun _ ↦ deriv (deriv (m.a_inf 0)) 0 * stateV z₁ * stateV z₂) := by
  funext k
  rw [ConductanceModel.quadraticMap_def]
  dsimp only
  rw [dotProduct_hessianMatrix_mulVec]
  rcases k with ⟨⟩ | (_ | j)
  · have hfn : (fun y : State (Fin 1) ↦ m.vectorField y (Sum.inl ())) = m.f1 := by
      funext y; change m.vectorField y vIdx = m.f1 y; exact m.vectorField_vIdx y
    rw [hfn, mkState_inl]
    exact iteratedFDeriv_two_f1_oneGate m g0 hVL hVK hIon (m.equilibriumState 0) z₁ z₂
  · have hfn : (fun y : State (Fin 1) ↦ m.vectorField y (Sum.inr none)) =
        fun y ↦ (1 / 2 : ℝ) * (m.w_inf (stateV y) - pW1 y) := by
      funext y
      change m.vectorField y wIdx = _
      rw [m.vectorField_wIdx y, ConductanceModel.f2_def, hCM, hr]
      simp [stateW_def]
    rw [hfn, mkState_inr_none, iteratedFDeriv_two_affine_gate (1 / 2 : ℝ) hwC pW1]
    simp
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    have hfn : (fun y : State (Fin 1) ↦ m.vectorField y (Sum.inr (some 0))) =
        fun y ↦ (1 : ℝ) * (m.a_inf 0 (stateV y) - pA1 y) := by
      funext y
      change m.vectorField y (aIdx 0) = _
      rw [m.vectorField_aIdx y 0, ConductanceModel.f3_def, hCM, htau]
      simp [stateA_def]
    rw [hfn, mkState_inr_some, iteratedFDeriv_two_affine_gate (1 : ℝ) haC pA1]
    simp

/-- Exact second derivative `I_∞''(0)` for three-dimensional single-gate models with `V_K = -1`
and `I_ion(V, a) = g₀ (1 - V) a₀`. -/
theorem oneGate_deriv2_I_inf_zero (m : ConductanceModel (Fin 1)) (g0 : ℝ)
    (hVK : m.V_K = -1) (hIon : ∀ V a, m.I_ion V a = g0 * (1 - V) * a 0)
    (hwC : ContDiff ℝ ⊤ m.w_inf) (haC : ContDiff ℝ ⊤ (m.a_inf 0)) :
    deriv (deriv m.I_inf) 0 =
      -2 * m.g_M * deriv m.w_inf 0 - m.g_M * deriv (deriv m.w_inf) 0 -
        2 * g0 * deriv (m.a_inf 0) 0 + g0 * deriv (deriv (m.a_inf 0)) 0 := by
  have hion_eq : m.I_ion_inf = fun V ↦ g0 * (1 - V) * m.a_inf 0 V := by
    funext V; rw [ConductanceModel.I_ion_inf_def, hIon]
  have hion_c2 : ContDiffAt ℝ 2 m.I_ion_inf 0 := by
    rw [hion_eq]
    have hlin : ContDiff ℝ ⊤ (fun V : ℝ ↦ g0 * (1 - V)) :=
      contDiff_const.mul (contDiff_const.sub contDiff_id)
    exact (hlin.mul haC).contDiffAt.of_le (by simp)
  have hd1 : deriv m.I_ion_inf =
      fun V ↦ g0 * (-m.a_inf 0 V + (1 - V) * deriv (m.a_inf 0) V) := by
    funext V
    rw [hion_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ g0 * (1 - t)) (-g0) V := by
      simpa using ((hasDerivAt_const V (1 : ℝ)).sub (hasDerivAt_id V)).const_mul g0
    have h2 : HasDerivAt (m.a_inf 0) (deriv (m.a_inf 0) V) V :=
      (haC.differentiable (by simp)).differentiableAt.hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ ↦ g0 * (1 - t) * m.a_inf 0 t) _ V := h1.mul h2
    rw [hmul.deriv]; ring
  have hd2_ion : deriv (deriv m.I_ion_inf) 0 =
      g0 * (-2 * deriv (m.a_inf 0) 0 + deriv (deriv (m.a_inf 0)) 0) := by
    rw [hd1]
    have ha1 := (haC.differentiable (by simp)).differentiableAt.hasDerivAt (x := (0 : ℝ))
    have hdaD : Differentiable ℝ (deriv (m.a_inf 0)) :=
      (haC.of_le (by simp)).differentiable_deriv_two
    have ha2 := hdaD.differentiableAt.hasDerivAt (x := (0 : ℝ))
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * deriv (m.a_inf 0) t) _ 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul ha2
    have htot : HasDerivAt
        (fun V : ℝ ↦ g0 * (-m.a_inf 0 V + (1 - V) * deriv (m.a_inf 0) V)) _ 0 :=
      (ha1.neg.add h1).const_mul g0
    rw [htot.deriv]; dsimp only [Pi.sub_apply, id_eq]; ring
  rw [m.deriv2_I_inf_eq_param3 (hwC.contDiffAt.of_le (by simp)) hion_c2,
    ConductanceModel.Z1_def, ConductanceModel.Z2_def, hVK, hd2_ion]
  ring

/-- Universal closed-form formula for the mixed normal form coefficient `β₂` on three-dimensional
single-gate models at their ordinary BT point `V^* = 0` when `I_∞''(0) = 0`: for every biorthogonal
length-2 Jordan quadruple `(q₀, q₁, p₀, p₁)` and every solution `h₂₀` of Eq. (19),
`β₂ = (1 / 5) q₀₁ (2 g_M w_∞'(0) + g₀ a₀,∞'(0) + 2 g_M w_∞''(0) - g₀ a₀,∞''(0))`. -/
theorem oneGate_kuznetsov_beta2_zero (m : ConductanceModel (Fin 1)) (g0 : ℝ)
    (hCM : m.C_M = 1) (hVL : m.V_L = 0) (hVK : m.V_K = -1)
    (hr : ∀ V, m.r V = 2) (htau : ∀ V, m.tau 0 V = 1)
    (hIon : ∀ V a, m.I_ion V a = g0 * (1 - V) * a 0)
    (hwC : ContDiff ℝ ⊤ m.w_inf) (haC : ContDiff ℝ ⊤ (m.a_inf 0))
    (hBT : m.IsOrdinaryBTPoint 0)
    (hA : m.jacobianMatrix (m.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' (-m.g_M) (fun _ ↦ g0))
        (Option.elim' (deriv m.w_inf 0 / 2) (fun _ ↦ deriv (m.a_inf 0) 0))
        (Option.elim' (1 / 2) (fun _ ↦ 1)))
    (hP : m.g_M * deriv m.w_inf 0 = 2) (hQ : g0 * deriv (m.a_inf 0) 0 = 3)
    (hD2 : deriv (deriv m.I_inf) 0 = 0)
    {q0 q1 p0 p1 h20 : State (Fin 1)}
    (hJ : IsJordanQuadruple (m.jacobianMatrix (m.equilibriumState 0)) q0 q1 p0 p1)
    (hB : IsBiorthogonal q0 q1 p0 p1)
    (hh : m.jacobianMatrix (m.equilibriumState 0) *ᵥ h20 =
      (2 * m.alpha2 0 q0 p1) • q1 - m.quadraticMap (m.equilibriumState 0) q0 q0) :
    m.beta2 0 q0 q1 p1 h20 =
      (1 / 5 : ℝ) * stateV q0 *
        (2 * m.g_M * deriv m.w_inf 0 + g0 * deriv (m.a_inf 0) 0 +
          2 * m.g_M * deriv (deriv m.w_inf) 0 - g0 * deriv (deriv (m.a_inf 0)) 0) := by
  let A := m.jacobianMatrix (m.equilibriumState 0)
  let u : Option (Fin 1) → ℝ := Option.elim' (-m.g_M) (fun _ ↦ g0)
  let v : Option (Fin 1) → ℝ := Option.elim' (deriv m.w_inf 0 / 2) (fun _ ↦ deriv (m.a_inf 0) 0)
  let d : Option (Fin 1) → ℝ := Option.elim' (1 / 2) (fun _ ↦ 1)
  have hd : ∀ k : Option (Fin 1), d k ≠ 0 := by rintro (_ | j) <;> norm_num [d]
  have hS1 : (-1 : ℝ) + ∑ k : Option (Fin 1), u k * v k / d k = 0 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, u, v, d, Option.elim'_none, Option.elim'_some]
    linear_combination -hP + hQ
  have hS2 : (1 : ℝ) + ∑ k : Option (Fin 1), u k * v k / (d k) ^ 2 = 0 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, u, v, d, Option.elim'_none, Option.elim'_some]
    linear_combination -2 * hP + hQ
  have hS3 : ∑ k : Option (Fin 1), u k * v k / (d k) ^ 3 = -5 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, u, v, d, Option.elim'_none, Option.elim'_some]
    linear_combination -4 * hP + hQ
  have hS4 : ∑ k : Option (Fin 1), u k * v k / (d k) ^ 4 = -13 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, u, v, d, Option.elim'_none, Option.elim'_some]
    linear_combination -8 * hP + hQ
  let q0₀ := q0Arrow v d 1
  let q1₀ := q1Arrow v d 1 0
  let p1₀ := p1Arrow u d (1 / 5)
  let p0₀ := p0Arrow u d (1 / 5) (13 / 25)
  have hJ₀ : IsJordanQuadruple A q0₀ q1₀ p0₀ p1₀ := by
    rw [isJordanQuadruple_iff]
    change q0₀ ≠ 0 ∧ p1₀ ≠ 0 ∧ _
    rw [show A = arrowMatrix (-1) u v d from hA]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hv := congrArg stateV h0
      rw [show stateV q0₀ = 1 from stateV_q0Arrow v d 1, stateV_def, Pi.zero_apply] at hv
      norm_num at hv
    · intro h0
      have hv := congrArg stateV h0
      rw [show stateV p1₀ = 1 / 5 from stateV_p1Arrow u d (1 / 5), stateV_def, Pi.zero_apply] at hv
      norm_num at hv
    · exact (arrowMatrix_mulVec_eq_zero_iff (-1) u v d hd q0₀).mpr
        ⟨by simp [q0₀], by rw [stateV_q0Arrow, hS1, mul_zero]⟩
    · exact (arrowMatrix_mulVec_eq_q0_iff (-1) u v d hd hS1 1 q1₀).mpr
        ⟨by simp [q1₀], by rw [hS2, mul_zero]⟩
    · exact (arrowMatrix_transpose_mulVec_eq_zero_iff (-1) u v d hd p1₀).mpr
        ⟨by simp [p1₀], by rw [stateV_p1Arrow, hS1, mul_zero]⟩
    · exact (arrowMatrix_transpose_mulVec_eq_p1_iff (-1) u v d hd hS1 (1 / 5) p0₀).mpr
        ⟨by simp [p0₀], by rw [hS2, mul_zero]⟩
  have hB₀ : IsBiorthogonal q0₀ q1₀ p0₀ p1₀ := by
    rw [isBiorthogonal_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dotProduct_p0Arrow_q0Arrow u v d hS2, hS3]; norm_num
    · rw [dotProduct_p0Arrow_q1Arrow u v d hS2, hS3, hS4]; norm_num
    · rw [dotProduct_p1Arrow_q0Arrow u v d hS2]
    · rw [dotProduct_p1Arrow_q1Arrow u v d hS2, hS3]; norm_num
  have hker := ((m.isOrdinaryBTPoint_iff 0).mp hBT).2.2
  obtain ⟨_, hp1₀_ne, _, _, hAp1₀, hAp0₀⟩ := (isJordanQuadruple_iff _ _ _ _ _).mp hJ₀
  obtain ⟨_, hB₀01, _, hB₀11⟩ := (isBiorthogonal_iff _ _ _ _).mp hB₀
  obtain ⟨h20₀, hh₀⟩ := m.exists_h20_solution 0 hker hAp1₀ hp1₀_ne hB₀11
  have hI_diff : DifferentiableAt ℝ (fun x : State (Fin 1) ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState 0) := by
    have hfn : (fun x : State (Fin 1) ↦ m.I_ion (stateV x) (stateA x)) =
        fun x ↦ g0 * (1 - stateV x) * stateA x 0 := funext fun x ↦ hIon _ _
    rw [hfn]
    exact (((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) _).sub (hasFDerivAt_stateV1 _)).const_mul g0).mul
      (hasFDerivAt_stateA1 _) |>.differentiableAt
  have hcov := (m.beta2_covariant_of_biorthogonal_jordanQuadruple hBT
    (by rw [hCM]; norm_num) ((hwC.differentiable (by simp)).differentiableAt)
    (by have : m.r = fun _ ↦ 2 := funext hr; rw [this]; exact differentiableAt_const _)
    (by rw [hr]; norm_num)
    (fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0
                exact (haC.differentiable (by simp)).differentiableAt)
    (fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0
                have : m.tau 0 = fun _ ↦ 1 := funext htau
                rw [this]; exact differentiableAt_const _)
    (fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; rw [htau]; norm_num)
    hI_diff hJ₀ hB₀ hh₀ hJ hB hh).1
  have hq0₀V : stateV q0₀ = 1 := stateV_q0Arrow v d 1
  rw [hcov, hq0₀V, div_one, m.beta2_eq_kuznetsov 0 hAp0₀ hh₀ (Or.inl hB₀01)]
  rw [oneGate_quadraticMap_zero m g0 hCM hVL hVK hr htau hIon hwC haC q0₀ q1₀,
    oneGate_quadraticMap_zero m g0 hCM hVL hVK hr htau hIon hwC haC q0₀ q0₀]
  have hdot1 : dotProduct p1₀
      (mkState (-m.g_M * (stateV q0₀ * stateW q1₀ + stateW q0₀ * stateV q1₀) -
          g0 * (stateV q0₀ * stateA q1₀ 0 + stateA q0₀ 0 * stateV q1₀))
        ((1 / 2 : ℝ) * deriv (deriv m.w_inf) 0 * stateV q0₀ * stateV q1₀)
        (fun _ ↦ deriv (deriv (m.a_inf 0)) 0 * stateV q0₀ * stateV q1₀)) =
      (1 / 5 : ℝ) * (2 * m.g_M * deriv m.w_inf 0 + g0 * deriv (m.a_inf 0) 0) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_option,
      mkState_inl, mkState_inr_none, mkState_inr_some,
      stateV_def, stateW_def, stateA_def, vIdx_def, wIdx_def, aIdx_def,
      q0₀, q1₀, p1₀, q0Arrow_inl, q0Arrow_inr, q1Arrow_inl, q1Arrow_inr, p1Arrow_inl, p1Arrow_inr,
      u, v, d, Option.elim'_none, Option.elim'_some]
    ring
  have hdot0 : dotProduct p0₀
      (mkState (-m.g_M * (stateV q0₀ * stateW q0₀ + stateW q0₀ * stateV q0₀) -
          g0 * (stateV q0₀ * stateA q0₀ 0 + stateA q0₀ 0 * stateV q0₀))
        ((1 / 2 : ℝ) * deriv (deriv m.w_inf) 0 * stateV q0₀ * stateV q0₀)
        (fun _ ↦ deriv (deriv (m.a_inf 0)) 0 * stateV q0₀ * stateV q0₀)) =
      (13 / 25 : ℝ) * (-2 * m.g_M * deriv m.w_inf 0 - m.g_M * deriv (deriv m.w_inf) 0 -
          2 * g0 * deriv (m.a_inf 0) 0 + g0 * deriv (deriv (m.a_inf 0)) 0) +
      (1 / 5 : ℝ) * (2 * m.g_M * deriv (deriv m.w_inf) 0 - g0 * deriv (deriv (m.a_inf 0)) 0) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_option,
      mkState_inl, mkState_inr_none, mkState_inr_some,
      stateV_def, stateW_def, stateA_def, vIdx_def, wIdx_def, aIdx_def,
      q0₀, p0₀, q0Arrow_inl, q0Arrow_inr, p0Arrow_inl, p0Arrow_inr,
      u, v, d, Option.elim'_none, Option.elim'_some]
    ring
  rw [hdot1, hdot0, ← oneGate_deriv2_I_inf_zero m g0 hVK hIon hwC haC, hD2]
  ring

/-! ### Part 2: Non-Degenerate Ordinary BT Witness (`ordinaryBTModel`) -/

/-- Exact second derivative `I_∞''(0) = -10` for `ordinaryBTModel`. -/
theorem ordinaryBTModel_deriv2_I_inf : deriv (deriv ordinaryBTModel.I_inf) 0 = -10 := by
  obtain ⟨_, _, _, hVL, hgM, hVK, _, _, hIon⟩ := ordinaryBTModel_params
  obtain ⟨hwC, haC, _, _, _, _, _⟩ := ordinaryBTModel_smooth_and_pos
  obtain ⟨_, hdw0, hd2w0, _, hda0, hd2a0⟩ := ordinaryBTModel_eval_zero
  rw [oneGate_deriv2_I_inf_zero ordinaryBTModel (1 / 2) hVK hIon hwC (haC 0),
    hgM, hdw0, hd2w0, hda0, hd2a0]
  norm_num

/-- Intended-domain witness for a non-degenerate ordinary Bogdanov–Takens point:
`ordinaryBTModel` has an ordinary BT point at `V^* = 0` admitting a biorthogonal length-2 Jordan
quadruple and solution `h₂₀` with both `α₂ ≠ 0` and `β₂ ≠ 0` (specifically `α₂ = -1` and
`β₂ = 7 / 5` for the normalized quadruple with `q₀₁ = 1, q₁₁ = 0`). -/
theorem ordinaryBTModel_nondegenerate_BT :
    let A := ordinaryBTModel.jacobianMatrix (ordinaryBTModel.equilibriumState 0)
    ordinaryBTModel.IsOrdinaryBTPoint 0 ∧
    ∃ q0 q1 p0 p1 h20,
      IsJordanQuadruple A q0 q1 p0 p1 ∧ IsBiorthogonal q0 q1 p0 p1 ∧
      A *ᵥ h20 = (2 * ordinaryBTModel.alpha2 0 q0 p1) • q1 -
        ordinaryBTModel.quadraticMap (ordinaryBTModel.equilibriumState 0) q0 q0 ∧
      ordinaryBTModel.alpha2 0 q0 p1 ≠ 0 ∧ ordinaryBTModel.beta2 0 q0 q1 p1 h20 ≠ 0 := by
  intro A
  refine ⟨ordinaryBTModel_isOrdinaryBTPoint, ?_⟩
  obtain ⟨hCM, _, _, hVL, hgM, hVK, hr, htau, hIon⟩ := ordinaryBTModel_params
  obtain ⟨hwC, haC, hrC, htauC, hrpos, htaupos, hIC⟩ := ordinaryBTModel_smooth_and_pos
  obtain ⟨_, hdw0, hd2w0, _, hda0, hd2a0⟩ := ordinaryBTModel_eval_zero
  let u : Option (Fin 1) → ℝ := Option.elim' (-1 / 2) (fun _ ↦ 1 / 2)
  let v : Option (Fin 1) → ℝ := Option.elim' 2 (fun _ ↦ 6)
  let d : Option (Fin 1) → ℝ := Option.elim' (1 / 2) (fun _ ↦ 1)
  have hd : ∀ k : Option (Fin 1), d k ≠ 0 := by rintro (_ | j) <;> norm_num [d]
  have hS1 : (-1 : ℝ) + ∑ k : Option (Fin 1), u k * v k / d k = 0 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, u, v, d, Option.elim'_none, Option.elim'_some]
    norm_num
  have hS2 : (1 : ℝ) + ∑ k : Option (Fin 1), u k * v k / (d k) ^ 2 = 0 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, u, v, d, Option.elim'_none, Option.elim'_some]
    norm_num
  have hS3 : ∑ k : Option (Fin 1), u k * v k / (d k) ^ 3 = -5 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, u, v, d, Option.elim'_none, Option.elim'_some]
    norm_num
  have hS4 : ∑ k : Option (Fin 1), u k * v k / (d k) ^ 4 = -13 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, u, v, d, Option.elim'_none, Option.elim'_some]
    norm_num
  let q0 := q0Arrow v d 1
  let q1 := q1Arrow v d 1 0
  let p1 := p1Arrow u d (1 / 5)
  let p0 := p0Arrow u d (1 / 5) (13 / 25)
  have hJ : IsJordanQuadruple A q0 q1 p0 p1 := by
    rw [isJordanQuadruple_iff]
    change q0 ≠ 0 ∧ p1 ≠ 0 ∧ _
    rw [show A = arrowMatrix (-1) u v d from ordinaryBTModel_jacobianMatrix_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hv := congrArg stateV h0
      rw [show stateV q0 = 1 from stateV_q0Arrow v d 1, stateV_def, Pi.zero_apply] at hv
      norm_num at hv
    · intro h0
      have hv := congrArg stateV h0
      rw [show stateV p1 = 1 / 5 from stateV_p1Arrow u d (1 / 5), stateV_def, Pi.zero_apply] at hv
      norm_num at hv
    · exact (arrowMatrix_mulVec_eq_zero_iff (-1) u v d hd q0).mpr
        ⟨by simp [q0], by rw [stateV_q0Arrow, hS1, mul_zero]⟩
    · exact (arrowMatrix_mulVec_eq_q0_iff (-1) u v d hd hS1 1 q1).mpr
        ⟨by simp [q1], by rw [hS2, mul_zero]⟩
    · exact (arrowMatrix_transpose_mulVec_eq_zero_iff (-1) u v d hd p1).mpr
        ⟨by simp [p1], by rw [stateV_p1Arrow, hS1, mul_zero]⟩
    · exact (arrowMatrix_transpose_mulVec_eq_p1_iff (-1) u v d hd hS1 (1 / 5) p0).mpr
        ⟨by simp [p0], by rw [hS2, mul_zero]⟩
  have hB : IsBiorthogonal q0 q1 p0 p1 := by
    rw [isBiorthogonal_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dotProduct_p0Arrow_q0Arrow u v d hS2, hS3]; norm_num
    · rw [dotProduct_p0Arrow_q1Arrow u v d hS2, hS3, hS4]; norm_num
    · rw [dotProduct_p1Arrow_q0Arrow u v d hS2]
    · rw [dotProduct_p1Arrow_q1Arrow u v d hS2, hS3]; norm_num
  have hker := ((ordinaryBTModel.isOrdinaryBTPoint_iff 0).mp ordinaryBTModel_isOrdinaryBTPoint).2.2
  obtain ⟨hq0_ne, hp1_ne, hAq0, _, hAp1, hAp0⟩ := (isJordanQuadruple_iff _ _ _ _ _).mp hJ
  obtain ⟨_, hB01, _, hB11⟩ := (isBiorthogonal_iff _ _ _ _).mp hB
  obtain ⟨h20, hh⟩ := ordinaryBTModel.exists_h20_solution 0 hker hAp1 hp1_ne hB11
  refine ⟨q0, q1, p0, p1, h20, hJ, hB, hh, ?_, ?_⟩
  · have hα := ordinaryBTModel.alpha2_eq (by rw [hCM]; norm_num) (hwC.contDiffAt.of_le (by simp))
      (hrC.contDiffAt.of_le (by simp)) (hrpos 0).ne'
      (fun j ↦ (haC j).contDiffAt.of_le (by simp))
      (fun j ↦ (htauC j).contDiffAt.of_le (by simp)) (fun j ↦ (htaupos j 0).ne')
      (hIC.contDiffAt.of_le (by simp)) hAq0 hAp1
    rw [hα, ordinaryBTModel_deriv2_I_inf]
    simp only [q0, p1, stateV_q0Arrow, stateV_p1Arrow]
    norm_num
  · rw [ordinaryBTModel.beta2_eq_kuznetsov 0 hAp0 hh (Or.inl hB01),
      oneGate_quadraticMap_zero ordinaryBTModel (1 / 2) hCM hVL hVK hr htau hIon hwC (haC 0) q0 q1,
      oneGate_quadraticMap_zero ordinaryBTModel (1 / 2) hCM hVL hVK hr htau hIon hwC (haC 0) q0 q0]
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_option,
      mkState_inl, mkState_inr_none, mkState_inr_some,
      stateV_def, stateW_def, stateA_def, vIdx_def, wIdx_def, aIdx_def,
      q0, q1, p0, p1, q0Arrow_inl, q0Arrow_inr, q1Arrow_inl, q1Arrow_inr,
      p0Arrow_inl, p0Arrow_inr, p1Arrow_inl, p1Arrow_inr,
      u, v, d, Option.elim'_none, Option.elim'_some, hgM, hd2w0, hd2a0]
    norm_num

/-! ### Part 3: Genuine Case-1 BTC Witness (`case1BTCModel`) -/

/-- Exact second derivative `I_∞''(0) = 0` for `case1BTCModel`. -/
theorem case1BTCModel_deriv2_I_inf : deriv (deriv case1BTCModel.I_inf) 0 = 0 := by
  obtain ⟨_, _, _, _, hgM, hVK, _, _, hIon⟩ := case1BTCModel_params
  obtain ⟨hwC, haC, _, _, _, _, _⟩ := case1BTCModel_smooth_and_pos
  obtain ⟨_, hdw0, hd2w0, _, hda0, hd2a0⟩ := case1BTCModel_eval_zero
  rw [oneGate_deriv2_I_inf_zero case1BTCModel (3 / 4) hVK hIon hwC (haC 0),
    hgM, hdw0, hd2w0, hda0, hd2a0]
  norm_num

/-- At the ordinary BT point `V^* = 0` of `case1BTCModel`, every biorthogonal length-2 Jordan
quadruple and every solution `h₂₀` of Eq. (19) satisfies `α₂ = 0` and `β₂ ≠ 0`. -/
theorem case1BTCModel_forall_case1_BTC
    {q0 q1 p0 p1 h20 : State (Fin 1)}
    (hJ : IsJordanQuadruple (case1BTCModel.jacobianMatrix (case1BTCModel.equilibriumState 0))
      q0 q1 p0 p1)
    (hB : IsBiorthogonal q0 q1 p0 p1)
    (hh : case1BTCModel.jacobianMatrix (case1BTCModel.equilibriumState 0) *ᵥ h20 =
      (2 * case1BTCModel.alpha2 0 q0 p1) • q1 -
        case1BTCModel.quadraticMap (case1BTCModel.equilibriumState 0) q0 q0) :
    case1BTCModel.alpha2 0 q0 p1 = 0 ∧ case1BTCModel.beta2 0 q0 q1 p1 h20 ≠ 0 := by
  obtain ⟨hCM, _, _, hVL, hgM, hVK, hr, htau, hIon⟩ := case1BTCModel_params
  obtain ⟨hwC, haC, hrC, htauC, hrpos, htaupos, hIC⟩ := case1BTCModel_smooth_and_pos
  obtain ⟨_, hdw0, hd2w0, _, hda0, hd2a0⟩ := case1BTCModel_eval_zero
  obtain ⟨hq0_ne, hp1_ne, hAq0, _, hAp1, _⟩ := (isJordanQuadruple_iff _ _ _ _ _).mp hJ
  have hα : case1BTCModel.alpha2 0 q0 p1 = 0 :=
    (case1BTCModel.alpha2_eq_zero_iff (by rw [hCM]; norm_num) (hwC.contDiffAt.of_le (by simp))
      (hrC.contDiffAt.of_le (by simp)) (hrpos 0).ne'
      (fun j ↦ (haC j).contDiffAt.of_le (by simp))
      (fun j ↦ (htauC j).contDiffAt.of_le (by simp)) (fun j ↦ (htaupos j 0).ne')
      (hIC.contDiffAt.of_le (by simp)) hAq0 hq0_ne hAp1 hp1_ne).mpr case1BTCModel_deriv2_I_inf
  have hA : case1BTCModel.jacobianMatrix (case1BTCModel.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' (-case1BTCModel.g_M) (fun _ ↦ 3 / 4))
        (Option.elim' (deriv case1BTCModel.w_inf 0 / 2) (fun _ ↦ deriv (case1BTCModel.a_inf 0) 0))
        (Option.elim' (1 / 2) (fun _ ↦ 1)) := by
    rw [case1BTCModel_jacobianMatrix_zero, hgM, hdw0, hda0]
    congr 1 <;> funext k <;> rcases k with _ | j <;> norm_num
  have hβ := oneGate_kuznetsov_beta2_zero case1BTCModel (3 / 4) hCM hVL hVK hr htau hIon hwC
    (haC 0) case1BTCModel_isOrdinaryBTPoint hA (by rw [hgM, hdw0]; norm_num)
    (by rw [hda0]; norm_num) case1BTCModel_deriv2_I_inf hJ hB hh
  have hq0V : stateV q0 ≠ 0 :=
    case1BTCModel.stateV_ne_zero_of_jacobianMatrix_mulVec_eq_zero (by rw [hCM]; norm_num)
      ((hwC.differentiable (by simp)).differentiableAt)
      ((hrC.differentiable (by simp)).differentiableAt) (hrpos 0).ne'
      (fun j ↦ ((haC j).differentiable (by simp)).differentiableAt)
      (fun j ↦ ((htauC j).differentiable (by simp)).differentiableAt)
      (fun j ↦ (htaupos j 0).ne') ((hIC.differentiable (by simp)).differentiableAt) hAq0 hq0_ne
  refine ⟨hα, ?_⟩
  rw [hβ, hgM, hdw0, hd2w0, hda0, hd2a0]
  intro h0
  apply hq0V
  linarith

/-- Intended-domain witness for a genuine Case-1 Bogdanov–Takens–Cusp point (`α₂ = 0`, `β₂ ≠ 0`)
satisfying all hypotheses of repaired Theorem 3.2. -/
theorem case1BTCModel_case1_BTC :
    let A := case1BTCModel.jacobianMatrix (case1BTCModel.equilibriumState 0)
    case1BTCModel.IsOrdinaryBTPoint 0 ∧ deriv (deriv case1BTCModel.I_inf) 0 = 0 ∧
    ∃ q0 q1 p0 p1 h20,
      IsJordanQuadruple A q0 q1 p0 p1 ∧ IsBiorthogonal q0 q1 p0 p1 ∧
      A *ᵥ h20 = (2 * case1BTCModel.alpha2 0 q0 p1) • q1 -
        case1BTCModel.quadraticMap (case1BTCModel.equilibriumState 0) q0 q0 ∧
      case1BTCModel.alpha2 0 q0 p1 = 0 ∧ case1BTCModel.beta2 0 q0 q1 p1 h20 ≠ 0 := by
  intro A
  obtain ⟨hCM, _, _, _, _, _, _, _, _⟩ := case1BTCModel_params
  obtain ⟨hwC, haC, hrC, htauC, hrpos, htaupos, hIC⟩ := case1BTCModel_smooth_and_pos
  obtain ⟨q0, q1, p0, p1, h20, hJ, hB, hh⟩ :=
    (case1BTCModel.theorem_BTCpoint 0 case1BTCModel_isOrdinaryBTPoint (by rw [hCM]; norm_num)
      (hwC.contDiffAt.of_le (by simp)) (hrC.contDiffAt.of_le (by simp)) (hrpos 0).ne'
      (fun j ↦ (haC j).contDiffAt.of_le (by simp))
      (fun j ↦ (htauC j).contDiffAt.of_le (by simp)) (fun j ↦ (htaupos j 0).ne')
      (hIC.contDiffAt.of_le (by simp))).1
  obtain ⟨hα, hβ⟩ := case1BTCModel_forall_case1_BTC hJ hB hh
  exact ⟨case1BTCModel_isOrdinaryBTPoint, case1BTCModel_deriv2_I_inf,
    q0, q1, p0, p1, h20, hJ, hB, hh, hα, hβ⟩

/-! ### Part 4: Compiling Counterexample to Unpatched Theorem 3.2 (`degenerateBTCModel`) -/

/-- Exact second derivative `I_∞''(0) = 0` for `degenerateBTCModel`. -/
theorem degenerateBTCModel_deriv2_I_inf : deriv (deriv degenerateBTCModel.I_inf) 0 = 0 := by
  obtain ⟨_, _, _, _, hgM, hVK, _, _, hIon⟩ := degenerateBTCModel_params
  obtain ⟨hwC, haC, _, _, _, _, _⟩ := degenerateBTCModel_smooth_and_pos
  obtain ⟨_, hdw0, hd2w0, _, hda0, hd2a0⟩ := degenerateBTCModel_eval_zero
  rw [oneGate_deriv2_I_inf_zero degenerateBTCModel (15 / 26) hVK hIon hwC (haC 0),
    hgM, hdw0, hd2w0, hda0, hd2a0]
  norm_num

/-- `degenerateBTCModel` admits a biorthogonal length-2 Jordan quadruple and a solution `h₂₀` of
Eq. (19) at its ordinary BT point `V^* = 0`. -/
theorem degenerateBTCModel_exists_biorthogonal_and_h20 :
    let A := degenerateBTCModel.jacobianMatrix (degenerateBTCModel.equilibriumState 0)
    ∃ q0 q1 p0 p1 h20,
      IsJordanQuadruple A q0 q1 p0 p1 ∧ IsBiorthogonal q0 q1 p0 p1 ∧
      A *ᵥ h20 = (2 * degenerateBTCModel.alpha2 0 q0 p1) • q1 -
        degenerateBTCModel.quadraticMap (degenerateBTCModel.equilibriumState 0) q0 q0 := by
  obtain ⟨hCM, _, _, _, _, _, _, _, _⟩ := degenerateBTCModel_params
  obtain ⟨hwC, haC, hrC, htauC, hrpos, htaupos, hIC⟩ := degenerateBTCModel_smooth_and_pos
  exact (degenerateBTCModel.theorem_BTCpoint 0 degenerateBTCModel_isOrdinaryBTPoint
    (by rw [hCM]; norm_num) (hwC.contDiffAt.of_le (by simp)) (hrC.contDiffAt.of_le (by simp))
    (hrpos 0).ne' (fun j ↦ (haC j).contDiffAt.of_le (by simp))
    (fun j ↦ (htauC j).contDiffAt.of_le (by simp)) (fun j ↦ (htaupos j 0).ne')
    (hIC.contDiffAt.of_le (by simp))).1

/-- At the ordinary BT point `V^* = 0` of `degenerateBTCModel` (where `I_∞''(0) = 0`), **every**
biorthogonal length-2 Jordan quadruple and **every** solution `h₂₀` of Eq. (19) gives both
`α₂ = 0` and `β₂ = 0`. -/
theorem degenerateBTCModel_alpha2_and_beta2_eq_zero
    {q0 q1 p0 p1 h20 : State (Fin 1)}
    (hJ : IsJordanQuadruple
      (degenerateBTCModel.jacobianMatrix (degenerateBTCModel.equilibriumState 0)) q0 q1 p0 p1)
    (hB : IsBiorthogonal q0 q1 p0 p1)
    (hh : degenerateBTCModel.jacobianMatrix (degenerateBTCModel.equilibriumState 0) *ᵥ h20 =
      (2 * degenerateBTCModel.alpha2 0 q0 p1) • q1 -
        degenerateBTCModel.quadraticMap (degenerateBTCModel.equilibriumState 0) q0 q0) :
    degenerateBTCModel.alpha2 0 q0 p1 = 0 ∧ degenerateBTCModel.beta2 0 q0 q1 p1 h20 = 0 := by
  obtain ⟨hCM, _, _, hVL, hgM, hVK, hr, htau, hIon⟩ := degenerateBTCModel_params
  obtain ⟨hwC, haC, hrC, htauC, hrpos, htaupos, hIC⟩ := degenerateBTCModel_smooth_and_pos
  obtain ⟨_, hdw0, hd2w0, _, hda0, hd2a0⟩ := degenerateBTCModel_eval_zero
  obtain ⟨hq0_ne, hp1_ne, hAq0, _, hAp1, _⟩ := (isJordanQuadruple_iff _ _ _ _ _).mp hJ
  have hα : degenerateBTCModel.alpha2 0 q0 p1 = 0 :=
    (degenerateBTCModel.alpha2_eq_zero_iff (by rw [hCM]; norm_num)
      (hwC.contDiffAt.of_le (by simp)) (hrC.contDiffAt.of_le (by simp)) (hrpos 0).ne'
      (fun j ↦ (haC j).contDiffAt.of_le (by simp))
      (fun j ↦ (htauC j).contDiffAt.of_le (by simp)) (fun j ↦ (htaupos j 0).ne')
      (hIC.contDiffAt.of_le (by simp)) hAq0 hq0_ne hAp1 hp1_ne).mpr degenerateBTCModel_deriv2_I_inf
  have hA : degenerateBTCModel.jacobianMatrix (degenerateBTCModel.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' (-degenerateBTCModel.g_M) (fun _ ↦ 15 / 26))
        (Option.elim' (deriv degenerateBTCModel.w_inf 0 / 2)
          (fun _ ↦ deriv (degenerateBTCModel.a_inf 0) 0))
        (Option.elim' (1 / 2) (fun _ ↦ 1)) := by
    rw [degenerateBTCModel_jacobianMatrix_zero, hgM, hdw0, hda0]
    congr 1 <;> funext k <;> rcases k with _ | j <;> norm_num
  have hβ := oneGate_kuznetsov_beta2_zero degenerateBTCModel (15 / 26) hCM hVL hVK hr htau hIon
    hwC (haC 0) degenerateBTCModel_isOrdinaryBTPoint hA (by rw [hgM, hdw0]; norm_num)
    (by rw [hda0]; norm_num) degenerateBTCModel_deriv2_I_inf hJ hB hh
  refine ⟨hα, ?_⟩
  rw [hβ, hgM, hdw0, hd2w0, hda0, hd2a0]
  ring

/-- Bundled compiling counterexample to the unpatched `β₂ ≠ 0` conclusion of Theorem 3.2:
`degenerateBTCModel` satisfies all standing assumptions of Section 2 (strictly positive
conductances, constant positive time constants, strictly increasing `C^∞` logistic activations in
`(0, 1)`), has an ordinary Bogdanov–Takens point at `V^* = 0` (characteristic polynomial
`λ² (λ + 5/2)`), satisfies `I_∞''(0) = 0`, admits biorthogonal Jordan quadruples and solutions
`h₂₀`, and yet yields `α₂ = 0` and `β₂ = 0` for every biorthogonal quadruple and every `h₂₀`. -/
theorem degenerateBTCModel_counterexample_BTCpoint :
    let A := degenerateBTCModel.jacobianMatrix (degenerateBTCModel.equilibriumState 0)
    degenerateBTCModel.IsOrdinaryBTPoint 0 ∧
    deriv (deriv degenerateBTCModel.I_inf) 0 = 0 ∧
    (∃ q0 q1 p0 p1 h20,
      IsJordanQuadruple A q0 q1 p0 p1 ∧ IsBiorthogonal q0 q1 p0 p1 ∧
      A *ᵥ h20 = (2 * degenerateBTCModel.alpha2 0 q0 p1) • q1 -
        degenerateBTCModel.quadraticMap (degenerateBTCModel.equilibriumState 0) q0 q0) ∧
    (∀ q0 q1 p0 p1 h20,
      IsJordanQuadruple A q0 q1 p0 p1 → IsBiorthogonal q0 q1 p0 p1 →
      A *ᵥ h20 = (2 * degenerateBTCModel.alpha2 0 q0 p1) • q1 -
        degenerateBTCModel.quadraticMap (degenerateBTCModel.equilibriumState 0) q0 q0 →
      degenerateBTCModel.alpha2 0 q0 p1 = 0 ∧ degenerateBTCModel.beta2 0 q0 q1 p1 h20 = 0) :=
  ⟨degenerateBTCModel_isOrdinaryBTPoint, degenerateBTCModel_deriv2_I_inf,
    degenerateBTCModel_exists_biorthogonal_and_h20,
    fun _ _ _ _ _ hJ hB hh ↦ degenerateBTCModel_alpha2_and_beta2_eq_zero hJ hB hh⟩

end

end Papers.arxiv_2008_01845
