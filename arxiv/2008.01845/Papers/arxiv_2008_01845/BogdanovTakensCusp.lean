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

public import Papers.arxiv_2008_01845.Defs
public import Papers.arxiv_2008_01845.BogdanovTakens
public import Papers.arxiv_2008_01845.Equilibria

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bogdanov–Takens–Cusp Bifurcation, Normal Form Coefficients, and Parameter Bridges

Formalizes Section 3.1 (Theorem 3.2, normal form coefficients `α₂, β₂`, Fredholm solvability of
Eq. (19), and invariance of `β₂`) and bridges Section 4 (algebraic parameterizations of BT and BTC
points) to Sections 3 and 3.1 of `arXiv:2008.01845v1`
(`AC_II__R1.tex`, lines 496–588 and 627–674).

## Main declarations

- `dotProduct_hessianMatrix_mulVec`, `ConductanceModel.quadraticMap_eq_iteratedFDeriv`,
  `ConductanceModel.contDiffAt_equilibriumState`, `ConductanceModel.contDiffAt_I_ion_inf`,
  `ConductanceModel.contDiffAt_vectorField_of_components`,
  `ConductanceModel.deriv_equilibriumState`,
  `ConductanceModel.second_deriv_vectorField_comp_equilibriumState`:
  Hessian–`iteratedFDeriv` identification and second-order chain rule along the steady-state curve
  `V ↦ (V, w_∞(V), a_∞(V))` for arbitrary `C²` ionic currents `I_ion`.
- `ConductanceModel.q0_eq_smul_deriv_equilibriumState`,
  `ConductanceModel.dotProduct_p1_quadraticMap_q0_q0`,
  `ConductanceModel.alpha2_eq`, `ConductanceModel.alpha2_eq_zero_iff`:
  exact normal form formula `α₂ = (1/2) p₁₁ q₀₁² I_∞''(V^*)` and `α₂ = 0 ↔ I_∞''(V^*) = 0`.
- `exists_mulVec_eq_of_dotProduct_ker_transpose_eq_zero`,
  `ConductanceModel.exists_h20_solution`, `ConductanceModel.h20_solution_infinitely_many`,
  `ConductanceModel.dotProduct_p1_h20_eq`, `ConductanceModel.beta2_eq_kuznetsov`,
  `ConductanceModel.beta2_invariant_under_h20`,
  `ConductanceModel.beta2_symmetry_when_alpha2_zero`,
  `ConductanceModel.beta2_covariant_of_biorthogonal_jordanQuadruple`,
  `ConductanceModel.theorem_BTCpoint`:
  finite-dimensional Fredholm solvability of Eq. (19), complete invariance of `β₂` across all
  solutions `h₂₀`, Kuznetsov formula and covariance under the biorthogonal Jordan quadruple
  symmetry, and the repaired Bogdanov–Takens–Cusp characterization.
- `ConductanceModel.exists_ordinary_bt_of_compatibility`,
  `ConductanceModel.exists_btc_alpha2_zero_of_compatibility`:
  Section 4 parameter existence theorems producing `IsOrdinaryBTPoint` and `α₂ = 0`.

## Source correspondence

- `AC_II__R1.tex` (`arXiv:2008.01845v1`): Section 3 (Eqs. (18)–(19)), Section 3.1 (Theorem 3.2,
  Eq. (20)), and Section 4 (Eq. (24), BTC parameter equations).

## Formalization notes

In `arXiv:2008.01845v1`, Theorem 3.2 claims that `I_∞''(V^*) = 0` implies both `α₂ = 0` and
`β₂ ≠ 0` by varying the solution `h₂₀` of `A h₂₀ = -G(q₀, q₀)`. In fact,
`p₁ᵀ h₂₀ = 2 α₂ (p₀ᵀ q₁) - p₀ᵀ G(q₀, q₀)` is independent of `h₂₀`, so `β₂` reduces to Kuznetsov's
invariant formula `p₁ᵀ G(q₀, q₁) + p₀ᵀ G(q₀, q₀)` (whenever `p₀ᵀ q₁ = 0` or `α₂ = 0`) and `β₂ ≠ 0`
is an independent condition invariant under both `h₂₀` and all biorthogonal Jordan quadruples. The
intermediate proof display also omits the factor `1/2` in `α₂ = (1/2) p₁₁ q₀₁² I_∞''(V^*)` and
writes `∂_{aa} f₁` as diagonal; our second-order chain rule handles arbitrary `C²` ionic currents
without a diagonal-Hessian assumption. See `Papers/arxiv-2008.01845/README.md`.
-/

namespace Papers.arxiv_2008_01845

open scoped Matrix

universe u

public section

/-! ### Part 1: Hessian & Second-Order Chain Rule Bridge -/

private lemma vec2_update_zero {α : Type*} (a a' b : α) :
    Function.update ![a, b] 0 a' = ![a', b] := by
  ext i; fin_cases i <;> simp

private lemma vec2_update_one {α : Type*} (a b b' : α) :
    Function.update ![a, b] 1 b' = ![a, b'] := by
  ext i; fin_cases i <;> simp

private lemma state_eq_sum_single {ι : Type u} [Fintype ι] [DecidableEq ι] (z : State ι) :
    z = ∑ i : StateIdx ι, z i • Pi.single i (1 : ℝ) := by
  funext k; simp [Finset.sum_apply, Pi.single_apply]

private lemma dotProduct_transpose_mulVec {α : Type*} [Fintype α]
    (A : Matrix α α ℝ) (p v : α → ℝ) :
    dotProduct (Aᵀ *ᵥ p) v = dotProduct p (A *ᵥ v) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- The quadratic form of `hessianMatrix g x` equals the second Fréchet derivative
`iteratedFDeriv ℝ 2 g x ![z₁, z₂]` for every scalar function `g : State ι → ℝ`. -/
theorem dotProduct_hessianMatrix_mulVec {ι : Type u} [Fintype ι] [DecidableEq ι]
    (g : State ι → ℝ) (x z₁ z₂ : State ι) :
    dotProduct z₁ (ConductanceModel.hessianMatrix g x *ᵥ z₂) =
      iteratedFDeriv ℝ 2 g x ![z₁, z₂] := by
  let B : (Fin 2 → State ι) →ₘₗ[ℝ] ℝ :=
    (iteratedFDeriv ℝ 2 g x).toMultilinearMap
  change dotProduct z₁ (ConductanceModel.hessianMatrix g x *ᵥ z₂) = B ![z₁, z₂]
  have h1 : B ![z₁, z₂] = ∑ i : StateIdx ι, z₁ i * B ![Pi.single i 1, z₂] := by
    conv_lhs => rw [state_eq_sum_single z₁, ← vec2_update_zero (0 : State ι) _ z₂]
    rw [B.map_update_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [B.map_update_smul, vec2_update_zero, RingHom.id_apply, smul_eq_mul]
  have h2 : ∀ i : StateIdx ι, B ![Pi.single i 1, z₂] =
      ∑ j : StateIdx ι, z₂ j * B ![Pi.single i 1, Pi.single j 1] := fun i ↦ by
    conv_lhs => rw [state_eq_sum_single z₂, ← vec2_update_one (Pi.single i 1) (0 : State ι)]
    rw [B.map_update_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [B.map_update_smul, vec2_update_one, RingHom.id_apply, smul_eq_mul]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, ConductanceModel.hessianMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h2 i]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change iteratedFDeriv ℝ 2 g x ![Pi.single i 1, Pi.single j 1] * z₂ j =
    z₂ j * iteratedFDeriv ℝ 2 g x ![Pi.single i 1, Pi.single j 1]
  ring

namespace ConductanceModel

variable {ι : Type u}

@[simp] lemma quadraticMap_smul_left [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (x : State ι) (c : ℝ) (z₁ z₂ : State ι) :
    m.quadraticMap x (c • z₁) z₂ = c • m.quadraticMap x z₁ z₂ := by
  funext k; simp [quadraticMap_def, smul_dotProduct]

@[simp] lemma quadraticMap_smul_right [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (x : State ι) (c : ℝ) (z₁ z₂ : State ι) :
    m.quadraticMap x z₁ (c • z₂) = c • m.quadraticMap x z₁ z₂ := by
  funext k; simp [quadraticMap_def, Matrix.mulVec_smul, dotProduct_smul]

@[simp] lemma quadraticMap_add_left [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (x z₁ z₁' z₂ : State ι) :
    m.quadraticMap x (z₁ + z₁') z₂ = m.quadraticMap x z₁ z₂ + m.quadraticMap x z₁' z₂ := by
  funext k; simp [quadraticMap_def, add_dotProduct]

@[simp] lemma quadraticMap_add_right [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (x z₁ z₂ z₂' : State ι) :
    m.quadraticMap x z₁ (z₂ + z₂') = m.quadraticMap x z₁ z₂ + m.quadraticMap x z₁ z₂' := by
  funext k; simp [quadraticMap_def, Matrix.mulVec_add, dotProduct_add]

/-- For a `C²` vector field at `x`, `quadraticMap` agrees with `iteratedFDeriv ℝ 2`. -/
theorem quadraticMap_eq_iteratedFDeriv [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) {x : State ι} (hF : ContDiffAt ℝ 2 m.vectorField x)
    (z₁ z₂ : State ι) :
    m.quadraticMap x z₁ z₂ = iteratedFDeriv ℝ 2 m.vectorField x ![z₁, z₂] := by
  funext k
  rw [quadraticMap_def]
  dsimp only
  rw [dotProduct_hessianMatrix_mulVec]
  let pk : State ι →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) k
  have hcomp : (fun y : State ι ↦ m.vectorField y k) = pk ∘ m.vectorField := rfl
  rw [hcomp, pk.iteratedFDeriv_comp_left hF (by norm_num)]
  rfl

/-- Regularity `ContDiffAt ℝ 2` of the steady-state curve `γ(V) = (V, w_∞(V), a_∞(V))`. -/
theorem contDiffAt_equilibriumState [Fintype ι] (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : ContDiffAt ℝ 2 m.w_inf Vstar) (ha : ∀ j, ContDiffAt ℝ 2 (m.a_inf j) Vstar) :
    ContDiffAt ℝ 2 m.equilibriumState Vstar := by
  rw [contDiffAt_pi]
  rintro (⟨⟩ | (_ | j))
  · have hfn : (fun V : ℝ ↦ m.equilibriumState V (Sum.inl ())) = id := by
      funext V; simp [equilibriumState_def]
    rw [hfn]
    exact contDiffAt_id
  · simpa [equilibriumState_def] using hw
  · simpa [equilibriumState_def] using ha j

/-- Regularity `ContDiffAt ℝ 2` of the stationary ionic current `I_{ion,∞}` at `Vstar`. -/
theorem contDiffAt_I_ion_inf [Fintype ι] (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : ContDiffAt ℝ 2 m.w_inf Vstar) (ha : ∀ j, ContDiffAt ℝ 2 (m.a_inf j) Vstar)
    (hI : ContDiffAt ℝ 2 (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    ContDiffAt ℝ 2 m.I_ion_inf Vstar := by
  have hfn : m.I_ion_inf =
      (fun x : State ι ↦ m.I_ion (stateV x) (stateA x)) ∘ m.equilibriumState := by
    funext V; simp [I_ion_inf_def]
  rw [hfn]
  exact hI.comp Vstar (m.contDiffAt_equilibriumState hw ha)

/-- Regularity `ContDiffAt ℝ 2` of the rescaled vector field `F` at `E^* = equilibriumState Vstar`
from `C²` regularity of its component functions and nonvanishing time constants. -/
theorem contDiffAt_vectorField_of_components [Fintype ι] (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : ContDiffAt ℝ 2 m.w_inf Vstar)
    (hr : ContDiffAt ℝ 2 m.r Vstar) (hr0 : m.r Vstar ≠ 0)
    (ha : ∀ j, ContDiffAt ℝ 2 (m.a_inf j) Vstar)
    (ht : ∀ j, ContDiffAt ℝ 2 (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
    (hI : ContDiffAt ℝ 2 (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    ContDiffAt ℝ 2 m.vectorField (m.equilibriumState Vstar) := by
  let E := m.equilibriumState Vstar
  have hV : ContDiffAt ℝ 2 (stateV : State ι → ℝ) E := by
    have hfn : (stateV : State ι → ℝ) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx) := by
      funext x; rw [stateV_def]; rfl
    rw [hfn]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx).contDiff.contDiffAt
  have hW : ContDiffAt ℝ 2 (stateW : State ι → ℝ) E := by
    have hfn : (stateW : State ι → ℝ) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) wIdx) := by
      funext x; rw [stateW_def]; rfl
    rw [hfn]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) wIdx).contDiff.contDiffAt
  have hA : ∀ j : ι, ContDiffAt ℝ 2 (fun x : State ι ↦ stateA x j) E := fun j ↦ by
    have hfn : (fun x : State ι ↦ stateA x j) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) (aIdx j)) := by
      funext x; rw [stateA_def]; rfl
    rw [hfn]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ)
      (aIdx j)).contDiff.contDiffAt
  rw [contDiffAt_pi]
  rintro (⟨⟩ | (_ | j))
  · have hfn : (fun x : State ι ↦ m.vectorField x (Sum.inl ())) =
        fun x ↦ m.I_app - m.g_L * (stateV x - m.V_L) -
          m.g_M * stateW x * (stateV x - m.V_K) + m.I_ion (stateV x) (stateA x) := by
      funext x; simp [vectorField_def, f1_def]
    rw [hfn]
    exact (((contDiffAt_const.sub (contDiffAt_const.mul (hV.sub contDiffAt_const))).sub
      ((contDiffAt_const.mul hW).mul (hV.sub contDiffAt_const))).add hI)
  · have hfn : (fun x : State ι ↦ m.vectorField x (Sum.inr none)) =
        fun x ↦ m.C_M / m.r (stateV x) * (m.w_inf (stateV x) - stateW x) := by
      funext x; simp [vectorField_def, f2_def]
    rw [hfn]
    have hr' : ContDiffAt ℝ 2 (fun x : State ι ↦ m.r (stateV x)) E :=
      ContDiffAt.comp E (by simpa [E] using hr) hV
    have hw' : ContDiffAt ℝ 2 (fun x : State ι ↦ m.w_inf (stateV x)) E :=
      ContDiffAt.comp E (by simpa [E] using hw) hV
    exact (contDiffAt_const.div hr' (by simpa [E] using hr0)).mul (hw'.sub hW)
  · have hfn : (fun x : State ι ↦ m.vectorField x (Sum.inr (some j))) =
        fun x ↦ m.C_M / m.tau j (stateV x) * (m.a_inf j (stateV x) - stateA x j) := by
      funext x; simp [vectorField_def, f3_def]
    rw [hfn]
    have ht' : ContDiffAt ℝ 2 (fun x : State ι ↦ m.tau j (stateV x)) E :=
      ContDiffAt.comp E (by simpa [E] using ht j) hV
    have ha' : ContDiffAt ℝ 2 (fun x : State ι ↦ m.a_inf j (stateV x)) E :=
      ContDiffAt.comp E (by simpa [E] using ha j) hV
    exact (contDiffAt_const.div ht' (by simpa [E] using ht0 j)).mul (ha'.sub (hA j))

private lemma hasDerivAt_pi_state {f : ℝ → State ι} {f' : State ι} {x : ℝ}
    (h : ∀ k : StateIdx ι, HasDerivAt (fun t ↦ f t k) (f' k) x) :
    HasDerivAt f f' x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun k : StateIdx ι ↦
        ContinuousLinearMap.toSpanSingleton ℝ (f' k) := by
    ext t
    simp
  rw [hpi]
  exact hasFDerivAt_pi.mpr fun k ↦ (h k).hasFDerivAt

/-- Derivative of the steady-state curve `γ(V) = (V, w_∞(V), a_∞(V))` at `Vstar`. -/
theorem deriv_equilibriumState [Finite ι] (m : ConductanceModel ι) {Vstar : ℝ}
    (hw : DifferentiableAt ℝ m.w_inf Vstar) (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar) :
    deriv m.equilibriumState Vstar =
      mkState 1 (deriv m.w_inf Vstar) (fun j ↦ deriv (m.a_inf j) Vstar) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hcurve : HasDerivAt m.equilibriumState
      (mkState 1 (deriv m.w_inf Vstar) (fun j ↦ deriv (m.a_inf j) Vstar)) Vstar := by
    apply hasDerivAt_pi_state
    rintro (⟨⟩ | (_ | j))
    · simpa [equilibriumState_def] using hasDerivAt_id' Vstar
    · simpa [equilibriumState_def] using hw.hasDerivAt
    · simpa [equilibriumState_def] using (ha j).hasDerivAt
  exact hcurve.deriv

/-- Second-order chain rule along the steady-state curve `γ(V) = m.equilibriumState V`:
`G(γ'(V^*), γ'(V^*)) + DF(E^*) γ''(V^*) = (I_∞''(V^*), 0, 0)`. -/
theorem second_deriv_vectorField_comp_equilibriumState [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) {Vstar : ℝ}
    (hF : ContDiffAt ℝ 2 m.vectorField (m.equilibriumState Vstar))
    (hγ : ContDiffAt ℝ 2 m.equilibriumState Vstar) :
    m.quadraticMap (m.equilibriumState Vstar) (deriv m.equilibriumState Vstar)
        (deriv m.equilibriumState Vstar) +
      m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ deriv (deriv m.equilibriumState) Vstar =
        mkState (deriv (deriv m.I_inf) Vstar) 0 0 := by
  have hcomp2 : ContDiffAt ℝ 2 (fun V ↦ m.vectorField (m.equilibriumState V)) Vstar :=
    hF.comp Vstar hγ
  have hIinf2 : ContDiffAt ℝ 2 m.I_inf Vstar := by
    have hfn : m.I_inf =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx) ∘
          fun V ↦ m.vectorField (m.equilibriumState V) := by
      funext V; simp
    rw [hfn]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ)
      vIdx).contDiff.contDiffAt.comp Vstar hcomp2
  have hF_ev : ∀ᶠ x in nhds (m.equilibriumState Vstar), DifferentiableAt ℝ m.vectorField x := by
    filter_upwards [hF.eventually (by norm_num)] with x hx
    exact hx.differentiableAt (by norm_num)
  have hev_deriv : deriv (fun V ↦ m.vectorField (m.equilibriumState V)) =ᶠ[nhds Vstar]
      fun V ↦ fderiv ℝ m.vectorField (m.equilibriumState V) (deriv m.equilibriumState V) := by
    filter_upwards [hγ.continuousAt.eventually hF_ev, hγ.eventually (by norm_num)] with V hFV hγV
    exact ((hFV.hasFDerivAt.comp_hasDerivAt V
      (hγV.differentiableAt (by norm_num)).hasDerivAt)).deriv
  have hev_mk : deriv (fun V ↦ m.vectorField (m.equilibriumState V)) =ᶠ[nhds Vstar]
      fun V ↦ mkState (deriv m.I_inf V) 0 0 := by
    filter_upwards [hIinf2.eventually (by norm_num)] with V hIV
    have hhd : HasDerivAt (fun t ↦ m.vectorField (m.equilibriumState t))
        (mkState (deriv m.I_inf V) 0 0) V := by
      apply hasDerivAt_pi_state
      rintro (⟨⟩ | (_ | j))
      · simpa [vectorField_equilibriumState] using (hIV.differentiableAt (by norm_num)).hasDerivAt
      · simpa [vectorField_equilibriumState] using hasDerivAt_const V (0 : ℝ)
      · simpa [vectorField_equilibriumState] using hasDerivAt_const V (0 : ℝ)
    exact hhd.deriv
  have hd2_rhs : deriv (deriv (fun V ↦ m.vectorField (m.equilibriumState V))) Vstar =
      mkState (deriv (deriv m.I_inf) Vstar) 0 0 := by
    rw [hev_mk.deriv_eq]
    have hdI : DifferentiableAt ℝ (deriv m.I_inf) Vstar :=
      (hIinf2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hhd : HasDerivAt (fun V ↦ (mkState (deriv m.I_inf V) 0 0 : State ι))
        (mkState (deriv (deriv m.I_inf) Vstar) 0 0 : State ι) Vstar := by
      apply hasDerivAt_pi_state
      rintro (⟨⟩ | (_ | j))
      · simpa using hdI.hasDerivAt
      · simpa using hasDerivAt_const Vstar (0 : ℝ)
      · simpa using hasDerivAt_const Vstar (0 : ℝ)
    exact hhd.deriv
  have hd_fderiv : HasDerivAt (fun V ↦ fderiv ℝ m.vectorField (m.equilibriumState V))
      (fderiv ℝ (fderiv ℝ m.vectorField) (m.equilibriumState Vstar)
        (deriv m.equilibriumState Vstar)) Vstar := by
    have h1 := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    exact h1.comp_hasDerivAt Vstar (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hd_dγ : HasDerivAt (deriv m.equilibriumState) (deriv (deriv m.equilibriumState) Vstar)
      Vstar :=
    ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hd2_lhs : deriv (deriv (fun V ↦ m.vectorField (m.equilibriumState V))) Vstar =
      fderiv ℝ (fderiv ℝ m.vectorField) (m.equilibriumState Vstar)
        (deriv m.equilibriumState Vstar) (deriv m.equilibriumState Vstar) +
      fderiv ℝ m.vectorField (m.equilibriumState Vstar)
        (deriv (deriv m.equilibriumState) Vstar) := by
    rw [hev_deriv.deriv_eq]
    exact (hd_fderiv.clm_apply hd_dγ).deriv
  have hq : m.quadraticMap (m.equilibriumState Vstar) (deriv m.equilibriumState Vstar)
      (deriv m.equilibriumState Vstar) =
      fderiv ℝ (fderiv ℝ m.vectorField) (m.equilibriumState Vstar)
        (deriv m.equilibriumState Vstar) (deriv m.equilibriumState Vstar) := by
    rw [m.quadraticMap_eq_iteratedFDeriv hF, iteratedFDeriv_two_apply]
    simp
  rw [hq, m.jacobianMatrix_mulVec, jacobianCLM_def, ← hd2_lhs, hd2_rhs]

/-! ### Part 2: Exact Formula for `α₂` & Equivalence `α₂ = 0 ↔ I_∞''(V*) = 0` -/

section FirstOrderNullvectors

variable [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) {Vstar : ℝ}
  (hC : m.C_M ≠ 0) (hw : DifferentiableAt ℝ m.w_inf Vstar)
  (hr : DifferentiableAt ℝ m.r Vstar) (hr0 : m.r Vstar ≠ 0)
  (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
  (ht : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
  (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
    (m.equilibriumState Vstar))
include hC hw hr hr0 ha ht ht0 hI

/-- Any right nullvector `q₀` of `DF(E^*)` is a scalar multiple of the steady-state tangent
`γ'(V^*) = (1, w_∞'(V^*), a_∞'(V^*))`. -/
theorem q0_eq_smul_deriv_equilibriumState {q0 : State ι}
    (hq0 : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ q0 = 0) :
    q0 = stateV q0 • deriv m.equilibriumState Vstar := by
  rw [m.jacobianMatrix_equilibriumState Vstar hw hr hr0 ha ht ht0 hI] at hq0
  have hd : ∀ k : Option ι,
      Option.elim' (m.C_M / m.r Vstar) (fun j ↦ m.C_M / m.tau j Vstar) k ≠ 0 := by
    rintro (_ | j)
    · exact div_ne_zero hC hr0
    · exact div_ne_zero hC (ht0 j)
  have hq0_arrow := ((arrowMatrix_mulVec_eq_zero_iff _ _ _ _ hd q0).mp hq0).1
  have hf2 := (m.partialDeriv_f2_equilibriumState Vstar hw hr hr0).1
  have hf3 := fun j ↦ (m.partialDeriv_f3_equilibriumState Vstar j (ha j) (ht j) (ht0 j)).1
  rw [m.deriv_equilibriumState hw ha]
  funext k
  rcases k with ⟨⟩ | (_ | j)
  · simp [stateV_def, vIdx_def]
  · simp only [Pi.smul_apply, smul_eq_mul, mkState_inr_none]
    conv_lhs => rw [hq0_arrow]
    rw [q0Arrow_inr]; simp only [Option.elim'_none, hf2]; field_simp [hC, hr0]
  · simp only [Pi.smul_apply, smul_eq_mul, mkState_inr_some]
    conv_lhs => rw [hq0_arrow]
    rw [q0Arrow_inr]; simp only [Option.elim'_some, hf3 j]
    have htj := ht0 j; field_simp [hC, htj]

/-- A nonzero right nullvector of `DF(E^*)` has nonzero voltage coordinate `q₀₁`. -/
theorem stateV_ne_zero_of_jacobianMatrix_mulVec_eq_zero {q0 : State ι}
    (hq0 : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ q0 = 0) (hq0_ne : q0 ≠ 0) :
    stateV q0 ≠ 0 := by
  intro hV; apply hq0_ne
  rw [m.q0_eq_smul_deriv_equilibriumState hC hw hr hr0 ha ht ht0 hI hq0, hV, zero_smul]

/-- A nonzero left nullvector of `DF(E^*)` has nonzero voltage coordinate `p₁₁`. -/
theorem stateV_ne_zero_of_jacobianMatrix_transpose_mulVec_eq_zero {p1 : State ι}
    (hp1 : (m.jacobianMatrix (m.equilibriumState Vstar))ᵀ *ᵥ p1 = 0) (hp1_ne : p1 ≠ 0) :
    stateV p1 ≠ 0 := by
  rw [m.jacobianMatrix_equilibriumState Vstar hw hr hr0 ha ht ht0 hI] at hp1
  have hd : ∀ k : Option ι,
      Option.elim' (m.C_M / m.r Vstar) (fun j ↦ m.C_M / m.tau j Vstar) k ≠ 0 := by
    rintro (_ | j)
    · exact div_ne_zero hC hr0
    · exact div_ne_zero hC (ht0 j)
  have hp1_arrow := ((arrowMatrix_transpose_mulVec_eq_zero_iff _ _ _ _ hd p1).mp hp1).1
  intro hV; apply hp1_ne
  rw [hp1_arrow, hV]; funext k; rcases k with ⟨⟩ | j <;> simp

end FirstOrderNullvectors

section Alpha2Formulas

variable [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) {Vstar : ℝ}
  (hC : m.C_M ≠ 0) (hw : ContDiffAt ℝ 2 m.w_inf Vstar)
  (hr : ContDiffAt ℝ 2 m.r Vstar) (hr0 : m.r Vstar ≠ 0)
  (ha : ∀ j, ContDiffAt ℝ 2 (m.a_inf j) Vstar)
  (ht : ∀ j, ContDiffAt ℝ 2 (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
  (hI : ContDiffAt ℝ 2 (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
    (m.equilibriumState Vstar))
include hC hw hr hr0 ha ht ht0 hI

/-- Exact second-order pairing `p₁ᵀ G(q₀, q₀) = p₁₁ q₀₁² I_∞''(V^*)` for right and left
nullvectors `q₀, p₁` of `DF(E^*)`. -/
theorem dotProduct_p1_quadraticMap_q0_q0 {q0 p1 : State ι}
    (hq0 : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ q0 = 0)
    (hp1 : (m.jacobianMatrix (m.equilibriumState Vstar))ᵀ *ᵥ p1 = 0) :
    dotProduct p1 (m.quadraticMap (m.equilibriumState Vstar) q0 q0) =
      stateV p1 * (stateV q0) ^ 2 * deriv (deriv m.I_inf) Vstar := by
  have hq0_eq := m.q0_eq_smul_deriv_equilibriumState hC (hw.differentiableAt (by norm_num))
    (hr.differentiableAt (by norm_num)) hr0 (fun j ↦ (ha j).differentiableAt (by norm_num))
    (fun j ↦ (ht j).differentiableAt (by norm_num)) ht0 (hI.differentiableAt (by norm_num)) hq0
  have hF2 := m.contDiffAt_vectorField_of_components hw hr hr0 ha ht ht0 hI
  have hγ2 := m.contDiffAt_equilibriumState hw ha
  have hchain := congrArg (dotProduct p1)
    (m.second_deriv_vectorField_comp_equilibriumState hF2 hγ2)
  rw [dotProduct_add, ← dotProduct_transpose_mulVec, hp1, zero_dotProduct, add_zero] at hchain
  have hrhs : dotProduct p1 (mkState (deriv (deriv m.I_inf) Vstar) 0 0) =
      stateV p1 * deriv (deriv m.I_inf) Vstar := by
    simp [dotProduct, stateV_def, vIdx_def, Fintype.sum_sum_type, Fintype.sum_option]
  rw [hrhs] at hchain
  conv_lhs => rw [hq0_eq]
  rw [quadraticMap_smul_left, quadraticMap_smul_right, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hchain]
  ring

/-- Exact formula `α₂ = (1/2) p₁₁ q₀₁² I_∞''(V^*)` for the first normal form coefficient. -/
theorem alpha2_eq {q0 p1 : State ι}
    (hq0 : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ q0 = 0)
    (hp1 : (m.jacobianMatrix (m.equilibriumState Vstar))ᵀ *ᵥ p1 = 0) :
    m.alpha2 Vstar q0 p1 =
      (1 / 2 : ℝ) * stateV p1 * (stateV q0) ^ 2 * deriv (deriv m.I_inf) Vstar := by
  rw [alpha2_def, m.dotProduct_p1_quadraticMap_q0_q0 hC hw hr hr0 ha ht ht0 hI hq0 hp1]
  ring

/-- Equivalence `α₂ = 0 ↔ I_∞''(V^*) = 0` for nonzero nullvectors `q₀, p₁` of `DF(E^*)`. -/
theorem alpha2_eq_zero_iff {q0 p1 : State ι}
    (hq0 : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ q0 = 0) (hq0_ne : q0 ≠ 0)
    (hp1 : (m.jacobianMatrix (m.equilibriumState Vstar))ᵀ *ᵥ p1 = 0) (hp1_ne : p1 ≠ 0) :
    m.alpha2 Vstar q0 p1 = 0 ↔ deriv (deriv m.I_inf) Vstar = 0 := by
  have hq0V : stateV q0 ≠ 0 :=
    m.stateV_ne_zero_of_jacobianMatrix_mulVec_eq_zero hC (hw.differentiableAt (by norm_num))
      (hr.differentiableAt (by norm_num)) hr0 (fun j ↦ (ha j).differentiableAt (by norm_num))
      (fun j ↦ (ht j).differentiableAt (by norm_num)) ht0 (hI.differentiableAt (by norm_num))
      hq0 hq0_ne
  have hp1V : stateV p1 ≠ 0 :=
    m.stateV_ne_zero_of_jacobianMatrix_transpose_mulVec_eq_zero hC
      (hw.differentiableAt (by norm_num)) (hr.differentiableAt (by norm_num)) hr0
      (fun j ↦ (ha j).differentiableAt (by norm_num))
      (fun j ↦ (ht j).differentiableAt (by norm_num)) ht0 (hI.differentiableAt (by norm_num))
      hp1 hp1_ne
  have hcoeff : (1 / 2 : ℝ) * stateV p1 * (stateV q0) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp1V) (pow_ne_zero 2 hq0V)
  rw [m.alpha2_eq hC hw hr hr0 ha ht ht0 hI hq0 hp1, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hcoeff, Or.inr⟩

end Alpha2Formulas

end ConductanceModel

/-! ### Part 3: Fredholm Solvability of Eq. (19) & Complete Invariance of `β₂` -/

/-- Finite-dimensional Fredholm alternative for a rank-`(n - 1)` real square matrix:
if `dim(ker A) = 1`, `Aᵀ p₁ = 0` with `p₁ ≠ 0`, and `p₁ᵀ b = 0`, then `A h = b` has a solution. -/
theorem exists_mulVec_eq_of_dotProduct_ker_transpose_eq_zero
    {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) {p1 b : α → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker A.toLin') = 1)
    (hp1 : Aᵀ *ᵥ p1 = 0) (hp1_ne : p1 ≠ 0) (hb : dotProduct p1 b = 0) :
    ∃ h : α → ℝ, A *ᵥ h = b := by
  let φ : (α → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ dotProduct p1 y
      map_add' := fun x y ↦ dotProduct_add p1 x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hle : LinearMap.range A.toLin' ≤ LinearMap.ker φ := by
    rintro y ⟨x, rfl⟩
    change dotProduct p1 (A *ᵥ x) = 0
    rw [← dotProduct_transpose_mulVec, hp1, zero_dotProduct]
  have hpp : dotProduct p1 p1 ≠ 0 := by
    intro h0; apply hp1_ne; funext i
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (p1 j)).mp h0 i
        (Finset.mem_univ i))
  have hrange_φ : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]; intro r _
    refine ⟨(r / dotProduct p1 p1) • p1, ?_⟩
    change dotProduct p1 ((r / dotProduct p1 p1) • p1) = r
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpp]
  have hrkA := LinearMap.finrank_range_add_finrank_ker A.toLin'
  have hrkφ := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker] at hrkA
  rw [hrange_φ, finrank_top, Module.finrank_self] at hrkφ
  have heq : LinearMap.range A.toLin' = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hbmem : b ∈ LinearMap.range A.toLin' := by rw [heq]; exact hb
  simpa [LinearMap.mem_range, Matrix.toLin'_apply] using hbmem

namespace ConductanceModel

variable {ι : Type u}

section H20AndBeta2

variable [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (Vstar : ℝ)

/-- Fredholm solvability of Eq. (19): `A h₂₀ = 2 α₂ q₁ - G(q₀, q₀)` admits a solution
whenever `dim(ker A) = 1`, `Aᵀ p₁ = 0` (`p₁ ≠ 0`), and `p₁ᵀ q₁ = 1`. -/
theorem exists_h20_solution {q0 q1 p1 : State ι}
    (hker : Module.finrank ℝ
      (LinearMap.ker (m.jacobianMatrix (m.equilibriumState Vstar)).toLin') = 1)
    (hp1 : (m.jacobianMatrix (m.equilibriumState Vstar))ᵀ *ᵥ p1 = 0)
    (hp1_ne : p1 ≠ 0) (hp1q1 : dotProduct p1 q1 = 1) :
    ∃ h20 : State ι, m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h20 =
      (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0 := by
  refine exists_mulVec_eq_of_dotProduct_ker_transpose_eq_zero
    (m.jacobianMatrix (m.equilibriumState Vstar)) hker hp1 hp1_ne ?_
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hp1q1, alpha2_def]; ring

/-- Adding any scalar multiple `c • q₀` of a right nullvector `q₀` preserves solutions of
Eq. (19), yielding infinitely many solutions whenever `q₀ ≠ 0`. -/
theorem h20_solution_infinitely_many {q0 q1 p1 h20 : State ι}
    (hq0 : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ q0 = 0)
    (hh : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h20 =
      (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0) :
    (∀ c : ℝ, m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ (h20 + c • q0) =
      (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0) ∧
    (q0 ≠ 0 → Set.Infinite {h : State ι | m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h =
      (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0}) := by
  have hadd : ∀ c : ℝ, m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ (h20 + c • q0) =
      (2 * m.alpha2 Vstar q0 p1) • q1 -
        m.quadraticMap (m.equilibriumState Vstar) q0 q0 := fun c ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hh, hq0, smul_zero, add_zero]
  refine ⟨hadd, fun hq0_ne ↦ ?_⟩
  have hinj : Function.Injective (fun c : ℝ ↦ h20 + c • q0) := by
    intro c₁ c₂ heq
    have hsmul : (c₁ - c₂) • q0 = 0 := by
      rw [sub_smul, add_left_cancel heq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hq0_ne)
  exact (Set.infinite_range_of_injective hinj).mono (by rintro y ⟨c, rfl⟩; exact hadd c)

/-- Exact identity `p₁ᵀ h₂₀ = 2 α₂ (p₀ᵀ q₁) - p₀ᵀ G(q₀, q₀)` for every solution `h₂₀` of
Eq. (19), showing `p₁ᵀ h₂₀` is independent of the choice of `h₂₀`. -/
theorem dotProduct_p1_h20_eq {q0 q1 p0 p1 h20 : State ι}
    (hp0 : (m.jacobianMatrix (m.equilibriumState Vstar))ᵀ *ᵥ p0 = p1)
    (hh : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h20 =
      (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0) :
    dotProduct p1 h20 =
      2 * m.alpha2 Vstar q0 p1 * dotProduct p0 q1 -
        dotProduct p0 (m.quadraticMap (m.equilibriumState Vstar) q0 q0) := by
  conv_lhs => rw [← hp0]
  rw [dotProduct_transpose_mulVec, hh, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- Kuznetsov's formula `β₂ = p₁ᵀ G(q₀, q₁) + p₀ᵀ G(q₀, q₀)`, independent of `h₂₀`, whenever
`p₀ᵀ q₁ = 0` or `α₂ = 0`. -/
theorem beta2_eq_kuznetsov {q0 q1 p0 p1 h20 : State ι}
    (hp0 : (m.jacobianMatrix (m.equilibriumState Vstar))ᵀ *ᵥ p0 = p1)
    (hh : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h20 =
      (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0)
    (hcond : dotProduct p0 q1 = 0 ∨ m.alpha2 Vstar q0 p1 = 0) :
    m.beta2 Vstar q0 q1 p1 h20 =
      dotProduct p1 (m.quadraticMap (m.equilibriumState Vstar) q0 q1) +
        dotProduct p0 (m.quadraticMap (m.equilibriumState Vstar) q0 q0) := by
  rw [beta2_def, m.dotProduct_p1_h20_eq Vstar hp0 hh]
  rcases hcond with h | h <;> simp [h]

/-- Complete invariance of `β₂` across all solutions `h₂₀, h₂₀'` of Eq. (19), refuting the
claim in Theorem 3.2 that varying `h₂₀` can make `β₂ ≠ 0`. -/
theorem beta2_invariant_under_h20 {q0 q1 p0 p1 h20 h20' : State ι}
    (hp0 : (m.jacobianMatrix (m.equilibriumState Vstar))ᵀ *ᵥ p0 = p1)
    (hh : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h20 =
      (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0)
    (hh' : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h20' =
      (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0) :
    m.beta2 Vstar q0 q1 p1 h20 = m.beta2 Vstar q0 q1 p1 h20' := by
  rw [beta2_def, beta2_def, m.dotProduct_p1_h20_eq Vstar hp0 hh,
    m.dotProduct_p1_h20_eq Vstar hp0 hh']

/-- Exact scaling of Kuznetsov's `β₂` expression under the two-parameter biorthogonal Jordan
quadruple symmetry `(c • q₀, c • (q₁ + d • q₀), c⁻¹ • (p₀ - d • p₁), c⁻¹ • p₁)`. -/
theorem beta2_symmetry_when_alpha2_zero {q0 q1 p0 p1 : State ι} {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    dotProduct (c⁻¹ • p1)
        (m.quadraticMap (m.equilibriumState Vstar) (c • q0) (c • (q1 + d • q0))) +
      dotProduct (c⁻¹ • (p0 - d • p1))
        (m.quadraticMap (m.equilibriumState Vstar) (c • q0) (c • q0)) =
      c * (dotProduct p1 (m.quadraticMap (m.equilibriumState Vstar) q0 q1) +
        dotProduct p0 (m.quadraticMap (m.equilibriumState Vstar) q0 q0)) := by
  simp only [quadraticMap_smul_left, quadraticMap_smul_right, quadraticMap_add_right,
    smul_dotProduct, dotProduct_smul, dotProduct_add, sub_dotProduct, smul_eq_mul]
  field_simp [hc]
  ring

end H20AndBeta2

/-- Across any two biorthogonal length-2 Jordan quadruples at an ordinary BT point and any
solutions `h₂₀, h₂₀'` of Eq. (19), `β₂` scales by the nonzero factor `q₀₁' / q₀₁`, so the
nondegeneracy condition `β₂ ≠ 0` is completely intrinsic. -/
theorem beta2_covariant_of_biorthogonal_jordanQuadruple [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) {Vstar : ℝ} (hBT : m.IsOrdinaryBTPoint Vstar)
    (hC : m.C_M ≠ 0) (hw : DifferentiableAt ℝ m.w_inf Vstar)
    (hr : DifferentiableAt ℝ m.r Vstar) (hr0 : m.r Vstar ≠ 0)
    (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
    (ht : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar))
    {q0 q1 p0 p1 h20 q0' q1' p0' p1' h20' : State ι}
    (hJ : IsJordanQuadruple (m.jacobianMatrix (m.equilibriumState Vstar)) q0 q1 p0 p1)
    (hB : IsBiorthogonal q0 q1 p0 p1)
    (hh : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h20 =
      (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0)
    (hJ' : IsJordanQuadruple (m.jacobianMatrix (m.equilibriumState Vstar)) q0' q1' p0' p1')
    (hB' : IsBiorthogonal q0' q1' p0' p1')
    (hh' : m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h20' =
      (2 * m.alpha2 Vstar q0' p1') • q1' - m.quadraticMap (m.equilibriumState Vstar) q0' q0') :
    m.beta2 Vstar q0' q1' p1' h20' =
      (stateV q0' / stateV q0) * m.beta2 Vstar q0 q1 p1 h20 ∧
    (m.beta2 Vstar q0' q1' p1' h20' ≠ 0 ↔ m.beta2 Vstar q0 q1 p1 h20 ≠ 0) := by
  obtain ⟨hq0_ne, _, hAq0, _, _, hAp0⟩ := (isJordanQuadruple_iff _ _ _ _ _).mp hJ
  obtain ⟨_, hB01, _, _⟩ := (isBiorthogonal_iff _ _ _ _).mp hB
  obtain ⟨hq0'_ne, _, hAq0', _, _, hAp0'⟩ := (isJordanQuadruple_iff _ _ _ _ _).mp hJ'
  obtain ⟨_, hB'01, _, _⟩ := (isBiorthogonal_iff _ _ _ _).mp hB'
  have hq0V : stateV q0 ≠ 0 :=
    m.stateV_ne_zero_of_jacobianMatrix_mulVec_eq_zero hC hw hr hr0 ha ht ht0 hI hAq0 hq0_ne
  have hq0'V : stateV q0' ≠ 0 :=
    m.stateV_ne_zero_of_jacobianMatrix_mulVec_eq_zero hC hw hr hr0 ha ht ht0 hI hAq0' hq0'_ne
  let c : ℝ := stateV q0' / stateV q0
  let d : ℝ := (stateV q1' / c - stateV q1) / stateV q0
  have hc : c ≠ 0 := div_ne_zero hq0'V hq0V
  obtain ⟨hJs, hBs⟩ :=
    isJordanQuadruple_isBiorthogonal_symmetry (m.jacobianMatrix (m.equilibriumState Vstar)) hJ hB
      hc d
  have hq0V' : q0 vIdx ≠ 0 := by simpa [stateV_def] using hq0V
  have hV0 : stateV (c • q0) = stateV q0' := by
    simp only [stateV_def, Pi.smul_apply, smul_eq_mul, c]; exact div_mul_cancel₀ _ hq0V'
  have hV1 : stateV (c • (q1 + d • q0)) = stateV q1' := by
    simp only [stateV_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, d]
    field_simp [hc, hq0V']
    ring
  obtain ⟨_, _, huniq⟩ :=
    (m.theorem_BTpoint Vstar hC hw hr hr0 ha ht ht0 hI).2 hBT hq0'V (stateV q1')
  have hqeq : (q0', q1', p0', p1') =
      (c • q0, c • (q1 + d • q0), c⁻¹ • (p0 - d • p1), c⁻¹ • p1) :=
    (huniq (q0', q1', p0', p1') ⟨hJ', hB', rfl, rfl⟩).trans
      (huniq (c • q0, c • (q1 + d • q0), c⁻¹ • (p0 - d • p1), c⁻¹ • p1) ⟨hJs, hBs, hV0, hV1⟩).symm
  have hq0_eq : q0' = c • q0 := congrArg Prod.fst hqeq
  have hq1_eq : q1' = c • (q1 + d • q0) := congrArg (fun t ↦ t.2.1) hqeq
  have hp0_eq : p0' = c⁻¹ • (p0 - d • p1) := congrArg (fun t ↦ t.2.2.1) hqeq
  have hp1_eq : p1' = c⁻¹ • p1 := congrArg (fun t ↦ t.2.2.2) hqeq
  have hβ : m.beta2 Vstar q0' q1' p1' h20' = c * m.beta2 Vstar q0 q1 p1 h20 := by
    rw [m.beta2_eq_kuznetsov Vstar hAp0' hh' (Or.inl hB'01),
      m.beta2_eq_kuznetsov Vstar hAp0 hh (Or.inl hB01), hq0_eq, hq1_eq, hp0_eq, hp1_eq]
    exact m.beta2_symmetry_when_alpha2_zero Vstar hc d
  exact ⟨hβ, by rw [hβ, ne_eq, mul_eq_zero, not_or]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩⟩

/-- Repaired Theorem 3.2: at an ordinary Bogdanov–Takens point `Vstar`, a biorthogonal
length-2 Jordan quadruple `(q₀, q₁, p₀, p₁)` and a solution `h₂₀` of Eq. (19) exist, and
for every such tuple:
- `α₂ = 0 ↔ I_∞''(V^*) = 0`, and
- `α₂ = 0 ∧ β₂ ≠ 0 ↔ I_∞''(V^*) = 0 ∧ p₁ᵀ G(q₀, q₁) + p₀ᵀ G(q₀, q₀) ≠ 0`. -/
theorem theorem_BTCpoint [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ) (hBT : m.IsOrdinaryBTPoint Vstar)
    (hC : m.C_M ≠ 0) (hw : ContDiffAt ℝ 2 m.w_inf Vstar)
    (hr : ContDiffAt ℝ 2 m.r Vstar) (hr0 : m.r Vstar ≠ 0)
    (ha : ∀ j, ContDiffAt ℝ 2 (m.a_inf j) Vstar)
    (ht : ∀ j, ContDiffAt ℝ 2 (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
    (hI : ContDiffAt ℝ 2 (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    (∃ q0 q1 p0 p1 h20,
      IsJordanQuadruple (m.jacobianMatrix (m.equilibriumState Vstar)) q0 q1 p0 p1 ∧
      IsBiorthogonal q0 q1 p0 p1 ∧
      m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h20 =
        (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0) ∧
    ∀ {q0 q1 p0 p1 h20 : State ι},
      IsJordanQuadruple (m.jacobianMatrix (m.equilibriumState Vstar)) q0 q1 p0 p1 →
      IsBiorthogonal q0 q1 p0 p1 →
      m.jacobianMatrix (m.equilibriumState Vstar) *ᵥ h20 =
        (2 * m.alpha2 Vstar q0 p1) • q1 - m.quadraticMap (m.equilibriumState Vstar) q0 q0 →
      (m.alpha2 Vstar q0 p1 = 0 ↔ deriv (deriv m.I_inf) Vstar = 0) ∧
      ((m.alpha2 Vstar q0 p1 = 0 ∧ m.beta2 Vstar q0 q1 p1 h20 ≠ 0) ↔
        deriv (deriv m.I_inf) Vstar = 0 ∧
        dotProduct p1 (m.quadraticMap (m.equilibriumState Vstar) q0 q1) +
          dotProduct p0 (m.quadraticMap (m.equilibriumState Vstar) q0 q0) ≠ 0) := by
  constructor
  · obtain ⟨⟨q0, q1, p0, p1⟩, ⟨hJ, hB, _, _⟩, _⟩ :=
      (m.theorem_BTpoint Vstar hC (hw.differentiableAt (by norm_num))
        (hr.differentiableAt (by norm_num)) hr0 (fun j ↦ (ha j).differentiableAt (by norm_num))
        (fun j ↦ (ht j).differentiableAt (by norm_num)) ht0
        (hI.differentiableAt (by norm_num))).2 hBT one_ne_zero 0
    obtain ⟨_, _, hker⟩ := (m.isOrdinaryBTPoint_iff Vstar).mp hBT
    obtain ⟨_, hp1_ne, _, _, hAp1, _⟩ := (isJordanQuadruple_iff _ _ _ _ _).mp hJ
    obtain ⟨_, _, _, hB11⟩ := (isBiorthogonal_iff _ _ _ _).mp hB
    obtain ⟨h20, hh⟩ := m.exists_h20_solution Vstar hker hAp1 hp1_ne hB11
    exact ⟨q0, q1, p0, p1, h20, hJ, hB, hh⟩
  · intro q0 q1 p0 p1 h20 hJ hB hh
    obtain ⟨hq0_ne, hp1_ne, hAq0, _, hAp1, hAp0⟩ := (isJordanQuadruple_iff _ _ _ _ _).mp hJ
    obtain ⟨_, hB01, _, _⟩ := (isBiorthogonal_iff _ _ _ _).mp hB
    have hα : m.alpha2 Vstar q0 p1 = 0 ↔ deriv (deriv m.I_inf) Vstar = 0 :=
      m.alpha2_eq_zero_iff hC hw hr hr0 ha ht ht0 hI hAq0 hq0_ne hAp1 hp1_ne
    have hβ := m.beta2_eq_kuznetsov Vstar hAp0 hh (Or.inl hB01)
    exact ⟨hα, by rw [hα, hβ]⟩

/-! ### Part 4: Bridging Section 4 Parameter Existence to Sections 3 & 3.1 -/

private lemma btNonDegeneracy_iff_explicit [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) {Vstar : ℝ}
    (hr0 : m.r Vstar ≠ 0) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
    (hw : DifferentiableAt ℝ m.w_inf Vstar) (hr : DifferentiableAt ℝ m.r Vstar)
    (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
    (ht : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar)
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    m.btNonDegeneracy Vstar ↔
      (m.r Vstar) ^ 3 / m.C_M ^ 3 * (-m.g_M * (Vstar - m.V_K)) *
        (m.C_M / m.r Vstar * deriv m.w_inf Vstar) +
      (1 / m.C_M ^ 3) * ∑ j : ι,
        partialDeriv (fun x : State ι ↦ m.I_ion (stateV x) (stateA x)) (aIdx j)
          (m.equilibriumState Vstar) *
        (m.tau j Vstar) ^ 3 * (m.C_M / m.tau j Vstar * deriv (m.a_inf j) Vstar) ≠ 0 := by
  rw [btNonDegeneracy_def, m.partialDeriv_f1_wIdx hI, m.partialDeriv_f2_vIdx hw hr hr0]
  have hsum : ∑ j : ι, partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar) *
        (m.tau j Vstar) ^ 3 * partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar) =
      ∑ j : ι, partialDeriv (fun x : State ι ↦ m.I_ion (stateV x) (stateA x)) (aIdx j)
          (m.equilibriumState Vstar) *
        (m.tau j Vstar) ^ 3 * (m.C_M / m.tau j Vstar * deriv (m.a_inf j) Vstar) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [m.partialDeriv_f1_aIdx j hI, m.partialDeriv_f3_vIdx j (ha j) (ht j) (ht0 j)]
  rw [hsum]

/-- Full Section 4 Bogdanov–Takens existence theorem: a voltage `Vstar` satisfying
`(g_L - X₂(V^*)) Y₁(V^*) + X₁(V^*) (Y₂(V^*) + 1) = 0` with nonvanishing denominator and
`btNonDegeneracy` determines a unique pair `(g_M^*, I_{app}^*)` making `Vstar` an ordinary
Bogdanov–Takens point. -/
theorem exists_ordinary_bt_of_compatibility [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ)
    (hC : m.C_M ≠ 0) (hw : DifferentiableAt ℝ m.w_inf Vstar)
    (hr : DifferentiableAt ℝ m.r Vstar) (hr0 : m.r Vstar ≠ 0)
    (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
    (ht : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar))
    (hcompat : (m.g_L - m.X2 Vstar) * m.Y1 Vstar + m.X1 Vstar * (m.Y2 Vstar + 1) = 0)
    (hne : m.X1 Vstar ≠ 0 ∨ m.Y1 Vstar ≠ 0)
    (hnd : ∀ gM : ℝ, -gM * m.X1 Vstar + m.X2 Vstar = m.g_L →
      -gM * m.Y1 Vstar + m.Y2 Vstar = -1 → (m.withGM gM).btNonDegeneracy Vstar) :
    ∃ gMstar Iappstar : ℝ,
      let m' := (m.withGM gMstar).withAppCurrent Iappstar
      Iappstar = (m.withGM gMstar).U_func Vstar ∧
      (m.X1 Vstar ≠ 0 → gMstar = (m.X2 Vstar - m.g_L) / m.X1 Vstar) ∧
      (m.Y1 Vstar ≠ 0 → gMstar = (m.Y2 Vstar + 1) / m.Y1 Vstar) ∧
      m'.IsOrdinaryBTPoint Vstar ∧
      ∀ gM Iapp : ℝ, ((m.withGM gM).withAppCurrent Iapp).IsOrdinaryBTPoint Vstar →
        gM = gMstar ∧ Iapp = Iappstar := by
  have hion : DifferentiableAt ℝ m.I_ion_inf Vstar := by
    have hcurve : DifferentiableAt ℝ m.equilibriumState Vstar := by
      rw [differentiableAt_pi]
      rintro (⟨⟩ | (_ | j))
      · simp [equilibriumState_def]
      · simpa [equilibriumState_def] using hw
      · simpa [equilibriumState_def] using ha j
    have hfn : m.I_ion_inf =
        (fun x : State ι ↦ m.I_ion (stateV x) (stateA x)) ∘ m.equilibriumState := by
      funext V; simp [I_ion_inf_def]
    rw [hfn]; exact hI.comp Vstar hcurve
  obtain ⟨gMstar, Iappstar, hIapp, hlin1, hlin2, hIinf, hA1, hA2, hfrac1, hfrac2, huniq⟩ :=
    m.exists_bt_params Vstar hr0 ht0 hr ha ht hI hC hw hion hcompat hne
  refine ⟨gMstar, Iappstar, hIapp, hfrac1, hfrac2, ?_, ?_⟩
  · let m' := (m.withGM gMstar).withAppCurrent Iappstar
    have hnd' : m'.btNonDegeneracy Vstar := by
      have h1 := m'.btNonDegeneracy_iff_explicit (by simpa [m'] using hr0) (by simpa [m'] using ht0)
        (by simpa [m'] using hw) (by simpa [m'] using hr) (by simpa [m'] using ha)
        (by simpa [m'] using ht) (by simpa [m'] using hI)
      have h2 := (m.withGM gMstar).btNonDegeneracy_iff_explicit (by simpa using hr0)
        (by simpa using ht0) (by simpa using hw) (by simpa using hr) (by simpa using ha)
        (by simpa using ht) (by simpa using hI)
      exact h1.mpr (by simpa [m'] using h2.mp (hnd gMstar hlin1 hlin2))
    exact (m'.theorem_BTpoint Vstar (by simpa [m'] using hC) (by simpa [m'] using hw)
      (by simpa [m'] using hr) (by simpa [m'] using hr0) (by simpa [m'] using ha)
      (by simpa [m'] using ht) (by simpa [m'] using ht0) (by simpa [m'] using hI)).1.mpr
      ⟨hIinf, hA1, hA2, hnd'⟩
  · intro gM Iapp hBT
    let m'' := (m.withGM gM).withAppCurrent Iapp
    obtain ⟨h0, h1, h2, _⟩ := (m''.theorem_BTpoint Vstar (by simpa [m''] using hC)
      (by simpa [m''] using hw) (by simpa [m''] using hr) (by simpa [m''] using hr0)
      (by simpa [m''] using ha) (by simpa [m''] using ht) (by simpa [m''] using ht0)
      (by simpa [m''] using hI)).1.mp hBT
    exact huniq gM Iapp h0 h1 h2

/-- Full Section 4 Bogdanov–Takens–Cusp existence theorem: a voltage `Vstar` satisfying
`(Y₂(V^*) + 1) Z₁(V^*) - Y₁(V^*) Z₂(V^*) = 0` with nonvanishing denominator and `btNonDegeneracy`
determines a unique triple `(g_M^*, g_L^*, I_{app}^*)` making `Vstar` an ordinary BT point with
`α₂ = 0` for every biorthogonal length-2 Jordan quadruple. -/
theorem exists_btc_alpha2_zero_of_compatibility [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ)
    (hC : m.C_M ≠ 0) (hw : ContDiffAt ℝ 2 m.w_inf Vstar)
    (hr : ContDiffAt ℝ 2 m.r Vstar) (hr0 : m.r Vstar ≠ 0)
    (ha : ∀ j, ContDiffAt ℝ 2 (m.a_inf j) Vstar)
    (ht : ∀ j, ContDiffAt ℝ 2 (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
    (hI : ContDiffAt ℝ 2 (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar))
    (hcompat : (m.Y2 Vstar + 1) * m.Z1 Vstar - m.Y1 Vstar * m.Z2 Vstar = 0)
    (hne : m.Y1 Vstar ≠ 0 ∨ m.Z1 Vstar ≠ 0)
    (hnd : ∀ gM : ℝ, -gM * m.Y1 Vstar + m.Y2 Vstar = -1 →
      -gM * m.Z1 Vstar + m.Z2 Vstar = 0 → (m.withGM gM).btNonDegeneracy Vstar) :
    ∃ gMstar gLstar Iappstar : ℝ,
      let m' := ((m.withGL gLstar).withGM gMstar).withAppCurrent Iappstar
      gLstar = m.X2 Vstar - gMstar * m.X1 Vstar ∧
      Iappstar = ((m.withGL gLstar).withGM gMstar).U_func Vstar ∧
      (m.Y1 Vstar ≠ 0 → gMstar = (m.Y2 Vstar + 1) / m.Y1 Vstar) ∧
      (m.Z1 Vstar ≠ 0 → gMstar = m.Z2 Vstar / m.Z1 Vstar) ∧
      m'.IsOrdinaryBTPoint Vstar ∧
      (∀ {q0 q1 p0 p1 : State ι},
        IsJordanQuadruple (m'.jacobianMatrix (m'.equilibriumState Vstar)) q0 q1 p0 p1 →
        IsBiorthogonal q0 q1 p0 p1 → m'.alpha2 Vstar q0 p1 = 0) ∧
      ∀ gM gL Iapp : ℝ,
        (((m.withGL gL).withGM gM).withAppCurrent Iapp).IsOrdinaryBTPoint Vstar →
        deriv (deriv (((m.withGL gL).withGM gM).withAppCurrent Iapp).I_inf) Vstar = 0 →
        gM = gMstar ∧ gL = gLstar ∧ Iapp = Iappstar := by
  have hw1 := hw.differentiableAt (by norm_num)
  have hr1 := hr.differentiableAt (by norm_num)
  have ha1 := fun j ↦ (ha j).differentiableAt (by norm_num)
  have ht1 := fun j ↦ (ht j).differentiableAt (by norm_num)
  have hI1 := hI.differentiableAt (by norm_num)
  have hion2 : ContDiffAt ℝ 2 m.I_ion_inf Vstar := m.contDiffAt_I_ion_inf hw ha hI
  obtain ⟨gMstar, gLstar, Iappstar, hgL, hIapp, hIinf, hA1, hA2, hD2, hfrac1, hfrac2, huniq⟩ :=
    m.exists_btc_params Vstar hr0 ht0 hr1 ha1 ht1 hI1 hC hw hion2 hcompat hne
  let m' := ((m.withGL gLstar).withGM gMstar).withAppCurrent Iappstar
  have hlinY : -gMstar * m.Y1 Vstar + m.Y2 Vstar = -1 := by
    have hY := (m'.btConA2_iff_param2 (by simpa [m'] using hC) (by simpa [m'] using hr0)
      (by simpa [m'] using ht0) (by simpa [m'] using hw1) (by simpa [m'] using hr1)
      (by simpa [m'] using ha1) (by simpa [m'] using ht1) (by simpa [m'] using hI1)).mp hA2
    simpa [m'] using hY
  have hlinZ : -gMstar * m.Z1 Vstar + m.Z2 Vstar = 0 := by
    have hi : m'.I_ion_inf = m.I_ion_inf := funext fun _ ↦ by simp [m']
    have hZ := (m'.deriv2_I_inf_eq_zero_iff_param3 (by simpa [m'] using hw)
      (by simpa [hi] using hion2)).mp hD2
    simpa [m'] using hZ
  have hnd' : m'.btNonDegeneracy Vstar := by
    have h1 := m'.btNonDegeneracy_iff_explicit (by simpa [m'] using hr0) (by simpa [m'] using ht0)
      (by simpa [m'] using hw1) (by simpa [m'] using hr1) (by simpa [m'] using ha1)
      (by simpa [m'] using ht1) (by simpa [m'] using hI1)
    have h2 := (m.withGM gMstar).btNonDegeneracy_iff_explicit (by simpa using hr0)
      (by simpa using ht0) (by simpa using hw1) (by simpa using hr1) (by simpa using ha1)
      (by simpa using ht1) (by simpa using hI1)
    exact h1.mpr (by simpa [m'] using h2.mp (hnd gMstar hlinY hlinZ))
  have hBT' : m'.IsOrdinaryBTPoint Vstar :=
    (m'.theorem_BTpoint Vstar (by simpa [m'] using hC) (by simpa [m'] using hw1)
      (by simpa [m'] using hr1) (by simpa [m'] using hr0) (by simpa [m'] using ha1)
      (by simpa [m'] using ht1) (by simpa [m'] using ht0) (by simpa [m'] using hI1)).1.mpr
      ⟨hIinf, hA1, hA2, hnd'⟩
  refine ⟨gMstar, gLstar, Iappstar, hgL, hIapp, hfrac1, hfrac2, hBT', ?_, ?_⟩
  · intro q0 q1 p0 p1 hJ _
    obtain ⟨hq0_ne, hp1_ne, hAq0, _, hAp1, _⟩ := (isJordanQuadruple_iff _ _ _ _ _).mp hJ
    exact (m'.alpha2_eq_zero_iff (by simpa [m'] using hC) (by simpa [m'] using hw)
      (by simpa [m'] using hr) (by simpa [m'] using hr0) (by simpa [m'] using ha)
      (by simpa [m'] using ht) (by simpa [m'] using ht0) (by simpa [m'] using hI)
      hAq0 hq0_ne hAp1 hp1_ne).mpr hD2
  · intro gM gL Iapp hBT hD2''
    let m'' := ((m.withGL gL).withGM gM).withAppCurrent Iapp
    obtain ⟨h0, h1, h2, _⟩ := (m''.theorem_BTpoint Vstar (by simpa [m''] using hC)
      (by simpa [m''] using hw1) (by simpa [m''] using hr1) (by simpa [m''] using hr0)
      (by simpa [m''] using ha1) (by simpa [m''] using ht1) (by simpa [m''] using ht0)
      (by simpa [m''] using hI1)).1.mp hBT
    exact huniq gM gL Iapp h0 h1 h2 hD2''

end ConductanceModel

end

end Papers.arxiv_2008_01845
