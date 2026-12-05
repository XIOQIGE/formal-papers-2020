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

public import Papers.arxiv_2008_01845.BogdanovTakens
public import Papers.arxiv_2008_01845.Defs
public import Papers.arxiv_2008_01845.Equilibria
public import Papers.arxiv_2008_01845.Models

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Biophysical Model Verification, Ordinary BT Witnesses, and Counterexamples

Formal verification of the Stiefel biophysical neuron model (Example 2), compiling
conductance-based counterexamples to the unpatched Theorem 3.1 and Remark 3.1 claims in
`arXiv:2008.01845v1`, and shared ordinary Bogdanov–Takens spectral verifications for the
three-dimensional single-gate logistic models (`ordinaryBTModel`, `case1BTCModel`,
`degenerateBTCModel`).

## Main declarations

- `stiefelModel_exists_equilibrium`, `stiefelModel_gMCurve_strictAnti_in_gL`:
  equilibrium existence and strict downward `g_L`-monotonicity of the first-condition curve
  `g_M(V)` above `V_K = -90` for the Stiefel model (Section 5, Eq. (27)).
- `tripleZeroModel_jacobianMatrix_zero`, `tripleZeroModel_btConA1`, `tripleZeroModel_btConA2`,
  `tripleZeroModel_not_btNonDegeneracy`, `tripleZeroModel_charpoly`,
  `tripleZeroModel_rootMultiplicity_eq_three`, `tripleZeroModel_finrank_ker_eq_one`,
  `tripleZeroModel_exists_isJordanQuadruple`, `tripleZeroModel_not_isBiorthogonal`,
  `tripleZeroModel_not_isOrdinaryBTPoint`, `tripleZeroModel_counterexample_BTpoint`:
  four-dimensional positive-conductance logistic counterexample showing that Eqs. (6)–(7)
  alone allow a triple zero eigenvalue (`λ^3 (λ + 7)`) with no biorthogonal length-2
  Jordan quadruple.
- `oneGate_jacobianMatrix_zero`, `oneGate_charpoly_zero`, `oneGate_bt_conditions_zero`,
  `oneGate_isOrdinaryBTPoint_zero`: shared spectral and ordinary BT verification for 3D
  single-gate logistic models.
- `ordinaryBTModel_jacobianMatrix_zero`, `ordinaryBTModel_charpoly`,
  `ordinaryBTModel_bt_conditions`, `ordinaryBTModel_isOrdinaryBTPoint`,
  `ordinaryBTModel_counterexample_remark31`, `ordinaryBTModel_counterexample_remark31_shift`:
  intended-domain ordinary BT witness and compiling counterexamples to biorthogonality uniqueness.
- `case1BTCModel_jacobianMatrix_zero`, `case1BTCModel_charpoly`, `case1BTCModel_isOrdinaryBTPoint`,
  `degenerateBTCModel_jacobianMatrix_zero`, `degenerateBTCModel_charpoly`,
  `degenerateBTCModel_isOrdinaryBTPoint`: ordinary BT verifications for the BTC witness models.

## Source correspondence

- `AC_II__R1.tex` (`arXiv:2008.01845v1`): Section 3 (Theorem 3.1, Eqs. (6)–(7), Remark 3.1),
  Section 4, Section 5 (Eq. (27)), and Appendix (Table 4).

## Formalization notes

Provides the compiling conductance-based counterexamples for Theorem 3.1 (`tripleZeroModel`) and
Remark 3.1 (`ordinaryBTModel`); see `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2008_01845

open scoped Matrix Polynomial

public section

/-! ### Part 1: Example 2 — Stiefel Model Verification -/

private lemma deriv_stiefelWInf_pos (V : ℝ) : 0 < deriv stiefelWInf V := by
  have hfn : stiefelWInf = fun x : ℝ ↦ (Real.exp (-(x + 39) / 5) + 1)⁻¹ :=
    funext stiefelWInf_eq_appendix
  rw [hfn]
  have hlin : HasDerivAt (fun x : ℝ ↦ -(x + 39) / 5) (-1 / 5) V := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x + 39) 1 V := by simpa using (hasDerivAt_id V).add_const 39
    simpa [neg_div] using h1.neg.div_const (5 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x + 39) / 5) + 1)
      (Real.exp (-(V + 39) / 5) * (-1 / 5)) V := by simpa using hlin.exp.add_const (1 : ℝ)
  have hpos : 0 < Real.exp (-(V + 39) / 5) + 1 := by
    have := Real.exp_pos (-(V + 39) / 5); linarith
  have hinv : HasDerivAt (fun x : ℝ ↦ (Real.exp (-(x + 39) / 5) + 1)⁻¹)
      (-(Real.exp (-(V + 39) / 5) * (-1 / 5)) / (Real.exp (-(V + 39) / 5) + 1) ^ 2) V :=
    hden.inv hpos.ne'
  rw [hinv.deriv]
  have hnum : 0 < -(Real.exp (-(V + 39) / 5) * (-1 / 5)) := by
    have := Real.exp_pos (-(V + 39) / 5); linarith
  exact div_pos hnum (sq_pos_of_pos hpos)

/-- For any applied current `I_app`, non-negative M-current conductance `g_M ≥ 0`, and positive
leak conductance `g_L > 0`, the Stiefel model admits at least one equilibrium point. -/
theorem stiefelModel_exists_equilibrium (I_app g_M g_L : ℝ) (hgM : 0 ≤ g_M) (hgL : 0 < g_L) :
    ∃ Vstar : ℝ,
      ((stiefelModel I_app g_M).withGL g_L).vectorField
        (((stiefelModel I_app g_M).withGL g_L).equilibriumState Vstar) = 0 := by
  obtain ⟨hg_pos, hinst_bnd, hinst_cont⟩ := stiefelChannels_bounds
  exact ConductanceModel.exists_equilibrium ((stiefelModel I_app g_M).withGL g_L) stiefelChannels
    (by simp) (by simpa using hgL) (by simpa using hgM)
    (fun i ↦ (hg_pos i).le)
    (fun V ↦ by simpa using ⟨(stiefelWInf_mem_Ioo V).1.le, (stiefelWInf_mem_Ioo V).2.le⟩)
    (fun j V ↦ by
      simpa using ⟨(stiefelModel_a_inf_mem_Ioo I_app g_M j V).1.le,
        (stiefelModel_a_inf_mem_Ioo I_app g_M j V).2.le⟩)
    hinst_bnd (by simpa using stiefelWInf_contDiff.continuous)
    (fun j ↦ by simpa using (stiefelModel_a_inf_contDiff I_app g_M j).continuous) hinst_cont

/-- Above the potassium reversal potential `V_K = -90`, increasing the leak conductance `g_L`
strictly lowers the first-condition curve `g_M(V)` of the Stiefel model. -/
theorem stiefelModel_gMCurve_strictAnti_in_gL (I_app g_M : ℝ) {V gL₁ gL₂ : ℝ}
    (hV : -90 < V) (hgL : gL₁ < gL₂) :
    ((stiefelModel I_app g_M).withGL gL₂).gMCurve V <
      ((stiefelModel I_app g_M).withGL gL₁).gMCurve V := by
  have hw := stiefelWInf_mem_Ioo V
  have hX1 : 0 < (stiefelModel I_app g_M).X1 V :=
    ConductanceModel.X1_pos_of_noninactivating (stiefelModel I_app g_M)
      (by simpa using hw.1.le) (by simpa using (deriv_stiefelWInf_pos V).le)
      (Or.inl (by simpa using hw.1)) (by simpa using hV)
  exact ConductanceModel.gMCurve_strictAnti_in_gL (stiefelModel I_app g_M) hX1 hgL

/-! ### Shared Partial-Derivative and Polynomial Root-Multiplicity Helpers -/

private lemma partialDeriv_f1_of_linear_ion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (c : ι → ℝ)
    (hIon : ∀ V a, m.I_ion V a = ∑ j : ι, c j * (1 - V) * a j) :
    ConductanceModel.partialDeriv m.f1 vIdx (m.equilibriumState 0) =
      -m.g_L - m.g_M * m.w_inf 0 - ∑ j : ι, c j * m.a_inf j 0 ∧
    ConductanceModel.partialDeriv m.f1 wIdx (m.equilibriumState 0) = m.g_M * m.V_K ∧
    ∀ j : ι, ConductanceModel.partialDeriv m.f1 (aIdx j) (m.equilibriumState 0) = c j := by
  let E := m.equilibriumState 0
  let pV : State ι →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx
  let pW : State ι →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) wIdx
  let pA : ι → (State ι →L[ℝ] ℝ) :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) (aIdx j)
  have hpV : HasFDerivAt (stateV : State ι → ℝ) pV E := by
    rw [show (stateV : State ι → ℝ) = ⇑pV from funext stateV_def]; exact pV.hasFDerivAt
  have hpW : HasFDerivAt (stateW : State ι → ℝ) pW E := by
    rw [show (stateW : State ι → ℝ) = ⇑pW from funext stateW_def]; exact pW.hasFDerivAt
  have hpA : ∀ j : ι, HasFDerivAt (fun x : State ι ↦ stateA x j) (pA j) E := fun j ↦ by
    rw [show (fun x : State ι ↦ stateA x j) = ⇑(pA j) from funext fun x ↦ by rw [stateA_def]; rfl]
    exact (pA j).hasFDerivAt
  have hIonF : HasFDerivAt (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (∑ j : ι, ((c j * (1 - stateV E)) • pA j + stateA E j • (c j • (-pV)))) E := by
    rw [show (fun x : State ι ↦ m.I_ion (stateV x) (stateA x)) =
        fun x ↦ ∑ j : ι, c j * (1 - stateV x) * stateA x j from
      funext fun x ↦ hIon (stateV x) (stateA x)]
    exact HasFDerivAt.fun_sum fun j _ ↦ ((hpV.const_sub 1).const_mul (c j)).mul (hpA j)
  have hf1 : HasFDerivAt m.f1
      (0 - m.g_L • pV - ((m.g_M * stateW E) • pV + (stateV E - m.V_K) • (m.g_M • pW)) +
        ∑ j : ι, ((c j * (1 - stateV E)) • pA j + stateA E j • (c j • (-pV)))) E := by
    convert (((hasFDerivAt_const m.I_app E).sub ((hpV.sub_const m.V_L).const_mul m.g_L)).sub
      ((hpW.const_mul m.g_M).mul (hpV.sub_const m.V_K))).add hIonF using 1
    funext x; exact m.f1_def x
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · rw [ConductanceModel.partialDeriv_def, hf1.fderiv]; simp [E, pV, pW, pA, mul_comm]; ring
  · rw [ConductanceModel.partialDeriv_def, hf1.fderiv]; simp [E, pV, pW, pA]; ring
  · rw [ConductanceModel.partialDeriv_def, hf1.fderiv]; simp [E, pV, pW, pA, Pi.single_apply]

private lemma rootMultiplicity_zero_X_pow_mul_X_add_C (n : ℕ) {a : ℝ} (ha : a ≠ 0) :
    (Polynomial.X ^ n * (Polynomial.X + Polynomial.C a)).rootMultiplicity 0 = n := by
  have h1 : (Polynomial.X : ℝ[X]) ^ n ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
  have h2 : (Polynomial.X + Polynomial.C a : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; simp [ha] at this
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2)]
  have hm1 : ((Polynomial.X : ℝ[X]) ^ n).rootMultiplicity 0 = n := by
    rw [show (Polynomial.X : ℝ[X]) = Polynomial.X - Polynomial.C 0 by simp,
      Polynomial.rootMultiplicity_X_sub_C_pow]
  have hm2 : (Polynomial.X + Polynomial.C a).rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hroot ↦ by
      simp [Polynomial.IsRoot.def, ha] at hroot
  rw [hm1, hm2, add_zero]

/-! ### Part 2: Compiling Counterexample to Unpatched Theorem 3.1 (`tripleZeroModel`) -/

private lemma tripleZeroModel_partials :
    ConductanceModel.partialDeriv tripleZeroModel.f1 vIdx
      (tripleZeroModel.equilibriumState 0) = -1 ∧
    ConductanceModel.partialDeriv tripleZeroModel.f1 wIdx
      (tripleZeroModel.equilibriumState 0) = -1 / 4 ∧
    ConductanceModel.partialDeriv tripleZeroModel.f1 (aIdx 0)
      (tripleZeroModel.equilibriumState 0) = 1 / 4 ∧
    ConductanceModel.partialDeriv tripleZeroModel.f1 (aIdx 1)
      (tripleZeroModel.equilibriumState 0) = 1 / 4 ∧
    ConductanceModel.partialDeriv tripleZeroModel.f2 vIdx
      (tripleZeroModel.equilibriumState 0) = 160 ∧
    ConductanceModel.partialDeriv (tripleZeroModel.f3 0) vIdx
      (tripleZeroModel.equilibriumState 0) = 216 ∧
    ConductanceModel.partialDeriv (tripleZeroModel.f3 1) vIdx
      (tripleZeroModel.equilibriumState 0) = 12 := by
  obtain ⟨hCM, _, hgL, _, hgM, hVK, hr, htau0, htau1⟩ := tripleZeroModel_params
  obtain ⟨hwC, haC, hrC, htauC, hrpos, htaupos, _⟩ := tripleZeroModel_smooth_and_pos
  obtain ⟨hw0, hdw0, ha0, ha1, hda0, hda1⟩ := tripleZeroModel_eval_zero
  have hIon : ∀ V a, tripleZeroModel.I_ion V a = ∑ j : Fin 2, (1 / 4 : ℝ) * (1 - V) * a j :=
    fun V a ↦ by rw [tripleZeroModel_I_ion_eq, Fin.sum_univ_two]
  obtain ⟨hf1v, hf1w, hf1a⟩ := partialDeriv_f1_of_linear_ion tripleZeroModel (fun _ ↦ 1 / 4) hIon
  have hf2v := tripleZeroModel.partialDeriv_f2_vIdx
    ((hwC.differentiable (by simp)).differentiableAt)
    ((hrC.differentiable (by simp)).differentiableAt) (hrpos 0).ne'
  have hf30 := tripleZeroModel.partialDeriv_f3_vIdx 0
    (((haC 0).differentiable (by simp)).differentiableAt)
    (((htauC 0).differentiable (by simp)).differentiableAt) (htaupos 0 0).ne'
  have hf31 := tripleZeroModel.partialDeriv_f3_vIdx 1
    (((haC 1).differentiable (by simp)).differentiableAt)
    (((htauC 1).differentiable (by simp)).differentiableAt) (htaupos 1 0).ne'
  refine ⟨?_, ?_, hf1a 0, hf1a 1, ?_, ?_, ?_⟩
  · rw [hf1v, Fin.sum_univ_two, hgL, hgM, hw0, ha0, ha1]; norm_num
  · rw [hf1w, hgM, hVK]; norm_num
  · rw [hf2v, hCM, hr 0, hdw0]; norm_num
  · rw [hf30, hCM, htau0 0, hda0]; norm_num
  · rw [hf31, hCM, htau1 0, hda1]; norm_num

private lemma tripleZero_d_ne_zero (k : Option (Fin 2)) :
    Option.elim' (2 : ℝ) ![3, 1] k ≠ 0 := by
  rcases k with _ | j
  · norm_num
  · fin_cases j <;> norm_num

/-- Exact arrowhead form of the Jacobian matrix of `tripleZeroModel` at `V* = 0`. -/
theorem tripleZeroModel_jacobianMatrix_zero :
    tripleZeroModel.jacobianMatrix (tripleZeroModel.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' (-1 / 4) (fun _ ↦ 1 / 4))
        (Option.elim' 160 ![216, 12]) (Option.elim' 2 ![3, 1]) := by
  obtain ⟨hCM, _, _, _, _, _, hr, htau0, htau1⟩ := tripleZeroModel_params
  obtain ⟨hwC, haC, hrC, htauC, hrpos, htaupos, hIC⟩ := tripleZeroModel_smooth_and_pos
  obtain ⟨hf1v, hf1w, hf1a0, hf1a1, hf2v, hf30, hf31⟩ := tripleZeroModel_partials
  rw [tripleZeroModel.jacobianMatrix_equilibriumState 0
    ((hwC.differentiable (by simp)).differentiableAt)
    ((hrC.differentiable (by simp)).differentiableAt) (hrpos 0).ne'
    (fun j ↦ ((haC j).differentiable (by simp)).differentiableAt)
    (fun j ↦ ((htauC j).differentiable (by simp)).differentiableAt)
    (fun j ↦ (htaupos j 0).ne') ((hIC.differentiable (by simp)).differentiableAt), hf1v]
  have hu : Option.elim'
      (ConductanceModel.partialDeriv tripleZeroModel.f1 wIdx (tripleZeroModel.equilibriumState 0))
      (fun j ↦ ConductanceModel.partialDeriv tripleZeroModel.f1 (aIdx j)
        (tripleZeroModel.equilibriumState 0)) =
      Option.elim' (-1 / 4) (fun _ ↦ 1 / 4) := by
    funext k; rcases k with _ | j
    · exact hf1w
    · fin_cases j <;> [exact hf1a0; exact hf1a1]
  have hv : Option.elim'
      (ConductanceModel.partialDeriv tripleZeroModel.f2 vIdx (tripleZeroModel.equilibriumState 0))
      (fun j ↦ ConductanceModel.partialDeriv (tripleZeroModel.f3 j) vIdx
        (tripleZeroModel.equilibriumState 0)) =
      Option.elim' 160 ![216, 12] := by
    funext k; rcases k with _ | j
    · exact hf2v
    · fin_cases j <;> [exact hf30; exact hf31]
  have hd : Option.elim' (tripleZeroModel.C_M / tripleZeroModel.r 0)
      (fun j ↦ tripleZeroModel.C_M / tripleZeroModel.tau j 0) =
      Option.elim' 2 ![3, 1] := by
    funext k; rcases k with _ | j
    · simp only [Option.elim'_none, hCM, hr 0]; norm_num
    · fin_cases j
      · change tripleZeroModel.C_M / tripleZeroModel.tau 0 0 = 3; rw [hCM, htau0 0]; norm_num
      · change tripleZeroModel.C_M / tripleZeroModel.tau 1 0 = 1; rw [hCM, htau1 0]; norm_num
  rw [hu, hv, hd]

/-- `tripleZeroModel` satisfies the first Bogdanov–Takens condition `I_∞'(0) = 0`. -/
theorem tripleZeroModel_btConA1 : tripleZeroModel.btConA1 0 := by
  obtain ⟨hCM, _, _, _, _, _, hr, htau0, htau1⟩ := tripleZeroModel_params
  obtain ⟨hwC, haC, hrC, htauC, hrpos, htaupos, hIC⟩ := tripleZeroModel_smooth_and_pos
  obtain ⟨hf1v, hf1w, hf1a0, hf1a1, hf2v, hf30, hf31⟩ := tripleZeroModel_partials
  rw [ConductanceModel.btConA1_iff, tripleZeroModel.deriv_I_inf_eq_btConA1_alther 0
    (by rw [hCM]; norm_num) ((hwC.differentiable (by simp)).differentiableAt)
    ((hrC.differentiable (by simp)).differentiableAt) (hrpos 0).ne'
    (fun j ↦ ((haC j).differentiable (by simp)).differentiableAt)
    (fun j ↦ ((htauC j).differentiable (by simp)).differentiableAt)
    (fun j ↦ (htaupos j 0).ne') ((hIC.differentiable (by simp)).differentiableAt),
    Fin.sum_univ_two, hCM, hr 0, htau0 0, htau1 0, hf1v, hf1w, hf1a0, hf1a1, hf2v, hf30, hf31]
  norm_num

/-- `tripleZeroModel` satisfies the second Bogdanov–Takens condition at `V* = 0`. -/
theorem tripleZeroModel_btConA2 : tripleZeroModel.btConA2 0 := by
  obtain ⟨hCM, _, _, _, _, _, hr, htau0, htau1⟩ := tripleZeroModel_params
  obtain ⟨_, hf1w, hf1a0, hf1a1, hf2v, hf30, hf31⟩ := tripleZeroModel_partials
  rw [ConductanceModel.btConA2_def, Fin.sum_univ_two, hCM, hr 0, htau0 0, htau1 0,
    hf1w, hf1a0, hf1a1, hf2v, hf30, hf31]
  norm_num

/-- `tripleZeroModel` fails the third-order non-degeneracy condition `S₃ ≠ 0` at `V* = 0`. -/
theorem tripleZeroModel_not_btNonDegeneracy : ¬ tripleZeroModel.btNonDegeneracy 0 := by
  obtain ⟨hCM, _, _, _, _, _, hr, htau0, htau1⟩ := tripleZeroModel_params
  obtain ⟨_, hf1w, hf1a0, hf1a1, hf2v, hf30, hf31⟩ := tripleZeroModel_partials
  rw [ConductanceModel.btNonDegeneracy_def, not_not, Fin.sum_univ_two, hCM, hr 0, htau0 0,
    htau1 0, hf1w, hf1a0, hf1a1, hf2v, hf30, hf31]
  norm_num

/-- Exact characteristic polynomial `λ^3 (λ + 7)` of `tripleZeroModel` at `V* = 0`. -/
theorem tripleZeroModel_charpoly :
    (tripleZeroModel.jacobianMatrix (tripleZeroModel.equilibriumState 0)).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X + Polynomial.C 7) := by
  rw [tripleZeroModel_jacobianMatrix_zero, charpoly_arrowMatrix]
  have hprod :
      (∏ k : Option (Fin 2), (Polynomial.X + Polynomial.C (Option.elim' (2 : ℝ) ![3, 1] k))) =
      (Polynomial.X + Polynomial.C 2) *
        ((Polynomial.X + Polynomial.C 3) * (Polynomial.X + Polynomial.C 1)) := by
    rw [Fintype.prod_option, Fin.prod_univ_two]; rfl
  have hsum :
      (∑ k : Option (Fin 2),
        Polynomial.C
          (Option.elim' (-1 / 4 : ℝ) (fun _ : Fin 2 ↦ 1 / 4) k *
            Option.elim' (160 : ℝ) ![216, 12] k) *
        ∏ l ∈ Finset.univ.erase k,
          (Polynomial.X + Polynomial.C (Option.elim' (2 : ℝ) ![3, 1] l))) =
      Polynomial.C (-40) * ((Polynomial.X + Polynomial.C 3) * (Polynomial.X + Polynomial.C 1)) +
      Polynomial.C 54 * ((Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 1)) +
      Polynomial.C 3 * ((Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 3)) := by
    have he0 : (Finset.univ : Finset (Option (Fin 2))).erase none = {some 0, some 1} := by decide
    have he1 : (Finset.univ : Finset (Option (Fin 2))).erase (some 0) = {none, some 1} := by decide
    have he2 : (Finset.univ : Finset (Option (Fin 2))).erase (some 1) = {none, some 0} := by decide
    have hne01 : (some (0 : Fin 2) : Option (Fin 2)) ≠ some 1 := by decide
    have hnen1 : (none : Option (Fin 2)) ≠ some 1 := by decide
    have hnen0 : (none : Option (Fin 2)) ≠ some 0 := by decide
    rw [Fintype.sum_option, Fin.sum_univ_two, he0, he1, he2]
    simp only [Option.elim'_none, Option.elim'_some, Finset.prod_pair hne01,
      Finset.prod_pair hnen1, Finset.prod_pair hnen0, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  rw [hprod, hsum]
  simp only [map_neg, map_ofNat, map_one]
  ring

/-- The zero eigenvalue of `tripleZeroModel` at `V* = 0` has algebraic multiplicity `3`. -/
theorem tripleZeroModel_rootMultiplicity_eq_three :
    (tripleZeroModel.jacobianMatrix
      (tripleZeroModel.equilibriumState 0)).charpoly.rootMultiplicity 0 = 3 := by
  rw [tripleZeroModel_charpoly]
  exact rootMultiplicity_zero_X_pow_mul_X_add_C 3 (by norm_num)

/-- The zero eigenvalue of `tripleZeroModel` at `V* = 0` has geometric multiplicity `1`. -/
theorem tripleZeroModel_finrank_ker_eq_one :
    Module.finrank ℝ
      (LinearMap.ker (tripleZeroModel.jacobianMatrix
        (tripleZeroModel.equilibriumState 0)).toLin') = 1 := by
  rw [tripleZeroModel_jacobianMatrix_zero,
    finrank_ker_arrowMatrix_eq_one_iff _ _ _ _ tripleZero_d_ne_zero,
    Fintype.sum_option, Fin.sum_univ_two]
  norm_num

/-- `tripleZeroModel` admits a length-2 right/left Jordan quadruple at `V* = 0`. -/
theorem tripleZeroModel_exists_isJordanQuadruple :
    ∃ q0 q1 p0 p1,
      IsJordanQuadruple (tripleZeroModel.jacobianMatrix (tripleZeroModel.equilibriumState 0))
        q0 q1 p0 p1 := by
  rw [tripleZeroModel_jacobianMatrix_zero,
    exists_isJordanQuadruple_arrowMatrix_iff _ _ _ _ tripleZero_d_ne_zero]
  constructor <;> rw [Fintype.sum_option, Fin.sum_univ_two] <;> norm_num

/-- No length-2 Jordan quadruple of `tripleZeroModel` at `V* = 0` can be biorthogonal. -/
theorem tripleZeroModel_not_isBiorthogonal (q0 q1 p0 p1 : State (Fin 2))
    (hJ : IsJordanQuadruple (tripleZeroModel.jacobianMatrix (tripleZeroModel.equilibriumState 0))
      q0 q1 p0 p1) :
    ¬ IsBiorthogonal q0 q1 p0 p1 := by
  intro hB
  rw [tripleZeroModel_jacobianMatrix_zero] at hJ
  have hS3 := ((exists_biorthogonal_jordanQuadruple_arrowMatrix_iff _ _ _ _
    tripleZero_d_ne_zero).mp ⟨q0, q1, p0, p1, hJ, hB⟩).2.2
  apply hS3
  rw [Fintype.sum_option, Fin.sum_univ_two]
  norm_num

/-- `tripleZeroModel` at `V* = 0` is not an ordinary Bogdanov–Takens point
(algebraic multiplicity `3 ≠ 2`). -/
theorem tripleZeroModel_not_isOrdinaryBTPoint : ¬ tripleZeroModel.IsOrdinaryBTPoint 0 := by
  intro hBT
  rw [ConductanceModel.isOrdinaryBTPoint_iff, tripleZeroModel_rootMultiplicity_eq_three] at hBT
  omega

/-- Bundled counterexample showing that `I_∞(0) = 0`, Eq. (6), and Eq. (7) hold for the
positive-conductance logistic model `tripleZeroModel` while algebraic multiplicity is `3` and
`IsOrdinaryBTPoint 0` fails. -/
theorem tripleZeroModel_counterexample_BTpoint :
    tripleZeroModel.I_inf 0 = 0 ∧
    tripleZeroModel.btConA1 0 ∧
    tripleZeroModel.btConA2 0 ∧
    (tripleZeroModel.jacobianMatrix
      (tripleZeroModel.equilibriumState 0)).charpoly.rootMultiplicity 0 = 3 ∧
    ¬ tripleZeroModel.IsOrdinaryBTPoint 0 :=
  ⟨tripleZeroModel_I_inf_zero, tripleZeroModel_btConA1, tripleZeroModel_btConA2,
    tripleZeroModel_rootMultiplicity_eq_three, tripleZeroModel_not_isOrdinaryBTPoint⟩

/-! ### Part 3: Shared Single-Gate Ordinary BT Verification & Biorthogonality Non-Uniqueness -/

section OneGateSmooth

variable (m : ConductanceModel (Fin 1)) (g0 : ℝ) (hCM : m.C_M = 1)
  (hr : ∀ V, m.r V = 2) (htau : ∀ V, m.tau 0 V = 1)
  (hIon : ∀ V a, m.I_ion V a = g0 * (1 - V) * a 0)
  (ha_diff : DifferentiableAt ℝ (m.a_inf 0) 0)
include hCM hr htau hIon ha_diff

private lemma oneGate_smooth_hyps :
    m.C_M ≠ 0 ∧ DifferentiableAt ℝ m.r 0 ∧ m.r 0 ≠ 0 ∧
    (∀ j, DifferentiableAt ℝ (m.a_inf j) 0) ∧
    (∀ j, DifferentiableAt ℝ (m.tau j) 0) ∧ (∀ j, m.tau j 0 ≠ 0) ∧
    DifferentiableAt ℝ (fun x : State (Fin 1) ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState 0) := by
  have hrfn : m.r = fun _ ↦ 2 := funext hr
  have htaufn : ∀ j : Fin 1, m.tau j = fun _ ↦ 1 := fun j ↦ by fin_cases j; exact funext htau
  have hIonfn : (fun x : State (Fin 1) ↦ m.I_ion (stateV x) (stateA x)) =
      fun x ↦ g0 * (1 - x vIdx) * x (aIdx 0) :=
    funext fun x ↦ by rw [hIon, stateV_def, stateA_def]
  refine ⟨by rw [hCM]; norm_num, by rw [hrfn]; exact differentiableAt_const 2,
    by rw [hr 0]; norm_num, fun j ↦ by fin_cases j; exact ha_diff,
    fun j ↦ by rw [htaufn j]; exact differentiableAt_const 1,
    fun j ↦ by fin_cases j; change m.tau 0 0 ≠ 0; rw [htau 0]; norm_num, ?_⟩
  rw [hIonfn]
  have hV : DifferentiableAt ℝ (fun x : State (Fin 1) ↦ x vIdx) (m.equilibriumState 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx (Fin 1) ↦ ℝ) vIdx).differentiableAt
  have hA : DifferentiableAt ℝ (fun x : State (Fin 1) ↦ x (aIdx 0)) (m.equilibriumState 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx (Fin 1) ↦ ℝ)
      (aIdx 0)).differentiableAt
  exact ((differentiableAt_const g0).mul ((differentiableAt_const 1).sub hV)).mul hA

variable (hVK : m.V_K = -1) (hw_diff : DifferentiableAt ℝ m.w_inf 0)
  (hsum : m.g_L + m.g_M * m.w_inf 0 + g0 * m.a_inf 0 0 = 1)
include hVK hw_diff hsum

private lemma oneGate_partials :
    ConductanceModel.partialDeriv m.f1 vIdx (m.equilibriumState 0) = -1 ∧
    ConductanceModel.partialDeriv m.f1 wIdx (m.equilibriumState 0) = -m.g_M ∧
    ConductanceModel.partialDeriv m.f1 (aIdx 0) (m.equilibriumState 0) = g0 ∧
    ConductanceModel.partialDeriv m.f2 vIdx (m.equilibriumState 0) = deriv m.w_inf 0 / 2 ∧
    ConductanceModel.partialDeriv (m.f3 0) vIdx (m.equilibriumState 0) = deriv (m.a_inf 0) 0 := by
  obtain ⟨_, hrD, hr0, _, htauD, htau0, _⟩ :=
    oneGate_smooth_hyps m g0 hCM hr htau hIon ha_diff
  have hIonSum : ∀ V a, m.I_ion V a = ∑ j : Fin 1, g0 * (1 - V) * a j :=
    fun V a ↦ by rw [hIon, Fin.sum_univ_one]
  obtain ⟨hf1v, hf1w, hf1a⟩ := partialDeriv_f1_of_linear_ion m (fun _ ↦ g0) hIonSum
  have hf2v := m.partialDeriv_f2_vIdx hw_diff hrD hr0
  have hf3v := m.partialDeriv_f3_vIdx 0 ha_diff (htauD 0) (htau0 0)
  refine ⟨?_, ?_, hf1a 0, ?_, ?_⟩
  · rw [hf1v, Fin.sum_univ_one]; linarith
  · rw [hf1w, hVK]; ring
  · rw [hf2v, hCM, hr 0]; ring
  · rw [hf3v, hCM, htau 0]; ring

/-- Exact arrowhead Jacobian matrix at `V* = 0` for a normalized single-gate logistic model. -/
theorem oneGate_jacobianMatrix_zero :
    m.jacobianMatrix (m.equilibriumState 0) =
      arrowMatrix (-1)
        (Option.elim' (-m.g_M) (fun _ ↦ g0))
        (Option.elim' (deriv m.w_inf 0 / 2) (fun _ ↦ deriv (m.a_inf 0) 0))
        (Option.elim' (1 / 2) (fun _ ↦ 1)) := by
  obtain ⟨_, hrD, hr0, haD, htauD, htau0, hID⟩ :=
    oneGate_smooth_hyps m g0 hCM hr htau hIon ha_diff
  obtain ⟨hf1v, hf1w, hf1a, hf2v, hf3v⟩ :=
    oneGate_partials m g0 hCM hr htau hIon ha_diff hVK hw_diff hsum
  rw [m.jacobianMatrix_equilibriumState 0 hw_diff hrD hr0 haD htauD htau0 hID, hf1v]
  have hu : Option.elim' (ConductanceModel.partialDeriv m.f1 wIdx (m.equilibriumState 0))
      (fun j ↦ ConductanceModel.partialDeriv m.f1 (aIdx j) (m.equilibriumState 0)) =
      Option.elim' (-m.g_M) (fun _ ↦ g0) := by
    funext k; rcases k with _ | j
    · exact hf1w
    · fin_cases j; exact hf1a
  have hv : Option.elim' (ConductanceModel.partialDeriv m.f2 vIdx (m.equilibriumState 0))
      (fun j ↦ ConductanceModel.partialDeriv (m.f3 j) vIdx (m.equilibriumState 0)) =
      Option.elim' (deriv m.w_inf 0 / 2) (fun _ ↦ deriv (m.a_inf 0) 0) := by
    funext k; rcases k with _ | j
    · exact hf2v
    · fin_cases j; exact hf3v
  have hd : Option.elim' (m.C_M / m.r 0) (fun j ↦ m.C_M / m.tau j 0) =
      Option.elim' (1 / 2) (fun _ ↦ 1) := by
    funext k; rcases k with _ | j
    · simp only [Option.elim'_none, hCM, hr 0]
    · fin_cases j; change m.C_M / m.tau 0 0 = 1; rw [hCM, htau 0]; norm_num
  rw [hu, hv, hd]

variable (hgMw : m.g_M * deriv m.w_inf 0 = 2) (hg0a : g0 * deriv (m.a_inf 0) 0 = 3)
include hgMw hg0a

/-- Exact characteristic polynomial `λ^2 (λ + 5/2)` at `V* = 0` for a normalized single-gate
logistic model. -/
theorem oneGate_charpoly_zero :
    (m.jacobianMatrix (m.equilibriumState 0)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (5 / 2)) := by
  rw [oneGate_jacobianMatrix_zero m g0 hCM hr htau hIon ha_diff hVK hw_diff hsum,
    charpoly_arrowMatrix]
  have hprod :
      (∏ k : Option (Fin 1), (Polynomial.X + Polynomial.C
        (Option.elim' (1 / 2 : ℝ) (fun _ : Fin 1 ↦ 1) k))) =
      (Polynomial.X + Polynomial.C (1 / 2)) * (Polynomial.X + Polynomial.C 1) := by
    rw [Fintype.prod_option, Fin.prod_univ_one]; rfl
  have hsumP :
      (∑ k : Option (Fin 1),
        Polynomial.C
          (Option.elim' (-m.g_M) (fun _ : Fin 1 ↦ g0) k *
            Option.elim' (deriv m.w_inf 0 / 2) (fun _ : Fin 1 ↦ deriv (m.a_inf 0) 0) k) *
        ∏ l ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C
          (Option.elim' (1 / 2 : ℝ) (fun _ : Fin 1 ↦ 1) l))) =
      Polynomial.C (-1) * (Polynomial.X + Polynomial.C 1) +
      Polynomial.C 3 * (Polynomial.X + Polynomial.C (1 / 2)) := by
    have he0 : (Finset.univ : Finset (Option (Fin 1))).erase none = {some 0} := by decide
    have he1 : (Finset.univ : Finset (Option (Fin 1))).erase (some 0) = {none} := by decide
    rw [Fintype.sum_option, Fin.sum_univ_one, he0, he1]
    simp only [Option.elim'_none, Option.elim'_some, Finset.prod_singleton]
    have hm1 : -m.g_M * (deriv m.w_inf 0 / 2) = -1 := by linarith
    rw [hm1, hg0a]
  rw [hprod, hsumP]
  have h2c : (2 : ℝ[X]) * Polynomial.C (1 / 2 : ℝ) = 1 := by
    rw [← map_ofNat Polynomial.C, ← map_mul]; norm_num
  have h52 : Polynomial.C (5 / 2 : ℝ) = 2 + Polynomial.C (1 / 2 : ℝ) := by
    rw [← map_ofNat Polynomial.C, ← map_add]; norm_num
  simp only [map_neg, map_ofNat, map_one, h52]
  linear_combination (Polynomial.X - 1) * h2c

/-- Every normalized single-gate logistic model satisfies Eq. (6), Eq. (7), and
`btNonDegeneracy` at `V* = 0`. -/
theorem oneGate_bt_conditions_zero :
    m.btConA1 0 ∧ m.btConA2 0 ∧ m.btNonDegeneracy 0 := by
  obtain ⟨hC0, hrD, hr0, haD, htauD, htau0, hID⟩ :=
    oneGate_smooth_hyps m g0 hCM hr htau hIon ha_diff
  obtain ⟨hf1v, hf1w, hf1a, hf2v, hf3v⟩ :=
    oneGate_partials m g0 hCM hr htau hIon ha_diff hVK hw_diff hsum
  refine ⟨?_, ?_, ?_⟩
  · rw [ConductanceModel.btConA1_iff,
      m.deriv_I_inf_eq_btConA1_alther 0 hC0 hw_diff hrD hr0 haD htauD htau0 hID,
      Fin.sum_univ_one, hCM, hr 0, htau 0, hf1v, hf1w, hf1a, hf2v, hf3v]; linarith
  · rw [ConductanceModel.btConA2_def, Fin.sum_univ_one, hCM, hr 0, htau 0,
      hf1w, hf1a, hf2v, hf3v]; linarith
  · rw [ConductanceModel.btNonDegeneracy_def, Fin.sum_univ_one, hCM, hr 0, htau 0,
      hf1w, hf1a, hf2v, hf3v]; linarith

/-- Any normalized single-gate logistic model with `I_∞(0) = 0` has an ordinary Bogdanov–Takens
point at `V* = 0`. -/
theorem oneGate_isOrdinaryBTPoint_zero (hI0 : m.I_inf 0 = 0) : m.IsOrdinaryBTPoint 0 := by
  obtain ⟨hC0, hrD, hr0, haD, htauD, htau0, hID⟩ :=
    oneGate_smooth_hyps m g0 hCM hr htau hIon ha_diff
  obtain ⟨hA1, hA2, hND⟩ :=
    oneGate_bt_conditions_zero m g0 hCM hr htau hIon ha_diff hVK hw_diff hsum hgMw hg0a
  exact (m.theorem_BTpoint 0 hC0 hw_diff hrD hr0 haD htauD htau0 hID).1.mpr ⟨hI0, hA1, hA2, hND⟩

private lemma oneGate_bundle {u0 v0 v1 : ℝ} (hI0 : m.I_inf 0 = 0)
    (hu0 : -m.g_M = u0) (hv0 : deriv m.w_inf 0 / 2 = v0) (hv1 : deriv (m.a_inf 0) 0 = v1) :
    m.jacobianMatrix (m.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' u0 (fun _ ↦ g0))
        (Option.elim' v0 (fun _ ↦ v1)) (Option.elim' (1 / 2) (fun _ ↦ 1)) ∧
    (m.jacobianMatrix (m.equilibriumState 0)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (5 / 2)) ∧
    (m.btConA1 0 ∧ m.btConA2 0 ∧ m.btNonDegeneracy 0) ∧
    m.IsOrdinaryBTPoint 0 :=
  ⟨by rw [oneGate_jacobianMatrix_zero m g0 hCM hr htau hIon ha_diff hVK hw_diff hsum,
        hu0, hv0, hv1],
    oneGate_charpoly_zero m g0 hCM hr htau hIon ha_diff hVK hw_diff hsum hgMw hg0a,
    oneGate_bt_conditions_zero m g0 hCM hr htau hIon ha_diff hVK hw_diff hsum hgMw hg0a,
    oneGate_isOrdinaryBTPoint_zero m g0 hCM hr htau hIon ha_diff hVK hw_diff hsum hgMw hg0a hI0⟩

end OneGateSmooth

private lemma ordinaryBTModel_bundle :
    ordinaryBTModel.jacobianMatrix (ordinaryBTModel.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' (-1 / 2) (fun _ ↦ 1 / 2))
        (Option.elim' 2 (fun _ ↦ 6)) (Option.elim' (1 / 2) (fun _ ↦ 1)) ∧
    (ordinaryBTModel.jacobianMatrix (ordinaryBTModel.equilibriumState 0)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (5 / 2)) ∧
    (ordinaryBTModel.btConA1 0 ∧ ordinaryBTModel.btConA2 0 ∧
      ordinaryBTModel.btNonDegeneracy 0) ∧
    ordinaryBTModel.IsOrdinaryBTPoint 0 := by
  obtain ⟨hCM, _, hgL, _, hgM, hVK, hr, htau, hIon⟩ := ordinaryBTModel_params
  obtain ⟨hwC, haC, _, _, _, _, _⟩ := ordinaryBTModel_smooth_and_pos
  obtain ⟨hw0, hdw0, _, ha0, hda0, _⟩ := ordinaryBTModel_eval_zero
  exact oneGate_bundle ordinaryBTModel (1 / 2) hCM hr htau hIon
    (((haC 0).differentiable (by simp)).differentiableAt) hVK
    ((hwC.differentiable (by simp)).differentiableAt)
    (by rw [hgL, hgM, hw0, ha0]; norm_num) (by rw [hgM, hdw0]; norm_num)
    (by rw [hda0]; norm_num) ordinaryBTModel_I_inf_zero
    (by rw [hgM]; ring) (by rw [hdw0]; norm_num) hda0

/-- Exact arrowhead Jacobian matrix of `ordinaryBTModel` at `V* = 0`. -/
theorem ordinaryBTModel_jacobianMatrix_zero :
    ordinaryBTModel.jacobianMatrix (ordinaryBTModel.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' (-1 / 2) (fun _ ↦ 1 / 2))
        (Option.elim' 2 (fun _ ↦ 6)) (Option.elim' (1 / 2) (fun _ ↦ 1)) :=
  ordinaryBTModel_bundle.1

/-- Exact characteristic polynomial `λ^2 (λ + 5/2)` of `ordinaryBTModel` at `V* = 0`. -/
theorem ordinaryBTModel_charpoly :
    (ordinaryBTModel.jacobianMatrix (ordinaryBTModel.equilibriumState 0)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (5 / 2)) :=
  ordinaryBTModel_bundle.2.1

/-- `ordinaryBTModel` satisfies Eq. (6), Eq. (7), and `btNonDegeneracy` at `V* = 0`. -/
theorem ordinaryBTModel_bt_conditions :
    ordinaryBTModel.btConA1 0 ∧ ordinaryBTModel.btConA2 0 ∧ ordinaryBTModel.btNonDegeneracy 0 :=
  ordinaryBTModel_bundle.2.2.1

/-- `ordinaryBTModel` has a genuine ordinary Bogdanov–Takens point at `V* = 0`. -/
theorem ordinaryBTModel_isOrdinaryBTPoint : ordinaryBTModel.IsOrdinaryBTPoint 0 :=
  ordinaryBTModel_bundle.2.2.2

private lemma ordinaryBTModel_exists_normalized_quadruple :
    ∃ q0 q1 p0 p1 : State (Fin 1),
      IsJordanQuadruple (ordinaryBTModel.jacobianMatrix (ordinaryBTModel.equilibriumState 0))
        q0 q1 p0 p1 ∧
      IsBiorthogonal q0 q1 p0 p1 ∧ stateV q0 = 1 ∧ stateV q1 = 0 := by
  obtain ⟨hCM, _, _, _, _, _, _, _, _⟩ := ordinaryBTModel_params
  obtain ⟨hwC, haC, hrC, htauC, hrpos, htaupos, hIC⟩ := ordinaryBTModel_smooth_and_pos
  obtain ⟨⟨q0, q1, p0, p1⟩, ⟨hJ, hB, hq0V, hq1V⟩, _⟩ :=
    (ordinaryBTModel.theorem_BTpoint 0 (by rw [hCM]; norm_num)
      ((hwC.differentiable (by simp)).differentiableAt)
      ((hrC.differentiable (by simp)).differentiableAt) (hrpos 0).ne'
      (fun j ↦ ((haC j).differentiable (by simp)).differentiableAt)
      (fun j ↦ ((htauC j).differentiable (by simp)).differentiableAt)
      (fun j ↦ (htaupos j 0).ne') ((hIC.differentiable (by simp)).differentiableAt)).2
      ordinaryBTModel_isOrdinaryBTPoint one_ne_zero 0
  exact ⟨q0, q1, p0, p1, hJ, hB, hq0V, hq1V⟩

/-- Compiling counterexample to biorthogonality uniqueness: `ordinaryBTModel` at its ordinary BT
point `V* = 0` admits two biorthogonal length-2 Jordan quadruples whose four vectors are all
pairwise distinct (via scaling-plus-shift symmetry `c = 2, s = 1`). -/
theorem ordinaryBTModel_counterexample_remark31 :
    let A := ordinaryBTModel.jacobianMatrix (ordinaryBTModel.equilibriumState 0)
    ∃ q0 q1 p0 p1 q0' q1' p0' p1',
      IsJordanQuadruple A q0 q1 p0 p1 ∧ IsBiorthogonal q0 q1 p0 p1 ∧
      IsJordanQuadruple A q0' q1' p0' p1' ∧ IsBiorthogonal q0' q1' p0' p1' ∧
      q0 ≠ q0' ∧ q1 ≠ q1' ∧ p0 ≠ p0' ∧ p1 ≠ p1' := by
  intro A
  obtain ⟨q0, q1, p0, p1, hJ, hB, hq0V, hq1V⟩ := ordinaryBTModel_exists_normalized_quadruple
  obtain ⟨hJ', hB'⟩ :=
    isJordanQuadruple_isBiorthogonal_symmetry A hJ hB (c := (2 : ℝ)) (by norm_num) (1 : ℝ)
  refine ⟨q0, q1, p0, p1, (2 : ℝ) • q0, (2 : ℝ) • (q1 + (1 : ℝ) • q0),
    (2 : ℝ)⁻¹ • (p0 - (1 : ℝ) • p1), (2 : ℝ)⁻¹ • p1, hJ, hB, hJ', hB', ?_, ?_, ?_, ?_⟩
  · intro h
    have hv := congrFun h vIdx
    simp only [Pi.smul_apply, smul_eq_mul] at hv
    rw [← stateV_def q0, hq0V] at hv; norm_num at hv
  · intro h
    have hv := congrFun h vIdx
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hv
    rw [← stateV_def q1, ← stateV_def q0, hq0V, hq1V] at hv; norm_num at hv
  · intro h
    have hd := congrArg (fun p ↦ dotProduct p q0) h
    rw [isBiorthogonal_iff] at hB
    simp only [smul_dotProduct, sub_dotProduct, hB.1, hB.2.2.1] at hd; norm_num at hd
  · intro h
    have hd := congrArg (fun p ↦ dotProduct p q1) h
    rw [isBiorthogonal_iff] at hB
    simp only [smul_dotProduct, hB.2.2.2] at hd; norm_num at hd

/-- Pure-shift non-uniqueness (`c = 1, s = 1`) at the ordinary BT point of `ordinaryBTModel`:
even when both eigenvectors `q_0` and `p_1` are held fixed, biorthogonality does not uniquely
determine the generalized eigenvectors `q_1` and `p_0`. -/
theorem ordinaryBTModel_counterexample_remark31_shift :
    let A := ordinaryBTModel.jacobianMatrix (ordinaryBTModel.equilibriumState 0)
    ∃ q0 q1 p0 p1 q1' p0',
      IsJordanQuadruple A q0 q1 p0 p1 ∧ IsBiorthogonal q0 q1 p0 p1 ∧
      IsJordanQuadruple A q0 q1' p0' p1 ∧ IsBiorthogonal q0 q1' p0' p1 ∧
      q1 ≠ q1' ∧ p0 ≠ p0' := by
  intro A
  obtain ⟨q0, q1, p0, p1, hJ, hB, _, _⟩ := ordinaryBTModel_exists_normalized_quadruple
  obtain ⟨hJ', hB'⟩ :=
    isJordanQuadruple_isBiorthogonal_symmetry A hJ hB (c := (1 : ℝ)) one_ne_zero (1 : ℝ)
  simp only [one_smul, inv_one] at hJ' hB'
  refine ⟨q0, q1, p0, p1, q1 + q0, p0 - p1, hJ, hB, hJ', hB', ?_, ?_⟩
  · intro h
    have hd := congrArg (dotProduct p0) h
    rw [isBiorthogonal_iff] at hB
    simp only [dotProduct_add, hB.1, hB.2.1] at hd; norm_num at hd
  · intro h
    have hd := congrArg (fun p ↦ dotProduct p q1) h
    rw [isBiorthogonal_iff] at hB
    simp only [sub_dotProduct, hB.2.1, hB.2.2.2] at hd; norm_num at hd

/-! ### Part 4: Ordinary BT Verifications for the BTC Witness Models -/

private lemma case1BTCModel_bundle :
    case1BTCModel.jacobianMatrix (case1BTCModel.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' (-1 / 2) (fun _ ↦ 3 / 4))
        (Option.elim' 2 (fun _ ↦ 4)) (Option.elim' (1 / 2) (fun _ ↦ 1)) ∧
    (case1BTCModel.jacobianMatrix (case1BTCModel.equilibriumState 0)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (5 / 2)) ∧
    (case1BTCModel.btConA1 0 ∧ case1BTCModel.btConA2 0 ∧
      case1BTCModel.btNonDegeneracy 0) ∧
    case1BTCModel.IsOrdinaryBTPoint 0 := by
  obtain ⟨hCM, _, hgL, _, hgM, hVK, hr, htau, hIon⟩ := case1BTCModel_params
  obtain ⟨hwC, haC, _, _, _, _, _⟩ := case1BTCModel_smooth_and_pos
  obtain ⟨hw0, hdw0, _, ha0, hda0, _⟩ := case1BTCModel_eval_zero
  exact oneGate_bundle case1BTCModel (3 / 4) hCM hr htau hIon
    (((haC 0).differentiable (by simp)).differentiableAt) hVK
    ((hwC.differentiable (by simp)).differentiableAt)
    (by rw [hgL, hgM, hw0, ha0]; norm_num) (by rw [hgM, hdw0]; norm_num)
    (by rw [hda0]; norm_num) case1BTCModel_I_inf_zero
    (by rw [hgM]; ring) (by rw [hdw0]; norm_num) hda0

/-- Exact arrowhead Jacobian matrix of `case1BTCModel` at `V* = 0`. -/
theorem case1BTCModel_jacobianMatrix_zero :
    case1BTCModel.jacobianMatrix (case1BTCModel.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' (-1 / 2) (fun _ ↦ 3 / 4))
        (Option.elim' 2 (fun _ ↦ 4)) (Option.elim' (1 / 2) (fun _ ↦ 1)) :=
  case1BTCModel_bundle.1

/-- Exact characteristic polynomial `λ^2 (λ + 5/2)` of `case1BTCModel` at `V* = 0`. -/
theorem case1BTCModel_charpoly :
    (case1BTCModel.jacobianMatrix (case1BTCModel.equilibriumState 0)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (5 / 2)) :=
  case1BTCModel_bundle.2.1

/-- `case1BTCModel` has an ordinary Bogdanov–Takens point at `V* = 0`. -/
theorem case1BTCModel_isOrdinaryBTPoint : case1BTCModel.IsOrdinaryBTPoint 0 :=
  case1BTCModel_bundle.2.2.2

private lemma degenerateBTCModel_bundle :
    degenerateBTCModel.jacobianMatrix (degenerateBTCModel.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' (-3 / 5) (fun _ ↦ 15 / 26))
        (Option.elim' (5 / 3) (fun _ ↦ 26 / 5)) (Option.elim' (1 / 2) (fun _ ↦ 1)) ∧
    (degenerateBTCModel.jacobianMatrix (degenerateBTCModel.equilibriumState 0)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (5 / 2)) ∧
    (degenerateBTCModel.btConA1 0 ∧ degenerateBTCModel.btConA2 0 ∧
      degenerateBTCModel.btNonDegeneracy 0) ∧
    degenerateBTCModel.IsOrdinaryBTPoint 0 := by
  obtain ⟨hCM, _, hgL, _, hgM, hVK, hr, htau, hIon⟩ := degenerateBTCModel_params
  obtain ⟨hwC, haC, _, _, _, _, _⟩ := degenerateBTCModel_smooth_and_pos
  obtain ⟨hw0, hdw0, _, ha0, hda0, _⟩ := degenerateBTCModel_eval_zero
  exact oneGate_bundle degenerateBTCModel (15 / 26) hCM hr htau hIon
    (((haC 0).differentiable (by simp)).differentiableAt) hVK
    ((hwC.differentiable (by simp)).differentiableAt)
    (by rw [hgL, hgM, hw0, ha0]; norm_num) (by rw [hgM, hdw0]; norm_num)
    (by rw [hda0]; norm_num) degenerateBTCModel_I_inf_zero
    (by rw [hgM]; ring) (by rw [hdw0]; norm_num) hda0

/-- Exact arrowhead Jacobian matrix of `degenerateBTCModel` at `V* = 0`. -/
theorem degenerateBTCModel_jacobianMatrix_zero :
    degenerateBTCModel.jacobianMatrix (degenerateBTCModel.equilibriumState 0) =
      arrowMatrix (-1) (Option.elim' (-3 / 5) (fun _ ↦ 15 / 26))
        (Option.elim' (5 / 3) (fun _ ↦ 26 / 5)) (Option.elim' (1 / 2) (fun _ ↦ 1)) :=
  degenerateBTCModel_bundle.1

/-- Exact characteristic polynomial `λ^2 (λ + 5/2)` of `degenerateBTCModel` at `V* = 0`. -/
theorem degenerateBTCModel_charpoly :
    (degenerateBTCModel.jacobianMatrix (degenerateBTCModel.equilibriumState 0)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (5 / 2)) :=
  degenerateBTCModel_bundle.2.1

/-- `degenerateBTCModel` has an ordinary Bogdanov–Takens point at `V* = 0`. -/
theorem degenerateBTCModel_isOrdinaryBTPoint : degenerateBTCModel.IsOrdinaryBTPoint 0 :=
  degenerateBTCModel_bundle.2.2.2

end

end Papers.arxiv_2008_01845
