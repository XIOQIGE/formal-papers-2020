module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achilles D. Speliotopoulos, "Constrained
   Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian
   Mechanics", arXiv:2006.02614 (v1), https://arxiv.org/abs/2006.02614, DOI:
   https://doi.org/10.1088/2399-6528/ab923c. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02614.FirstOrderConstraints

/-!
# Euler–Lagrange Energy Solutions, Symmetry Algebra `Sym`, and SOELVFs

Formalization of Sections III.E–F of `arXiv:2006.02614v1`: the exterior-derivative commutator
identity `i_{[X_E, P]} Ω_L = i_P dβ[X_E]`, quotient well-definedness and involutivity of `Sym`,
Lemma 6 (`[X_EL, P] ∈ ker̄ Ω_L`), the initial-point shift counterexample for Theorem 7 on
`singularBenchmarkLagrangian` for `O_{EL}(u₀)`, the linear Cauchy condition for lifting a SOLVF
`X_L` to `Sol̄`, and the forward/converse classification of second-order Euler–Lagrange vector
fields (SOELVFs), under standard Lean axioms.

## Main declarations

- **Commutator identity, `Sym`, and `Sol̄`**: `contDiffAt_lagrangianOmega_of_three`,
  `contDiffAt_omegaLFlat_of_three`, `contDiffOn_constraintOneForm`,
  `lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm`, `extDeriv_constraintOneForm_vertNull`,
  `isSymmetryGeneratorOn_congr`, `lieBracket_isSymmetryGeneratorOn`,
  `lieBracket_mem_vertNullSubspace_of_lieDerivOneForm_eq_zero`,
  `isEulerLagrangeEnergySolutionOn_and_extDeriv_vertNull_iff`,
  `lieBracket_mem_omegaLKer_of_isSymmetryGeneratorOn`,
  `lieBracket_isOmegaLBarKerSectionOn_of_symmetry`.
- **Flow orbit and SOELVF classification**: `eulerLagrangeFlowOrbit`,
  `flow_shifts_initial_point_singularBenchmark`, `lieBracket_sum_smul_left`,
  `lieBracket_solvf_lift_mem_vertNullSubspace_iff`,
  `solvf_lift_sign_counterexample_singularBenchmark`,
  `isEnergySolutionOn_and_isVertNullNormalizerOn_soelvf`, `soelvf_iff`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`):
- Generalized Lie symmetry algebra `Sym` (`\label{Sym}`, lines 1370–1415):
  `extDeriv_constraintOneForm_vertNull`, `isSymmetryGeneratorOn_congr`,
  `lieBracket_isSymmetryGeneratorOn`.
- Euler–Lagrange solutions `Sol̄`, Lemma 6 (`\label{X_EL}`), Theorem 7 initial-point shift on
  `O_{EL}(u₀)`, SOLVF lift Eq. (65), and SOELVF classification (`\label{Sol}`,
  `\label{GenSol}`, `\label{Cond}`, `\label{X_EL}`, `\label{f}`, `\label{EL}`, lines 1416–1611):
  `lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm`,
  `lieBracket_isOmegaLBarKerSectionOn_of_symmetry`, `eulerLagrangeFlowOrbit`,
  `flow_shifts_initial_point_singularBenchmark`, `lieBracket_solvf_lift_mem_vertNullSubspace_iff`,
  `solvf_lift_sign_counterexample_singularBenchmark`, `soelvf_iff`.

## Formalization notes

- In Theorem 7 (`O_{EL}(u₀)`, lines 1500–1562), a non-trivial symmetry flow `Φ_ε` shifts the
  initial point `u₀` to `Φ_ε(u₀)` whenever `P(u₀) ≠ 0`, shown explicitly in
  `flow_shifts_initial_point_singularBenchmark` (see `SymmetryFlowOrbit` for the positive group
  action theorem).
- Eq. (65) (line 1581) prints `G_n f^m = -⟨Θ^{(m)}_q | [X_L, G_n]⟩` with an opposite
  sign; `lieBracket_solvf_lift_mem_vertNullSubspace_iff` proves the sharp `+` equation and
  `solvf_lift_sign_counterexample_singularBenchmark` refutes the printed `-` sign.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

/-! ### Euler–Lagrange solutions `Sol̄`, `Sym`, and SOELVF classification -/

section EulerLagrangeSolutions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `C^1` smoothness of `lagrangianOmega L` at `u` when `L` is `C^3` at `u`. -/
theorem contDiffAt_lagrangianOmega_of_three {L : E × E → ℝ} {u : E × E}
    (hL3 : ContDiffAt ℝ 3 L u) : ContDiffAt ℝ 1 (lagrangianOmega L) u := by
  let clm : StrongDual ℝ E →L[ℝ] ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.fst ℝ E E))
  have hp2 : ContDiffAt ℝ 2 (fun x : E × E ↦ (linearLegendreMap L x).2) u := by
    rw [show (fun x : E × E ↦ (linearLegendreMap L x).2) =
        fun x : E × E ↦ fderiv ℝ (fun v ↦ L (x.1, v)) x.2 from funext (linearLegendreMap_snd L)]
    exact ContDiffAt.fderiv (m := 2) (n := 3)
      (hL3.comp (u, u.2) ((contDiffAt_fst.comp (u, u.2) contDiffAt_fst).prodMk contDiffAt_snd))
      contDiffAt_snd (by norm_num)
  have hθ2 : ContDiffAt ℝ 2 (lagrangianTheta L) u := by
    rw [show lagrangianTheta L = clm ∘ fun x ↦ (linearLegendreMap L x).2 from
      funext (lagrangianTheta_def L)]
    exact clm.contDiff.contDiffAt.comp u hp2
  rw [show lagrangianOmega L = fun x ↦ -extDeriv (lagrangianTheta L) x from
    funext (lagrangianOmega_def L)]
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E × E) ℝ).contDiff.contDiffAt.comp
    u (hθ2.fderiv_right (m := 1) (by norm_num))).neg

/-- `C^1` smoothness of `omegaLFlat L` at `u` when `L` is `C^3` at `u`. -/
theorem contDiffAt_omegaLFlat_of_three {L : E × E → ℝ} {u : E × E}
    (hL3 : ContDiffAt ℝ 3 L u) : ContDiffAt ℝ 1 (omegaLFlat L) u := by
  let flatCLM : ((E × E) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ((E × E) →L[ℝ] StrongDual ℝ (E × E)) :=
    ((ContinuousLinearMap.compL ℝ (E × E) ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) (StrongDual ℝ (E × E)))
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ)
        (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E × E) (F := ℝ)
        (n := 1)).toContinuousLinearMap
  have heq : omegaLFlat L = flatCLM ∘ lagrangianOmega L := funext fun x ↦ by
    rw [omegaLFlat_def]; rfl
  rw [heq]
  exact flatCLM.contDiff.contDiffAt.comp u (contDiffAt_lagrangianOmega_of_three hL3)

/-- `C^1` smoothness of `constraintOneForm L X` on open `U` when `L` is `C^3` and `X` is `C^1`. -/
theorem contDiffOn_constraintOneForm {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {X : E × E → E × E}
    (hX : ContDiffOn ℝ 1 X U) : ContDiffOn ℝ 1 (constraintOneForm L X) U := by
  intro u hu
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hL3 : ContDiffAt ℝ 3 L u := hL.contDiffAt hnhds
  let e1 := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hdE : ContDiffAt ℝ 1 (fderiv ℝ (lagrangianLinearEnergy L)) u :=
    (contDiffAt_lagrangianLinearEnergy_of_three hL3).fderiv_right (m := 1) (by norm_num)
  have hdΩX : ContDiffAt ℝ 1 (fun x ↦ omegaLFlat L x (X x)) u :=
    (contDiffAt_omegaLFlat_of_three hL3).clm_apply (hX.contDiffAt hnhds)
  rw [show constraintOneForm L X =
      fun x ↦ e1 (fderiv ℝ (lagrangianLinearEnergy L) x - omegaLFlat L x (X x)) from
    funext (constraintOneForm_def L X)]
  exact (e1.contDiff.contDiffAt.comp u (hdE.sub hdΩX)).contDiffWithinAt

/-- Fundamental commutator identity (`i_{[X_E, P]} Ω_L = i_P dβ[X_E]`): on an open set `U` with
`ContDiffOn ℝ 3 L U`, `ContDiffOn ℝ 1 X_E U`, and a differentiable section `P` of `omegaLKer L`,
`lagrangianOmega L u ![VectorField.lieBracket ℝ X_E P u, Y] =
extDeriv (constraintOneForm L X_E) u ![P u, Y]` for all `u ∈ U` and `Y : E × E`. -/
theorem lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {X_E P : E × E → E × E}
    (hX_E : ContDiffOn ℝ 1 X_E U) (hP_diff : DifferentiableOn ℝ P U)
    (hP_ker : ∀ u ∈ U, P u ∈ omegaLKer L u) {u : E × E} (hu : u ∈ U) (Y : E × E) :
    lagrangianOmega L u ![VectorField.lieBracket ℝ X_E P u, Y] =
      extDeriv (constraintOneForm L X_E) u ![P u, Y] := by
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hL3 : ContDiffAt ℝ 3 L u := hL.contDiffAt hnhds
  have hdX : DifferentiableAt ℝ X_E u := (hX_E.contDiffAt hnhds).differentiableAt one_ne_zero
  have hdP : DifferentiableAt ℝ P u := hP_diff.differentiableAt hnhds
  have hdβ : DifferentiableAt ℝ (constraintOneForm L X_E) u :=
    ((contDiffOn_constraintOneForm hU hL hX_E).contDiffAt hnhds).differentiableAt one_ne_zero
  have hE2 : ContDiffAt ℝ 2 (lagrangianLinearEnergy L) u :=
    contDiffAt_lagrangianLinearEnergy_of_three hL3
  have hdΩ : DifferentiableAt ℝ (lagrangianOmega L) u :=
    (contDiffAt_lagrangianOmega_of_three hL3).differentiableAt one_ne_zero
  have hdB : DifferentiableAt ℝ (omegaLFlat L) u :=
    (contDiffAt_omegaLFlat_of_three hL3).differentiableAt one_ne_zero
  have hfB {A C : E × E → E × E} (hdA : DifferentiableAt ℝ A u) (hdC : DifferentiableAt ℝ C u)
      (d : E × E) : fderiv ℝ (fun x ↦ omegaLFlat L x (A x) (C x)) u d =
        omegaLFlat L u (A u) (fderiv ℝ C u d) + omegaLFlat L u (fderiv ℝ A u d) (C u) +
          fderiv ℝ (omegaLFlat L) u d (A u) (C u) := by
    rw [((hdB.hasFDerivAt.clm_apply hdA.hasFDerivAt).clm_apply hdC.hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    ring
  have hclosed : extDeriv (lagrangianOmega L) u ![X_E u, P u, Y] = 0 := by
    rw [extDeriv_lagrangianOmega_eq_zero hL3]; rfl
  rw [extDeriv_apply hdΩ, Fin.sum_univ_three] at hclosed
  have hrem0 : Fin.removeNth (0 : Fin 3) ![X_E u, P u, Y] = ![P u, Y] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hrem1 : Fin.removeNth (1 : Fin 3) ![X_E u, P u, Y] = ![X_E u, Y] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hrem2 : Fin.removeNth (2 : Fin 3) ![X_E u, P u, Y] = ![X_E u, P u] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hconst (a b d : E × E) :
      fderiv ℝ (fun x ↦ lagrangianOmega L x ![a, b]) u d =
        fderiv ℝ (omegaLFlat L) u d a b := by
    rw [show (fun x ↦ lagrangianOmega L x ![a, b]) = fun x ↦ omegaLFlat L x a b from
      funext fun x ↦ (omegaLFlat_apply L x a b).symm,
      hfB (differentiableAt_const a) (differentiableAt_const b) d,
      (hasFDerivAt_const (𝕜 := ℝ) a u).fderiv, (hasFDerivAt_const (𝕜 := ℝ) b u).fderiv,
      zero_apply, (omegaLFlat L u a).map_zero, (omegaLFlat L u).map_zero,
      zero_apply, zero_add, zero_add]
  have hskew_x (x a b : E × E) : lagrangianOmega L x ![a, b] = -lagrangianOmega L x ![b, a] := by
    have hsw : (![b, a] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![a, b] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [← hsw]
    exact (lagrangianOmega L x).toAlternatingMap.map_swap ![b, a] (by decide)
  have hP_zero (x : E × E) (hx : x ∈ U) (Z : E × E) : omegaLFlat L x (P x) Z = 0 := by
    rw [mem_omegaLKer_iff_flat.mp (hP_ker x hx), zero_apply]
  have hP_var (Z d : E × E) :
      fderiv ℝ (omegaLFlat L) u d (P u) Z + omegaLFlat L u (fderiv ℝ P u d) Z = 0 := by
    have hev0 : (fun x ↦ omegaLFlat L x (P x) Z) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnhds] with x hx using hP_zero x hx Z
    have h0 : fderiv ℝ (fun x ↦ omegaLFlat L x (P x) Z) u d = 0 := by
      rw [hev0.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv]; rfl
    rw [hfB hdP (differentiableAt_const Z) d, (hasFDerivAt_const (𝕜 := ℝ) Z u).fderiv] at h0
    rw [zero_apply, map_zero, zero_add] at h0
    linarith
  have hXP_var :
      fderiv ℝ (omegaLFlat L) u Y (X_E u) (P u) + omegaLFlat L u (X_E u) (fderiv ℝ P u Y) = 0 := by
    have hev0 : (fun x ↦ omegaLFlat L x (X_E x) (P x)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnhds] with x hx
      rw [omegaLFlat_apply, hskew_x, ← omegaLFlat_apply, hP_zero x hx (X_E x), neg_zero]
    have h0 : fderiv ℝ (fun x ↦ omegaLFlat L x (X_E x) (P x)) u Y = 0 := by
      rw [hev0.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv]; rfl
    rw [hfB hdX hdP Y] at h0
    have ht : omegaLFlat L u (fderiv ℝ X_E u Y) (P u) = 0 := by
      rw [omegaLFlat_apply, hskew_x, ← omegaLFlat_apply, hP_zero u hu _, neg_zero]
    linarith
  have hd_β : extDeriv (constraintOneForm L X_E) u ![P u, Y] =
      -(fderiv ℝ (fun x ↦ omegaLFlat L x (X_E x) Y) u (P u) -
        fderiv ℝ (fun x ↦ omegaLFlat L x (X_E x) (P u)) u Y) := by
    have hr0 : Fin.removeNth (0 : Fin 2) ![P u, Y] = ![Y] := funext fun i ↦ by fin_cases i; rfl
    have hr1 : Fin.removeNth (1 : Fin 2) ![P u, Y] = ![P u] := funext fun i ↦ by fin_cases i; rfl
    rw [extDeriv_apply hdβ, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1]
    have hβZ (Z : E × E) : (fun x ↦ constraintOneForm L X_E x ![Z]) =
        fun x ↦ fderiv ℝ (lagrangianLinearEnergy L) x Z - omegaLFlat L x (X_E x) Z :=
      funext fun x ↦ by rw [constraintOneForm_apply, Matrix.cons_val_zero, omegaLFlat_apply]
    rw [hβZ Y, hβZ (P u)]
    have hdEY (Z : E × E) : DifferentiableAt ℝ
        (fun x ↦ fderiv ℝ (lagrangianLinearEnergy L) x Z) u :=
      (ContinuousLinearMap.apply ℝ ℝ Z).differentiableAt.comp u
        ((hE2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hdBX (Z : E × E) : DifferentiableAt ℝ (fun x ↦ omegaLFlat L x (X_E x) Z) u :=
      ((hdB.hasFDerivAt.clm_apply hdX.hasFDerivAt).clm_apply
        (hasFDerivAt_const (𝕜 := ℝ) Z u)).differentiableAt
    rw [fderiv_fun_sub (hdEY Y) (hdBX Y), fderiv_fun_sub (hdEY (P u)) (hdBX (P u)),
      sub_apply, sub_apply]
    have hsymmE : fderiv ℝ (fun x ↦ fderiv ℝ (lagrangianLinearEnergy L) x Y) u (P u) =
        fderiv ℝ (fun x ↦ fderiv ℝ (lagrangianLinearEnergy L) x (P u)) u Y := by
      have hs := hE2.isSymmSndFDerivAt (by simp)
      have hev (Z W : E × E) :
          fderiv ℝ (fun x ↦ fderiv ℝ (lagrangianLinearEnergy L) x Z) u W =
            fderiv ℝ (fderiv ℝ (lagrangianLinearEnergy L)) u W Z := by
        have hc := (ContinuousLinearMap.apply ℝ ℝ Z).hasFDerivAt.comp u
          ((hE2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ Z) ∘
          fderiv ℝ (lagrangianLinearEnergy L)) u W = _
        rw [hc.fderiv]; rfl
      rw [hev Y (P u), hev (P u) Y, hs.eq (P u) Y]
    linarith
  have hc0 : (![X_E u, P u, Y] : Fin 3 → E × E) 0 = X_E u := rfl
  have hc1 : (![X_E u, P u, Y] : Fin 3 → E × E) 1 = P u := rfl
  have hc2 : (![X_E u, P u, Y] : Fin 3 → E × E) 2 = Y := rfl
  rw [hrem0, hrem1, hrem2, hc0, hc1, hc2, hconst (P u) Y (X_E u), hconst (X_E u) Y (P u),
    hconst (X_E u) (P u) Y] at hclosed
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow] at hclosed
  have hB1 := hfB hdX (differentiableAt_const Y) (P u)
  rw [(hasFDerivAt_const (𝕜 := ℝ) Y u).fderiv, zero_apply, map_zero, zero_add] at hB1
  have hB2 : fderiv ℝ (fun x ↦ omegaLFlat L x (X_E x) (P u)) u Y =
      omegaLFlat L u (fderiv ℝ X_E u Y) (P u) + fderiv ℝ (omegaLFlat L) u Y (X_E u) (P u) := by
    have := hfB hdX (differentiableAt_const (P u)) Y
    rw [(hasFDerivAt_const (𝕜 := ℝ) (P u) u).fderiv, zero_apply, map_zero, zero_add] at this
    exact this
  have hP0 : omegaLFlat L u (fderiv ℝ X_E u Y) (P u) = 0 := by
    rw [omegaLFlat_apply, hskew_x, ← omegaLFlat_apply, hP_zero u hu _, neg_zero]
  have hpv := hP_var Y (X_E u)
  have hbr : lagrangianOmega L u ![VectorField.lieBracket ℝ X_E P u, Y] =
      omegaLFlat L u (fderiv ℝ P u (X_E u)) Y - omegaLFlat L u (fderiv ℝ X_E u (P u)) Y := by
    rw [← omegaLFlat_apply, VectorField.lieBracket, map_sub, sub_apply]
  linarith [hd_β, hclosed, hB1, hB2, hP0, hpv, hbr, hXP_var]

/-- Vanishing of `i_G dβ[X_EL]` on `U` when `X_EL` normalizes `vertNullSubspace L`: for `C^1`
`X_EL` and differentiable `G` with `IsVertNullSectionOn L U G` (`ContDiffOn ℝ 3 L U`),
`extDeriv (constraintOneForm L X_EL) u ![G u, Y] = 0`. -/
theorem extDeriv_constraintOneForm_vertNull {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {X_EL G : E × E → E × E}
    (hX_EL : ContDiffOn ℝ 1 X_EL U) (hnorm : IsVertNullNormalizerOn L U X_EL)
    (hG_diff : DifferentiableOn ℝ G U) (hG : IsVertNullSectionOn L U G)
    {u : E × E} (hu : u ∈ U) (Y : E × E) :
    extDeriv (constraintOneForm L X_EL) u ![G u, Y] = 0 := by
  have hG_ker : ∀ x ∈ U, G x ∈ omegaLKer L x := fun x hx ↦
    vertNullSubspace_le_omegaLKer ((hL.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))
      (isVertNullSectionOn_iff.mp hG x hx)
  rw [← lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm hU hL hX_EL hG_diff hG_ker hu Y]
  have hbr_ker : VectorField.lieBracket ℝ X_EL G u ∈ omegaLKer L u :=
    vertNullSubspace_le_omegaLKer ((hL.contDiffAt (hU.mem_nhds hu)).of_le (by norm_num))
      ((isVertNullNormalizerOn_iff.mp hnorm).2.2 G hG_diff hG u hu)
  rw [← omegaLFlat_apply, mem_omegaLKer_iff_flat.mp hbr_ker, zero_apply]

/-- Quotient well-definedness of `Sym` modulo `vertNullSubspace L`: when `X_EL` is `C^1` on open
`U` (`ContDiffOn ℝ 3 L U`) and normalizes `vertNullSubspace L`, `IsSymmetryGeneratorOn L U X_EL`
is invariant under `VertNullEquivOn L U` on differentiable sections. -/
theorem isSymmetryGeneratorOn_congr {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {X_EL P₁ P₂ : E × E → E × E}
    (hX_EL : ContDiffOn ℝ 1 X_EL U) (hnorm : IsVertNullNormalizerOn L U X_EL)
    (hP₁_diff : DifferentiableOn ℝ P₁ U) (hP₂_diff : DifferentiableOn ℝ P₂ U)
    (heq : VertNullEquivOn L U P₁ P₂) :
    IsSymmetryGeneratorOn L U X_EL P₁ ↔ IsSymmetryGeneratorOn L U X_EL P₂ := by
  have hβ_diff : DifferentiableOn ℝ (constraintOneForm L X_EL) U :=
    (contDiffOn_constraintOneForm hU hL hX_EL).differentiableOn one_ne_zero
  rw [isSymmetryGeneratorOn_iff_extDeriv hU hP₁_diff hβ_diff,
    isSymmetryGeneratorOn_iff_extDeriv hU hP₂_diff hβ_diff,
    isOmegaLBarKerSectionOn_congr hU hL hP₁_diff hP₂_diff heq]
  refine and_congr_right fun _ ↦ forall₂_congr fun u hu ↦ forall_congr' fun Y ↦ ?_
  have huU : u ∈ U := (mem_firstOrderConstraintSet_iff.mp hu).1
  have hG_sec : IsVertNullSectionOn L U (P₁ - P₂) :=
    isVertNullSectionOn_iff.mpr (vertNullEquivOn_iff.mp heq)
  have hG0 := extDeriv_constraintOneForm_vertNull hU hL hX_EL hnorm (hP₁_diff.sub hP₂_diff)
    hG_sec huU Y
  have hlin : extDeriv (constraintOneForm L X_EL) u ![P₁ u, Y] =
      extDeriv (constraintOneForm L X_EL) u ![P₂ u, Y] +
        extDeriv (constraintOneForm L X_EL) u ![(P₁ - P₂) u, Y] := by
    let η := extDeriv (constraintOneForm L X_EL) u
    have hcons (a : E × E) : η.curryLeft a ![Y] = η ![a, Y] :=
      ContinuousAlternatingMap.curryLeft_apply_apply η a ![Y]
    have hm : η.curryLeft (P₂ u + (P₁ - P₂) u) ![Y] =
        η.curryLeft (P₂ u) ![Y] + η.curryLeft ((P₁ - P₂) u) ![Y] := by
      rw [map_add, ContinuousAlternatingMap.add_apply]
    have hp : P₂ u + (P₁ - P₂) u = P₁ u := add_sub_cancel (P₂ u) (P₁ u)
    rwa [hp, hcons, hcons, hcons] at hm
  rw [hlin, hG0, add_zero]

/-- Involutivity of symmetry generators (`Sym`): in finite dimensions with locally constant
Hessian nullity on open `U` (`ContDiffOn ℝ 3 L U`) and `C^2` vector field `X_E`, if `P₁, P₂` are
`C^2` sections of `ker̄ Ω_L` satisfying `i_{P_i} dβ[X_E] = 0` on `U`, then `[P₁, P₂]` satisfies
`IsSymmetryGeneratorOn L U X_E [P₁, P₂]` (and `i_{[P₁, P₂]} dβ[X_E] = 0` on `U`). -/
theorem lieBracket_isSymmetryGeneratorOn [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {X_E P₁ P₂ : E × E → E × E} (hX_E : ContDiffOn ℝ 2 X_E U)
    (hP₁_smooth : ContDiffOn ℝ 2 P₁ U) (hP₂_smooth : ContDiffOn ℝ 2 P₂ U)
    (hP₁ : IsOmegaLBarKerSectionOn L U P₁) (hP₂ : IsOmegaLBarKerSectionOn L U P₂)
    (hdβ₁ : ∀ u ∈ U, ∀ Y : E × E, extDeriv (constraintOneForm L X_E) u ![P₁ u, Y] = 0)
    (hdβ₂ : ∀ u ∈ U, ∀ Y : E × E, extDeriv (constraintOneForm L X_E) u ![P₂ u, Y] = 0) :
    IsSymmetryGeneratorOn L U X_E (VectorField.lieBracket ℝ P₁ P₂) ∧
      ∀ u ∈ U, ∀ Y : E × E,
        extDeriv (constraintOneForm L X_E) u ![VectorField.lieBracket ℝ P₁ P₂ u, Y] = 0 := by
  have hX1 : ContDiffOn ℝ 1 X_E U := hX_E.of_le (by norm_num)
  have hP₁_diff : DifferentiableOn ℝ P₁ U := hP₁_smooth.differentiableOn two_ne_zero
  have hP₂_diff : DifferentiableOn ℝ P₂ U := hP₂_smooth.differentiableOn two_ne_zero
  have hbr_bar : IsOmegaLBarKerSectionOn L U (VectorField.lieBracket ℝ P₁ P₂) :=
    lieBracket_isOmegaLBarKerSectionOn hU hL hrank hP₁_smooth hP₂_smooth hP₁ hP₂
  rcases isOmegaLBarKerSectionOn_iff.mp hP₁ with ⟨_, _, hP₁_ker, _⟩
  rcases isOmegaLBarKerSectionOn_iff.mp hP₂ with ⟨_, _, hP₂_ker, _⟩
  have hbr_ker : ∀ x ∈ U, VectorField.lieBracket ℝ P₁ P₂ x ∈ omegaLKer L x :=
    (isOmegaLBarKerSectionOn_iff.mp hbr_bar).2.2.1
  have hbr_diff : DifferentiableOn ℝ (VectorField.lieBracket ℝ P₁ P₂) U := fun x hx ↦
    ((hP₁_smooth.contDiffAt (hU.mem_nhds hx)).lieBracket_vectorField
      (hP₂_smooth.contDiffAt (hU.mem_nhds hx)) (m := 1) (by norm_num)).differentiableAt one_ne_zero
      |>.differentiableWithinAt
  have hXP₁_ker : ∀ x ∈ U, VectorField.lieBracket ℝ X_E P₁ x ∈ omegaLKer L x := fun x hx ↦
    mem_omegaLKer_iff_flat.mpr (ContinuousLinearMap.ext fun Y ↦ by
      rw [omegaLFlat_apply, lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm hU hL hX1
        hP₁_diff hP₁_ker hx Y, hdβ₁ x hx Y]; rfl)
  have hXP₂_ker : ∀ x ∈ U, VectorField.lieBracket ℝ X_E P₂ x ∈ omegaLKer L x := fun x hx ↦
    mem_omegaLKer_iff_flat.mpr (ContinuousLinearMap.ext fun Y ↦ by
      rw [omegaLFlat_apply, lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm hU hL hX1
        hP₂_diff hP₂_ker hx Y, hdβ₂ x hx Y]; rfl)
  have hXP₁_diff : DifferentiableOn ℝ (VectorField.lieBracket ℝ X_E P₁) U := fun x hx ↦
    ((hX_E.contDiffAt (hU.mem_nhds hx)).lieBracket_vectorField
      (hP₁_smooth.contDiffAt (hU.mem_nhds hx)) (m := 1) (by norm_num)).differentiableAt one_ne_zero
      |>.differentiableWithinAt
  have hXP₂_diff : DifferentiableOn ℝ (VectorField.lieBracket ℝ X_E P₂) U := fun x hx ↦
    ((hX_E.contDiffAt (hU.mem_nhds hx)).lieBracket_vectorField
      (hP₂_smooth.contDiffAt (hU.mem_nhds hx)) (m := 1) (by norm_num)).differentiableAt one_ne_zero
      |>.differentiableWithinAt
  have hdβ_br : ∀ u ∈ U, ∀ Y : E × E,
      extDeriv (constraintOneForm L X_E) u ![VectorField.lieBracket ℝ P₁ P₂ u, Y] = 0 := by
    intro u hu Y
    rw [← lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm hU hL hX1 hbr_diff hbr_ker hu Y]
    have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
    have hjac := VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (n := 2) (by simp)
      (hX_E.contDiffAt hnhds) (hP₁_smooth.contDiffAt hnhds) (hP₂_smooth.contDiffAt hnhds)
    have hmem :
        VectorField.lieBracket ℝ X_E (VectorField.lieBracket ℝ P₁ P₂) u ∈ omegaLKer L u := by
      rw [hjac]
      exact Submodule.add_mem _
        (lieBracket_mem_omegaLKer hU hL hXP₁_diff hP₂_diff hXP₁_ker hP₂_ker u hu)
        (lieBracket_mem_omegaLKer hU hL hP₁_diff hXP₂_diff hP₁_ker hXP₂_ker u hu)
    rw [← omegaLFlat_apply, mem_omegaLKer_iff_flat.mp hmem, zero_apply]
  have hβ_diff : DifferentiableOn ℝ (constraintOneForm L X_E) U :=
    (contDiffOn_constraintOneForm hU hL hX1).differentiableOn one_ne_zero
  exact ⟨(isSymmetryGeneratorOn_iff_extDeriv hU hbr_diff hβ_diff).mpr
    ⟨hbr_bar, fun u hu Y ↦ hdβ_br u (mem_firstOrderConstraintSet_iff.mp hu).1 Y⟩, hdβ_br⟩

/-- Pointwise vertical-null upgrade for `X_EL ∈ Sol̄`: if `L_G β[X_EL](u) = 0`, then
`[G, X_EL](u) ∈ vertNullSubspace L u`. -/
theorem lieBracket_mem_vertNullSubspace_of_lieDerivOneForm_eq_zero {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {X_EL G : E × E → E × E}
    (hX_EL : ContDiffOn ℝ 1 X_EL U) (hsol : IsEulerLagrangeEnergySolutionOn L U X_EL)
    (hG_diff : DifferentiableOn ℝ G U) (hG : IsVertNullSectionOn L U G)
    {u : E × E} (hu : u ∈ U) (hLβ : lieDerivOneForm G (constraintOneForm L X_EL) u = 0) :
    VectorField.lieBracket ℝ G X_EL u ∈ vertNullSubspace L u := by
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hL2 : ContDiffAt ℝ 2 L u := (hL.contDiffAt hnhds).of_le (by norm_num)
  have hG_ker : ∀ x ∈ U, G x ∈ omegaLKer L x := fun x hx ↦
    vertNullSubspace_le_omegaLKer ((hL.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))
      (isVertNullSectionOn_iff.mp hG x hx)
  have hev0 : (fun x ↦ constraintOneForm L X_EL x ![G x]) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with x hx
    exact constraintOneForm_apply_vertNull
      ((hL.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))
      (isVertNullSectionOn_iff.mp hG x hx)
  have hker : VectorField.lieBracket ℝ G X_EL u ∈ omegaLKer L u := by
    rw [VectorField.lieBracket_swap]
    refine Submodule.neg_mem _ (mem_omegaLKer_iff_flat.mpr (ContinuousLinearMap.ext fun Y ↦ ?_))
    rw [omegaLFlat_apply, zero_apply,
      lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm hU hL hX_EL hG_diff hG_ker hu Y]
    have hc := lieDerivOneForm_eq_extDeriv_add (hG_diff.differentiableAt hnhds)
      (((contDiffOn_constraintOneForm hU hL hX_EL).contDiffAt hnhds).differentiableAt one_ne_zero)
      Y
    have h0 : extDeriv (zeroFormOfFun fun x ↦ constraintOneForm L X_EL x ![G x]) u ![Y] = 0 := by
      have hd : DifferentiableAt ℝ (fun x ↦ constraintOneForm L X_EL x ![G x]) u :=
        hev0.differentiableAt_iff.mpr (differentiableAt_const 0)
      rw [extDeriv_zeroFormOfFun_apply hd, Matrix.cons_val_zero, hev0.fderiv_eq,
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv, zero_apply]
    have hLY : lieDerivOneForm G (constraintOneForm L X_EL) u ![Y] = 0 := by rw [hLβ]; rfl
    linarith
  exact (mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer hL2 hker).mp
    ((isEulerLagrangeEnergySolutionOn_iff.mp hsol).2.2.2 G hG_diff hG u hu)

/-- Equivalence between `IsEulerLagrangeEnergySolutionOn` paired with `i_G dβ[X_EL] = 0` on `U`
and the joint condition `IsEnergySolutionOn L U X_EL ∧ IsVertNullNormalizerOn L U X_EL`. -/
theorem isEulerLagrangeEnergySolutionOn_and_extDeriv_vertNull_iff {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {X_EL : E × E → E × E}
    (hX_EL : ContDiffOn ℝ 1 X_EL U) :
    (IsEulerLagrangeEnergySolutionOn L U X_EL ∧
        ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
          ∀ u ∈ U, ∀ Y : E × E, extDeriv (constraintOneForm L X_EL) u ![G u, Y] = 0) ↔
      IsEnergySolutionOn L U X_EL ∧ IsVertNullNormalizerOn L U X_EL := by
  refine ⟨fun ⟨hsol, hdβ⟩ ↦ ⟨(isEulerLagrangeEnergySolutionOn_iff.mp hsol).2.2.1,
    isVertNullNormalizerOn_iff.mpr
      ⟨hU, hX_EL.differentiableOn one_ne_zero, fun G hG_diff hG u hu ↦ ?_⟩⟩,
    fun ⟨hsol, hnorm⟩ ↦ ⟨?_, fun G hG_diff hG u hu Y ↦
      extDeriv_constraintOneForm_vertNull hU hL hX_EL hnorm hG_diff hG hu Y⟩⟩
  · have hL2 : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds hu)).of_le (by norm_num)
    have hG_ker : ∀ x ∈ U, G x ∈ omegaLKer L x := fun x hx ↦
      vertNullSubspace_le_omegaLKer ((hL.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))
        (isVertNullSectionOn_iff.mp hG x hx)
    have hker : VectorField.lieBracket ℝ X_EL G u ∈ omegaLKer L u :=
      mem_omegaLKer_iff_flat.mpr (ContinuousLinearMap.ext fun Y ↦ by
        rw [omegaLFlat_apply, zero_apply,
          lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm hU hL hX_EL hG_diff hG_ker
            hu Y, hdβ G hG_diff hG u hu Y])
    have hvert : VectorField.lieBracket ℝ X_EL G u ∈ vertSubspace E := by
      rw [VectorField.lieBracket_swap]
      exact Submodule.neg_mem _
        ((isEulerLagrangeEnergySolutionOn_iff.mp hsol).2.2.2 G hG_diff hG u hu)
    exact (mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer hL2 hker).mp hvert
  · refine isEulerLagrangeEnergySolutionOn_iff.mpr
      ⟨hU, hX_EL.differentiableOn one_ne_zero, hsol, fun G hG_diff hG u hu ↦ ?_⟩
    rw [VectorField.lieBracket_swap]
    exact Submodule.neg_mem _ (mem_vertSubspace_iff.mpr
      (mem_vertNullSubspace_iff.mp
        ((isVertNullNormalizerOn_iff.mp hnorm).2.2 G hG_diff hG u hu)).1)

/-- Pointwise Lemma 6 (`\label{X_EL}`) on `firstOrderConstraintSet L U`: if `P` satisfies
`IsSymmetryGeneratorOn L U X_EL P`, then `[X_EL, P](u) ∈ omegaLKer L u` for every
`u ∈ firstOrderConstraintSet L U`. -/
theorem lieBracket_mem_omegaLKer_of_isSymmetryGeneratorOn {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {X_EL P : E × E → E × E}
    (hX_EL : ContDiffOn ℝ 1 X_EL U) (hP_diff : DifferentiableOn ℝ P U)
    (hsym : IsSymmetryGeneratorOn L U X_EL P) {u : E × E}
    (hu : u ∈ firstOrderConstraintSet L U) :
    VectorField.lieBracket ℝ X_EL P u ∈ omegaLKer L u := by
  have hβ_diff : DifferentiableOn ℝ (constraintOneForm L X_EL) U :=
    (contDiffOn_constraintOneForm hU hL hX_EL).differentiableOn one_ne_zero
  rcases (isSymmetryGeneratorOn_iff_extDeriv hU hP_diff hβ_diff).mp hsym with ⟨hP_bar, hdβ⟩
  refine mem_omegaLKer_iff_flat.mpr (ContinuousLinearMap.ext fun Y ↦ ?_)
  rw [omegaLFlat_apply, zero_apply, lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm hU
    hL hX_EL hP_diff (isOmegaLBarKerSectionOn_iff.mp hP_bar).2.2.1
    (mem_firstOrderConstraintSet_iff.mp hu).1 Y, hdβ u hu Y]

/-- Global Lemma 6 (`\label{X_EL}`, `[X_EL, P] ∈ ker̄ Ω_L`): in finite dimensions with locally
constant Hessian nullity on open `U` (`ContDiffOn ℝ 3 L U`), if `X_EL, P` are `C^2` on `U`, `X_EL`
normalizes `vertNullSubspace L`, `P ∈ ker̄ Ω_L`, and `i_P dβ[X_EL] = 0` on `U`, then
`IsOmegaLBarKerSectionOn L U (VectorField.lieBracket ℝ X_EL P)`. -/
theorem lieBracket_isOmegaLBarKerSectionOn_of_symmetry [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {X_EL P : E × E → E × E} (hX_EL : ContDiffOn ℝ 2 X_EL U) (hP_smooth : ContDiffOn ℝ 2 P U)
    (hnorm : IsVertNullNormalizerOn L U X_EL) (hP : IsOmegaLBarKerSectionOn L U P)
    (hdβ : ∀ u ∈ U, ∀ Y : E × E, extDeriv (constraintOneForm L X_EL) u ![P u, Y] = 0) :
    IsOmegaLBarKerSectionOn L U (VectorField.lieBracket ℝ X_EL P) := by
  have hX1 : ContDiffOn ℝ 1 X_EL U := hX_EL.of_le (by norm_num)
  have hX_diff : DifferentiableOn ℝ X_EL U := hX_EL.differentiableOn two_ne_zero
  have hP_diff : DifferentiableOn ℝ P U := hP_smooth.differentiableOn two_ne_zero
  rcases isOmegaLBarKerSectionOn_iff.mp hP with ⟨_, _, hP_ker, hP_vert⟩
  rcases isVertNullNormalizerOn_iff.mp hnorm with ⟨_, _, hnorm_br⟩
  have hbr_diff : DifferentiableOn ℝ (VectorField.lieBracket ℝ X_EL P) U := fun x hx ↦
    ((hX_EL.contDiffAt (hU.mem_nhds hx)).lieBracket_vectorField
      (hP_smooth.contDiffAt (hU.mem_nhds hx)) (m := 1) (by norm_num)).differentiableAt
      one_ne_zero |>.differentiableWithinAt
  refine isOmegaLBarKerSectionOn_iff.mpr ⟨hU, hbr_diff, fun u hu ↦ mem_omegaLKer_iff_flat.mpr
    (ContinuousLinearMap.ext fun Y ↦ by
      rw [omegaLFlat_apply, zero_apply, lagrangianOmega_lieBracket_eq_extDeriv_constraintOneForm
        hU hL hX1 hP_diff hP_ker hu Y, hdβ u hu Y]), ?_⟩
  intro G hG_diff hG u hu
  have hG1 : ∀ x ∈ U, (G x).1 = 0 := fun x hx ↦
    (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x hx)).1
  have hGX : ∀ x ∈ U, VectorField.lieBracket ℝ G X_EL x ∈ vertNullSubspace L x := fun x hx ↦ by
    rw [VectorField.lieBracket_swap]
    exact Submodule.neg_mem _ (hnorm_br G hG_diff hG x hx)
  have hGP : VectorField.lieBracket ℝ G P u ∈ vertNullSubspace L u :=
    lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL hP_diff hP hG_diff hG u hu
  obtain ⟨H₁, hH₁_diff, hH₁_sec, hH₁_u⟩ :=
    exists_differentiableOn_vertNullSection_apply_eq hU hL hu (hrank u hu) (hGX u hu)
  obtain ⟨H₂, hH₂_diff, hH₂_sec, hH₂_u⟩ :=
    exists_differentiableOn_vertNullSection_apply_eq hU hL hu (hrank u hu) hGP
  have ht1 : fderiv ℝ (fun z ↦ (P z).1) u (VectorField.lieBracket ℝ G X_EL u) = 0 := by
    rw [← hH₁_u, ← fst_lieBracket_of_vert hU hu (hH₁_diff.differentiableAt (hU.mem_nhds hu))
      (hP_diff.differentiableAt (hU.mem_nhds hu))
      (fun x hx ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hH₁_sec x hx)).1)]
    exact mem_vertSubspace_iff.mp (hP_vert H₁ hH₁_diff hH₁_sec u hu)
  have ht2 : fderiv ℝ (fun z ↦ (X_EL z).1) u (VectorField.lieBracket ℝ G P u) = 0 := by
    rw [← hH₂_u, ← fst_lieBracket_of_vert hU hu (hH₂_diff.differentiableAt (hU.mem_nhds hu))
      (hX_diff.differentiableAt (hU.mem_nhds hu))
      (fun x hx ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hH₂_sec x hx)).1),
      VectorField.lieBracket_swap, Prod.fst_neg, neg_eq_zero]
    exact (mem_vertNullSubspace_iff.mp (hnorm_br H₂ hH₂_diff hH₂_sec u hu)).1
  rw [mem_vertSubspace_iff, fst_lieBracket_vertNull_lieBracket hU hu hG_diff hG1 hX_EL hP_smooth
    (fun x hx ↦ (mem_vertNullSubspace_iff.mp (hGX x hx)).1)
    (fun x hx ↦ mem_vertSubspace_iff.mp (hP_vert G hG_diff hG x hx)),
    ht1, ht2, sub_self]

/-- Family `O_{EL}(u₀)` (Theorem 7) of Euler–Lagrange integral curves in `U` on time domain `I` with
initial condition `γ t₀ = u₀`. -/
def eulerLagrangeFlowOrbit (L : E × E → ℝ) (U : Set (E × E)) (I : Set ℝ) (t₀ : ℝ)
    (u₀ : E × E) : Set (ℝ → E × E) :=
  {γ | (∀ t ∈ I, γ t ∈ U) ∧ γ t₀ = u₀ ∧
    ∃ X_EL : E × E → E × E, ContDiffOn ℝ 2 X_EL U ∧
      IsEnergySolutionOn L U X_EL ∧ IsVertNullNormalizerOn L U X_EL ∧
      ∀ t ∈ I, HasDerivAt γ (X_EL (γ t)) t}

theorem eulerLagrangeFlowOrbit_def (L : E × E → ℝ) (U : Set (E × E)) (I : Set ℝ) (t₀ : ℝ)
    (u₀ : E × E) :
    eulerLagrangeFlowOrbit L U I t₀ u₀ =
      {γ | (∀ t ∈ I, γ t ∈ U) ∧ γ t₀ = u₀ ∧
        ∃ X_EL : E × E → E × E, ContDiffOn ℝ 2 X_EL U ∧
          IsEnergySolutionOn L U X_EL ∧ IsVertNullNormalizerOn L U X_EL ∧
          ∀ t ∈ I, HasDerivAt γ (X_EL (γ t)) t} := by
  rfl

@[simp, grind =]
theorem mem_eulerLagrangeFlowOrbit_iff {L : E × E → ℝ} {U : Set (E × E)} {I : Set ℝ}
    {t₀ : ℝ} {u₀ : E × E} {γ : ℝ → E × E} :
    γ ∈ eulerLagrangeFlowOrbit L U I t₀ u₀ ↔
      (∀ t ∈ I, γ t ∈ U) ∧ γ t₀ = u₀ ∧
        ∃ X_EL : E × E → E × E, ContDiffOn ℝ 2 X_EL U ∧
          IsEnergySolutionOn L U X_EL ∧ IsVertNullNormalizerOn L U X_EL ∧
          ∀ t ∈ I, HasDerivAt γ (X_EL (γ t)) t :=
  Iff.rfl

private theorem constraintOneForm_singularBenchmark_solvf (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    constraintOneForm singularBenchmarkLagrangian
      (fun x ↦ (x.2, (-2 * x.1.1, (0 : ℝ)))) u = 0 := by
  have hL2 : ContDiffAt ℝ 2 singularBenchmarkLagrangian u :=
    contDiff_singularBenchmarkLagrangian.contDiffAt.of_le (by simp)
  have hN0 : lagrangianMixedDeriv singularBenchmarkLagrangian u = 0 := by
    rw [lagrangianMixedDeriv_def, show (fun q ↦ (linearLegendreMap singularBenchmarkLagrangian
      (q, u.2)).2) = fun _ ↦ u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ from
      funext fun q ↦ linearLegendreMap_singularBenchmarkLagrangian_snd (q, u.2),
      (hasFDerivAt_const (𝕜 := ℝ) (u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u.1).fderiv]
  have hE_eq (q : ℝ × ℝ) : lagrangianLinearEnergy singularBenchmarkLagrangian (q, u.2) =
      (1 / 2 : ℝ) * u.2.1 ^ 2 + q.1 * q.1 := by
    rw [lagrangianLinearEnergy_def, linearLegendreMap_singularBenchmarkLagrangian_snd,
      singularBenchmarkLagrangian_def]
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have hdE : HasFDerivAt (fun q : ℝ × ℝ ↦ lagrangianLinearEnergy singularBenchmarkLagrangian
      (q, u.2)) ((2 * u.1.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) u.1 := by
    rw [funext hE_eq]
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u.1 :=
      hasFDerivAt_fst
    refine ((hasFDerivAt_const (𝕜 := ℝ) ((1 / 2 : ℝ) * u.2.1 ^ 2) u.1).add
      (h1.mul h1)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [zero_add, add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  rw [constraintOneForm_eq_zero_iff_solvf hL2 rfl]
  intro δq
  rw [omegaMqFlat_apply, solvfForceForm_apply, hdE.fderiv, lagrangianForceBilin_apply, hN0,
    lagrangianHessian_singularBenchmarkLagrangian_apply]
  simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, zero_apply, sub_self,
    add_zero]
  ring

/-- Initial-point shift counterexample for Theorem 7 on `singularBenchmarkLagrangian`: the gauge
generator `P _ = ((0, 1), (0, 0))` belongs to `Sym` for
`X̄_L((q₁, q₂), (v₁, v₂)) = ((v₁, 0), (-2 q₁, 0))` and its flow
`Φ ε u = ((u.1.1, u.1.2 + ε), u.2)` maps the stationary orbit `γ ≡ 0` in `O_{EL}(0)` outside
`O_{EL}(0)` whenever `ε ≠ 0` (shifting the initial point to `Φ ε 0`). -/
theorem flow_shifts_initial_point_singularBenchmark :
    let L := singularBenchmarkLagrangian
    let Xbar : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun u ↦ ((u.2.1, 0), (-2 * u.1.1, 0))
    let P₀ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun _ ↦ ((0, 1), (0, 0))
    let Φ : ℝ → (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun ε u ↦ ((u.1.1, u.1.2 + ε), u.2)
    let γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun _ ↦ ((0, 0), (0, 0))
    IsSymmetryGeneratorOn L Set.univ Xbar P₀ ∧
      γ ∈ eulerLagrangeFlowOrbit L Set.univ Set.univ 0 ((0, 0), (0, 0)) ∧
      ∀ ε : ℝ, ε ≠ 0 →
        (fun t ↦ Φ ε (γ t)) ∉
          eulerLagrangeFlowOrbit L Set.univ Set.univ 0 ((0, 0), (0, 0)) := by
  intro L Xbar P₀ Φ γ
  have hN0 (u : (ℝ × ℝ) × (ℝ × ℝ)) : lagrangianMixedDeriv L u = 0 := by
    rw [lagrangianMixedDeriv_def, show (fun q ↦ (linearLegendreMap L (q, u.2)).2) =
      fun _ ↦ u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ from
      funext fun q ↦ linearLegendreMap_singularBenchmarkLagrangian_snd (q, u.2),
      (hasFDerivAt_const (𝕜 := ℝ) (u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u.1).fderiv]
  have hP_ker (u : (ℝ × ℝ) × (ℝ × ℝ)) : P₀ u ∈ omegaLKer L u := by
    have hL2 : ContDiffAt ℝ 2 L u :=
      contDiff_singularBenchmarkLagrangian.contDiffAt.of_le (by simp)
    refine (mem_omegaLKer_iff hL2).mpr ⟨?_, fun w ↦ ?_⟩
    · rw [hessianKer_singularBenchmarkLagrangian]
      exact Submodule.subset_span rfl
    · have h0 := congr_arg (fun T : StrongDual ℝ (ℝ × ℝ) ↦ T w)
        (mem_hessianKer_iff.mp (Submodule.zero_mem (hessianKer L u)))
      have h00 : lagrangianHessian L u (0, 0) w = 0 := by
        rw [← Prod.zero_eq_mk]
        exact h0.trans rfl
      simp only [P₀, lagrangianForceBilin_apply, hN0 u, zero_apply, h00, sub_zero, neg_zero]
  have hP_bar : IsOmegaLBarKerSectionOn L Set.univ P₀ := by
    refine isOmegaLBarKerSectionOn_iff.mpr
      ⟨isOpen_univ, differentiableOn_const _, fun u _ ↦ hP_ker u, fun G hG_diff hG u _ ↦ ?_⟩
    rw [mem_vertSubspace_iff, fst_lieBracket_of_vert isOpen_univ (mem_univ u)
      (hG_diff.differentiableAt Filter.univ_mem) (differentiableAt_const _)
      (fun x _ ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x (mem_univ x))).1),
      (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (1 : ℝ)) u).fderiv, zero_apply]
  have hβ_zero (u : (ℝ × ℝ) × (ℝ × ℝ)) : constraintOneForm L Xbar u = 0 := by
    let X_L : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦ (x.2, (-2 * x.1.1, 0))
    let K : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦ (-x.2.2) • P₀ x
    have hsum : Xbar = X_L + K := funext fun x ↦ by
      ext <;> simp [Xbar, X_L, K, P₀]
    have hKu : K u ∈ omegaLKer L u := Submodule.smul_mem _ (-u.2.2) (hP_ker u)
    rw [hsum, constraintOneForm_add_omegaLKer hKu, constraintOneForm_singularBenchmark_solvf u]
  have hβ_eq0 : constraintOneForm L Xbar = 0 := funext hβ_zero
  have hsym : IsSymmetryGeneratorOn L Set.univ Xbar P₀ := by
    refine (isSymmetryGeneratorOn_iff_extDeriv isOpen_univ (differentiableOn_const _)
      (by rw [hβ_eq0]; exact differentiableOn_const 0)).mpr ⟨hP_bar, fun u _ Y ↦ ?_⟩
    have hd0 : DifferentiableAt ℝ (constraintOneForm L Xbar) u := by
      rw [hβ_eq0]; exact differentiableAt_const 0
    rw [extDeriv_apply hd0, hβ_eq0]
    simp
  have hXbar_smooth : ContDiffOn ℝ 2 Xbar Set.univ := by
    have hc : ContDiff ℝ 2 Xbar := by dsimp only [Xbar]; fun_prop
    exact hc.contDiffOn
  have hnorm : IsVertNullNormalizerOn L Set.univ Xbar := by
    refine isVertNullNormalizerOn_iff.mpr
      ⟨isOpen_univ, hXbar_smooth.differentiableOn two_ne_zero, ?_⟩
    intro G hG_diff hG u _
    have hGu : DifferentiableAt ℝ G u := hG_diff.differentiableAt Filter.univ_mem
    let TX : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)).prod 0).prod
        ((-2 : ℝ) • (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ _ _)).prod 0))
    have hTX_eq : Xbar = TX := funext fun x ↦ by ext <;> simp [Xbar, TX]
    have hfX : fderiv ℝ Xbar u (G u) = 0 := by
      rcases mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG u (mem_univ u)) with
        ⟨hG1, hG2⟩
      rw [hessianKer_singularBenchmarkLagrangian, Submodule.mem_span_singleton] at hG2
      rcases hG2 with ⟨c, hc⟩
      rw [hTX_eq, TX.fderiv, show G u = ((0, 0), c • (0, 1)) from Prod.ext hG1 hc.symm]
      ext <;> simp [TX]
    have hG_fst0 : fderiv ℝ (fun x ↦ (G x).1) u = 0 := by
      have heq : (fun x ↦ (G x).1) = fun _ ↦ ((0 : ℝ), (0 : ℝ)) := funext fun x ↦
        (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x (mem_univ x))).1
      rw [heq, (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (0 : ℝ)) u).fderiv]
    have hG_snd1 : fderiv ℝ (fun x ↦ (G x).2.1) u = 0 := by
      have heq : (fun x ↦ (G x).2.1) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
        have hx := (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x (mem_univ x))).2
        rw [hessianKer_singularBenchmarkLagrangian, Submodule.mem_span_singleton] at hx
        rcases hx with ⟨c, hc⟩
        simpa using (Prod.ext_iff.mp hc).1.symm
      rw [heq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv]
    have hfG1 : (fderiv ℝ G u (Xbar u)).1 = 0 := by
      have hc := ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp u
        hGu.hasFDerivAt).fderiv
      have h0 := congr_arg (fun T ↦ T (Xbar u)) (hc.symm.trans hG_fst0)
      simpa using h0
    have hfG21 : (fderiv ℝ G u (Xbar u)).2.1 = 0 := by
      have hc := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt.comp u hGu.hasFDerivAt).fderiv
      have h0 := congr_arg (fun T ↦ T (Xbar u)) (hc.symm.trans hG_snd1)
      simpa using h0
    rw [VectorField.lieBracket, hfX, sub_zero, mem_vertNullSubspace_iff,
      hessianKer_singularBenchmarkLagrangian, Submodule.mem_span_singleton]
    refine ⟨hfG1, (fderiv ℝ G u (Xbar u)).2.2, ?_⟩
    ext <;> simp [hfG21]
  have hγ_mem : γ ∈ eulerLagrangeFlowOrbit L Set.univ Set.univ 0 ((0, 0), (0, 0)) :=
    ⟨fun _ _ ↦ mem_univ _, rfl, Xbar, hXbar_smooth,
      isEnergySolutionOn_iff.mpr fun u _ ↦ hβ_zero u, hnorm, fun t _ ↦ by
        convert hasDerivAt_const t (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) using 1
        ext <;> simp [γ, Xbar]⟩
  refine ⟨hsym, hγ_mem, fun ε hε hmem ↦ hε ?_⟩
  have hinit := (mem_eulerLagrangeFlowOrbit_iff.mp hmem).2.1
  simpa [Φ, γ] using (Prod.ext_iff.mp (Prod.ext_iff.mp hinit).1).2

private theorem horiz_decomp_of_span_omegaLKer {N₀ : ℕ} {L : E × E → ℝ} {u : E × E}
    {P G : Fin N₀ → E × E} (hG : ∀ m, (G m).1 = 0)
    (hspan : omegaLKer L u ≤ Submodule.span ℝ (Set.range P ∪ Set.range G))
    {Θ : Fin N₀ → StrongDual ℝ E} (hΘ : ∀ m k : Fin N₀, Θ m (P k).1 = if m = k then 1 else 0)
    {K : E × E} (hK : K ∈ omegaLKer L u) :
    K.1 = ∑ m : Fin N₀, (Θ m K.1) • (P m).1 := by
  have hfst : K.1 ∈ Submodule.span ℝ (Set.range fun m : Fin N₀ ↦ (P m).1) := by
    have hmap : K.1 ∈ Submodule.map (LinearMap.fst ℝ E E)
        (Submodule.span ℝ (Set.range P ∪ Set.range G)) := ⟨K, hspan hK, rfl⟩
    rw [Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact Submodule.subset_span ⟨m, rfl⟩
    · simp only [Function.comp_apply, LinearMap.fst_apply, hG m]
      exact Submodule.zero_mem _
  rw [Submodule.mem_span_range_iff_exists_fun] at hfst
  rcases hfst with ⟨c, hc⟩
  have hcm (m : Fin N₀) : Θ m K.1 = c m := by
    rw [← hc, map_sum]
    simp [map_smul, hΘ m]
  simp_rw [hcm]
  exact hc.symm

/-- Leibniz rule for the Lie bracket of a finite linear combination `∑ m ∈ s, f m x • P m x`
with a vector field `W` at `u`. -/
theorem lieBracket_sum_smul_left {ι : Type*} (s : Finset ι) {f : ι → E × E → ℝ}
    {P : ι → E × E → E × E} {W : E × E → E × E} {u : E × E}
    (hf : ∀ m ∈ s, DifferentiableAt ℝ (f m) u) (hP : ∀ m ∈ s, DifferentiableAt ℝ (P m) u) :
    DifferentiableAt ℝ (fun x ↦ ∑ m ∈ s, f m x • P m x) u ∧
      VectorField.lieBracket ℝ (fun x ↦ ∑ m ∈ s, f m x • P m x) W u =
        ∑ m ∈ s, (-(fderiv ℝ (f m) u (W u)) • P m u +
          f m u • VectorField.lieBracket ℝ (P m) W u) := by
  induction s using Finset.cons_induction with
  | empty =>
    exact ⟨differentiableAt_const 0, by
      simp [VectorField.lieBracket, (hasFDerivAt_const (𝕜 := ℝ) (0 : E × E) u).fderiv]⟩
  | cons a s has ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    have hPa := hP a (Finset.mem_cons_self a s)
    have ih' := ih (fun m hm ↦ hf m (Finset.mem_cons_of_mem hm))
      (fun m hm ↦ hP m (Finset.mem_cons_of_mem hm))
    have hfun : (fun x ↦ ∑ m ∈ Finset.cons a s has, f m x • P m x) =
        (fun x ↦ f a x • P a x) + fun x ↦ ∑ m ∈ s, f m x • P m x :=
      funext fun x ↦ Finset.sum_cons has
    refine ⟨hfun ▸ (hfa.smul hPa).add ih'.1, ?_⟩
    have hsm : DifferentiableAt ℝ (fun y ↦ f a y • P a y) u := hfa.smul hPa
    rw [hfun, VectorField.lieBracket_add_left (V := fun y ↦ f a y • P a y) hsm ih'.1,
      VectorField.lieBracket_smul_left hfa hPa, ih'.2, Finset.sum_cons has]

/-- Linear Cauchy system for lifting a SOLVF `X_L` into `Sol̄` (repaired Eq. (65)): for
`X̄_L = X_L + ∑ m, f m • P m + G₀` in a local basis `(P, G)` of `omegaLKer L u` with
`P m ∈ ker̄ Ω_L`, `G n, G₀ ∈ G`, and biorthogonal horizontal functionals `Θ`,
`[X̄_L, G n](u) ∈ vertNullSubspace L u` holds if and only if
`fderiv ℝ (f m) u (G n u) = Θ m u (VectorField.lieBracket ℝ X_L (G n) u).1` for all `m`. -/
theorem lieBracket_solvf_lift_mem_vertNullSubspace_iff {N₀ : ℕ} {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    {X_L G₀ : E × E → E × E} {P G : Fin N₀ → E × E → E × E}
    {f : Fin N₀ → E × E → ℝ} {Θ : Fin N₀ → E × E → StrongDual ℝ E}
    (hXL_diff : DifferentiableOn ℝ X_L U)
    (hP_diff : ∀ m, DifferentiableOn ℝ (P m) U) (hP : ∀ m, IsOmegaLBarKerSectionOn L U (P m))
    (hG : ∀ m, IsVertNullSectionOn L U (G m))
    (hG₀_diff : DifferentiableOn ℝ G₀ U) (hG₀ : IsVertNullSectionOn L U G₀)
    (hf_diff : ∀ m, DifferentiableOn ℝ (f m) U)
    {n : Fin N₀} (hGn_diff : DifferentiableOn ℝ (G n) U) {u : E × E} (hu : u ∈ U)
    (hspan : omegaLKer L u ≤
      Submodule.span ℝ (Set.range (fun m ↦ P m u) ∪ Set.range (fun m ↦ G m u)))
    (hΘ : ∀ m k : Fin N₀, Θ m u (P k u).1 = if m = k then 1 else 0)
    (hXL_ker : VectorField.lieBracket ℝ X_L (G n) u ∈ omegaLKer L u) :
    VectorField.lieBracket ℝ (X_L + (fun x ↦ ∑ m : Fin N₀, f m x • P m x) + G₀) (G n) u ∈
        vertNullSubspace L u ↔
      ∀ m : Fin N₀, fderiv ℝ (f m) u (G n u) =
        Θ m u (VectorField.lieBracket ℝ X_L (G n) u).1 := by
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hL2 : ContDiffAt ℝ 2 L u := (hL.contDiffAt hnhds).of_le (by norm_num)
  have hd_sum := lieBracket_sum_smul_left (W := G n) Finset.univ
    (fun m _ ↦ (hf_diff m).differentiableAt hnhds) (fun m _ ↦ (hP_diff m).differentiableAt hnhds)
  have hPG_vert (m : Fin N₀) : VectorField.lieBracket ℝ (P m) (G n) u ∈ vertNullSubspace L u := by
    rw [VectorField.lieBracket_swap]
    exact Submodule.neg_mem _ (lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL
      (hP_diff m) (hP m) hGn_diff (hG n) u hu)
  have hG₀G_vert : VectorField.lieBracket ℝ G₀ (G n) u ∈ vertNullSubspace L u :=
    lieBracket_mem_vertNullSubspace hU hL hG₀_diff hGn_diff (isVertNullSectionOn_iff.mp hG₀)
      (isVertNullSectionOn_iff.mp (hG n)) u hu
  have hbr_eq :
      VectorField.lieBracket ℝ (X_L + (fun x ↦ ∑ m : Fin N₀, f m x • P m x) + G₀) (G n) u =
        VectorField.lieBracket ℝ X_L (G n) u +
          (∑ m : Fin N₀, (-(fderiv ℝ (f m) u (G n u)) • P m u +
            f m u • VectorField.lieBracket ℝ (P m) (G n) u)) +
          VectorField.lieBracket ℝ G₀ (G n) u := by
    rw [VectorField.lieBracket_add_left ((hXL_diff.differentiableAt hnhds).add hd_sum.1)
      (hG₀_diff.differentiableAt hnhds),
      VectorField.lieBracket_add_left (hXL_diff.differentiableAt hnhds) hd_sum.1, hd_sum.2]
  have hbr_ker :
      VectorField.lieBracket ℝ (X_L + (fun x ↦ ∑ m : Fin N₀, f m x • P m x) + G₀) (G n) u ∈
        omegaLKer L u := by
    rw [hbr_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ hXL_ker (Submodule.sum_mem _ fun m _ ↦ ?_))
      (vertNullSubspace_le_omegaLKer hL2 hG₀G_vert)
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ ((isOmegaLBarKerSectionOn_iff.mp (hP m)).2.2.1 u hu))
      (Submodule.smul_mem _ _ (vertNullSubspace_le_omegaLKer hL2 (hPG_vert m)))
  have hfst_eq :
      (VectorField.lieBracket ℝ (X_L + (fun x ↦ ∑ m : Fin N₀, f m x • P m x) + G₀) (G n) u).1 =
        (VectorField.lieBracket ℝ X_L (G n) u).1 -
          ∑ m : Fin N₀, (fderiv ℝ (f m) u (G n u)) • (P m u).1 := by
    have hm := congr_arg (LinearMap.fst ℝ E E) hbr_eq
    simp only [map_add, map_sum, LinearMap.fst_apply, Prod.smul_fst, neg_smul,
      (mem_vertNullSubspace_iff.mp (hPG_vert _)).1, smul_zero, add_zero,
      (mem_vertNullSubspace_iff.mp hG₀G_vert).1] at hm
    rw [hm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    rfl
  rw [← mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer hL2 hbr_ker,
    mem_vertSubspace_iff, hfst_eq, sub_eq_zero]
  refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · have hm := congr_arg (Θ m u) h
    rw [map_sum] at hm
    simp only [map_smul, hΘ m, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hm
    exact hm.symm
  · simp_rw [h]
    exact horiz_decomp_of_span_omegaLKer
      (fun m ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp (hG m) u hu)).1)
      hspan (hΘ · ·) hXL_ker

/-- Sign counterexample on `singularBenchmarkLagrangian` for the literal minus sign printed in
Eq. (65) (line 1581): with `X_L(u) = (u.2, (-2 u.1.1, 0))`, `P = ((0, 1), (0, 0))`,
`G = ((0, 0), (0, 1))`, and `Θ = snd`, the literal formula `G f = -⟨Θ | [X_L, G]⟩` gives
`f(u) = +u.2.2`, for which `[X_L + f • P, G](u) ∉ vertNullSubspace L u`. -/
theorem solvf_lift_sign_counterexample_singularBenchmark (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    let L := singularBenchmarkLagrangian
    let X_L : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦ (x.2, (-2 * x.1.1, 0))
    let P₀ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun _ ↦ ((0, 1), (0, 0))
    let G₀ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun _ ↦ ((0, 0), (0, 1))
    let Θ : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ ℝ
    let f_lit : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x ↦ x.2.2
    Θ (P₀ u).1 = 1 ∧
      fderiv ℝ f_lit u (G₀ u) = -Θ (VectorField.lieBracket ℝ X_L G₀ u).1 ∧
      VectorField.lieBracket ℝ (X_L + fun x ↦ f_lit x • P₀ x) G₀ u ∉ vertNullSubspace L u := by
  intro L X_L P₀ G₀ Θ f_lit
  let TX : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).prod
      ((-2 : ℝ) • (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod 0))
  have hTX : X_L = TX := funext fun x ↦ by ext <;> simp [X_L, TX]
  let Tf : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hTf : f_lit = Tf := rfl
  have hbr_XL : VectorField.lieBracket ℝ X_L G₀ u = ((0, -1), (0, 0)) := by
    rw [VectorField.lieBracket, (hasFDerivAt_const (𝕜 := ℝ) (((0 : ℝ), (0 : ℝ)),
      ((0 : ℝ), (1 : ℝ))) u).fderiv, zero_apply, hTX, TX.fderiv]
    ext <;> simp [TX, G₀]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hTf, Tf.fderiv, hbr_XL]
    simp [Tf, G₀, Θ]
  · rw [VectorField.lieBracket_add_left (hTX ▸ TX.differentiableAt)
      ((hTf ▸ Tf.differentiableAt).smul (differentiableAt_const _)),
      VectorField.lieBracket_smul_left (hTf ▸ Tf.differentiableAt) (differentiableAt_const _),
      hbr_XL, hTf, Tf.fderiv, VectorField.lieBracket,
      (hasFDerivAt_const (𝕜 := ℝ) (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) u).fderiv,
      (hasFDerivAt_const (𝕜 := ℝ) (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))) u).fderiv,
      mem_vertNullSubspace_iff]
    intro h
    have h2 := (Prod.ext_iff.mp h.1).2
    norm_num [Tf, G₀, P₀] at h2

private theorem isVertNullNormalizerOn_soelvf {N₀ : ℕ} {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    {Xbar G₀ : E × E → E × E} {P : Fin N₀ → E × E → E × E} {u_coeff : Fin N₀ → E × E → ℝ}
    (hXbar_diff : DifferentiableOn ℝ Xbar U) (hnorm : IsVertNullNormalizerOn L U Xbar)
    (hP_diff : ∀ m, DifferentiableOn ℝ (P m) U) (hP : ∀ m, IsOmegaLBarKerSectionOn L U (P m))
    (hu_diff : ∀ m, DifferentiableOn ℝ (u_coeff m) U)
    (hu_inv : ∀ m, IsVertNullInvariantFunOn L U (u_coeff m))
    (hG₀_diff : DifferentiableOn ℝ G₀ U) (hG₀ : IsVertNullSectionOn L U G₀) :
    IsVertNullNormalizerOn L U
      (Xbar + (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) + G₀) := by
  have hsum_diff : DifferentiableOn ℝ (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) U := by
    rw [show (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) =
        ∑ m : Fin N₀, fun x ↦ u_coeff m x • P m x from funext fun x ↦ by simp]
    exact DifferentiableOn.sum fun m _ ↦ (hu_diff m).smul (hP_diff m)
  refine isVertNullNormalizerOn_iff.mpr
    ⟨hU, (hXbar_diff.add hsum_diff).add hG₀_diff, fun G hG_diff hG u hu ↦ ?_⟩
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hd_sum := lieBracket_sum_smul_left (W := G) Finset.univ
    (fun m _ ↦ (hu_diff m).differentiableAt hnhds) (fun m _ ↦ (hP_diff m).differentiableAt hnhds)
  rw [VectorField.lieBracket_add_left ((hXbar_diff.differentiableAt hnhds).add hd_sum.1)
    (hG₀_diff.differentiableAt hnhds),
    VectorField.lieBracket_add_left (hXbar_diff.differentiableAt hnhds) hd_sum.1, hd_sum.2]
  refine Submodule.add_mem _ (Submodule.add_mem _
    ((isVertNullNormalizerOn_iff.mp hnorm).2.2 G hG_diff hG u hu)
    (Submodule.sum_mem _ fun m _ ↦ ?_))
    (lieBracket_mem_vertNullSubspace hU hL hG₀_diff hG_diff (isVertNullSectionOn_iff.mp hG₀)
      (isVertNullSectionOn_iff.mp hG) u hu)
  rw [(isVertNullInvariantFunOn_iff.mp (hu_inv m)).2.2 u hu (G u)
    (isVertNullSectionOn_iff.mp hG u hu), neg_zero, zero_smul, zero_add,
    VectorField.lieBracket_swap]
  exact Submodule.smul_mem _ _ (Submodule.neg_mem _
    (lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL (hP_diff m) (hP m)
      hG_diff hG u hu))

/-- Forward SOELVF theorem (`\label{EL}`): adding `∑ m, u_coeff m • P m + G₀` with multipliers
`u_coeff m ∈ F̄` (`IsVertNullInvariantFunOn`) and `G₀ ∈ G` to a lifted SOLVF `X̄_L` preserves both
`IsEnergySolutionOn` and `IsVertNullNormalizerOn` (hence `IsEulerLagrangeEnergySolutionOn`). -/
theorem isEnergySolutionOn_and_isVertNullNormalizerOn_soelvf {N₀ : ℕ} {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    {Xbar G₀ : E × E → E × E} {P : Fin N₀ → E × E → E × E} {u_coeff : Fin N₀ → E × E → ℝ}
    (hXbar_diff : DifferentiableOn ℝ Xbar U)
    (hsol : IsEnergySolutionOn L U Xbar) (hnorm : IsVertNullNormalizerOn L U Xbar)
    (hP_diff : ∀ m, DifferentiableOn ℝ (P m) U) (hP : ∀ m, IsOmegaLBarKerSectionOn L U (P m))
    (hu_diff : ∀ m, DifferentiableOn ℝ (u_coeff m) U)
    (hu_inv : ∀ m, IsVertNullInvariantFunOn L U (u_coeff m))
    (hG₀_diff : DifferentiableOn ℝ G₀ U) (hG₀ : IsVertNullSectionOn L U G₀) :
    let X_EL := Xbar + (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) + G₀
    IsEnergySolutionOn L U X_EL ∧ IsVertNullNormalizerOn L U X_EL ∧
      IsEulerLagrangeEnergySolutionOn L U X_EL := by
  intro X_EL
  have hsol_EL : IsEnergySolutionOn L U X_EL := isEnergySolutionOn_iff.mpr fun u hu ↦ by
    have huU : u ∈ U := (mem_firstOrderConstraintSet_iff.mp hu).1
    have hL2 : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds huU)).of_le (by norm_num)
    have hK : (∑ m : Fin N₀, u_coeff m u • P m u) + G₀ u ∈ omegaLKer L u :=
      Submodule.add_mem _ (Submodule.sum_mem _ fun m _ ↦
        Submodule.smul_mem _ _ ((isOmegaLBarKerSectionOn_iff.mp (hP m)).2.2.1 u huU))
        (vertNullSubspace_le_omegaLKer hL2 (isVertNullSectionOn_iff.mp hG₀ u huU))
    rw [show X_EL = Xbar + ((fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) + G₀) from
      funext fun x ↦ by simp [X_EL, add_assoc],
      constraintOneForm_add_omegaLKer hK, isEnergySolutionOn_iff.mp hsol u hu]
  have hnorm_EL := isVertNullNormalizerOn_soelvf hU hL hXbar_diff hnorm hP_diff hP hu_diff hu_inv
    hG₀_diff hG₀
  refine ⟨hsol_EL, hnorm_EL, isEulerLagrangeEnergySolutionOn_iff.mpr
    ⟨hU, (isVertNullNormalizerOn_iff.mp hnorm_EL).2.1, hsol_EL, fun G hG_diff hG u hu ↦ ?_⟩⟩
  rw [VectorField.lieBracket_swap]
  exact Submodule.neg_mem _ (mem_vertSubspace_iff.mpr
    (mem_vertNullSubspace_iff.mp
      ((isVertNullNormalizerOn_iff.mp hnorm_EL).2.2 G hG_diff hG u hu)).1)

/-- Converse and uniqueness of the SOELVF decomposition (`\label{EL}`): in finite dimensions with
locally constant Hessian nullity on open `U` (`ContDiffOn ℝ 3 L U`), if `Y_EL` normalizes
`vertNullSubspace L` and `Y_EL - Xbar` lies in `omegaLKer L` on `U`, then `Y_EL` normalizes
`vertNullSubspace L` if and only if there exist (unique) differentiable multipliers
`u_coeff m ∈ F̄` such that `VertNullEquivOn L U Y_EL (Xbar + ∑ m, u_coeff m • P m)`. -/
theorem soelvf_iff [FiniteDimensional ℝ E] {N₀ : ℕ} {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {Xbar Y_EL : E × E → E × E} {P G_frame : Fin N₀ → E × E → E × E}
    {Θ : Fin N₀ → E × E → StrongDual ℝ E}
    (hXbar_diff : DifferentiableOn ℝ Xbar U) (hnorm_X : IsVertNullNormalizerOn L U Xbar)
    (hY_diff : DifferentiableOn ℝ Y_EL U)
    (hP_diff : ∀ m, DifferentiableOn ℝ (P m) U) (hP : ∀ m, IsOmegaLBarKerSectionOn L U (P m))
    (hG_frame : ∀ m, IsVertNullSectionOn L U (G_frame m))
    (hspan : ∀ u ∈ U, omegaLKer L u ≤
      Submodule.span ℝ (Set.range (fun m ↦ P m u) ∪ Set.range (fun m ↦ G_frame m u)))
    (hΘ_diff : ∀ m, DifferentiableOn ℝ (Θ m) U)
    (hΘ : ∀ u ∈ U, ∀ m k : Fin N₀, Θ m u (P k u).1 = if m = k then 1 else 0)
    (hdiff_ker : ∀ u ∈ U, Y_EL u - Xbar u ∈ omegaLKer L u) :
    IsVertNullNormalizerOn L U Y_EL ↔
      ∃ u_coeff : Fin N₀ → E × E → ℝ,
        (∀ m, DifferentiableOn ℝ (u_coeff m) U) ∧
          (∀ m, IsVertNullInvariantFunOn L U (u_coeff m)) ∧
          VertNullEquivOn L U Y_EL (Xbar + fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) ∧
          ∀ v_coeff : Fin N₀ → E × E → ℝ,
            VertNullEquivOn L U Y_EL (Xbar + fun x ↦ ∑ m : Fin N₀, v_coeff m x • P m x) →
              ∀ m, ∀ u ∈ U, v_coeff m u = u_coeff m u := by
  refine ⟨fun hnorm_Y ↦ ?_, fun ⟨u_coeff, hu_diff, hu_inv, heqv, _⟩ ↦ ?_⟩
  · let D : E × E → E × E := Y_EL - Xbar
    let u_coeff : Fin N₀ → E × E → ℝ := fun m x ↦ Θ m x (D x).1
    have hD_diff : DifferentiableOn ℝ D U := hY_diff.sub hXbar_diff
    have hu_diff : ∀ m, DifferentiableOn ℝ (u_coeff m) U := fun m x hx ↦
      (hΘ_diff m x hx).clm_apply (hD_diff.fst x hx)
    have heqv : VertNullEquivOn L U Y_EL (Xbar + fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) := by
      rw [vertNullEquivOn_iff]
      intro u hu
      have hL2 : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds hu)).of_le (by norm_num)
      have hrem_ker : D u - ∑ m : Fin N₀, u_coeff m u • P m u ∈ omegaLKer L u :=
        Submodule.sub_mem _ (hdiff_ker u hu) (Submodule.sum_mem _ fun m _ ↦
          Submodule.smul_mem _ _ ((isOmegaLBarKerSectionOn_iff.mp (hP m)).2.2.1 u hu))
      have hrem_fst : (D u - ∑ m : Fin N₀, u_coeff m u • P m u).1 = 0 := by
        have hdec : (D u).1 = ∑ m : Fin N₀, u_coeff m u • (P m u).1 :=
          horiz_decomp_of_span_omegaLKer
            (fun m ↦ (mem_vertNullSubspace_iff.mp
              (isVertNullSectionOn_iff.mp (hG_frame m) u hu)).1)
            (hspan u hu) (hΘ u hu) (hdiff_ker u hu)
        change (D u).1 - (LinearMap.fst ℝ E E) (∑ m : Fin N₀, u_coeff m u • P m u) = 0
        rw [map_sum]
        simpa [sub_eq_zero] using hdec
      rw [Pi.add_apply, show Y_EL u - (Xbar u + ∑ m : Fin N₀, u_coeff m u • P m u) =
        D u - ∑ m : Fin N₀, u_coeff m u • P m u by simp [D, sub_sub]]
      exact (mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer hL2 hrem_ker).mp
        (mem_vertSubspace_iff.mpr hrem_fst)
    have huniq : ∀ v_coeff : Fin N₀ → E × E → ℝ,
        VertNullEquivOn L U Y_EL (Xbar + fun x ↦ ∑ m : Fin N₀, v_coeff m x • P m x) →
          ∀ m, ∀ u ∈ U, v_coeff m u = u_coeff m u := by
      intro v_coeff hv m u hu
      have h1 := (mem_vertNullSubspace_iff.mp (vertNullEquivOn_iff.mp hv u hu)).1
      have hd : (D u).1 = ∑ k : Fin N₀, v_coeff k u • (P k u).1 := by
        have hsub : (D u).1 - (LinearMap.fst ℝ E E) (∑ k : Fin N₀, v_coeff k u • P k u) = 0 := by
          change (Y_EL u - (Xbar u + ∑ k : Fin N₀, v_coeff k u • P k u)).1 = 0 at h1
          simpa [D, sub_sub, Prod.fst_sum, Prod.smul_fst] using h1
        rw [map_sum] at hsub
        simpa only [LinearMap.fst_apply, Prod.smul_fst, sub_eq_zero] using hsub
      have hm := congr_arg (Θ m u) hd
      rw [map_sum] at hm
      simp only [map_smul, hΘ u hu m, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hm
      exact hm.symm
    have hsum_diff : DifferentiableOn ℝ (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) U := by
      rw [show (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) =
          ∑ m : Fin N₀, fun x ↦ u_coeff m x • P m x from funext fun x ↦ by simp]
      exact DifferentiableOn.sum fun m _ ↦ (hu_diff m).smul (hP_diff m)
    have hu_inv : ∀ m, IsVertNullInvariantFunOn L U (u_coeff m) := fun m ↦
      isVertNullInvariantFunOn_iff.mpr ⟨hU, hu_diff m, fun u hu w hw ↦ by
        obtain ⟨H, hH_diff, hH_sec, hHu⟩ :=
          exists_differentiableOn_vertNullSection_apply_eq hU hL hu (hrank u hu) hw
        have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
        let G₀ : E × E → E × E := Y_EL - (Xbar + fun x ↦ ∑ k : Fin N₀, u_coeff k x • P k x)
        have hG₀_sec : IsVertNullSectionOn L U G₀ :=
          isVertNullSectionOn_iff.mpr (vertNullEquivOn_iff.mp heqv)
        have hG₀_diff : DifferentiableOn ℝ G₀ U := hY_diff.sub (hXbar_diff.add hsum_diff)
        have hDH_fst : (VectorField.lieBracket ℝ D H u).1 = 0 := by
          have hnegX : VectorField.lieBracket ℝ (-Xbar) H u =
              -VectorField.lieBracket ℝ Xbar H u := by
            simp [VectorField.lieBracket, fderiv_neg]; abel
          have hDH : VectorField.lieBracket ℝ D H u ∈ vertNullSubspace L u := by
            rw [show D = Y_EL + (-Xbar) from sub_eq_add_neg Y_EL Xbar,
              VectorField.lieBracket_add_left (hY_diff.differentiableAt hnhds)
                (hXbar_diff.neg.differentiableAt hnhds), hnegX]
            exact Submodule.add_mem _
              ((isVertNullNormalizerOn_iff.mp hnorm_Y).2.2 H hH_diff hH_sec u hu)
              (Submodule.neg_mem _
                ((isVertNullNormalizerOn_iff.mp hnorm_X).2.2 H hH_diff hH_sec u hu))
          exact (mem_vertNullSubspace_iff.mp hDH).1
        have hd_sum := lieBracket_sum_smul_left (W := H) Finset.univ
          (fun k _ ↦ (hu_diff k).differentiableAt hnhds)
          (fun k _ ↦ (hP_diff k).differentiableAt hnhds)
        have hPH_fst (k : Fin N₀) : (VectorField.lieBracket ℝ (P k) H u).1 = 0 := by
          rw [VectorField.lieBracket_swap, Prod.fst_neg, neg_eq_zero]
          exact (mem_vertNullSubspace_iff.mp
            (lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL (hP_diff k) (hP k)
              hH_diff hH_sec u hu)).1
        have hG₀H_fst : (VectorField.lieBracket ℝ G₀ H u).1 = 0 :=
          (mem_vertNullSubspace_iff.mp (lieBracket_mem_vertNullSubspace hU hL hG₀_diff hH_diff
            (isVertNullSectionOn_iff.mp hG₀_sec) (isVertNullSectionOn_iff.mp hH_sec) u hu)).1
        have hD_eq : D = (fun x ↦ ∑ k : Fin N₀, u_coeff k x • P k x) + G₀ :=
          funext fun x ↦ by simp [D, G₀, sub_add_eq_sub_sub]
        rw [hD_eq, VectorField.lieBracket_add_left hd_sum.1 (hG₀_diff.differentiableAt hnhds),
          hd_sum.2] at hDH_fst
        have hm := congr_arg (Θ m u)
          (show (LinearMap.fst ℝ E E)
            ((∑ k : Fin N₀, (-(fderiv ℝ (u_coeff k) u (H u)) • P k u +
              u_coeff k u • VectorField.lieBracket ℝ (P k) H u)) +
              VectorField.lieBracket ℝ G₀ H u) = 0 from hDH_fst)
        simp only [map_add, map_sum, LinearMap.fst_apply, neg_smul,
          hPH_fst, smul_zero, add_zero, hG₀H_fst, map_neg, map_smul, hΘ u hu m, smul_eq_mul,
          mul_ite, mul_one, mul_zero] at hm
        rw [Finset.sum_neg_distrib, Finset.sum_ite_eq] at hm
        simp only [Finset.mem_univ, ↓reduceIte, map_zero, neg_eq_zero] at hm
        rwa [← hHu]⟩
    exact ⟨u_coeff, hu_diff, hu_inv, heqv, huniq⟩
  · let G₀ : E × E → E × E := Y_EL - (Xbar + fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x)
    have hsum_diff : DifferentiableOn ℝ (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) U := by
      rw [show (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) =
          ∑ m : Fin N₀, fun x ↦ u_coeff m x • P m x from funext fun x ↦ by simp]
      exact DifferentiableOn.sum fun m _ ↦ (hu_diff m).smul (hP_diff m)
    have hG₀_diff : DifferentiableOn ℝ G₀ U := hY_diff.sub (hXbar_diff.add hsum_diff)
    rw [show Y_EL = Xbar + (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) + G₀ from
      funext fun x ↦ by simp [G₀]]
    exact isVertNullNormalizerOn_soelvf hU hL hXbar_diff hnorm_X hP_diff hP hu_diff hu_inv
      hG₀_diff (isVertNullSectionOn_iff.mpr (vertNullEquivOn_iff.mp heqv))

end EulerLagrangeSolutions

end Papers.arxiv_2006_02614
