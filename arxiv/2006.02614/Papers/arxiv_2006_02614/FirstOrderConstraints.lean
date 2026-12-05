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

public import Papers.arxiv_2006_02614.PhaseSpaceDefs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# First-Order Lagrangian Constraints and the Symmetry Algebra `ker̄ Ω_L / G`

Formalization of Sections III.D–E of `arXiv:2006.02614v1`: the SOLVF energy equation, pointwise
solvability and first-order constraint functions `γ_n^{[1]}`, the constraint 1-form `β[X_E]` and
its dual-frame decomposition, involutivity and quotient structure of the symmetry distribution
`ker̄ Ω_L / G`, and vertical-null invariance of first-order constraints, under standard Lean axioms.

## Main declarations

- **First-order constraints and `β[X_E]`**: `horizOneForm`, `constraintOneForm_apply_of_snd_eq`,
  `constraintOneForm_eq_zero_iff_solvf`, `exists_solvf_at_iff`,
  `mem_firstOrderConstraintSet_iff_basis`, `constraintOneForm_apply_vertNull`,
  `constraintOneForm_apply_horizNull`, `fderiv_lagrangianLinearEnergy_apply_omegaLKer`,
  `constraintOneFormResidual`, `constraintOneForm_eq_sum_add_residual`,
  `constraintOneFormResidual_apply_horizNull`,
  `constraintOneFormResidual_eq_zero_of_isEnergySolutionOn`.
- **Symmetry algebra `ker̄ Ω_L` and quotient modulo `G`**:
  `lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn`,
  `isVertNullNormalizerOn_of_isOmegaLBarKerSectionOn`,
  `lieBracket_vertNull_lieBracket_mem_vertNullSubspace`, `fst_lieBracket_of_vert`,
  `fst_lieBracket_vertNull_lieBracket`, `exists_differentiableOn_vertNullSection_apply_eq`,
  `lieBracket_isOmegaLBarKerSectionOn`, `contDiffAt_lagrangianLinearEnergy_of_three`,
  `isVertNullInvariantFunOn_firstOrderConstraintFun_of_omegaLBarKer`,
  `isOmegaLBarKerSectionOn_congr`, `omegaLBarKerSubmodule`, `vertNullSectionSubmodule`,
  `vertNullSectionSubmodule_le_omegaLBarKerSubmodule`, `omegaLBarKerQuotient`,
  `omegaLBarKerQuotient_mk_eq_iff`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`):
- First-order constraints and `β[X_E]` (`\label{LCon}`, `\label{EnG0}`, `\label{betaform}`,
  lines 1093–1197): `constraintOneForm_eq_zero_iff_solvf`, `exists_solvf_at_iff`,
  `mem_firstOrderConstraintSet_iff_basis`, `constraintOneForm_apply_horizNull`,
  `constraintOneFormResidual_apply_horizNull`.
- Generalized Lie symmetry algebra `ker̄ Ω_L` and quotient `ker̄ Ω_L / G` (`\label{Sym}`,
  `\label{function}`, lines 1198–1370):
  `lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn`,
  `lieBracket_isOmegaLBarKerSectionOn`,
  `isVertNullInvariantFunOn_firstOrderConstraintFun_of_omegaLBarKer`, `omegaLBarKerQuotient`,
  `omegaLBarKerQuotient_mk_eq_iff`.

## Formalization notes

None for the definitions and theorems in this module.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

/-! ### 1. First-order Lagrangian constraints and the constraint 1-form `β[X_E]` -/

section FirstOrderConstraints
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Horizontal promotion of `θ : StrongDual ℝ E` to a continuous alternating 1-form on `E × E`
sending `v` to `θ (v 0).1`. -/
noncomputable def horizOneForm (θ : StrongDual ℝ E) : (E × E) [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1))
    (θ.comp (ContinuousLinearMap.fst ℝ E E))

theorem horizOneForm_def (θ : StrongDual ℝ E) :
    horizOneForm θ =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1))
        (θ.comp (ContinuousLinearMap.fst ℝ E E)) := by
  rfl

@[simp, grind =]
theorem horizOneForm_apply (θ : StrongDual ℝ E) (v : Fin 1 → E × E) :
    horizOneForm θ v = θ (v 0).1 := by
  rw [horizOneForm_def]
  simp

/-- Pointwise evaluation of `constraintOneForm L X_L u` when `(X_L u).1 = u.2` and `L` is `C^2`
at `u`: the vertical variation cancels identically and only `solvfForceForm - Ω_M^{q♭} X_L`
remains. -/
theorem constraintOneForm_apply_of_snd_eq {L : E × E → ℝ} {X_L : E × E → E × E} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) (hX : (X_L u).1 = u.2) (δq δv : E) :
    constraintOneForm L X_L u ![(δq, δv)] =
      solvfForceForm L u δq - omegaMqFlat L u (X_L u) (δq, 0) := by
  rw [constraintOneForm_apply, Matrix.cons_val_zero, fderiv_lagrangianLinearEnergy_apply hL,
    lagrangianOmega_apply hL, solvfForceForm_apply, omegaMqFlat_apply, hX,
    lagrangianForceBilin_swap L u u.2 δq]
  ring

/-- SOLVF energy equation (`Ω_M^{q♭} X_L^v = Ψ`): for a vector field `X_L` satisfying the
second-order condition `(X_L u).1 = u.2` at `u` with `L` `C^2` at `u`, `β[X_L](u) = 0` holds if
and only if `omegaMqFlat L u (X_L u) (δq, 0) = solvfForceForm L u δq` for all `δq : E`. -/
theorem constraintOneForm_eq_zero_iff_solvf {L : E × E → ℝ} {X_L : E × E → E × E} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) (hX : (X_L u).1 = u.2) :
    constraintOneForm L X_L u = 0 ↔
      ∀ δq : E, omegaMqFlat L u (X_L u) (δq, 0) = solvfForceForm L u δq := by
  refine ⟨fun h δq ↦ ?_, fun h ↦ ?_⟩
  · have h0 : constraintOneForm L X_L u ![(δq, 0)] = 0 := by rw [h]; rfl
    rw [constraintOneForm_apply_of_snd_eq hL hX] at h0
    linarith
  · ext v
    have hv : v = ![((v 0).1, (v 0).2)] := funext fun i ↦ by fin_cases i; simp
    change constraintOneForm L X_L u v = 0
    rw [hv, constraintOneForm_apply_of_snd_eq hL hX, h (v 0).1, sub_self]

/-- Pointwise solvability criterion for a second-order Lagrangian vector field at `u ∈ U`: in
finite dimensions with `L` `C^2` at `u`, a vertical acceleration `Xv : E` solving
`β[(v, Xv)](u) = 0` exists if and only if `u ∈ firstOrderConstraintSet L U`. -/
theorem exists_solvf_at_iff [FiniteDimensional ℝ E] {L : E × E → ℝ} {U : Set (E × E)}
    {u : E × E} (hu : u ∈ U) (hL : ContDiffAt ℝ 2 L u) :
    (∃ Xv : E, constraintOneForm L (fun x ↦ (x.2, Xv)) u = 0) ↔
      u ∈ firstOrderConstraintSet L U := by
  have heq (Xv : E) :
      constraintOneForm L (fun x ↦ (x.2, Xv)) u = 0 ↔
        (-lagrangianHessian L u) Xv = solvfForceForm L u := by
    rw [constraintOneForm_eq_zero_iff_solvf hL rfl, ContinuousLinearMap.ext_iff]
    simp
  simp_rw [heq]
  rw [inhomogeneous_strongDual_solvable_iff, mem_firstOrderConstraintSet_iff]
  have hker : strongDualRightKernel (-lagrangianHessian L u) = hessianKer L u := by
    ext c
    simp only [mem_strongDualRightKernel_iff, neg_apply, neg_eq_zero, mem_hessianKer_iff,
      ContinuousLinearMap.ext_iff, zero_apply]
    exact ⟨fun hc w ↦ by rw [lagrangianHessian_symm hL c w]; exact hc w,
      fun hc w ↦ by rw [lagrangianHessian_symm hL w c]; exact hc w⟩
  rw [hker]
  exact ⟨fun h ↦ ⟨hu, h⟩, fun h ↦ h.2⟩

/-- Basis characterization of `firstOrderConstraintSet L U`: given a basis `b` of
`hessianKer L u`, `u ∈ firstOrderConstraintSet L U` holds if and only if `u ∈ U` and all basis
first-order constraint values `solvfForceForm L u (b i)` vanish. -/
theorem mem_firstOrderConstraintSet_iff_basis {L : E × E → ℝ} {U : Set (E × E)} {u : E × E}
    {ι : Type*} (b : Module.Basis ι ℝ (hessianKer L u)) :
    u ∈ firstOrderConstraintSet L U ↔
      u ∈ U ∧ ∀ i : ι, solvfForceForm L u (b i : E) = 0 := by
  rw [mem_firstOrderConstraintSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ h (b i) (b i).prop, fun h c hc ↦ ?_⟩
  let c₀ : hessianKer L u := ⟨c, hc⟩
  have hrepr : c₀ = ∑ i ∈ (b.repr c₀).support, (b.repr c₀ i) • b i := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr c₀).symm
  have hcoe : c = ∑ i ∈ (b.repr c₀).support, (b.repr c₀ i) • (b i : E) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congr_arg Subtype.val hrepr
  rw [hcoe, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, h i, smul_zero]

/-- Contraction of `constraintOneForm L X_E u` with any vertical Hessian-null vector
`G ∈ vertNullSubspace L u` vanishes (`i_G β[X_E] = 0`). -/
theorem constraintOneForm_apply_vertNull {L : E × E → ℝ} {X_E : E × E → E × E} {u G : E × E}
    (hL : ContDiffAt ℝ 2 L u) (hG : G ∈ vertNullSubspace L u) :
    constraintOneForm L X_E u ![G] = 0 := by
  rcases G with ⟨Gq, Gv⟩
  rcases mem_vertNullSubspace_iff.mp hG with ⟨rfl, hGv⟩
  have hdE : fderiv ℝ (lagrangianLinearEnergy L) u (0, Gv) = 0 :=
    fderiv_lagrangianLinearEnergy_vertNull hL (hessianKer_def L u ▸ hGv)
  have hΩ : lagrangianOmega L u ![X_E u, (0, Gv)] = 0 := by
    rw [lagrangianOmega_apply hL]
    have hM0 : lagrangianHessian L u Gv (X_E u).1 = 0 := by
      rw [mem_hessianKer_iff.mp hGv, zero_apply]
    simp [hM0]
  rw [constraintOneForm_apply, Matrix.cons_val_zero, hdE, hΩ, sub_self]

/-- Contraction of `constraintOneForm L X_E u` with a horizontal Hessian-null vector `(c, 0)`
equals `solvfForceForm L u c` whenever `(X_E u).1 - u.2 ∈ reducedHessianKer L u`
(`i_{U_{(n)}^q} β[X_E] = γ_n^{[1]}`). -/
theorem constraintOneForm_apply_horizNull {L : E × E → ℝ} {X_E : E × E → E × E} {u : E × E}
    {c : E} (hL : ContDiffAt ℝ 2 L u) (hc : c ∈ hessianKer L u)
    (hX : (X_E u).1 - u.2 ∈ reducedHessianKer L u) :
    constraintOneForm L X_E u ![(c, 0)] = solvfForceForm L u c := by
  have hMc : lagrangianHessian L u (X_E u).2 c = 0 := by
    rw [lagrangianHessian_symm hL (X_E u).2 c, mem_hessianKer_iff.mp hc, zero_apply]
  have hFc : lagrangianForceBilin L u c ((X_E u).1 - u.2) = 0 :=
    (mem_reducedHessianKer_iff.mp hX).2 c hc
  have hFsplit : lagrangianForceBilin L u (X_E u).1 c = -lagrangianForceBilin L u c u.2 := by
    have hadd : (X_E u).1 = u.2 + ((X_E u).1 - u.2) := by abel
    rw [lagrangianForceBilin_swap L u (X_E u).1 c, hadd, map_add, hFc, add_zero]
  rw [constraintOneForm_apply, Matrix.cons_val_zero, fderiv_lagrangianLinearEnergy_apply hL,
    lagrangianOmega_apply hL, solvfForceForm_apply, hMc, hFsplit]
  simp only [map_zero, zero_apply, sub_zero, add_zero]
  ring

/-- Gotay–Nester–Hinds energy contraction identity (`γ_n^{[1]} = i_{P_{(n)}} dE`): for any
`P ∈ omegaLKer L u` with `L` `C^2` at `u`, `dE(u)(P) = solvfForceForm L u P.1`. -/
theorem fderiv_lagrangianLinearEnergy_apply_omegaLKer {L : E × E → ℝ} {u P : E × E}
    (hL : ContDiffAt ℝ 2 L u) (hP : P ∈ omegaLKer L u) :
    fderiv ℝ (lagrangianLinearEnergy L) u P = solvfForceForm L u P.1 := by
  rcases P with ⟨Pq, Pv⟩
  rcases (mem_omegaLKer_iff hL).mp hP with ⟨_, hPv⟩
  rw [fderiv_lagrangianLinearEnergy_apply hL, solvfForceForm_apply, hPv u.2,
    lagrangianForceBilin_swap L u u.2 Pq]
  ring

/-- Dual-frame residual 1-form `ϑ = β[X_E](u) - ∑ n, γ_n^{[1]}(u) Θ_q^{(n)}`. -/
noncomputable def constraintOneFormResidual {N₀ : ℕ} (L : E × E → ℝ) (X_E : E × E → E × E)
    (u : E × E) (b : Module.Basis (Fin N₀) ℝ (hessianKer L u))
    (Θ : Fin N₀ → StrongDual ℝ E) : (E × E) [⋀^Fin 1]→L[ℝ] ℝ :=
  constraintOneForm L X_E u -
    ∑ n : Fin N₀, solvfForceForm L u (b n : E) • horizOneForm (Θ n)

theorem constraintOneFormResidual_def {N₀ : ℕ} (L : E × E → ℝ) (X_E : E × E → E × E)
    (u : E × E) (b : Module.Basis (Fin N₀) ℝ (hessianKer L u))
    (Θ : Fin N₀ → StrongDual ℝ E) :
    constraintOneFormResidual L X_E u b Θ =
      constraintOneForm L X_E u -
        ∑ n : Fin N₀, solvfForceForm L u (b n : E) • horizOneForm (Θ n) := by
  rfl

/-- Decomposition of `constraintOneForm L X_E u` into the dual-frame constraint sum plus
`constraintOneFormResidual`. -/
theorem constraintOneForm_eq_sum_add_residual {N₀ : ℕ} (L : E × E → ℝ) (X_E : E × E → E × E)
    (u : E × E) (b : Module.Basis (Fin N₀) ℝ (hessianKer L u))
    (Θ : Fin N₀ → StrongDual ℝ E) :
    constraintOneForm L X_E u =
      (∑ n : Fin N₀, solvfForceForm L u (b n : E) • horizOneForm (Θ n)) +
        constraintOneFormResidual L X_E u b Θ := by
  rw [constraintOneFormResidual_def, add_sub_cancel]

/-- Given a basis `b` of `hessianKer L u` and biorthogonal functionals `Θ`, the residual 1-form
`constraintOneFormResidual L X_E u b Θ` annihilates `horizNullSubspace L u` whenever
`(X_E u).1 - u.2 ∈ reducedHessianKer L u`. -/
theorem constraintOneFormResidual_apply_horizNull {N₀ : ℕ} {L : E × E → ℝ}
    {X_E : E × E → E × E} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    (b : Module.Basis (Fin N₀) ℝ (hessianKer L u)) (Θ : Fin N₀ → StrongDual ℝ E)
    (hΘ : ∀ n m : Fin N₀, Θ n (b m : E) = if n = m then 1 else 0)
    (hX : (X_E u).1 - u.2 ∈ reducedHessianKer L u) {c : E} (hc : c ∈ hessianKer L u) :
    constraintOneFormResidual L X_E u b Θ ![(c, 0)] = 0 := by
  let c₀ : hessianKer L u := ⟨c, hc⟩
  have hrepr : c₀ = ∑ m : Fin N₀, (b.repr c₀ m) • b m := (b.sum_repr c₀).symm
  have hcoe : c = ∑ m : Fin N₀, (b.repr c₀ m) • (b m : E) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congr_arg Subtype.val hrepr
  have hΘc (n : Fin N₀) : Θ n c = b.repr c₀ n := by
    rw [hcoe, map_sum]
    simp only [map_smul, hΘ n, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hΨc : solvfForceForm L u c = ∑ n : Fin N₀, b.repr c₀ n * solvfForceForm L u (b n : E) := by
    nth_rw 1 [hcoe]
    rw [map_sum]
    simp [map_smul]
  have hsum_app : (∑ n : Fin N₀, solvfForceForm L u (b n : E) • horizOneForm (Θ n)) ![(c, 0)] =
      ∑ n : Fin N₀, b.repr c₀ n * solvfForceForm L u (b n : E) := by
    let hev : ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun η ↦ η ![(c, 0)]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hm := map_sum hev
      (fun n : Fin N₀ ↦ solvfForceForm L u (b n : E) • horizOneForm (Θ n)) Finset.univ
    simpa only [hev, LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply,
      horizOneForm_apply, Matrix.cons_val_zero, hΘc, smul_eq_mul, mul_comm] using hm
  rw [constraintOneFormResidual_def, ContinuousAlternatingMap.sub_apply,
    constraintOneForm_apply_horizNull hL hc hX, hsum_app, hΨc, sub_self]

/-- On `firstOrderConstraintSet L U`, `constraintOneFormResidual L X_E u b Θ = 0` for every
energy-equation solution `X_E`. -/
theorem constraintOneFormResidual_eq_zero_of_isEnergySolutionOn {N₀ : ℕ} {L : E × E → ℝ}
    {U : Set (E × E)} {X_E : E × E → E × E} {u : E × E}
    (b : Module.Basis (Fin N₀) ℝ (hessianKer L u)) (Θ : Fin N₀ → StrongDual ℝ E)
    (hu : u ∈ firstOrderConstraintSet L U) (hsol : IsEnergySolutionOn L U X_E) :
    constraintOneFormResidual L X_E u b Θ = 0 := by
  rw [constraintOneFormResidual_def, isEnergySolutionOn_iff.mp hsol u hu]
  have hsum : (∑ n : Fin N₀, solvfForceForm L u (b n : E) • horizOneForm (Θ n)) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by
      rw [(mem_firstOrderConstraintSet_iff.mp hu).2 (b n) (b n).prop, zero_smul]
  rw [hsum, sub_zero]

end FirstOrderConstraints

/-! ### 2. Generalized Lie symmetry algebra `ker̄ Ω_L`, quotient modulo `G`, and `Sym` -/

section SymmetryAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `P` is a differentiable section of `ker̄ Ω_L` on an open set `U` (`ContDiffOn ℝ 3 L U`)
and `G` is a differentiable section of `vertNullSubspace L`, then `[G, P]` takes values in
`vertNullSubspace L` on `U`. -/
theorem lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {P G : E × E → E × E}
    (hP_diff : DifferentiableOn ℝ P U) (hP : IsOmegaLBarKerSectionOn L U P)
    (hG_diff : DifferentiableOn ℝ G U) (hG : IsVertNullSectionOn L U G) :
    ∀ u ∈ U, VectorField.lieBracket ℝ G P u ∈ vertNullSubspace L u := by
  rcases isOmegaLBarKerSectionOn_iff.mp hP with ⟨_, _, hP_ker, hP_vert⟩
  intro u hu
  have hL2 : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds hu)).of_le (by norm_num)
  have hG_ker : ∀ x ∈ U, G x ∈ omegaLKer L x := fun x hx ↦
    vertNullSubspace_le_omegaLKer ((hL.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))
      (isVertNullSectionOn_iff.mp hG x hx)
  have hGP_ker : VectorField.lieBracket ℝ G P u ∈ omegaLKer L u :=
    lieBracket_mem_omegaLKer hU hL hG_diff hP_diff hG_ker hP_ker u hu
  exact (lieBracket_mem_vertSubspace_iff_mem_vertNullSubspace hL2 hGP_ker).mp
    (hP_vert G hG_diff hG u hu)

/-- Every differentiable section of `ker̄ Ω_L` on `U` normalizes `vertNullSubspace L`
(`ker̄ Ω_L ⊆ T̄P_L`). -/
theorem isVertNullNormalizerOn_of_isOmegaLBarKerSectionOn {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {P : E × E → E × E}
    (hP_diff : DifferentiableOn ℝ P U) (hP : IsOmegaLBarKerSectionOn L U P) :
    IsVertNullNormalizerOn L U P := by
  rw [isVertNullNormalizerOn_iff]
  refine ⟨hU, hP_diff, fun G hG_diff hG u hu ↦ ?_⟩
  rw [VectorField.lieBracket_swap]
  exact Submodule.neg_mem _
    (lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL hP_diff hP hG_diff hG u hu)

/-- Jacobi involutivity on `C^2` vertical-null sections: over any normed space `E`, if `L` is
`C^3` on an open set `U`, `P₁, P₂` are `C^2` sections of `ker̄ Ω_L`, and `G` is a `C^2` section of
`vertNullSubspace L`, then `[G, [P₁, P₂]]` takes values in `vertNullSubspace L` on `U`. -/
theorem lieBracket_vertNull_lieBracket_mem_vertNullSubspace {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {G P₁ P₂ : E × E → E × E}
    (hG_smooth : ContDiffOn ℝ 2 G U) (hG : IsVertNullSectionOn L U G)
    (hP₁_smooth : ContDiffOn ℝ 2 P₁ U) (hP₂_smooth : ContDiffOn ℝ 2 P₂ U)
    (hP₁ : IsOmegaLBarKerSectionOn L U P₁) (hP₂ : IsOmegaLBarKerSectionOn L U P₂) :
    ∀ u ∈ U,
      VectorField.lieBracket ℝ G (VectorField.lieBracket ℝ P₁ P₂) u ∈ vertNullSubspace L u := by
  have hG_diff : DifferentiableOn ℝ G U := hG_smooth.differentiableOn two_ne_zero
  have hP₁_diff : DifferentiableOn ℝ P₁ U := hP₁_smooth.differentiableOn two_ne_zero
  have hP₂_diff : DifferentiableOn ℝ P₂ U := hP₂_smooth.differentiableOn two_ne_zero
  have hGP₁ : IsVertNullSectionOn L U (VectorField.lieBracket ℝ G P₁) :=
    isVertNullSectionOn_iff.mpr
      (lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL hP₁_diff hP₁ hG_diff hG)
  have hGP₂ : IsVertNullSectionOn L U (VectorField.lieBracket ℝ G P₂) :=
    isVertNullSectionOn_iff.mpr
      (lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL hP₂_diff hP₂ hG_diff hG)
  have hGP₁_diff : DifferentiableOn ℝ (VectorField.lieBracket ℝ G P₁) U := fun x hx ↦
    ((hG_smooth.contDiffAt (hU.mem_nhds hx)).lieBracket_vectorField
      (hP₁_smooth.contDiffAt (hU.mem_nhds hx)) (m := 1) (by norm_num)).differentiableAt one_ne_zero
      |>.differentiableWithinAt
  have hGP₂_diff : DifferentiableOn ℝ (VectorField.lieBracket ℝ G P₂) U := fun x hx ↦
    ((hG_smooth.contDiffAt (hU.mem_nhds hx)).lieBracket_vectorField
      (hP₂_smooth.contDiffAt (hU.mem_nhds hx)) (m := 1) (by norm_num)).differentiableAt one_ne_zero
      |>.differentiableWithinAt
  intro u hu
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hjac := VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (n := 2) (by simp)
    (hG_smooth.contDiffAt hnhds) (hP₁_smooth.contDiffAt hnhds) (hP₂_smooth.contDiffAt hnhds)
  rw [hjac, VectorField.lieBracket_swap (𝕜 := ℝ) (V := P₁)]
  exact Submodule.add_mem _
    (lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL hP₂_diff hP₂
      hGP₁_diff hGP₁ u hu)
    (Submodule.neg_mem _
      (lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL hP₁_diff hP₁
        hGP₂_diff hGP₂ u hu))

/-- First component of the Lie bracket `[G, X](u)` for a vertical vector field `G` on open
`U`. -/
theorem fst_lieBracket_of_vert {U : Set (E × E)} (hU : IsOpen U) {u : E × E} (hu : u ∈ U)
    {G X : E × E → E × E} (hG_diff : DifferentiableAt ℝ G u) (hX_diff : DifferentiableAt ℝ X u)
    (hG1 : ∀ x ∈ U, (G x).1 = 0) :
    (VectorField.lieBracket ℝ G X u).1 = fderiv ℝ (fun x ↦ (X x).1) u (G u) := by
  have hGf : fderiv ℝ (fun x ↦ (G x).1) u = 0 := by
    have hev : (fun x ↦ (G x).1) =ᶠ[𝓝 u] fun _ ↦ (0 : E) := by
      filter_upwards [hU.mem_nhds hu] with x hx using hG1 x hx
    exact hev.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℝ) (0 : E) u).fderiv
  have hpG : (fderiv ℝ G u (X u)).1 = 0 := by
    have hcomp : HasFDerivAt (fun x ↦ (G x).1)
        ((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ G u)) u :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp u hG_diff.hasFDerivAt
    have h0 := congr_arg (fun T : E × E →L[ℝ] E ↦ T (X u)) (hcomp.fderiv.symm.trans hGf)
    simpa using h0
  have hpX : (fderiv ℝ X u (G u)).1 = fderiv ℝ (fun x ↦ (X x).1) u (G u) := by
    have hcomp : HasFDerivAt (fun x ↦ (X x).1)
        ((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ X u)) u :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp u hX_diff.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [VectorField.lieBracket, Prod.fst_sub, hpX, hpG, sub_zero]

/-- First component of `[G, [X, Y]](u)` for a vertical vector field `G` when `[G, X]` and
`[G, Y]` have vanishing horizontal components on `U`. -/
theorem fst_lieBracket_vertNull_lieBracket {U : Set (E × E)} (hU : IsOpen U)
    {u : E × E} (hu : u ∈ U) {G X Y : E × E → E × E}
    (hG_diff : DifferentiableOn ℝ G U) (hG1 : ∀ x ∈ U, (G x).1 = 0)
    (hX_smooth : ContDiffOn ℝ 2 X U) (hY_smooth : ContDiffOn ℝ 2 Y U)
    (hGX : ∀ x ∈ U, (VectorField.lieBracket ℝ G X x).1 = 0)
    (hGY : ∀ x ∈ U, (VectorField.lieBracket ℝ G Y x).1 = 0) :
    (VectorField.lieBracket ℝ G (VectorField.lieBracket ℝ X Y) u).1 =
      fderiv ℝ (fun z ↦ (Y z).1) u (VectorField.lieBracket ℝ G X u) -
        fderiv ℝ (fun z ↦ (X z).1) u (VectorField.lieBracket ℝ G Y u) := by
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hX2 : ContDiffAt ℝ 2 X u := hX_smooth.contDiffAt hnhds
  have hY2 : ContDiffAt ℝ 2 Y u := hY_smooth.contDiffAt hnhds
  have hGu : DifferentiableAt ℝ G u := hG_diff.differentiableAt hnhds
  have hXY_diff : DifferentiableAt ℝ (VectorField.lieBracket ℝ X Y) u :=
    (hX2.lieBracket_vectorField hY2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fst_lieBracket_of_vert hU hu hGu hXY_diff hG1]
  let Xq : E × E → E := fun z ↦ (X z).1
  let Yq : E × E → E := fun z ↦ (Y z).1
  have hXq2 : ContDiffAt ℝ 2 Xq u := contDiffAt_fst.comp u hX2
  have hYq2 : ContDiffAt ℝ 2 Yq u := contDiffAt_fst.comp u hY2
  have hXYq : (fun z ↦ (VectorField.lieBracket ℝ X Y z).1) =ᶠ[𝓝 u]
      fun z ↦ fderiv ℝ Yq z (X z) - fderiv ℝ Xq z (Y z) := by
    filter_upwards [hnhds] with z hz
    have hXz : DifferentiableAt ℝ X z := (hX_smooth.contDiffAt (hU.mem_nhds hz)).differentiableAt
      two_ne_zero
    have hYz : DifferentiableAt ℝ Y z := (hY_smooth.contDiffAt (hU.mem_nhds hz)).differentiableAt
      two_ne_zero
    have hcX := ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp z hXz.hasFDerivAt).fderiv
    have hcY := ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp z hYz.hasFDerivAt).fderiv
    change (fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)).1 = _
    rw [Prod.fst_sub, show (fderiv ℝ Y z (X z)).1 = ((ContinuousLinearMap.fst ℝ E E).comp
      (fderiv ℝ Y z)) (X z) from rfl, show (fderiv ℝ X z (Y z)).1 =
      ((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ X z)) (Y z) from rfl, ← hcY, ← hcX]
    rfl
  have hterm {Z : E × E → E × E} {Fq : E × E → E} (hZ2 : ContDiffAt ℝ 2 Z u)
      (hFq2 : ContDiffAt ℝ 2 Fq u) (hGFq : ∀ z ∈ U, fderiv ℝ Fq z (G z) = 0) :
      fderiv ℝ (fun z ↦ fderiv ℝ Fq z (Z z)) u (G u) =
        fderiv ℝ Fq u (VectorField.lieBracket ℝ G Z u) := by
    have hcomm := VectorField.fderiv_apply_lieBracket (𝕜 := ℝ) (V := G) (W := Z) hFq2 (by simp)
      hGu (hZ2.differentiableAt two_ne_zero)
    have hzero : fderiv ℝ (fun z ↦ fderiv ℝ Fq z (G z)) u (Z u) = 0 := by
      have hev : (fun z ↦ fderiv ℝ Fq z (G z)) =ᶠ[𝓝 u] fun _ ↦ (0 : E) := by
        filter_upwards [hnhds] with z hz using hGFq z hz
      rw [hev.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : E) u).fderiv, zero_apply]
    rw [hcomm, hzero, sub_zero]
  have hGYq : ∀ z ∈ U, fderiv ℝ Yq z (G z) = 0 := fun z hz ↦ by
    rw [← fst_lieBracket_of_vert hU hz (hG_diff.differentiableAt (hU.mem_nhds hz))
      ((hY_smooth.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero) hG1, hGY z hz]
  have hGXq : ∀ z ∈ U, fderiv ℝ Xq z (G z) = 0 := fun z hz ↦ by
    rw [← fst_lieBracket_of_vert hU hz (hG_diff.differentiableAt (hU.mem_nhds hz))
      ((hX_smooth.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero) hG1, hGX z hz]
  have hd1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ Yq z (X z)) u :=
    ((hYq2.fderiv_right (m := 1) (by norm_num)).clm_apply
      (hX2.of_le (by norm_num))).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ Xq z (Y z)) u :=
    ((hXq2.fderiv_right (m := 1) (by norm_num)).clm_apply
      (hY2.of_le (by norm_num))).differentiableAt one_ne_zero
  rw [hXYq.fderiv_eq, fderiv_fun_sub hd1 hd2, sub_apply, hterm hX2 hYq2 hGYq, hterm hY2 hXq2 hGXq]

private theorem contDiffOn_lagrangianHessian {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) : ContDiffOn ℝ 1 (lagrangianHessian L) U := by
  intro x hx
  have hLx : ContDiffAt ℝ 3 L x := hL.contDiffAt (hU.mem_nhds hx)
  have hp : ContDiffAt ℝ 2 (fun p : (E × E) × E ↦ (linearLegendreMap L (p.1.1, p.2)).2)
      (x, x.2) := by
    rw [show (fun p : (E × E) × E ↦ (linearLegendreMap L (p.1.1, p.2)).2) =
        fun p : (E × E) × E ↦ fderiv ℝ (fun v ↦ L (p.1.1, v)) p.2 from
      funext fun p ↦ linearLegendreMap_snd L (p.1.1, p.2)]
    refine ContDiffAt.fderiv (m := 2) (n := 3) ?_ contDiffAt_snd (by norm_num)
    exact hLx.comp ((x, x.2), x.2)
      (((contDiffAt_fst.comp (x, x.2) contDiffAt_fst).comp ((x, x.2), x.2)
        contDiffAt_fst).prodMk contDiffAt_snd)
  rw [show lagrangianHessian L =
      fun y : E × E ↦ fderiv ℝ (fun v ↦ (linearLegendreMap L (y.1, v)).2) y.2 from
    funext (lagrangianHessian_def L)]
  exact (ContDiffAt.fderiv (m := 1) (n := 2) hp contDiffAt_snd (by norm_num)).contDiffWithinAt

private theorem exists_local_hessian_complement [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {u₀ : E × E} (hu₀ : u₀ ∈ U)
    (hrank : ∀ᶠ x in 𝓝 u₀, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u₀)) :
    ∃ (W : Submodule ℝ E) (V : Set (E × E)) (resW : StrongDual ℝ E →L[ℝ] W)
        (invA : (E × E) → W →L[ℝ] W),
      IsCompl (hessianKer L u₀) W ∧ IsOpen V ∧ u₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ 1 invA V ∧
        (∀ x ∈ V, ∀ φ : StrongDual ℝ E, (∀ w : W, φ (w : E) = 0) → resW φ = 0) ∧
        (∀ x ∈ V, ∀ y : E, ∀ φ : StrongDual ℝ E,
          (∀ w : W, lagrangianHessian L x y (w : E) = φ (w : E)) →
            y - (invA x (resW φ) : E) ∈ hessianKer L x) ∧
        (∀ e ∈ hessianKer L u₀, (invA u₀ (resW (lagrangianHessian L u₀ e)) : E) = 0) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (hessianKer L u₀)
  let bW : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := Module.finBasis ℝ W
  let resW : StrongDual ℝ E →L[ℝ] W :=
    ∑ i, (ContinuousLinearMap.apply ℝ ℝ (bW i : E)).smulRight (bW i)
  have hresW_eq_zero (φ : StrongDual ℝ E) : resW φ = 0 ↔ ∀ w : W, φ (w : E) = 0 := by
    refine ⟨fun h ⟨w, hw⟩ ↦ ?_, fun h ↦ by simp [resW, h]⟩
    let w₀ : W := ⟨w, hw⟩
    have hrepr : w₀ = ∑ i, (bW.repr w₀ i) • bW i := (bW.sum_repr w₀).symm
    have hφi (i) : φ (bW i : E) = 0 := by
      have hi := congr_arg (fun z : W ↦ bW.repr z i) h
      simpa [resW, map_sum, map_smul, bW.repr_self, Finsupp.single_apply] using hi
    have hcoe : w = ∑ i, (bW.repr w₀ i) • (bW i : E) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congr_arg Subtype.val hrepr
    change φ w = 0
    rw [hcoe, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hφi i, smul_zero]
  let A : E × E → W →L[ℝ] W := fun x ↦
    resW.comp ((lagrangianHessian L x).comp W.subtypeL)
  have hL2_u₀ : ContDiffAt ℝ 2 L u₀ := (hL.contDiffAt (hU.mem_nhds hu₀)).of_le (by norm_num)
  have hinj : Function.Injective (A u₀).toLinearMap := by
    intro w₁ w₂ hw
    have hsub0 : resW (lagrangianHessian L u₀ (w₁ - w₂ : E)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr hw
    have hW0 := (hresW_eq_zero _).mp hsub0
    have hsub : (w₁ - w₂ : E) ∈ hessianKer L u₀ := by
      rw [mem_hessianKer_iff]
      ext z
      rcases Submodule.mem_sup.mp (hW.sup_eq_top.symm ▸ Submodule.mem_top : z ∈ _) with
        ⟨zK, hzK, zW, hzW, rfl⟩
      have hK0 : lagrangianHessian L u₀ (w₁ - w₂ : E) zK = 0 := by
        rw [lagrangianHessian_symm hL2_u₀ _ zK, mem_hessianKer_iff.mp hzK, zero_apply]
      rw [map_add, hK0, hW0 ⟨zW, hzW⟩, add_zero, zero_apply]
    have hbot : (w₁ - w₂ : E) ∈ (⊥ : Submodule ℝ E) :=
      hW.inf_eq_bot ▸ ⟨hsub, W.sub_mem w₁.prop w₂.prop⟩
    exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hbot))
  have hbij : Function.Bijective (A u₀).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e₀ : W ≃L[ℝ] W :=
    (LinearEquiv.ofBijective (A u₀).toLinearMap hbij).toContinuousLinearEquiv
  have he₀ : ContinuousLinearEquiv.toContinuousLinearMap e₀ = A u₀ := by ext w; rfl
  have hM_smooth := contDiffOn_lagrangianHessian hU hL
  have hA_smooth : ContDiffOn ℝ 1 A U :=
    (contDiffOn_const (c := resW)).clm_comp
      (hM_smooth.clm_comp (contDiffOn_const (c := W.subtypeL)))
  let S : Set (E × E) :=
    {x ∈ U | (∃ e : W ≃L[ℝ] W, ContinuousLinearEquiv.toContinuousLinearMap e = A x) ∧
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u₀)}
  let V : Set (E × E) := interior S
  have hS_nhds : S ∈ 𝓝 u₀ := by
    have hA_cont : ContinuousAt A u₀ := (hA_smooth.contDiffAt (hU.mem_nhds hu₀)).continuousAt
    have hinv_nhds : A ⁻¹' Set.range ContinuousLinearEquiv.toContinuousLinearMap ∈ 𝓝 u₀ :=
      hA_cont (he₀ ▸ e₀.nhds)
    filter_upwards [hU.mem_nhds hu₀, hinv_nhds, hrank] with x hxU hxA hxr
    exact ⟨hxU, hxA, hxr⟩
  have hu₀V : u₀ ∈ V := mem_interior_iff_mem_nhds.mpr hS_nhds
  have hVS : V ⊆ S := interior_subset
  let invA : (E × E) → W →L[ℝ] W := fun x ↦ (A x).inverse
  have hinvA_smooth : ContDiffOn ℝ 1 invA V := by
    intro x hx
    rcases (hVS hx).2.1 with ⟨ex, hex⟩
    have hinv_at : ContDiffAt ℝ 1 (ContinuousLinearMap.inverse ∘ A) x :=
      (hex ▸ contDiffAt_map_inverse ex).comp x (hA_smooth.contDiffAt (hU.mem_nhds (hVS hx).1))
    exact hinv_at.contDiffWithinAt
  have hdimE : Module.finrank ℝ (hessianKer L u₀) + Module.finrank ℝ W = Module.finrank ℝ E := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, hW.sup_eq_top, hW.inf_eq_bot,
      finrank_top, finrank_bot, add_zero]
  refine ⟨W, V, resW, invA, hW, isOpen_interior, hu₀V, fun x hx ↦ (hVS hx).1, hinvA_smooth,
    fun _ _ φ hφ ↦ (hresW_eq_zero φ).mpr hφ, ?_, ?_⟩
  · intro x hx y φ hφ
    rcases (hVS hx).2 with ⟨⟨ex, hex⟩, hrx⟩
    have hLx2 : ContDiffAt ℝ 2 L x :=
      (hL.contDiffAt (hU.mem_nhds (hVS hx).1)).of_le (by norm_num)
    have hinv_eq : invA x = (ex.symm : W →L[ℝ] W) := by simp [invA, ← hex]
    have hres_eq : resW (lagrangianHessian L x y) = resW φ := by
      rw [← sub_eq_zero, ← map_sub, hresW_eq_zero]
      intro w
      simp [hφ w]
    let g : E := y - (invA x (resW φ) : E)
    have hres_zero : resW (lagrangianHessian L x g) = 0 := by
      have h1 : resW (lagrangianHessian L x (invA x (resW φ))) = A x (invA x (resW φ)) := rfl
      rw [map_sub, map_sub, hres_eq, h1, ← hex, hinv_eq]
      change resW φ - ex (ex.symm (resW φ)) = 0
      rw [ex.apply_symm_apply, sub_self]
    have hcompl_x : IsCompl (hessianKer L x) W := by
      have hinf : hessianKer L x ⊓ W = ⊥ := by
        rw [eq_bot_iff]
        intro z ⟨hzK, hzW⟩
        have hAz : A x ⟨z, hzW⟩ = 0 := by
          change resW (lagrangianHessian L x z) = 0
          rw [mem_hessianKer_iff.mp hzK, map_zero]
        have h0 : (⟨z, hzW⟩ : W) = 0 := ex.injective (by
          rw [map_zero]
          exact (DFunLike.congr_fun hex ⟨z, hzW⟩).trans hAz)
        exact (Submodule.mem_bot ℝ).mpr (congr_arg Subtype.val h0)
      refine IsCompl.of_eq hinf (Submodule.eq_top_of_finrank_eq ?_)
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (hessianKer L x) W
      rw [hinf, finrank_bot, add_zero, hrx] at h1
      exact h1.trans hdimE
    have hgW : ∀ w : W, lagrangianHessian L x g (w : E) = 0 :=
      (hresW_eq_zero _).mp hres_zero
    rw [mem_hessianKer_iff]
    ext z
    rcases Submodule.mem_sup.mp (hcompl_x.sup_eq_top.symm ▸ Submodule.mem_top : z ∈ _) with
      ⟨zK, hzK, zW, hzW, rfl⟩
    have hK0 : lagrangianHessian L x g zK = 0 := by
      rw [lagrangianHessian_symm hLx2 _ zK, mem_hessianKer_iff.mp hzK, zero_apply]
    rw [map_add, hK0, hgW ⟨zW, hzW⟩, add_zero, zero_apply]
  · intro e he
    rw [mem_hessianKer_iff.mp he]
    simp

/-- Local smooth extension of a vertical Hessian-null tangent vector `v ∈ vertNullSubspace L u₀`
to a differentiable section `H` of `vertNullSubspace L` on open `U` with `H u₀ = v`. -/
theorem exists_differentiableOn_vertNullSection_apply_eq [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {u₀ : E × E}
    (hu₀ : u₀ ∈ U) (hrank : ∀ᶠ x in 𝓝 u₀, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u₀)) {v : E × E} (hv : v ∈ vertNullSubspace L u₀) :
    ∃ H : E × E → E × E, DifferentiableOn ℝ H U ∧ IsVertNullSectionOn L U H ∧ H u₀ = v := by
  rcases mem_vertNullSubspace_iff.mp hv with ⟨hv1, hv2⟩
  obtain ⟨W, V, resW, invA, _, hV_open, hu₀V, hVU, hinvA_smooth, _, hproj_ker, hproj_u₀⟩ :=
    exists_local_hessian_complement hU hL hu₀ hrank
  obtain ⟨χ, hχ_supp, _, hχ_smooth, _, hχ_u₀⟩ :=
    exists_contDiff_tsupport_subset (n := (1 : ℕ∞)) (hV_open.mem_nhds hu₀V)
  let gLoc : E × E → E := fun x ↦ v.2 - (invA x (resW (lagrangianHessian L x v.2)) : E)
  let H : E × E → E × E := fun x ↦ χ x • ((0 : E), gLoc x)
  have hM_smooth := contDiffOn_lagrangianHessian hU hL
  have hH_diff : DifferentiableOn ℝ H U := by
    intro x hx
    by_cases hxV : x ∈ V
    · have hg_at : DifferentiableAt ℝ gLoc x := by
        have h1 : DifferentiableAt ℝ invA x :=
          (hinvA_smooth.contDiffAt (hV_open.mem_nhds hxV)).differentiableAt one_ne_zero
        have h2 : DifferentiableAt ℝ (fun y ↦ resW (lagrangianHessian L y v.2)) x :=
          resW.differentiableAt.comp x
            (((hM_smooth.contDiffAt (hU.mem_nhds (hVU hxV))).differentiableAt
              one_ne_zero).clm_apply (differentiableAt_const v.2))
        exact (differentiableAt_const v.2).sub
          (W.subtypeL.differentiableAt.comp x (h1.clm_apply h2))
      exact ((hχ_smooth.contDiffAt.differentiableAt (by simp)).smul
        ((differentiableAt_const (0 : E)).prodMk hg_at)).differentiableWithinAt
    · have hx_not : x ∉ tsupport χ := fun hts ↦ hxV (hχ_supp hts)
      have hev0 : H =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds hx_not] with y hy
        have hχ0 : χ y = 0 := by by_contra hne; exact hy (subset_tsupport χ hne)
        simp [H, hχ0]
      exact (hev0.differentiableAt_iff.mpr (differentiableAt_const 0)).differentiableWithinAt
  have hH_sec : IsVertNullSectionOn L U H := isVertNullSectionOn_iff.mpr fun x _ ↦ by
    by_cases hxV : x ∈ V
    · exact Submodule.smul_mem _ (χ x)
        (mem_vertNullSubspace_iff.mpr ⟨rfl, hproj_ker x hxV v.2 _ fun _ ↦ rfl⟩)
    · have hχ0 : χ x = 0 := by by_contra hne; exact hxV (hχ_supp (subset_tsupport χ hne))
      simp [H, hχ0]
  have hH_u₀ : H u₀ = v := Prod.ext (by simp [H, hv1]) (by simp [H, gLoc, hproj_u₀ v.2 hv2, hχ_u₀])
  exact ⟨H, hH_diff, hH_sec, hH_u₀⟩

/-- Involutivity of `ker̄ Ω_L`: in finite dimensions with locally constant Hessian nullity on an
open set `U` and `ContDiffOn ℝ 3 L U`, if `P₁, P₂` are `C^2` sections of `ker̄ Ω_L` on `U`, then
`[P₁, P₂]` also belongs to `ker̄ Ω_L` on `U`. -/
theorem lieBracket_isOmegaLBarKerSectionOn [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {P₁ P₂ : E × E → E × E} (hP₁_smooth : ContDiffOn ℝ 2 P₁ U) (hP₂_smooth : ContDiffOn ℝ 2 P₂ U)
    (hP₁ : IsOmegaLBarKerSectionOn L U P₁) (hP₂ : IsOmegaLBarKerSectionOn L U P₂) :
    IsOmegaLBarKerSectionOn L U (VectorField.lieBracket ℝ P₁ P₂) := by
  have hP₁_diff : DifferentiableOn ℝ P₁ U := hP₁_smooth.differentiableOn two_ne_zero
  have hP₂_diff : DifferentiableOn ℝ P₂ U := hP₂_smooth.differentiableOn two_ne_zero
  rcases isOmegaLBarKerSectionOn_iff.mp hP₁ with ⟨_, _, hP₁_ker, hP₁_vert⟩
  rcases isOmegaLBarKerSectionOn_iff.mp hP₂ with ⟨_, _, hP₂_ker, hP₂_vert⟩
  have hP₁P₂_diff : DifferentiableOn ℝ (VectorField.lieBracket ℝ P₁ P₂) U := fun x hx ↦
    ((hP₁_smooth.contDiffAt (hU.mem_nhds hx)).lieBracket_vectorField
      (hP₂_smooth.contDiffAt (hU.mem_nhds hx)) (m := 1) (by norm_num)).differentiableAt
      one_ne_zero |>.differentiableWithinAt
  refine isOmegaLBarKerSectionOn_iff.mpr
    ⟨hU, hP₁P₂_diff, lieBracket_mem_omegaLKer hU hL hP₁_diff hP₂_diff hP₁_ker hP₂_ker, ?_⟩
  intro G hG_diff hG u hu
  have hG1 : ∀ x ∈ U, (G x).1 = 0 := fun x hx ↦
    (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x hx)).1
  have hGP₁ : VectorField.lieBracket ℝ G P₁ u ∈ vertNullSubspace L u :=
    lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL hP₁_diff hP₁ hG_diff hG u hu
  have hGP₂ : VectorField.lieBracket ℝ G P₂ u ∈ vertNullSubspace L u :=
    lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL hP₂_diff hP₂ hG_diff hG u hu
  obtain ⟨H₁, hH₁_diff, hH₁_sec, hH₁_u⟩ :=
    exists_differentiableOn_vertNullSection_apply_eq hU hL hu (hrank u hu) hGP₁
  obtain ⟨H₂, hH₂_diff, hH₂_sec, hH₂_u⟩ :=
    exists_differentiableOn_vertNullSection_apply_eq hU hL hu (hrank u hu) hGP₂
  have ht1 : fderiv ℝ (fun z ↦ (P₂ z).1) u (VectorField.lieBracket ℝ G P₁ u) = 0 := by
    rw [← hH₁_u, ← fst_lieBracket_of_vert hU hu (hH₁_diff.differentiableAt (hU.mem_nhds hu))
      (hP₂_diff.differentiableAt (hU.mem_nhds hu))
      (fun x hx ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hH₁_sec x hx)).1)]
    exact mem_vertSubspace_iff.mp (hP₂_vert H₁ hH₁_diff hH₁_sec u hu)
  have ht2 : fderiv ℝ (fun z ↦ (P₁ z).1) u (VectorField.lieBracket ℝ G P₂ u) = 0 := by
    rw [← hH₂_u, ← fst_lieBracket_of_vert hU hu (hH₂_diff.differentiableAt (hU.mem_nhds hu))
      (hP₁_diff.differentiableAt (hU.mem_nhds hu))
      (fun x hx ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hH₂_sec x hx)).1)]
    exact mem_vertSubspace_iff.mp (hP₁_vert H₂ hH₂_diff hH₂_sec u hu)
  rw [mem_vertSubspace_iff, fst_lieBracket_vertNull_lieBracket hU hu hG_diff hG1 hP₁_smooth
    hP₂_smooth
    (fun x hx ↦ mem_vertSubspace_iff.mp (hP₁_vert G hG_diff hG x hx))
    (fun x hx ↦ mem_vertSubspace_iff.mp (hP₂_vert G hG_diff hG x hx)),
    ht1, ht2, sub_self]

/-- `C^2` smoothness of `lagrangianLinearEnergy L` at `u` when `L` is `C^3` at `u`. -/
theorem contDiffAt_lagrangianLinearEnergy_of_three {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 3 L u) : ContDiffAt ℝ 2 (lagrangianLinearEnergy L) u := by
  have hp : ContDiffAt ℝ 2 (fun x : E × E ↦ (linearLegendreMap L x).2) u := by
    rw [show (fun x : E × E ↦ (linearLegendreMap L x).2) =
        fun x : E × E ↦ fderiv ℝ (fun v ↦ L (x.1, v)) x.2 from funext (linearLegendreMap_snd L)]
    exact ContDiffAt.fderiv (m := 2) (n := 3)
      (hL.comp (u, u.2) ((contDiffAt_fst.comp (u, u.2) contDiffAt_fst).prodMk contDiffAt_snd))
      contDiffAt_snd (by norm_num)
  rw [show lagrangianLinearEnergy L = fun x : E × E ↦ (linearLegendreMap L x).2 x.2 - L x from
    funext (lagrangianLinearEnergy_def L)]
  exact (hp.clm_apply contDiffAt_snd).sub (hL.of_le (by norm_num))

/-- Vertical-null invariance of first-order constraint functions (`G γ_n^{[1]} = 0`): if `P` is a
differentiable section of `ker̄ Ω_L` on an open set `U` (`ContDiffOn ℝ 3 L U`) with locally
constant Hessian nullity in finite dimensions, then `firstOrderConstraintFun L (fun x ↦ (P x).1)`
belongs to `F̄` on `U`. -/
theorem isVertNullInvariantFunOn_firstOrderConstraintFun_of_omegaLBarKer
    [FiniteDimensional ℝ E] {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {P : E × E → E × E} (hP_diff : DifferentiableOn ℝ P U)
    (hP : IsOmegaLBarKerSectionOn L U P) :
    IsVertNullInvariantFunOn L U (firstOrderConstraintFun L fun x ↦ (P x).1) := by
  have hev_γ_at {u : E × E} (hu : u ∈ U) :
      firstOrderConstraintFun L (fun x ↦ (P x).1) =ᶠ[𝓝 u]
        fun x ↦ fderiv ℝ (lagrangianLinearEnergy L) x (P x) := by
    filter_upwards [hU.mem_nhds hu] with x hx
    rw [firstOrderConstraintFun_def, fderiv_lagrangianLinearEnergy_apply_omegaLKer
      ((hL.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))
      ((isOmegaLBarKerSectionOn_iff.mp hP).2.2.1 x hx)]
  refine isVertNullInvariantFunOn_iff.mpr ⟨hU, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
    have hE2 : ContDiffAt ℝ 2 (lagrangianLinearEnergy L) u :=
      contDiffAt_lagrangianLinearEnergy_of_three (hL.contDiffAt hnhds)
    exact ((hev_γ_at hu).differentiableAt_iff.mpr
      (((hE2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (hP_diff.differentiableAt hnhds))).differentiableWithinAt
  · obtain ⟨G, hG_diff, hG_sec, hGu⟩ :=
      exists_differentiableOn_vertNullSection_apply_eq hU hL hu (hrank u hu) hv
    have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
    have hL3 : ContDiffAt ℝ 3 L u := hL.contDiffAt hnhds
    have hE2 : ContDiffAt ℝ 2 (lagrangianLinearEnergy L) u :=
      contDiffAt_lagrangianLinearEnergy_of_three hL3
    have hev_GE :
        (fun x ↦ fderiv ℝ (lagrangianLinearEnergy L) x (G x)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnhds] with x hx
      rcases mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG_sec x hx) with
        ⟨hG1, hG2⟩
      rw [show G x = (0, (G x).2) from Prod.ext hG1 rfl]
      exact fderiv_lagrangianLinearEnergy_vertNull
        ((hL.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num)) (hessianKer_def L x ▸ hG2)
    have hcomm := VectorField.fderiv_apply_lieBracket (𝕜 := ℝ) (V := G) (W := P) hE2 (by simp)
      (hG_diff.differentiableAt hnhds) (hP_diff.differentiableAt hnhds)
    have hGP : VectorField.lieBracket ℝ G P u ∈ vertNullSubspace L u :=
      lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn
        hU hL hP_diff hP hG_diff hG_sec u hu
    rcases mem_vertNullSubspace_iff.mp hGP with ⟨hGP1, hGP2⟩
    have hE_GP : fderiv ℝ (lagrangianLinearEnergy L) u (VectorField.lieBracket ℝ G P u) = 0 := by
      rw [show VectorField.lieBracket ℝ G P u = (0, (VectorField.lieBracket ℝ G P u).2) from
        Prod.ext hGP1 rfl]
      exact fderiv_lagrangianLinearEnergy_vertNull (hL3.of_le (by norm_num))
        (hessianKer_def L u ▸ hGP2)
    have hP_GE : fderiv ℝ (fun x ↦ fderiv ℝ (lagrangianLinearEnergy L) x (G x)) u (P u) = 0 := by
      rw [hev_GE.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv, zero_apply]
    rw [← hGu, (hev_γ_at hu).fderiv_eq]
    linarith

/-- Invariance of `IsOmegaLBarKerSectionOn` under equivalence modulo `vertNullSubspace L`. -/
theorem isOmegaLBarKerSectionOn_congr {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {P₁ P₂ : E × E → E × E}
    (hP₁_diff : DifferentiableOn ℝ P₁ U) (hP₂_diff : DifferentiableOn ℝ P₂ U)
    (heq : VertNullEquivOn L U P₁ P₂) :
    IsOmegaLBarKerSectionOn L U P₁ ↔ IsOmegaLBarKerSectionOn L U P₂ := by
  have haux {A B : E × E → E × E} (hA_diff : DifferentiableOn ℝ A U)
      (hB_diff : DifferentiableOn ℝ B U) (hAB : VertNullEquivOn L U B A)
      (hA : IsOmegaLBarKerSectionOn L U A) : IsOmegaLBarKerSectionOn L U B := by
    have hD_sec : IsVertNullSectionOn L U (B - A) :=
      isVertNullSectionOn_iff.mpr (vertNullEquivOn_iff.mp hAB)
    have hD_bar : IsOmegaLBarKerSectionOn L U (B - A) :=
      isOmegaLBarKerSectionOn_of_isVertNullSectionOn hU hL (hB_diff.sub hA_diff) hD_sec
    rcases isOmegaLBarKerSectionOn_iff.mp hA with ⟨_, _, hA_ker, hA_vert⟩
    rcases isOmegaLBarKerSectionOn_iff.mp hD_bar with ⟨_, _, hD_ker, hD_vert⟩
    refine isOmegaLBarKerSectionOn_iff.mpr
      ⟨hU, hB_diff, fun u hu ↦ ?_, fun G hG_diff hG u hu ↦ ?_⟩
    · have hsum : B u = A u + (B - A) u := by simp
      rw [hsum]
      exact Submodule.add_mem _ (hA_ker u hu) (hD_ker u hu)
    · have hsum : B = A + (B - A) := funext fun x ↦ by ext <;> simp
      rw [hsum, VectorField.lieBracket_add_right (hA_diff.differentiableAt (hU.mem_nhds hu))
        ((hB_diff.sub hA_diff).differentiableAt (hU.mem_nhds hu))]
      exact Submodule.add_mem _ (hA_vert G hG_diff hG u hu) (hD_vert G hG_diff hG u hu)
  exact ⟨haux hP₁_diff hP₂_diff (vertNullEquivOn_symm heq), haux hP₂_diff hP₁_diff heq⟩

/-- `ℝ`-submodule of `C^∞` vector fields on an open set `U` belonging to `ker̄ Ω_L`. -/
noncomputable def omegaLBarKerSubmodule (L : E × E → ℝ) {U : Set (E × E)} (hU : IsOpen U) :
    Submodule ℝ (E × E → E × E) where
  carrier := {P | ContDiffOn ℝ ∞ P U ∧ IsOmegaLBarKerSectionOn L U P}
  zero_mem' := ⟨contDiffOn_const, isOmegaLBarKerSectionOn_iff.mpr
    ⟨hU, (contDiffOn_const (n := ∞)).differentiableOn (by simp), fun _ _ ↦ Submodule.zero_mem _,
      fun _ _ _ _ _ ↦ by simp⟩⟩
  add_mem' {P₁ P₂} h₁ h₂ := ⟨h₁.1.add h₂.1, by
    rcases isOmegaLBarKerSectionOn_iff.mp h₁.2 with ⟨_, _, h₁_ker, h₁_vert⟩
    rcases isOmegaLBarKerSectionOn_iff.mp h₂.2 with ⟨_, _, h₂_ker, h₂_vert⟩
    refine isOmegaLBarKerSectionOn_iff.mpr
      ⟨hU, (h₁.1.add h₂.1).differentiableOn (by simp),
        fun u hu ↦ Submodule.add_mem _ (h₁_ker u hu) (h₂_ker u hu),
        fun G hG_diff hG u hu ↦ ?_⟩
    rw [VectorField.lieBracket_add_right
      ((h₁.1.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp))
      ((h₂.1.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp))]
    exact Submodule.add_mem _ (h₁_vert G hG_diff hG u hu) (h₂_vert G hG_diff hG u hu)⟩
  smul_mem' c {P} hP := ⟨hP.1.const_smul c, by
    rcases isOmegaLBarKerSectionOn_iff.mp hP.2 with ⟨_, _, hP_ker, hP_vert⟩
    refine isOmegaLBarKerSectionOn_iff.mpr
      ⟨hU, (hP.1.const_smul c).differentiableOn (by simp),
        fun u hu ↦ Submodule.smul_mem _ c (hP_ker u hu),
        fun G hG_diff hG u hu ↦ ?_⟩
    rw [VectorField.lieBracket_const_smul_right
      ((hP.1.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp))]
    exact Submodule.smul_mem _ c (hP_vert G hG_diff hG u hu)⟩

@[simp]
theorem mem_omegaLBarKerSubmodule_iff {L : E × E → ℝ} {U : Set (E × E)} {hU : IsOpen U}
    {P : E × E → E × E} :
    P ∈ omegaLBarKerSubmodule L hU ↔ ContDiffOn ℝ ∞ P U ∧ IsOmegaLBarKerSectionOn L U P :=
  Iff.rfl

/-- `ℝ`-submodule of `C^∞` vector fields on `U` taking values in `vertNullSubspace L`. -/
noncomputable def vertNullSectionSubmodule (L : E × E → ℝ) (U : Set (E × E)) :
    Submodule ℝ (E × E → E × E) where
  carrier := {G | ContDiffOn ℝ ∞ G U ∧ IsVertNullSectionOn L U G}
  zero_mem' := ⟨contDiffOn_const, isVertNullSectionOn_iff.mpr fun _ _ ↦ Submodule.zero_mem _⟩
  add_mem' {_G₁ _G₂} h₁ h₂ := ⟨h₁.1.add h₂.1, isVertNullSectionOn_iff.mpr fun u hu ↦
    Submodule.add_mem _ (isVertNullSectionOn_iff.mp h₁.2 u hu)
      (isVertNullSectionOn_iff.mp h₂.2 u hu)⟩
  smul_mem' c {_G} hG := ⟨hG.1.const_smul c, isVertNullSectionOn_iff.mpr fun u hu ↦
    Submodule.smul_mem _ c (isVertNullSectionOn_iff.mp hG.2 u hu)⟩

@[simp]
theorem mem_vertNullSectionSubmodule_iff {L : E × E → ℝ} {U : Set (E × E)}
    {G : E × E → E × E} :
    G ∈ vertNullSectionSubmodule L U ↔ ContDiffOn ℝ ∞ G U ∧ IsVertNullSectionOn L U G :=
  Iff.rfl

/-- Inclusion `vertNullSectionSubmodule L U ≤ omegaLBarKerSubmodule L hU` when `L` is `C^3` on
`U`. -/
theorem vertNullSectionSubmodule_le_omegaLBarKerSubmodule {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) :
    vertNullSectionSubmodule L U ≤ omegaLBarKerSubmodule L hU := fun _ hG ↦
  ⟨hG.1, isOmegaLBarKerSectionOn_of_isVertNullSectionOn hU hL
    (hG.1.differentiableOn (by simp)) hG.2⟩

/-- Genuine quotient `ℝ`-module `ker̄ Ω_L / G` of `C^∞` sections of `ker̄ Ω_L` modulo `C^∞`
sections of `vertNullSubspace L`. -/
abbrev omegaLBarKerQuotient (L : E × E → ℝ) {U : Set (E × E)} (hU : IsOpen U) : Type _ :=
  (omegaLBarKerSubmodule L hU) ⧸
    (vertNullSectionSubmodule L U).comap (omegaLBarKerSubmodule L hU).subtype

/-- Two smooth sections `P₁, P₂ ∈ omegaLBarKerSubmodule L hU` represent the same class in
`omegaLBarKerQuotient L hU` if and only if `VertNullEquivOn L U P₁ P₂`. -/
theorem omegaLBarKerQuotient_mk_eq_iff {L : E × E → ℝ} {U : Set (E × E)} {hU : IsOpen U}
    (P₁ P₂ : omegaLBarKerSubmodule L hU) :
    Submodule.Quotient.mk (p := (vertNullSectionSubmodule L U).comap
      (omegaLBarKerSubmodule L hU).subtype) P₁ = Submodule.Quotient.mk P₂ ↔
      VertNullEquivOn L U (P₁ : E × E → E × E) (P₂ : E × E → E × E) := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
    mem_vertNullSectionSubmodule_iff, isVertNullSectionOn_iff, vertNullEquivOn_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨P₁.prop.1.sub P₂.prop.1, h⟩⟩

end SymmetryAlgebra


end Papers.arxiv_2006_02614
