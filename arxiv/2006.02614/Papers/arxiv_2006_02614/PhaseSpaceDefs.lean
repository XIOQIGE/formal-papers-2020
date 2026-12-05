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

public import Papers.arxiv_2006_02614.LagrangeKernel

/-!
# Phase-Space Constraint Forms, Symmetry Distributions, and Projectability Predicates

Shared geometric definitions and basic evaluation/equivalence APIs on the velocity phase space
`E × E` for first-order Lagrangian constraints, the constraint 1-form `β[X_E]`, Cartan Lie
derivatives of 1-forms, vertical-null invariant functions, projectable vector fields, the symmetry
distribution `ker̄ Ω_L`, and Euler–Lagrange solutions of the energy equation, under standard Lean
axioms.

## Main declarations

- **First-order constraints and constraint 1-form**: `solvfForceForm`, `firstOrderConstraintFun`,
  `firstOrderConstraintSet`, `zeroFormOfFun`, `constraintOneForm`,
  `constraintOneForm_add_omegaLKer`, `lieDerivOneForm`, `lieDerivOneForm_eq_extDeriv_add`.
- **Vertical-null sections, projectability, and symmetry distributions**: `IsVertNullSectionOn`,
  `IsVertNullInvariantFunOn`, `IsLegendreProjectableFunOn`, `IsLegendreProjectableVecOn`,
  `IsVertNullNormalizerOn`, `IsOmegaLBarKerSectionOn`,
  `isOmegaLBarKerSectionOn_of_isVertNullSectionOn`, `VertNullEquivOn`, `IsEnergySolutionOn`,
  `IsEulerLagrangeEnergySolutionOn`, `IsSymmetryGeneratorOn`, `isSymmetryGeneratorOn_iff_extDeriv`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`):
- First-order constraints and `β[X_E]` (`\label{LCon}`, `\label{EnG0}`, `\label{betaform}`,
  lines 1093–1197): `solvfForceForm`, `firstOrderConstraintFun`, `firstOrderConstraintSet`,
  `constraintOneForm`, `constraintOneForm_add_omegaLKer`.
- Symmetry subbundle `ker̄ Ω_L`, function algebra `F̄`, equivalence modulo `G`, and `Sym`
  (`\label{Sym}`, `\label{function}`, lines 1206–1401): `IsOmegaLBarKerSectionOn`,
  `IsVertNullInvariantFunOn`, `VertNullEquivOn`, `lieDerivOneForm`, `IsSymmetryGeneratorOn`,
  `isSymmetryGeneratorOn_iff_extDeriv`.
- Energy solution spaces `Sol` and `Sol̄` (`\label{Sol}`, `\label{GenSol}`, lines 1419–1472):
  `IsEnergySolutionOn`, `IsEulerLagrangeEnergySolutionOn`.
- Legendre projectability of functions and vector fields (`\label{image}`, `\label{Proj-f}`,
  `\label{Gf}`, `\label{Proj-V}`, lines 1886–1937): `IsLegendreProjectableFunOn`,
  `IsLegendreProjectableVecOn`, `IsVertNullNormalizerOn`.

## Formalization notes

None for the definitions and Cartan identities in this module.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

section ConstraintForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dynamical force 1-form `Ψ(u) : StrongDual ℝ E` sending `δq` to
`∂_q E(q, v)(δq) + F(q, v)(δq, v)`. -/
noncomputable def solvfForceForm (L : E × E → ℝ) (u : E × E) : StrongDual ℝ E :=
  fderiv ℝ (fun q ↦ lagrangianLinearEnergy L (q, u.2)) u.1 + lagrangianForceForm L u u.2

theorem solvfForceForm_def (L : E × E → ℝ) (u : E × E) :
    solvfForceForm L u =
      fderiv ℝ (fun q ↦ lagrangianLinearEnergy L (q, u.2)) u.1 + lagrangianForceForm L u u.2 := by
  rfl

@[simp, grind =]
theorem solvfForceForm_apply (L : E × E → ℝ) (u : E × E) (δq : E) :
    solvfForceForm L u δq =
      fderiv ℝ (fun q ↦ lagrangianLinearEnergy L (q, u.2)) u.1 δq +
        lagrangianForceBilin L u δq u.2 := by
  rw [solvfForceForm_def, add_apply, lagrangianForceForm_apply]

/-- First-order Lagrangian constraint function `γ^{[1]}_z(u) = Ψ(u)(z(u))` associated with a
horizontal Hessian-null direction `z : E × E → E`. -/
noncomputable def firstOrderConstraintFun (L : E × E → ℝ) (z : E × E → E) (u : E × E) : ℝ :=
  solvfForceForm L u (z u)

theorem firstOrderConstraintFun_def (L : E × E → ℝ) (z : E × E → E) (u : E × E) :
    firstOrderConstraintFun L z u = solvfForceForm L u (z u) := by
  rfl

@[simp, grind =]
theorem firstOrderConstraintFun_apply (L : E × E → ℝ) (z : E × E → E) (u : E × E) :
    firstOrderConstraintFun L z u =
      fderiv ℝ (fun q ↦ lagrangianLinearEnergy L (q, u.2)) u.1 (z u) +
        lagrangianForceBilin L u (z u) u.2 := by
  rw [firstOrderConstraintFun_def, solvfForceForm_apply]

/-- First-order Lagrangian constraint locus
`P_L^{[1]} = {u ∈ U | ∀ c ∈ hessianKer L u, solvfForceForm L u c = 0}`. -/
def firstOrderConstraintSet (L : E × E → ℝ) (U : Set (E × E)) : Set (E × E) :=
  {u ∈ U | ∀ c ∈ hessianKer L u, solvfForceForm L u c = 0}

theorem firstOrderConstraintSet_def (L : E × E → ℝ) (U : Set (E × E)) :
    firstOrderConstraintSet L U = {u ∈ U | ∀ c ∈ hessianKer L u, solvfForceForm L u c = 0} := by
  rfl

@[simp, grind =]
theorem mem_firstOrderConstraintSet_iff {L : E × E → ℝ} {U : Set (E × E)} {u : E × E} :
    u ∈ firstOrderConstraintSet L U ↔
      u ∈ U ∧ ∀ c ∈ hessianKer L u, solvfForceForm L u c = 0 :=
  Iff.rfl

theorem firstOrderConstraintSet_subset (L : E × E → ℝ) (U : Set (E × E)) :
    firstOrderConstraintSet L U ⊆ U :=
  fun _ hu ↦ hu.1

/-- Canonical promotion of a scalar function `f : V → ℝ` to a continuous alternating `0`-form. -/
noncomputable def zeroFormOfFun {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (x : V) : V [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmptyLIE ℝ V ℝ (Fin 0) (f x)

theorem zeroFormOfFun_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (x : V) :
    zeroFormOfFun f x = ContinuousAlternatingMap.constOfIsEmptyLIE ℝ V ℝ (Fin 0) (f x) := by
  rfl

@[simp, grind =]
theorem zeroFormOfFun_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (x : V) (v : Fin 0 → V) :
    zeroFormOfFun f x v = f x := by
  rfl

@[simp]
theorem extDeriv_zeroFormOfFun_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (v : Fin 1 → V) :
    extDeriv (zeroFormOfFun f) x v = fderiv ℝ f x (v 0) := by
  have hd : DifferentiableAt ℝ (zeroFormOfFun f) x :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ V ℝ
      (Fin 0)).toContinuousLinearEquiv.differentiableAt.comp x hf
  rw [extDeriv_apply hd, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  have heq : (fun y : V ↦ zeroFormOfFun f y (Fin.removeNth 0 v)) = f := funext fun _ ↦ rfl
  rw [heq]

/-- Constraint 1-form `β[X_E](u) = dE(u) - i_{X_E(u)} Ω_L(u)` on `E × E`. -/
noncomputable def constraintOneForm (L : E × E → ℝ) (X : E × E → E × E) (u : E × E) :
    (E × E) [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1))
    (fderiv ℝ (lagrangianLinearEnergy L) u - omegaLFlat L u (X u))

theorem constraintOneForm_def (L : E × E → ℝ) (X : E × E → E × E) (u : E × E) :
    constraintOneForm L X u =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1))
        (fderiv ℝ (lagrangianLinearEnergy L) u - omegaLFlat L u (X u)) := by
  rfl

@[simp, grind =]
theorem constraintOneForm_apply (L : E × E → ℝ) (X : E × E → E × E) (u : E × E)
    (v : Fin 1 → E × E) :
    constraintOneForm L X u v =
      fderiv ℝ (lagrangianLinearEnergy L) u (v 0) - lagrangianOmega L u ![X u, v 0] := by
  rw [constraintOneForm_def]
  simp [omegaLFlat_apply]

/-- Adding a section `K` of `omegaLKer L` leaves `constraintOneForm L X` invariant
(`β[X + K] = β[X]`). -/
theorem constraintOneForm_add_omegaLKer {L : E × E → ℝ} {X K : E × E → E × E} {u : E × E}
    (hK : K u ∈ omegaLKer L u) :
    constraintOneForm L (X + K) u = constraintOneForm L X u := by
  ext v
  have hK0 : omegaLFlat L u (K u) (v 0) = 0 := by
    rw [mem_omegaLKer_iff_flat.mp hK, zero_apply]
  have hadd : lagrangianOmega L u ![X u + K u, v 0] = lagrangianOmega L u ![X u, v 0] := by
    rw [← omegaLFlat_apply, map_add, add_apply, hK0, add_zero, omegaLFlat_apply]
  simp [Pi.add_apply, hadd]

/-- Geometric Lie derivative `(L_P α)(u)` of a continuous 1-form `α` along a vector field `P` on a
normed space `V`: `(L_P α)_u(Y) = (dα_u(P u))(![Y]) + α_u(![dP_u(Y)])`. -/
noncomputable def lieDerivOneForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V → V) (α : V → V [⋀^Fin 1]→L[ℝ] ℝ) (u : V) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  fderiv ℝ α u (P u) + (α u).compContinuousLinearMap (fderiv ℝ P u)

theorem lieDerivOneForm_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V → V) (α : V → V [⋀^Fin 1]→L[ℝ] ℝ) (u : V) :
    lieDerivOneForm P α u = fderiv ℝ α u (P u) + (α u).compContinuousLinearMap (fderiv ℝ P u) := by
  rfl

@[simp, grind =]
theorem lieDerivOneForm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V → V) (α : V → V [⋀^Fin 1]→L[ℝ] ℝ) (u : V) (v : Fin 1 → V) :
    lieDerivOneForm P α u v = fderiv ℝ α u (P u) v + α u ![fderiv ℝ P u (v 0)] := by
  rw [lieDerivOneForm_def, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  ext i
  fin_cases i
  rfl

/-- Cartan's magic formula `L_P α = d(i_P α) + i_P(dα)` for differentiable 1-forms `α` and vector
fields `P`. -/
theorem lieDerivOneForm_eq_extDeriv_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : V → V} {α : V → V [⋀^Fin 1]→L[ℝ] ℝ} {u : V}
    (hP : DifferentiableAt ℝ P u) (hα : DifferentiableAt ℝ α u) (Y : V) :
    lieDerivOneForm P α u ![Y] =
      extDeriv (zeroFormOfFun fun x ↦ α x ![P x]) u ![Y] + extDeriv α u ![P u, Y] := by
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv
  let ev : (V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] StrongDual ℝ V := e.symm.toContinuousLinearMap
  have hev_app (η : V [⋀^Fin 1]→L[ℝ] ℝ) (w : V) : ev η w = η ![w] := by
    simp only [Fin.isValue, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
      ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
      ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply, ev, e]
    exact congr_arg η (funext fun i ↦ by fin_cases i; rfl)
  have hprod : HasFDerivAt (fun x ↦ ev (α x) (P x))
      ((ev (α u)).comp (fderiv ℝ P u) +
        (ContinuousLinearMap.apply ℝ ℝ (P u)).comp (ev.comp (fderiv ℝ α u))) u :=
    (ev.hasFDerivAt.comp u hα.hasFDerivAt).clm_apply hP.hasFDerivAt
  have hiP_eq : (fun x ↦ α x ![P x]) = fun x ↦ ev (α x) (P x) :=
    funext fun x ↦ (hev_app (α x) (P x)).symm
  have hiP_diff : DifferentiableAt ℝ (fun x ↦ α x ![P x]) u := by
    rw [hiP_eq]; exact hprod.differentiableAt
  have hd_iP : extDeriv (zeroFormOfFun fun x ↦ α x ![P x]) u ![Y] =
      α u ![fderiv ℝ P u Y] + fderiv ℝ α u Y ![P u] := by
    rw [extDeriv_zeroFormOfFun_apply hiP_diff, Matrix.cons_val_zero, hiP_eq, hprod.fderiv]
    simp [hev_app]
  have hconst_deriv (Z W : V) : fderiv ℝ (fun x ↦ α x ![Z]) u W = fderiv ℝ α u W ![Z] := by
    have hc : HasFDerivAt (fun x ↦ ev (α x) Z)
        ((ContinuousLinearMap.apply ℝ ℝ Z).comp (ev.comp (fderiv ℝ α u))) u :=
      (ContinuousLinearMap.apply ℝ ℝ Z).hasFDerivAt.comp u (ev.hasFDerivAt.comp u hα.hasFDerivAt)
    rw [show (fun x ↦ α x ![Z]) = fun x ↦ ev (α x) Z from funext fun x ↦ (hev_app (α x) Z).symm,
      hc.fderiv]
    simp [hev_app]
  have hrem0 : Fin.removeNth (0 : Fin 2) ![P u, Y] = ![Y] := funext fun i ↦ by fin_cases i; rfl
  have hrem1 : Fin.removeNth (1 : Fin 2) ![P u, Y] = ![P u] := funext fun i ↦ by fin_cases i; rfl
  have hi_dα : extDeriv α u ![P u, Y] = fderiv ℝ α u (P u) ![Y] - fderiv ℝ α u Y ![P u] := by
    rw [extDeriv_apply hα, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hrem0, hrem1, hconst_deriv Y (P u),
      hconst_deriv (P u) Y]
    ring
  rw [lieDerivOneForm_apply, Matrix.cons_val_zero, hd_iP, hi_dα]
  ring

end ConstraintForms

section DistributionsAndProjectability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector field `G : E × E → E × E` is a section of `vertNullSubspace L` on `U`. -/
def IsVertNullSectionOn (L : E × E → ℝ) (U : Set (E × E)) (G : E × E → E × E) : Prop :=
  ∀ u ∈ U, G u ∈ vertNullSubspace L u

theorem isVertNullSectionOn_def (L : E × E → ℝ) (U : Set (E × E)) (G : E × E → E × E) :
    IsVertNullSectionOn L U G = ∀ u ∈ U, G u ∈ vertNullSubspace L u := by
  rfl

@[simp, grind =]
theorem isVertNullSectionOn_iff {L : E × E → ℝ} {U : Set (E × E)} {G : E × E → E × E} :
    IsVertNullSectionOn L U G ↔ ∀ u ∈ U, G u ∈ vertNullSubspace L u :=
  Iff.rfl

/-- Equivalence of vector fields on `U` modulo `vertNullSubspace L` (`X ∼ Y ↔ X - Y ∈ G`). -/
def VertNullEquivOn (L : E × E → ℝ) (U : Set (E × E)) (X Y : E × E → E × E) : Prop :=
  ∀ u ∈ U, X u - Y u ∈ vertNullSubspace L u

theorem vertNullEquivOn_def (L : E × E → ℝ) (U : Set (E × E)) (X Y : E × E → E × E) :
    VertNullEquivOn L U X Y = ∀ u ∈ U, X u - Y u ∈ vertNullSubspace L u := by
  rfl

@[simp, grind =]
theorem vertNullEquivOn_iff {L : E × E → ℝ} {U : Set (E × E)} {X Y : E × E → E × E} :
    VertNullEquivOn L U X Y ↔ ∀ u ∈ U, X u - Y u ∈ vertNullSubspace L u :=
  Iff.rfl

theorem vertNullEquivOn_refl (L : E × E → ℝ) (U : Set (E × E)) (X : E × E → E × E) :
    VertNullEquivOn L U X X :=
  fun _ _ ↦ by simp

theorem vertNullEquivOn_symm {L : E × E → ℝ} {U : Set (E × E)} {X Y : E × E → E × E}
    (h : VertNullEquivOn L U X Y) : VertNullEquivOn L U Y X :=
  fun u hu ↦ by simpa using Submodule.neg_mem _ (h u hu)

theorem vertNullEquivOn_trans {L : E × E → ℝ} {U : Set (E × E)} {X Y Z : E × E → E × E}
    (hXY : VertNullEquivOn L U X Y) (hYZ : VertNullEquivOn L U Y Z) :
    VertNullEquivOn L U X Z :=
  fun u hu ↦ by simpa [sub_add_sub_cancel] using Submodule.add_mem _ (hXY u hu) (hYZ u hu)

/-- A scalar function `f : E × E → ℝ` belongs to `F̄` on an open set `U` when `f` is differentiable
on `U` and its directional derivative vanishes along `vertNullSubspace L` at every point of `U`
(`Gf = 0` for all `G ∈ G`). -/
def IsVertNullInvariantFunOn (L : E × E → ℝ) (U : Set (E × E)) (f : E × E → ℝ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℝ f U ∧
    ∀ u ∈ U, ∀ G ∈ vertNullSubspace L u, fderiv ℝ f u G = 0

theorem isVertNullInvariantFunOn_def (L : E × E → ℝ) (U : Set (E × E)) (f : E × E → ℝ) :
    IsVertNullInvariantFunOn L U f =
      (IsOpen U ∧ DifferentiableOn ℝ f U ∧
        ∀ u ∈ U, ∀ G ∈ vertNullSubspace L u, fderiv ℝ f u G = 0) := by
  rfl

@[simp, grind =]
theorem isVertNullInvariantFunOn_iff {L : E × E → ℝ} {U : Set (E × E)} {f : E × E → ℝ} :
    IsVertNullInvariantFunOn L U f ↔
      IsOpen U ∧ DifferentiableOn ℝ f U ∧
        ∀ u ∈ U, ∀ G ∈ vertNullSubspace L u, fderiv ℝ f u G = 0 :=
  Iff.rfl

/-- Characterization of `IsVertNullInvariantFunOn` via sections `G` of `vertNullSubspace L`. -/
theorem isVertNullInvariantFunOn_iff_section {L : E × E → ℝ} {U : Set (E × E)} {f : E × E → ℝ} :
    IsVertNullInvariantFunOn L U f ↔
      IsOpen U ∧ DifferentiableOn ℝ f U ∧
        ∀ G : E × E → E × E, IsVertNullSectionOn L U G → ∀ u ∈ U, fderiv ℝ f u (G u) = 0 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hf G hG u hu ↦ hf u hu (G u) (hG u hu), fun hf u hu v hv ↦ ?_⟩
  classical
  let G : E × E → E × E := fun x ↦ if x = u then v else 0
  have hG : IsVertNullSectionOn L U G := fun x _ ↦ by
    simp only [G]; split_ifs with hxu
    · subst hxu; exact hv
    · exact Submodule.zero_mem _
  simpa [G] using hf G hG u hu

/-- A scalar function `f : E × E → ℝ` is Legendre-projectable on `U` when `f` is constant on every
fiber `{u ∈ U | linearLegendreMap L u = s}`. -/
def IsLegendreProjectableFunOn (L : E × E → ℝ) (U : Set (E × E)) (f : E × E → ℝ) : Prop :=
  ∀ u₁ ∈ U, ∀ u₂ ∈ U, linearLegendreMap L u₁ = linearLegendreMap L u₂ → f u₁ = f u₂

theorem isLegendreProjectableFunOn_def (L : E × E → ℝ) (U : Set (E × E)) (f : E × E → ℝ) :
    IsLegendreProjectableFunOn L U f =
      ∀ u₁ ∈ U, ∀ u₂ ∈ U, linearLegendreMap L u₁ = linearLegendreMap L u₂ → f u₁ = f u₂ := by
  rfl

@[simp, grind =]
theorem isLegendreProjectableFunOn_iff {L : E × E → ℝ} {U : Set (E × E)} {f : E × E → ℝ} :
    IsLegendreProjectableFunOn L U f ↔
      ∀ u₁ ∈ U, ∀ u₂ ∈ U, linearLegendreMap L u₁ = linearLegendreMap L u₂ → f u₁ = f u₂ :=
  Iff.rfl

/-- A vector field `X : E × E → E × E` is Legendre-projectable on `U` when its pushforward
`d(linearLegendreMap L)_u (X u)` is constant on every Legendre fiber inside `U`. -/
def IsLegendreProjectableVecOn (L : E × E → ℝ) (U : Set (E × E)) (X : E × E → E × E) : Prop :=
  ∀ u₁ ∈ U, ∀ u₂ ∈ U, linearLegendreMap L u₁ = linearLegendreMap L u₂ →
    fderiv ℝ (linearLegendreMap L) u₁ (X u₁) = fderiv ℝ (linearLegendreMap L) u₂ (X u₂)

theorem isLegendreProjectableVecOn_def (L : E × E → ℝ) (U : Set (E × E))
    (X : E × E → E × E) :
    IsLegendreProjectableVecOn L U X =
      ∀ u₁ ∈ U, ∀ u₂ ∈ U, linearLegendreMap L u₁ = linearLegendreMap L u₂ →
        fderiv ℝ (linearLegendreMap L) u₁ (X u₁) =
          fderiv ℝ (linearLegendreMap L) u₂ (X u₂) := by
  rfl

@[simp, grind =]
theorem isLegendreProjectableVecOn_iff {L : E × E → ℝ} {U : Set (E × E)}
    {X : E × E → E × E} :
    IsLegendreProjectableVecOn L U X ↔
      ∀ u₁ ∈ U, ∀ u₂ ∈ U, linearLegendreMap L u₁ = linearLegendreMap L u₂ →
        fderiv ℝ (linearLegendreMap L) u₁ (X u₁) =
          fderiv ℝ (linearLegendreMap L) u₂ (X u₂) :=
  Iff.rfl

/-- Normalizer distribution `T̄P_L` on an open set `U`: differentiable vector fields `X` such that
`[X, G] ∈ G` on `U` for all differentiable sections `G` of `vertNullSubspace L`. -/
def IsVertNullNormalizerOn (L : E × E → ℝ) (U : Set (E × E)) (X : E × E → E × E) : Prop :=
  IsOpen U ∧ DifferentiableOn ℝ X U ∧
    ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
      ∀ u ∈ U, VectorField.lieBracket ℝ X G u ∈ vertNullSubspace L u

theorem isVertNullNormalizerOn_def (L : E × E → ℝ) (U : Set (E × E)) (X : E × E → E × E) :
    IsVertNullNormalizerOn L U X =
      (IsOpen U ∧ DifferentiableOn ℝ X U ∧
        ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
          ∀ u ∈ U, VectorField.lieBracket ℝ X G u ∈ vertNullSubspace L u) := by
  rfl

@[simp, grind =]
theorem isVertNullNormalizerOn_iff {L : E × E → ℝ} {U : Set (E × E)} {X : E × E → E × E} :
    IsVertNullNormalizerOn L U X ↔
      IsOpen U ∧ DifferentiableOn ℝ X U ∧
        ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
          ∀ u ∈ U, VectorField.lieBracket ℝ X G u ∈ vertNullSubspace L u :=
  Iff.rfl

/-- Symmetry kernel subbundle `ker̄ Ω_L` on an open set `U`: differentiable sections `P` of
`omegaLKer L` such that `[G, P](u) ∈ vertSubspace E` for every differentiable section `G` of
`vertNullSubspace L`. -/
def IsOmegaLBarKerSectionOn (L : E × E → ℝ) (U : Set (E × E)) (P : E × E → E × E) : Prop :=
  IsOpen U ∧ DifferentiableOn ℝ P U ∧ (∀ u ∈ U, P u ∈ omegaLKer L u) ∧
    ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
      ∀ u ∈ U, VectorField.lieBracket ℝ G P u ∈ vertSubspace E

theorem isOmegaLBarKerSectionOn_def (L : E × E → ℝ) (U : Set (E × E))
    (P : E × E → E × E) :
    IsOmegaLBarKerSectionOn L U P =
      (IsOpen U ∧ DifferentiableOn ℝ P U ∧ (∀ u ∈ U, P u ∈ omegaLKer L u) ∧
        ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
          ∀ u ∈ U, VectorField.lieBracket ℝ G P u ∈ vertSubspace E) := by
  rfl

@[simp, grind =]
theorem isOmegaLBarKerSectionOn_iff {L : E × E → ℝ} {U : Set (E × E)}
    {P : E × E → E × E} :
    IsOmegaLBarKerSectionOn L U P ↔
      IsOpen U ∧ DifferentiableOn ℝ P U ∧ (∀ u ∈ U, P u ∈ omegaLKer L u) ∧
        ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
          ∀ u ∈ U, VectorField.lieBracket ℝ G P u ∈ vertSubspace E :=
  Iff.rfl

/-- Every differentiable vertical-null section `G` on an open set `U` (`ContDiffOn ℝ 3 L U`) is a
section of `ker̄ Ω_L`. -/
theorem isOmegaLBarKerSectionOn_of_isVertNullSectionOn {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {G : E × E → E × E}
    (hG_diff : DifferentiableOn ℝ G U) (hG : IsVertNullSectionOn L U G) :
    IsOmegaLBarKerSectionOn L U G :=
  isOmegaLBarKerSectionOn_iff.mpr
    ⟨hU, hG_diff, fun u hu ↦ vertNullSubspace_le_omegaLKer
      ((hL.contDiffAt (hU.mem_nhds hu)).of_le (by norm_num)) (isVertNullSectionOn_iff.mp hG u hu),
    fun G' hG'_diff hG' u hu ↦ mem_vertSubspace_iff.mpr (mem_vertNullSubspace_iff.mp
      (lieBracket_mem_vertNullSubspace hU hL hG'_diff hG_diff
        (isVertNullSectionOn_iff.mp hG') (isVertNullSectionOn_iff.mp hG) u hu)).1⟩

/-- General energy-equation solution predicate `Sol`: `i_{X_E} Ω_L = dE` on `P_L^{[1]}`. -/
def IsEnergySolutionOn (L : E × E → ℝ) (U : Set (E × E)) (X_E : E × E → E × E) : Prop :=
  ∀ u ∈ firstOrderConstraintSet L U, constraintOneForm L X_E u = 0

theorem isEnergySolutionOn_def (L : E × E → ℝ) (U : Set (E × E)) (X_E : E × E → E × E) :
    IsEnergySolutionOn L U X_E =
      ∀ u ∈ firstOrderConstraintSet L U, constraintOneForm L X_E u = 0 := by
  rfl

@[simp, grind =]
theorem isEnergySolutionOn_iff {L : E × E → ℝ} {U : Set (E × E)} {X_E : E × E → E × E} :
    IsEnergySolutionOn L U X_E ↔
      ∀ u ∈ firstOrderConstraintSet L U, constraintOneForm L X_E u = 0 :=
  Iff.rfl

/-- Euler–Lagrange energy-equation solution predicate `Sol̄` on an open set `U`: differentiable
`X_EL ∈ Sol` such that `[G, X_EL](u) ∈ vertSubspace E` on `U` for all differentiable sections `G`
of `vertNullSubspace L`. -/
def IsEulerLagrangeEnergySolutionOn (L : E × E → ℝ) (U : Set (E × E))
    (X_EL : E × E → E × E) : Prop :=
  IsOpen U ∧ DifferentiableOn ℝ X_EL U ∧ IsEnergySolutionOn L U X_EL ∧
    ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
      ∀ u ∈ U, VectorField.lieBracket ℝ G X_EL u ∈ vertSubspace E

theorem isEulerLagrangeEnergySolutionOn_def (L : E × E → ℝ) (U : Set (E × E))
    (X_EL : E × E → E × E) :
    IsEulerLagrangeEnergySolutionOn L U X_EL =
      (IsOpen U ∧ DifferentiableOn ℝ X_EL U ∧ IsEnergySolutionOn L U X_EL ∧
        ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
          ∀ u ∈ U, VectorField.lieBracket ℝ G X_EL u ∈ vertSubspace E) := by
  rfl

@[simp, grind =]
theorem isEulerLagrangeEnergySolutionOn_iff {L : E × E → ℝ} {U : Set (E × E)}
    {X_EL : E × E → E × E} :
    IsEulerLagrangeEnergySolutionOn L U X_EL ↔
      IsOpen U ∧ DifferentiableOn ℝ X_EL U ∧ IsEnergySolutionOn L U X_EL ∧
        ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
          ∀ u ∈ U, VectorField.lieBracket ℝ G X_EL u ∈ vertSubspace E :=
  Iff.rfl

/-- Generalized Lie symmetry generator predicate `Sym` on an open set `U`: `β[X_E]` is
differentiable on `U`, `P ∈ ker̄ Ω_L`, and `L_P β[X_E] = d(i_P β[X_E])` on `P_L^{[1]}`. -/
def IsSymmetryGeneratorOn (L : E × E → ℝ) (U : Set (E × E))
    (X_E P : E × E → E × E) : Prop :=
  IsOpen U ∧ DifferentiableOn ℝ (constraintOneForm L X_E) U ∧
    IsOmegaLBarKerSectionOn L U P ∧
    ∀ u ∈ firstOrderConstraintSet L U,
      lieDerivOneForm P (constraintOneForm L X_E) u =
        extDeriv (zeroFormOfFun fun x ↦ constraintOneForm L X_E x ![P x]) u

theorem isSymmetryGeneratorOn_def (L : E × E → ℝ) (U : Set (E × E))
    (X_E P : E × E → E × E) :
    IsSymmetryGeneratorOn L U X_E P =
      (IsOpen U ∧ DifferentiableOn ℝ (constraintOneForm L X_E) U ∧
        IsOmegaLBarKerSectionOn L U P ∧
        ∀ u ∈ firstOrderConstraintSet L U,
          lieDerivOneForm P (constraintOneForm L X_E) u =
            extDeriv (zeroFormOfFun fun x ↦ constraintOneForm L X_E x ![P x]) u) := by
  rfl

@[simp, grind =]
theorem isSymmetryGeneratorOn_iff {L : E × E → ℝ} {U : Set (E × E)}
    {X_E P : E × E → E × E} :
    IsSymmetryGeneratorOn L U X_E P ↔
      IsOpen U ∧ DifferentiableOn ℝ (constraintOneForm L X_E) U ∧
        IsOmegaLBarKerSectionOn L U P ∧
        ∀ u ∈ firstOrderConstraintSet L U,
          lieDerivOneForm P (constraintOneForm L X_E) u =
            extDeriv (zeroFormOfFun fun x ↦ constraintOneForm L X_E x ![P x]) u :=
  Iff.rfl

/-- Cartan characterization of `IsSymmetryGeneratorOn`: for differentiable `P` and `β[X_E]` on an
open set `U`, `P ∈ Sym` iff `P ∈ ker̄ Ω_L` and `i_P dβ[X_E] = 0` on `P_L^{[1]}`. -/
theorem isSymmetryGeneratorOn_iff_extDeriv {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) {X_E P : E × E → E × E}
    (hP : DifferentiableOn ℝ P U)
    (hβ : DifferentiableOn ℝ (constraintOneForm L X_E) U) :
    IsSymmetryGeneratorOn L U X_E P ↔
      IsOmegaLBarKerSectionOn L U P ∧
        ∀ u ∈ firstOrderConstraintSet L U, ∀ Y : E × E,
          extDeriv (constraintOneForm L X_E) u ![P u, Y] = 0 := by
  rw [isSymmetryGeneratorOn_iff]
  refine ⟨fun ⟨_, _, hP_bar, h⟩ ↦ ⟨hP_bar, fun u hu Y ↦ ?_⟩,
    fun ⟨hP_bar, h⟩ ↦ ⟨hU, hβ, hP_bar, fun u hu ↦ ?_⟩⟩
  · have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu.1
    have hcartan :=
      lieDerivOneForm_eq_extDeriv_add (hP.differentiableAt hnhds) (hβ.differentiableAt hnhds) Y
    have hY := congr_arg (fun (η : (E × E) [⋀^Fin 1]→L[ℝ] ℝ) ↦ η ![Y]) (h u hu)
    linarith [hcartan]
  · have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu.1
    ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, lieDerivOneForm_eq_extDeriv_add (hP.differentiableAt hnhds)
      (hβ.differentiableAt hnhds) (v 0), h u hu (v 0), add_zero]

end DistributionsAndProjectability

end Papers.arxiv_2006_02614
