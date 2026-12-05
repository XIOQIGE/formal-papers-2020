module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Banholzer, Tim Keil, Luca Mechelli,
   Mario Ohlberger, Felix Schindler, Stefan Volkwein, "An adaptive projected Newton
   non-conforming dual approach for trust-region reduced basis approximation of PDE-constrained
   parameter optimization", arXiv:2012.11653v1, https://arxiv.org/abs/2012.11653. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11653.OptimalityConditions

import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Full Order Model, NCD-Corrected Reduced Order Model, and RB Enrichment Exactness

Formalization of Sections 2.1, 2.2, and 3.3 of Banholzer, Keil, Mechelli, Ohlberger, Schindler,
and Volkwein
(`arXiv:2012.11653v1`), covering Ritz–Galerkin full order model (FOM) discretization, Remark 2.1,
Assumption III (truth discretization accuracy), the non-conforming dual (NCD)-corrected reduced
order model on separate primal and dual reduced basis spaces, exact first- and second-order
sensitivities via auxiliary functions `z_{r,μ}` and `w_{r,μ}` (Propositions 2.2 and 2.4), and
exactness of the Lagrangian and Directional Taylor RB enrichment strategies, under standard Lean
axioms.

## Main declarations

- **Subspace restrictions**: `restrictLinearCLM`, `restrictLinear`, `restrictLinear_apply`,
  `hasFDerivAt_restrictLinear`, `restrictBilinCLM`, `restrictBilin`, `restrictBilin_apply`,
  `hasFDerivAt_restrictBilin`, `coercive_restrictBilin`, `isCoercive_restrictBilin`.
- **Full order model (Section 2.1, Remark 2.1, Assumption III)**: `fomPrimalSol`,
  `fomPrimalSol_state_eq`, `primalResidual_fomPrimalSol_apply`, `eq_fomPrimalSol_of_state_eq`,
  `fomDualSol`, `fomDualSol_adjoint_eq`, `dualResidual_fomDualSol_apply`,
  `eq_fomDualSol_of_adjoint_eq`, `fomPrimalSens`, `fomPrimalSens_eq`, `hasFDerivAt_fomPrimalSol`,
  `fomDualSens`, `fomDualSens_eq`, `hasFDerivAt_fomDualSol`, `fomReducedCost`,
  `fomReducedCost_eq_lagrangian`, `fomGradVec`, `fomHessianCLM`, `fomHessianMatrix`,
  `hasGradientAt_fomReducedCost`, `fom_first_order_optimality_conditions`,
  `hasFDerivAt_fomGradVec`, `fom_strictLocalMinOn_of_second_order`,
  `SatisfiesTruthDiscretization`, `satisfiesTruthDiscretization_iff`.
- **NCD-corrected RB ROM (Section 2.2, Propositions 2.2 & 2.4)**: `ncdPrimalSol`,
  `ncdPrimalSol_eq`, `ncdDualSol`, `ncdDualSol_eq`, `ncdReducedCost`,
  `ncdReducedCost_eq_fomReducedCost_of_le`, `ncdAuxZ`, `ncdAuxZ_eq`, `ncdAuxW`, `ncdAuxW_eq`,
  `ncdSensU`, `ncdSensU_eq`, `hasFDerivAt_ncdPrimalSol`, `ncdSensP`, `ncdSensP_eq`,
  `hasFDerivAt_ncdDualSol`, `ncdGradFDeriv`, `ncdGradVec`, `hasFDerivAt_ncdReducedCost`,
  `hasGradientAt_ncdReducedCost` (Proposition 2.2), `ncdSensZ`, `ncdSensZ_eq`,
  `hasFDerivAt_ncdAuxZ`, `ncdSensW`, `ncdSensW_eq`, `hasFDerivAt_ncdAuxW`,
  `ncdHessianCoordFDeriv`, `ncdHessianCLM`, `ncdHessianMatrix`, `hasFDerivAt_ncdGradVec`
  (Proposition 2.4).
- **RB enrichment exactness (Section 3.3)**: `ncdPrimalSol_eq_fomPrimalSol_of_mem`,
  `ncdDualSol_eq_fomDualSol_of_mem`, `ncdAuxZ_eq_zero_of_mem`, `ncdAuxW_eq_zero_of_mem`,
  `ncdReducedCost_eq_fomReducedCost_of_mem`, `ncdGradVec_eq_fomGradVec_of_mem`,
  `ncdSensU_eq_fomPrimalSens_of_mem`, `ncdSensP_eq_fomDualSens_of_mem`,
  `ncdSensZ_eq_zero_of_mem`, `ncdSensW_eq_zero_of_mem`,
  `ncdHessianCLM_apply_eq_fomHessianCLM_of_mem`.

## Source correspondence

Anchored to Sections 2.1, 2.2, and 3.3 of `paper_2.tex` (`arXiv:2012.11653v1`):

- Equations `(2.1)–(2.3)`, Remark 2.1, and Assumption III:
  `fomPrimalSol`, `fomDualSol`, `fomReducedCost`, `fomGradVec`, `fomHessianCLM`, `fomHessianMatrix`,
  `SatisfiesTruthDiscretization`.
- Equations `(2.4a)–(2.11)`, Remark 2.3, and Propositions 2.2 & 2.4: `ncdPrimalSol`, `ncdDualSol`,
  `ncdReducedCost`, `ncdAuxZ`, `ncdAuxW`, `ncdSensU`, `ncdSensP`, `hasGradientAt_ncdReducedCost`,
  `ncdSensZ`, `ncdSensW`, `hasFDerivAt_ncdGradVec`.
- Section 3.3 `(a)–(b)`:
  `ncdReducedCost_eq_fomReducedCost_of_mem`, `ncdGradVec_eq_fomGradVec_of_mem`,
  `ncdHessianCLM_apply_eq_fomHessianCLM_of_mem`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace Real

namespace Papers.arxiv_2012_11653

local notation:max "ParamSpace " P:max => EuclideanSpace ℝ (Fin P)
local notation:max "BilinForm " W:max => W →L[ℝ] W →L[ℝ] ℝ

/-! ### Subspace Restriction Operators -/

section SubspaceRestrictions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Continuous linear map restricting a continuous linear functional on `V` to a submodule `W`. -/
noncomputable def restrictLinearCLM (W : Submodule ℝ V) : StrongDual ℝ V →L[ℝ] StrongDual ℝ W :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp W.subtypeL, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun w ↦ f.le_opNorm w.1)

/-- Restriction of a continuous linear functional `f : StrongDual ℝ V` to `W`. -/
noncomputable def restrictLinear (W : Submodule ℝ V) (f : StrongDual ℝ V) : StrongDual ℝ W :=
  restrictLinearCLM W f

/-- Definitional unfolding of `restrictLinear`. -/
theorem restrictLinear_def (W : Submodule ℝ V) (f : StrongDual ℝ V) :
    restrictLinear W f = f.comp W.subtypeL := by rfl

/-- Pointwise evaluation of `restrictLinear`. -/
@[simp, grind =]
theorem restrictLinear_apply (W : Submodule ℝ V) (f : StrongDual ℝ V) (w : W) :
    restrictLinear W f w = f w.1 := by rfl

/-- Pointwise evaluation of `restrictLinearCLM`. -/
@[simp]
theorem restrictLinearCLM_apply (W : Submodule ℝ V) (f : StrongDual ℝ V) :
    restrictLinearCLM W f = restrictLinear W f := by rfl

/-- Fréchet derivative compatibility of `restrictLinear`. -/
theorem hasFDerivAt_restrictLinear {P : ℕ} (W : Submodule ℝ V)
    {f : ParamSpace P → StrongDual ℝ V} {df : ParamSpace P →L[ℝ] StrongDual ℝ V}
    {μ : ParamSpace P} (hf : HasFDerivAt f df μ) :
    HasFDerivAt (fun ν ↦ restrictLinear W (f ν)) ((restrictLinearCLM W).comp df) μ :=
  (restrictLinearCLM W).hasFDerivAt.comp μ hf

/-- Continuous linear map restricting a continuous bilinear form on `V` to `W₁ × W₂`. -/
noncomputable def restrictBilinCLM (W₁ W₂ : Submodule ℝ V) :
    BilinForm V →L[ℝ] (W₁ →L[ℝ] W₂ →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ (restrictLinearCLM W₂).comp (B.comp W₁.subtypeL)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun B ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun w₁ ↦ ?_
      exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg w₁))
        fun w₂ ↦ B.le_opNorm₂ w₁.1 w₂.1)

/-- Restriction of a continuous bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ` to `W₁ × W₂`. -/
noncomputable def restrictBilin (W₁ W₂ : Submodule ℝ V) (B : BilinForm V) :
    W₁ →L[ℝ] W₂ →L[ℝ] ℝ :=
  restrictBilinCLM W₁ W₂ B

/-- Definitional unfolding of `restrictBilin`. -/
theorem restrictBilin_def (W₁ W₂ : Submodule ℝ V) (B : BilinForm V) :
    restrictBilin W₁ W₂ B = (restrictLinearCLM W₂).comp (B.comp W₁.subtypeL) := by rfl

/-- Pointwise evaluation of `restrictBilin`. -/
@[simp, grind =]
theorem restrictBilin_apply (W₁ W₂ : Submodule ℝ V) (B : BilinForm V) (u : W₁) (v : W₂) :
    restrictBilin W₁ W₂ B u v = B u.1 v.1 := by rfl

/-- Pointwise evaluation of `restrictBilinCLM`. -/
@[simp]
theorem restrictBilinCLM_apply (W₁ W₂ : Submodule ℝ V) (B : BilinForm V) :
    restrictBilinCLM W₁ W₂ B = restrictBilin W₁ W₂ B := by rfl

/-- Fréchet derivative compatibility of `restrictBilin`. -/
theorem hasFDerivAt_restrictBilin {P : ℕ} (W₁ W₂ : Submodule ℝ V)
    {B : ParamSpace P → BilinForm V} {dB : ParamSpace P →L[ℝ] BilinForm V}
    {μ : ParamSpace P} (hB : HasFDerivAt B dB μ) :
    HasFDerivAt (fun ν ↦ restrictBilin W₁ W₂ (B ν)) ((restrictBilinCLM W₁ W₂).comp dB) μ :=
  (restrictBilinCLM W₁ W₂).hasFDerivAt.comp μ hB

/-- Quantitative coercivity preservation under restriction to any submodule `W`. -/
theorem coercive_restrictBilin {W : Submodule ℝ V} {B : BilinForm V} {γ : ℝ}
    (hB : ∀ v : V, γ * ‖v‖ * ‖v‖ ≤ B v v) (w : W) : γ * ‖w‖ * ‖w‖ ≤ restrictBilin W W B w w :=
  hB w.1

/-- Coercivity inheritance under restriction to any submodule `W`. -/
theorem isCoercive_restrictBilin {W : Submodule ℝ V} {B : BilinForm V} (hB : IsCoercive B) :
    IsCoercive (restrictBilin W W B) := by
  rcases hB with ⟨c, hc, hbound⟩; exact ⟨c, hc, coercive_restrictBilin hbound⟩

/-- Symmetry preservation under restriction to a submodule `W`. -/
theorem restrictBilin_symm {W : Submodule ℝ V} {B : BilinForm V} (hB : ∀ v w : V, B v w = B w v)
    (u v : W) : restrictBilin W W B u v = restrictBilin W W B v u :=
  hB u.1 v.1

private lemma hasFDerivAt_flipBilin {P : ℕ}
    {B : ParamSpace P → BilinForm V} {dB : ParamSpace P →L[ℝ] BilinForm V}
    {μ : ParamSpace P} (hB : HasFDerivAt B dB μ) :
    HasFDerivAt (fun ν ↦ (B ν).flip) (flipBilinCLM.comp dB) μ :=
  (flipBilinCLM.hasFDerivAt.comp μ hB).congr_of_eventuallyEq
    (Eventually.of_forall fun ν ↦ (flipBilinCLM_apply (B ν)).symm)

end SubspaceRestrictions

/-! ### Section 2.1: Full Order Model (FOM), Remark 2.1, and Assumption III -/

section FullOrderModel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : ℕ}
variable (Vh : Submodule ℝ V) [CompleteSpace Vh]

/-- Discrete primal solution `u_{h,μ} ∈ Vh` solving Equation (2.1). -/
noncomputable def fomPrimalSol (a : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) : Vh :=
  primalSol (fun ν ↦ restrictBilin Vh Vh (a ν)) (fun ν ↦ restrictLinear Vh (l ν)) μ

/-- Definitional unfolding of `fomPrimalSol`. -/
theorem fomPrimalSol_def (a : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) :
    fomPrimalSol Vh a l μ =
      primalSol (fun ν ↦ restrictBilin Vh Vh (a ν)) (fun ν ↦ restrictLinear Vh (l ν)) μ := by rfl

/-- Discrete primal state equation (2.1): `a_μ(u_{h,μ}, v_h) = l_μ(v_h)` for all `v_h : Vh`. -/
theorem fomPrimalSol_state_eq {a : ParamSpace P → BilinForm V}
    (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P}
    (h : IsCoercive (a μ)) (v : Vh) : a μ (fomPrimalSol Vh a l μ : V) v.1 = l μ v.1 :=
  primalSol_state_eq (a := fun ν ↦ restrictBilin Vh Vh (a ν))
    (fun ν ↦ restrictLinear Vh (l ν)) (isCoercive_restrictBilin h) v

/-- Vanishing of the primal residual on `Vh` at `fomPrimalSol`. -/
theorem primalResidual_fomPrimalSol_apply {a : ParamSpace P → BilinForm V}
    (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P} (h : IsCoercive (a μ)) (v : Vh) :
    primalResidual a l μ (fomPrimalSol Vh a l μ : V) v.1 = 0 := by
  rw [primalResidual_apply, fomPrimalSol_state_eq Vh l h v, sub_self]

/-- Uniqueness of the discrete primal solution in `Vh`. -/
theorem eq_fomPrimalSol_of_state_eq {a : ParamSpace P → BilinForm V}
    {l : ParamSpace P → StrongDual ℝ V} {μ : ParamSpace P} (h : IsCoercive (a μ))
    {u : Vh} (hu : ∀ v : Vh, a μ u.1 v.1 = l μ v.1) : u = fomPrimalSol Vh a l μ :=
  eq_primalSol_of_state_eq (a := fun ν ↦ restrictBilin Vh Vh (a ν)) (isCoercive_restrictBilin h) hu

/-- Discrete dual solution `p_{h,μ} ∈ Vh` solving Equation (2.2).
-/
noncomputable def fomDualSol (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) : Vh :=
  dualSol (fun ν ↦ restrictBilin Vh Vh (a ν)) (fun ν ↦ restrictLinear Vh (j ν))
    (fun ν ↦ restrictBilin Vh Vh (k ν)) (fun ν ↦ restrictLinear Vh (l ν)) μ

/-- Definitional unfolding of `fomDualSol`. -/
theorem fomDualSol_def (a : ParamSpace P → BilinForm V) (j : ParamSpace P → StrongDual ℝ V)
    (k : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) :
    fomDualSol Vh a j k l μ =
      dualSol (fun ν ↦ restrictBilin Vh Vh (a ν)) (fun ν ↦ restrictLinear Vh (j ν))
        (fun ν ↦ restrictBilin Vh Vh (k ν)) (fun ν ↦ restrictLinear Vh (l ν)) μ := by rfl

/-- Discrete dual equation (2.2): `a_μ(q_h, p_{h,μ}) = j_μ(q_h) + 2 k_μ(q_h, u_{h,μ})`. -/
theorem fomDualSol_adjoint_eq {a : ParamSpace P → BilinForm V}
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P} (h : IsCoercive (a μ)) (q : Vh) :
    a μ q.1 (fomDualSol Vh a j k l μ : V) =
      j μ q.1 + 2 * k μ q.1 (fomPrimalSol Vh a l μ : V) :=
  dualSol_adjoint_eq (a := fun ν ↦ restrictBilin Vh Vh (a ν)) (fun ν ↦ restrictLinear Vh (j ν))
    (fun ν ↦ restrictBilin Vh Vh (k ν)) (fun ν ↦ restrictLinear Vh (l ν))
    (isCoercive_restrictBilin h) q

/-- Vanishing of the dual residual on `Vh` at `(fomPrimalSol, fomDualSol)`. -/
theorem dualResidual_fomDualSol_apply {a : ParamSpace P → BilinForm V}
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P} (h : IsCoercive (a μ)) (q : Vh) :
    dualResidual a j k μ (fomPrimalSol Vh a l μ : V) (fomDualSol Vh a j k l μ : V) q.1 = 0 := by
  rw [dualResidual_apply, fomDualSol_adjoint_eq Vh j k l h q, sub_self]

/-- Uniqueness of the discrete dual solution in `Vh`. -/
theorem eq_fomDualSol_of_adjoint_eq {a k : ParamSpace P → BilinForm V}
    {j l : ParamSpace P → StrongDual ℝ V} {μ : ParamSpace P} (h : IsCoercive (a μ))
    {p : Vh} (hp : ∀ q : Vh, a μ q.1 p.1 = j μ q.1 + 2 * k μ q.1 (fomPrimalSol Vh a l μ : V)) :
    p = fomDualSol Vh a j k l μ :=
  eq_dualSol_of_adjoint_eq (a := fun ν ↦ restrictBilin Vh Vh (a ν)) (isCoercive_restrictBilin h) hp

/-- Discrete primal sensitivity `d u_{h,μ} : ℝ^P →L[ℝ] Vh`. -/
noncomputable def fomPrimalSens (a : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (da : ParamSpace P →L[ℝ] BilinForm V)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (μ : ParamSpace P) : ParamSpace P →L[ℝ] Vh :=
  primalSens (fun ν ↦ restrictBilin Vh Vh (a ν)) (fun ν ↦ restrictLinear Vh (l ν))
    ((restrictBilinCLM Vh Vh).comp da) ((restrictLinearCLM Vh).comp dl) μ

/-- Variational characterization of `fomPrimalSens`. -/
theorem fomPrimalSens_eq {a : ParamSpace P → BilinForm V} (l : ParamSpace P → StrongDual ℝ V)
    (da : ParamSpace P →L[ℝ] BilinForm V) (dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    {μ : ParamSpace P} (h : IsCoercive (a μ)) (ν : ParamSpace P) (v : Vh) :
    a μ (fomPrimalSens Vh a l da dl μ ν : V) v.1 =
      dl ν v.1 - da ν (fomPrimalSol Vh a l μ : V) v.1 :=
  primalSens_eq (a := fun η ↦ restrictBilin Vh Vh (a η)) (fun η ↦ restrictLinear Vh (l η))
    ((restrictBilinCLM Vh Vh).comp da) ((restrictLinearCLM Vh).comp dl)
    (isCoercive_restrictBilin h) ν v

/-- Uniqueness of `fomPrimalSens`. -/
theorem eq_fomPrimalSens_of_eq {a : ParamSpace P → BilinForm V}
    {l : ParamSpace P → StrongDual ℝ V} {da : ParamSpace P →L[ℝ] BilinForm V}
    {dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {μ ν : ParamSpace P} (h : IsCoercive (a μ)) {w : Vh}
    (hw : ∀ v : Vh, a μ w.1 v.1 = dl ν v.1 - da ν (fomPrimalSol Vh a l μ : V) v.1) :
    w = fomPrimalSens Vh a l da dl μ ν :=
  eq_primalSens_of_eq (a := fun η ↦ restrictBilin Vh Vh (a η)) (isCoercive_restrictBilin h) hw

/-- Fréchet differentiability of `fomPrimalSol Vh a l`. -/
theorem hasFDerivAt_fomPrimalSol {a : ParamSpace P → BilinForm V}
    {l : ParamSpace P → StrongDual ℝ V} {da : ParamSpace P →L[ℝ] BilinForm V}
    {dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {μ : ParamSpace P} (hCoerc : IsCoercive (a μ))
    (ha : HasFDerivAt a da μ) (hl : HasFDerivAt l dl μ) :
    HasFDerivAt (fomPrimalSol Vh a l) (fomPrimalSens Vh a l da dl μ) μ :=
  hasFDerivAt_primalSol (isCoercive_restrictBilin hCoerc)
    (hasFDerivAt_restrictBilin Vh Vh ha) (hasFDerivAt_restrictLinear Vh hl)

/-- Discrete dual sensitivity `d p_{h,μ} : ℝ^P →L[ℝ] Vh`. -/
noncomputable def fomDualSens (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (da dk : ParamSpace P →L[ℝ] BilinForm V)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (μ : ParamSpace P) : ParamSpace P →L[ℝ] Vh :=
  dualSens (fun ν ↦ restrictBilin Vh Vh (a ν)) (fun ν ↦ restrictLinear Vh (j ν))
    (fun ν ↦ restrictBilin Vh Vh (k ν)) (fun ν ↦ restrictLinear Vh (l ν))
    ((restrictBilinCLM Vh Vh).comp da) ((restrictBilinCLM Vh Vh).comp dk)
    ((restrictLinearCLM Vh).comp dj) ((restrictLinearCLM Vh).comp dl) μ

/-- Variational characterization of `fomDualSens`. -/
theorem fomDualSens_eq {a : ParamSpace P → BilinForm V}
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (da dk : ParamSpace P →L[ℝ] BilinForm V)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    {μ : ParamSpace P} (h : IsCoercive (a μ)) (ν : ParamSpace P) (q : Vh) :
    a μ q.1 (fomDualSens Vh a j k l da dk dj dl μ ν : V) =
      (dj ν q.1 + 2 * dk ν q.1 (fomPrimalSol Vh a l μ : V) -
          da ν q.1 (fomDualSol Vh a j k l μ : V)) +
        2 * k μ q.1 (fomPrimalSens Vh a l da dl μ ν : V) :=
  dualSens_eq (a := fun η ↦ restrictBilin Vh Vh (a η)) (fun η ↦ restrictLinear Vh (j η))
    (fun η ↦ restrictBilin Vh Vh (k η)) (fun η ↦ restrictLinear Vh (l η))
    ((restrictBilinCLM Vh Vh).comp da) ((restrictBilinCLM Vh Vh).comp dk)
    ((restrictLinearCLM Vh).comp dj) ((restrictLinearCLM Vh).comp dl)
    (isCoercive_restrictBilin h) ν q

/-- Uniqueness of `fomDualSens`. -/
theorem eq_fomDualSens_of_eq {a k : ParamSpace P → BilinForm V}
    {j l : ParamSpace P → StrongDual ℝ V} {da dk : ParamSpace P →L[ℝ] BilinForm V}
    {dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {μ ν : ParamSpace P} (h : IsCoercive (a μ))
    {w : Vh} (hw : ∀ q : Vh, a μ q.1 w.1 =
      (dj ν q.1 + 2 * dk ν q.1 (fomPrimalSol Vh a l μ : V) -
          da ν q.1 (fomDualSol Vh a j k l μ : V)) +
        2 * k μ q.1 (fomPrimalSens Vh a l da dl μ ν : V)) :
    w = fomDualSens Vh a j k l da dk dj dl μ ν :=
  eq_dualSens_of_eq (a := fun η ↦ restrictBilin Vh Vh (a η)) (isCoercive_restrictBilin h) hw

/-- Fréchet differentiability of `fomDualSol Vh a j k l`. -/
theorem hasFDerivAt_fomDualSol {a k : ParamSpace P → BilinForm V}
    {j l : ParamSpace P → StrongDual ℝ V} {da dk : ParamSpace P →L[ℝ] BilinForm V}
    {dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {μ : ParamSpace P} (hCoerc : IsCoercive (a μ))
    (ha : HasFDerivAt a da μ) (hj : HasFDerivAt j dj μ)
    (hk : HasFDerivAt k dk μ) (hl : HasFDerivAt l dl μ) :
    HasFDerivAt (fomDualSol Vh a j k l) (fomDualSens Vh a j k l da dk dj dl μ) μ :=
  hasFDerivAt_dualSol (isCoercive_restrictBilin hCoerc)
    (hasFDerivAt_restrictBilin Vh Vh ha) (hasFDerivAt_restrictLinear Vh hj)
    (hasFDerivAt_restrictBilin Vh Vh hk) (hasFDerivAt_restrictLinear Vh hl)

/-- Discrete reduced functional `Ĵ_h(μ) := J(u_{h,μ}, μ)` (Equation 2.3). -/
noncomputable def fomReducedCost (Θ : ParamSpace P → ℝ) (j : ParamSpace P → StrongDual ℝ V)
    (k a : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) : ℝ :=
  reducedCost Θ (fun ν ↦ restrictLinear Vh (j ν)) (fun ν ↦ restrictBilin Vh Vh (k ν))
    (fun ν ↦ restrictBilin Vh Vh (a ν)) (fun ν ↦ restrictLinear Vh (l ν)) μ

/-- Definitional unfolding of `fomReducedCost`. -/
theorem fomReducedCost_def (Θ : ParamSpace P → ℝ) (j : ParamSpace P → StrongDual ℝ V)
    (k a : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V) :
    fomReducedCost Vh Θ j k a l =
      reducedCost Θ (fun ν ↦ restrictLinear Vh (j ν)) (fun ν ↦ restrictBilin Vh Vh (k ν))
        (fun ν ↦ restrictBilin Vh Vh (a ν)) (fun ν ↦ restrictLinear Vh (l ν)) := by rfl

/-- Pointwise evaluation of `fomReducedCost`. -/
@[simp, grind =]
theorem fomReducedCost_apply (Θ : ParamSpace P → ℝ) (j : ParamSpace P → StrongDual ℝ V)
    (k a : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) :
    fomReducedCost Vh Θ j k a l μ = quadCost Θ j k (fomPrimalSol Vh a l μ : V) μ := by
  simp [fomReducedCost, reducedCost_apply, quadCost_apply, fomPrimalSol]

/-- Equation (2.3) Lagrangian identity: `Ĵ_h(μ) = L(u_{h,μ}, μ, p_h)` for all `p_h : Vh`. -/
theorem fomReducedCost_eq_lagrangian (Θ : ParamSpace P → ℝ) (j : ParamSpace P → StrongDual ℝ V)
    (k : ParamSpace P → BilinForm V) {a : ParamSpace P → BilinForm V}
    (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P} (h : IsCoercive (a μ)) (p : Vh) :
    fomReducedCost Vh Θ j k a l μ = lagrangian Θ j k a l (fomPrimalSol Vh a l μ : V) μ p.1 := by
  rw [fomReducedCost_apply, lagrangian_apply, fomPrimalSol_state_eq Vh l h p, sub_self, add_zero]

/-- FOM reduced gradient vector `∇_μ Ĵ_h(μ)` (Remark 2.1). -/
noncomputable def fomGradVec (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (dΘ : StrongDual ℝ (ParamSpace P))
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (dk da : ParamSpace P →L[ℝ] BilinForm V)
    (μ : ParamSpace P) : ParamSpace P :=
  reducedGradVec (fomPrimalSol Vh a l μ : V) (fomDualSol Vh a j k l μ : V) dΘ dj dl dk da

/-- Agreement of `fomGradVec` with `reducedGradVec` on the restricted forms on `Vh`. -/
theorem fomGradVec_eq_restricted (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (dΘ : StrongDual ℝ (ParamSpace P))
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (dk da : ParamSpace P →L[ℝ] BilinForm V)
    (μ : ParamSpace P) :
    fomGradVec Vh a j k l dΘ dj dl dk da μ =
      reducedGradVec (fomPrimalSol Vh a l μ) (fomDualSol Vh a j k l μ) dΘ
        ((restrictLinearCLM Vh).comp dj) ((restrictLinearCLM Vh).comp dl)
        ((restrictBilinCLM Vh Vh).comp dk) ((restrictBilinCLM Vh Vh).comp da) := by
  ext i; simp [fomGradVec, reducedGradVec_apply]

/-- FOM reduced Hessian operator `Ĥ_{h,μ}` (Remark 2.1). -/
noncomputable def fomHessianCLM (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    (dk da : ParamSpace P →L[ℝ] BilinForm V) (d2Θ : ParamSpace P →L[ℝ] StrongDual ℝ (ParamSpace P))
    (d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ V)
    (d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm V) (μ : ParamSpace P) :
    ParamSpace P →L[ℝ] ParamSpace P :=
  reducedHessianCLM (fomPrimalSol Vh a l μ : V) (fomDualSol Vh a j k l μ : V)
    (Vh.subtypeL.comp (fomPrimalSens Vh a l da dl μ))
    (Vh.subtypeL.comp (fomDualSens Vh a j k l da dk dj dl μ)) dj dl dk da d2Θ d2j d2l d2k d2a

/-- FOM reduced Hessian matrix `Ĥ_{h,μ} ∈ ℝ^{P × P}` (Remark 2.1, line 501). -/
noncomputable def fomHessianMatrix (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    (dk da : ParamSpace P →L[ℝ] BilinForm V) (d2Θ : ParamSpace P →L[ℝ] StrongDual ℝ (ParamSpace P))
    (d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ V)
    (d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm V) (μ : ParamSpace P) :
    Matrix (Fin P) (Fin P) ℝ :=
  reducedHessianMatrix (fomPrimalSol Vh a l μ : V) (fomDualSol Vh a j k l μ : V)
    (Vh.subtypeL.comp (fomPrimalSens Vh a l da dl μ))
    (Vh.subtypeL.comp (fomDualSens Vh a j k l da dk dj dl μ)) dj dl dk da d2Θ d2j d2l d2k d2a

/-- Remark 2.1 (Proposition 1.5 for FOM): gradient of `fomReducedCost` equals `fomGradVec`. -/
theorem hasGradientAt_fomReducedCost {Θ : ParamSpace P → ℝ} {j l : ParamSpace P → StrongDual ℝ V}
    {k a : ParamSpace P → BilinForm V} {dΘ : StrongDual ℝ (ParamSpace P)}
    {dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {dk da : ParamSpace P →L[ℝ] BilinForm V}
    {μ : ParamSpace P} (hCoerc : IsCoercive (a μ)) (hk_symm : ∀ v w : V, k μ v w = k μ w v)
    (hΘ : HasFDerivAt Θ dΘ μ) (hj : HasFDerivAt j dj μ) (hk : HasFDerivAt k dk μ)
    (ha : HasFDerivAt a da μ) (hl : HasFDerivAt l dl μ) :
    HasGradientAt (fomReducedCost Vh Θ j k a l) (fomGradVec Vh a j k l dΘ dj dl dk da μ) μ := by
  rw [fomReducedCost_def, fomGradVec_eq_restricted]
  exact hasGradientAt_reducedCost (isCoercive_restrictBilin hCoerc)
    (restrictBilin_symm hk_symm) hΘ (hasFDerivAt_restrictLinear Vh hj)
    (hasFDerivAt_restrictBilin Vh Vh hk) (hasFDerivAt_restrictBilin Vh Vh ha)
    (hasFDerivAt_restrictLinear Vh hl)

/-- Remark 2.1 (Proposition 1.3 for FOM): first-order necessary optimality conditions on `Vh`. -/
theorem fom_first_order_optimality_conditions {μa μb : ParamSpace P} {Θ : ParamSpace P → ℝ}
    {j l : ParamSpace P → StrongDual ℝ V} {k a : ParamSpace P → BilinForm V}
    {dΘ : StrongDual ℝ (ParamSpace P)} {dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V}
    {dk da : ParamSpace P →L[ℝ] BilinForm V} {uBar : Vh} {μBar : ParamSpace P}
    (hFeas : μBar ∈ trBox μa μb ∧ ∀ v : Vh, a μBar uBar.1 v.1 = l μBar v.1)
    (hLocMin : IsLocalMinOn (fun pair : Vh × ParamSpace P ↦ quadCost Θ j k pair.1.1 pair.2)
      {pair | pair.2 ∈ trBox μa μb ∧ ∀ v : Vh, a pair.2 pair.1.1 v.1 = l pair.2 v.1} (uBar, μBar))
    (hCoerc : IsCoercive (a μBar)) (hk_symm : ∀ v w : V, k μBar v w = k μBar w v)
    (hΘ : HasFDerivAt Θ dΘ μBar) (hj : HasFDerivAt j dj μBar) (hk : HasFDerivAt k dk μBar)
    (ha : HasFDerivAt a da μBar) (hl : HasFDerivAt l dl μBar) :
    (∀ v : Vh, primalResidual a l μBar uBar.1 v.1 = 0) ∧
      (∃! pBar : Vh, ∀ v : Vh, partialUCost j k uBar.1 μBar v.1 - a μBar v.1 pBar.1 = 0) ∧
      ∀ ν ∈ trBox μa μb, 0 ≤ ⟪fomGradVec Vh a j k l dΘ dj dl dk da μBar, ν - μBar⟫_ℝ := by
  have hFunEq : (fun pair : Vh × ParamSpace P ↦ quadCost Θ j k pair.1.1 pair.2) =
      fun pair ↦ quadCost Θ (fun ν ↦ restrictLinear Vh (j ν))
        (fun ν ↦ restrictBilin Vh Vh (k ν)) pair.1 pair.2 := by ext ⟨v, ν⟩; simp [quadCost_apply]
  rw [hFunEq] at hLocMin
  have hRes := first_order_optimality_conditions
    (a := fun ν ↦ restrictBilin Vh Vh (a ν)) (l := fun ν ↦ restrictLinear Vh (l ν))
    (j := fun ν ↦ restrictLinear Vh (j ν)) (k := fun ν ↦ restrictBilin Vh Vh (k ν))
    hFeas hLocMin (isCoercive_restrictBilin hCoerc) (restrictBilin_symm hk_symm)
    hΘ (hasFDerivAt_restrictLinear Vh hj) (hasFDerivAt_restrictBilin Vh Vh hk)
    (hasFDerivAt_restrictBilin Vh Vh ha) (hasFDerivAt_restrictLinear Vh hl)
  have huBar : uBar = fomPrimalSol Vh a l μBar := eq_fomPrimalSol_of_state_eq Vh hCoerc hFeas.2
  refine ⟨fun v ↦ by simpa [primalResidual_apply] using hRes.1 v, ?_, fun ν hν ↦ ?_⟩
  · obtain ⟨pBar, hp, huniq⟩ := hRes.2.1
    refine ⟨pBar, fun v ↦ by simpa [partialUCost_apply] using hp v, fun p hp' ↦ huniq p fun v ↦ ?_⟩
    simpa [partialUCost_apply] using hp' v
  · rw [fomGradVec_eq_restricted, ← huBar]; exact hRes.2.2 ν hν

/-- Remark 2.1 (Proposition 1.7 for FOM): Fréchet derivative of `fomGradVec` equals
`fomHessianCLM`. -/
theorem hasFDerivAt_fomGradVec {j l : ParamSpace P → StrongDual ℝ V}
    {k a : ParamSpace P → BilinForm V} {dΘ : ParamSpace P → StrongDual ℝ (ParamSpace P)}
    {dj dl : ParamSpace P → ParamSpace P →L[ℝ] StrongDual ℝ V}
    {dk da : ParamSpace P → ParamSpace P →L[ℝ] BilinForm V}
    {d2Θ : ParamSpace P →L[ℝ] StrongDual ℝ (ParamSpace P)}
    {d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ V}
    {d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm V} {μ : ParamSpace P}
    (hCoerc : IsCoercive (a μ)) (hk_symm : ∀ ν v w, k ν v w = k ν w v)
    (hj : HasFDerivAt j (dj μ) μ) (hk : HasFDerivAt k (dk μ) μ)
    (ha : HasFDerivAt a (da μ) μ) (hl : HasFDerivAt l (dl μ) μ)
    (hdΘ : HasFDerivAt dΘ d2Θ μ) (hdj : HasFDerivAt dj d2j μ)
    (hdk : HasFDerivAt dk d2k μ) (hda : HasFDerivAt da d2a μ) (hdl : HasFDerivAt dl d2l μ) :
    HasFDerivAt (fun ν ↦ fomGradVec Vh a j k l (dΘ ν) (dj ν) (dl ν) (dk ν) (da ν) ν)
      (fomHessianCLM Vh a j k l (dj μ) (dl μ) (dk μ) (da μ) d2Θ d2j d2l d2k d2a μ) μ := by
  let Llin := ContinuousLinearMap.compL ℝ (ParamSpace P)
    (StrongDual ℝ V) (StrongDual ℝ Vh) (restrictLinearCLM Vh)
  let Lbil := ContinuousLinearMap.compL ℝ (ParamSpace P)
    (BilinForm V) (BilinForm Vh) (restrictBilinCLM Vh Vh)
  have hMain := hasFDerivAt_reducedGradVec
    (a := fun ν ↦ restrictBilin Vh Vh (a ν)) (l := fun ν ↦ restrictLinear Vh (l ν))
    (j := fun ν ↦ restrictLinear Vh (j ν)) (k := fun ν ↦ restrictBilin Vh Vh (k ν)) (dΘ := dΘ)
    (dj := fun ν ↦ (restrictLinearCLM Vh).comp (dj ν))
    (dl := fun ν ↦ (restrictLinearCLM Vh).comp (dl ν))
    (dk := fun ν ↦ (restrictBilinCLM Vh Vh).comp (dk ν))
    (da := fun ν ↦ (restrictBilinCLM Vh Vh).comp (da ν))
    (d2Θ := d2Θ) (d2j := Llin.comp d2j) (d2l := Llin.comp d2l)
    (d2k := Lbil.comp d2k) (d2a := Lbil.comp d2a)
    (isCoercive_restrictBilin hCoerc) (fun ν v w ↦ hk_symm ν v.1 w.1)
    (hasFDerivAt_restrictLinear Vh hj) (hasFDerivAt_restrictBilin Vh Vh hk)
    (hasFDerivAt_restrictBilin Vh Vh ha) (hasFDerivAt_restrictLinear Vh hl)
    hdΘ (Llin.hasFDerivAt.comp μ hdj) (Lbil.hasFDerivAt.comp μ hdk)
    (Lbil.hasFDerivAt.comp μ hda) (Llin.hasFDerivAt.comp μ hdl)
  refine (hMain.congr_of_eventuallyEq (Eventually.of_forall fun ν ↦
    fomGradVec_eq_restricted Vh a j k l (dΘ ν) (dj ν) (dl ν) (dk ν) (da ν) ν)).congr_fderiv ?_
  ext ν i
  simp [fomHessianCLM, Llin, Lbil, reducedHessianCLM_apply, fomPrimalSol, fomDualSol,
    fomPrimalSens, fomDualSens]

/-- Remark 2.1 (Proposition 1.8 for FOM): second-order sufficient optimality condition for
`fomReducedCost` on `trBox μa μb`. -/
theorem fom_strictLocalMinOn_of_second_order {μa μb μBar : ParamSpace P} {Θ : ParamSpace P → ℝ}
    {j l : ParamSpace P → StrongDual ℝ V} {k a : ParamSpace P → BilinForm V}
    {gradFh : ParamSpace P → ParamSpace P} {Hh : ParamSpace P →L[ℝ] ParamSpace P}
    (hBar : μBar ∈ trBox μa μb)
    (hGrad : ∀ᶠ z in 𝓝 μBar, HasGradientAt (fomReducedCost Vh Θ j k a l) (gradFh z) z)
    (hHess : HasFDerivAt gradFh Hh μBar)
    (hFOC : ∀ μ ∈ trBox μa μb, 0 ≤ ⟪gradFh μBar, μ - μBar⟫_ℝ)
    (hPos : ∀ ν ∈ criticalCone μa μb (gradFh μBar) μBar, ν ≠ 0 → 0 < ⟪ν, Hh ν⟫_ℝ) :
    Optimization.IsStrictLocalMinOn (fomReducedCost Vh Θ j k a l) (trBox μa μb) μBar :=
  strictLocalMinOn_of_second_order hBar hGrad hHess hFOC hPos

/-- Assumption III (`\label{asmpt:truth}`, `paper_2.tex:504–509`): quantitative truth
discretization accuracy of the FOM subspace `Vh` relative to the continuous space `V` on `S`. -/
def SatisfiesTruthDiscretization [CompleteSpace V] (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (da dk : ParamSpace P → ParamSpace P →L[ℝ] BilinForm V)
    (dj dl : ParamSpace P → ParamSpace P →L[ℝ] StrongDual ℝ V)
    (S : Set (ParamSpace P)) (εu εp εdu εdp : ℝ) : Prop :=
  ∀ μ ∈ S,
    ‖primalSol a l μ - (fomPrimalSol Vh a l μ : V)‖ ≤ εu ∧
    ‖dualSol a j k l μ - (fomDualSol Vh a j k l μ : V)‖ ≤ εp ∧
    (∀ i : Fin P, ‖primalSens a l (da μ) (dl μ) μ (EuclideanSpace.single i 1) -
      (fomPrimalSens Vh a l (da μ) (dl μ) μ (EuclideanSpace.single i 1) : V)‖ ≤ εdu) ∧
    (∀ i : Fin P, ‖dualSens a j k l (da μ) (dk μ) (dj μ) (dl μ) μ (EuclideanSpace.single i 1) -
      (fomDualSens Vh a j k l (da μ) (dk μ) (dj μ) (dl μ) μ (EuclideanSpace.single i 1) : V)‖ ≤ εdp)

/-- Characterization of `SatisfiesTruthDiscretization`. -/
@[simp, grind =]
theorem satisfiesTruthDiscretization_iff [CompleteSpace V] {a k : ParamSpace P → BilinForm V}
    {j l : ParamSpace P → StrongDual ℝ V} {da dk : ParamSpace P → ParamSpace P →L[ℝ] BilinForm V}
    {dj dl : ParamSpace P → ParamSpace P →L[ℝ] StrongDual ℝ V}
    {S : Set (ParamSpace P)} {εu εp εdu εdp : ℝ} :
    SatisfiesTruthDiscretization Vh a j k l da dk dj dl S εu εp εdu εdp ↔
      ∀ μ ∈ S,
        ‖primalSol a l μ - (fomPrimalSol Vh a l μ : V)‖ ≤ εu ∧
        ‖dualSol a j k l μ - (fomDualSol Vh a j k l μ : V)‖ ≤ εp ∧
        (∀ i : Fin P, ‖primalSens a l (da μ) (dl μ) μ (EuclideanSpace.single i 1) -
          (fomPrimalSens Vh a l (da μ) (dl μ) μ (EuclideanSpace.single i 1) : V)‖ ≤ εdu) ∧
        (∀ i : Fin P,
          ‖dualSens a j k l (da μ) (dk μ) (dj μ) (dl μ) μ (EuclideanSpace.single i 1) -
            (fomDualSens Vh a j k l (da μ) (dk μ) (dj μ) (dl μ) μ (EuclideanSpace.single i 1) : V)‖
              ≤ εdp) := by rfl

end FullOrderModel

/-! ### Section 2.2: NCD-Corrected Reduced Order Model, Propositions 2.2 and 2.4 -/

section NCDReducedOrderModel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : ℕ}

section NCDPrimal

variable (Vpr : Submodule ℝ V) [CompleteSpace Vpr]

/-- RB approximate primal solution `u_{r,μ} ∈ Vpr` solving Equation (2.4a). -/
noncomputable def ncdPrimalSol (a : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) : Vpr :=
  primalSol (fun ν ↦ restrictBilin Vpr Vpr (a ν)) (fun ν ↦ restrictLinear Vpr (l ν)) μ

/-- Definitional unfolding of `ncdPrimalSol`. -/
theorem ncdPrimalSol_def (a : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) :
    ncdPrimalSol Vpr a l μ =
      primalSol (fun ν ↦ restrictBilin Vpr Vpr (a ν)) (fun ν ↦ restrictLinear Vpr (l ν)) μ := by rfl

/-- RB primal equation (2.4a): `a_μ(u_{r,μ}, v_r) = l_μ(v_r)` for all `v_r : Vpr`. -/
theorem ncdPrimalSol_eq {a : ParamSpace P → BilinForm V} (l : ParamSpace P → StrongDual ℝ V)
    {μ : ParamSpace P} (h : IsCoercive (a μ)) (v : Vpr) :
    a μ (ncdPrimalSol Vpr a l μ : V) v.1 = l μ v.1 :=
  primalSol_state_eq (a := fun ν ↦ restrictBilin Vpr Vpr (a ν))
    (fun ν ↦ restrictLinear Vpr (l ν)) (isCoercive_restrictBilin h) v

/-- Uniqueness of the RB primal solution in `Vpr`. -/
theorem eq_ncdPrimalSol_of_eq {a : ParamSpace P → BilinForm V}
    {l : ParamSpace P → StrongDual ℝ V} {μ : ParamSpace P} (h : IsCoercive (a μ))
    {u : Vpr} (hu : ∀ v : Vpr, a μ u.1 v.1 = l μ v.1) : u = ncdPrimalSol Vpr a l μ :=
  eq_primalSol_of_state_eq (a := fun ν ↦ restrictBilin Vpr Vpr (a ν))
    (isCoercive_restrictBilin h) hu

/-- Reduced primal sensitivity `d u_{r,μ} : ℝ^P →L[ℝ] Vpr` solving Equation (2.8). -/
noncomputable def ncdSensU (a : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V)
    (da : ParamSpace P →L[ℝ] BilinForm V) (dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    (μ : ParamSpace P) : ParamSpace P →L[ℝ] Vpr :=
  primalSens (fun ν ↦ restrictBilin Vpr Vpr (a ν)) (fun ν ↦ restrictLinear Vpr (l ν))
    ((restrictBilinCLM Vpr Vpr).comp da) ((restrictLinearCLM Vpr).comp dl) μ

/-- Variational characterization (2.8) of `ncdSensU`. -/
theorem ncdSensU_eq {a : ParamSpace P → BilinForm V} (l : ParamSpace P → StrongDual ℝ V)
    (da : ParamSpace P →L[ℝ] BilinForm V) (dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    {μ : ParamSpace P} (h : IsCoercive (a μ)) (ν : ParamSpace P) (v : Vpr) :
    a μ (ncdSensU Vpr a l da dl μ ν : V) v.1 =
      dl ν v.1 - da ν (ncdPrimalSol Vpr a l μ : V) v.1 :=
  primalSens_eq (a := fun η ↦ restrictBilin Vpr Vpr (a η)) (fun η ↦ restrictLinear Vpr (l η))
    ((restrictBilinCLM Vpr Vpr).comp da) ((restrictLinearCLM Vpr).comp dl)
    (isCoercive_restrictBilin h) ν v

/-- Uniqueness of `ncdSensU`. -/
theorem eq_ncdSensU_of_eq {a : ParamSpace P → BilinForm V} {l : ParamSpace P → StrongDual ℝ V}
    {da : ParamSpace P →L[ℝ] BilinForm V} {dl : ParamSpace P →L[ℝ] StrongDual ℝ V}
    {μ ν : ParamSpace P} (h : IsCoercive (a μ)) {w : Vpr}
    (hw : ∀ v : Vpr, a μ w.1 v.1 = dl ν v.1 - da ν (ncdPrimalSol Vpr a l μ : V) v.1) :
    w = ncdSensU Vpr a l da dl μ ν :=
  eq_primalSens_of_eq (a := fun η ↦ restrictBilin Vpr Vpr (a η)) (isCoercive_restrictBilin h) hw

/-- Fréchet differentiability of `ncdPrimalSol Vpr a l`. -/
theorem hasFDerivAt_ncdPrimalSol {a : ParamSpace P → BilinForm V}
    {l : ParamSpace P → StrongDual ℝ V} {da : ParamSpace P →L[ℝ] BilinForm V}
    {dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {μ : ParamSpace P} (hCoerc : IsCoercive (a μ))
    (ha : HasFDerivAt a da μ) (hl : HasFDerivAt l dl μ) :
    HasFDerivAt (ncdPrimalSol Vpr a l) (ncdSensU Vpr a l da dl μ) μ :=
  hasFDerivAt_primalSol (isCoercive_restrictBilin hCoerc)
    (hasFDerivAt_restrictBilin Vpr Vpr ha) (hasFDerivAt_restrictLinear Vpr hl)

end NCDPrimal

section NCDPrimalDual

variable (Vpr Vdu : Submodule ℝ V) [CompleteSpace Vpr] [CompleteSpace Vdu]

/-- RB approximate dual solution `p_{r,μ} ∈ Vdu` solving Equation (2.4b) on a possibly
non-conforming dual space `Vdu`. -/
noncomputable def ncdDualSol (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) : Vdu :=
  primalSol (fun ν ↦ (restrictBilin Vdu Vdu (a ν)).flip)
    (fun ν ↦ restrictLinear Vdu (j ν + (2 : ℝ) • (k ν).flip (ncdPrimalSol Vpr a l ν : V))) μ

/-- Definitional unfolding of `ncdDualSol`. -/
theorem ncdDualSol_def (a : ParamSpace P → BilinForm V) (j : ParamSpace P → StrongDual ℝ V)
    (k : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) :
    ncdDualSol Vpr Vdu a j k l μ =
      primalSol (fun ν ↦ (restrictBilin Vdu Vdu (a ν)).flip)
        (fun ν ↦ restrictLinear Vdu (j ν + (2 : ℝ) • (k ν).flip (ncdPrimalSol Vpr a l ν : V)))
        μ := by rfl

/-- RB dual equation (2.4b): `a_μ(q_r, p_{r,μ}) = j_μ(q_r) + 2 k_μ(q_r, u_{r,μ})`. -/
theorem ncdDualSol_eq {a : ParamSpace P → BilinForm V} (j : ParamSpace P → StrongDual ℝ V)
    (k : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P}
    (h : IsCoercive (a μ)) (q : Vdu) :
    a μ q.1 (ncdDualSol Vpr Vdu a j k l μ : V) =
      j μ q.1 + 2 * k μ q.1 (ncdPrimalSol Vpr a l μ : V) := by
  have h1 := primalSol_state_eq (a := fun ν ↦ (restrictBilin Vdu Vdu (a ν)).flip)
    (fun ν ↦ restrictLinear Vdu (j ν + (2 : ℝ) • (k ν).flip (ncdPrimalSol Vpr a l ν : V)))
    (isCoercive_flip (isCoercive_restrictBilin h)) q
  simpa only [ncdDualSol_def, ContinuousLinearMap.flip_apply, restrictBilin_apply,
    restrictLinear_apply, add_apply, smul_apply, smul_eq_mul] using h1

/-- Uniqueness of the RB dual solution in `Vdu`. -/
theorem eq_ncdDualSol_of_eq {a k : ParamSpace P → BilinForm V}
    {j l : ParamSpace P → StrongDual ℝ V} {μ : ParamSpace P} (h : IsCoercive (a μ))
    {p : Vdu} (hp : ∀ q : Vdu, a μ q.1 p.1 = j μ q.1 + 2 * k μ q.1 (ncdPrimalSol Vpr a l μ : V)) :
    p = ncdDualSol Vpr Vdu a j k l μ := by
  rw [ncdDualSol_def]
  refine eq_primalSol_of_state_eq (a := fun ν ↦ (restrictBilin Vdu Vdu (a ν)).flip)
    (isCoercive_flip (isCoercive_restrictBilin h)) fun q ↦ ?_
  simpa only [ContinuousLinearMap.flip_apply, restrictBilin_apply, restrictLinear_apply,
    add_apply, smul_apply, smul_eq_mul] using hp q

/-- NCD-corrected RB reduced functional `J̃_r(μ) := L(u_{r,μ}, μ, p_{r,μ})` (Equation 2.5). -/
noncomputable def ncdReducedCost (Θ : ParamSpace P → ℝ) (j : ParamSpace P → StrongDual ℝ V)
    (k a : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) : ℝ :=
  lagrangian Θ j k a l (ncdPrimalSol Vpr a l μ : V) μ (ncdDualSol Vpr Vdu a j k l μ : V)

/-- Definitional unfolding of `ncdReducedCost`. -/
theorem ncdReducedCost_def (Θ : ParamSpace P → ℝ) (j : ParamSpace P → StrongDual ℝ V)
    (k a : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V) :
    ncdReducedCost Vpr Vdu Θ j k a l = fun μ ↦
      lagrangian Θ j k a l (ncdPrimalSol Vpr a l μ : V) μ (ncdDualSol Vpr Vdu a j k l μ : V) := by
  rfl

/-- Pointwise evaluation of `ncdReducedCost`: `J(u_{r,μ}, μ) + r_μ^pr(u_{r,μ})[p_{r,μ}]`. -/
@[simp, grind =]
theorem ncdReducedCost_apply (Θ : ParamSpace P → ℝ) (j : ParamSpace P → StrongDual ℝ V)
    (k a : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) :
    ncdReducedCost Vpr Vdu Θ j k a l μ =
      quadCost Θ j k (ncdPrimalSol Vpr a l μ : V) μ +
        primalResidual a l μ (ncdPrimalSol Vpr a l μ : V) (ncdDualSol Vpr Vdu a j k l μ : V) := by
  rw [ncdReducedCost, lagrangian_def]

/-- Galerkin coincidence (`paper_2.tex:542–543`): whenever `Vdu ≤ Vpr`, the NCD correction term
vanishes and `ncdReducedCost` equals the standard Galerkin reduced functional on `Vpr`. -/
theorem ncdReducedCost_eq_fomReducedCost_of_le (hle : Vdu ≤ Vpr)
    (Θ : ParamSpace P → ℝ) (j : ParamSpace P → StrongDual ℝ V)
    (k : ParamSpace P → BilinForm V) {a : ParamSpace P → BilinForm V}
    (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P} (h : IsCoercive (a μ)) :
    ncdReducedCost Vpr Vdu Θ j k a l μ = fomReducedCost Vpr Θ j k a l μ := by
  rw [ncdReducedCost_apply, fomReducedCost_apply, primalResidual_apply]
  have heq := ncdPrimalSol_eq Vpr l h ⟨ncdDualSol Vpr Vdu a j k l μ,
    hle (ncdDualSol Vpr Vdu a j k l μ).2⟩
  rw [heq, sub_self, add_zero]; rfl

/-- Auxiliary dual-space lift `z_{r,μ} ∈ Vdu` solving Equation (2.6). -/
noncomputable def ncdAuxZ (a : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) : Vdu :=
  primalSol (fun ν ↦ restrictBilin Vdu Vdu (a ν))
    (fun ν ↦ -restrictLinear Vdu (primalResidual a l ν (ncdPrimalSol Vpr a l ν : V))) μ

/-- Variational characterization (2.6) of `ncdAuxZ`. -/
theorem ncdAuxZ_eq {a : ParamSpace P → BilinForm V} (l : ParamSpace P → StrongDual ℝ V)
    {μ : ParamSpace P} (h : IsCoercive (a μ)) (q : Vdu) :
    a μ (ncdAuxZ Vpr Vdu a l μ : V) q.1 =
      -primalResidual a l μ (ncdPrimalSol Vpr a l μ : V) q.1 := by
  have h1 := primalSol_state_eq (a := fun ν ↦ restrictBilin Vdu Vdu (a ν))
    (fun ν ↦ -restrictLinear Vdu (primalResidual a l ν (ncdPrimalSol Vpr a l ν : V)))
    (isCoercive_restrictBilin h) q
  simpa only [ncdAuxZ, restrictBilin_apply, neg_apply, restrictLinear_apply] using h1

/-- Uniqueness of `ncdAuxZ` in `Vdu`. -/
theorem eq_ncdAuxZ_of_eq {a : ParamSpace P → BilinForm V} {l : ParamSpace P → StrongDual ℝ V}
    {μ : ParamSpace P} (h : IsCoercive (a μ)) {z : Vdu}
    (hz : ∀ q : Vdu, a μ z.1 q.1 =
      -primalResidual a l μ (ncdPrimalSol Vpr a l μ : V) q.1) : z = ncdAuxZ Vpr Vdu a l μ := by
  unfold ncdAuxZ
  refine eq_primalSol_of_state_eq (a := fun ν ↦ restrictBilin Vdu Vdu (a ν))
    (isCoercive_restrictBilin h) fun q ↦ ?_
  simpa only [restrictBilin_apply, neg_apply, restrictLinear_apply] using hz q

/-- Auxiliary primal-space lift `w_{r,μ} ∈ Vpr` solving Equation (2.7). -/
noncomputable def ncdAuxW (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (μ : ParamSpace P) : Vpr :=
  primalSol (fun ν ↦ (restrictBilin Vpr Vpr (a ν)).flip)
    (fun ν ↦ restrictLinear Vpr
      (dualResidual a j k ν (ncdPrimalSol Vpr a l ν : V) (ncdDualSol Vpr Vdu a j k l ν : V) -
        (2 : ℝ) • k ν (ncdAuxZ Vpr Vdu a l ν : V))) μ

/-- Variational characterization (2.7) of `ncdAuxW`. -/
theorem ncdAuxW_eq {a : ParamSpace P → BilinForm V} (j : ParamSpace P → StrongDual ℝ V)
    (k : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V)
    {μ : ParamSpace P} (h : IsCoercive (a μ)) (v : Vpr) :
    a μ v.1 (ncdAuxW Vpr Vdu a j k l μ : V) =
      dualResidual a j k μ (ncdPrimalSol Vpr a l μ : V) (ncdDualSol Vpr Vdu a j k l μ : V) v.1 -
        2 * k μ (ncdAuxZ Vpr Vdu a l μ : V) v.1 := by
  have h1 := primalSol_state_eq (a := fun ν ↦ (restrictBilin Vpr Vpr (a ν)).flip)
    (fun ν ↦ restrictLinear Vpr
      (dualResidual a j k ν (ncdPrimalSol Vpr a l ν : V) (ncdDualSol Vpr Vdu a j k l ν : V) -
        (2 : ℝ) • k ν (ncdAuxZ Vpr Vdu a l ν : V)))
    (isCoercive_flip (isCoercive_restrictBilin h)) v
  simpa only [ncdAuxW, ContinuousLinearMap.flip_apply, restrictBilin_apply,
    restrictLinear_apply, sub_apply, smul_apply, smul_eq_mul] using h1

/-- Uniqueness of `ncdAuxW` in `Vpr`. -/
theorem eq_ncdAuxW_of_eq {a k : ParamSpace P → BilinForm V}
    {j l : ParamSpace P → StrongDual ℝ V} {μ : ParamSpace P} (h : IsCoercive (a μ)) {w : Vpr}
    (hw : ∀ v : Vpr, a μ v.1 w.1 =
      dualResidual a j k μ (ncdPrimalSol Vpr a l μ : V) (ncdDualSol Vpr Vdu a j k l μ : V) v.1 -
        2 * k μ (ncdAuxZ Vpr Vdu a l μ : V) v.1) : w = ncdAuxW Vpr Vdu a j k l μ := by
  unfold ncdAuxW
  refine eq_primalSol_of_state_eq (a := fun ν ↦ (restrictBilin Vpr Vpr (a ν)).flip)
    (isCoercive_flip (isCoercive_restrictBilin h)) fun v ↦ ?_
  simpa only [ContinuousLinearMap.flip_apply, restrictBilin_apply, restrictLinear_apply,
    sub_apply, smul_apply, smul_eq_mul] using hw v

/-- Reduced dual sensitivity `d p_{r,μ} : ℝ^P →L[ℝ] Vdu` solving Equation (2.9). -/
noncomputable def ncdSensP (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (da dk : ParamSpace P →L[ℝ] BilinForm V)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (μ : ParamSpace P) : ParamSpace P →L[ℝ] Vdu :=
  primalSens (fun ν ↦ (restrictBilin Vdu Vdu (a ν)).flip)
    (fun ν ↦ restrictLinear Vdu (j ν + (2 : ℝ) • (k ν).flip (ncdPrimalSol Vpr a l ν : V)))
    (flipBilinCLM.comp ((restrictBilinCLM Vdu Vdu).comp da))
    ((restrictLinearCLM Vdu).comp
      (dj + (2 : ℝ) • ((flipBilinCLM.comp dk).flip (ncdPrimalSol Vpr a l μ : V) +
        (k μ).flip.comp (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ))))) μ

/-- Variational characterization (2.9) of `ncdSensP`. -/
theorem ncdSensP_eq {a : ParamSpace P → BilinForm V}
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (da dk : ParamSpace P →L[ℝ] BilinForm V)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    {μ : ParamSpace P} (h : IsCoercive (a μ)) (ν : ParamSpace P) (q : Vdu) :
    a μ q.1 (ncdSensP Vpr Vdu a j k l da dk dj dl μ ν : V) =
      (dj ν q.1 + 2 * dk ν q.1 (ncdPrimalSol Vpr a l μ : V) -
          da ν q.1 (ncdDualSol Vpr Vdu a j k l μ : V)) +
        2 * k μ q.1 (ncdSensU Vpr a l da dl μ ν : V) := by
  have h1 := primalSens_eq (a := fun η ↦ (restrictBilin Vdu Vdu (a η)).flip)
    (fun η ↦ restrictLinear Vdu (j η + (2 : ℝ) • (k η).flip (ncdPrimalSol Vpr a l η : V)))
    (flipBilinCLM.comp ((restrictBilinCLM Vdu Vdu).comp da))
    ((restrictLinearCLM Vdu).comp
      (dj + (2 : ℝ) • ((flipBilinCLM.comp dk).flip (ncdPrimalSol Vpr a l μ : V) +
        (k μ).flip.comp (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ)))))
    (isCoercive_flip (isCoercive_restrictBilin h)) ν q
  simp only [ContinuousLinearMap.flip_apply, restrictBilin_apply, ContinuousLinearMap.comp_apply,
    restrictLinearCLM_apply, restrictLinear_apply, restrictBilinCLM_apply, flipBilinCLM_apply,
    add_apply, smul_apply, smul_eq_mul, Submodule.coe_subtypeL, Submodule.coe_subtype] at h1
  change a μ q.1 (ncdSensP Vpr Vdu a j k l da dk dj dl μ ν : V) =
    (dj ν q.1 + 2 * (dk ν q.1 (ncdPrimalSol Vpr a l μ : V) +
      k μ q.1 (ncdSensU Vpr a l da dl μ ν : V))) -
      da ν q.1 (ncdDualSol Vpr Vdu a j k l μ : V) at h1
  linarith

/-- Uniqueness of `ncdSensP`. -/
theorem eq_ncdSensP_of_eq {a k : ParamSpace P → BilinForm V}
    {j l : ParamSpace P → StrongDual ℝ V} {da dk : ParamSpace P →L[ℝ] BilinForm V}
    {dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {μ ν : ParamSpace P} (h : IsCoercive (a μ))
    {w : Vdu} (hw : ∀ q : Vdu, a μ q.1 w.1 =
      (dj ν q.1 + 2 * dk ν q.1 (ncdPrimalSol Vpr a l μ : V) -
          da ν q.1 (ncdDualSol Vpr Vdu a j k l μ : V)) +
        2 * k μ q.1 (ncdSensU Vpr a l da dl μ ν : V)) :
    w = ncdSensP Vpr Vdu a j k l da dk dj dl μ ν := by
  unfold ncdSensP
  refine eq_primalSens_of_eq (a := fun η ↦ (restrictBilin Vdu Vdu (a η)).flip)
    (isCoercive_flip (isCoercive_restrictBilin h)) fun q ↦ ?_
  simp only [ContinuousLinearMap.flip_apply, restrictBilin_apply, ContinuousLinearMap.comp_apply,
    restrictLinearCLM_apply, restrictLinear_apply, restrictBilinCLM_apply, flipBilinCLM_apply,
    add_apply, smul_apply, smul_eq_mul, Submodule.coe_subtypeL, Submodule.coe_subtype]
  change a μ q.1 w.1 = (dj ν q.1 + 2 * (dk ν q.1 (ncdPrimalSol Vpr a l μ : V) +
      k μ q.1 (ncdSensU Vpr a l da dl μ ν : V))) -
    da ν q.1 (ncdDualSol Vpr Vdu a j k l μ : V)
  linarith [hw q]

/-- Fréchet differentiability of `ncdDualSol Vpr Vdu a j k l`. -/
theorem hasFDerivAt_ncdDualSol {a k : ParamSpace P → BilinForm V}
    {j l : ParamSpace P → StrongDual ℝ V} {da dk : ParamSpace P →L[ℝ] BilinForm V}
    {dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {μ : ParamSpace P} (hCoerc : IsCoercive (a μ))
    (ha : HasFDerivAt a da μ) (hj : HasFDerivAt j dj μ)
    (hk : HasFDerivAt k dk μ) (hl : HasFDerivAt l dl μ) :
    HasFDerivAt (ncdDualSol Vpr Vdu a j k l) (ncdSensP Vpr Vdu a j k l da dk dj dl μ) μ := by
  have hu := Vpr.subtypeL.hasFDerivAt.comp μ (hasFDerivAt_ncdPrimalSol Vpr hCoerc ha hl)
  have hku : HasFDerivAt (fun ν ↦ (k ν).flip (ncdPrimalSol Vpr a l ν : V))
      ((flipBilinCLM.comp dk).flip (ncdPrimalSol Vpr a l μ : V) +
        (k μ).flip.comp (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ))) μ :=
    ((hasFDerivAt_flipBilin hk).clm_apply hu).congr_fderiv (add_comm _ _)
  exact hasFDerivAt_primalSol (isCoercive_flip (isCoercive_restrictBilin hCoerc))
    (hasFDerivAt_flipBilin (hasFDerivAt_restrictBilin Vdu Vdu ha))
    (hasFDerivAt_restrictLinear Vdu (hj.add (hku.const_smul (2 : ℝ))))

/-- Auxiliary sensitivity `d z_{r,μ} : ℝ^P →L[ℝ] Vdu` solving Equation (2.10). -/
noncomputable def ncdSensZ (a : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V)
    (da : ParamSpace P →L[ℝ] BilinForm V) (dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    (μ : ParamSpace P) : ParamSpace P →L[ℝ] Vdu :=
  primalSens (fun ν ↦ restrictBilin Vdu Vdu (a ν))
    (fun ν ↦ -restrictLinear Vdu (primalResidual a l ν (ncdPrimalSol Vpr a l ν : V)))
    ((restrictBilinCLM Vdu Vdu).comp da)
    ((restrictLinearCLM Vdu).comp
      (da.flip (ncdPrimalSol Vpr a l μ : V) +
        (a μ).comp (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ)) - dl)) μ

/-- Variational characterization (2.10) of `ncdSensZ`. -/
theorem ncdSensZ_eq {a : ParamSpace P → BilinForm V} (l : ParamSpace P → StrongDual ℝ V)
    (da : ParamSpace P →L[ℝ] BilinForm V) (dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    {μ : ParamSpace P} (h : IsCoercive (a μ)) (ν : ParamSpace P) (q : Vdu) :
    a μ (ncdSensZ Vpr Vdu a l da dl μ ν : V) q.1 =
      -(dl ν q.1 - da ν (ncdPrimalSol Vpr a l μ : V) q.1 +
          da ν (ncdAuxZ Vpr Vdu a l μ : V) q.1) +
        a μ (ncdSensU Vpr a l da dl μ ν : V) q.1 := by
  have h1 := primalSens_eq (a := fun η ↦ restrictBilin Vdu Vdu (a η))
    (fun η ↦ -restrictLinear Vdu (primalResidual a l η (ncdPrimalSol Vpr a l η : V)))
    ((restrictBilinCLM Vdu Vdu).comp da)
    ((restrictLinearCLM Vdu).comp
      (da.flip (ncdPrimalSol Vpr a l μ : V) +
        (a μ).comp (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ)) - dl))
    (isCoercive_restrictBilin h) ν q
  change a μ (ncdSensZ Vpr Vdu a l da dl μ ν : V) q.1 =
    ((da ν (ncdPrimalSol Vpr a l μ : V) q.1 + a μ (ncdSensU Vpr a l da dl μ ν : V) q.1) -
      dl ν q.1) - da ν (ncdAuxZ Vpr Vdu a l μ : V) q.1 at h1
  linarith

/-- Uniqueness of `ncdSensZ`. -/
theorem eq_ncdSensZ_of_eq {a : ParamSpace P → BilinForm V} {l : ParamSpace P → StrongDual ℝ V}
    {da : ParamSpace P →L[ℝ] BilinForm V} {dl : ParamSpace P →L[ℝ] StrongDual ℝ V}
    {μ ν : ParamSpace P} (h : IsCoercive (a μ)) {w : Vdu}
    (hw : ∀ q : Vdu, a μ w.1 q.1 =
      -(dl ν q.1 - da ν (ncdPrimalSol Vpr a l μ : V) q.1 +
          da ν (ncdAuxZ Vpr Vdu a l μ : V) q.1) +
        a μ (ncdSensU Vpr a l da dl μ ν : V) q.1) :
    w = ncdSensZ Vpr Vdu a l da dl μ ν := by
  unfold ncdSensZ
  refine eq_primalSens_of_eq (a := fun η ↦ restrictBilin Vdu Vdu (a η))
    (isCoercive_restrictBilin h) fun q ↦ ?_
  change a μ w.1 q.1 =
    ((da ν (ncdPrimalSol Vpr a l μ : V) q.1 + a μ (ncdSensU Vpr a l da dl μ ν : V) q.1) -
      dl ν q.1) - da ν (ncdAuxZ Vpr Vdu a l μ : V) q.1
  linarith [hw q]

/-- Fréchet differentiability of `ncdAuxZ Vpr Vdu a l`. -/
theorem hasFDerivAt_ncdAuxZ {a : ParamSpace P → BilinForm V} {l : ParamSpace P → StrongDual ℝ V}
    {da : ParamSpace P →L[ℝ] BilinForm V} {dl : ParamSpace P →L[ℝ] StrongDual ℝ V}
    {μ : ParamSpace P} (hCoerc : IsCoercive (a μ)) (ha : HasFDerivAt a da μ)
    (hl : HasFDerivAt l dl μ) :
    HasFDerivAt (ncdAuxZ Vpr Vdu a l) (ncdSensZ Vpr Vdu a l da dl μ) μ := by
  have hu := Vpr.subtypeL.hasFDerivAt.comp μ (hasFDerivAt_ncdPrimalSol Vpr hCoerc ha hl)
  have hau := (ha.clm_apply hu).congr_fderiv (add_comm _ _)
  have hrhs : HasFDerivAt
      (fun ν ↦ -restrictLinear Vdu (primalResidual a l ν (ncdPrimalSol Vpr a l ν : V)))
      ((restrictLinearCLM Vdu).comp
        (da.flip (ncdPrimalSol Vpr a l μ : V) +
          (a μ).comp (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ)) - dl)) μ :=
    (hasFDerivAt_restrictLinear Vdu (hau.sub hl)).congr_of_eventuallyEq
      (Eventually.of_forall fun ν ↦ by ext q; simp [primalResidual_apply, neg_sub])
  exact hasFDerivAt_primalSol (isCoercive_restrictBilin hCoerc)
    (hasFDerivAt_restrictBilin Vdu Vdu ha) hrhs

/-- Auxiliary sensitivity `d w_{r,μ} : ℝ^P →L[ℝ] Vpr` solving Equation (2.11). -/
noncomputable def ncdSensW (a : ParamSpace P → BilinForm V)
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (da dk : ParamSpace P →L[ℝ] BilinForm V)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (μ : ParamSpace P) : ParamSpace P →L[ℝ] Vpr :=
  let u₀ : V := ncdPrimalSol Vpr a l μ; let p₀ : V := ncdDualSol Vpr Vdu a j k l μ
  let z₀ : V := ncdAuxZ Vpr Vdu a l μ
  let du := Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ)
  let dp := Vdu.subtypeL.comp (ncdSensP Vpr Vdu a j k l da dk dj dl μ)
  let dz := Vdu.subtypeL.comp (ncdSensZ Vpr Vdu a l da dl μ)
  primalSens (fun ν ↦ (restrictBilin Vpr Vpr (a ν)).flip)
    (fun ν ↦ restrictLinear Vpr
      (dualResidual a j k ν (ncdPrimalSol Vpr a l ν : V) (ncdDualSol Vpr Vdu a j k l ν : V) -
        (2 : ℝ) • k ν (ncdAuxZ Vpr Vdu a l ν : V)))
    (flipBilinCLM.comp ((restrictBilinCLM Vpr Vpr).comp da))
    ((restrictLinearCLM Vpr).comp
      (dj + (2 : ℝ) • ((flipBilinCLM.comp dk).flip u₀ + (k μ).flip.comp du) -
        ((flipBilinCLM.comp da).flip p₀ + (a μ).flip.comp dp) -
        (2 : ℝ) • (dk.flip z₀ + (k μ).flip.comp dz))) μ

/-- Variational characterization (2.11) of `ncdSensW`. -/
theorem ncdSensW_eq {a : ParamSpace P → BilinForm V}
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (da dk : ParamSpace P →L[ℝ] BilinForm V)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    {μ : ParamSpace P} (h : IsCoercive (a μ)) (ν : ParamSpace P) (v : Vpr) :
    a μ v.1 (ncdSensW Vpr Vdu a j k l da dk dj dl μ ν : V) =
      (dj ν v.1 + 2 * dk ν v.1 (ncdPrimalSol Vpr a l μ : V) -
          da ν v.1 (ncdDualSol Vpr Vdu a j k l μ : V) -
          2 * dk ν (ncdAuxZ Vpr Vdu a l μ : V) v.1 -
          da ν v.1 (ncdAuxW Vpr Vdu a j k l μ : V)) +
        2 * k μ v.1 ((ncdSensU Vpr a l da dl μ ν : V) - (ncdSensZ Vpr Vdu a l da dl μ ν : V)) -
        a μ v.1 (ncdSensP Vpr Vdu a j k l da dk dj dl μ ν : V) := by
  let u₀ : V := ncdPrimalSol Vpr a l μ; let p₀ : V := ncdDualSol Vpr Vdu a j k l μ
  let z₀ : V := ncdAuxZ Vpr Vdu a l μ; let w₀ : V := ncdAuxW Vpr Vdu a j k l μ
  let du := Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ)
  let dp := Vdu.subtypeL.comp (ncdSensP Vpr Vdu a j k l da dk dj dl μ)
  let dz := Vdu.subtypeL.comp (ncdSensZ Vpr Vdu a l da dl μ)
  have h1 := primalSens_eq (a := fun η ↦ (restrictBilin Vpr Vpr (a η)).flip)
    (fun η ↦ restrictLinear Vpr
      (dualResidual a j k η (ncdPrimalSol Vpr a l η : V) (ncdDualSol Vpr Vdu a j k l η : V) -
        (2 : ℝ) • k η (ncdAuxZ Vpr Vdu a l η : V)))
    (flipBilinCLM.comp ((restrictBilinCLM Vpr Vpr).comp da))
    ((restrictLinearCLM Vpr).comp
      (dj + (2 : ℝ) • ((flipBilinCLM.comp dk).flip u₀ + (k μ).flip.comp du) -
        ((flipBilinCLM.comp da).flip p₀ + (a μ).flip.comp dp) -
        (2 : ℝ) • (dk.flip z₀ + (k μ).flip.comp dz)))
    (isCoercive_flip (isCoercive_restrictBilin h)) ν v
  simp only [ContinuousLinearMap.flip_apply, restrictBilin_apply, ContinuousLinearMap.comp_apply,
    restrictLinearCLM_apply, restrictLinear_apply, restrictBilinCLM_apply, flipBilinCLM_apply,
    add_apply, sub_apply, smul_apply, smul_eq_mul] at h1
  change a μ v.1 (ncdSensW Vpr Vdu a j k l da dk dj dl μ ν : V) =
    (((dj ν v.1 + 2 * (dk ν v.1 u₀ + k μ v.1 (du ν))) - (da ν v.1 p₀ + a μ v.1 (dp ν))) -
      2 * (dk ν z₀ v.1 + k μ v.1 (dz ν))) - da ν v.1 w₀ at h1
  have hsub := map_sub (k μ v.1) (du ν) (dz ν)
  dsimp only [u₀, p₀, z₀, w₀, du, dp, dz, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype] at h1 hsub ⊢
  linarith

/-- Uniqueness of `ncdSensW`. -/
theorem eq_ncdSensW_of_eq {a k : ParamSpace P → BilinForm V}
    {j l : ParamSpace P → StrongDual ℝ V} {da dk : ParamSpace P →L[ℝ] BilinForm V}
    {dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {μ ν : ParamSpace P} (h : IsCoercive (a μ))
    {w : Vpr} (hw : ∀ v : Vpr, a μ v.1 w.1 =
      (dj ν v.1 + 2 * dk ν v.1 (ncdPrimalSol Vpr a l μ : V) -
          da ν v.1 (ncdDualSol Vpr Vdu a j k l μ : V) -
          2 * dk ν (ncdAuxZ Vpr Vdu a l μ : V) v.1 -
          da ν v.1 (ncdAuxW Vpr Vdu a j k l μ : V)) +
        2 * k μ v.1 ((ncdSensU Vpr a l da dl μ ν : V) - (ncdSensZ Vpr Vdu a l da dl μ ν : V)) -
        a μ v.1 (ncdSensP Vpr Vdu a j k l da dk dj dl μ ν : V)) :
    w = ncdSensW Vpr Vdu a j k l da dk dj dl μ ν := by
  unfold ncdSensW
  refine eq_primalSens_of_eq (a := fun η ↦ (restrictBilin Vpr Vpr (a η)).flip)
    (isCoercive_flip (isCoercive_restrictBilin h)) fun v ↦ ?_
  simp only [ContinuousLinearMap.flip_apply, restrictBilin_apply, ContinuousLinearMap.comp_apply,
    restrictLinearCLM_apply, restrictLinear_apply, restrictBilinCLM_apply, flipBilinCLM_apply,
    add_apply, sub_apply, smul_apply, smul_eq_mul, Submodule.coe_subtypeL, Submodule.coe_subtype]
  change a μ v.1 w.1 =
    (((dj ν v.1 + 2 * (dk ν v.1 (ncdPrimalSol Vpr a l μ : V) +
        k μ v.1 (ncdSensU Vpr a l da dl μ ν : V))) -
      (da ν v.1 (ncdDualSol Vpr Vdu a j k l μ : V) +
        a μ v.1 (ncdSensP Vpr Vdu a j k l da dk dj dl μ ν : V))) -
      2 * (dk ν (ncdAuxZ Vpr Vdu a l μ : V) v.1 +
        k μ v.1 (ncdSensZ Vpr Vdu a l da dl μ ν : V))) -
    da ν v.1 (ncdAuxW Vpr Vdu a j k l μ : V)
  have hsub := map_sub (k μ v.1) (ncdSensU Vpr a l da dl μ ν : V)
    (ncdSensZ Vpr Vdu a l da dl μ ν : V)
  linarith [hw v]

/-- Fréchet differentiability of `ncdAuxW Vpr Vdu a j k l`. -/
theorem hasFDerivAt_ncdAuxW {a k : ParamSpace P → BilinForm V}
    {j l : ParamSpace P → StrongDual ℝ V} {da dk : ParamSpace P →L[ℝ] BilinForm V}
    {dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {μ : ParamSpace P} (hCoerc : IsCoercive (a μ))
    (hk_symm : ∀ v w : V, k μ v w = k μ w v) (ha : HasFDerivAt a da μ)
    (hj : HasFDerivAt j dj μ) (hk : HasFDerivAt k dk μ) (hl : HasFDerivAt l dl μ) :
    HasFDerivAt (ncdAuxW Vpr Vdu a j k l) (ncdSensW Vpr Vdu a j k l da dk dj dl μ) μ := by
  let u₀ : V := ncdPrimalSol Vpr a l μ; let p₀ : V := ncdDualSol Vpr Vdu a j k l μ
  let z₀ : V := ncdAuxZ Vpr Vdu a l μ
  let du := Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ)
  let dp := Vdu.subtypeL.comp (ncdSensP Vpr Vdu a j k l da dk dj dl μ)
  let dz := Vdu.subtypeL.comp (ncdSensZ Vpr Vdu a l da dl μ)
  have hu := Vpr.subtypeL.hasFDerivAt.comp μ (hasFDerivAt_ncdPrimalSol Vpr hCoerc ha hl)
  have hp := Vdu.subtypeL.hasFDerivAt.comp μ (hasFDerivAt_ncdDualSol Vpr Vdu hCoerc ha hj hk hl)
  have hz := Vdu.subtypeL.hasFDerivAt.comp μ (hasFDerivAt_ncdAuxZ Vpr Vdu hCoerc ha hl)
  have hku := ((hasFDerivAt_flipBilin hk).clm_apply hu).congr_fderiv (add_comm _ _)
  have hap := ((hasFDerivAt_flipBilin ha).clm_apply hp).congr_fderiv (add_comm _ _)
  have hkz : HasFDerivAt (fun ν ↦ k ν (ncdAuxZ Vpr Vdu a l ν : V))
      (dk.flip z₀ + (k μ).flip.comp dz) μ :=
    (hk.clm_apply hz).congr_fderiv (by
      ext ν v; change k μ (dz ν) v + dk ν z₀ v = dk ν z₀ v + k μ v (dz ν)
      rw [hk_symm (dz ν) v, add_comm])
  have h1 : HasFDerivAt
      (fun ν ↦ dualResidual a j k ν (ncdPrimalSol Vpr a l ν : V)
        (ncdDualSol Vpr Vdu a j k l ν : V) - (2 : ℝ) • k ν (ncdAuxZ Vpr Vdu a l ν : V))
      (dj + (2 : ℝ) • ((flipBilinCLM.comp dk).flip u₀ + (k μ).flip.comp du) -
        ((flipBilinCLM.comp da).flip p₀ + (a μ).flip.comp dp) -
        (2 : ℝ) • (dk.flip z₀ + (k μ).flip.comp dz)) μ :=
    (((hj.add (hku.const_smul (2 : ℝ))).sub hap).sub (hkz.const_smul (2 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun ν ↦ by simp [dualResidual_def])
  exact hasFDerivAt_primalSol (isCoercive_flip (isCoercive_restrictBilin hCoerc))
    (hasFDerivAt_flipBilin (hasFDerivAt_restrictBilin Vpr Vpr ha))
    (hasFDerivAt_restrictLinear Vpr h1)

end NCDPrimalDual

/-- Linear functional form of the derivative of `ncdReducedCost` (Proposition 2.2). -/
noncomputable def ncdGradFDeriv (u p z w : V) (dΘ : StrongDual ℝ (ParamSpace P))
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (dk da : ParamSpace P →L[ℝ] BilinForm V) :
    StrongDual ℝ (ParamSpace P) :=
  reducedGradFDeriv u (p + w) dΘ dj dl dk da -
    ((ContinuousLinearMap.apply ℝ ℝ z).comp dj +
      (2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ u).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) z).comp dk)) -
      (ContinuousLinearMap.apply ℝ ℝ p).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) z).comp da))

/-- Evaluation of `ncdGradFDeriv` on a direction `ν`. -/
@[simp, grind =]
theorem ncdGradFDeriv_apply (u p z w : V) (dΘ : StrongDual ℝ (ParamSpace P))
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (dk da : ParamSpace P →L[ℝ] BilinForm V)
    (ν : ParamSpace P) :
    ncdGradFDeriv u p z w dΘ dj dl dk da ν =
      (dΘ ν + dj ν u + dk ν u u + dl ν (p + w) - da ν u (p + w)) -
        (dj ν z + 2 * dk ν z u - da ν z p) := by
  simp [ncdGradFDeriv, reducedGradFDeriv_apply]

/-- Riesz gradient vector `∇_μ J̃_r(μ)` of `ncdReducedCost` (Proposition 2.2). -/
noncomputable def ncdGradVec (u p z w : V) (dΘ : StrongDual ℝ (ParamSpace P))
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (dk da : ParamSpace P →L[ℝ] BilinForm V) :
    ParamSpace P :=
  (InnerProductSpace.toDual ℝ (ParamSpace P)).symm (ncdGradFDeriv u p z w dΘ dj dl dk da)

/-- Coordinate evaluation of `ncdGradVec` along `e_i = EuclideanSpace.single i 1`. -/
@[simp]
theorem ncdGradVec_apply (u p z w : V) (dΘ : StrongDual ℝ (ParamSpace P))
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (dk da : ParamSpace P →L[ℝ] BilinForm V)
    (i : Fin P) :
    (ncdGradVec u p z w dΘ dj dl dk da) i =
      let ei := EuclideanSpace.single i (1 : ℝ)
      (dΘ ei + dj ei u + dk ei u u + dl ei (p + w) - da ei u (p + w)) -
        (dj ei z + 2 * dk ei z u - da ei z p) := by
  have h1 : (ncdGradVec u p z w dΘ dj dl dk da) i =
      ⟪ncdGradVec u p z w dΘ dj dl dk da, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [h1, ncdGradVec, InnerProductSpace.toDual_symm_apply, ncdGradFDeriv_apply]

/-- When `z = 0` and `w = 0`, `ncdGradVec` reduces to `reducedGradVec`. -/
@[simp]
theorem ncdGradVec_zero_aux (u p : V) (dΘ : StrongDual ℝ (ParamSpace P))
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (dk da : ParamSpace P →L[ℝ] BilinForm V) :
    ncdGradVec u p 0 0 dΘ dj dl dk da = reducedGradVec u p dΘ dj dl dk da := by
  ext i; simp [ncdGradVec_apply, reducedGradVec_apply]

/-- Fréchet derivative of `ncdReducedCost` via auxiliary functions `z_{r,μ}` and `w_{r,μ}`
(Proposition 2.2 core). -/
theorem hasFDerivAt_ncdReducedCost (Vpr Vdu : Submodule ℝ V) [CompleteSpace Vpr] [CompleteSpace Vdu]
    {Θ : ParamSpace P → ℝ} {j l : ParamSpace P → StrongDual ℝ V} {k a : ParamSpace P → BilinForm V}
    {dΘ : StrongDual ℝ (ParamSpace P)} {dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V}
    {dk da : ParamSpace P →L[ℝ] BilinForm V} {μ : ParamSpace P} (hCoerc : IsCoercive (a μ))
    (hk_symm : ∀ v w : V, k μ v w = k μ w v) (hΘ : HasFDerivAt Θ dΘ μ)
    (hj : HasFDerivAt j dj μ) (hk : HasFDerivAt k dk μ) (ha : HasFDerivAt a da μ)
    (hl : HasFDerivAt l dl μ) :
    HasFDerivAt (ncdReducedCost Vpr Vdu Θ j k a l)
      (ncdGradFDeriv (ncdPrimalSol Vpr a l μ : V) (ncdDualSol Vpr Vdu a j k l μ : V)
        (ncdAuxZ Vpr Vdu a l μ : V) (ncdAuxW Vpr Vdu a j k l μ : V) dΘ dj dl dk da) μ := by
  let u₀ : V := ncdPrimalSol Vpr a l μ; let p₀ : V := ncdDualSol Vpr Vdu a j k l μ
  let z₀ : V := ncdAuxZ Vpr Vdu a l μ; let w₀ : V := ncdAuxW Vpr Vdu a j k l μ
  let du := ncdSensU Vpr a l da dl μ; let dp := ncdSensP Vpr Vdu a j k l da dk dj dl μ
  have hu := Vpr.subtypeL.hasFDerivAt.comp μ (hasFDerivAt_ncdPrimalSol Vpr hCoerc ha hl)
  have hp := Vdu.subtypeL.hasFDerivAt.comp μ (hasFDerivAt_ncdDualSol Vpr Vdu hCoerc ha hj hk hl)
  refine ((((hΘ.add (hj.clm_apply hu)).add ((hk.clm_apply hu).clm_apply hu)).add
    ((hl.clm_apply hp).sub ((ha.clm_apply hu).clm_apply hp))).congr_of_eventuallyEq
      (Eventually.of_forall fun ν ↦ by simp [ncdReducedCost_apply, quadCost_apply])).congr_fderiv ?_
  ext ν
  simp only [ncdGradFDeriv_apply, add_apply, sub_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype]
  have hz := ncdAuxZ_eq Vpr Vdu l hCoerc (dp ν); rw [primalResidual_apply] at hz
  have hdp_eq := ncdSensP_eq Vpr Vdu j k l da dk dj dl hCoerc ν (ncdAuxZ Vpr Vdu a l μ)
  have hw := ncdAuxW_eq Vpr Vdu j k l hCoerc (du ν); rw [dualResidual_apply] at hw
  have hdu_eq := ncdSensU_eq Vpr l da dl hCoerc ν (ncdAuxW Vpr Vdu a j k l μ)
  have hSym1 := hk_symm u₀ (du ν : V); have hSym2 := hk_symm z₀ (du ν : V)
  have hdl_add := map_add (dl ν) p₀ w₀; have hda_add := map_add (da ν u₀) p₀ w₀
  dsimp only [u₀, p₀, z₀, w₀, du, dp] at hSym1 hSym2 hdl_add hda_add ⊢
  linarith

/-- Proposition 2.2: exact gradient of the
NCD-corrected RB reduced functional `ncdReducedCost`. -/
theorem hasGradientAt_ncdReducedCost (Vpr Vdu : Submodule ℝ V) [CompleteSpace Vpr]
    [CompleteSpace Vdu] {Θ : ParamSpace P → ℝ} {j l : ParamSpace P → StrongDual ℝ V}
    {k a : ParamSpace P → BilinForm V} {dΘ : StrongDual ℝ (ParamSpace P)}
    {dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V} {dk da : ParamSpace P →L[ℝ] BilinForm V}
    {μ : ParamSpace P} (hCoerc : IsCoercive (a μ)) (hk_symm : ∀ v w : V, k μ v w = k μ w v)
    (hΘ : HasFDerivAt Θ dΘ μ) (hj : HasFDerivAt j dj μ) (hk : HasFDerivAt k dk μ)
    (ha : HasFDerivAt a da μ) (hl : HasFDerivAt l dl μ) :
    HasGradientAt (ncdReducedCost Vpr Vdu Θ j k a l)
      (ncdGradVec (ncdPrimalSol Vpr a l μ : V) (ncdDualSol Vpr Vdu a j k l μ : V)
        (ncdAuxZ Vpr Vdu a l μ : V) (ncdAuxW Vpr Vdu a j k l μ : V) dΘ dj dl dk da) μ := by
  rw [hasGradientAt_iff_hasFDerivAt, ncdGradVec, LinearIsometryEquiv.apply_symm_apply]
  exact hasFDerivAt_ncdReducedCost Vpr Vdu hCoerc hk_symm hΘ hj hk ha hl

section NCDHessianAlgebra

variable (u p z w : V) (du dp dz dw : ParamSpace P →L[ℝ] V)
variable (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (dk da : ParamSpace P →L[ℝ] BilinForm V)
variable (d2Θ : ParamSpace P →L[ℝ] StrongDual ℝ (ParamSpace P))
variable (d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ V)
variable (d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm V)

/-- `i`-th coordinate linear functional of the NCD-corrected RB reduced Hessian (Proposition
2.4). -/
noncomputable def ncdHessianCoordFDeriv (i : Fin P) : StrongDual ℝ (ParamSpace P) :=
  let ei := EuclideanSpace.single i (1 : ℝ)
  reducedHessianCoordFDeriv u (p + w) du (dp + dw) dj dl dk da d2Θ d2j d2l d2k d2a i -
    ((dj ei).comp dz + (2 : ℝ) • ((dk ei).flip u).comp dz + (2 : ℝ) • (dk ei z).comp du -
      ((da ei).flip p).comp dz - (da ei z).comp dp +
      ((ContinuousLinearMap.apply ℝ ℝ z).comp
          ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) ei).comp d2j) +
        (2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ u).comp
          ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) z).comp
            ((ContinuousLinearMap.apply ℝ (BilinForm V) ei).comp d2k))) -
        (ContinuousLinearMap.apply ℝ ℝ p).comp
          ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) z).comp
            ((ContinuousLinearMap.apply ℝ (BilinForm V) ei).comp d2a))))

/-- Evaluation of `ncdHessianCoordFDeriv` on a direction `ν`. -/
@[simp, grind =]
theorem ncdHessianCoordFDeriv_apply (i : Fin P) (ν : ParamSpace P) :
    ncdHessianCoordFDeriv u p z w du dp dz dw dj dl dk da d2Θ d2j d2l d2k d2a i ν =
      let ei := EuclideanSpace.single i (1 : ℝ)
      (dj ei (du ν) + 2 * dk ei (du ν) u + dl ei (dp ν + dw ν) - da ei u (dp ν + dw ν) -
        da ei (du ν) (p + w) +
        (d2Θ ν ei + d2j ν ei u + d2k ν ei u u + d2l ν ei (p + w) - d2a ν ei u (p + w))) -
      (dj ei (dz ν) + 2 * dk ei (dz ν) u + 2 * dk ei z (du ν) - da ei (dz ν) p - da ei z (dp ν) +
        (d2j ν ei z + 2 * d2k ν ei z u - d2a ν ei z p)) := by
  simp [ncdHessianCoordFDeriv, reducedHessianCoordFDeriv_apply]

/-- NCD-corrected RB reduced Hessian operator `H̃_{r,μ} : ℝ^P →L[ℝ] ℝ^P` (Proposition 2.4). -/
noncomputable def ncdHessianCLM : ParamSpace P →L[ℝ] ParamSpace P :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin P ↦ ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦
      ncdHessianCoordFDeriv u p z w du dp dz dw dj dl dk da d2Θ d2j d2l d2k d2a i)

/-- Coordinate evaluation of `ncdHessianCLM` in direction `ν`. -/
@[simp]
theorem ncdHessianCLM_apply (ν : ParamSpace P) (i : Fin P) :
    (ncdHessianCLM u p z w du dp dz dw dj dl dk da d2Θ d2j d2l d2k d2a ν) i =
      ncdHessianCoordFDeriv u p z w du dp dz dw dj dl dk da d2Θ d2j d2l d2k d2a i ν := by rfl

/-- Matrix representation `H̃_{r,μ} ∈ ℝ^{P × P}` of `ncdHessianCLM` (Appendix A,
lines 2214–2219). -/
noncomputable def ncdHessianMatrix : Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun i l ↦
    (ncdHessianCLM u p z w du dp dz dw dj dl dk da d2Θ d2j d2l d2k d2a
      (EuclideanSpace.single l 1)) i

/-- Entry `(i, l)` of `ncdHessianMatrix`. -/
@[simp, grind =]
theorem ncdHessianMatrix_apply (i l : Fin P) :
    ncdHessianMatrix u p z w du dp dz dw dj dl dk da d2Θ d2j d2l d2k d2a i l =
      ncdHessianCoordFDeriv u p z w du dp dz dw dj dl dk da d2Θ d2j d2l d2k d2a i
        (EuclideanSpace.single l 1) := by rfl

end NCDHessianAlgebra

private lemma dk_symm_of_symm {k : ParamSpace P → BilinForm V}
    {dk : ParamSpace P →L[ℝ] BilinForm V} {μ : ParamSpace P}
    (hk_symm : ∀ ν v w, k ν v w = k ν w v) (hk : HasFDerivAt k dk μ)
    (ξ : ParamSpace P) (v w : V) : dk ξ v w = dk ξ w v := by
  have h1 := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp μ
    ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) v).hasFDerivAt.comp μ hk)
  have h2 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp μ
    ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) w).hasFDerivAt.comp μ hk)
  have hEv : (fun ν ↦ k ν w v) =ᶠ[𝓝 μ] (fun ν ↦ k ν v w) :=
    Eventually.of_forall fun ν ↦ (hk_symm ν v w).symm
  exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq hEv).unique h2) ξ

/-- Proposition 2.4: Fréchet derivative of the
NCD-corrected RB reduced gradient equals `ncdHessianCLM`. -/
theorem hasFDerivAt_ncdGradVec (Vpr Vdu : Submodule ℝ V) [CompleteSpace Vpr] [CompleteSpace Vdu]
    {j l : ParamSpace P → StrongDual ℝ V} {k a : ParamSpace P → BilinForm V}
    {dΘ : ParamSpace P → StrongDual ℝ (ParamSpace P)}
    {dj dl : ParamSpace P → ParamSpace P →L[ℝ] StrongDual ℝ V}
    {dk da : ParamSpace P → ParamSpace P →L[ℝ] BilinForm V}
    {d2Θ : ParamSpace P →L[ℝ] StrongDual ℝ (ParamSpace P)}
    {d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ V}
    {d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm V} {μ : ParamSpace P}
    (hCoerc : IsCoercive (a μ)) (hk_symm : ∀ ν v w, k ν v w = k ν w v)
    (hj : HasFDerivAt j (dj μ) μ) (hk : HasFDerivAt k (dk μ) μ)
    (ha : HasFDerivAt a (da μ) μ) (hl : HasFDerivAt l (dl μ) μ)
    (hdΘ : HasFDerivAt dΘ d2Θ μ) (hdj : HasFDerivAt dj d2j μ)
    (hdk : HasFDerivAt dk d2k μ) (hda : HasFDerivAt da d2a μ) (hdl : HasFDerivAt dl d2l μ) :
    HasFDerivAt
      (fun ν ↦ ncdGradVec (ncdPrimalSol Vpr a l ν : V) (ncdDualSol Vpr Vdu a j k l ν : V)
        (ncdAuxZ Vpr Vdu a l ν : V) (ncdAuxW Vpr Vdu a j k l ν : V)
        (dΘ ν) (dj ν) (dl ν) (dk ν) (da ν))
      (ncdHessianCLM (ncdPrimalSol Vpr a l μ : V) (ncdDualSol Vpr Vdu a j k l μ : V)
        (ncdAuxZ Vpr Vdu a l μ : V) (ncdAuxW Vpr Vdu a j k l μ : V)
        (Vpr.subtypeL.comp (ncdSensU Vpr a l (da μ) (dl μ) μ))
        (Vdu.subtypeL.comp (ncdSensP Vpr Vdu a j k l (da μ) (dk μ) (dj μ) (dl μ) μ))
        (Vdu.subtypeL.comp (ncdSensZ Vpr Vdu a l (da μ) (dl μ) μ))
        (Vpr.subtypeL.comp (ncdSensW Vpr Vdu a j k l (da μ) (dk μ) (dj μ) (dl μ) μ))
        (dj μ) (dl μ) (dk μ) (da μ) d2Θ d2j d2l d2k d2a) μ := by
  let u₀ : V := ncdPrimalSol Vpr a l μ; let p₀ : V := ncdDualSol Vpr Vdu a j k l μ
  let z₀ : V := ncdAuxZ Vpr Vdu a l μ; let w₀ : V := ncdAuxW Vpr Vdu a j k l μ
  let du := Vpr.subtypeL.comp (ncdSensU Vpr a l (da μ) (dl μ) μ)
  let dp := Vdu.subtypeL.comp (ncdSensP Vpr Vdu a j k l (da μ) (dk μ) (dj μ) (dl μ) μ)
  let dz := Vdu.subtypeL.comp (ncdSensZ Vpr Vdu a l (da μ) (dl μ) μ)
  let dw := Vpr.subtypeL.comp (ncdSensW Vpr Vdu a j k l (da μ) (dk μ) (dj μ) (dl μ) μ)
  have hu := Vpr.subtypeL.hasFDerivAt.comp μ (hasFDerivAt_ncdPrimalSol Vpr hCoerc ha hl)
  have hp := Vdu.subtypeL.hasFDerivAt.comp μ (hasFDerivAt_ncdDualSol Vpr Vdu hCoerc ha hj hk hl)
  have hz := Vdu.subtypeL.hasFDerivAt.comp μ (hasFDerivAt_ncdAuxZ Vpr Vdu hCoerc ha hl)
  have hw := Vpr.subtypeL.hasFDerivAt.comp μ
    (hasFDerivAt_ncdAuxW Vpr Vdu hCoerc (hk_symm μ) ha hj hk hl)
  have hpw : HasFDerivAt
      (fun ν ↦ (ncdDualSol Vpr Vdu a j k l ν : V) + (ncdAuxW Vpr Vdu a j k l ν : V))
      (dp + dw) μ := hp.add hw
  have hCoords : ∀ i : Fin P, HasFDerivAt
      (fun ν ↦ (ncdGradVec (ncdPrimalSol Vpr a l ν : V) (ncdDualSol Vpr Vdu a j k l ν : V)
        (ncdAuxZ Vpr Vdu a l ν : V) (ncdAuxW Vpr Vdu a j k l ν : V)
        (dΘ ν) (dj ν) (dl ν) (dk ν) (da ν)) i)
      (ncdHessianCoordFDeriv u₀ p₀ z₀ w₀ du dp dz dw (dj μ) (dl μ) (dk μ) (da μ)
        d2Θ d2j d2l d2k d2a i) μ := fun i ↦ by
    let ei := EuclideanSpace.single i (1 : ℝ)
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp μ hdΘ
    have hdj_ei := (ContinuousLinearMap.apply ℝ (StrongDual ℝ V) ei).hasFDerivAt.comp μ hdj
    have hdk_ei := (ContinuousLinearMap.apply ℝ (BilinForm V) ei).hasFDerivAt.comp μ hdk
    have hdl_ei := (ContinuousLinearMap.apply ℝ (StrongDual ℝ V) ei).hasFDerivAt.comp μ hdl
    have hda_ei := (ContinuousLinearMap.apply ℝ (BilinForm V) ei).hasFDerivAt.comp μ hda
    have h2 := hdj_ei.clm_apply hu; have h3 := (hdk_ei.clm_apply hu).clm_apply hu
    have h4 := hdl_ei.clm_apply hpw; have h5 := (hda_ei.clm_apply hu).clm_apply hpw
    have h6 := hdj_ei.clm_apply hz
    have h7 := ((hdk_ei.clm_apply hz).clm_apply hu).const_smul (2 : ℝ)
    have h8 := (hda_ei.clm_apply hz).clm_apply hp
    refine ((((((h1.add h2).add h3).add h4).sub h5).sub ((h6.add h7).sub h8)).congr_of_eventuallyEq
      (Eventually.of_forall fun ν ↦ by simp [ei, ncdGradVec_apply])).congr_fderiv ?_
    ext ν
    have hSymDk := dk_symm_of_symm hk_symm hk ei u₀ (du ν)
    dsimp only [u₀, p₀, z₀, w₀, du, dp, dz, dw, ei] at hSymDk ⊢
    simp only [ncdHessianCoordFDeriv_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
      Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.flip_apply, Submodule.coe_subtypeL, Submodule.coe_subtype] at hSymDk ⊢
    linarith
  exact (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin P ↦ ℝ)).symm.toContinuousLinearMap
    ).hasFDerivAt.comp μ (hasFDerivAt_pi.mpr hCoords))

end NCDReducedOrderModel

/-! ### Section 3.3: Exactness of Lagrangian and Directional Taylor RB Enrichment -/

section EnrichmentExactness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : ℕ}
variable {Vh Vpr Vdu : Submodule ℝ V} [CompleteSpace Vh] [CompleteSpace Vpr] [CompleteSpace Vdu]

omit [CompleteSpace Vdu] in
/-- Section 3.3(a): if `Vpr ≤ Vh` contains the FOM primal snapshot
`u_{h,μ}`, then `u_{r,μ} = u_{h,μ}`. -/
theorem ncdPrimalSol_eq_fomPrimalSol_of_mem (hpr : Vpr ≤ Vh) {a : ParamSpace P → BilinForm V}
    (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P}
    (h : IsCoercive (a μ)) (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr) :
    (ncdPrimalSol Vpr a l μ : V) = (fomPrimalSol Vh a l μ : V) := by
  have hEq : (⟨fomPrimalSol Vh a l μ, hu⟩ : Vpr) = ncdPrimalSol Vpr a l μ :=
    eq_ncdPrimalSol_of_eq Vpr h fun v ↦ fomPrimalSol_state_eq Vh l h ⟨v.1, hpr v.2⟩
  exact (congrArg Subtype.val hEq).symm

/-- Section 3.3(a): if `Vpr, Vdu ≤ Vh` contain `u_{h,μ}, p_{h,μ}`, then
`p_{r,μ} = p_{h,μ}`. -/
theorem ncdDualSol_eq_fomDualSol_of_mem (hpr : Vpr ≤ Vh) (hdu : Vdu ≤ Vh)
    {a : ParamSpace P → BilinForm V} (j : ParamSpace P → StrongDual ℝ V)
    (k : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P}
    (h : IsCoercive (a μ)) (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr)
    (hp : (fomDualSol Vh a j k l μ : V) ∈ Vdu) :
    (ncdDualSol Vpr Vdu a j k l μ : V) = (fomDualSol Vh a j k l μ : V) := by
  have huEq := ncdPrimalSol_eq_fomPrimalSol_of_mem hpr l h hu
  have hEq : (⟨fomDualSol Vh a j k l μ, hp⟩ : Vdu) = ncdDualSol Vpr Vdu a j k l μ :=
    eq_ncdDualSol_of_eq Vpr Vdu h fun q ↦ by
      rw [huEq]; exact fomDualSol_adjoint_eq Vh j k l h ⟨q.1, hdu q.2⟩
  exact (congrArg Subtype.val hEq).symm

/-- Section 3.3(a): after Lagrangian enrichment with `u_{h,μ} ∈ Vpr`, the auxiliary function
`z_{r,μ}` vanishes identically. -/
theorem ncdAuxZ_eq_zero_of_mem (hpr : Vpr ≤ Vh) (hdu : Vdu ≤ Vh) {a : ParamSpace P → BilinForm V}
    (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P} (h : IsCoercive (a μ))
    (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr) : ncdAuxZ Vpr Vdu a l μ = 0 := by
  have huEq := ncdPrimalSol_eq_fomPrimalSol_of_mem hpr l h hu
  symm; refine eq_ncdAuxZ_of_eq Vpr Vdu h fun q ↦ ?_
  rw [ZeroMemClass.coe_zero, map_zero, zero_apply, huEq,
    primalResidual_fomPrimalSol_apply Vh l h ⟨q.1, hdu q.2⟩, neg_zero]

/-- Section 3.3(a): after Lagrangian enrichment with `u_{h,μ} ∈ Vpr` and `p_{h,μ} ∈ Vdu`, the
auxiliary function `w_{r,μ}` vanishes identically. -/
theorem ncdAuxW_eq_zero_of_mem (hpr : Vpr ≤ Vh) (hdu : Vdu ≤ Vh) {a : ParamSpace P → BilinForm V}
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P} (h : IsCoercive (a μ))
    (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr) (hp : (fomDualSol Vh a j k l μ : V) ∈ Vdu) :
    ncdAuxW Vpr Vdu a j k l μ = 0 := by
  have huEq := ncdPrimalSol_eq_fomPrimalSol_of_mem hpr l h hu
  have hpEq := ncdDualSol_eq_fomDualSol_of_mem hpr hdu j k l h hu hp
  have hz0 := ncdAuxZ_eq_zero_of_mem hpr hdu l h hu
  symm; refine eq_ncdAuxW_of_eq Vpr Vdu h fun v ↦ ?_
  rw [ZeroMemClass.coe_zero, map_zero, huEq, hpEq, hz0, ZeroMemClass.coe_zero, map_zero,
    zero_apply, mul_zero, sub_zero, dualResidual_fomDualSol_apply Vh j k l h ⟨v.1, hpr v.2⟩]

/-- Section 3.3(a): Lagrangian enrichment yields exact value agreement
`J̃_r(μ) = Ĵ_h(μ)`. -/
theorem ncdReducedCost_eq_fomReducedCost_of_mem (hpr : Vpr ≤ Vh) (hdu : Vdu ≤ Vh)
    (Θ : ParamSpace P → ℝ) (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    {a : ParamSpace P → BilinForm V} (l : ParamSpace P → StrongDual ℝ V) {μ : ParamSpace P}
    (h : IsCoercive (a μ)) (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr) :
    ncdReducedCost Vpr Vdu Θ j k a l μ = fomReducedCost Vh Θ j k a l μ := by
  rw [ncdReducedCost, fomReducedCost_eq_lagrangian Vh Θ j k l h
    ⟨ncdDualSol Vpr Vdu a j k l μ, hdu (ncdDualSol Vpr Vdu a j k l μ).2⟩,
    ncdPrimalSol_eq_fomPrimalSol_of_mem hpr l h hu]

/-- Section 3.3(a): Lagrangian enrichment yields exact gradient agreement
`∇_μ J̃_r(μ) = ∇_μ Ĵ_h(μ)`. -/
theorem ncdGradVec_eq_fomGradVec_of_mem (hpr : Vpr ≤ Vh) (hdu : Vdu ≤ Vh)
    {a : ParamSpace P → BilinForm V} (j : ParamSpace P → StrongDual ℝ V)
    (k : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V)
    (dΘ : StrongDual ℝ (ParamSpace P)) (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    (dk da : ParamSpace P →L[ℝ] BilinForm V) {μ : ParamSpace P} (h : IsCoercive (a μ))
    (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr) (hp : (fomDualSol Vh a j k l μ : V) ∈ Vdu) :
    ncdGradVec (ncdPrimalSol Vpr a l μ : V) (ncdDualSol Vpr Vdu a j k l μ : V)
      (ncdAuxZ Vpr Vdu a l μ : V) (ncdAuxW Vpr Vdu a j k l μ : V) dΘ dj dl dk da =
      fomGradVec Vh a j k l dΘ dj dl dk da μ := by
  rw [ncdPrimalSol_eq_fomPrimalSol_of_mem hpr l h hu,
    ncdDualSol_eq_fomDualSol_of_mem hpr hdu j k l h hu hp,
    ncdAuxZ_eq_zero_of_mem hpr hdu l h hu, ncdAuxW_eq_zero_of_mem hpr hdu j k l h hu hp,
    ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, ncdGradVec_zero_aux]; rfl

omit [CompleteSpace Vdu] in
/-- Section 3.3(b): Directional Taylor enrichment yields exact primal
directional sensitivity `d_η u_{r,μ} = d_η u_{h,μ}`. -/
theorem ncdSensU_eq_fomPrimalSens_of_mem (hpr : Vpr ≤ Vh) {a : ParamSpace P → BilinForm V}
    (l : ParamSpace P → StrongDual ℝ V) (da : ParamSpace P →L[ℝ] BilinForm V)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ V) {μ η : ParamSpace P} (h : IsCoercive (a μ))
    (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr)
    (hdu : (fomPrimalSens Vh a l da dl μ η : V) ∈ Vpr) :
    (ncdSensU Vpr a l da dl μ η : V) = (fomPrimalSens Vh a l da dl μ η : V) := by
  have huEq := ncdPrimalSol_eq_fomPrimalSol_of_mem hpr l h hu
  have hEq : (⟨fomPrimalSens Vh a l da dl μ η, hdu⟩ : Vpr) = ncdSensU Vpr a l da dl μ η :=
    eq_ncdSensU_of_eq Vpr h fun v ↦ by
      rw [huEq]; exact fomPrimalSens_eq Vh l da dl h η ⟨v.1, hpr v.2⟩
  exact (congrArg Subtype.val hEq).symm

/-- Section 3.3(b): Directional Taylor enrichment yields exact dual
directional sensitivity `d_η p_{r,μ} = d_η p_{h,μ}`. -/
theorem ncdSensP_eq_fomDualSens_of_mem (hpr : Vpr ≤ Vh) (hdu : Vdu ≤ Vh)
    {a : ParamSpace P → BilinForm V} (j : ParamSpace P → StrongDual ℝ V)
    (k : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V)
    (da dk : ParamSpace P →L[ℝ] BilinForm V) (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V)
    {μ η : ParamSpace P} (h : IsCoercive (a μ))
    (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr) (hp : (fomDualSol Vh a j k l μ : V) ∈ Vdu)
    (hdu_mem : (fomPrimalSens Vh a l da dl μ η : V) ∈ Vpr)
    (hdp_mem : (fomDualSens Vh a j k l da dk dj dl μ η : V) ∈ Vdu) :
    (ncdSensP Vpr Vdu a j k l da dk dj dl μ η : V) =
      (fomDualSens Vh a j k l da dk dj dl μ η : V) := by
  have huEq := ncdPrimalSol_eq_fomPrimalSol_of_mem hpr l h hu
  have hpEq := ncdDualSol_eq_fomDualSol_of_mem hpr hdu j k l h hu hp
  have hduEq := ncdSensU_eq_fomPrimalSens_of_mem hpr l da dl h hu hdu_mem
  have hEq : (⟨fomDualSens Vh a j k l da dk dj dl μ η, hdp_mem⟩ : Vdu) =
      ncdSensP Vpr Vdu a j k l da dk dj dl μ η :=
    eq_ncdSensP_of_eq Vpr Vdu h fun q ↦ by
      rw [huEq, hpEq, hduEq]; exact fomDualSens_eq Vh j k l da dk dj dl h η ⟨q.1, hdu q.2⟩
  exact (congrArg Subtype.val hEq).symm

/-- Section 3.3(b): after Directional Taylor enrichment in direction `η`, the auxiliary sensitivity
`d_η z_{r,μ}` vanishes. -/
theorem ncdSensZ_eq_zero_of_mem (hpr : Vpr ≤ Vh) (hdu : Vdu ≤ Vh) {a : ParamSpace P → BilinForm V}
    (l : ParamSpace P → StrongDual ℝ V) (da : ParamSpace P →L[ℝ] BilinForm V)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ V) {μ η : ParamSpace P} (h : IsCoercive (a μ))
    (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr)
    (hdu_mem : (fomPrimalSens Vh a l da dl μ η : V) ∈ Vpr) :
    ncdSensZ Vpr Vdu a l da dl μ η = 0 := by
  have huEq := ncdPrimalSol_eq_fomPrimalSol_of_mem hpr l h hu
  have hz0 := ncdAuxZ_eq_zero_of_mem hpr hdu l h hu
  have hduEq := ncdSensU_eq_fomPrimalSens_of_mem hpr l da dl h hu hdu_mem
  symm; refine eq_ncdSensZ_of_eq Vpr Vdu h fun q ↦ ?_
  rw [ZeroMemClass.coe_zero, map_zero, zero_apply, huEq, hz0, ZeroMemClass.coe_zero, map_zero,
    zero_apply, add_zero, hduEq, fomPrimalSens_eq Vh l da dl h η ⟨q.1, hdu q.2⟩]; ring

/-- Section 3.3(b): after Directional Taylor enrichment in direction `η`, the auxiliary sensitivity
`d_η w_{r,μ}` vanishes. -/
theorem ncdSensW_eq_zero_of_mem (hpr : Vpr ≤ Vh) (hdu : Vdu ≤ Vh) {a : ParamSpace P → BilinForm V}
    (j : ParamSpace P → StrongDual ℝ V) (k : ParamSpace P → BilinForm V)
    (l : ParamSpace P → StrongDual ℝ V) (da dk : ParamSpace P →L[ℝ] BilinForm V)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) {μ η : ParamSpace P} (h : IsCoercive (a μ))
    (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr) (hp : (fomDualSol Vh a j k l μ : V) ∈ Vdu)
    (hdu_mem : (fomPrimalSens Vh a l da dl μ η : V) ∈ Vpr)
    (hdp_mem : (fomDualSens Vh a j k l da dk dj dl μ η : V) ∈ Vdu) :
    ncdSensW Vpr Vdu a j k l da dk dj dl μ η = 0 := by
  have huEq := ncdPrimalSol_eq_fomPrimalSol_of_mem hpr l h hu
  have hpEq := ncdDualSol_eq_fomDualSol_of_mem hpr hdu j k l h hu hp
  have hz0 := ncdAuxZ_eq_zero_of_mem hpr hdu l h hu
  have hw0 := ncdAuxW_eq_zero_of_mem hpr hdu j k l h hu hp
  have hduEq := ncdSensU_eq_fomPrimalSens_of_mem hpr l da dl h hu hdu_mem
  have hdpEq := ncdSensP_eq_fomDualSens_of_mem hpr hdu j k l da dk dj dl h hu hp hdu_mem hdp_mem
  have hdz0 := ncdSensZ_eq_zero_of_mem hpr hdu l da dl h hu hdu_mem
  symm; refine eq_ncdSensW_of_eq Vpr Vdu h fun v ↦ ?_
  simp only [huEq, hpEq, hz0, hw0, hduEq, hdpEq, hdz0, ZeroMemClass.coe_zero, map_zero, zero_apply,
    mul_zero, sub_zero]
  rw [fomDualSens_eq Vh j k l da dk dj dl h η ⟨v.1, hpr v.2⟩]; ring

/-- Section 3.3(b): Directional Taylor enrichment yields exact
Hessian-vector product `H̃_{r,μ} · η = Ĥ_{h,μ} · η` in the enriched direction `η`. -/
theorem ncdHessianCLM_apply_eq_fomHessianCLM_of_mem (hpr : Vpr ≤ Vh) (hdu : Vdu ≤ Vh)
    {a : ParamSpace P → BilinForm V} (j : ParamSpace P → StrongDual ℝ V)
    (k : ParamSpace P → BilinForm V) (l : ParamSpace P → StrongDual ℝ V)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ V) (dk da : ParamSpace P →L[ℝ] BilinForm V)
    (d2Θ : ParamSpace P →L[ℝ] StrongDual ℝ (ParamSpace P))
    (d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ V)
    (d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm V)
    {μ η : ParamSpace P} (h : IsCoercive (a μ))
    (hu : (fomPrimalSol Vh a l μ : V) ∈ Vpr) (hp : (fomDualSol Vh a j k l μ : V) ∈ Vdu)
    (hdu_mem : (fomPrimalSens Vh a l da dl μ η : V) ∈ Vpr)
    (hdp_mem : (fomDualSens Vh a j k l da dk dj dl μ η : V) ∈ Vdu) :
    ncdHessianCLM (ncdPrimalSol Vpr a l μ : V) (ncdDualSol Vpr Vdu a j k l μ : V)
      (ncdAuxZ Vpr Vdu a l μ : V) (ncdAuxW Vpr Vdu a j k l μ : V)
      (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ))
      (Vdu.subtypeL.comp (ncdSensP Vpr Vdu a j k l da dk dj dl μ))
      (Vdu.subtypeL.comp (ncdSensZ Vpr Vdu a l da dl μ))
      (Vpr.subtypeL.comp (ncdSensW Vpr Vdu a j k l da dk dj dl μ))
      dj dl dk da d2Θ d2j d2l d2k d2a η =
      fomHessianCLM Vh a j k l dj dl dk da d2Θ d2j d2l d2k d2a μ η := by
  have huEq := ncdPrimalSol_eq_fomPrimalSol_of_mem hpr l h hu
  have hpEq := ncdDualSol_eq_fomDualSol_of_mem hpr hdu j k l h hu hp
  have hz0 := ncdAuxZ_eq_zero_of_mem hpr hdu l h hu
  have hw0 := ncdAuxW_eq_zero_of_mem hpr hdu j k l h hu hp
  have hduEq := ncdSensU_eq_fomPrimalSens_of_mem hpr l da dl h hu hdu_mem
  have hdpEq := ncdSensP_eq_fomDualSens_of_mem hpr hdu j k l da dk dj dl h hu hp hdu_mem hdp_mem
  have hdz0 := ncdSensZ_eq_zero_of_mem hpr hdu l da dl h hu hdu_mem
  have hdw0 := ncdSensW_eq_zero_of_mem hpr hdu j k l da dk dj dl h hu hp hdu_mem hdp_mem
  ext i
  simp only [ncdHessianCLM_apply, ncdHessianCoordFDeriv_apply, fomHessianCLM,
    reducedHessianCLM_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, huEq, hpEq, hz0, hw0, hduEq, hdpEq, hdz0, hdw0,
    ZeroMemClass.coe_zero, add_zero, map_zero, zero_apply, mul_zero, sub_zero]

end EnrichmentExactness

end Papers.arxiv_2012_11653
