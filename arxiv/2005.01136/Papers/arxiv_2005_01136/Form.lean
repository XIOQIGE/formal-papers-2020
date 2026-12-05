module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Coey, Lea Kapelevich, Juan Pablo
   Vielma, "Solving natural conic formulations with Hypatia.jl", arXiv:2005.01136,
   https://arxiv.org/abs/2005.01136. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.ProperCone
public import Papers.arxiv_2005_01136.Notation

/-!
# Hypatia Primal–Dual Conic Standard Form, Certificates, and Residual Checks

This module formalizes under standard Lean axioms Hypatia's primal–dual conic optimization
standard form, weak duality, improving-ray infeasibility certificates, complementary optimality,
primal Slater strong duality, the natural-to-extended formulation substitution bridge, and the
numerical convergence residual check of Coey, Kapelevich, and Vielma, *Solving natural conic
formulations with Hypatia.jl* (`arXiv:2005.01136`).

## Main declarations

- `Papers.arxiv_2005_01136.ConicProgram`,
  `Papers.arxiv_2005_01136.ConicProgram.primalObj`,
  `Papers.arxiv_2005_01136.ConicProgram.dualObj`,
  `Papers.arxiv_2005_01136.ConicProgram.primalFeasible`,
  `Papers.arxiv_2005_01136.ConicProgram.dualFeasible`,
  `Papers.arxiv_2005_01136.ConicProgram.dualOptVal_le_primalOptVal`,
  `Papers.arxiv_2005_01136.ConicProgram.IsPrimalImprovingRay`,
  `Papers.arxiv_2005_01136.ConicProgram.IsDualImprovingRay`,
  `Papers.arxiv_2005_01136.ConicProgram.IsComplementarySolution`,
  `Papers.arxiv_2005_01136.ConicProgram.HasPrimalSlater`,
  `Papers.arxiv_2005_01136.ConicProgram.slater_strong_duality`.
- `Papers.arxiv_2005_01136.ExtendedFormulation`,
  `Papers.arxiv_2005_01136.ConicProgram.toExtended`,
  `Papers.arxiv_2005_01136.ConicProgram.mem_primalFeasible_iff_toExtended`,
  `Papers.arxiv_2005_01136.ConicProgram.primalOptVal_toExtended`.
- `Papers.arxiv_2005_01136.linfNormVec`,
  `Papers.arxiv_2005_01136.convResidual`,
  `Papers.arxiv_2005_01136.convResidual_eq_zero_iff`,
  `Papers.arxiv_2005_01136.relObjDiff`,
  `Papers.arxiv_2005_01136.exampleProgram`,
  `Papers.arxiv_2005_01136.exampleProgram_complementary_and_convResidual_zero`.

## Source correspondence

- `sections/form.tex` (, lines 24–67, , ):
  `ConicProgram`, `primalObj`, `dualObj`, `primalFeasible`, `dualFeasible`,
  `dualOptVal_le_primalOptVal`, `IsPrimalImprovingRay`, `IsDualImprovingRay`,
  `IsComplementarySolution`, `HasPrimalSlater`, `slater_strong_duality`.
- `sections/cones.tex` (, lines 46–47): `ExtendedFormulation`,
  `ExtendedFormulation.refl`, `ExtendedFormulation.slack`, `ConicProgram.toExtended`,
  `ConicProgram.mem_primalFeasible_iff_toExtended`, `ConicProgram.primalOptVal_toExtended`.
- `sections/testing/intro.tex` (, lines 40–53, ):
  `linfNormVec`, `convResidual`, `convResidual_eq_zero_iff`, `relObjDiff`, `exampleProgram`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_01136

/-! ### 1. Hypatia primal–dual conic standard form, certificates, and Slater strong duality -/

/-- Hypatia's primal–dual conic optimization problem data over `(n, p, q)`:
$\inf_x c^\top x$ s.t. $b - A x = 0$, $h - G x \in \mathcal{K}$. -/
@[ext]
structure ConicProgram (n p q : ℕ) where
  /-- Primal objective vector $c \in \mathbb{R}^n$. -/
  c : EuclideanSpace ℝ (Fin n)
  /-- Primal equality constraint operator $A : \mathbb{R}^n \to \mathbb{R}^p$. -/
  A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)
  /-- Primal equality right-hand side vector $b \in \mathbb{R}^p$. -/
  b : EuclideanSpace ℝ (Fin p)
  /-- Primal conic constraint operator $G : \mathbb{R}^n \to \mathbb{R}^q$. -/
  G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q)
  /-- Primal conic offset vector $h \in \mathbb{R}^q$. -/
  h : EuclideanSpace ℝ (Fin q)
  /-- Proper convex cone $\mathcal{K} \subset \mathbb{R}^q$. -/
  K : ProperCone ℝ (EuclideanSpace ℝ (Fin q))

namespace ConicProgram

section Basic
variable {n p q : ℕ} (P : ConicProgram n p q)

/-- Primal objective value $c^\top x$. -/
noncomputable def primalObj (x : EuclideanSpace ℝ (Fin n)) : ℝ := inner ℝ P.c x
lemma primalObj_def (x : EuclideanSpace ℝ (Fin n)) : P.primalObj x = inner ℝ P.c x := rfl
@[simp, grind =] lemma primalObj_apply (x : EuclideanSpace ℝ (Fin n)) :
    P.primalObj x = inner ℝ P.c x := rfl

/-- Dual objective value $-b^\top y - h^\top z$. -/
noncomputable def dualObj (yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : ℝ :=
  -inner ℝ P.b yz.1 - inner ℝ P.h yz.2

lemma dualObj_def (yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    P.dualObj yz = -inner ℝ P.b yz.1 - inner ℝ P.h yz.2 := rfl

@[simp, grind =] lemma dualObj_apply (yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    P.dualObj yz = -inner ℝ P.b yz.1 - inner ℝ P.h yz.2 := rfl

/-- Primal feasible set $\{x \in \mathbb{R}^n : b - A x = 0 \wedge h - G x \in \mathcal{K}\}$. -/
def primalFeasible : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.b - P.A x = 0 ∧ P.h - P.G x ∈ P.K}

lemma primalFeasible_def : P.primalFeasible = {x | P.b - P.A x = 0 ∧ P.h - P.G x ∈ P.K} := rfl

@[simp, grind =] lemma mem_primalFeasible_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.primalFeasible ↔ P.b - P.A x = 0 ∧ P.h - P.G x ∈ P.K := .rfl

/-- Dual feasible set $\{(y, z) : c + A^\top y + G^\top z = 0 \wedge z \in \mathcal{K}^\ast\}$. -/
def dualFeasible : Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
  {yz | P.c + P.A.adjoint yz.1 + P.G.adjoint yz.2 = 0 ∧
    yz.2 ∈ ProperCone.innerDual (P.K : Set (EuclideanSpace ℝ (Fin q)))}

lemma dualFeasible_def :
    P.dualFeasible =
      {yz | P.c + P.A.adjoint yz.1 + P.G.adjoint yz.2 = 0 ∧
        yz.2 ∈ ProperCone.innerDual (P.K : Set (EuclideanSpace ℝ (Fin q)))} := rfl

@[simp, grind =] lemma mem_dualFeasible_iff
    {yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)} :
    yz ∈ P.dualFeasible ↔
      P.c + P.A.adjoint yz.1 + P.G.adjoint yz.2 = 0 ∧
        yz.2 ∈ ProperCone.innerDual (P.K : Set (EuclideanSpace ℝ (Fin q))) := .rfl

/-- Extended-real primal optimal value $\inf \{c^\top x : x \in \mathrm{primalFeasible}\}$. -/
noncomputable def primalOptVal : EReal :=
  sInf ((fun x ↦ (P.primalObj x : EReal)) '' P.primalFeasible)

lemma primalOptVal_def :
    P.primalOptVal = sInf ((fun x ↦ (P.primalObj x : EReal)) '' P.primalFeasible) := rfl

/-- Extended-real dual optimal value $\sup \{-b^\top y - h^\top z : (y, z) \in
\mathrm{dualFeasible}\}$. -/
noncomputable def dualOptVal : EReal :=
  sSup ((fun yz ↦ (P.dualObj yz : EReal)) '' P.dualFeasible)

lemma dualOptVal_def :
    P.dualOptVal = sSup ((fun yz ↦ (P.dualObj yz : EReal)) '' P.dualFeasible) := rfl

/-- Primal optimality predicate: `x` is primal feasible and minimizes `primalObj`. -/
def IsPrimalOptimal (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ P.primalFeasible ∧ ∀ x' ∈ P.primalFeasible, P.primalObj x ≤ P.primalObj x'

lemma isPrimalOptimal_def (x : EuclideanSpace ℝ (Fin n)) :
    P.IsPrimalOptimal x =
      (x ∈ P.primalFeasible ∧ ∀ x' ∈ P.primalFeasible, P.primalObj x ≤ P.primalObj x') := rfl

@[simp, grind =] lemma isPrimalOptimal_iff {x : EuclideanSpace ℝ (Fin n)} :
    P.IsPrimalOptimal x ↔
      x ∈ P.primalFeasible ∧ ∀ x' ∈ P.primalFeasible, P.primalObj x ≤ P.primalObj x' := .rfl

/-- Dual optimality predicate: `yz` is dual feasible and maximizes `dualObj`. -/
def IsDualOptimal (yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : Prop :=
  yz ∈ P.dualFeasible ∧ ∀ yz' ∈ P.dualFeasible, P.dualObj yz' ≤ P.dualObj yz

lemma isDualOptimal_def (yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    P.IsDualOptimal yz =
      (yz ∈ P.dualFeasible ∧ ∀ yz' ∈ P.dualFeasible, P.dualObj yz' ≤ P.dualObj yz) := rfl

@[simp, grind =] lemma isDualOptimal_iff
    {yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)} :
    P.IsDualOptimal yz ↔
      yz ∈ P.dualFeasible ∧ ∀ yz' ∈ P.dualFeasible, P.dualObj yz' ≤ P.dualObj yz := .rfl

end Basic

section WeakDualityAndCertificates
variable {n p q : ℕ} {P : ConicProgram n p q}

theorem primalOptVal_le_of_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.primalFeasible) :
    P.primalOptVal ≤ (P.primalObj x : EReal) := sInf_le ⟨x, hx, rfl⟩

theorem le_dualOptVal_of_mem {yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)}
    (hyz : yz ∈ P.dualFeasible) : (P.dualObj yz : EReal) ≤ P.dualOptVal :=
  le_sSup ⟨yz, hyz, rfl⟩

theorem primalOptVal_eq_top_of_empty (h : P.primalFeasible = ∅) : P.primalOptVal = ⊤ := by
  simp [primalOptVal_def, h]

theorem dualOptVal_eq_bot_of_empty (h : P.dualFeasible = ∅) : P.dualOptVal = ⊥ := by
  simp [dualOptVal_def, h]

theorem primalObj_sub_dualObj_eq_inner {x : EuclideanSpace ℝ (Fin n)}
    {yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)}
    (hx : x ∈ P.primalFeasible) (hyz : yz ∈ P.dualFeasible) :
    P.primalObj x - P.dualObj yz = inner ℝ (P.h - P.G x) yz.2 := by
  have hc : P.c = -P.A.adjoint yz.1 - P.G.adjoint yz.2 := by
    have h0 := hyz.1
    calc P.c = P.c + P.A.adjoint yz.1 + P.G.adjoint yz.2 -
          P.A.adjoint yz.1 - P.G.adjoint yz.2 := by abel
      _ = -P.A.adjoint yz.1 - P.G.adjoint yz.2 := by rw [h0, zero_sub]
  have hb : P.A x = P.b := (sub_eq_zero.mp hx.1).symm
  rw [primalObj_apply, dualObj_apply, hc, inner_sub_left, inner_sub_left, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hb,
    real_inner_comm yz.1 P.b, real_inner_comm yz.2 (P.G x)]
  ring

theorem dualObj_le_primalObj {x : EuclideanSpace ℝ (Fin n)}
    {yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)}
    (hx : x ∈ P.primalFeasible) (hyz : yz ∈ P.dualFeasible) :
    P.dualObj yz ≤ P.primalObj x := by
  have hgap := primalObj_sub_dualObj_eq_inner hx hyz
  have hnn : 0 ≤ inner ℝ (P.h - P.G x) yz.2 := hyz.2 hx.2
  linarith

theorem dualOptVal_le_primalOptVal (P : ConicProgram n p q) :
    P.dualOptVal ≤ P.primalOptVal := by
  rw [dualOptVal_def, sSup_le_iff, Set.forall_mem_image]
  intro yz hyz
  rw [primalOptVal_def, le_sInf_iff, Set.forall_mem_image]
  intro x hx
  exact EReal.coe_le_coe_iff.mpr (dualObj_le_primalObj hx hyz)

theorem isPrimalOptimal_iff_primalOptVal_eq {x : EuclideanSpace ℝ (Fin n)} :
    P.IsPrimalOptimal x ↔
      x ∈ P.primalFeasible ∧ P.primalOptVal = (P.primalObj x : EReal) := by
  rw [isPrimalOptimal_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm (primalOptVal_le_of_mem hx) ?_⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun x' hx' ↦ EReal.coe_le_coe_iff.mp (heq ▸ primalOptVal_le_of_mem hx')⟩⟩
  rw [primalOptVal_def, le_sInf_iff, Set.forall_mem_image]
  exact fun x' hx' ↦ EReal.coe_le_coe_iff.mpr (hle x' hx')

theorem isDualOptimal_iff_dualOptVal_eq
    {yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)} :
    P.IsDualOptimal yz ↔
      yz ∈ P.dualFeasible ∧ P.dualOptVal = (P.dualObj yz : EReal) := by
  rw [isDualOptimal_iff]
  refine ⟨fun ⟨hyz, hle⟩ ↦ ⟨hyz, le_antisymm ?_ (le_dualOptVal_of_mem hyz)⟩,
    fun ⟨hyz, heq⟩ ↦
      ⟨hyz, fun yz' hyz' ↦ EReal.coe_le_coe_iff.mp (heq ▸ le_dualOptVal_of_mem hyz')⟩⟩
  rw [dualOptVal_def, sSup_le_iff, Set.forall_mem_image]
  exact fun yz' hyz' ↦ EReal.coe_le_coe_iff.mpr (hle yz' hyz')

/-- Primal improving ray: `inner ℝ P.c x < 0`, `-P.A x = 0`, `-P.G x ∈ P.K`. -/
def IsPrimalImprovingRay (P : ConicProgram n p q) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  inner ℝ P.c x < 0 ∧ -P.A x = 0 ∧ -P.G x ∈ P.K

lemma isPrimalImprovingRay_def (P : ConicProgram n p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsPrimalImprovingRay x = (inner ℝ P.c x < 0 ∧ -P.A x = 0 ∧ -P.G x ∈ P.K) := rfl

@[simp, grind =] lemma isPrimalImprovingRay_iff {x : EuclideanSpace ℝ (Fin n)} :
    P.IsPrimalImprovingRay x ↔ inner ℝ P.c x < 0 ∧ -P.A x = 0 ∧ -P.G x ∈ P.K := .rfl

theorem IsPrimalImprovingRay.dualFeasible_eq_empty {x : EuclideanSpace ℝ (Fin n)}
    (hr : P.IsPrimalImprovingRay x) : P.dualFeasible = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨y, z⟩ ⟨hdual, hz⟩
  have hAx : P.A x = 0 := neg_eq_zero.mp hr.2.1
  have h0 : inner ℝ (P.c + P.A.adjoint y + P.G.adjoint z) x = 0 := by rw [hdual, inner_zero_left]
  rw [inner_add_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, hAx, inner_zero_right, add_zero] at h0
  have hnn : 0 ≤ inner ℝ (-P.G x) z := hz hr.2.2
  rw [inner_neg_left, real_inner_comm z (P.G x)] at hnn
  linarith [hr.1]

theorem IsPrimalImprovingRay.primalOptVal_eq_bot {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hr : P.IsPrimalImprovingRay x) (hx₀ : x₀ ∈ P.primalFeasible) : P.primalOptVal = ⊥ := by
  by_contra hnb
  have hbot : ⊥ < P.primalOptVal := lt_of_le_of_ne bot_le (Ne.symm hnb)
  have htop : P.primalOptVal < ⊤ := (primalOptVal_le_of_mem hx₀).trans_lt (EReal.coe_lt_top _)
  let v : ℝ := P.primalOptVal.toReal
  have hv : P.primalOptVal = (v : EReal) := (EReal.coe_toReal htop.ne hbot.ne').symm
  let t : ℝ := max 0 ((P.primalObj x₀ - v + 1) / (-inner ℝ P.c x))
  have ht : 0 ≤ t := le_max_left _ _
  have hfeas : x₀ + t • x ∈ P.primalFeasible := by
    refine ⟨?_, ?_⟩
    · have hAx : P.A x = 0 := neg_eq_zero.mp hr.2.1
      rw [map_add, map_smul, hAx, smul_zero, add_zero, hx₀.1]
    · have hsub : P.h - P.G (x₀ + t • x) = (P.h - P.G x₀) + t • (-P.G x) := by
        rw [map_add, map_smul, smul_neg]; abel
      rw [hsub]; exact P.K.add_mem hx₀.2 (P.K.smul_mem hr.2.2 ht)
  have hle : v ≤ P.primalObj (x₀ + t • x) :=
    EReal.coe_le_coe_iff.mp (hv ▸ primalOptVal_le_of_mem hfeas)
  rw [primalObj_apply, inner_add_right, inner_smul_right] at hle
  have hpos : 0 < -inner ℝ P.c x := neg_pos.mpr hr.1
  have hmul : P.primalObj x₀ - v + 1 ≤ t * (-inner ℝ P.c x) :=
    (div_le_iff₀ hpos).mp (le_max_right _ _)
  rw [primalObj_apply] at hmul
  linarith

/-- Dual improving ray: `-b^\top y - h^\top z > 0`, `A^\top y + G^\top z = 0`, `z ∈ K^*`. -/
def IsDualImprovingRay (P : ConicProgram n p q) (y : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) : Prop :=
  0 < -inner ℝ P.b y - inner ℝ P.h z ∧ P.A.adjoint y + P.G.adjoint z = 0 ∧
    z ∈ ProperCone.innerDual (P.K : Set (EuclideanSpace ℝ (Fin q)))

lemma isDualImprovingRay_def (P : ConicProgram n p q) (y : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) :
    P.IsDualImprovingRay y z =
      (0 < -inner ℝ P.b y - inner ℝ P.h z ∧ P.A.adjoint y + P.G.adjoint z = 0 ∧
        z ∈ ProperCone.innerDual (P.K : Set (EuclideanSpace ℝ (Fin q)))) := rfl

@[simp, grind =] lemma isDualImprovingRay_iff {y : EuclideanSpace ℝ (Fin p)}
    {z : EuclideanSpace ℝ (Fin q)} :
    P.IsDualImprovingRay y z ↔
      0 < -inner ℝ P.b y - inner ℝ P.h z ∧ P.A.adjoint y + P.G.adjoint z = 0 ∧
        z ∈ ProperCone.innerDual (P.K : Set (EuclideanSpace ℝ (Fin q))) := .rfl

theorem IsDualImprovingRay.primalFeasible_eq_empty {y : EuclideanSpace ℝ (Fin p)}
    {z : EuclideanSpace ℝ (Fin q)} (hr : P.IsDualImprovingRay y z) : P.primalFeasible = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hb, hxK⟩
  have hAx : P.A x = P.b := (sub_eq_zero.mp hb).symm
  have h0 : inner ℝ (P.A.adjoint y + P.G.adjoint z) x = 0 := by rw [hr.2.1, inner_zero_left]
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, hAx, real_inner_comm P.b y] at h0
  have hnn : 0 ≤ inner ℝ (P.h - P.G x) z := hr.2.2 hxK
  rw [inner_sub_left, real_inner_comm z (P.G x)] at hnn
  linarith [hr.1]

theorem IsDualImprovingRay.dualOptVal_eq_top {y : EuclideanSpace ℝ (Fin p)}
    {z : EuclideanSpace ℝ (Fin q)} {yz₀ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)}
    (hr : P.IsDualImprovingRay y z) (hyz₀ : yz₀ ∈ P.dualFeasible) : P.dualOptVal = ⊤ := by
  by_contra hnt
  have hlt : P.dualOptVal < ⊤ := lt_top_iff_ne_top.mpr hnt
  have hbot : ⊥ < P.dualOptVal := (EReal.bot_lt_coe _).trans_le (le_dualOptVal_of_mem hyz₀)
  let v : ℝ := P.dualOptVal.toReal
  have hv : P.dualOptVal = (v : EReal) := (EReal.coe_toReal hlt.ne hbot.ne').symm
  let δ : ℝ := -inner ℝ P.b y - inner ℝ P.h z
  have hδ : 0 < δ := hr.1
  let t : ℝ := max 0 ((v - P.dualObj yz₀ + 1) / δ)
  have ht : 0 ≤ t := le_max_left _ _
  let yz₁ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) := (yz₀.1 + t • y, yz₀.2 + t • z)
  have hfeas : yz₁ ∈ P.dualFeasible := by
    refine ⟨?_, ?_⟩
    · have heq : P.c + P.A.adjoint yz₁.1 + P.G.adjoint yz₁.2 =
          (P.c + P.A.adjoint yz₀.1 + P.G.adjoint yz₀.2) + t • (P.A.adjoint y + P.G.adjoint z) := by
        simp only [yz₁, map_add, map_smul, smul_add]; abel
      rw [heq, hyz₀.1, hr.2.1, smul_zero, add_zero]
    · change yz₀.2 + t • z ∈ ProperCone.innerDual (P.K : Set (EuclideanSpace ℝ (Fin q)))
      rw [ProperCone.mem_innerDual]
      intro s hs
      rw [inner_add_right, inner_smul_right]
      exact add_nonneg (hyz₀.2 hs) (mul_nonneg ht (hr.2.2 hs))
  have hle : P.dualObj yz₁ ≤ v := EReal.coe_le_coe_iff.mp (hv ▸ le_dualOptVal_of_mem hfeas)
  have hobj : P.dualObj yz₁ = P.dualObj yz₀ + t * δ := by
    simp only [yz₁, δ, dualObj_apply, inner_add_right, inner_smul_right]; ring
  have hmul : v - P.dualObj yz₀ + 1 ≤ t * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  linarith

/-- Complementary primal–dual solution attaining equal primal and dual objectives. -/
def IsComplementarySolution (P : ConicProgram n p q) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) : Prop :=
  x ∈ P.primalFeasible ∧ (y, z) ∈ P.dualFeasible ∧ P.primalObj x = P.dualObj (y, z)

lemma isComplementarySolution_def (P : ConicProgram n p q) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) :
    P.IsComplementarySolution x y z =
      (x ∈ P.primalFeasible ∧ (y, z) ∈ P.dualFeasible ∧ P.primalObj x = P.dualObj (y, z)) := rfl

@[simp, grind =] lemma isComplementarySolution_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin p)} {z : EuclideanSpace ℝ (Fin q)} :
    P.IsComplementarySolution x y z ↔
      x ∈ P.primalFeasible ∧ (y, z) ∈ P.dualFeasible ∧ P.primalObj x = P.dualObj (y, z) := .rfl

theorem isComplementarySolution_iff_inner_eq_zero {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin p)} {z : EuclideanSpace ℝ (Fin q)} :
    P.IsComplementarySolution x y z ↔
      x ∈ P.primalFeasible ∧ (y, z) ∈ P.dualFeasible ∧ inner ℝ (P.h - P.G x) z = 0 := by
  rw [isComplementarySolution_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun hyz ↦ ?_
  have hgap := primalObj_sub_dualObj_eq_inner hx hyz
  constructor <;> intro h <;> linarith

theorem IsComplementarySolution.isPrimalOptimal_and_isDualOptimal
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)} {z : EuclideanSpace ℝ (Fin q)}
    (hc : P.IsComplementarySolution x y z) :
    P.IsPrimalOptimal x ∧ P.IsDualOptimal (y, z) ∧ P.primalOptVal = P.dualOptVal := by
  rcases hc with ⟨hx, hyz, heq⟩
  have hp : P.IsPrimalOptimal x := ⟨hx, fun x' hx' ↦ heq ▸ dualObj_le_primalObj hx' hyz⟩
  have hd : P.IsDualOptimal (y, z) := ⟨hyz, fun yz' hyz' ↦ heq ▸ dualObj_le_primalObj hx hyz'⟩
  have hval : P.primalOptVal = P.dualOptVal := by
    rw [(isPrimalOptimal_iff_primalOptVal_eq.mp hp).2,
      (isDualOptimal_iff_dualOptVal_eq.mp hd).2, heq]
  exact ⟨hp, hd, hval⟩

end WeakDualityAndCertificates

section SlaterStrongDuality
variable {n p q : ℕ}

private lemma nonneg_of_forall_pos_add {a : ℝ} (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t) : 0 ≤ a := by
  by_contra ha; push Not at ha; linarith [h (-a / 2) (by linarith)]

/-- Primal Slater condition: `∃ x, b - A x = 0 ∧ h - G x ∈ interior K`. -/
def HasPrimalSlater (P : ConicProgram n p q) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin n),
    P.b - P.A x = 0 ∧ P.h - P.G x ∈ interior (P.K : Set (EuclideanSpace ℝ (Fin q)))

lemma hasPrimalSlater_def (P : ConicProgram n p q) :
    P.HasPrimalSlater =
      ∃ x : EuclideanSpace ℝ (Fin n),
        P.b - P.A x = 0 ∧ P.h - P.G x ∈ interior (P.K : Set (EuclideanSpace ℝ (Fin q))) := rfl

@[simp, grind =] lemma hasPrimalSlater_iff {P : ConicProgram n p q} :
    P.HasPrimalSlater ↔
      ∃ x : EuclideanSpace ℝ (Fin n),
        P.b - P.A x = 0 ∧ P.h - P.G x ∈ interior (P.K : Set (EuclideanSpace ℝ (Fin q))) := .rfl

theorem HasPrimalSlater.exists_isDualOptimal_of_bot_lt {P : ConicProgram n p q}
    (hSlater : P.HasPrimalSlater) (hbot : ⊥ < P.primalOptVal) :
    P.dualOptVal = P.primalOptVal ∧ ∃ yz, P.IsDualOptimal yz := by
  obtain ⟨xbar, hAxbar, hsbar⟩ := hSlater
  have hxbar_feas : xbar ∈ P.primalFeasible := ⟨hAxbar, interior_subset hsbar⟩
  have htop : P.primalOptVal < ⊤ :=
    (primalOptVal_le_of_mem hxbar_feas).trans_lt (EReal.coe_lt_top _)
  let v : ℝ := P.primalOptVal.toReal
  have hv : P.primalOptVal = (v : EReal) := (EReal.coe_toReal htop.ne hbot.ne').symm
  have hv_le : ∀ x ∈ P.primalFeasible, v ≤ P.primalObj x := fun x hx ↦
    EReal.coe_le_coe_iff.mp (hv ▸ primalOptVal_le_of_mem hx)
  let F₀ : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := LinearMap.range P.A.toLinearMap
  have hAxbar_eq : P.A xbar = P.b := (sub_eq_zero.mp hAxbar).symm
  let aMap (x : EuclideanSpace ℝ (Fin n)) : F₀ := ⟨P.A (xbar - x), xbar - x, rfl⟩
  have haMap_coe (x : EuclideanSpace ℝ (Fin n)) :
      (aMap x : EuclideanSpace ℝ (Fin p)) = P.b - P.A x := by
    change P.A (xbar - x) = P.b - P.A x; rw [map_sub, hAxbar_eq]
  let H := WithLp 2 (F₀ × WithLp 2 (EuclideanSpace ℝ (Fin q) × ℝ))
  let W : Set H := {w | ∃ (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin q)),
    s ∈ P.K ∧ ∃ t : ℝ, 0 < t ∧
      w = WithLp.toLp 2 (aMap x, WithLp.toLp 2 (P.h - P.G x - s, P.primalObj x - v + t))}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨x₁, s₁, hs₁, t₁, ht₁, rfl⟩ _ ⟨x₂, s₂, hs₂, t₂, ht₂, rfl⟩ α β hα hβ hαβ
    have ht : 0 < α * t₁ + β * t₂ := by
      rcases eq_or_lt_of_le hα with rfl | hα'
      · rw [zero_add] at hαβ; subst hαβ; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hα' ht₁) (mul_nonneg hβ ht₂.le)
    refine ⟨α • x₁ + β • x₂, α • s₁ + β • s₂, P.K.convex hs₁ hs₂ hα hβ hαβ,
      α * t₁ + β * t₂, ht, (WithLp.equiv 2 _).injective (Prod.ext (Subtype.ext ?_)
        ((WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)))⟩
    · change α • (aMap x₁ : EuclideanSpace ℝ (Fin p)) +
        β • (aMap x₂ : EuclideanSpace ℝ (Fin p)) = (aMap (α • x₁ + β • x₂) : _)
      rw [haMap_coe, haMap_coe, haMap_coe, map_add, map_smul, map_smul]
      calc α • (P.b - P.A x₁) + β • (P.b - P.A x₂)
          = (α + β) • P.b - (α • P.A x₁ + β • P.A x₂) := by rw [add_smul, smul_sub, smul_sub]; abel
        _ = P.b - (α • P.A x₁ + β • P.A x₂) := by rw [hαβ, one_smul]
    · change α • (P.h - P.G x₁ - s₁) + β • (P.h - P.G x₂ - s₂) =
        P.h - P.G (α • x₁ + β • x₂) - (α • s₁ + β • s₂)
      rw [map_add, map_smul, map_smul]
      calc α • (P.h - P.G x₁ - s₁) + β • (P.h - P.G x₂ - s₂)
          = (α + β) • P.h - (α • P.G x₁ + β • P.G x₂) - (α • s₁ + β • s₂) := by
            rw [add_smul, smul_sub, smul_sub, smul_sub, smul_sub]; abel
        _ = P.h - (α • P.G x₁ + β • P.G x₂) - (α • s₁ + β • s₂) := by rw [hαβ, one_smul]
    · change α * (P.primalObj x₁ - v + t₁) + β * (P.primalObj x₂ - v + t₂) =
        P.primalObj (α • x₁ + β • x₂) - v + (α * t₁ + β * t₂)
      simp only [primalObj_apply, inner_add_right, inner_smul_right]
      calc α * (inner ℝ P.c x₁ - v + t₁) + β * (inner ℝ P.c x₂ - v + t₂)
          = α * inner ℝ P.c x₁ + β * inner ℝ P.c x₂ - (α + β) * v + (α * t₁ + β * t₂) := by ring
        _ = α * inner ℝ P.c x₁ + β * inner ℝ P.c x₂ - v + (α * t₁ + β * t₂) := by rw [hαβ, one_mul]
  have hW_ne : W.Nonempty := ⟨_, xbar, P.h - P.G xbar, interior_subset hsbar, 1, zero_lt_one, rfl⟩
  have h0_notMem : (0 : H) ∉ W := by
    rintro ⟨x, s, hs, t, ht, heq⟩
    have h1 : (aMap x : EuclideanSpace ℝ (Fin p)) = 0 :=
      congrArg Subtype.val (congrArg (fun w : H ↦ w.fst) heq.symm)
    have h2 : P.h - P.G x - s = 0 := congrArg (fun w : H ↦ w.snd.fst) heq.symm
    have h3 : P.primalObj x - v + t = 0 := congrArg (fun w : H ↦ w.snd.snd) heq.symm
    rw [haMap_coe] at h1; rw [sub_eq_zero] at h2
    linarith [hv_le x ⟨h1, h2.symm ▸ hs⟩]
  obtain ⟨u, hu0, huW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_notMem
  let y₀ : F₀ := u.fst
  let z₀ : EuclideanSpace ℝ (Fin q) := u.snd.fst
  let μ : ℝ := u.snd.snd
  have hne : (y₀ : EuclideanSpace ℝ (Fin p)) ≠ 0 ∨ z₀ ≠ 0 ∨ μ ≠ 0 := by
    by_contra h0; push Not at h0
    exact hu0 ((WithLp.equiv 2 _).injective
      (Prod.ext (Subtype.ext h0.1) ((WithLp.equiv 2 _).injective (Prod.ext h0.2.1 h0.2.2))))
  have hsep (x : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin q)} (hs : s ∈ P.K)
      {t : ℝ} (ht : 0 < t) :
      0 ≤ inner ℝ (y₀ : EuclideanSpace ℝ (Fin p)) (P.b - P.A x) +
        inner ℝ z₀ (P.h - P.G x - s) + μ * (P.primalObj x - v + t) := by
    have hle := huW _ ⟨x, s, hs, t, ht, rfl⟩
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hle
    simpa [y₀, z₀, μ, Submodule.coe_inner, haMap_coe, RCLike.inner_apply, mul_comm, add_assoc]
      using hle
  have hμ_nonneg : 0 ≤ μ := by
    by_contra hneg; push Not at hneg
    let t : ℝ := |P.primalObj xbar - v| + 1
    have hle := hsep xbar (interior_subset hsbar) (show 0 < t by positivity)
    rw [hAxbar, inner_zero_right, zero_add, sub_self, inner_zero_right, zero_add] at hle
    have h1 : 1 ≤ P.primalObj xbar - v + t := by
      have habs : -(P.primalObj xbar - v) ≤ |P.primalObj xbar - v| := neg_le_abs _
      have ht_def : t = |P.primalObj xbar - v| + 1 := rfl
      linarith
    have hmul : μ * (P.primalObj xbar - v + t) < 0 :=
      mul_neg_of_neg_of_pos hneg (lt_of_lt_of_le zero_lt_one h1)
    linarith
  have hμ_pos : 0 < μ := by
    refine lt_of_le_of_ne hμ_nonneg fun h0 ↦ ?_
    have hμ0 : μ = 0 := h0.symm
    have hnz_dual : -z₀ ∈ ProperCone.innerDual (P.K : Set _) := by
      rw [ProperCone.mem_innerDual]; intro s hs
      by_contra hlt; push Not at hlt
      rw [inner_neg_right, Left.neg_neg_iff] at hlt
      let R : ℝ := (|inner ℝ z₀ (P.h - P.G xbar)| + 1) / inner ℝ s z₀
      have hR : 0 < R := div_pos (by positivity) hlt
      have hle := hsep xbar (P.K.smul_mem hs hR.le) zero_lt_one
      rw [hAxbar, inner_zero_right, zero_add, hμ0, zero_mul, add_zero, inner_sub_right,
        inner_smul_right, real_inner_comm s z₀] at hle
      have hmul : R * inner ℝ s z₀ = |inner ℝ z₀ (P.h - P.G xbar)| + 1 := div_mul_cancel₀ _ hlt.ne'
      linarith [le_abs_self (inner ℝ z₀ (P.h - P.G xbar))]
    have hz₀_eq : z₀ = 0 := by
      by_contra hz₀_ne
      have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hsbar hnz_dual
        (neg_ne_zero.mpr hz₀_ne)
      have hle := hsep xbar P.K.zero_mem zero_lt_one
      rw [hAxbar, inner_zero_right, zero_add, sub_zero, hμ0, zero_mul, add_zero] at hle
      rw [inner_neg_right, real_inner_comm] at hpos; linarith
    have hy₀_ne : (y₀ : EuclideanSpace ℝ (Fin p)) ≠ 0 :=
      hne.resolve_right (not_or.mpr ⟨not_not.mpr hz₀_eq, not_not.mpr hμ0⟩)
    obtain ⟨d, hd⟩ := y₀.2
    have hle := hsep (xbar + d) P.K.zero_mem zero_lt_one
    have hAd : P.A d = (y₀ : EuclideanSpace ℝ (Fin p)) := hd
    have hb_sub : P.b - P.A (xbar + d) = -(y₀ : EuclideanSpace ℝ (Fin p)) := by
      rw [map_add, hAxbar_eq, hAd]; abel
    rw [hb_sub, hz₀_eq, inner_zero_left, add_zero, hμ0, zero_mul, add_zero, inner_neg_right,
      real_inner_self_eq_norm_sq] at hle
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hy₀_ne)]
  let ystar : EuclideanSpace ℝ (Fin p) := -(μ⁻¹ • (y₀ : EuclideanSpace ℝ (Fin p)))
  let zstar : EuclideanSpace ℝ (Fin q) := -(μ⁻¹ • z₀)
  have hmain (x : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin q)} (hs : s ∈ P.K) :
      0 ≤ inner ℝ (P.c + P.A.adjoint ystar + P.G.adjoint zstar) x +
        inner ℝ s zstar + P.dualObj (ystar, zstar) - v := by
    refine nonneg_of_forall_pos_add fun t ht ↦ ?_
    have hle := mul_nonneg (inv_nonneg.mpr hμ_pos.le) (hsep x hs ht)
    have h_ident :
        μ⁻¹ * (inner ℝ (y₀ : EuclideanSpace ℝ (Fin p)) (P.b - P.A x) +
          inner ℝ z₀ (P.h - P.G x - s) + μ * (P.primalObj x - v + t)) =
        inner ℝ (P.c + P.A.adjoint ystar + P.G.adjoint zstar) x +
          inner ℝ s zstar + P.dualObj (ystar, zstar) - v + t := by
      have hy : μ⁻¹ * inner ℝ (y₀ : EuclideanSpace ℝ (Fin p)) (P.b - P.A x) =
          -inner ℝ P.b ystar + inner ℝ (P.A.adjoint ystar) x := by
        simp only [ystar, ContinuousLinearMap.adjoint_inner_left, inner_sub_right, inner_neg_left,
          inner_neg_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        rw [real_inner_comm P.b]; ring
      have hz : μ⁻¹ * inner ℝ z₀ (P.h - P.G x - s) =
          -inner ℝ P.h zstar + inner ℝ (P.G.adjoint zstar) x + inner ℝ s zstar := by
        simp only [zstar, ContinuousLinearMap.adjoint_inner_left, inner_sub_right, inner_neg_left,
          inner_neg_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        rw [real_inner_comm P.h, real_inner_comm s]; ring
      have hμt : μ⁻¹ * (μ * (P.primalObj x - v + t)) = inner ℝ P.c x - v + t := by
        have hne' := hμ_pos.ne'; rw [primalObj_apply, ← mul_assoc, inv_mul_cancel₀ hne', one_mul]
      rw [mul_add, mul_add, hy, hz, hμt, dualObj_apply, inner_add_left, inner_add_left]
      ring
    rwa [h_ident] at hle
  have hdual_eq : P.c + P.A.adjoint ystar + P.G.adjoint zstar = 0 := by
    let g := P.c + P.A.adjoint ystar + P.G.adjoint zstar
    by_contra hg
    have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    let R : ℝ := (|P.dualObj (ystar, zstar) - v| + 1) / ‖g‖ ^ 2
    have hle := hmain (-R • g) P.K.zero_mem
    have hneg : inner ℝ g (-R • g) = -(R * ‖g‖ ^ 2) := by
      rw [inner_smul_right, neg_mul, real_inner_self_eq_norm_sq]
    rw [inner_zero_left, add_zero, show inner ℝ (P.c + P.A.adjoint ystar + P.G.adjoint zstar)
      (-R • g) = inner ℝ g (-R • g) from rfl, hneg, div_mul_cancel₀ _ hgn.ne'] at hle
    linarith [le_abs_self (P.dualObj (ystar, zstar) - v)]
  have hz_dual : zstar ∈ ProperCone.innerDual (P.K : Set _) := by
    rw [ProperCone.mem_innerDual]; intro s hs
    by_contra hlt; push Not at hlt
    let R : ℝ := (|P.dualObj (ystar, zstar) - v| + 1) / (-inner ℝ s zstar)
    have hR : 0 < R := div_pos (by positivity) (neg_pos.mpr hlt)
    have hle := hmain 0 (P.K.smul_mem hs hR.le)
    rw [inner_zero_right, zero_add, inner_smul_left, RCLike.conj_to_real] at hle
    have hmul : R * inner ℝ s zstar = -(|P.dualObj (ystar, zstar) - v| + 1) := by
      have hne' : inner ℝ s zstar ≠ 0 := hlt.ne
      dsimp [R]; field_simp
    linarith [le_abs_self (P.dualObj (ystar, zstar) - v)]
  have hfeas : (ystar, zstar) ∈ P.dualFeasible := ⟨hdual_eq, hz_dual⟩
  have hv_le_dual : v ≤ P.dualObj (ystar, zstar) := by
    have h0 := hmain 0 P.K.zero_mem
    rw [inner_zero_right, inner_zero_left, zero_add, zero_add] at h0; linarith
  have heq_opt : P.dualOptVal = P.primalOptVal :=
    le_antisymm P.dualOptVal_le_primalOptVal
      ((hv ▸ EReal.coe_le_coe_iff.mpr hv_le_dual).trans (le_dualOptVal_of_mem hfeas))
  have hdual_le : P.dualOptVal ≤ (P.dualObj (ystar, zstar) : EReal) := by
    rw [heq_opt, hv]; exact EReal.coe_le_coe_iff.mpr hv_le_dual
  have hopt : P.IsDualOptimal (ystar, zstar) :=
    isDualOptimal_iff_dualOptVal_eq.mpr ⟨hfeas, le_antisymm hdual_le (le_dualOptVal_of_mem hfeas)⟩
  exact ⟨heq_opt, (ystar, zstar), hopt⟩

theorem HasPrimalSlater.dualOptVal_eq_primalOptVal {P : ConicProgram n p q}
    (hSlater : P.HasPrimalSlater) : P.dualOptVal = P.primalOptVal := by
  rcases eq_bot_or_bot_lt P.primalOptVal with hbot | hfin
  · exact le_antisymm P.dualOptVal_le_primalOptVal (hbot ▸ bot_le)
  · exact (hSlater.exists_isDualOptimal_of_bot_lt hfin).1

theorem slater_strong_duality {P : ConicProgram n p q}
    (hSlater : ∃ x, P.b - P.A x = 0 ∧ P.h - P.G x ∈ interior (P.K : Set _))
    (hDual : P.dualFeasible.Nonempty) :
    P.dualOptVal = P.primalOptVal ∧ ∃ yz, P.IsDualOptimal yz := by
  obtain ⟨yz₀, hyz₀⟩ := hDual
  have hbot : ⊥ < P.primalOptVal :=
    (EReal.bot_lt_coe _).trans_le ((le_dualOptVal_of_mem hyz₀).trans P.dualOptVal_le_primalOptVal)
  exact HasPrimalSlater.exists_isDualOptimal_of_bot_lt hSlater hbot

end SlaterStrongDuality
end ConicProgram

/-! ### 2. Natural-to-extended formulation substitution bridge -/

/-- Extended formulation of `K : ProperCone ℝ (EuclideanSpace ℝ (Fin q))` with `nAux` auxiliary
variables, `pAux` equalities, and target cone `KBar` in `ℝ^qBar`. -/
structure ExtendedFormulation {q : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (nAux pAux qBar : ℕ) where
  /-- Linear equality map on natural slack `s : ℝ^q`. -/
  C : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin pAux)
  /-- Linear equality map on auxiliary variables `u : ℝ^nAux`. -/
  D : EuclideanSpace ℝ (Fin nAux) →L[ℝ] EuclideanSpace ℝ (Fin pAux)
  /-- Constant offset vector in target cone space `ℝ^qBar`. -/
  H₀ : EuclideanSpace ℝ (Fin qBar)
  /-- Linear conic map on natural slack `s : ℝ^q`. -/
  Hs : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin qBar)
  /-- Linear conic map on auxiliary variables `u : ℝ^nAux`. -/
  Hu : EuclideanSpace ℝ (Fin nAux) →L[ℝ] EuclideanSpace ℝ (Fin qBar)
  /-- Target standard proper cone $\bar{\mathcal{K}} \subset \mathbb{R}^{\bar{q}}$. -/
  KBar : ProperCone ℝ (EuclideanSpace ℝ (Fin qBar))
  /-- Exact projection equivalence between $s \in \mathcal{K}$ and auxiliary existence. -/
  equiv_iff : ∀ s : EuclideanSpace ℝ (Fin q),
    s ∈ K ↔ ∃ u : EuclideanSpace ℝ (Fin nAux), C s + D u = 0 ∧ H₀ + Hs s + Hu u ∈ KBar

namespace ExtendedFormulation

/-- Trivial identity extended formulation with zero auxiliary variables or equalities. -/
def refl {q : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin q))) : ExtendedFormulation K 0 0 q where
  C := 0; D := 0; H₀ := 0
  Hs := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin q))
  Hu := 0; KBar := K
  equiv_iff s := ⟨fun hs ↦ ⟨0, by simp, by simpa using hs⟩, fun ⟨_, _, hs⟩ ↦ by simpa using hs⟩

/-- Explicit slack extended formulation introducing `u = s` with `q` equalities. -/
def slack {q : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin q))) : ExtendedFormulation K q q q where
  C := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin q))
  D := -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin q))
  H₀ := 0; Hs := 0
  Hu := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin q))
  KBar := K
  equiv_iff s := by
    refine ⟨fun hs ↦ ⟨s, by simp, by simpa using hs⟩, fun ⟨u, hsu, hu⟩ ↦ ?_⟩
    have heq : s = u := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hsu)
    simpa [heq] using hu

end ExtendedFormulation

namespace ConicProgram

/-- Substitutes `s = P.h - P.G x` into an `ExtendedFormulation` of `P.K`. -/
noncomputable def toExtended {n p q nAux pAux qBar : ℕ} (P : ConicProgram n p q)
    (ef : ExtendedFormulation P.K nAux pAux qBar) :
    ConicProgram (n + nAux) (p + pAux) qBar where
  c := appendVec P.c 0
  A := appendCLM (P.A.comp (leftVecCLM n nAux))
    ((ef.C.comp (P.G.comp (leftVecCLM n nAux))) - ef.D.comp (rightVecCLM n nAux))
  b := appendVec P.b (ef.C P.h)
  G := (ef.Hs.comp (P.G.comp (leftVecCLM n nAux))) - ef.Hu.comp (rightVecCLM n nAux)
  h := ef.H₀ + ef.Hs P.h
  K := ef.KBar

theorem primalObj_toExtended {n p q nAux pAux qBar : ℕ} (P : ConicProgram n p q)
    (ef : ExtendedFormulation P.K nAux pAux qBar)
    (xu : EuclideanSpace ℝ (Fin (n + nAux))) :
    (P.toExtended ef).primalObj xu = P.primalObj (leftVec xu) := by
  rw [← appendVec_leftVec_rightVec xu]
  simp only [toExtended, primalObj_apply]
  rw [inner_appendVec, inner_zero_left, add_zero, leftVec_appendVec]

theorem appendVec_mem_primalFeasible_toExtended_iff {n p q nAux pAux qBar : ℕ}
    (P : ConicProgram n p q) (ef : ExtendedFormulation P.K nAux pAux qBar)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin nAux)) :
    appendVec x u ∈ (P.toExtended ef).primalFeasible ↔
      P.b - P.A x = 0 ∧ ef.C (P.h - P.G x) + ef.D u = 0 ∧
        ef.H₀ + ef.Hs (P.h - P.G x) + ef.Hu u ∈ ef.KBar := by
  rw [mem_primalFeasible_iff]
  simp only [toExtended, appendCLM_apply, sub_apply, ContinuousLinearMap.comp_apply,
    leftVecCLM_apply, rightVecCLM_apply, leftVec_appendVec, rightVec_appendVec,
    ← appendVec_sub, appendVec_eq_zero_iff]
  have heq : ef.C P.h - (ef.C (P.G x) - ef.D u) = ef.C (P.h - P.G x) + ef.D u := by
    rw [map_sub]; abel
  have hcone : ef.H₀ + ef.Hs P.h - (ef.Hs (P.G x) - ef.Hu u) =
      ef.H₀ + ef.Hs (P.h - P.G x) + ef.Hu u := by
    rw [map_sub]; abel
  rw [heq, hcone, and_assoc]

theorem mem_primalFeasible_iff_toExtended {n p q nAux pAux qBar : ℕ}
    (P : ConicProgram n p q) (ef : ExtendedFormulation P.K nAux pAux qBar)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.primalFeasible ↔
      ∃ u : EuclideanSpace ℝ (Fin nAux), appendVec x u ∈ (P.toExtended ef).primalFeasible := by
  rw [mem_primalFeasible_iff, ef.equiv_iff (P.h - P.G x)]
  simp only [appendVec_mem_primalFeasible_toExtended_iff]
  exact ⟨fun ⟨hb, u, hC, hH⟩ ↦ ⟨u, hb, hC, hH⟩, fun ⟨u, hb, hC, hH⟩ ↦ ⟨hb, u, hC, hH⟩⟩

@[simp] theorem primalOptVal_toExtended {n p q nAux pAux qBar : ℕ}
    (P : ConicProgram n p q) (ef : ExtendedFormulation P.K nAux pAux qBar) :
    (P.toExtended ef).primalOptVal = P.primalOptVal := by
  rw [primalOptVal_def, primalOptVal_def]
  congr 1; ext val; simp only [Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨xu, hxu, rfl⟩
    refine ⟨leftVec xu, ?_, by rw [primalObj_toExtended P ef xu]⟩
    rw [mem_primalFeasible_iff_toExtended P ef]
    exact ⟨rightVec xu, by simpa using hxu⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hxu⟩ := (mem_primalFeasible_iff_toExtended P ef x).mp hx
    exact ⟨appendVec x u, hxu, by rw [primalObj_toExtended P ef (appendVec x u), leftVec_appendVec]⟩

end ConicProgram

/-! ### 3. Numerical convergence residual check and concrete complementary benchmark -/

/-- Coordinatewise $\ell_\infty$ norm $\max_i |v_i|$ on `EuclideanSpace ℝ (Fin m)` (`0` at `m=0`).
-/
noncomputable def linfNormVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : ℝ := ⨆ i : Fin m, |v i|
lemma linfNormVec_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    linfNormVec v = ⨆ i : Fin m, |v i| := rfl

theorem linfNormVec_nonneg {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : 0 ≤ linfNormVec v :=
  Real.iSup_nonneg fun i ↦ abs_nonneg (v i)

theorem abs_apply_le_linfNormVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |v i| ≤ linfNormVec v := le_ciSup (Set.finite_range (fun j : Fin m ↦ |v j|)).bddAbove i

theorem linfNormVec_le_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 ≤ r) :
    linfNormVec v ≤ r ↔ ∀ i : Fin m, |v i| ≤ r :=
  ⟨fun h i ↦ (abs_apply_le_linfNormVec v i).trans h, fun h ↦ Real.iSup_le h hr⟩

@[simp] lemma linfNormVec_zero (m : ℕ) : linfNormVec (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  le_antisymm ((linfNormVec_le_iff le_rfl).mpr fun i ↦ by simp) (linfNormVec_nonneg _)

@[simp] theorem linfNormVec_eq_zero_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} :
    linfNormVec v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by simp [hv]⟩
  ext i; exact abs_nonpos_iff.mp ((linfNormVec_le_iff le_rfl).mp h.le i)

@[simp] lemma linfNormVec_neg {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    linfNormVec (-v) = linfNormVec v := by simp [linfNormVec_def]

theorem linfNormVec_add_le {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    linfNormVec (u + v) ≤ linfNormVec u + linfNormVec v :=
  (linfNormVec_le_iff (add_nonneg (linfNormVec_nonneg u) (linfNormVec_nonneg v))).mpr fun i ↦
    (abs_add_le (u i) (v i)).trans
      (add_le_add (abs_apply_le_linfNormVec u i) (abs_apply_le_linfNormVec v i))

/-- Relative optimality-certificate residual $\epsilon$ (`eq:convcheck`). -/
noncomputable def convResidual {n p q : ℕ} (P : ConicProgram n p q)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p))
    (z s : EuclideanSpace ℝ (Fin q)) : ℝ :=
  max
    (max
      (linfNormVec (P.A.adjoint y + P.G.adjoint z + P.c) / (1 + linfNormVec P.c))
      (linfNormVec (-P.A x + P.b) / (1 + linfNormVec P.b)))
    (max
      (linfNormVec (-P.G x + P.h - s) / (1 + linfNormVec P.h))
      (|inner ℝ P.c x + inner ℝ P.b y + inner ℝ P.h z| /
        (1 + |inner ℝ P.b y + inner ℝ P.h z|)))

lemma convResidual_def {n p q : ℕ} (P : ConicProgram n p q)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p))
    (z s : EuclideanSpace ℝ (Fin q)) :
    convResidual P x y z s =
      max
        (max
          (linfNormVec (P.A.adjoint y + P.G.adjoint z + P.c) / (1 + linfNormVec P.c))
          (linfNormVec (-P.A x + P.b) / (1 + linfNormVec P.b)))
        (max
          (linfNormVec (-P.G x + P.h - s) / (1 + linfNormVec P.h))
          (|inner ℝ P.c x + inner ℝ P.b y + inner ℝ P.h z| /
            (1 + |inner ℝ P.b y + inner ℝ P.h z|))) := rfl

theorem convResidual_nonneg {n p q : ℕ} (P : ConicProgram n p q)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p))
    (z s : EuclideanSpace ℝ (Fin q)) : 0 ≤ convResidual P x y z s := by
  have hc : 0 < 1 + linfNormVec P.c := by linarith [linfNormVec_nonneg P.c]
  exact (div_nonneg (linfNormVec_nonneg _) hc.le).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem bounds_of_convResidual_le {n p q : ℕ} {P : ConicProgram n p q}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    {z s : EuclideanSpace ℝ (Fin q)} {ε : ℝ}
    (hε : convResidual P x y z s ≤ ε) :
    linfNormVec (P.A.adjoint y + P.G.adjoint z + P.c) ≤ ε * (1 + linfNormVec P.c) ∧
      linfNormVec (-P.A x + P.b) ≤ ε * (1 + linfNormVec P.b) ∧
      linfNormVec (-P.G x + P.h - s) ≤ ε * (1 + linfNormVec P.h) ∧
      |P.primalObj x - P.dualObj (y, z)| ≤ ε * (1 + |P.dualObj (y, z)|) := by
  rw [convResidual_def, max_le_iff, max_le_iff, max_le_iff] at hε
  rcases hε with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hc : 0 < 1 + linfNormVec P.c := by linarith [linfNormVec_nonneg P.c]
  have hb : 0 < 1 + linfNormVec P.b := by linarith [linfNormVec_nonneg P.b]
  have hh : 0 < 1 + linfNormVec P.h := by linarith [linfNormVec_nonneg P.h]
  have hd : 0 < 1 + |inner ℝ P.b y + inner ℝ P.h z| := by positivity
  have hgap : P.primalObj x - P.dualObj (y, z) =
      inner ℝ P.c x + inner ℝ P.b y + inner ℝ P.h z := by
    simp only [ConicProgram.primalObj_apply, ConicProgram.dualObj_apply]; ring
  have hd_abs : |P.dualObj (y, z)| = |inner ℝ P.b y + inner ℝ P.h z| := by
    rw [ConicProgram.dualObj_apply,
      show -inner ℝ P.b y - inner ℝ P.h z = -(inner ℝ P.b y + inner ℝ P.h z) by ring, abs_neg]
  exact ⟨(div_le_iff₀ hc).mp h1, (div_le_iff₀ hb).mp h2, (div_le_iff₀ hh).mp h3,
    by rw [hgap, hd_abs]; exact (div_le_iff₀ hd).mp h4⟩

theorem convResidual_eq_zero_iff {n p q : ℕ} {P : ConicProgram n p q}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    {z s : EuclideanSpace ℝ (Fin q)}
    (hs : s ∈ P.K) (hz : z ∈ ProperCone.innerDual (P.K : Set (EuclideanSpace ℝ (Fin q)))) :
    convResidual P x y z s = 0 ↔ s = P.h - P.G x ∧ P.IsComplementarySolution x y z := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := bounds_of_convResidual_le h0.le
    rw [zero_mul] at h1 h2 h3 h4
    have e1 := linfNormVec_eq_zero_iff.mp (le_antisymm h1 (linfNormVec_nonneg _))
    have e2 := linfNormVec_eq_zero_iff.mp (le_antisymm h2 (linfNormVec_nonneg _))
    have e3 := linfNormVec_eq_zero_iff.mp (le_antisymm h3 (linfNormVec_nonneg _))
    have e4 : P.primalObj x = P.dualObj (y, z) := sub_eq_zero.mp (abs_nonpos_iff.mp h4)
    have hs_eq : s = P.h - P.G x := by
      have hsub := sub_eq_zero.mp e3
      calc s = -P.G x + P.h := hsub.symm
        _ = P.h - P.G x := by abel
    have hb_eq : P.b - P.A x = 0 := by
      calc P.b - P.A x = -P.A x + P.b := by abel
        _ = 0 := e2
    have hc_eq : P.c + P.A.adjoint y + P.G.adjoint z = 0 := by
      calc P.c + P.A.adjoint y + P.G.adjoint z = P.A.adjoint y + P.G.adjoint z + P.c := by abel
        _ = 0 := e1
    exact ⟨hs_eq, ⟨hb_eq, hs_eq ▸ hs⟩, ⟨hc_eq, hz⟩, e4⟩
  · rintro ⟨rfl, ⟨hb, _⟩, ⟨hc, _⟩, hobj⟩
    have e1 : P.A.adjoint y + P.G.adjoint z + P.c = 0 := by
      calc P.A.adjoint y + P.G.adjoint z + P.c = P.c + P.A.adjoint y + P.G.adjoint z := by abel
        _ = 0 := hc
    have e2 : -P.A x + P.b = 0 := by
      calc -P.A x + P.b = P.b - P.A x := by abel
        _ = 0 := hb
    have e3 : -P.G x + P.h - (P.h - P.G x) = 0 := by abel
    have e4 : inner ℝ P.c x + inner ℝ P.b y + inner ℝ P.h z = 0 := by
      simp only [ConicProgram.primalObj_apply, ConicProgram.dualObj_apply] at hobj; linarith
    simp [convResidual_def, e1, e2, e3, e4]

/-- Relative objective difference $\tilde{\epsilon} = |g_1 - g_2| / (1 + \max(|g_1|, |g_2|))$. -/
noncomputable def relObjDiff (g₁ g₂ : ℝ) : ℝ := |g₁ - g₂| / (1 + max |g₁| |g₂|)
lemma relObjDiff_def (g₁ g₂ : ℝ) : relObjDiff g₁ g₂ = |g₁ - g₂| / (1 + max |g₁| |g₂|) := rfl
@[simp, grind =] lemma relObjDiff_apply (g₁ g₂ : ℝ) :
    relObjDiff g₁ g₂ = |g₁ - g₂| / (1 + max |g₁| |g₂|) := rfl
theorem relObjDiff_nonneg (g₁ g₂ : ℝ) : 0 ≤ relObjDiff g₁ g₂ :=
  div_nonneg (abs_nonneg _) (by positivity)
theorem relObjDiff_comm (g₁ g₂ : ℝ) : relObjDiff g₁ g₂ = relObjDiff g₂ g₁ := by
  simp only [relObjDiff_apply, abs_sub_comm, max_comm]
lemma relObjDiff_self (g : ℝ) : relObjDiff g g = 0 := by simp [relObjDiff_apply]
theorem relObjDiff_eq_zero_iff {g₁ g₂ : ℝ} : relObjDiff g₁ g₂ = 0 ↔ g₁ = g₂ := by
  have hden : 0 < 1 + max |g₁| |g₂| := by positivity
  rw [relObjDiff_apply, div_eq_zero_iff, or_iff_left hden.ne', abs_eq_zero, sub_eq_zero]
theorem abs_sub_le_of_relObjDiff_le {g₁ g₂ ε : ℝ} (h : relObjDiff g₁ g₂ ≤ ε) :
    |g₁ - g₂| ≤ ε * (1 + max |g₁| |g₂|) := (div_le_iff₀ (by positivity)).mp h

/-- Coordinate-sum continuous linear map `(x₀, x₁) ↦ x₀ + x₁` on `ℝ^2`. -/
noncomputable def sumTwoCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 0 + x 1)
      map_add' := fun x y ↦ by ext i; simp; ring
      map_smul' := fun c x ↦ by ext i; simp; ring }

lemma sumTwoCLM_adjoint_apply (y : EuclideanSpace ℝ (Fin 1)) :
    sumTwoCLM.adjoint y = WithLp.toLp 2 (fun _ ↦ y 0) := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [sumTwoCLM, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Non-degenerate simplex benchmark `ConicProgram 2 1 2`:
$\min x_0 + 2 x_1$ s.t. $x_0 + x_1 = 1$, $x \in \mathbb{R}_{\ge 0}^2$. -/
noncomputable def exampleProgram : ConicProgram 2 1 2 where
  c := WithLp.toLp 2 ![1, 2]
  A := sumTwoCLM
  b := WithLp.toLp 2 (fun _ ↦ 1)
  G := -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  h := 0
  K := ProperCone.nonnegOrthant (Fin 2)

theorem exampleProgram_complementary_and_convResidual_zero :
    exampleProgram.HasPrimalSlater ∧
      exampleProgram.IsComplementarySolution
        (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 (fun _ ↦ -1)) (WithLp.toLp 2 ![0, 1]) ∧
      convResidual exampleProgram
        (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 (fun _ ↦ -1)) (WithLp.toLp 2 ![0, 1])
        (WithLp.toLp 2 ![1, 0]) = 0 ∧
      exampleProgram.primalOptVal = (1 : EReal) ∧
      exampleProgram.dualOptVal = (1 : EReal) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hSlater : exampleProgram.HasPrimalSlater := by
    refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], ?_, ?_⟩
    · ext i; simp [exampleProgram, sumTwoCLM]; ring
    · change exampleProgram.h - exampleProgram.G (WithLp.toLp 2 ![1 / 2, 1 / 2]) ∈
        interior (ProperCone.nonnegOrthant (Fin 2) : Set _)
      rw [ProperCone.mem_interior_nonnegOrthant_iff, Fin.forall_fin_two]
      simp [exampleProgram]
  have hfeasP : x₀ ∈ exampleProgram.primalFeasible := by
    refine ⟨?_, ?_⟩
    · ext i; simp [exampleProgram, sumTwoCLM, x₀]
    · change exampleProgram.h - exampleProgram.G x₀ ∈ ProperCone.nonnegOrthant (Fin 2)
      rw [ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two]
      simp [exampleProgram, x₀]
  have hz_dual : z₀ ∈ ProperCone.innerDual (exampleProgram.K : Set _) := by
    change z₀ ∈ ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 2) : Set _)
    rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
      ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two]
    simp [z₀]
  have hfeasD : (y₀, z₀) ∈ exampleProgram.dualFeasible := by
    refine ⟨?_, hz_dual⟩
    ext i
    simp only [exampleProgram, ContinuousLinearMap.adjoint_id, map_neg, neg_apply,
      ContinuousLinearMap.coe_id', id_eq, sumTwoCLM_adjoint_apply, PiLp.add_apply,
      PiLp.neg_apply, PiLp.zero_apply]
    fin_cases i
    · simp [y₀, z₀]
    · simp [y₀, z₀]; ring
  have hobj : exampleProgram.primalObj x₀ = exampleProgram.dualObj (y₀, z₀) := by
    simp [exampleProgram, ConicProgram.primalObj_apply, ConicProgram.dualObj_apply,
      PiLp.inner_apply, Fin.sum_univ_two, x₀, y₀, z₀]
  have hcomp : exampleProgram.IsComplementarySolution x₀ y₀ z₀ := ⟨hfeasP, hfeasD, hobj⟩
  have hs_mem : x₀ ∈ exampleProgram.K := by
    change x₀ ∈ ProperCone.nonnegOrthant (Fin 2)
    rw [ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two]
    simp [x₀]
  have hs_eq : x₀ = exampleProgram.h - exampleProgram.G x₀ := by
    ext i; fin_cases i; all_goals simp [exampleProgram, x₀]
  have hconv : convResidual exampleProgram x₀ y₀ z₀ x₀ = 0 :=
    (convResidual_eq_zero_iff hs_mem hz_dual).mpr ⟨hs_eq, hcomp⟩
  obtain ⟨hpOpt, hdOpt, hval⟩ := hcomp.isPrimalOptimal_and_isDualOptimal
  have hpVal : exampleProgram.primalOptVal = (1 : EReal) := by
    rw [(ConicProgram.isPrimalOptimal_iff_primalOptVal_eq.mp hpOpt).2]
    have h1 : exampleProgram.primalObj x₀ = 1 := by
      simp [exampleProgram, ConicProgram.primalObj_apply, PiLp.inner_apply, Fin.sum_univ_two, x₀]
    rw [h1]; rfl
  exact ⟨hSlater, hcomp, hconv, hpVal, hval.symm.trans hpVal⟩

end Papers.arxiv_2005_01136
