

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshihiro Kanno, "Exploiting Lagrange
   duality for topology optimization with frictionless unilateral contact", arXiv:2011.07732v1,
   https://arxiv.org/abs/2011.07732v1, DOI: https://doi.org/10.1007/s13160-019-00375-1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations

import Mathlib.Analysis.Normed.Lp.ProdLp
import TauCeti.Data.EReal.Operations

/-!
# Contact Topology Optimization Definitions and Conic Reformulations

Shared mathematical definitions, canonical carriers, objective/feasible-set APIs, and rotated
second-order cone bridges for truss and continuum topology optimization under frictionless
unilateral contact conditions:

1. **Rotated second-order cones (`\mathcal{K}^n`)**: `Papers.arxiv_2011_07732.isRotatedSOC`,
   `Papers.arxiv_2011_07732.rotatedCone`, and exact equivalences with both
   `ProperCone.rotatedSecondOrderCone` and `ProperCone.secondOrderCone`.
2. **Truss unilateral contact setting**: `ContactTruss`, compatibility elongation, tangent
   stiffness matrix `ContactTruss.stiffness`, non-penetration constraint, extended-real
   compliance `ContactTruss.compliance`, volume-constrained design problem, complementary energy,
   Lagrangian `ContactTruss.trussLagrangian`, repaired dual compliance & SOCP problems (`0 ≤ w e`),
   and unguarded counterparts corresponding literally to the source statements.
3. **Perturbation & saddle formulations**: design polytope `ContactTruss.designSet`, perturbation
   function `ContactTruss.perturbation`, `compatNonPenetratingSet`, minimax QP/LP formulations,
   and extended-real dual functional `ContactTruss.psiDual`.
4. **Continuum SIMP + density filter setting**: `ContinuumBody` (over symmetric positive
   definite `5 × 5` constitutive tensor `Matrix.PosDefMatrix (Fin 5)`), `DensityFilter`,
   element/global stiffness, Dirichlet + unilateral contact
   compliance, repaired dual compliance & filtered topology problems, unguarded counterparts, and
   sequential SOCP linearization constraint `ContinuumBody.LinearizedSOCPFeasible`.

## Main declarations

- `Papers.arxiv_2011_07732.isRotatedSOC`, `Papers.arxiv_2011_07732.rotatedCone`,
  `Papers.arxiv_2011_07732.isRotatedSOC_iff_mem_rotatedSecondOrderCone`,
  `Papers.arxiv_2011_07732.isRotatedSOC_iff_mem_secondOrderCone`.
- `ContactTruss` (under `Papers.arxiv_2011_07732`): `stiffness`, `compliance`, `designPrimalVal`,
  `complementaryCompliance`, `trussLagrangian`, `trussDualVal`, `trussSOCPVal`, `hatLagrangian`,
  `notRecommendedVal`, `invStiffnessVal`, `perturbation`, `lpFormVal`, `qpBetaFormVal`, `psiDual`.
- `ContinuumBody` & `DensityFilter` (under `Papers.arxiv_2011_07732`):
  `DensityFilter.PrimalFeasible`,
  `elemStiffness`, `stiffness`, `compliance`, `continuumDualVal`, `topologyPrimalVal`,
  `contactTopologyVal`,
  `Papers.arxiv_2011_07732.ContinuumBody.simpLinearizedFactor`,
  `Papers.arxiv_2011_07732.ContinuumBody.LinearizedSOCPFeasible`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2011.07732v1`):
- Section 1 (`\mathcal{K}^n` rotated cone): `isRotatedSOC`, `rotatedCone`,
  `isRotatedSOC_iff_mem_secondOrderCone`.
- Section 2.1–2.3 (`\eqref{eq:truss.compatibility}`–`\eqref{P.truss.LP.4}`,
  `\eqref{eq:def.varPhi.function}`): `ContactTruss` and its compliance, Lagrangian, SOCP,
  minimax, and perturbation definitions.
- Section 3 (`\eqref{eq:continuum.stiffness.1}`–`\eqref{P.contact.topology.2}` and sequential
  SOCP linearization): `ContinuumBody`, `DensityFilter`, and continuum compliance/dual/topology
  definitions.

## Formalization notes

Includes both the repaired formulations (`0 ≤ w e` in truss/continuum dual and SOCP problems)
and explicit unguarded counterparts (`trussDualValUnguarded`, `trussSOCPValUnguarded`,
`continuumDualValUnguarded`, `contactTopologyValUnguarded`) for counterexample verification.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Papers.arxiv_2011_07732

/-! ### 1. Rotated Second-Order Cones and Lorentz Equivalents -/

section RotatedCone

/-- Coordinate form of Kanno's rotated second-order cone `(x, y, z) ∈ \mathcal{K}^n`:
`x ⬝ᵥ x ≤ y * z`, `0 ≤ y`, and `0 ≤ z`. -/
def isRotatedSOC {ι : Type*} [Fintype ι] (x : ι → ℝ) (y z : ℝ) : Prop :=
  x ⬝ᵥ x ≤ y * z ∧ 0 ≤ y ∧ 0 ≤ z

/-- Definitional equality for `Papers.arxiv_2011_07732.isRotatedSOC`. -/
lemma isRotatedSOC_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (y z : ℝ) :
    isRotatedSOC x y z = (x ⬝ᵥ x ≤ y * z ∧ 0 ≤ y ∧ 0 ≤ z) := rfl

/-- Membership characterization for `Papers.arxiv_2011_07732.isRotatedSOC`. -/
@[simp, grind =] lemma isRotatedSOC_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} {y z : ℝ} :
    isRotatedSOC x y z ↔ x ⬝ᵥ x ≤ y * z ∧ 0 ≤ y ∧ 0 ≤ z := Iff.rfl

/-- Scalar `Fin 1` specialization of `Papers.arxiv_2011_07732.isRotatedSOC` corresponding to
`\mathcal{K}^3`. -/
theorem isRotatedSOC_finOne_iff (s y z : ℝ) :
    isRotatedSOC (fun _ : Fin 1 ↦ s) y z ↔ s ^ 2 ≤ y * z ∧ 0 ≤ y ∧ 0 ≤ z := by
  simp [isRotatedSOC_iff, dotProduct, sq]

/-- Unscaled rotated second-order cone `{w | 0 ≤ w.fst.fst ∧ 0 ≤ w.fst.snd ∧ ‖w.snd‖ ^ 2 ≤
w.fst.fst * w.fst.snd}` inside `WithLp 2 (WithLp 2 (ℝ × ℝ) × E)` over a real normed space `E`. -/
def rotatedCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ProperCone ℝ (WithLp 2 (WithLp 2 (ℝ × ℝ) × E)) where
  carrier := {w | 0 ≤ w.fst.fst ∧ 0 ≤ w.fst.snd ∧ ‖w.snd‖ ^ 2 ≤ w.fst.fst * w.fst.snd}
  add_mem' {a b} ha hb := by
    rcases ha with ⟨hu₁, hv₁, hx₁⟩
    rcases hb with ⟨hu₂, hv₂, hx₂⟩
    simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd]
    refine ⟨add_nonneg hu₁ hu₂, add_nonneg hv₁ hv₂, ?_⟩
    have hprod_sq :
        (2 * (‖a.snd‖ * ‖b.snd‖)) ^ 2 ≤
          (a.fst.fst * b.fst.snd + b.fst.fst * a.fst.snd) ^ 2 := by
      have hmul :
          ‖a.snd‖ ^ 2 * ‖b.snd‖ ^ 2 ≤ (a.fst.fst * a.fst.snd) * (b.fst.fst * b.fst.snd) :=
        mul_le_mul hx₁ hx₂ (sq_nonneg _) (mul_nonneg hu₁ hv₁)
      nlinarith [sq_nonneg (a.fst.fst * b.fst.snd - b.fst.fst * a.fst.snd)]
    have hprod : 2 * (‖a.snd‖ * ‖b.snd‖) ≤ a.fst.fst * b.fst.snd + b.fst.fst * a.fst.snd :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp hprod_sq
    have htri : ‖a.snd + b.snd‖ ^ 2 ≤ (‖a.snd‖ + ‖b.snd‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a.snd b.snd) 2
    nlinarith
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    rcases ha with ⟨hu, hv, hx⟩
    simp only [Set.mem_ofPred_eq]
    change 0 ≤ c.1 * a.fst.fst ∧ 0 ≤ c.1 * a.fst.snd ∧
      ‖c.1 • a.snd‖ ^ 2 ≤ (c.1 * a.fst.fst) * (c.1 * a.fst.snd)
    refine ⟨mul_nonneg c.2 hu, mul_nonneg c.2 hv, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg c.2, mul_pow]
    calc
      c.1 ^ 2 * ‖a.snd‖ ^ 2 ≤ c.1 ^ 2 * (a.fst.fst * a.fst.snd) :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg c.1)
      _ = (c.1 * a.fst.fst) * (c.1 * a.fst.snd) := by ring
  isClosed' := by
    rw [show {w : WithLp 2 (WithLp 2 (ℝ × ℝ) × E) |
        0 ≤ w.fst.fst ∧ 0 ≤ w.fst.snd ∧ ‖w.snd‖ ^ 2 ≤ w.fst.fst * w.fst.snd} =
      ({w | 0 ≤ w.fst.fst} ∩ {w | 0 ≤ w.fst.snd}) ∩
        {w | ‖w.snd‖ ^ 2 ≤ w.fst.fst * w.fst.snd} by ext w; simp [and_assoc]]
    exact ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_le (by fun_prop) (by fun_prop))

/-- Definitional carrier equality for `Papers.arxiv_2011_07732.rotatedCone E`. -/
lemma rotatedCone_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (rotatedCone E : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × E))) =
      {w | 0 ≤ w.fst.fst ∧ 0 ≤ w.fst.snd ∧ ‖w.snd‖ ^ 2 ≤ w.fst.fst * w.fst.snd} := rfl

/-- Membership characterization for `Papers.arxiv_2011_07732.rotatedCone E`. -/
@[simp, grind =] lemma mem_rotatedCone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : WithLp 2 (WithLp 2 (ℝ × ℝ) × E)} :
    w ∈ rotatedCone E ↔
      0 ≤ w.fst.fst ∧ 0 ≤ w.fst.snd ∧ ‖w.snd‖ ^ 2 ≤ w.fst.fst * w.fst.snd := Iff.rfl

private lemma euclidean_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq, Real.norm_eq_abs]

/-- `Papers.arxiv_2011_07732.isRotatedSOC x y z` holds iff `((y, z), x)` belongs to
`Papers.arxiv_2011_07732.rotatedCone (EuclideanSpace ℝ ι)`. -/
theorem isRotatedSOC_iff_mem_rotatedCone {ι : Type*} [Fintype ι] (x : ι → ℝ) (y z : ℝ) :
    isRotatedSOC x y z ↔
      WithLp.toLp 2 (WithLp.toLp 2 (y, z), (WithLp.toLp 2 x : EuclideanSpace ℝ ι)) ∈
        rotatedCone (EuclideanSpace ℝ ι) := by
  rw [isRotatedSOC_iff, mem_rotatedCone_iff, euclidean_norm_sq_eq_dotProduct]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  tauto

/-- Equivalence between `isRotatedSOC x y z` and the half-scaled layer-3 cone
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ ι)`. -/
theorem isRotatedSOC_iff_mem_rotatedSecondOrderCone {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (y z : ℝ) :
    isRotatedSOC x y z ↔
      WithLp.toLp 2 (WithLp.toLp 2 (y / 2, z), (WithLp.toLp 2 x : EuclideanSpace ℝ ι)) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ ι) := by
  rw [isRotatedSOC_iff, ProperCone.mem_rotatedSecondOrderCone_iff,
    euclidean_norm_sq_eq_dotProduct]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  constructor
  · rintro ⟨hx, hy, hz⟩
    refine ⟨div_nonneg hy zero_le_two, hz, ?_⟩
    nlinarith
  · rintro ⟨hy, hz, hx⟩
    refine ⟨?_, by linarith, hz⟩
    nlinarith

/-- Norm equivalence for Kanno's rotated second-order cone: `(x, y, z) ∈ \mathcal{K}^n` iff
`‖(y - z, 2 x)‖₂ ≤ y + z`. -/
theorem isRotatedSOC_iff_norm_le_add {ι : Type*} [Fintype ι] (x : ι → ℝ) (y z : ℝ) :
    isRotatedSOC x y z ↔
      ‖WithLp.toLp 2 (y - z, (2 : ℝ) • (WithLp.toLp 2 x : EuclideanSpace ℝ ι))‖ ≤ y + z := by
  have hnorm_sq :
      ‖WithLp.toLp 2 (y - z, (2 : ℝ) • (WithLp.toLp 2 x : EuclideanSpace ℝ ι))‖ ^ 2 =
        (y - z) ^ 2 + 4 * (x ⬝ᵥ x) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_of_nonneg zero_le_two,
      mul_pow, euclidean_norm_sq_eq_dotProduct, Real.norm_eq_abs, sq_abs]
    ring
  rw [isRotatedSOC_iff]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hsq : ‖WithLp.toLp 2 (y - z, (2 : ℝ) • (WithLp.toLp 2 x : EuclideanSpace ℝ ι))‖ ^ 2 ≤
        (y + z) ^ 2 := by
      rw [hnorm_sq]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg hy hz)).mp hsq
  · intro hle
    have hge_abs : |y - z| ≤ y + z := by
      have hfst : ‖y - z‖ ≤
          ‖WithLp.toLp 2 (y - z, (2 : ℝ) • (WithLp.toLp 2 x : EuclideanSpace ℝ ι))‖ :=
        WithLp.norm_fst_le ℝ
          (WithLp.toLp 2 (y - z, (2 : ℝ) • (WithLp.toLp 2 x : EuclideanSpace ℝ ι)))
      simpa only [Real.norm_eq_abs, WithLp.toLp_fst] using hfst.trans hle
    have hnonneg : 0 ≤ y + z := (abs_nonneg _).trans hge_abs
    have hsq : ‖WithLp.toLp 2 (y - z, (2 : ℝ) • (WithLp.toLp 2 x : EuclideanSpace ℝ ι))‖ ^ 2 ≤
        (y + z) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hnorm_sq] at hsq
    rw [abs_le] at hge_abs
    exact ⟨by nlinarith, by linarith, by linarith⟩

/-- Membership equivalence relating `Papers.arxiv_2011_07732.isRotatedSOC` directly to
`ProperCone.secondOrderCone`. -/
theorem isRotatedSOC_iff_mem_secondOrderCone {ι : Type*} [Fintype ι] (x : ι → ℝ) (y z : ℝ) :
    isRotatedSOC x y z ↔
      WithLp.toLp 2
          (y + z, WithLp.toLp 2 (y - z, (2 : ℝ) • (WithLp.toLp 2 x : EuclideanSpace ℝ ι))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ ι)) := by
  rw [isRotatedSOC_iff_norm_le_add, ProperCone.mem_secondOrderCone_iff]
  rfl

end RotatedCone

/-! ### 2. Truss Model, Compliance, Duals, Perturbation, and SOCP Formulations -/

/-- Ground-structure elastic truss with frictionless unilateral obstacle contact: member Young
modulus `E`, lengths `l_e`, compatibility vectors `b_e`, obstacle normal matrix `C_n`, initial
gaps `g`, and nodal load vector `f`. -/
@[ext]
structure ContactTruss (M N C : Type*) where
  /-- Young's modulus `E` of the truss material. -/
  youngsModulus : ℝ
  /-- Initial member lengths `l_e`. -/
  length : M → ℝ
  /-- Compatibility row vectors `b_e ∈ ℝ^N`. -/
  compatVec : M → N → ℝ
  /-- Unit inner normal matrix `C_n ∈ ℝ^{C × N}` of the rigid obstacle. -/
  contactNormal : Matrix C N ℝ
  /-- Initial gaps `g ∈ ℝ^C` between contact candidates and obstacle. -/
  gap : C → ℝ
  /-- External nodal load vector `f ∈ ℝ^N`. -/
  load : N → ℝ

namespace ContactTruss

section CoreTruss

variable {M N C : Type*} (T : ContactTruss M N C)

/-- Member elongation `c_e = b_eᵀ u` induced by nodal displacement `u`. -/
def compatElongation [Fintype N] (u : N → ℝ) (e : M) : ℝ :=
  T.compatVec e ⬝ᵥ u

lemma compatElongation_def [Fintype N] (u : N → ℝ) (e : M) :
    T.compatElongation u e = T.compatVec e ⬝ᵥ u := rfl

@[simp, grind =] lemma compatElongation_apply [Fintype N] (u : N → ℝ) (e : M) :
    T.compatElongation u e = T.compatVec e ⬝ᵥ u := rfl

/-- Stiffness matrix `K(x) = ∑ e, (E / l_e) x_e b_e b_eᵀ` for member cross-sectional areas
`x : M → ℝ`. -/
def stiffness [Fintype M] (x : M → ℝ) : Matrix N N ℝ :=
  ∑ e : M, ((T.youngsModulus / T.length e) * x e) •
    Matrix.vecMulVec (T.compatVec e) (T.compatVec e)

lemma stiffness_def [Fintype M] (x : M → ℝ) :
    T.stiffness x = ∑ e : M, ((T.youngsModulus / T.length e) * x e) •
      Matrix.vecMulVec (T.compatVec e) (T.compatVec e) := rfl

@[simp, grind =] lemma stiffness_apply [Fintype M] (x : M → ℝ) (i j : N) :
    T.stiffness x i j = ∑ e : M, ((T.youngsModulus / T.length e) * x e) *
      (T.compatVec e i * T.compatVec e j) := by
  simp [stiffness_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- The stiffness matrix `K(x)` is real symmetric for every design `x`. -/
theorem isSymm_stiffness [Fintype M] (x : M → ℝ) : (T.stiffness x).IsSymm := by
  ext i j
  simp only [transpose_apply, stiffness_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Quadratic elastic strain energy identity
`uᵀ K(x) u = ∑ e, (E / l_e) x_e (b_eᵀ u)^2`. -/
theorem dotProduct_stiffness_mulVec [Fintype M] [Fintype N] (x : M → ℝ) (u : N → ℝ) :
    u ⬝ᵥ (T.stiffness x *ᵥ u) =
      ∑ e : M, (T.youngsModulus / T.length e) * x e * (T.compatElongation u e) ^ 2 := by
  rw [stiffness_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.vecMulVec_mulVec,
    dotProduct_smul, op_smul_eq_smul, smul_eq_mul, compatElongation_apply, dotProduct_comm u, sq]

private lemma finsupp_quad_stiffness [Fintype M] (w : M → ℝ) (y : N →₀ ℝ) :
    (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * T.stiffness w i j * yj) =
      ∑ e : M, (T.youngsModulus / T.length e) * w e *
        (y.sum fun i yi ↦ yi * T.compatVec e i) ^ 2 := by
  simp only [star_trivial, stiffness_apply, Finsupp.sum, sq]
  calc
    ∑ i ∈ y.support, ∑ j ∈ y.support,
        y i * (∑ e : M, T.youngsModulus / T.length e * w e *
          (T.compatVec e i * T.compatVec e j)) * y j
      = ∑ i ∈ y.support, ∑ j ∈ y.support, ∑ e : M,
          (T.youngsModulus / T.length e * w e) *
            (y i * T.compatVec e i) * (y j * T.compatVec e j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ by ring
    _ = ∑ i ∈ y.support, ∑ e : M, ∑ j ∈ y.support,
          (T.youngsModulus / T.length e * w e) *
            (y i * T.compatVec e i) * (y j * T.compatVec e j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ e : M, ∑ i ∈ y.support, ∑ j ∈ y.support,
          (T.youngsModulus / T.length e * w e) *
            (y i * T.compatVec e i) * (y j * T.compatVec e j) :=
        Finset.sum_comm
    _ = ∑ e : M, T.youngsModulus / T.length e * w e *
          ((∑ i ∈ y.support, y i * T.compatVec e i) *
            (∑ i ∈ y.support, y i * T.compatVec e i)) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Stiffness matrix `K(x)` is positive semidefinite whenever `0 ≤ E`, `∀ e, 0 < l_e`,
and `∀ e, 0 ≤ x_e`. -/
theorem posSemidef_stiffness [Fintype M] (hE : 0 ≤ T.youngsModulus)
    (hl : ∀ e, 0 < T.length e) {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) : (T.stiffness x).PosSemidef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (T.isSymm_stiffness x), fun y ↦ ?_⟩
  rw [T.finsupp_quad_stiffness x y]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  exact mul_nonneg (mul_nonneg (div_nonneg hE (hl e).le) (hx e)) (sq_nonneg _)

/-- Positive definiteness criterion: if the uniform ground structure `K(1)` is positive definite,
then `K(x)` is positive definite whenever every member has strictly positive area `0 < x_e`. -/
theorem posDef_stiffness_of_posDef_ones [Fintype M]
    (hK1 : (T.stiffness (fun _ ↦ 1)).PosDef) (hE : 0 < T.youngsModulus)
    (hl : ∀ e, 0 < T.length e) {x : M → ℝ} (hx : ∀ e, 0 < x e) :
    (T.stiffness x).PosDef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (T.isSymm_stiffness x), fun {y} hy ↦ ?_⟩
  have hK1_pos :
      0 < ∑ e : M, (T.youngsModulus / T.length e) * 1 *
        (y.sum fun i yi ↦ yi * T.compatVec e i) ^ 2 := by
    rw [← T.finsupp_quad_stiffness (fun _ ↦ 1) y]
    exact hK1.2 hy
  have hMne : (Finset.univ : Finset M).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hK1_pos
  have hmin : 0 < (Finset.univ : Finset M).inf' hMne x :=
    (Finset.lt_inf'_iff hMne).mpr fun e _ ↦ hx e
  set cmin := (Finset.univ : Finset M).inf' hMne x
  rw [T.finsupp_quad_stiffness x y]
  have hscale :
      cmin * ∑ e : M, T.youngsModulus / T.length e * 1 *
          (y.sum fun i yi ↦ yi * T.compatVec e i) ^ 2 ≤
        ∑ e : M, T.youngsModulus / T.length e * x e *
          (y.sum fun i yi ↦ yi * T.compatVec e i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hle : cmin ≤ x e := Finset.inf'_le x (Finset.mem_univ e)
    have hfac :
        0 ≤ T.youngsModulus / T.length e * (y.sum fun i yi ↦ yi * T.compatVec e i) ^ 2 :=
      mul_nonneg (div_nonneg hE.le (hl e).le) (sq_nonneg _)
    nlinarith
  exact (mul_pos hmin hK1_pos).trans_le hscale

/-- Non-penetration condition `C_n u ≤ g` for nodal displacement `u`. -/
def NonPenetrating [Fintype N] (u : N → ℝ) : Prop :=
  ∀ j : C, (T.contactNormal *ᵥ u) j ≤ T.gap j

lemma nonPenetrating_def [Fintype N] (u : N → ℝ) :
    T.NonPenetrating u = (∀ j : C, (T.contactNormal *ᵥ u) j ≤ T.gap j) := rfl

@[simp, grind =] lemma nonPenetrating_iff [Fintype N] {u : N → ℝ} :
    T.NonPenetrating u ↔ ∀ j : C, (T.contactNormal *ᵥ u) j ≤ T.gap j := Iff.rfl

/-- Gap subtraction equivalence `g - C_n u ≥ 0 ↔ C_n u ≤ g`. -/
theorem nonPenetrating_iff_sub_nonneg [Fintype N] {u : N → ℝ} :
    T.NonPenetrating u ↔ ∀ j : C, 0 ≤ T.gap j - (T.contactNormal *ᵥ u) j := by
  simp only [nonPenetrating_iff, sub_nonneg]

/-- Zero displacement is non-penetrating whenever all initial gaps are nonnegative. -/
theorem nonPenetrating_zero [Fintype N] (hg : ∀ j, 0 ≤ T.gap j) : T.NonPenetrating 0 := by
  intro j
  simp [hg j]

/-- Potential energy form `2 fᵀ u - uᵀ K(x) u` whose supremum defines the compliance. -/
def complianceObj [Fintype M] [Fintype N] (x : M → ℝ) (u : N → ℝ) : ℝ :=
  2 * (T.load ⬝ᵥ u) - u ⬝ᵥ (T.stiffness x *ᵥ u)

lemma complianceObj_def [Fintype M] [Fintype N] (x : M → ℝ) (u : N → ℝ) :
    T.complianceObj x u = 2 * (T.load ⬝ᵥ u) - u ⬝ᵥ (T.stiffness x *ᵥ u) := rfl

@[simp, grind =] lemma complianceObj_zero [Fintype M] [Fintype N] (x : M → ℝ) :
    T.complianceObj x 0 = 0 := by
  simp [complianceObj_def]

/-- Extended-real compliance `π(x) = sup { 2 fᵀ u - uᵀ K(x) u | C_n u ≤ g }`. -/
def compliance [Fintype M] [Fintype N] (x : M → ℝ) : EReal :=
  sSup ((fun u ↦ (T.complianceObj x u : EReal)) '' {u | T.NonPenetrating u})

lemma compliance_def [Fintype M] [Fintype N] (x : M → ℝ) :
    T.compliance x =
      sSup ((fun u ↦ (T.complianceObj x u : EReal)) '' {u | T.NonPenetrating u}) := rfl

/-- Any non-penetrating displacement gives a lower bound on `ContactTruss.compliance`. -/
theorem le_compliance_of_nonPenetrating [Fintype M] [Fintype N] {x : M → ℝ} {u : N → ℝ}
    (hu : T.NonPenetrating u) : (T.complianceObj x u : EReal) ≤ T.compliance x :=
  le_sSup ⟨u, hu, rfl⟩

/-- Upper-bound characterization of `ContactTruss.compliance`. -/
theorem compliance_le_iff [Fintype M] [Fintype N] {x : M → ℝ} {a : EReal} :
    T.compliance x ≤ a ↔ ∀ u, T.NonPenetrating u → (T.complianceObj x u : EReal) ≤ a := by
  rw [compliance_def, sSup_le_iff]
  exact ⟨fun h u hu ↦ h (T.complianceObj x u : EReal) ⟨u, hu, rfl⟩,
    fun h y ⟨u, hu, hxy⟩ ↦ hxy ▸ h u hu⟩

/-- Nonnegativity of compliance whenever all initial gaps satisfy `0 ≤ g_j`. -/
theorem zero_le_compliance [Fintype M] [Fintype N] (hg : ∀ j, 0 ≤ T.gap j) (x : M → ℝ) :
    (0 : EReal) ≤ T.compliance x := by
  simpa using T.le_compliance_of_nonPenetrating (x := x) (T.nonPenetrating_zero hg)

/-- Truss compliance is never `⊥` when all initial gaps satisfy `0 ≤ g_j`. -/
theorem compliance_ne_bot [Fintype M] [Fintype N] (hg : ∀ j, 0 ≤ T.gap j) (x : M → ℝ) :
    T.compliance x ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) (T.zero_le_compliance hg x))

/-- Design feasibility `x ≥ 0` and `lᵀ x ≤ v` for total volume bound `v`. -/
def DesignFeasible [Fintype M] (v : ℝ) (x : M → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ T.length ⬝ᵥ x ≤ v

lemma designFeasible_def [Fintype M] (v : ℝ) (x : M → ℝ) :
    T.DesignFeasible v x = ((∀ e, 0 ≤ x e) ∧ T.length ⬝ᵥ x ≤ v) := rfl

@[simp, grind =] lemma designFeasible_iff [Fintype M] {v : ℝ} {x : M → ℝ} :
    T.DesignFeasible v x ↔ (∀ e, 0 ≤ x e) ∧ T.length ⬝ᵥ x ≤ v := Iff.rfl

/-- The admissible design set `X = {x ∈ ℝ₊^M | lᵀ x ≤ v}`. -/
def designSet [Fintype M] (v : ℝ) : Set (M → ℝ) := {x | T.DesignFeasible v x}

lemma designSet_def [Fintype M] (v : ℝ) : T.designSet v = {x | T.DesignFeasible v x} := rfl

@[simp, grind =] lemma mem_designSet_iff [Fintype M] {v : ℝ} {x : M → ℝ} :
    x ∈ T.designSet v ↔ T.DesignFeasible v x := Iff.rfl

/-- Optimal objective value of the primal truss topology optimization problem. -/
def designPrimalVal [Fintype M] [Fintype N] (v : ℝ) : EReal :=
  sInf (T.compliance '' T.designSet v)

lemma designPrimalVal_def [Fintype M] [Fintype N] (v : ℝ) :
    T.designPrimalVal v = sInf (T.compliance '' T.designSet v) := rfl

/-- Any feasible truss design yields an upper bound on `ContactTruss.designPrimalVal`. -/
theorem designPrimalVal_le_of_feasible [Fintype M] [Fintype N] {v : ℝ} {x : M → ℝ}
    (hx : T.DesignFeasible v x) : T.designPrimalVal v ≤ T.compliance x :=
  sInf_le ⟨x, hx, rfl⟩

/-- Lower-bound characterization of `ContactTruss.designPrimalVal`. -/
theorem le_designPrimalVal_iff [Fintype M] [Fintype N] {v : ℝ} {a : EReal} :
    a ≤ T.designPrimalVal v ↔ ∀ x, T.DesignFeasible v x → a ≤ T.compliance x := by
  rw [designPrimalVal_def, le_sInf_iff]
  exact ⟨fun h x hx ↦ h (T.compliance x) ⟨x, hx, rfl⟩, fun h y ⟨x, hx, hxy⟩ ↦ hxy ▸ h x hx⟩

/-- Complementary compliance objective `2 fᵀ u - ∑ e, (E / l_e) x_e c_e^2`. -/
def complementaryObj [Fintype M] [Fintype N] (x : M → ℝ) (u : N → ℝ) (c : M → ℝ) : ℝ :=
  2 * (T.load ⬝ᵥ u) - ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2

lemma complementaryObj_def [Fintype M] [Fintype N] (x : M → ℝ) (u : N → ℝ) (c : M → ℝ) :
    T.complementaryObj x u c =
      2 * (T.load ⬝ᵥ u) - ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 := rfl

/-- Compatibility and non-penetration constraints for complementary compliance `(u, c)`. -/
def ComplementaryFeasible [Fintype N] (u : N → ℝ) (c : M → ℝ) : Prop :=
  (∀ e, c e = T.compatElongation u e) ∧ T.NonPenetrating u

lemma complementaryFeasible_def [Fintype N] (u : N → ℝ) (c : M → ℝ) :
    T.ComplementaryFeasible u c =
      ((∀ e, c e = T.compatElongation u e) ∧ T.NonPenetrating u) := rfl

@[simp, grind =] lemma complementaryFeasible_iff [Fintype N] {u : N → ℝ} {c : M → ℝ} :
    T.ComplementaryFeasible u c ↔
      (∀ e, c e = T.compatElongation u e) ∧ T.NonPenetrating u := Iff.rfl

/-- Complementary feasible set `U_F = {(u, c) | c_e = b_eᵀ u ∧ C_n u ≤ g}`. -/
def compatNonPenetratingSet [Fintype N] : Set ((N → ℝ) × (M → ℝ)) :=
  {p | T.ComplementaryFeasible p.1 p.2}

lemma compatNonPenetratingSet_def [Fintype N] :
    T.compatNonPenetratingSet = {p | T.ComplementaryFeasible p.1 p.2} := rfl

@[simp, grind =] lemma mem_compatNonPenetratingSet_iff [Fintype N] {p : (N → ℝ) × (M → ℝ)} :
    p ∈ T.compatNonPenetratingSet ↔ T.ComplementaryFeasible p.1 p.2 := Iff.rfl

/-- Extended-real complementary compliance value. -/
def complementaryCompliance [Fintype M] [Fintype N] (x : M → ℝ) : EReal :=
  sSup ((fun p : (N → ℝ) × (M → ℝ) ↦ (T.complementaryObj x p.1 p.2 : EReal)) ''
    T.compatNonPenetratingSet)

lemma complementaryCompliance_def [Fintype M] [Fintype N] (x : M → ℝ) :
    T.complementaryCompliance x = sSup ((fun p : (N → ℝ) × (M → ℝ) ↦
      (T.complementaryObj x p.1 p.2 : EReal)) '' T.compatNonPenetratingSet) := rfl

/-- Any complementary-feasible `(u, c)` bounds `ContactTruss.complementaryCompliance` below. -/
theorem le_complementaryCompliance_of_feasible [Fintype M] [Fintype N] {x : M → ℝ}
    {u : N → ℝ} {c : M → ℝ} (huc : T.ComplementaryFeasible u c) :
    (T.complementaryObj x u c : EReal) ≤ T.complementaryCompliance x :=
  le_sSup ⟨(u, c), huc, rfl⟩

/-- Upper-bound characterization of `ContactTruss.complementaryCompliance`. -/
theorem complementaryCompliance_le_iff [Fintype M] [Fintype N] {x : M → ℝ} {a : EReal} :
    T.complementaryCompliance x ≤ a ↔
      ∀ u c, T.ComplementaryFeasible u c → (T.complementaryObj x u c : EReal) ≤ a := by
  rw [complementaryCompliance_def, sSup_le_iff]
  exact ⟨fun h u c huc ↦ h (T.complementaryObj x u c : EReal) ⟨(u, c), huc, rfl⟩,
    fun h y ⟨p, hp, hpy⟩ ↦ hpy ▸ h p.1 p.2 hp⟩

/-- Extended-real Lagrangian `L(u, c; q, r) : (N → ℝ) × (M → ℝ) × (M → ℝ) × (C → ℝ) → EReal`
for complementary compliance, returning `⊤` unless `r ≤ 0`. -/
def trussLagrangian [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (c : M → ℝ) (q : M → ℝ) (r : C → ℝ) : EReal :=
  if ∀ j, r j ≤ 0 then
    ((2 * (T.load ⬝ᵥ u) - ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 +
      2 * ∑ e : M, q e * (c e - T.compatElongation u e) -
      2 * (r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u)) : ℝ) : EReal)
  else
    ⊤

lemma trussLagrangian_def [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (c : M → ℝ) (q : M → ℝ) (r : C → ℝ) :
    T.trussLagrangian x u c q r = if ∀ j, r j ≤ 0 then
      ((2 * (T.load ⬝ᵥ u) - ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 +
        2 * ∑ e : M, q e * (c e - T.compatElongation u e) -
        2 * (r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u)) : ℝ) : EReal)
    else ⊤ := rfl

/-- Evaluation of `ContactTruss.trussLagrangian` when `∀ j, r j ≤ 0`. -/
theorem trussLagrangian_of_nonpos [Fintype M] [Fintype N] [Fintype C]
    {x : M → ℝ} {u : N → ℝ} {c q : M → ℝ} {r : C → ℝ} (hr : ∀ j, r j ≤ 0) :
    T.trussLagrangian x u c q r =
      ((2 * (T.load ⬝ᵥ u) - ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 +
        2 * ∑ e : M, q e * (c e - T.compatElongation u e) -
        2 * (r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u)) : ℝ) : EReal) := by
  rw [trussLagrangian_def]
  simp [hr]

/-- Outside the nonpositive reaction cone `r ≤ 0`, `ContactTruss.trussLagrangian` equals `⊤`. -/
theorem trussLagrangian_of_not_nonpos [Fintype M] [Fintype N] [Fintype C]
    {x : M → ℝ} {u : N → ℝ} {c q : M → ℝ} {r : C → ℝ} (hr : ¬ ∀ j, r j ≤ 0) :
    T.trussLagrangian x u c q r = ⊤ := by
  rw [trussLagrangian_def]
  simp [hr]

/-- Objective `∑ e, w_e - 2 gᵀ r` of the dual compliance and truss SOCP problems. -/
def trussDualObj [Fintype M] [Fintype C] (w : M → ℝ) (r : C → ℝ) : ℝ :=
  ∑ e : M, w e - 2 * (T.gap ⬝ᵥ r)

lemma trussDualObj_def [Fintype M] [Fintype C] (w : M → ℝ) (r : C → ℝ) :
    T.trussDualObj w r = ∑ e : M, w e - 2 * (T.gap ⬝ᵥ r) := rfl

/-- Repaired dual feasibility predicate for fixed areas `x`, including `0 ≤ w_e` so that member
vanishing `x_e = 0` cannot send `w_e → -∞`. -/
def TrussDualFeasible [Fintype M] [Fintype C] (x w q : M → ℝ) (r : C → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧
  (∀ e, (T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e) ∧
  (∑ e : M, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r) ∧
  (∀ j, r j ≤ 0)

lemma trussDualFeasible_def [Fintype M] [Fintype C] (x w q : M → ℝ) (r : C → ℝ) :
    T.TrussDualFeasible x w q r =
      ((∀ e, 0 ≤ w e) ∧
      (∀ e, (T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e) ∧
      (∑ e : M, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0)) := rfl

@[simp, grind =] lemma trussDualFeasible_iff [Fintype M] [Fintype C]
    {x w q : M → ℝ} {r : C → ℝ} :
    T.TrussDualFeasible x w q r ↔
      (∀ e, 0 ≤ w e) ∧
      (∀ e, (T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e) ∧
      (∑ e : M, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0) := Iff.rfl

/-- Extended-real optimal value of the repaired dual compliance problem (`sInf ∅ = ⊤`). -/
def trussDualVal [Fintype M] [Fintype C] (x : M → ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (M → ℝ) × (C → ℝ) ↦ (T.trussDualObj d.1 d.2.2 : EReal)) ''
    {d | T.TrussDualFeasible x d.1 d.2.1 d.2.2})

lemma trussDualVal_def [Fintype M] [Fintype C] (x : M → ℝ) :
    T.trussDualVal x = sInf ((fun d : (M → ℝ) × (M → ℝ) × (C → ℝ) ↦
      (T.trussDualObj d.1 d.2.2 : EReal)) ''
      {d | T.TrussDualFeasible x d.1 d.2.1 d.2.2}) := rfl

/-- Any repaired dual-feasible tuple `(w, q, r)` bounds `ContactTruss.trussDualVal x` above. -/
theorem trussDualVal_le_of_feasible [Fintype M] [Fintype C] {x w q : M → ℝ} {r : C → ℝ}
    (hd : T.TrussDualFeasible x w q r) :
    T.trussDualVal x ≤ (T.trussDualObj w r : EReal) :=
  sInf_le ⟨(w, q, r), hd, rfl⟩

/-- Unguarded truss dual feasibility (omitting `0 ≤ w_e`), matching the literal unguarded truss
dual compliance problem before repair. -/
def TrussDualFeasibleUnguarded [Fintype M] [Fintype C] (x w q : M → ℝ) (r : C → ℝ) : Prop :=
  (∀ e, (T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e) ∧
  (∑ e : M, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r) ∧
  (∀ j, r j ≤ 0)

lemma trussDualFeasibleUnguarded_def [Fintype M] [Fintype C] (x w q : M → ℝ) (r : C → ℝ) :
    T.TrussDualFeasibleUnguarded x w q r =
      ((∀ e, (T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e) ∧
      (∑ e : M, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0)) := rfl

@[simp, grind =] lemma trussDualFeasibleUnguarded_iff [Fintype M] [Fintype C]
    {x w q : M → ℝ} {r : C → ℝ} :
    T.TrussDualFeasibleUnguarded x w q r ↔
      (∀ e, (T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e) ∧
      (∑ e : M, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0) := Iff.rfl

/-- Lower-bound characterization of `ContactTruss.trussDualVal`. -/
theorem le_trussDualVal_iff [Fintype M] [Fintype C] {x : M → ℝ} {a : EReal} :
    a ≤ T.trussDualVal x ↔
      ∀ w q r, T.TrussDualFeasible x w q r → a ≤ (T.trussDualObj w r : EReal) := by
  rw [trussDualVal_def, le_sInf_iff]
  exact ⟨fun h w q r hd ↦ h (T.trussDualObj w r : EReal) ⟨(w, q, r), hd, rfl⟩,
    fun h y ⟨d, hd, hdy⟩ ↦ hdy ▸ h d.1 d.2.1 d.2.2 hd⟩

/-- Optimal value of the unguarded truss dual problem. -/
def trussDualValUnguarded [Fintype M] [Fintype C] (x : M → ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (M → ℝ) × (C → ℝ) ↦ (T.trussDualObj d.1 d.2.2 : EReal)) ''
    {d | T.TrussDualFeasibleUnguarded x d.1 d.2.1 d.2.2})

lemma trussDualValUnguarded_def [Fintype M] [Fintype C] (x : M → ℝ) :
    T.trussDualValUnguarded x = sInf ((fun d : (M → ℝ) × (M → ℝ) × (C → ℝ) ↦
      (T.trussDualObj d.1 d.2.2 : EReal)) ''
      {d | T.TrussDualFeasibleUnguarded x d.1 d.2.1 d.2.2}) := rfl

/-- Any unguarded dual-feasible tuple `(w, q, r)` bounds `trussDualValUnguarded x` above. -/
theorem trussDualValUnguarded_le_of_feasible [Fintype M] [Fintype C]
    {x w q : M → ℝ} {r : C → ℝ} (hd : T.TrussDualFeasibleUnguarded x w q r) :
    T.trussDualValUnguarded x ≤ (T.trussDualObj w r : EReal) :=
  sInf_le ⟨(w, q, r), hd, rfl⟩

/-- Feasibility predicate for the repaired truss SOCP topology design problem (`0 ≤ w_e` and
`0 ≤ x_e` included). -/
def TrussSOCPFeasible [Fintype M] [Fintype C] (v : ℝ) (x w q : M → ℝ) (r : C → ℝ) : Prop :=
  T.TrussDualFeasible x w q r ∧ T.DesignFeasible v x

lemma trussSOCPFeasible_def [Fintype M] [Fintype C]
    (v : ℝ) (x w q : M → ℝ) (r : C → ℝ) :
    T.TrussSOCPFeasible v x w q r = (T.TrussDualFeasible x w q r ∧ T.DesignFeasible v x) := rfl

@[simp, grind =] lemma trussSOCPFeasible_iff [Fintype M] [Fintype C]
    {v : ℝ} {x w q : M → ℝ} {r : C → ℝ} :
    T.TrussSOCPFeasible v x w q r ↔ T.TrussDualFeasible x w q r ∧ T.DesignFeasible v x :=
  Iff.rfl

/-- Extended-real optimal value of the repaired truss SOCP problem. -/
def trussSOCPVal [Fintype M] [Fintype C] (v : ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (M → ℝ) × (M → ℝ) × (C → ℝ) ↦
      (T.trussDualObj d.2.1 d.2.2.2 : EReal)) ''
    {d | T.TrussSOCPFeasible v d.1 d.2.1 d.2.2.1 d.2.2.2})

lemma trussSOCPVal_def [Fintype M] [Fintype C] (v : ℝ) :
    T.trussSOCPVal v = sInf ((fun d : (M → ℝ) × (M → ℝ) × (M → ℝ) × (C → ℝ) ↦
      (T.trussDualObj d.2.1 d.2.2.2 : EReal)) ''
      {d | T.TrussSOCPFeasible v d.1 d.2.1 d.2.2.1 d.2.2.2}) := rfl

/-- Any repaired SOCP-feasible tuple `(x, w, q, r)` bounds `ContactTruss.trussSOCPVal v` above. -/
theorem trussSOCPVal_le_of_feasible [Fintype M] [Fintype C] {v : ℝ} {x w q : M → ℝ} {r : C → ℝ}
    (hd : T.TrussSOCPFeasible v x w q r) :
    T.trussSOCPVal v ≤ (T.trussDualObj w r : EReal) :=
  sInf_le ⟨(x, w, q, r), hd, rfl⟩

/-- Lower-bound characterization of `ContactTruss.trussSOCPVal`. -/
theorem le_trussSOCPVal_iff [Fintype M] [Fintype C] {v : ℝ} {a : EReal} :
    a ≤ T.trussSOCPVal v ↔
      ∀ x w q r, T.TrussSOCPFeasible v x w q r → a ≤ (T.trussDualObj w r : EReal) := by
  rw [trussSOCPVal_def, le_sInf_iff]
  exact ⟨fun h x w q r hd ↦ h (T.trussDualObj w r : EReal) ⟨(x, w, q, r), hd, rfl⟩,
    fun h y ⟨d, hd, hdy⟩ ↦ hdy ▸ h d.1 d.2.1 d.2.2.1 d.2.2.2 hd⟩

/-- Unguarded truss SOCP feasibility (omitting `0 ≤ w_e`), matching the literal source display. -/
def TrussSOCPFeasibleUnguarded [Fintype M] [Fintype C]
    (v : ℝ) (x w q : M → ℝ) (r : C → ℝ) : Prop :=
  T.TrussDualFeasibleUnguarded x w q r ∧ T.DesignFeasible v x

lemma trussSOCPFeasibleUnguarded_def [Fintype M] [Fintype C]
    (v : ℝ) (x w q : M → ℝ) (r : C → ℝ) :
    T.TrussSOCPFeasibleUnguarded v x w q r =
      (T.TrussDualFeasibleUnguarded x w q r ∧ T.DesignFeasible v x) := rfl

@[simp, grind =] lemma trussSOCPFeasibleUnguarded_iff [Fintype M] [Fintype C]
    {v : ℝ} {x w q : M → ℝ} {r : C → ℝ} :
    T.TrussSOCPFeasibleUnguarded v x w q r ↔
      T.TrussDualFeasibleUnguarded x w q r ∧ T.DesignFeasible v x := Iff.rfl

/-- Optimal value of the unguarded truss SOCP problem. -/
def trussSOCPValUnguarded [Fintype M] [Fintype C] (v : ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (M → ℝ) × (M → ℝ) × (C → ℝ) ↦
      (T.trussDualObj d.2.1 d.2.2.2 : EReal)) ''
    {d | T.TrussSOCPFeasibleUnguarded v d.1 d.2.1 d.2.2.1 d.2.2.2})

lemma trussSOCPValUnguarded_def [Fintype M] [Fintype C] (v : ℝ) :
    T.trussSOCPValUnguarded v = sInf ((fun d : (M → ℝ) × (M → ℝ) × (M → ℝ) × (C → ℝ) ↦
      (T.trussDualObj d.2.1 d.2.2.2 : EReal)) ''
      {d | T.TrussSOCPFeasibleUnguarded v d.1 d.2.1 d.2.2.1 d.2.2.2}) := rfl

/-- Any unguarded SOCP-feasible tuple `(x, w, q, r)` bounds `trussSOCPValUnguarded v` above. -/
theorem trussSOCPValUnguarded_le_of_feasible [Fintype M] [Fintype C]
    {v : ℝ} {x w q : M → ℝ} {r : C → ℝ}
    (hd : T.TrussSOCPFeasibleUnguarded v x w q r) :
    T.trussSOCPValUnguarded v ≤ (T.trussDualObj w r : EReal) :=
  sInf_le ⟨(x, w, q, r), hd, rfl⟩

/-- Alternative Lagrangian `\hat{L}(u; r)` directly associated with the displacement compliance
problem, returning `⊤` unless `r ≤ 0`. -/
def hatLagrangian [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (r : C → ℝ) : EReal :=
  if ∀ j, r j ≤ 0 then
    ((2 * (T.load ⬝ᵥ u) - u ⬝ᵥ (T.stiffness x *ᵥ u) -
      2 * (r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u)) : ℝ) : EReal)
  else
    ⊤

lemma hatLagrangian_def [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (r : C → ℝ) :
    T.hatLagrangian x u r = if ∀ j, r j ≤ 0 then
      ((2 * (T.load ⬝ᵥ u) - u ⬝ᵥ (T.stiffness x *ᵥ u) -
        2 * (r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u)) : ℝ) : EReal)
    else ⊤ := rfl

/-- Evaluation of `ContactTruss.hatLagrangian` when `∀ j, r j ≤ 0`. -/
theorem hatLagrangian_of_nonpos [Fintype M] [Fintype N] [Fintype C]
    {x : M → ℝ} {u : N → ℝ} {r : C → ℝ} (hr : ∀ j, r j ≤ 0) :
    T.hatLagrangian x u r =
      ((2 * (T.load ⬝ᵥ u) - u ⬝ᵥ (T.stiffness x *ᵥ u) -
        2 * (r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u)) : ℝ) : EReal) := by
  rw [hatLagrangian_def]
  simp [hr]

/-- Outside the nonpositive reaction cone `r ≤ 0`, `ContactTruss.hatLagrangian` equals `⊤`. -/
theorem hatLagrangian_of_not_nonpos [Fintype M] [Fintype N] [Fintype C]
    {x : M → ℝ} {u : N → ℝ} {r : C → ℝ} (hr : ¬ ∀ j, r j ≤ 0) :
    T.hatLagrangian x u r = ⊤ := by
  rw [hatLagrangian_def]
  simp [hr]

/-- Feasibility for the nonconvex `(x, u, r)` reformulation with bilinear stiffness equilibrium
`K(x) u = f + C_nᵀ r`. -/
def NotRecommendedFeasible [Fintype M] [Fintype N] [Fintype C]
    (v : ℝ) (x : M → ℝ) (u : N → ℝ) (r : C → ℝ) : Prop :=
  T.stiffness x *ᵥ u = T.load + T.contactNormalᵀ *ᵥ r ∧ (∀ j, r j ≤ 0) ∧ T.DesignFeasible v x

lemma notRecommendedFeasible_def [Fintype M] [Fintype N] [Fintype C]
    (v : ℝ) (x : M → ℝ) (u : N → ℝ) (r : C → ℝ) :
    T.NotRecommendedFeasible v x u r =
      (T.stiffness x *ᵥ u = T.load + T.contactNormalᵀ *ᵥ r ∧
        (∀ j, r j ≤ 0) ∧ T.DesignFeasible v x) := rfl

@[simp, grind =] lemma notRecommendedFeasible_iff [Fintype M] [Fintype N] [Fintype C]
    {v : ℝ} {x : M → ℝ} {u : N → ℝ} {r : C → ℝ} :
    T.NotRecommendedFeasible v x u r ↔
      T.stiffness x *ᵥ u = T.load + T.contactNormalᵀ *ᵥ r ∧
        (∀ j, r j ≤ 0) ∧ T.DesignFeasible v x := Iff.rfl

/-- Optimal value of the nonconvex `(x, u, r)` compliance problem. -/
def notRecommendedVal [Fintype M] [Fintype N] [Fintype C] (v : ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (N → ℝ) × (C → ℝ) ↦
      ((d.2.1 ⬝ᵥ (T.stiffness d.1 *ᵥ d.2.1) - 2 * (T.gap ⬝ᵥ d.2.2) : ℝ) : EReal)) ''
    {d | T.NotRecommendedFeasible v d.1 d.2.1 d.2.2})

lemma notRecommendedVal_def [Fintype M] [Fintype N] [Fintype C] (v : ℝ) :
    T.notRecommendedVal v = sInf ((fun d : (M → ℝ) × (N → ℝ) × (C → ℝ) ↦
      ((d.2.1 ⬝ᵥ (T.stiffness d.1 *ᵥ d.2.1) - 2 * (T.gap ⬝ᵥ d.2.2) : ℝ) : EReal)) ''
      {d | T.NotRecommendedFeasible v d.1 d.2.1 d.2.2}) := rfl

/-- Any feasible `(x, u, r)` for the nonconvex equilibrium problem bounds `notRecommendedVal v`. -/
theorem notRecommendedVal_le_of_feasible [Fintype M] [Fintype N] [Fintype C]
    {v : ℝ} {x : M → ℝ} {u : N → ℝ} {r : C → ℝ}
    (hf : T.NotRecommendedFeasible v x u r) :
    T.notRecommendedVal v ≤
      ((u ⬝ᵥ (T.stiffness x *ᵥ u) - 2 * (T.gap ⬝ᵥ r) : ℝ) : EReal) :=
  sInf_le ⟨(x, u, r), hf, rfl⟩

/-- Optimal value of the `K(x)⁻¹` formulation over strictly positive areas `x ≥ ε 1` and
volume bound `lᵀ x ≤ v`. -/
def invStiffnessVal [Fintype M] [Fintype N] [Fintype C] [DecidableEq N] (ε v : ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (N → ℝ) × (C → ℝ) ↦
      ((d.2.1 ⬝ᵥ ((T.stiffness d.1)⁻¹ *ᵥ d.2.1) - 2 * (T.gap ⬝ᵥ d.2.2) : ℝ) : EReal)) ''
    {d | d.2.1 = T.load + T.contactNormalᵀ *ᵥ d.2.2 ∧ (∀ j, d.2.2 j ≤ 0) ∧
      (∀ e, ε ≤ d.1 e) ∧ T.length ⬝ᵥ d.1 ≤ v})

lemma invStiffnessVal_def [Fintype M] [Fintype N] [Fintype C] [DecidableEq N] (ε v : ℝ) :
    T.invStiffnessVal ε v = sInf ((fun d : (M → ℝ) × (N → ℝ) × (C → ℝ) ↦
      ((d.2.1 ⬝ᵥ ((T.stiffness d.1)⁻¹ *ᵥ d.2.1) - 2 * (T.gap ⬝ᵥ d.2.2) : ℝ) : EReal)) ''
      {d | d.2.1 = T.load + T.contactNormalᵀ *ᵥ d.2.2 ∧ (∀ j, d.2.2 j ≤ 0) ∧
        (∀ e, ε ≤ d.1 e) ∧ T.length ⬝ᵥ d.1 ≤ v}) := rfl

/-- Perturbation function `Φ_x(u, c; η, λ)` taking finite values
`∑ e, (E / l_e) x_e c_e^2 - 2 fᵀ u` when `2(c_e - b_eᵀ u) = η_e` and
`2(g - C_n u) + λ ≥ 0`, and `⊤` otherwise. -/
def perturbation [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (c η : M → ℝ) (lam : C → ℝ) : EReal :=
  if (∀ e, 2 * (c e - T.compatElongation u e) = η e) ∧
      (∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + lam j) then
    ((∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 - 2 * (T.load ⬝ᵥ u) : ℝ) : EReal)
  else
    ⊤

lemma perturbation_def [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (c η : M → ℝ) (lam : C → ℝ) :
    T.perturbation x u c η lam =
      if (∀ e, 2 * (c e - T.compatElongation u e) = η e) ∧
          (∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + lam j) then
        ((∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 - 2 * (T.load ⬝ᵥ u) : ℝ) :
          EReal)
      else ⊤ := rfl

/-- Properness bound: `ContactTruss.perturbation` never assumes the value `⊥`. -/
theorem perturbation_ne_bot [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (c η : M → ℝ) (lam : C → ℝ) :
    T.perturbation x u c η lam ≠ ⊥ := by
  rw [perturbation_def]
  split_ifs
  · exact EReal.coe_ne_bot _
  · simp

/-- Finite evaluation of `ContactTruss.perturbation` inside its effective domain. -/
theorem perturbation_of_mem [Fintype M] [Fintype N] [Fintype C]
    {x : M → ℝ} {u : N → ℝ} {c η : M → ℝ} {lam : C → ℝ}
    (h1 : ∀ e, 2 * (c e - T.compatElongation u e) = η e)
    (h2 : ∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + lam j) :
    T.perturbation x u c η lam =
      ((∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 -
        2 * (T.load ⬝ᵥ u) : ℝ) : EReal) := by
  rw [perturbation_def, ite_eq_left_iff]
  exact fun hn ↦ (hn ⟨h1, h2⟩).elim

/-- Outside its effective domain, `ContactTruss.perturbation` evaluates to `⊤`. -/
theorem perturbation_of_not_mem [Fintype M] [Fintype N] [Fintype C]
    {x : M → ℝ} {u : N → ℝ} {c η : M → ℝ} {lam : C → ℝ}
    (h : ¬ ((∀ e, 2 * (c e - T.compatElongation u e) = η e) ∧
      (∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + lam j))) :
    T.perturbation x u c η lam = ⊤ := by
  rw [perturbation_def, ite_eq_right_iff]
  exact fun hmem ↦ (h hmem).elim

/-- Maximization problem with epigraph variable `α` for quadratic member strain energy. -/
def lpFormVal [Fintype N] (v : ℝ) : EReal :=
  sSup ((fun d : (N → ℝ) × (M → ℝ) × ℝ ↦ ((2 * (T.load ⬝ᵥ d.1) - d.2.2 : ℝ) : EReal)) ''
    {d | (∀ e, (T.youngsModulus * v / T.length e ^ 2) * d.2.1 e ^ 2 ≤ d.2.2) ∧
      T.ComplementaryFeasible d.1 d.2.1})

lemma lpFormVal_def [Fintype N] (v : ℝ) :
    T.lpFormVal v = sSup ((fun d : (N → ℝ) × (M → ℝ) × ℝ ↦
        ((2 * (T.load ⬝ᵥ d.1) - d.2.2 : ℝ) : EReal)) ''
      {d | (∀ e, (T.youngsModulus * v / T.length e ^ 2) * d.2.1 e ^ 2 ≤ d.2.2) ∧
        T.ComplementaryFeasible d.1 d.2.1}) := rfl

/-- Any feasible `(u, c, α)` gives a lower bound on `ContactTruss.lpFormVal v`. -/
theorem le_lpFormVal_of_feasible [Fintype N] {v : ℝ} {u : N → ℝ} {c : M → ℝ} {α : ℝ}
    (hα : ∀ e, (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2 ≤ α)
    (huc : T.ComplementaryFeasible u c) :
    ((2 * (T.load ⬝ᵥ u) - α : ℝ) : EReal) ≤ T.lpFormVal v :=
  le_sSup ⟨(u, c, α), ⟨hα, huc⟩, rfl⟩

/-- Upper-bound characterization of `ContactTruss.lpFormVal`. -/
theorem lpFormVal_le_iff [Fintype N] {v : ℝ} {a : EReal} :
    T.lpFormVal v ≤ a ↔
      ∀ u c α, (∀ e, (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2 ≤ α) →
        T.ComplementaryFeasible u c → ((2 * (T.load ⬝ᵥ u) - α : ℝ) : EReal) ≤ a := by
  rw [lpFormVal_def, sSup_le_iff]
  exact ⟨fun h u c α hα huc ↦ h ((2 * (T.load ⬝ᵥ u) - α : ℝ) : EReal) ⟨(u, c, α), ⟨hα, huc⟩, rfl⟩,
    fun h y ⟨d, ⟨hα, huc⟩, hdy⟩ ↦ hdy ▸ h d.1 d.2.1 d.2.2 hα huc⟩

/-- Equivalent convex quadratic programming maximization problem in variables `(u, c, β)` with
symmetric box bounds `|c_e| √(E v) / l_e ≤ β`. -/
def qpBetaFormVal [Fintype N] (v : ℝ) : EReal :=
  sSup ((fun d : (N → ℝ) × (M → ℝ) × ℝ ↦ ((2 * (T.load ⬝ᵥ d.1) - d.2.2 ^ 2 : ℝ) : EReal)) ''
    {d | (∀ e, -d.2.2 ≤ (√(T.youngsModulus * v) / T.length e) * d.2.1 e ∧
        (√(T.youngsModulus * v) / T.length e) * d.2.1 e ≤ d.2.2) ∧
      T.ComplementaryFeasible d.1 d.2.1})

lemma qpBetaFormVal_def [Fintype N] (v : ℝ) :
    T.qpBetaFormVal v = sSup ((fun d : (N → ℝ) × (M → ℝ) × ℝ ↦
        ((2 * (T.load ⬝ᵥ d.1) - d.2.2 ^ 2 : ℝ) : EReal)) ''
      {d | (∀ e, -d.2.2 ≤ (√(T.youngsModulus * v) / T.length e) * d.2.1 e ∧
          (√(T.youngsModulus * v) / T.length e) * d.2.1 e ≤ d.2.2) ∧
        T.ComplementaryFeasible d.1 d.2.1}) := rfl

/-- Any feasible `(u, c, β)` gives a lower bound on `ContactTruss.qpBetaFormVal v`. -/
theorem le_qpBetaFormVal_of_feasible [Fintype N] {v : ℝ} {u : N → ℝ} {c : M → ℝ} {β : ℝ}
    (hβ : ∀ e, -β ≤ (√(T.youngsModulus * v) / T.length e) * c e ∧
      (√(T.youngsModulus * v) / T.length e) * c e ≤ β)
    (huc : T.ComplementaryFeasible u c) :
    ((2 * (T.load ⬝ᵥ u) - β ^ 2 : ℝ) : EReal) ≤ T.qpBetaFormVal v :=
  le_sSup ⟨(u, c, β), ⟨hβ, huc⟩, rfl⟩

/-- Upper-bound characterization of `ContactTruss.qpBetaFormVal`. -/
theorem qpBetaFormVal_le_iff [Fintype N] {v : ℝ} {a : EReal} :
    T.qpBetaFormVal v ≤ a ↔
      ∀ u c β,
        (∀ e, -β ≤ (√(T.youngsModulus * v) / T.length e) * c e ∧
          (√(T.youngsModulus * v) / T.length e) * c e ≤ β) →
        T.ComplementaryFeasible u c → ((2 * (T.load ⬝ᵥ u) - β ^ 2 : ℝ) : EReal) ≤ a := by
  rw [qpBetaFormVal_def, sSup_le_iff]
  exact ⟨fun h u c β hβ huc ↦
      h ((2 * (T.load ⬝ᵥ u) - β ^ 2 : ℝ) : EReal) ⟨(u, c, β), ⟨hβ, huc⟩, rfl⟩,
    fun h y ⟨d, ⟨hβ, huc⟩, hdy⟩ ↦ hdy ▸ h d.1 d.2.1 d.2.2 hβ huc⟩

/-- Displacement-only minimax dual functional `ψ(u) = inf_{x ∈ X} (-Φ_x(u, c(u); 0, 0))` in
`EReal`, taking values in `ℝ ∪ {-∞}` (`⊥` outside the non-penetrating cone). -/
def psiDual [Fintype M] [Fintype N] [Fintype C] (v : ℝ) (u : N → ℝ) : EReal :=
  sInf ((fun x ↦ -T.perturbation x u (T.compatElongation u) 0 0) '' T.designSet v)

lemma psiDual_def [Fintype M] [Fintype N] [Fintype C] (v : ℝ) (u : N → ℝ) :
    T.psiDual v u =
      sInf ((fun x ↦ -T.perturbation x u (T.compatElongation u) 0 0) '' T.designSet v) := rfl

/-- Any feasible design `x` bounds `ContactTruss.psiDual v u` from above. -/
theorem psiDual_le_of_feasible [Fintype M] [Fintype N] [Fintype C]
    {v : ℝ} {u : N → ℝ} {x : M → ℝ} (hx : T.DesignFeasible v x) :
    T.psiDual v u ≤ -T.perturbation x u (T.compatElongation u) 0 0 :=
  sInf_le ⟨x, hx, rfl⟩

/-- Lower-bound characterization of `ContactTruss.psiDual`. -/
theorem le_psiDual_iff [Fintype M] [Fintype N] [Fintype C]
    {v : ℝ} {u : N → ℝ} {a : EReal} :
    a ≤ T.psiDual v u ↔
      ∀ x, T.DesignFeasible v x → a ≤ -T.perturbation x u (T.compatElongation u) 0 0 := by
  rw [psiDual_def, le_sInf_iff]
  exact ⟨fun h x hx ↦ h (-T.perturbation x u (T.compatElongation u) 0 0) ⟨x, hx, rfl⟩,
    fun h y ⟨x, hx, hxy⟩ ↦ hxy ▸ h x hx⟩

end CoreTruss

end ContactTruss

/-! ### 3. Continuum Body, Density Filter, and Sequential SOCP Definitions -/

/-- Elastic continuum body discretized by finite elements with common `5 × 5` positive definite
element constitutive matrix `κ`, SIMP penalization power `p > 1`, strain-displacement matrices
`B_e`, Dirichlet boundary matrix `D`, contact normal matrix `C_n`, initial gaps `g`, and loads `f`.
-/
@[ext]
structure ContinuumBody (M Nbar Didx Cidx : Type*) where
  /-- Common `5 × 5` symmetric positive definite constitutive matrix `κ`. -/
  kappa : Matrix.PosDefMatrix (Fin 5)
  /-- SIMP penalization exponent `p > 1`. -/
  penalPower : ℝ
  /-- Element strain-displacement factor matrices `B_e ∈ ℝ^{\bar{n} × 5}`. -/
  strainMat : M → Matrix Nbar (Fin 5) ℝ
  /-- Dirichlet displacement boundary condition matrix `D ∈ ℝ^{d × \bar{n}}`. -/
  dirichletMat : Matrix Didx Nbar ℝ
  /-- Contact inner-normal matrix `C_n ∈ ℝ^{c × \bar{n}}`. -/
  contactNormal : Matrix Cidx Nbar ℝ
  /-- Initial obstacle gaps `g ∈ ℝ^c`. -/
  gap : Cidx → ℝ
  /-- External nodal load vector `f ∈ ℝ^{\bar{n}}`. -/
  load : Nbar → ℝ

/-- Linear density filter operator `ρ = H x` mapping design densities `x : M → ℝ` to physical
densities `ρ : M → ℝ`. -/
@[ext]
structure DensityFilter (M : Type*) where
  /-- Filter matrix `H ∈ ℝ^{m × m}`. -/
  mat : Matrix M M ℝ

namespace DensityFilter

variable {M : Type*} [Fintype M]

/-- Filtered physical density vector `ρ = H *ᵥ x`. -/
def apply (F : DensityFilter M) (x : M → ℝ) : M → ℝ :=
  F.mat *ᵥ x

lemma apply_def (F : DensityFilter M) (x : M → ℝ) : F.apply x = F.mat *ᵥ x := rfl

/-- Entrywise nonnegativity of `DensityFilter.apply` for nonnegative filters and inputs. -/
theorem apply_nonneg (F : DensityFilter M) (hF : ∀ i j, 0 ≤ F.mat i j)
    {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) (i : M) : 0 ≤ F.apply x i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hF i j) (hx j)

/-- Filtered continuum topology design feasibility `ρ = H x`, `0 ≤ x ≤ 1`, `∑ e, ρ_e ≤ v`. -/
def PrimalFeasible (F : DensityFilter M) (v : ℝ) (ρ x : M → ℝ) : Prop :=
  ρ = F.apply x ∧ (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ ∑ e : M, ρ e ≤ v

lemma primalFeasible_def (F : DensityFilter M) (v : ℝ) (ρ x : M → ℝ) :
    F.PrimalFeasible v ρ x =
      (ρ = F.apply x ∧ (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ ∑ e : M, ρ e ≤ v) := rfl

@[simp, grind =] lemma primalFeasible_iff {F : DensityFilter M} {v : ℝ} {ρ x : M → ℝ} :
    F.PrimalFeasible v ρ x ↔
      ρ = F.apply x ∧ (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ ∑ e : M, ρ e ≤ v := Iff.rfl

end DensityFilter

namespace ContinuumBody

section CoreContinuum

variable {M Nbar Didx Cidx : Type*} (B : ContinuumBody M Nbar Didx Cidx)

/-- Element stiffness matrix `K_e = B_e κ B_eᵀ` for finite element `e`. -/
def elemStiffness (e : M) : Matrix Nbar Nbar ℝ :=
  B.strainMat e * (B.kappa : Matrix (Fin 5) (Fin 5) ℝ) * (B.strainMat e)ᵀ

lemma elemStiffness_def (e : M) :
    B.elemStiffness e =
      B.strainMat e * (B.kappa : Matrix (Fin 5) (Fin 5) ℝ) * (B.strainMat e)ᵀ := rfl

/-- Element stiffness `K_e` is symmetric. -/
theorem isSymm_elemStiffness (e : M) : (B.elemStiffness e).IsSymm := by
  have hκ : ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ))ᵀ = (B.kappa : Matrix (Fin 5) (Fin 5) ℝ) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact B.kappa.prop.isHermitian.eq
  rw [Matrix.IsSymm, elemStiffness_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hκ, Matrix.mul_assoc]

/-- Quadratic form identity `uᵀ K_e u = (B_eᵀ u)ᵀ κ (B_eᵀ u)`. -/
theorem dotProduct_elemStiffness_mulVec [Fintype Nbar] (e : M) (u : Nbar → ℝ) :
    u ⬝ᵥ (B.elemStiffness e *ᵥ u) =
      ((B.strainMat e)ᵀ *ᵥ u) ⬝ᵥ
        ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ ((B.strainMat e)ᵀ *ᵥ u)) := by
  rw [elemStiffness_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Every element stiffness matrix `K_e` is positive semidefinite. -/
theorem posSemidef_elemStiffness (e : M) : (B.elemStiffness e).PosSemidef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (B.isSymm_elemStiffness e), fun y ↦ ?_⟩
  let u : y.support → ℝ := fun i ↦ y i
  let B' : Matrix y.support (Fin 5) ℝ := Matrix.of fun i p ↦ B.strainMat e i.1 p
  let v : Fin 5 → ℝ := B'ᵀ *ᵥ u
  have hquad : (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * B.elemStiffness e i j * yj) =
      u ⬝ᵥ ((B' * (B.kappa : Matrix (Fin 5) (Fin 5) ℝ) * B'ᵀ) *ᵥ u) := by
    simp only [star_trivial, Finsupp.sum, elemStiffness_def, dotProduct, mulVec, Matrix.mul_apply,
      Matrix.transpose_apply, B', Matrix.of_apply, u]
    rw [← Finset.sum_attach (s := y.support)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_attach (s := y.support)]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simpa only [star_trivial, v] using B.kappa.prop.posSemidef.dotProduct_mulVec_nonneg v

/-- Global SIMP stiffness matrix `K(ρ) = ∑ e, ρ_e^p K_e`. -/
def stiffness [Fintype M] (ρ : M → ℝ) : Matrix Nbar Nbar ℝ :=
  ∑ e : M, (ρ e ^ B.penalPower) • B.elemStiffness e

lemma stiffness_def [Fintype M] (ρ : M → ℝ) :
    B.stiffness ρ = ∑ e : M, (ρ e ^ B.penalPower) • B.elemStiffness e := rfl

/-- Global SIMP stiffness matrix `K(ρ)` is symmetric. -/
theorem isSymm_stiffness [Fintype M] (ρ : M → ℝ) : (B.stiffness ρ).IsSymm := by
  rw [Matrix.IsSymm, stiffness_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.transpose_smul, (B.isSymm_elemStiffness e).eq]

/-- Global SIMP strain energy identity `uᵀ K(ρ) u = ∑ e, ρ_e^p ((B_eᵀ u)ᵀ κ (B_eᵀ u))`. -/
theorem dotProduct_stiffness_mulVec [Fintype M] [Fintype Nbar] (ρ : M → ℝ) (u : Nbar → ℝ) :
    u ⬝ᵥ (B.stiffness ρ *ᵥ u) =
      ∑ e : M, (ρ e ^ B.penalPower) *
        (((B.strainMat e)ᵀ *ᵥ u) ⬝ᵥ
          ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ ((B.strainMat e)ᵀ *ᵥ u))) := by
  rw [stiffness_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, B.dotProduct_elemStiffness_mulVec]

/-- Global SIMP stiffness matrix `K(ρ)` is positive semidefinite for `∀ e, 0 ≤ ρ e`. -/
theorem posSemidef_stiffness [Fintype M] {ρ : M → ℝ} (hρ : ∀ e, 0 ≤ ρ e) :
    (B.stiffness ρ).PosSemidef := by
  rw [stiffness_def]
  exact Matrix.posSemidef_sum Finset.univ fun e _ ↦
    (B.posSemidef_elemStiffness e).smul (Real.rpow_nonneg (hρ e) _)

/-- Admissible nodal displacement constraints `D u = 0` and `C_n u ≤ g`. -/
def AdmissibleDisp [Fintype Nbar] (u : Nbar → ℝ) : Prop :=
  B.dirichletMat *ᵥ u = 0 ∧ ∀ j : Cidx, (B.contactNormal *ᵥ u) j ≤ B.gap j

lemma admissibleDisp_def [Fintype Nbar] (u : Nbar → ℝ) :
    B.AdmissibleDisp u =
      (B.dirichletMat *ᵥ u = 0 ∧ ∀ j : Cidx, (B.contactNormal *ᵥ u) j ≤ B.gap j) := rfl

@[simp, grind =] lemma admissibleDisp_iff [Fintype Nbar] {u : Nbar → ℝ} :
    B.AdmissibleDisp u ↔
      B.dirichletMat *ᵥ u = 0 ∧ ∀ j : Cidx, (B.contactNormal *ᵥ u) j ≤ B.gap j := Iff.rfl

/-- Zero displacement is admissible whenever all initial gaps are nonnegative. -/
theorem admissibleDisp_zero [Fintype Nbar] (hg : ∀ j, 0 ≤ B.gap j) : B.AdmissibleDisp 0 := by
  simp [hg]

/-- Continuum potential compliance quadratic objective `2 fᵀ u - uᵀ K(ρ) u`. -/
def complianceObj [Fintype M] [Fintype Nbar] (ρ : M → ℝ) (u : Nbar → ℝ) : ℝ :=
  2 * (B.load ⬝ᵥ u) - u ⬝ᵥ (B.stiffness ρ *ᵥ u)

lemma complianceObj_def [Fintype M] [Fintype Nbar] (ρ : M → ℝ) (u : Nbar → ℝ) :
    B.complianceObj ρ u = 2 * (B.load ⬝ᵥ u) - u ⬝ᵥ (B.stiffness ρ *ᵥ u) := rfl

@[simp, grind =] lemma complianceObj_zero [Fintype M] [Fintype Nbar] (ρ : M → ℝ) :
    B.complianceObj ρ 0 = 0 := by
  simp [complianceObj_def]

/-- Extended-real continuum compliance `π(ρ)`. -/
def compliance [Fintype M] [Fintype Nbar] (ρ : M → ℝ) : EReal :=
  sSup ((fun u ↦ (B.complianceObj ρ u : EReal)) '' {u | B.AdmissibleDisp u})

lemma compliance_def [Fintype M] [Fintype Nbar] (ρ : M → ℝ) :
    B.compliance ρ =
      sSup ((fun u ↦ (B.complianceObj ρ u : EReal)) '' {u | B.AdmissibleDisp u}) := rfl

/-- Any admissible displacement gives a lower bound on `ContinuumBody.compliance`. -/
theorem le_compliance_of_admissible [Fintype M] [Fintype Nbar] {ρ : M → ℝ} {u : Nbar → ℝ}
    (hu : B.AdmissibleDisp u) : (B.complianceObj ρ u : EReal) ≤ B.compliance ρ :=
  le_sSup ⟨u, hu, rfl⟩

/-- Upper-bound characterization of `ContinuumBody.compliance`. -/
theorem compliance_le_iff [Fintype M] [Fintype Nbar] {ρ : M → ℝ} {a : EReal} :
    B.compliance ρ ≤ a ↔ ∀ u, B.AdmissibleDisp u → (B.complianceObj ρ u : EReal) ≤ a := by
  rw [compliance_def, sSup_le_iff]
  exact ⟨fun h u hu ↦ h (B.complianceObj ρ u : EReal) ⟨u, hu, rfl⟩,
    fun h y ⟨u, hu, hxy⟩ ↦ hxy ▸ h u hu⟩

/-- Nonnegativity of continuum compliance whenever all initial gaps satisfy `0 ≤ g_j`. -/
theorem zero_le_compliance [Fintype M] [Fintype Nbar] (hg : ∀ j, 0 ≤ B.gap j) (ρ : M → ℝ) :
    (0 : EReal) ≤ B.compliance ρ := by
  simpa using B.le_compliance_of_admissible (ρ := ρ) (B.admissibleDisp_zero hg)

/-- Complementary objective for the continuum body in `(u, c)`. -/
def complementaryObj [Fintype M] [Fintype Nbar]
    (ρ : M → ℝ) (u : Nbar → ℝ) (c : M → Fin 5 → ℝ) : ℝ :=
  2 * (B.load ⬝ᵥ u) -
    ∑ e : M, (ρ e ^ B.penalPower) * (c e ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ c e))

lemma complementaryObj_def [Fintype M] [Fintype Nbar]
    (ρ : M → ℝ) (u : Nbar → ℝ) (c : M → Fin 5 → ℝ) :
    B.complementaryObj ρ u c = 2 * (B.load ⬝ᵥ u) -
      ∑ e : M, (ρ e ^ B.penalPower) *
        (c e ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ c e)) := rfl

/-- Continuum complementary compliance value in `EReal`. -/
def complementaryCompliance [Fintype M] [Fintype Nbar] (ρ : M → ℝ) : EReal :=
  sSup ((fun p : (Nbar → ℝ) × (M → Fin 5 → ℝ) ↦ (B.complementaryObj ρ p.1 p.2 : EReal)) ''
    {p | (∀ e, p.2 e = (B.strainMat e)ᵀ *ᵥ p.1) ∧ B.AdmissibleDisp p.1})

lemma complementaryCompliance_def [Fintype M] [Fintype Nbar] (ρ : M → ℝ) :
    B.complementaryCompliance ρ = sSup ((fun p : (Nbar → ℝ) × (M → Fin 5 → ℝ) ↦
        (B.complementaryObj ρ p.1 p.2 : EReal)) ''
      {p | (∀ e, p.2 e = (B.strainMat e)ᵀ *ᵥ p.1) ∧ B.AdmissibleDisp p.1}) := rfl

/-- Any compatible admissible `(u, c)` bounds `ContinuumBody.complementaryCompliance` below. -/
theorem le_complementaryCompliance_of_feasible [Fintype M] [Fintype Nbar] {ρ : M → ℝ}
    {u : Nbar → ℝ} {c : M → Fin 5 → ℝ} (hc : ∀ e, c e = (B.strainMat e)ᵀ *ᵥ u)
    (hu : B.AdmissibleDisp u) :
    (B.complementaryObj ρ u c : EReal) ≤ B.complementaryCompliance ρ :=
  le_sSup ⟨(u, c), ⟨hc, hu⟩, rfl⟩

/-- Upper-bound characterization of `ContinuumBody.complementaryCompliance`. -/
theorem complementaryCompliance_le_iff [Fintype M] [Fintype Nbar] {ρ : M → ℝ} {a : EReal} :
    B.complementaryCompliance ρ ≤ a ↔
      ∀ u c, (∀ e, c e = (B.strainMat e)ᵀ *ᵥ u) → B.AdmissibleDisp u →
        (B.complementaryObj ρ u c : EReal) ≤ a := by
  rw [complementaryCompliance_def, sSup_le_iff]
  exact ⟨fun h u c hc hu ↦ h (B.complementaryObj ρ u c : EReal) ⟨(u, c), ⟨hc, hu⟩, rfl⟩,
    fun h y ⟨p, ⟨hc, hu⟩, hpy⟩ ↦ hpy ▸ h p.1 p.2 hc hu⟩

/-- Continuum dual compliance objective `∑ e, w_e - 2 gᵀ r`. -/
def continuumDualObj [Fintype M] [Fintype Cidx] (w : M → ℝ) (r : Cidx → ℝ) : ℝ :=
  ∑ e : M, w e - 2 * (B.gap ⬝ᵥ r)

lemma continuumDualObj_def [Fintype M] [Fintype Cidx] (w : M → ℝ) (r : Cidx → ℝ) :
    B.continuumDualObj w r = ∑ e : M, w e - 2 * (B.gap ⬝ᵥ r) := rfl

/-- Repaired continuum dual feasibility predicate (`0 ≤ w_e` included). -/
def ContinuumDualFeasible [Fintype M] [Fintype Didx] [Fintype Cidx]
    (ρ w : M → ℝ) (s : M → Fin 5 → ℝ) (t : Didx → ℝ) (r : Cidx → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧
  (∀ e, s e ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ s e) ≤ w e * (ρ e ^ B.penalPower)) ∧
  (∑ e : M, B.strainMat e *ᵥ s e = B.load + B.dirichletMatᵀ *ᵥ t + B.contactNormalᵀ *ᵥ r) ∧
  (∀ j, r j ≤ 0)

lemma continuumDualFeasible_def [Fintype M] [Fintype Didx] [Fintype Cidx]
    (ρ w : M → ℝ) (s : M → Fin 5 → ℝ) (t : Didx → ℝ) (r : Cidx → ℝ) :
    B.ContinuumDualFeasible ρ w s t r =
      ((∀ e, 0 ≤ w e) ∧
      (∀ e, s e ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ s e) ≤
        w e * (ρ e ^ B.penalPower)) ∧
      (∑ e : M, B.strainMat e *ᵥ s e =
        B.load + B.dirichletMatᵀ *ᵥ t + B.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0)) := rfl

@[simp, grind =] lemma continuumDualFeasible_iff [Fintype M] [Fintype Didx] [Fintype Cidx]
    {ρ w : M → ℝ} {s : M → Fin 5 → ℝ} {t : Didx → ℝ} {r : Cidx → ℝ} :
    B.ContinuumDualFeasible ρ w s t r ↔
      (∀ e, 0 ≤ w e) ∧
      (∀ e, s e ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ s e) ≤
        w e * (ρ e ^ B.penalPower)) ∧
      (∑ e : M, B.strainMat e *ᵥ s e =
        B.load + B.dirichletMatᵀ *ᵥ t + B.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0) := Iff.rfl

/-- Extended-real optimal value of the repaired continuum dual problem. -/
def continuumDualVal [Fintype M] [Fintype Didx] [Fintype Cidx] (ρ : M → ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (M → Fin 5 → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
      (B.continuumDualObj d.1 d.2.2.2 : EReal)) ''
    {d | B.ContinuumDualFeasible ρ d.1 d.2.1 d.2.2.1 d.2.2.2})

lemma continuumDualVal_def [Fintype M] [Fintype Didx] [Fintype Cidx] (ρ : M → ℝ) :
    B.continuumDualVal ρ = sInf ((fun d : (M → ℝ) × (M → Fin 5 → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
        (B.continuumDualObj d.1 d.2.2.2 : EReal)) ''
      {d | B.ContinuumDualFeasible ρ d.1 d.2.1 d.2.2.1 d.2.2.2}) := rfl

/-- Any repaired continuum dual-feasible tuple bounds `ContinuumBody.continuumDualVal ρ`. -/
theorem continuumDualVal_le_of_feasible [Fintype M] [Fintype Didx] [Fintype Cidx]
    {ρ w : M → ℝ} {s : M → Fin 5 → ℝ} {t : Didx → ℝ} {r : Cidx → ℝ}
    (hd : B.ContinuumDualFeasible ρ w s t r) :
    B.continuumDualVal ρ ≤ (B.continuumDualObj w r : EReal) :=
  sInf_le ⟨(w, s, t, r), hd, rfl⟩

/-- Lower-bound characterization of `ContinuumBody.continuumDualVal`. -/
theorem le_continuumDualVal_iff [Fintype M] [Fintype Didx] [Fintype Cidx]
    {ρ : M → ℝ} {a : EReal} :
    a ≤ B.continuumDualVal ρ ↔
      ∀ w s t r, B.ContinuumDualFeasible ρ w s t r → a ≤ (B.continuumDualObj w r : EReal) := by
  rw [continuumDualVal_def, le_sInf_iff]
  exact ⟨fun h w s t r hd ↦ h (B.continuumDualObj w r : EReal) ⟨(w, s, t, r), hd, rfl⟩,
    fun h y ⟨d, hd, hdy⟩ ↦ hdy ▸ h d.1 d.2.1 d.2.2.1 d.2.2.2 hd⟩

/-- Unguarded continuum dual feasibility (omitting `0 ≤ w_e`), matching the literal unguarded
continuum dual compliance problem before repair. -/
def ContinuumDualFeasibleUnguarded [Fintype M] [Fintype Didx] [Fintype Cidx]
    (ρ w : M → ℝ) (s : M → Fin 5 → ℝ) (t : Didx → ℝ) (r : Cidx → ℝ) : Prop :=
  (∀ e, s e ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ s e) ≤ w e * (ρ e ^ B.penalPower)) ∧
  (∑ e : M, B.strainMat e *ᵥ s e = B.load + B.dirichletMatᵀ *ᵥ t + B.contactNormalᵀ *ᵥ r) ∧
  (∀ j, r j ≤ 0)

lemma continuumDualFeasibleUnguarded_def [Fintype M] [Fintype Didx] [Fintype Cidx]
    (ρ w : M → ℝ) (s : M → Fin 5 → ℝ) (t : Didx → ℝ) (r : Cidx → ℝ) :
    B.ContinuumDualFeasibleUnguarded ρ w s t r =
      ((∀ e, s e ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ s e) ≤
        w e * (ρ e ^ B.penalPower)) ∧
      (∑ e : M, B.strainMat e *ᵥ s e =
        B.load + B.dirichletMatᵀ *ᵥ t + B.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0)) := rfl

@[simp, grind =] lemma continuumDualFeasibleUnguarded_iff
    [Fintype M] [Fintype Didx] [Fintype Cidx]
    {ρ w : M → ℝ} {s : M → Fin 5 → ℝ} {t : Didx → ℝ} {r : Cidx → ℝ} :
    B.ContinuumDualFeasibleUnguarded ρ w s t r ↔
      (∀ e, s e ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ s e) ≤
        w e * (ρ e ^ B.penalPower)) ∧
      (∑ e : M, B.strainMat e *ᵥ s e =
        B.load + B.dirichletMatᵀ *ᵥ t + B.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0) := Iff.rfl

/-- Optimal value of the unguarded continuum dual compliance problem. -/
def continuumDualValUnguarded [Fintype M] [Fintype Didx] [Fintype Cidx] (ρ : M → ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (M → Fin 5 → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
      (B.continuumDualObj d.1 d.2.2.2 : EReal)) ''
    {d | B.ContinuumDualFeasibleUnguarded ρ d.1 d.2.1 d.2.2.1 d.2.2.2})

lemma continuumDualValUnguarded_def [Fintype M] [Fintype Didx] [Fintype Cidx] (ρ : M → ℝ) :
    B.continuumDualValUnguarded ρ =
      sInf ((fun d : (M → ℝ) × (M → Fin 5 → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
          (B.continuumDualObj d.1 d.2.2.2 : EReal)) ''
        {d | B.ContinuumDualFeasibleUnguarded ρ d.1 d.2.1 d.2.2.1 d.2.2.2}) := rfl

/-- Any unguarded continuum dual-feasible tuple bounds `continuumDualValUnguarded ρ` above. -/
theorem continuumDualValUnguarded_le_of_feasible [Fintype M] [Fintype Didx] [Fintype Cidx]
    {ρ w : M → ℝ} {s : M → Fin 5 → ℝ} {t : Didx → ℝ} {r : Cidx → ℝ}
    (hd : B.ContinuumDualFeasibleUnguarded ρ w s t r) :
    B.continuumDualValUnguarded ρ ≤ (B.continuumDualObj w r : EReal) :=
  sInf_le ⟨(w, s, t, r), hd, rfl⟩

/-- Extended-real optimal value of the filtered continuum topology optimization problem. -/
def topologyPrimalVal [Fintype M] [Fintype Nbar] (F : DensityFilter M) (v : ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (M → ℝ) ↦ B.compliance d.1) ''
    {d | F.PrimalFeasible v d.1 d.2})

lemma topologyPrimalVal_def [Fintype M] [Fintype Nbar] (F : DensityFilter M) (v : ℝ) :
    B.topologyPrimalVal F v = sInf ((fun d : (M → ℝ) × (M → ℝ) ↦ B.compliance d.1) ''
      {d | F.PrimalFeasible v d.1 d.2}) := rfl

/-- Any primal-feasible filtered design `(ρ, x)` bounds `topologyPrimalVal F v` above. -/
theorem topologyPrimalVal_le_of_feasible [Fintype M] [Fintype Nbar] {F : DensityFilter M}
    {v : ℝ} {ρ x : M → ℝ} (hx : F.PrimalFeasible v ρ x) :
    B.topologyPrimalVal F v ≤ B.compliance ρ :=
  sInf_le ⟨(ρ, x), hx, rfl⟩

/-- Lower-bound characterization of `ContinuumBody.topologyPrimalVal`. -/
theorem le_topologyPrimalVal_iff [Fintype M] [Fintype Nbar] {F : DensityFilter M}
    {v : ℝ} {a : EReal} :
    a ≤ B.topologyPrimalVal F v ↔ ∀ ρ x, F.PrimalFeasible v ρ x → a ≤ B.compliance ρ := by
  rw [topologyPrimalVal_def, le_sInf_iff]
  exact ⟨fun h ρ x hx ↦ h (B.compliance ρ) ⟨(ρ, x), hx, rfl⟩,
    fun h y ⟨p, hp, hpy⟩ ↦ hpy ▸ h p.1 p.2 hp⟩

/-- Repaired feasibility predicate for the dualized continuum topology optimization problem. -/
def ContactTopologyFeasible [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (v : ℝ) (ρ x w : M → ℝ) (s : M → Fin 5 → ℝ)
    (t : Didx → ℝ) (r : Cidx → ℝ) : Prop :=
  B.ContinuumDualFeasible ρ w s t r ∧ F.PrimalFeasible v ρ x

lemma contactTopologyFeasible_def [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (v : ℝ) (ρ x w : M → ℝ) (s : M → Fin 5 → ℝ)
    (t : Didx → ℝ) (r : Cidx → ℝ) :
    B.ContactTopologyFeasible F v ρ x w s t r =
      (B.ContinuumDualFeasible ρ w s t r ∧ F.PrimalFeasible v ρ x) := rfl

@[simp, grind =] lemma contactTopologyFeasible_iff [Fintype M] [Fintype Didx] [Fintype Cidx]
    {F : DensityFilter M} {v : ℝ} {ρ x w : M → ℝ} {s : M → Fin 5 → ℝ}
    {t : Didx → ℝ} {r : Cidx → ℝ} :
    B.ContactTopologyFeasible F v ρ x w s t r ↔
      B.ContinuumDualFeasible ρ w s t r ∧ F.PrimalFeasible v ρ x := Iff.rfl

/-- Extended-real optimal value of the repaired dualized continuum topology optimization problem. -/
def contactTopologyVal [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (v : ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (M → ℝ) × (M → ℝ) × (M → Fin 5 → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
      (B.continuumDualObj d.2.2.1 d.2.2.2.2.2 : EReal)) ''
    {d | B.ContactTopologyFeasible F v d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2})

lemma contactTopologyVal_def [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (v : ℝ) :
    B.contactTopologyVal F v = sInf
      ((fun d : (M → ℝ) × (M → ℝ) × (M → ℝ) × (M → Fin 5 → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
        (B.continuumDualObj d.2.2.1 d.2.2.2.2.2 : EReal)) ''
      {d | B.ContactTopologyFeasible F v d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2}) :=
  rfl

/-- Any repaired contact-topology-feasible tuple bounds `contactTopologyVal F v` above. -/
theorem contactTopologyVal_le_of_feasible [Fintype M] [Fintype Didx] [Fintype Cidx]
    {F : DensityFilter M} {v : ℝ} {ρ x w : M → ℝ} {s : M → Fin 5 → ℝ}
    {t : Didx → ℝ} {r : Cidx → ℝ}
    (hd : B.ContactTopologyFeasible F v ρ x w s t r) :
    B.contactTopologyVal F v ≤ (B.continuumDualObj w r : EReal) :=
  sInf_le ⟨(ρ, x, w, s, t, r), hd, rfl⟩

/-- Lower-bound characterization of `ContinuumBody.contactTopologyVal`. -/
theorem le_contactTopologyVal_iff [Fintype M] [Fintype Didx] [Fintype Cidx]
    {F : DensityFilter M} {v : ℝ} {a : EReal} :
    a ≤ B.contactTopologyVal F v ↔
      ∀ ρ x w s t r, B.ContactTopologyFeasible F v ρ x w s t r →
        a ≤ (B.continuumDualObj w r : EReal) := by
  rw [contactTopologyVal_def, le_sInf_iff]
  exact ⟨fun h ρ x w s t r hd ↦ h (B.continuumDualObj w r : EReal) ⟨(ρ, x, w, s, t, r), hd, rfl⟩,
    fun h y ⟨d, hd, hdy⟩ ↦ hdy ▸ h d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 hd⟩

/-- Unguarded feasibility predicate for the dualized continuum topology problem (`0 ≤ w_e` omitted),
matching the literal source display. -/
def ContactTopologyFeasibleUnguarded [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (v : ℝ) (ρ x w : M → ℝ) (s : M → Fin 5 → ℝ)
    (t : Didx → ℝ) (r : Cidx → ℝ) : Prop :=
  B.ContinuumDualFeasibleUnguarded ρ w s t r ∧ F.PrimalFeasible v ρ x

lemma contactTopologyFeasibleUnguarded_def [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (v : ℝ) (ρ x w : M → ℝ) (s : M → Fin 5 → ℝ)
    (t : Didx → ℝ) (r : Cidx → ℝ) :
    B.ContactTopologyFeasibleUnguarded F v ρ x w s t r =
      (B.ContinuumDualFeasibleUnguarded ρ w s t r ∧ F.PrimalFeasible v ρ x) := rfl

@[simp, grind =] lemma contactTopologyFeasibleUnguarded_iff
    [Fintype M] [Fintype Didx] [Fintype Cidx]
    {F : DensityFilter M} {v : ℝ} {ρ x w : M → ℝ} {s : M → Fin 5 → ℝ}
    {t : Didx → ℝ} {r : Cidx → ℝ} :
    B.ContactTopologyFeasibleUnguarded F v ρ x w s t r ↔
      B.ContinuumDualFeasibleUnguarded ρ w s t r ∧ F.PrimalFeasible v ρ x := Iff.rfl

/-- Optimal value of the unguarded dualized continuum topology optimization problem. -/
def contactTopologyValUnguarded [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (v : ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (M → ℝ) × (M → ℝ) × (M → Fin 5 → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
      (B.continuumDualObj d.2.2.1 d.2.2.2.2.2 : EReal)) ''
    {d | B.ContactTopologyFeasibleUnguarded F v
      d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2})

lemma contactTopologyValUnguarded_def [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (v : ℝ) :
    B.contactTopologyValUnguarded F v = sInf
      ((fun d : (M → ℝ) × (M → ℝ) × (M → ℝ) × (M → Fin 5 → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
        (B.continuumDualObj d.2.2.1 d.2.2.2.2.2 : EReal)) ''
      {d | B.ContactTopologyFeasibleUnguarded F v
        d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2}) := rfl

/-- Any unguarded contact-topology-feasible tuple bounds `contactTopologyValUnguarded F v`. -/
theorem contactTopologyValUnguarded_le_of_feasible [Fintype M] [Fintype Didx] [Fintype Cidx]
    {F : DensityFilter M} {v : ℝ} {ρ x w : M → ℝ} {s : M → Fin 5 → ℝ}
    {t : Didx → ℝ} {r : Cidx → ℝ}
    (hd : B.ContactTopologyFeasibleUnguarded F v ρ x w s t r) :
    B.contactTopologyValUnguarded F v ≤ (B.continuumDualObj w r : EReal) :=
  sInf_le ⟨(ρ, x, w, s, t, r), hd, rfl⟩

/-- Linearized SIMP factor `p * ρk^(p - 1) * ρ + (1 - p) * ρk^p` at incumbent density `ρk`. -/
def simpLinearizedFactor (p ρk ρ : ℝ) : ℝ :=
  p * ρk ^ (p - 1) * ρ + (1 - p) * ρk ^ p

lemma simpLinearizedFactor_def (p ρk ρ : ℝ) :
    simpLinearizedFactor p ρk ρ = p * ρk ^ (p - 1) * ρ + (1 - p) * ρk ^ p := rfl

@[simp, grind =] lemma simpLinearizedFactor_self {p ρ : ℝ} (hp : p ≠ 0) (hρ : 0 ≤ ρ) :
    simpLinearizedFactor p ρ ρ = ρ ^ p := by
  rw [simpLinearizedFactor_def]
  rcases eq_or_lt_of_le hρ with rfl | hpos
  · simp [Real.zero_rpow hp]
  · have hmul : ρ ^ (p - 1) * ρ = ρ ^ p := by
      calc ρ ^ (p - 1) * ρ = ρ ^ (p - 1) * ρ ^ (1 : ℝ) := by simp
        _ = ρ ^ (p - 1 + 1) := (Real.rpow_add hpos _ _).symm
        _ = ρ ^ p := by ring_nf
    calc p * ρ ^ (p - 1) * ρ + (1 - p) * ρ ^ p
        = p * (ρ ^ (p - 1) * ρ) + (1 - p) * ρ ^ p := by ring
      _ = p * ρ ^ p + (1 - p) * ρ ^ p := by rw [hmul]
      _ = ρ ^ p := by ring

/-- Feasibility predicate for the sequential SOCP subproblem at incumbent density `ρk`,
replacing `w_e ρ_e^p ≥ s_eᵀ κ⁻¹ s_e` with the rotated cone constraint
`(κ⁻¹/² s_e, w_e, L_p(ρk_e, ρ_e)) ∈ \mathcal{K}^7`. -/
def LinearizedSOCPFeasible [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (v : ℝ) (ρk ρ x w : M → ℝ) (s : M → Fin 5 → ℝ)
    (t : Didx → ℝ) (r : Cidx → ℝ) : Prop :=
  (∀ e, isRotatedSOC ((B.kappa.invSqrt : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ s e)
      (w e) (simpLinearizedFactor B.penalPower (ρk e) (ρ e))) ∧
  (∑ e : M, B.strainMat e *ᵥ s e = B.load + B.dirichletMatᵀ *ᵥ t + B.contactNormalᵀ *ᵥ r) ∧
  (∀ j, r j ≤ 0) ∧
  F.PrimalFeasible v ρ x

lemma linearizedSOCPFeasible_def [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (v : ℝ) (ρk ρ x w : M → ℝ) (s : M → Fin 5 → ℝ)
    (t : Didx → ℝ) (r : Cidx → ℝ) :
    B.LinearizedSOCPFeasible F v ρk ρ x w s t r =
      ((∀ e, isRotatedSOC ((B.kappa.invSqrt : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ s e)
          (w e) (simpLinearizedFactor B.penalPower (ρk e) (ρ e))) ∧
      (∑ e : M, B.strainMat e *ᵥ s e = B.load + B.dirichletMatᵀ *ᵥ t + B.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0) ∧
      F.PrimalFeasible v ρ x) := rfl

@[simp, grind =] lemma linearizedSOCPFeasible_iff [Fintype M] [Fintype Didx] [Fintype Cidx]
    {F : DensityFilter M} {v : ℝ} {ρk ρ x w : M → ℝ} {s : M → Fin 5 → ℝ}
    {t : Didx → ℝ} {r : Cidx → ℝ} :
    B.LinearizedSOCPFeasible F v ρk ρ x w s t r ↔
      (∀ e, isRotatedSOC ((B.kappa.invSqrt : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ s e)
          (w e) (simpLinearizedFactor B.penalPower (ρk e) (ρ e))) ∧
      (∑ e : M, B.strainMat e *ᵥ s e = B.load + B.dirichletMatᵀ *ᵥ t + B.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0) ∧
      F.PrimalFeasible v ρ x := Iff.rfl

end CoreContinuum

end ContinuumBody

end Papers.arxiv_2011_07732
