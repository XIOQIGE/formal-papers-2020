module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Bryc, Jacek Wesołowski,
   Agnieszka Zięba, "Flows in near algebras with applications to harnesses", arXiv:2007.03082,
   https://arxiv.org/abs/2007.03082, DOI: https://doi.org/10.4064/cm8549-1-2022. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2007_03082.ScalarSpanFlows

import Mathlib.Tactic.FinCases

/-!
# Double Near Algebra and Two-Way Flows for Quadratic Harnesses

Formalization of Section 3.2 (`main.tex` lines 929--1090) of Bryc--Wesołowski--Zięba
(*Flows in near algebras with applications to harnesses*, `arXiv:2007.03082v3`):
`QHDNA` (`ℝ⁶ × ℝ²`) with multiplications `⋉` and `⋊`, neutral elements, explicit inverses, and
`QHDNA.lowerPair`; Example 3.12 (`kontrprzykladGen`, `kontrprzykladFamily`); and Theorem 3.13 with
generator characterization Eq. (3.34).

## Main declarations
- `QHDNA`, `QHDNA.linearEquiv`, `QHDNA.rmul_def`, `QHDNA.lmul_def`, `QHDNA.lone_def`,
  `QHDNA.rone_def`, `QHDNA.lunit`, `QHDNA.runit`, `QHDNA.isLUnit_iff`, `QHDNA.isRUnit_iff`,
  `QHDNA.lowerPair`, `QHDNA.isTwoWayFlow_lowerPair`, `QHDNA.isFlowGenerator_lowerPair`,
  `QHDNA.mem_Icc_and_add_nonneg_of_isFlowGenerator`
- `kontrprzykladGen`, `kontrprzykladFamily`, `isLUnit_and_isRUnit_kontrprzykladFamily`,
  `kontrprzykladFamily_lmul_ne`, `not_isTwoWayFlow_kontrprzykladFamily`,
  `not_isFlowGenerator_kontrprzykladGen`
- `qhFlowDenom`, `qhFlowDenom_pos`, `qhFlowGen`, `qhTwoWayFlow`, `qhTwoWayFlow_eq_gen`,
  `isTwoWayFlow_qhTwoWayFlow`, `isFlowGenerator_qhFlowGen_iff`, `isTwoWayFlow_qhdna_iff`

## Source correspondence
- `main.tex` (Section 3.2, lines 929--1090): Eqs. (3.26)--(3.31) (`QHDNA`,
  `QHDNA.lunit`, `QHDNA.runit`, `QHDNA.isLUnit_iff`, `QHDNA.isRUnit_iff`), Eq. (3.32)
  (`QHDNA.lowerPair`, `QHDNA.mem_Icc_and_add_nonneg_of_isFlowGenerator`), Example 3.12
  (`kontrprzykladGen`, `kontrprzykladFamily`, `not_isTwoWayFlow_kontrprzykladFamily`,
  `not_isFlowGenerator_kontrprzykladGen`), Theorem 3.13, Eqs. (3.33)--(3.34)
  (`qhFlowDenom_pos`, `isTwoWayFlow_qhTwoWayFlow`,
  `isFlowGenerator_qhFlowGen_iff`, `isTwoWayFlow_qhdna_iff`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_03082

open DoubleNearAlgebra
open scoped DoubleNearAlgebra
open DoubleMonoid (lone rone lmul_assoc lone_lmul lmul_lone rmul_assoc rone_rmul rmul_rone)

/-! ### 1. Quadratic-harness double near algebra `QHDNA` -/

/-- Underlying real vector space `ℝ⁶ × ℝ²` of the quadratic-harness double near algebra. -/
structure QHDNA where
  /-- Upper six real coordinates `(x₁, …, x₆)`. -/
  x : Fin 6 → ℝ
  /-- Lower two real coordinates `(u₁, u₂)`. -/
  u : Fin 2 → ℝ

namespace QHDNA

@[ext] theorem ext {a b : QHDNA} (hx : a.x = b.x) (hu : a.u = b.u) : a = b := by
  cases a; cases b; simp only at hx hu; subst hx hu; rfl

/-- Coordinatewise zero element of `QHDNA`. -/
instance instZero : Zero QHDNA := ⟨⟨0, 0⟩⟩
/-- Coordinatewise addition on `QHDNA`. -/
instance instAdd : Add QHDNA := ⟨fun a b ↦ ⟨a.x + b.x, a.u + b.u⟩⟩
/-- Coordinatewise negation on `QHDNA`. -/
instance instNeg : Neg QHDNA := ⟨fun a ↦ ⟨-a.x, -a.u⟩⟩
/-- Coordinatewise subtraction on `QHDNA`. -/
instance instSub : Sub QHDNA := ⟨fun a b ↦ ⟨a.x - b.x, a.u - b.u⟩⟩
/-- Coordinatewise real scalar multiplication on `QHDNA`. -/
instance instSMulReal : SMul ℝ QHDNA := ⟨fun r a ↦ ⟨r • a.x, r • a.u⟩⟩

@[simp, grind =] theorem zero_x : (0 : QHDNA).x = 0 := rfl
@[simp, grind =] theorem zero_u : (0 : QHDNA).u = 0 := rfl
@[simp, grind =] theorem add_x (a b : QHDNA) : (a + b).x = a.x + b.x := rfl
@[simp, grind =] theorem add_u (a b : QHDNA) : (a + b).u = a.u + b.u := rfl
@[simp, grind =] theorem neg_x (a : QHDNA) : (-a).x = -a.x := rfl
@[simp, grind =] theorem neg_u (a : QHDNA) : (-a).u = -a.u := rfl
@[simp, grind =] theorem sub_x (a b : QHDNA) : (a - b).x = a.x - b.x := rfl
@[simp, grind =] theorem sub_u (a b : QHDNA) : (a - b).u = a.u - b.u := rfl
@[simp, grind =] theorem smul_x (r : ℝ) (a : QHDNA) : (r • a).x = r • a.x := rfl
@[simp, grind =] theorem smul_u (r : ℝ) (a : QHDNA) : (r • a).u = r • a.u := rfl

/-- Commutative additive group structure on `QHDNA`. -/
instance instAddCommGroup : AddCommGroup QHDNA :=
  { add_assoc := fun a b c ↦ ext (add_assoc a.x b.x c.x) (add_assoc a.u b.u c.u),
    zero_add := fun a ↦ ext (zero_add a.x) (zero_add a.u),
    add_zero := fun a ↦ ext (add_zero a.x) (add_zero a.u),
    nsmul := fun n a ↦ ⟨n • a.x, n • a.u⟩, zsmul := fun n a ↦ ⟨n • a.x, n • a.u⟩,
    nsmul_zero := fun a ↦ ext (zero_smul ℕ a.x) (zero_smul ℕ a.u),
    nsmul_succ := fun n a ↦ ext (succ_nsmul a.x n) (succ_nsmul a.u n),
    sub_eq_add_neg := fun a b ↦ ext (sub_eq_add_neg a.x b.x) (sub_eq_add_neg a.u b.u),
    zsmul_zero' := fun a ↦ ext (zero_smul ℤ a.x) (zero_smul ℤ a.u),
    zsmul_succ' := fun n a ↦ ext (SubNegMonoid.zsmul_succ' n a.x) (SubNegMonoid.zsmul_succ' n a.u),
    zsmul_neg' := fun n a ↦ ext (SubNegMonoid.zsmul_neg' n a.x) (SubNegMonoid.zsmul_neg' n a.u),
    neg_add_cancel := fun a ↦ ext (neg_add_cancel a.x) (neg_add_cancel a.u),
    add_comm := fun a b ↦ ext (add_comm a.x b.x) (add_comm a.u b.u) }

/-- Real vector space structure on `QHDNA`. -/
instance instModule : Module ℝ QHDNA :=
  { one_smul := fun a ↦ ext (one_smul ℝ a.x) (one_smul ℝ a.u),
    mul_smul := fun r s a ↦ ext (mul_smul r s a.x) (mul_smul r s a.u),
    smul_zero := fun r ↦ ext (smul_zero r) (smul_zero r),
    smul_add := fun r a b ↦ ext (smul_add r a.x b.x) (smul_add r a.u b.u),
    add_smul := fun r s a ↦ ext (add_smul r s a.x) (add_smul r s a.u),
    zero_smul := fun a ↦ ext (zero_smul ℝ a.x) (zero_smul ℝ a.u) }

/-- Canonical `ℝ`-linear isomorphism `QHDNA ≃ₗ[ℝ] (Fin 6 → ℝ) × (Fin 2 → ℝ)`. -/
def linearEquiv : QHDNA ≃ₗ[ℝ] (Fin 6 → ℝ) × (Fin 2 → ℝ) where
  toFun a := (a.x, a.u)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `QHDNA.linearEquiv`. -/
theorem linearEquiv_def :
    (linearEquiv : QHDNA → (Fin 6 → ℝ) × (Fin 2 → ℝ)) = fun a ↦ (a.x, a.u) := rfl

@[simp, grind =] theorem linearEquiv_apply (a : QHDNA) : linearEquiv a = (a.x, a.u) := rfl
@[simp, grind =] theorem linearEquiv_symm_apply (p : (Fin 6 → ℝ) × (Fin 2 → ℝ)) :
    linearEquiv.symm p = ⟨p.1, p.2⟩ := rfl

/-- `QHDNA` is nontrivial. -/
instance instNontrivial : Nontrivial QHDNA :=
  ⟨⟨0, ⟨0, fun _ ↦ 1⟩, fun h ↦ zero_ne_one (congrFun (congrArg QHDNA.u h) 0)⟩⟩

/-- Double monoid structure on `QHDNA`. -/
instance instDoubleMonoid : DoubleMonoid QHDNA where
  rmul a b := ⟨![a.x 0 * b.x 0, a.x 1 * b.x 0 + a.u 0 * b.x 1,
      a.x 2 * b.x 0 + a.u 1 * b.x 1 + b.x 2, a.x 3 * b.x 0 + a.u 0 * b.x 3,
      a.x 4 * b.x 0 + a.u 1 * b.x 3 + b.x 4, a.x 5 * b.x 0 + b.x 5],
    ![a.u 0 * b.u 0, a.u 1 * b.u 0 + b.u 1]⟩
  rone := ⟨![1, 0, 0, 0, 0, 0], ![1, 0]⟩
  lmul a b := ⟨![b.x 0 + a.u 0 * b.x 1 + a.x 0 * b.x 2, a.u 1 * b.x 1 + a.x 1 * b.x 2,
      a.x 2 * b.x 2, a.x 3 * b.x 2 + b.x 3 + a.u 0 * b.x 4,
      a.x 4 * b.x 2 + a.u 1 * b.x 4, a.x 5 * b.x 2 + b.x 5],
    ![b.u 0 + a.u 0 * b.u 1, a.u 1 * b.u 1]⟩
  lone := ⟨![0, 0, 1, 0, 0, 0], ![0, 1]⟩
  lmul_assoc a b c := ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)
  lone_lmul a := ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  lmul_lone a := ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  rmul_assoc a b c := ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)
  rone_rmul a := ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  rmul_rone a := ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

theorem rmul_def (a b : QHDNA) : a ⋊ b = ⟨![a.x 0 * b.x 0, a.x 1 * b.x 0 + a.u 0 * b.x 1,
    a.x 2 * b.x 0 + a.u 1 * b.x 1 + b.x 2, a.x 3 * b.x 0 + a.u 0 * b.x 3,
    a.x 4 * b.x 0 + a.u 1 * b.x 3 + b.x 4, a.x 5 * b.x 0 + b.x 5],
  ![a.u 0 * b.u 0, a.u 1 * b.u 0 + b.u 1]⟩ := rfl
theorem lmul_def (a b : QHDNA) : a ⋉ b = ⟨![b.x 0 + a.u 0 * b.x 1 + a.x 0 * b.x 2,
    a.u 1 * b.x 1 + a.x 1 * b.x 2, a.x 2 * b.x 2, a.x 3 * b.x 2 + b.x 3 + a.u 0 * b.x 4,
    a.x 4 * b.x 2 + a.u 1 * b.x 4, a.x 5 * b.x 2 + b.x 5],
  ![b.u 0 + a.u 0 * b.u 1, a.u 1 * b.u 1]⟩ := rfl
theorem lone_def : (lone : QHDNA) = ⟨![0, 0, 1, 0, 0, 0], ![0, 1]⟩ := rfl
theorem rone_def : (rone : QHDNA) = ⟨![1, 0, 0, 0, 0, 0], ![1, 0]⟩ := rfl
@[simp, grind =] theorem rmul_x (a b : QHDNA) : (a ⋊ b).x = ![a.x 0 * b.x 0,
    a.x 1 * b.x 0 + a.u 0 * b.x 1, a.x 2 * b.x 0 + a.u 1 * b.x 1 + b.x 2,
    a.x 3 * b.x 0 + a.u 0 * b.x 3, a.x 4 * b.x 0 + a.u 1 * b.x 3 + b.x 4,
    a.x 5 * b.x 0 + b.x 5] := rfl
@[simp, grind =] theorem rmul_u (a b : QHDNA) :
    (a ⋊ b).u = ![a.u 0 * b.u 0, a.u 1 * b.u 0 + b.u 1] := rfl
@[simp, grind =] theorem lmul_x (a b : QHDNA) : (a ⋉ b).x =
    ![b.x 0 + a.u 0 * b.x 1 + a.x 0 * b.x 2, a.u 1 * b.x 1 + a.x 1 * b.x 2, a.x 2 * b.x 2,
      a.x 3 * b.x 2 + b.x 3 + a.u 0 * b.x 4, a.x 4 * b.x 2 + a.u 1 * b.x 4,
      a.x 5 * b.x 2 + b.x 5] := rfl
@[simp, grind =] theorem lmul_u (a b : QHDNA) :
    (a ⋉ b).u = ![b.u 0 + a.u 0 * b.u 1, a.u 1 * b.u 1] := rfl
@[simp, grind =] theorem lone_x : (lone : QHDNA).x = ![0, 0, 1, 0, 0, 0] := rfl
@[simp, grind =] theorem lone_u : (lone : QHDNA).u = ![0, 1] := rfl
@[simp, grind =] theorem rone_x : (rone : QHDNA).x = ![1, 0, 0, 0, 0, 0] := rfl
@[simp, grind =] theorem rone_u : (rone : QHDNA).u = ![1, 0] := rfl

/-- Real double near algebra structure on `QHDNA`. -/
instance instDoubleNearAlgebra : DoubleNearAlgebra ℝ QHDNA where
  lmul_add a b c := ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)
  lmul_smul r a b := ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)
  rmul_add a b c := ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)
  rmul_smul r a b := ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)
  rmul_lone a := ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  lmul_rone a := ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- Explicit `⋉`-inverse map on `QHDNA`. -/
def linv (a : QHDNA) : QHDNA :=
  ⟨![(a.x 1 * a.u 0 - a.x 0 * a.u 1) / (a.x 2 * a.u 1), -a.x 1 / (a.x 2 * a.u 1), 1 / a.x 2,
      (a.x 4 * a.u 0 - a.x 3 * a.u 1) / (a.x 2 * a.u 1), -a.x 4 / (a.x 2 * a.u 1),
      -a.x 5 / a.x 2], ![-a.u 0 / a.u 1, 1 / a.u 1]⟩
/-- Explicit `⋊`-inverse map on `QHDNA`. -/
def rinv (a : QHDNA) : QHDNA :=
  ⟨![1 / a.x 0, -a.x 1 / (a.x 0 * a.u 0), (a.x 1 * a.u 1 - a.x 2 * a.u 0) / (a.x 0 * a.u 0),
      -a.x 3 / (a.x 0 * a.u 0), (a.x 3 * a.u 1 - a.x 4 * a.u 0) / (a.x 0 * a.u 0),
      -a.x 5 / a.x 0], ![1 / a.u 0, -a.u 1 / a.u 0]⟩

/-- Bundled `⋉`-unit constructor on `QHDNA` using `QHDNA.linv`. -/
def lunit (a : QHDNA) (hx : a.x 2 ≠ 0) (hu : a.u 1 ≠ 0) : DoubleNearAlgebra.LUnit QHDNA :=
  { val := a, inv := a.linv,
    val_lmul_inv := ext (by ext i; fin_cases i <;> simp [linv] <;> field_simp [hx, hu] <;> ring)
      (by ext i; fin_cases i <;> simp [linv] <;> field_simp [hu]; ring),
    inv_lmul_val := ext (by ext i; fin_cases i <;> simp [linv] <;> field_simp [hx, hu] <;> ring)
      (by ext i; fin_cases i <;> simp [linv] <;> field_simp [hu]; ring) }
@[simp, grind =] theorem lunit_val (a : QHDNA) (hx : a.x 2 ≠ 0) (hu : a.u 1 ≠ 0) :
    (lunit a hx hu).val = a := rfl
@[simp, grind =] theorem lunit_inv (a : QHDNA) (hx : a.x 2 ≠ 0) (hu : a.u 1 ≠ 0) :
    (lunit a hx hu).inv = a.linv := rfl

/-- Bundled `⋊`-unit constructor on `QHDNA` using `QHDNA.rinv`. -/
def runit (a : QHDNA) (hx : a.x 0 ≠ 0) (hu : a.u 0 ≠ 0) : DoubleNearAlgebra.RUnit QHDNA :=
  { val := a, inv := a.rinv,
    val_rmul_inv := ext (by ext i; fin_cases i <;> simp [rinv] <;> field_simp [hx, hu] <;> ring)
      (by ext i; fin_cases i <;> simp [rinv] <;> field_simp [hu]; ring),
    inv_rmul_val := ext (by ext i; fin_cases i <;> simp [rinv] <;> field_simp [hx, hu] <;> ring)
      (by ext i; fin_cases i <;> simp [rinv] <;> field_simp [hu]; ring) }
@[simp, grind =] theorem runit_val (a : QHDNA) (hx : a.x 0 ≠ 0) (hu : a.u 0 ≠ 0) :
    (runit a hx hu).val = a := rfl
@[simp, grind =] theorem runit_inv (a : QHDNA) (hx : a.x 0 ≠ 0) (hu : a.u 0 ≠ 0) :
    (runit a hx hu).inv = a.rinv := rfl

/-- `a : QHDNA` has a `⋉`-inverse iff `a.x 2 ≠ 0` and `a.u 1 ≠ 0`. -/
@[grind =] theorem isLUnit_iff (a : QHDNA) :
    DoubleNearAlgebra.IsLUnit a ↔ a.x 2 ≠ 0 ∧ a.u 1 ≠ 0 := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨?_, ?_⟩, fun ⟨hx, hu⟩ ↦ ⟨lunit a hx hu, rfl⟩⟩
  · have h := congrFun (congrArg QHDNA.x w.val_lmul_inv) 2
    rw [hw] at h; exact left_ne_zero_of_mul_eq_one (by simpa using h)
  · have h := congrFun (congrArg QHDNA.u w.val_lmul_inv) 1
    rw [hw] at h; exact left_ne_zero_of_mul_eq_one (by simpa using h)
/-- `a : QHDNA` has a `⋊`-inverse iff `a.x 0 ≠ 0` and `a.u 0 ≠ 0`. -/
@[grind =] theorem isRUnit_iff (a : QHDNA) :
    DoubleNearAlgebra.IsRUnit a ↔ a.x 0 ≠ 0 ∧ a.u 0 ≠ 0 := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨?_, ?_⟩, fun ⟨hx, hu⟩ ↦ ⟨runit a hx hu, rfl⟩⟩
  · have h := congrFun (congrArg QHDNA.x w.val_rmul_inv) 0
    rw [hw] at h; exact left_ne_zero_of_mul_eq_one (by simpa using h)
  · have h := congrFun (congrArg QHDNA.u w.val_rmul_inv) 0
    rw [hw] at h; exact left_ne_zero_of_mul_eq_one (by simpa using h)
theorem inv_eq_linv_of_val_eq {a : QHDNA} {w : DoubleNearAlgebra.LUnit QHDNA} (hw : w.val = a) :
    w.inv = a.linv := by
  obtain ⟨hx, hu⟩ := (isLUnit_iff a).mp ⟨w, hw⟩; rw [LUnit.ext hw (b := lunit a hx hu), lunit_inv]
theorem inv_eq_rinv_of_val_eq {a : QHDNA} {w : DoubleNearAlgebra.RUnit QHDNA} (hw : w.val = a) :
    w.inv = a.rinv := by
  obtain ⟨hx, hu⟩ := (isRUnit_iff a).mp ⟨w, hw⟩; rw [RUnit.ext hw (b := runit a hx hu), runit_inv]

/-- Lower-coordinate `ℝ`-linear projection `QHDNA →ₗ[ℝ] LeftNearAlgebra.Pair ℝ`. -/
def lowerPair : QHDNA →ₗ[ℝ] LeftNearAlgebra.Pair ℝ :=
  { toFun := fun a ↦ ⟨a.u 0, a.u 1⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
theorem lowerPair_def (a : QHDNA) : lowerPair a = ⟨a.u 0, a.u 1⟩ := rfl
@[simp, grind =] theorem lowerPair_apply (a : QHDNA) : lowerPair a = ⟨a.u 0, a.u 1⟩ := rfl
@[grind =] theorem lowerPair_lmul (a b : QHDNA) : lowerPair (a ⋉ b) = lowerPair a ⋉ lowerPair b :=
  LeftNearAlgebra.Pair.ext (by simp) (by simp)
@[grind =] theorem lowerPair_rmul (a b : QHDNA) : lowerPair (a ⋊ b) = lowerPair a ⋊ lowerPair b :=
  LeftNearAlgebra.Pair.ext (by simp) (by simp)
@[grind =] theorem lowerPair_lone : lowerPair (lone : QHDNA) = lone := rfl
@[grind =] theorem lowerPair_rone : lowerPair (rone : QHDNA) = rone := rfl
@[grind =] theorem lowerPair_quadCurve (h : QHDNA) (r : ℝ) :
    lowerPair (quadCurve h r) = quadCurve (lowerPair h) r := by
  simp only [quadCurve_def, map_add, map_smul, lowerPair_rone, lowerPair_lone]

private def lowerPairLUnit (w : LUnit QHDNA) : LUnit (LeftNearAlgebra.Pair ℝ) :=
  ⟨lowerPair w.val, lowerPair w.inv, by rw [← lowerPair_lmul, w.val_lmul_inv, lowerPair_lone],
    by rw [← lowerPair_lmul, w.inv_lmul_val, lowerPair_lone]⟩
private def lowerPairRUnit (w : RUnit QHDNA) : RUnit (LeftNearAlgebra.Pair ℝ) :=
  ⟨lowerPair w.val, lowerPair w.inv, by rw [← lowerPair_rmul, w.val_rmul_inv, lowerPair_rone],
    by rw [← lowerPair_rmul, w.inv_rmul_val, lowerPair_rone]⟩
theorem isLUnit_lowerPair {a : QHDNA} (ha : IsLUnit a) : IsLUnit (lowerPair a) :=
  let ⟨w, hw⟩ := ha; ⟨lowerPairLUnit w, congrArg lowerPair hw⟩
theorem isRUnit_lowerPair {a : QHDNA} (ha : IsRUnit a) : IsRUnit (lowerPair a) :=
  let ⟨w, hw⟩ := ha; ⟨lowerPairRUnit w, congrArg lowerPair hw⟩

/-- `QHDNA.lowerPair` maps two-way flows in `QHDNA` to two-way flows in `LeftNearAlgebra.Pair ℝ`. -/
theorem isTwoWayFlow_lowerPair {x : ℝ → ℝ → ℝ → QHDNA} (hx : IsTwoWayFlow x) :
    IsTwoWayFlow (fun s r u ↦ lowerPair (x s r u)) :=
  ⟨fun r s u hr hrs hsu ↦ ⟨isLUnit_lowerPair (hx.1 r s u hr hrs hsu).1,
      isRUnit_lowerPair (hx.1 r s u hr hrs hsu).2⟩,
    fun r s t u hr hrs hst htu ↦
      ⟨by simpa only [lowerPair_rmul] using congrArg lowerPair (hx.2.1 r s t u hr hrs hst htu).1,
       by simpa only [lowerPair_lmul] using congrArg lowerPair (hx.2.1 r s t u hr hrs hst htu).2⟩,
    fun r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u ↦ by
      simpa only [map_add, map_smul, map_sub, lowerPair_lone, lowerPair_rone] using
        congrArg lowerPair (hx.2.2 r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u)⟩

/-- `QHDNA.lowerPair` maps flow generators in `QHDNA` to `LeftNearAlgebra.Pair ℝ`. -/
theorem isFlowGenerator_lowerPair {h : QHDNA} (hh : IsFlowGenerator h) :
    IsFlowGenerator (lowerPair h) := by
  let xQ : ℝ → ℝ → ℝ → QHDNA := fun s r u ↦
    ((quadCurve h u).linv ⋉ quadCurve h r).rinv ⋊ ((quadCurve h u).linv ⋉ quadCurve h s)
  have hxQ : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u → ∀ hu : LUnit QHDNA, hu.val = quadCurve h u →
      ∀ wru : RUnit QHDNA, wru.val = hu.inv ⋉ quadCurve h r →
      xQ s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve h s) := fun _ _ _ _ _ _ _ hhu _ hwru ↦ by
    rw [inv_eq_rinv_of_val_eq hwru, inv_eq_linv_of_val_eq hhu]
  have hu_eq : ∀ {u : ℝ} (hu_pos : 0 < u) (huP : LUnit (LeftNearAlgebra.Pair ℝ)),
      huP.val = quadCurve (lowerPair h) u → huP = lowerPairLUnit (hh.1 u hu_pos).unit :=
    fun hu_pos _ hhuP ↦ LUnit.ext <| hhuP.trans <|
      (lowerPair_quadCurve h _).symm.trans <| congrArg lowerPair (IsLUnit.unit_val _).symm
  refine isFlowGenerator_of_isTwoWayFlow (h := lowerPair h)
    (x := fun s r u ↦ lowerPair (xQ s r u))
    (fun u hu ↦ by rw [← lowerPair_quadCurve]; exact isLUnit_lowerPair (hh.1 u hu))
    (fun r u hr hru huP hhuP ↦ ?_) (fun r s u hr hrs hsu huP hhuP wruP hwruP ↦ ?_)
    (isTwoWayFlow_lowerPair (isTwoWayFlow_of_isFlowGenerator hh hxQ))
  · rw [hu_eq (hr.trans hru) huP hhuP, ← lowerPair_quadCurve]
    change IsRUnit (lowerPair (hh.1 u (hr.trans hru)).unit.inv ⋉ lowerPair (quadCurve h r))
    rw [← lowerPair_lmul]; exact isRUnit_lowerPair (hh.2.1 r u hr hru _ (IsLUnit.unit_val _))
  · have hu_pos : 0 < u := lt_of_le_of_lt hr (hrs.trans hsu)
    let huQ := (hh.1 u hu_pos).unit
    have hwruQ_is : IsRUnit (huQ.inv ⋉ quadCurve h r) :=
      hr.eq_or_lt.elim (fun h0 ↦ by subst h0; rw [quadCurve_zero, lmul_rone ℝ]; exact isRUnit_rone)
        (fun hrp ↦ hh.2.1 r u hrp (hrs.trans hsu) huQ (IsLUnit.unit_val _))
    let wruQ := hwruQ_is.unit
    have hwruQ : wruQ.val = huQ.inv ⋉ quadCurve h r := IsRUnit.unit_val _
    have hwru_eq : wruP = lowerPairRUnit wruQ := RUnit.ext <| by
      rw [hwruP, hu_eq hu_pos huP hhuP]
      change lowerPair huQ.inv ⋉ quadCurve (lowerPair h) r = lowerPair wruQ.val
      rw [← lowerPair_quadCurve, ← lowerPair_lmul, hwruQ]
    rw [hxQ r s u hr hrs hsu huQ (IsLUnit.unit_val _) wruQ hwruQ, hu_eq hu_pos huP hhuP, hwru_eq,
      lowerPair_rmul, lowerPair_lmul, lowerPair_quadCurve]; rfl

/-- Necessary condition on the lower coordinates of any flow generator in `QHDNA`:
`h.u 1 ∈ [-1, 0]` and `0 ≤ h.u 0 + h.u 1`. -/
theorem mem_Icc_and_add_nonneg_of_isFlowGenerator {h : QHDNA}
    (hh : DoubleNearAlgebra.IsFlowGenerator h) :
    h.u 1 ∈ Set.Icc (-1 : ℝ) 0 ∧ 0 ≤ h.u 0 + h.u 1 := by
  have hP := isFlowGenerator_lowerPair hh
  rw [show lowerPair h = h.u 0 • (rone : LeftNearAlgebra.Pair ℝ) + h.u 1 • lone from
    LeftNearAlgebra.Pair.ext (by simp) (by simp)] at hP
  exact (isFlowGenerator_smul_rone_add_smul_lone_iff
    (V := LeftNearAlgebra.Pair ℝ) (h.u 0) (h.u 1)).mp hP

end QHDNA

/-! ### 2. Counterexample to naive generator sufficiency (Example 3.12) -/

/-- Counterexample candidate generator `(1, 1, 0, 0, 0, 0; 1, 0)` in `QHDNA`. -/
def kontrprzykladGen : QHDNA := ⟨![1, 1, 0, 0, 0, 0], ![1, 0]⟩
theorem kontrprzykladGen_def : kontrprzykladGen = ⟨![1, 1, 0, 0, 0, 0], ![1, 0]⟩ := rfl
theorem kontrprzykladGen_mem_Icc_and_add_nonneg :
    kontrprzykladGen.u 1 ∈ Set.Icc (-1 : ℝ) 0 ∧
      0 ≤ kontrprzykladGen.u 0 + kontrprzykladGen.u 1 := by simp [kontrprzykladGen]

private lemma quadCurve_kontrprzykladGen_eq (r : ℝ) :
    quadCurve kontrprzykladGen r = ⟨![1 - r ^ 2, r * (1 - r), r, 0, 0, 0], ![1 - r ^ 2, r]⟩ :=
  QHDNA.ext (by ext i; fin_cases i <;> simp [quadCurve_def, kontrprzykladGen]; ring)
    (by ext i; fin_cases i <;> simp [quadCurve_def, kontrprzykladGen]; ring)
private lemma kontrprzyklad_factor_pos {r u : ℝ} (hr : 0 ≤ r) (hru : r < u) :
    0 < 1 + r * (u ^ 2 + u - 1) := by rcases le_or_gt u 1 with _ | _ <;> nlinarith
private lemma kontrprzyklad_lin_pos {r u : ℝ} (hr : 0 ≤ r) (hru : r < u) :
    0 < 1 - r + r * u := by rcases le_or_gt u 1 with _ | _ <;> nlinarith

theorem isLUnit_quadCurve_kontrprzykladGen {u : ℝ} (hu : 0 < u) :
    DoubleNearAlgebra.IsLUnit (quadCurve kontrprzykladGen u) := by
  rw [QHDNA.isLUnit_iff, quadCurve_kontrprzykladGen_eq]
  exact ⟨by simpa using hu.ne', by simpa using hu.ne'⟩
private lemma linv_lmul_quadCurve_kontrprzykladGen {r u : ℝ} (hu : u ≠ 0) :
    (quadCurve kontrprzykladGen u).linv ⋉ quadCurve kontrprzykladGen r =
      ⟨![(u - r) * (1 + r * (u ^ 2 + u - 1)) / u, r * (u - r) / u, r / u, 0, 0, 0],
        ![(u - r) * (1 + r * u) / u, r / u]⟩ := by
  rw [quadCurve_kontrprzykladGen_eq u, quadCurve_kontrprzykladGen_eq r]
  exact QHDNA.ext (by ext i; fin_cases i <;> simp [QHDNA.linv] <;> field_simp [hu] <;> ring)
    (by ext i; fin_cases i <;> simp [QHDNA.linv] <;> field_simp [hu]; ring)
theorem isRUnit_lmul_quadCurve_kontrprzykladGen {r u : ℝ} (hr : 0 ≤ r) (hru : r < u)
    (hu : DoubleNearAlgebra.LUnit QHDNA) (hhu : hu.val = quadCurve kontrprzykladGen u) :
    DoubleNearAlgebra.IsRUnit (hu.inv ⋉ quadCurve kontrprzykladGen r) := by
  have hu_pos : 0 < u := lt_of_le_of_lt hr hru; have hur : 0 < u - r := sub_pos.mpr hru
  rw [QHDNA.inv_eq_linv_of_val_eq hhu, linv_lmul_quadCurve_kontrprzykladGen hu_pos.ne',
    QHDNA.isRUnit_iff]
  exact ⟨by simpa using (div_pos (mul_pos hur (kontrprzyklad_factor_pos hr hru)) hu_pos).ne',
    by simpa using (div_pos (mul_pos hur (by nlinarith : 0 < 1 + r * u)) hu_pos).ne'⟩

/-- Explicit family in `QHDNA` generated by `kontrprzykladGen`. -/
def kontrprzykladFamily (s r u : ℝ) : QHDNA :=
  let qu := (quadCurve kontrprzykladGen u).linv
  (qu ⋉ quadCurve kontrprzykladGen r).rinv ⋊ (qu ⋉ quadCurve kontrprzykladGen s)
theorem kontrprzykladFamily_def (s r u : ℝ) : kontrprzykladFamily s r u =
    ((quadCurve kontrprzykladGen u).linv ⋉ quadCurve kontrprzykladGen r).rinv ⋊
      ((quadCurve kontrprzykladGen u).linv ⋉ quadCurve kontrprzykladGen s) := rfl
theorem kontrprzykladFamily_eq_gen {r u : ℝ} (s : ℝ)
    {hu : DoubleNearAlgebra.LUnit QHDNA} (hhu : hu.val = quadCurve kontrprzykladGen u)
    {wru : DoubleNearAlgebra.RUnit QHDNA}
    (hwru : wru.val = hu.inv ⋉ quadCurve kontrprzykladGen r) :
    kontrprzykladFamily s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve kontrprzykladGen s) := by
  rw [QHDNA.inv_eq_rinv_of_val_eq hwru, QHDNA.inv_eq_linv_of_val_eq hhu, kontrprzykladFamily_def]

/-- Every member of `kontrprzykladFamily` on `0 ≤ r < s < u` has both inverses. -/
theorem isLUnit_and_isRUnit_kontrprzykladFamily :
    ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      DoubleNearAlgebra.IsLUnit (kontrprzykladFamily s r u) ∧
        DoubleNearAlgebra.IsRUnit (kontrprzykladFamily s r u) := by
  have hpart := isPartialTwoWayFlow_of_generator
    (fun _ hu ↦ isLUnit_quadCurve_kontrprzykladGen hu)
    (fun _ _ hr hru hu hhu ↦ isRUnit_lmul_quadCurve_kontrprzykladGen hr.le hru hu hhu)
    (fun _ s _ _ _ _ _ hhu _ hwru ↦ kontrprzykladFamily_eq_gen s hhu hwru)
  intro r s u hr hrs hsu; refine ⟨?_, hpart.1 r s u hr hrs hsu⟩
  have hu_pos : 0 < u := lt_of_le_of_lt hr (hrs.trans hsu)
  have hur : 0 < u - r := sub_pos.mpr (hrs.trans hsu); have hsr : 0 < s - r := sub_pos.mpr hrs
  rw [kontrprzykladFamily_def, linv_lmul_quadCurve_kontrprzykladGen hu_pos.ne',
    linv_lmul_quadCurve_kontrprzykladGen hu_pos.ne', QHDNA.isLUnit_iff]
  set Dr : ℝ := 1 + r * (u ^ 2 + u - 1) with hDr_def; set Er : ℝ := 1 + r * u with hEr_def
  have hDr : 0 < Dr := kontrprzyklad_factor_pos hr (hrs.trans hsu)
  have hEr : 0 < Er := by rw [hEr_def]; nlinarith
  refine ⟨?_, ?_⟩
  · rw [show (_ : QHDNA).x 2 = (s - r) * ((u - s) * (1 - r + r * u) + s * Dr * Er) /
        (u * (u - r) * Dr * Er) by
      simp [QHDNA.rinv]; field_simp [hu_pos.ne', hur.ne', hDr.ne', hEr.ne']
      rw [hDr_def, hEr_def]; ring]
    exact (div_pos (mul_pos hsr (add_pos (mul_pos (sub_pos.mpr hsu)
        (kontrprzyklad_lin_pos hr (hrs.trans hsu)))
      (mul_pos (mul_pos (lt_of_le_of_lt hr hrs) hDr) hEr)))
      (mul_pos (mul_pos (mul_pos hu_pos hur) hDr) hEr)).ne'
  · rw [show (_ : QHDNA).u 1 = (s - r) * (1 + r * s) / ((u - r) * Er) by
      simp [QHDNA.rinv]; field_simp [hu_pos.ne', hur.ne', hEr.ne']; rw [hEr_def]; ring]
    exact (div_pos (mul_pos hsr (by nlinarith : 0 < 1 + r * s)) (mul_pos hur hEr)).ne'

/-- The second flow equation fails for `kontrprzykladFamily` at `(1, 2, 3, 4)`. -/
theorem kontrprzykladFamily_lmul_ne :
    kontrprzykladFamily 3 1 4 ⋉ kontrprzykladFamily 2 1 3 ≠ kontrprzykladFamily 2 1 4 := by
  intro h; have h2 := congrFun (congrArg QHDNA.x h) 2
  simp [kontrprzykladFamily_def, quadCurve_kontrprzykladGen_eq, QHDNA.linv, QHDNA.rinv] at h2
  norm_num at h2
theorem not_isTwoWayFlow_kontrprzykladFamily :
    ¬ DoubleNearAlgebra.IsTwoWayFlow kontrprzykladFamily := fun hx ↦
  kontrprzykladFamily_lmul_ne
    (hx.2.1 1 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
theorem not_isFlowGenerator_kontrprzykladGen :
    ¬ DoubleNearAlgebra.IsFlowGenerator kontrprzykladGen := fun hg ↦
  not_isTwoWayFlow_kontrprzykladFamily <| isTwoWayFlow_of_isFlowGenerator hg
    (fun _ s _ _ _ _ _ hhu _ hwru ↦ kontrprzykladFamily_eq_gen s hhu hwru)

/-! ### 3. Classification of quadratic-harness two-way flows -/

/-- Bilinear denominator `c(s, u) = α * s * u + (β - ρ) * s + ρ * u + 1 - ρ`. -/
def qhFlowDenom (α β ρ s u : ℝ) : ℝ := α * s * u + (β - ρ) * s + ρ * u + 1 - ρ
theorem qhFlowDenom_def (α β ρ s u : ℝ) :
    qhFlowDenom α β ρ s u = α * s * u + (β - ρ) * s + ρ * u + 1 - ρ := rfl
private lemma qhFlowDenom_decomp (α β ρ s u : ℝ) :
    qhFlowDenom α β ρ s u = (α * s ^ 2 + β * s + (1 - ρ)) + (u - s) * (α * s + ρ) := by
  rw [qhFlowDenom_def]; ring
private lemma qhQuad_nonneg {α β ρ s : ℝ} (hα : 0 ≤ α) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hβ : -2 * √(α * (1 - ρ)) ≤ β) (hs : 0 ≤ s) : 0 ≤ α * s ^ 2 + β * s + (1 - ρ) := by
  have hexp : (√α * s - √(1 - ρ)) ^ 2 = α * s ^ 2 - 2 * √(α * (1 - ρ)) * s + (1 - ρ) := by
    rw [sub_sq, mul_pow, Real.sq_sqrt hα, Real.sq_sqrt (sub_nonneg.mpr hρ.2), Real.sqrt_mul hα]
    ring
  nlinarith [sq_nonneg (√α * s - √(1 - ρ))]

/-- Positivity of `qhFlowDenom α β ρ s u` on `0 ≤ s < u`. -/
theorem qhFlowDenom_pos {α β ρ s u : ℝ} (hα : 0 ≤ α) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hβ : -2 * √(α * (1 - ρ)) ≤ β) (hs : 0 ≤ s) (hsu : s < u) :
    0 < qhFlowDenom α β ρ s u := by
  rw [qhFlowDenom_decomp]; have hq := qhQuad_nonneg hα hρ hβ hs
  rcases lt_or_ge 0 (α * s + ρ) with hlin | hlin
  · linarith [mul_pos (sub_pos.mpr hsu) hlin]
  · have hρ0 : ρ = 0 := by nlinarith [hρ.1, mul_nonneg hα hs]
    rcases hs.eq_or_lt with rfl | hs_pos
    · subst hρ0; linarith
    · have hα0 : α = 0 := by nlinarith [hρ.1]
      subst hα0; subst hρ0; nlinarith [show 0 ≤ β by simpa using hβ]

/-- Canonical flow generator `qhFlowGen α β ρ h₄ h₅ h₆` in `QHDNA`. -/
def qhFlowGen (α β ρ h₄ h₅ h₆ : ℝ) : QHDNA := ⟨![α + β - ρ, 2 * ρ - β, -ρ, h₄, h₅, h₆], ![0, 0]⟩
theorem qhFlowGen_def (α β ρ h₄ h₅ h₆ : ℝ) :
    qhFlowGen α β ρ h₄ h₅ h₆ = ⟨![α + β - ρ, 2 * ρ - β, -ρ, h₄, h₅, h₆], ![0, 0]⟩ := rfl
/-- Explicit parametric two-way flow family `qhTwoWayFlow α β ρ h₄ h₅ h₆` in `QHDNA`. -/
def qhTwoWayFlow (α β ρ h₄ h₅ h₆ s r u : ℝ) : QHDNA :=
  ⟨![(u - s) * qhFlowDenom α β ρ s u / ((u - r) * qhFlowDenom α β ρ r u),
      (s - r) * (u - s) * (2 * ρ - β) / ((u - r) * qhFlowDenom α β ρ r u),
      (s - r) * qhFlowDenom α β ρ r s / ((u - r) * qhFlowDenom α β ρ r u),
      (u - s) * (s - r) * (h₄ * u - h₅ * (1 - u)) / ((u - r) * qhFlowDenom α β ρ r u),
      (u - s) * (s - r) * (h₅ * (1 - r) - h₄ * r) / ((u - r) * qhFlowDenom α β ρ r u),
      (u - s) * (s - r) * h₆ / qhFlowDenom α β ρ r u], ![(u - s) / (u - r), (s - r) / (u - r)]⟩
theorem qhTwoWayFlow_def (α β ρ h₄ h₅ h₆ s r u : ℝ) : qhTwoWayFlow α β ρ h₄ h₅ h₆ s r u =
    ⟨![(u - s) * qhFlowDenom α β ρ s u / ((u - r) * qhFlowDenom α β ρ r u),
        (s - r) * (u - s) * (2 * ρ - β) / ((u - r) * qhFlowDenom α β ρ r u),
        (s - r) * qhFlowDenom α β ρ r s / ((u - r) * qhFlowDenom α β ρ r u),
        (u - s) * (s - r) * (h₄ * u - h₅ * (1 - u)) / ((u - r) * qhFlowDenom α β ρ r u),
        (u - s) * (s - r) * (h₅ * (1 - r) - h₄ * r) / ((u - r) * qhFlowDenom α β ρ r u),
        (u - s) * (s - r) * h₆ / qhFlowDenom α β ρ r u],
      ![(u - s) / (u - r), (s - r) / (u - r)]⟩ := rfl
private lemma quadCurve_qhFlowGen_eq (α β ρ h₄ h₅ h₆ r : ℝ) :
    quadCurve (qhFlowGen α β ρ h₄ h₅ h₆) r =
      ⟨![(1 - r) * (1 + r * (α + β - ρ)), r * (1 - r) * (2 * ρ - β),
          r * qhFlowDenom α β ρ 0 r, r * (1 - r) * h₄, r * (1 - r) * h₅, r * (1 - r) * h₆],
        ![1 - r, r]⟩ :=
  QHDNA.ext (by ext i; fin_cases i <;> simp [quadCurve_def, qhFlowGen, qhFlowDenom] <;> ring)
    (by ext i; fin_cases i <;> simp [quadCurve_def, qhFlowGen])
private lemma linv_lmul_quadCurve_qhFlowGen {α β ρ h₄ h₅ h₆ r u : ℝ}
    (hu : u ≠ 0) (hDu : qhFlowDenom α β ρ 0 u ≠ 0) :
    (quadCurve (qhFlowGen α β ρ h₄ h₅ h₆) u).linv ⋉ quadCurve (qhFlowGen α β ρ h₄ h₅ h₆) r =
      ⟨![(u - r) * qhFlowDenom α β ρ r u / (u * qhFlowDenom α β ρ 0 u),
          r * (u - r) * (2 * ρ - β) / (u * qhFlowDenom α β ρ 0 u),
          r * qhFlowDenom α β ρ 0 r / (u * qhFlowDenom α β ρ 0 u),
          r * (u - r) * (h₄ * u - h₅ * (1 - u)) / (u * qhFlowDenom α β ρ 0 u),
          r * (u - r) * h₅ / (u * qhFlowDenom α β ρ 0 u),
          r * (u - r) * h₆ / qhFlowDenom α β ρ 0 u], ![(u - r) / u, r / u]⟩ := by
  rw [quadCurve_qhFlowGen_eq α β ρ h₄ h₅ h₆ u, quadCurve_qhFlowGen_eq α β ρ h₄ h₅ h₆ r]
  exact QHDNA.ext (by ext i; fin_cases i <;> simp [QHDNA.linv] <;> field_simp [hu, hDu] <;>
      simp only [qhFlowDenom_def] <;> ring)
    (by ext i; fin_cases i <;> simp [QHDNA.linv] <;> field_simp [hu]; ring)

/-- Generator factorization of `qhTwoWayFlow` on `0 ≤ r < s < u`. -/
theorem qhTwoWayFlow_eq_gen {α β ρ h₄ h₅ h₆ r s u : ℝ}
    (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) (hcru : qhFlowDenom α β ρ r u ≠ 0)
    (hu : DoubleNearAlgebra.LUnit QHDNA)
    (hhu : hu.val = quadCurve (qhFlowGen α β ρ h₄ h₅ h₆) u)
    (wru : DoubleNearAlgebra.RUnit QHDNA)
    (hwru : wru.val = hu.inv ⋉ quadCurve (qhFlowGen α β ρ h₄ h₅ h₆) r) :
    qhTwoWayFlow α β ρ h₄ h₅ h₆ s r u =
      wru.inv ⋊ (hu.inv ⋉ quadCurve (qhFlowGen α β ρ h₄ h₅ h₆) s) := by
  have hu_pos : 0 < u := lt_of_le_of_lt hr (hrs.trans hsu)
  have hur : u - r ≠ 0 := (sub_pos.mpr (hrs.trans hsu)).ne'
  have hDu : qhFlowDenom α β ρ 0 u ≠ 0 := by
    have hL := (QHDNA.isLUnit_iff _).mp ⟨hu, hhu⟩
    rw [quadCurve_qhFlowGen_eq] at hL; exact right_ne_zero_of_mul (by simpa using hL.1)
  rw [QHDNA.inv_eq_rinv_of_val_eq hwru, QHDNA.inv_eq_linv_of_val_eq hhu,
    linv_lmul_quadCurve_qhFlowGen hu_pos.ne' hDu,
    linv_lmul_quadCurve_qhFlowGen hu_pos.ne' hDu, qhTwoWayFlow_def]
  exact QHDNA.ext (by ext i; fin_cases i <;> simp [QHDNA.rinv] <;>
      field_simp [hu_pos.ne', hur, hDu, hcru] <;> simp only [qhFlowDenom_def] <;> ring)
    (by ext i; fin_cases i <;> simp [QHDNA.rinv] <;> field_simp [hu_pos.ne', hur]; ring)

private lemma qhTwoWayFlow_rate_eq {α β ρ r s u : ℝ} (h₄ h₅ h₆ : ℝ)
    (hrs : r < s) (hsu : s < u) (hcru : qhFlowDenom α β ρ r u ≠ 0) :
    (u - s)⁻¹ • (qhTwoWayFlow α β ρ h₄ h₅ h₆ s r u - lone) +
        (s - r)⁻¹ • (qhTwoWayFlow α β ρ h₄ h₅ h₆ s r u - rone) =
      (qhFlowDenom α β ρ r u)⁻¹ • ⟨![β - ρ + α * u, 2 * ρ - β, -α * r - ρ,
          h₄ * u + h₅ * (u - 1), h₅ * (1 - r) - h₄ * r, h₆ * (u - r)], ![0, 0]⟩ := by
  have hsr : s - r ≠ 0 := (sub_pos.mpr hrs).ne'; have hus : u - s ≠ 0 := (sub_pos.mpr hsu).ne'
  have hur : u - r ≠ 0 := (sub_pos.mpr (hrs.trans hsu)).ne'
  exact QHDNA.ext (by ext i; fin_cases i <;> simp [qhTwoWayFlow] <;>
      field_simp [hsr, hus, hur, hcru] <;> (try simp only [qhFlowDenom_def]) <;> ring)
    (by ext i; fin_cases i <;> simp [qhTwoWayFlow] <;> field_simp [hsr, hus, hur] <;> ring)

/-- Direct sufficiency: `qhTwoWayFlow α β ρ h₄ h₅ h₆` is a two-way flow in `QHDNA` whenever
`0 ≤ α`, `ρ ∈ [0, 1]`, and `-2 * √(α * (1 - ρ)) ≤ β`. -/
theorem isTwoWayFlow_qhTwoWayFlow {α β ρ : ℝ} (hα : 0 ≤ α) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hβ : -2 * √(α * (1 - ρ)) ≤ β) (h₄ h₅ h₆ : ℝ) :
    DoubleNearAlgebra.IsTwoWayFlow (qhTwoWayFlow α β ρ h₄ h₅ h₆) := by
  refine ⟨fun r s u hr hrs hsu ↦ ?_, fun r s t u hr hrs hst htu ↦ ⟨?_, ?_⟩,
    fun r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u ↦ ?_⟩
  · rw [QHDNA.isLUnit_iff, QHDNA.isRUnit_iff]
    simp [qhTwoWayFlow, (sub_pos.mpr hrs).ne', (sub_pos.mpr hsu).ne',
      (sub_pos.mpr (hrs.trans hsu)).ne', (qhFlowDenom_pos hα hρ hβ hr (hrs.trans hsu)).ne',
      (qhFlowDenom_pos hα hρ hβ hr hrs).ne', (qhFlowDenom_pos hα hρ hβ (hr.trans hrs.le) hsu).ne']
  · have hur := (sub_pos.mpr (hrs.trans (hst.trans htu))).ne'
    have hus := (sub_pos.mpr (hst.trans htu)).ne'
    have hcru := (qhFlowDenom_pos hα hρ hβ hr (hrs.trans (hst.trans htu))).ne'
    have hcsu := (qhFlowDenom_pos hα hρ hβ (hr.trans hrs.le) (hst.trans htu)).ne'
    exact QHDNA.ext (by ext i; fin_cases i <;> simp [qhTwoWayFlow] <;>
        field_simp [hur, hus, hcru, hcsu] <;> simp only [qhFlowDenom_def] <;> ring)
      (by ext i; fin_cases i <;> simp [qhTwoWayFlow] <;> field_simp [hur, hus]; ring)
  · have hur := (sub_pos.mpr (hrs.trans (hst.trans htu))).ne'
    have htr := (sub_pos.mpr (hrs.trans hst)).ne'
    have hcru := (qhFlowDenom_pos hα hρ hβ hr (hrs.trans (hst.trans htu))).ne'
    have hcrt := (qhFlowDenom_pos hα hρ hβ hr (hrs.trans hst)).ne'
    exact QHDNA.ext (by ext i; fin_cases i <;> simp [qhTwoWayFlow] <;>
        field_simp [hur, htr, hcru, hcrt] <;> simp only [qhFlowDenom_def] <;> ring)
      (by ext i; fin_cases i <;> simp [qhTwoWayFlow] <;> field_simp [hur, htr]; ring)
  · have hcru := (qhFlowDenom_pos hα hρ hβ hr (hrs₁.trans hs₁u)).ne'
    rw [qhTwoWayFlow_rate_eq h₄ h₅ h₆ hrs₁ hs₁u hcru, qhTwoWayFlow_rate_eq h₄ h₅ h₆ hrs₂ hs₂u hcru]

private lemma params_of_qhFlowDenom_ne_zero {α β ρ : ℝ}
    (hc : ∀ s u : ℝ, 0 ≤ s → s < u → qhFlowDenom α β ρ s u ≠ 0) :
    0 ≤ α ∧ ρ ∈ Set.Icc (0 : ℝ) 1 ∧ -2 * √(α * (1 - ρ)) ≤ β := by
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> by_contra hlt
    · have hneg : ρ < 0 := lt_of_not_ge hlt
      refine hc 0 ((ρ - 1) / ρ) le_rfl (div_pos_of_neg_of_neg (by linarith) hneg) ?_
      rw [qhFlowDenom_def]; field_simp [hneg.ne]; ring
    · have hgt : 1 < ρ := lt_of_not_ge hlt
      refine hc 0 ((ρ - 1) / ρ) le_rfl (div_pos (by linarith) (by linarith)) ?_
      rw [qhFlowDenom_def]; field_simp [(zero_lt_one.trans hgt).ne']; ring
  have hc_pos : ∀ s u : ℝ, 0 ≤ s → s < u → 0 < qhFlowDenom α β ρ s u := by
    intro s u hs hsu; have hu_pos : 0 < u := lt_of_le_of_lt hs hsu
    have hB : 0 < ρ * u + 1 - ρ := hρ.2.eq_or_lt.elim (fun h1 ↦ by subst h1; linarith)
      (fun _ ↦ by nlinarith [hρ.1])
    rcases hs.eq_or_lt with rfl | hs_pos
    · simpa [qhFlowDenom_def] using hB
    · by_contra hle; have hneg := lt_of_le_of_ne (not_lt.mp hle) (hc s u hs hsu)
      set A : ℝ := α * u + β - ρ with hA_def; set B : ℝ := ρ * u + 1 - ρ with hB_def
      have hAsB : A * s + B < 0 := by rw [hA_def, hB_def]; rw [qhFlowDenom_def] at hneg; linarith
      have hA_neg : A < 0 := by nlinarith
      have hx₀_mul : (-A) * (B / (-A)) = B := mul_div_cancel₀ B (neg_pos.mpr hA_neg).ne'
      refine hc (B / (-A)) u (div_pos hB (neg_pos.mpr hA_neg)).le
        ((by nlinarith : B / (-A) < s).trans hsu) ?_
      rw [show qhFlowDenom α β ρ (B / (-A)) u = A * (B / (-A)) + B by
        rw [qhFlowDenom_def, hA_def, hB_def]; ring]; field_simp [hA_neg.ne]; ring
  have hα : 0 ≤ α := by
    by_contra hlt; have hα_neg : α < 0 := lt_of_not_ge hlt
    let s : ℝ := max 1 ((|α + β| + 1) / (-α)); have hs1 : 1 ≤ s := le_max_left _ _
    have hmul : |α + β| + 1 ≤ s * (-α) :=
      (div_le_iff₀ (neg_pos.mpr hα_neg)).mp (le_max_right _ _)
    have hpos := hc_pos s (s + 1) (by linarith) (lt_add_one s)
    rw [qhFlowDenom_def] at hpos; nlinarith [le_abs_self (α + β)]
  have hquad : ∀ s : ℝ, 0 ≤ s → 0 ≤ α * s ^ 2 + β * s + (1 - ρ) := by
    intro s hs; by_contra hlt; have hQ : α * s ^ 2 + β * s + (1 - ρ) < 0 := lt_of_not_ge hlt
    set Q : ℝ := α * s ^ 2 + β * s + (1 - ρ); set L : ℝ := α * s + ρ
    rcases le_or_gt L 0 with hlin | hlin
    · have hpos := hc_pos s (s + 1) hs (lt_add_one s); rw [qhFlowDenom_decomp] at hpos; linarith
    · have hpos := hc_pos s (s + -Q / (2 * L)) hs
        (lt_add_of_pos_right s (div_pos (neg_pos.mpr hQ) (by linarith)))
      rw [qhFlowDenom_decomp] at hpos
      have hε_mul : (s + -Q / (2 * L) - s) * L = -Q / 2 := by field_simp [hlin.ne']; ring
      change 0 < Q + (s + -Q / (2 * L) - s) * L at hpos; linarith
  refine ⟨hα, hρ, ?_⟩; by_contra hlt; have hβ_lt : β < -2 * √(α * (1 - ρ)) := lt_of_not_ge hlt
  have hβ_neg : β < 0 := lt_of_lt_of_le hβ_lt (by nlinarith [Real.sqrt_nonneg (α * (1 - ρ))])
  rcases hα.eq_or_lt with rfl | hα_pos
  · let s : ℝ := (2 - ρ) / (-β); have hq := hquad s (div_pos (by linarith [hρ.2]) (by linarith)).le
    have hval : 0 * s ^ 2 + β * s + (1 - ρ) = -1 := by dsimp [s]; field_simp [hβ_neg.ne]; ring
    linarith
  · let s : ℝ := (-β) / (2 * α); have hq := hquad s (div_pos (by linarith) (by linarith)).le
    have h1 : (2 * √(α * (1 - ρ))) ^ 2 < (-β) ^ 2 := by nlinarith [Real.sqrt_nonneg (α * (1 - ρ))]
    have h2 : (2 * √(α * (1 - ρ))) ^ 2 = 4 * α * (1 - ρ) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hα (sub_nonneg.mpr hρ.2))]; ring
    have h4 : 4 * α * (α * s ^ 2 + β * s + (1 - ρ)) = 4 * α * (1 - ρ) - (-β) ^ 2 := by
      dsimp [s]; field_simp [hα_pos.ne']; ring
    nlinarith

/-- Flow-generator characterization for `qhFlowGen α β ρ h₄ h₅ h₆` in `QHDNA`. -/
@[grind =] theorem isFlowGenerator_qhFlowGen_iff {α β ρ h₄ h₅ h₆ : ℝ} :
    DoubleNearAlgebra.IsFlowGenerator (qhFlowGen α β ρ h₄ h₅ h₆) ↔
      0 ≤ α ∧ ρ ∈ Set.Icc (0 : ℝ) 1 ∧ -2 * √(α * (1 - ρ)) ≤ β := by
  refine ⟨fun hg ↦ params_of_qhFlowDenom_ne_zero fun s u hs hsu ↦ ?_, fun ⟨hα, hρ, hβ⟩ ↦ ?_⟩
  · have hu_pos : 0 < u := lt_of_le_of_lt hs hsu
    have hDu : qhFlowDenom α β ρ 0 u ≠ 0 := by
      have hL := (QHDNA.isLUnit_iff _).mp (hg.1 u hu_pos)
      rw [quadCurve_qhFlowGen_eq] at hL; exact right_ne_zero_of_mul (by simpa using hL.1)
    rcases hs.eq_or_lt with rfl | hs_pos
    · exact hDu
    · have hR := hg.2.1 s u hs_pos hsu (hg.1 u hu_pos).unit (IsLUnit.unit_val _)
      rw [QHDNA.inv_eq_linv_of_val_eq (IsLUnit.unit_val _),
        linv_lmul_quadCurve_qhFlowGen hu_pos.ne' hDu, QHDNA.isRUnit_iff] at hR
      have hne : (u - s) * qhFlowDenom α β ρ s u / (u * qhFlowDenom α β ρ 0 u) ≠ 0 := by
        simpa using hR.1
      exact right_ne_zero_of_mul (div_ne_zero_iff.mp hne).1
  · have hL : ∀ u : ℝ, 0 < u → IsLUnit (quadCurve (qhFlowGen α β ρ h₄ h₅ h₆) u) := fun u hu ↦ by
      rw [QHDNA.isLUnit_iff, quadCurve_qhFlowGen_eq]
      exact ⟨by simpa using mul_ne_zero hu.ne' (qhFlowDenom_pos hα hρ hβ le_rfl hu).ne',
        by simpa using hu.ne'⟩
    have hR : ∀ r u : ℝ, 0 < r → r < u →
        ∀ hu : LUnit QHDNA, hu.val = quadCurve (qhFlowGen α β ρ h₄ h₅ h₆) u →
        IsRUnit (hu.inv ⋉ quadCurve (qhFlowGen α β ρ h₄ h₅ h₆) r) := fun r u hr hru huL hhuL ↦ by
      have hu_pos : 0 < u := hr.trans hru; have hDu := (qhFlowDenom_pos hα hρ hβ le_rfl hu_pos).ne'
      rw [QHDNA.inv_eq_linv_of_val_eq hhuL, linv_lmul_quadCurve_qhFlowGen hu_pos.ne' hDu,
        QHDNA.isRUnit_iff]
      simp [(sub_pos.mpr hru).ne', (qhFlowDenom_pos hα hρ hβ hr.le hru).ne', hu_pos.ne', hDu]
    exact isFlowGenerator_of_isTwoWayFlow (h := qhFlowGen α β ρ h₄ h₅ h₆)
      (x := qhTwoWayFlow α β ρ h₄ h₅ h₆) hL hR
      (fun r s u hr hrs hsu huL hhuL wru hwru ↦
        qhTwoWayFlow_eq_gen hr hrs hsu (qhFlowDenom_pos hα hρ hβ hr (hrs.trans hsu)).ne'
          huL hhuL wru hwru) (isTwoWayFlow_qhTwoWayFlow hα hρ hβ h₄ h₅ h₆)

/-- Classification of two-way flows in `QHDNA` whose lower coordinates satisfy the standard
harness affine weights `((u - s) / (u - r), (s - r) / (u - r))`. -/
theorem isTwoWayFlow_qhdna_iff {x : ℝ → ℝ → ℝ → QHDNA}
    (hu : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      (x s r u).u = ![(u - s) / (u - r), (s - r) / (u - r)]) :
    DoubleNearAlgebra.IsTwoWayFlow x ↔
      ∃ α ≥ (0 : ℝ), ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ β ≥ -2 * √(α * (1 - ρ)),
        ∃ h₄ h₅ h₆ : ℝ, ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
          x s r u = qhTwoWayFlow α β ρ h₄ h₅ h₆ s r u := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨h, ⟨hL, hR, hrepr⟩, -⟩ := existsUnique_generator_of_isTwoWayFlow hx
    have hg : IsFlowGenerator h := isFlowGenerator_of_isTwoWayFlow hL
      (fun r u hr hru huL hhuL ↦ hR r u hr.le hru huL hhuL) hrepr hx
    have hx102 : x 1 0 2 = (quadCurve h 2).linv := by
      have h1 := hrepr 0 1 2 le_rfl zero_lt_one one_lt_two (hL 2 two_pos).unit (IsLUnit.unit_val _)
        (1 : RUnit QHDNA) (by rw [RUnit.one_val, quadCurve_zero, DoubleNearAlgebra.lmul_rone ℝ])
      rw [h1, RUnit.one_inv, rone_rmul, quadCurve_one, lmul_lone,
        QHDNA.inv_eq_linv_of_val_eq (IsLUnit.unit_val _)]
    have hq2_u1_ne : (quadCurve h 2).u 1 ≠ 0 := ((QHDNA.isLUnit_iff _).mp (hL 2 two_pos)).2
    have hq2_u0 : (quadCurve h 2).u 0 = -1 - 2 * h.u 0 := by simp [quadCurve_def]; ring
    have hq2_u1 : (quadCurve h 2).u 1 = 2 * (1 - h.u 1) := by simp [quadCurve_def]; ring
    have hu102 := hu 0 1 2 le_rfl zero_lt_one one_lt_two
    have hg1 : h.u 1 = 0 := by
      have h_snd := congrFun (congrArg QHDNA.u hx102) 1; rw [hu102, QHDNA.linv] at h_snd
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hq2_u1] at h_snd
      rw [hq2_u1] at hq2_u1_ne; field_simp [right_ne_zero_of_mul hq2_u1_ne] at h_snd; linarith
    have hg0 : h.u 0 = 0 := by
      have h_fst := congrFun (congrArg QHDNA.u hx102) 0; rw [hu102, QHDNA.linv] at h_fst
      simp only [Matrix.cons_val_zero, hq2_u0, hq2_u1, hg1] at h_fst; norm_num at h_fst; linarith
    let α : ℝ := h.x 0 + h.x 1 + h.x 2; let β : ℝ := -h.x 1 - 2 * h.x 2; let ρ : ℝ := -h.x 2
    have hh_eq : h = qhFlowGen α β ρ (h.x 3) (h.x 4) (h.x 5) :=
      QHDNA.ext (by ext i; fin_cases i <;> simp [qhFlowGen, α, β, ρ] <;> ring)
        (by ext i; fin_cases i <;> simp [qhFlowGen, hg0, hg1])
    rw [hh_eq] at hg; obtain ⟨hα, hρ, hβ⟩ := isFlowGenerator_qhFlowGen_iff.mp hg
    refine ⟨α, hα, ρ, hρ, β, hβ, h.x 3, h.x 4, h.x 5, fun r s u hr hrs hsu ↦ ?_⟩
    let huL := (hL u (lt_of_le_of_lt hr (hrs.trans hsu))).unit
    let wru := (hR r u hr (hrs.trans hsu) huL (IsLUnit.unit_val _)).unit
    rw [hrepr r s u hr hrs hsu huL (IsLUnit.unit_val _) wru (IsRUnit.unit_val _), hh_eq]
    exact (qhTwoWayFlow_eq_gen hr hrs hsu (qhFlowDenom_pos hα hρ hβ hr (hrs.trans hsu)).ne' huL
      (by rw [← hh_eq]; exact IsLUnit.unit_val _) wru
      (by rw [← hh_eq]; exact IsRUnit.unit_val _)).symm
  · rintro ⟨α, hα, ρ, hρ, β, hβ, h₄, h₅, h₆, hx_eq⟩
    have hf := isTwoWayFlow_qhTwoWayFlow hα hρ hβ h₄ h₅ h₆
    exact ⟨fun r s u hr hrs hsu ↦ hx_eq r s u hr hrs hsu ▸ hf.1 r s u hr hrs hsu,
      fun r s t u hr hrs hst htu ↦ by
        rw [hx_eq r s u hr hrs (hst.trans htu), hx_eq s t u (hr.trans hrs.le) hst htu,
          hx_eq r t u hr (hrs.trans hst) htu, hx_eq r s t hr hrs hst]
        exact hf.2.1 r s t u hr hrs hst htu,
      fun r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u ↦ by
        rw [hx_eq r s₁ u hr hrs₁ hs₁u, hx_eq r s₂ u hr hrs₂ hs₂u]
        exact hf.2.2 r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u⟩

end Papers.arxiv_2007_03082
