module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Goncharov, "Rota-Baxter operators on
   cocommutative Hopf algebras", arXiv:2011.14390, https://arxiv.org/abs/2011.14390, DOI:
   https://doi.org/10.1016/j.jalgebra.2021.04.024. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Papers.arxiv_2011_14390.EnvelopingAlgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding

/-!
# Explicit Rota–Baxter Operator on $U(\mathfrak{sl}_2(F))$

This module formalizes the explicit $\mathfrak{sl}_2(F)$ example from Maxim Goncharov's
*Rota-Baxter operators on cocommutative Hopf algebras* (`arXiv:2011.14390`), proved under standard
Lean axioms:

- Standard basis `(sl2X F, sl2H F, sl2Y F)` of `LieAlgebra.SpecialLinear.sl (Fin 2) F`, its
  multiplication table, and the ordered Poincaré–Birkhoff–Witt monomial basis `sl2PBWBasis F` of
  `UniversalEnvelopingAlgebra F (sl (Fin 2) F)` sending `(i, j, k)` to
  `ι F (sl2X F) ^ i * ι F (sl2H F) ^ j * ι F (sl2Y F) ^ k`.
- The weight-1 Lie Rota–Baxter operator `sl2RotaBaxterOp F` on `sl (Fin 2) F` sending
  `x ↦ 0`, `h ↦ -h / 2`, `y ↦ -y`, together with the closed-form action of its Hopf Rota–Baxter
  extension `extendLieOp (sl2RotaBaxterOp F)` on all PBW monomials.
- Joint intended-domain non-vacuity witnesses over `ℚ` showing that `U(sl (Fin 2) ℚ)` is
  non-commutative and that `extendLieOp (sl2RotaBaxterOp ℚ)` is distinct from the identity and the
  antipode and is not an algebra homomorphism.

## Main declarations

- `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2X`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2H`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2Y`: standard Chevalley generators of
  `sl (Fin 2) F`.
- `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2_bracket_H_X`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2_bracket_H_Y`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2_bracket_X_Y`: standard Lie bracket relations.
- `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2Basis`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2Basis_zero`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2Basis_one`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2Basis_two`: standard linear basis of
  `sl (Fin 2) F`.
- `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2PBWBasis`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2PBWBasis_apply`: ordered PBW monomial basis
  `ι x ^ i * ι h ^ j * ι y ^ k` of `UniversalEnvelopingAlgebra F (sl (Fin 2) F)`.
- `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2RotaBaxterOp`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2RotaBaxterOp_apply_X`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2RotaBaxterOp_apply_H`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2RotaBaxterOp_apply_Y`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.instIsLieRotaBaxterOpSl2`: weight-1 Lie
  Rota–Baxter operator on `sl (Fin 2) F`.
- `Papers.arxiv_2011_14390.EnvelopingAlgebra.extendLieOp_sl2_X_mul`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.extendLieOp_sl2_X_mul'`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.extendLieOp_sl2_mul_Y`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.extendLieOp_sl2_monomial`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.extendLieOp_sl2PBWBasis`: closed-form action of the
  Hopf Rota–Baxter extension on PBW monomials.
- `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2_enveloping_noncomm`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2_extendLieOp_ne_id`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2_extendLieOp_ne_antipode`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.sl2_extendLieOp_not_map_mul`: non-vacuity and
  non-multiplicativity witnesses over `ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2011.14390`), §3 Example 1 (lines 386–407):
  basis `(x, h, y)` and multiplication table (`sl2X`, `sl2H`, `sl2Y`, `sl2Basis`,
  `sl2_bracket_H_X`, `sl2_bracket_H_Y`, `sl2_bracket_X_Y`), weight-1 Lie Rota–Baxter operator `R`
  (`sl2RotaBaxterOp`, `instIsLieRotaBaxterOpSl2`), PBW monomial basis `x^i h^j y^k`
  (`sl2PBWBasis`, `sl2PBWBasis_apply`), and explicit extension formulas (`extendLieOp_sl2_X_mul`,
  `extendLieOp_sl2_mul_Y`, `extendLieOp_sl2_monomial`, `extendLieOp_sl2PBWBasis`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14390.EnvelopingAlgebra

open UniversalEnvelopingAlgebra LieAlgebra.SpecialLinear

/-! ### Standard generators, multiplication table, and PBW monomial basis -/

section Generators

variable (F : Type*) [CommRing F]

/-- Standard raising generator `e = E_{0,1}` of `sl (Fin 2) F`. -/
def sl2X : sl (Fin 2) F := single 0 1 (by decide) (1 : F)

/-- Standard Cartan generator `h = E_{0,0} - E_{1,1}` of `sl (Fin 2) F`. -/
def sl2H : sl (Fin 2) F := singleSubSingle 0 1 (1 : F)

/-- Standard lowering generator `f = E_{1,0}` of `sl (Fin 2) F`. -/
def sl2Y : sl (Fin 2) F := single 1 0 (by decide) (1 : F)

/-- Multiplication table relation `⁅sl2H F, sl2X F⁆ = (2 : F) • sl2X F`. -/
theorem sl2_bracket_H_X : ⁅sl2H F, sl2X F⁆ = (2 : F) • sl2X F := by
  apply Subtype.ext
  ext i j
  rw [sl_bracket]
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2X, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

/-- Multiplication table relation `⁅sl2H F, sl2Y F⁆ = -((2 : F) • sl2Y F)`. -/
theorem sl2_bracket_H_Y : ⁅sl2H F, sl2Y F⁆ = -((2 : F) • sl2Y F) := by
  apply Subtype.ext
  ext i j
  rw [sl_bracket]
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2Y, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Multiplication table relation `⁅sl2X F, sl2Y F⁆ = sl2H F`. -/
theorem sl2_bracket_X_Y : ⁅sl2X F, sl2Y F⁆ = sl2H F := by
  apply Subtype.ext
  ext i j
  rw [sl_bracket]
  fin_cases i <;> fin_cases j <;> simp [sl2X, sl2Y, sl2H]

/-- Standard ordered linear basis `(sl2X F, sl2H F, sl2Y F)` of `sl (Fin 2) F` indexed by
`Fin 3`. -/
noncomputable def sl2Basis : Module.Basis (Fin 3) F (sl (Fin 2) F) :=
  Module.Basis.ofEquivFun
    { toFun := fun M ↦ ![M.1 0 1, M.1 0 0, M.1 1 0]
      invFun := fun v ↦ v 0 • sl2X F + v 1 • sl2H F + v 2 • sl2Y F
      map_add' := fun A B ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r A ↦ by
        ext i
        fin_cases i <;> simp
      left_inv := fun M ↦ Subtype.ext <| by
        have htr : M.1 0 0 + M.1 1 1 = 0 := by
          have hm := LinearMap.mem_ker.mp M.2
          change Matrix.trace M.1 = 0 at hm
          simpa [Matrix.trace, Fin.sum_univ_two] using hm
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [sl2X, sl2H, sl2Y, eq_neg_of_add_eq_zero_right htr]
      right_inv := fun v ↦ by
        ext i
        fin_cases i <;> simp [sl2X, sl2H, sl2Y] }

/-- The zeroth vector of `sl2Basis F` is `sl2X F`. -/
@[simp, grind =] theorem sl2Basis_zero : sl2Basis F 0 = sl2X F := by
  simp [sl2Basis, Module.Basis.coe_ofEquivFun]

/-- The first vector of `sl2Basis F` is `sl2H F`. -/
@[simp, grind =] theorem sl2Basis_one : sl2Basis F 1 = sl2H F := by
  simp [sl2Basis, Module.Basis.coe_ofEquivFun]

/-- The second vector of `sl2Basis F` is `sl2Y F`. -/
@[simp, grind =] theorem sl2Basis_two : sl2Basis F 2 = sl2Y F := by
  simp [sl2Basis, Module.Basis.coe_ofEquivFun]

/-- Ordered Poincaré–Birkhoff–Witt monomial basis of `UniversalEnvelopingAlgebra F (sl (Fin 2) F)`
indexed by exponent triples `(i, j, k) : ℕ × ℕ × ℕ`, with basis vector
`ι F (sl2X F) ^ i * ι F (sl2H F) ^ j * ι F (sl2Y F) ^ k`. -/
noncomputable def sl2PBWBasis :
    Module.Basis (ℕ × ℕ × ℕ) F (UniversalEnvelopingAlgebra F (sl (Fin 2) F)) :=
  (sl2Basis F).pbwBasis.reindex
    (Finsupp.equivFunOnFinite.trans
      { toFun := fun f ↦ (f 0, f 1, f 2)
        invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        left_inv := fun f ↦ by
          ext i
          fin_cases i <;> rfl
        right_inv := fun _ ↦ rfl })

/-- Evaluation of `sl2PBWBasis F` on an exponent triple `(i, j, k)`:
`sl2PBWBasis F (i, j, k) = ι F (sl2X F) ^ i * ι F (sl2H F) ^ j * ι F (sl2Y F) ^ k`. -/
@[simp, grind =] theorem sl2PBWBasis_apply (i j k : ℕ) :
    sl2PBWBasis F (i, j, k) =
      ι F (sl2X F) ^ i * ι F (sl2H F) ^ j * ι F (sl2Y F) ^ k := by
  rw [sl2PBWBasis, Module.Basis.reindex_apply]
  change (sl2Basis F).pbwBasis (Finsupp.equivFunOnFinite.symm ![i, j, k]) = _
  rw [Module.Basis.pbwBasis_eq_prod_pow_fin]
  have hfin : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfin]
  simp [sl2Basis_zero, sl2Basis_one, sl2Basis_two, mul_assoc]

end Generators

/-! ### Weight-1 Lie Rota–Baxter operator on `sl (Fin 2) F` and its extension -/

section OverField

variable (F : Type*) [Field F] [CharZero F]

/-- The weight-1 Lie Rota–Baxter operator on `sl (Fin 2) F` sending `sl2X F ↦ 0`,
`sl2H F ↦ -((2 : F)⁻¹ • sl2H F)`, and `sl2Y F ↦ -sl2Y F`, defined directly on trace-zero
`2 × 2` matrices by `M ↦ ![![-(M 0 0 / 2), 0], ![-(M 1 0), -(M 1 1 / 2)]]`. -/
def sl2RotaBaxterOp : sl (Fin 2) F →ₗ[F] sl (Fin 2) F where
  toFun M :=
    ⟨Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -(M.1 0 0 / 2) else 0)
      else (if j = 0 then -(M.1 1 0) else -(M.1 1 1 / 2))), by
      change Matrix.trace (Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -(M.1 0 0 / 2) else 0)
        else (if j = 0 then -(M.1 1 0) else -(M.1 1 1 / 2)))) = 0
      have htr : M.1 0 0 + M.1 1 1 = 0 := by
        have hm := LinearMap.mem_ker.mp M.2
        change Matrix.trace M.1 = 0 at hm
        simpa [Matrix.trace, Fin.sum_univ_two] using hm
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.of_apply,
        ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff]
      calc -(M.1 0 0 / 2) + -(M.1 1 1 / 2) = -(M.1 0 0 + M.1 1 1) / 2 := by ring
        _ = 0 := by rw [htr]; ring⟩
  map_add' A B := Subtype.ext <| by
    ext i j
    change (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -((A + B).1 0 0 / 2) else 0)
        else (if j = 0 then -((A + B).1 1 0) else -((A + B).1 1 1 / 2))) i j =
      ((Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then -(A.1 0 0 / 2) else 0)
          else (if j = 0 then -(A.1 1 0) else -(A.1 1 1 / 2))) +
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then -(B.1 0 0 / 2) else 0)
          else (if j = 0 then -(B.1 1 0) else -(B.1 1 1 / 2)))) i j
    fin_cases i <;> fin_cases j <;>
      simp only [AddMemClass.coe_add, Matrix.add_apply, Matrix.of_apply, Fin.zero_eta,
        Fin.isValue, Fin.mk_one, ↓reduceIte, one_ne_zero, Fin.ext_iff, Fin.val_one,
        Fin.val_zero] <;> ring
  map_smul' r A := Subtype.ext <| by
    ext i j
    change (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -((r • A).1 0 0 / 2) else 0)
        else (if j = 0 then -((r • A).1 1 0) else -((r • A).1 1 1 / 2))) i j =
      (r • (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -(A.1 0 0 / 2) else 0)
        else (if j = 0 then -(A.1 1 0) else -(A.1 1 1 / 2)))) i j
    fin_cases i <;> fin_cases j <;>
      simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte,
        one_ne_zero, Fin.ext_iff, Fin.val_one, Fin.val_zero] <;> ring

private lemma coe_sl2RotaBaxterOp_apply (M : sl (Fin 2) F) (i j : Fin 2) :
    (sl2RotaBaxterOp F M).1 i j =
      if i = 0 then (if j = 0 then -(M.1 0 0 / 2) else 0)
      else (if j = 0 then -(M.1 1 0) else -(M.1 1 1 / 2)) := rfl

/-- Action of `sl2RotaBaxterOp F` on `sl2X F`: `sl2RotaBaxterOp F (sl2X F) = 0`. -/
@[simp, grind =] theorem sl2RotaBaxterOp_apply_X : sl2RotaBaxterOp F (sl2X F) = 0 := by
  apply Subtype.ext
  ext i j
  rw [coe_sl2RotaBaxterOp_apply]
  fin_cases i <;> fin_cases j <;> simp [sl2X]

/-- Action of `sl2RotaBaxterOp F` on `sl2H F`:
`sl2RotaBaxterOp F (sl2H F) = -((2 : F)⁻¹ • sl2H F)`. -/
@[simp, grind =] theorem sl2RotaBaxterOp_apply_H :
    sl2RotaBaxterOp F (sl2H F) = -((2 : F)⁻¹ • sl2H F) := by
  apply Subtype.ext
  ext i j
  rw [coe_sl2RotaBaxterOp_apply]
  change _ = (-(((2 : F)⁻¹ • sl2H F : sl (Fin 2) F).1)) i j
  rw [SetLike.val_smul]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, sl2H, val_singleSubSingle,
      Matrix.sub_apply, Matrix.single_apply, and_self, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  · simp [sl2H]
  · simp [sl2H]
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, sl2H, val_singleSubSingle,
      Matrix.sub_apply, Matrix.single_apply, one_ne_zero, and_self, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring

/-- Action of `sl2RotaBaxterOp F` on `sl2Y F`: `sl2RotaBaxterOp F (sl2Y F) = -sl2Y F`. -/
@[simp, grind =] theorem sl2RotaBaxterOp_apply_Y :
    sl2RotaBaxterOp F (sl2Y F) = -sl2Y F := by
  apply Subtype.ext
  ext i j
  rw [coe_sl2RotaBaxterOp_apply]
  fin_cases i <;> fin_cases j <;> simp [sl2Y]

/-- `sl2RotaBaxterOp F` is a Lie Rota–Baxter operator of weight `1` on `sl (Fin 2) F`. -/
instance instIsLieRotaBaxterOpSl2 :
    RotaBaxter.IsLieRotaBaxterOp (1 : F) (sl2RotaBaxterOp F) where
  map_lie_rotaBaxter A B := Subtype.ext <| by
    have hA : A.1 1 1 = -(A.1 0 0) := by
      have hm := LinearMap.mem_ker.mp A.2
      change Matrix.trace A.1 = 0 at hm
      have htr : A.1 0 0 + A.1 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hm
      exact eq_neg_of_add_eq_zero_right htr
    have hB : B.1 1 1 = -(B.1 0 0) := by
      have hm := LinearMap.mem_ker.mp B.2
      change Matrix.trace B.1 = 0 at hm
      have htr : B.1 0 0 + B.1 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hm
      exact eq_neg_of_add_eq_zero_right htr
    ext i j
    rw [one_smul, map_add, map_add]
    change ⁅sl2RotaBaxterOp F A, sl2RotaBaxterOp F B⁆.1 i j =
      (sl2RotaBaxterOp F ⁅sl2RotaBaxterOp F A, B⁆).1 i j +
        (sl2RotaBaxterOp F ⁅A, sl2RotaBaxterOp F B⁆).1 i j +
        (sl2RotaBaxterOp F ⁅A, B⁆).1 i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sl_bracket, coe_sl2RotaBaxterOp_apply,
        Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, ite_true, ite_false,
        one_ne_zero, hA, hB] <;>
      ring

variable {F}

/-- `extendLieOp (sl2RotaBaxterOp F)` annihilates left-multiples of `ι F (sl2X F)`. -/
@[grind =] theorem extendLieOp_sl2_X_mul
    (b : UniversalEnvelopingAlgebra F (sl (Fin 2) F)) :
    extendLieOp (sl2RotaBaxterOp F) (ι F (sl2X F) * b) = 0 := by
  rw [extendLieOp_ι_mul, extendLieOp_ι, sl2RotaBaxterOp_apply_X, map_zero]
  simp

/-- Simp-normal form of `extendLieOp_sl2_X_mul`. -/
@[simp] theorem extendLieOp_sl2_X_mul'
    (b : UniversalEnvelopingAlgebra F (sl (Fin 2) F)) :
    extendLieOp (sl2RotaBaxterOp F)
        (mkAlgHom F (sl (Fin 2) F) (TensorAlgebra.ι F (sl2X F)) * b) = 0 := by
  simpa only [ι_apply] using extendLieOp_sl2_X_mul b

/-- `extendLieOp (sl2RotaBaxterOp F)` moves `ι F (sl2Y F)` from right to left with a sign flip:
`B (b * ι y) = -(ι y * B b)`. -/
theorem extendLieOp_sl2_mul_Y (b : UniversalEnvelopingAlgebra F (sl (Fin 2) F)) :
    extendLieOp (sl2RotaBaxterOp F) (b * ι F (sl2Y F)) =
      -(ι F (sl2Y F) * extendLieOp (sl2RotaBaxterOp F) b) := by
  have hrec := extendLieOp_ι_mul (sl2RotaBaxterOp F) (sl2Y F) b
  rw [extendLieOp_ι, sl2RotaBaxterOp_apply_Y, map_neg] at hrec
  have hneg : (-ι F (sl2Y F)) * b - b * (-ι F (sl2Y F)) =
      b * ι F (sl2Y F) - ι F (sl2Y F) * b := by
    rw [neg_mul, mul_neg]; abel
  rw [hneg, map_sub, neg_mul] at hrec
  have h0 := sub_eq_zero.mpr hrec
  have hsimp : extendLieOp (sl2RotaBaxterOp F) (ι F (sl2Y F) * b) -
      (-(ι F (sl2Y F) * extendLieOp (sl2RotaBaxterOp F) b) -
        (extendLieOp (sl2RotaBaxterOp F) (b * ι F (sl2Y F)) -
          extendLieOp (sl2RotaBaxterOp F) (ι F (sl2Y F) * b))) =
      extendLieOp (sl2RotaBaxterOp F) (b * ι F (sl2Y F)) +
        ι F (sl2Y F) * extendLieOp (sl2RotaBaxterOp F) b := by abel
  rw [hsimp] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma extendLieOp_sl2_H_pow (j : ℕ) :
    extendLieOp (sl2RotaBaxterOp F) (ι F (sl2H F) ^ j) =
      ((-1 : F) ^ j * ((2 : F) ^ j)⁻¹) • (ι F (sl2H F) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', extendLieOp_ι_mul, extendLieOp_ι, sl2RotaBaxterOp_apply_H,
      map_neg, map_smul, ih]
    have hcomm : (-((2 : F)⁻¹ • ι F (sl2H F))) * ι F (sl2H F) ^ j -
        ι F (sl2H F) ^ j * (-((2 : F)⁻¹ • ι F (sl2H F))) = 0 := by
      rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, ← pow_succ', ← pow_succ]
      abel
    rw [hcomm, map_zero, sub_zero, neg_mul, smul_mul_assoc, mul_smul_comm, ← pow_succ',
      ← neg_smul, smul_smul, pow_succ (-1 : F) j, pow_succ (2 : F) j, mul_inv]
    congr 1
    ring

private lemma extendLieOp_sl2_mul_Y_pow (b : UniversalEnvelopingAlgebra F (sl (Fin 2) F))
    (k : ℕ) :
    extendLieOp (sl2RotaBaxterOp F) (b * ι F (sl2Y F) ^ k) =
      (-1 : F) ^ k • (ι F (sl2Y F) ^ k * extendLieOp (sl2RotaBaxterOp F) b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, extendLieOp_sl2_mul_Y, ih, mul_smul_comm, ← mul_assoc,
      ← pow_succ', ← neg_one_smul F, smul_smul, pow_succ (-1 : F) k, pow_succ]
    congr 1
    ring

/-- Explicit closed-form action of `extendLieOp (sl2RotaBaxterOp F)` on ordered PBW monomials
`ι F (sl2X F) ^ i * ι F (sl2H F) ^ j * ι F (sl2Y F) ^ k` in `U(sl (Fin 2) F)`. -/
theorem extendLieOp_sl2_monomial (i j k : ℕ) :
    extendLieOp (sl2RotaBaxterOp F) (ι F (sl2X F) ^ i * ι F (sl2H F) ^ j * ι F (sl2Y F) ^ k) =
      if 0 < i then 0
      else ((-1 : F) ^ (j + k) * ((2 : F) ^ j)⁻¹) •
        (ι F (sl2Y F) ^ k * ι F (sl2H F) ^ j) := by
  cases i with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceIte, pow_zero, one_mul]
    rw [extendLieOp_sl2_mul_Y_pow, extendLieOp_sl2_H_pow, mul_smul_comm, smul_smul,
      pow_add (-1 : F) j k]
    congr 1
    ring
  | succ i =>
    simp only [Nat.zero_lt_succ, ↓reduceIte]
    rw [pow_succ', mul_assoc, mul_assoc, extendLieOp_sl2_X_mul]

/-- Explicit closed-form action of `extendLieOp (sl2RotaBaxterOp F)` evaluated directly on the
PBW monomial basis `sl2PBWBasis F`. -/
theorem extendLieOp_sl2PBWBasis (i j k : ℕ) :
    extendLieOp (sl2RotaBaxterOp F) (sl2PBWBasis F (i, j, k)) =
      if 0 < i then 0
      else ((-1 : F) ^ (j + k) * ((2 : F) ^ j)⁻¹) •
        (ι F (sl2Y F) ^ k * ι F (sl2H F) ^ j) := by
  rw [sl2PBWBasis_apply, extendLieOp_sl2_monomial]

end OverField

/-! ### Joint intended-domain non-vacuity witnesses over `ℚ` -/

section NonVacuity

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma sl2X_ne_zero_rat : sl2X ℚ ≠ 0 := by
  intro h
  have h01 := congr_fun₂ (congrArg Subtype.val h) 0 1
  simp [sl2X] at h01

/-- Joint intended-domain non-vacuity: `U(sl (Fin 2) ℚ)` is non-commutative. -/
theorem sl2_enveloping_noncomm :
    ι ℚ (sl2H ℚ) * ι ℚ (sl2X ℚ) ≠ ι ℚ (sl2X ℚ) * ι ℚ (sl2H ℚ) := by
  intro h
  have hsub : ι ℚ (sl2H ℚ) * ι ℚ (sl2X ℚ) - ι ℚ (sl2X ℚ) * ι ℚ (sl2H ℚ) = (ι ℚ) 0 := by
    rw [map_zero]
    exact sub_eq_zero.mpr h
  rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, sl2_bracket_H_X] at hsub
  have hsmul := TauCeti.UniversalEnvelopingAlgebra.ι_injective ℚ (sl (Fin 2) ℚ) hsub
  have h0 := (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
  exact sl2X_ne_zero_rat h0

/-- Joint intended-domain non-vacuity: `extendLieOp (sl2RotaBaxterOp ℚ)` is distinct from the
identity coalgebra endomorphism on `U(sl (Fin 2) ℚ)`. -/
theorem sl2_extendLieOp_ne_id :
    extendLieOp (sl2RotaBaxterOp ℚ) ≠
      CoalgHom.id ℚ (UniversalEnvelopingAlgebra ℚ (sl (Fin 2) ℚ)) := by
  intro heq
  have h := DFunLike.congr_fun heq (ι ℚ (sl2X ℚ))
  rw [extendLieOp_ι, sl2RotaBaxterOp_apply_X, CoalgHom.id_apply] at h
  exact sl2X_ne_zero_rat (TauCeti.UniversalEnvelopingAlgebra.ι_injective ℚ (sl (Fin 2) ℚ) h.symm)

/-- Joint intended-domain non-vacuity: `extendLieOp (sl2RotaBaxterOp ℚ)` is distinct from the
antipode on `U(sl (Fin 2) ℚ)`. -/
theorem sl2_extendLieOp_ne_antipode :
    extendLieOp (sl2RotaBaxterOp ℚ) ≠
      (HopfAlgebra.antipodeCoalgEquivOfIsCocomm ℚ
        (UniversalEnvelopingAlgebra ℚ (sl (Fin 2) ℚ))).toCoalgHom := by
  intro heq
  have h := DFunLike.congr_fun heq (ι ℚ (sl2X ℚ))
  rw [extendLieOp_ι, sl2RotaBaxterOp_apply_X] at h
  change (ι ℚ) 0 = HopfAlgebra.antipode ℚ (ι ℚ (sl2X ℚ)) at h
  rw [(Friedrichs.isPrimitiveElem_ι (sl2X ℚ)).antipode_eq_neg, ← map_neg] at h
  have h0 := TauCeti.UniversalEnvelopingAlgebra.ι_injective ℚ (sl (Fin 2) ℚ) h
  exact sl2X_ne_zero_rat (neg_eq_zero.mp h0.symm)

/-- Joint intended-domain non-vacuity: unlike commutative Hopf algebras,
`extendLieOp (sl2RotaBaxterOp ℚ)` is not multiplicative on `U(sl (Fin 2) ℚ)`. -/
theorem sl2_extendLieOp_not_map_mul :
    ¬ ∀ a b : UniversalEnvelopingAlgebra ℚ (sl (Fin 2) ℚ),
      extendLieOp (sl2RotaBaxterOp ℚ) (a * b) =
        extendLieOp (sl2RotaBaxterOp ℚ) a * extendLieOp (sl2RotaBaxterOp ℚ) b := by
  intro hmul
  have h := hmul (ι ℚ (sl2Y ℚ)) (ι ℚ (sl2X ℚ))
  have hyx : ι ℚ (sl2Y ℚ) * ι ℚ (sl2X ℚ) =
      ι ℚ (sl2X ℚ) * ι ℚ (sl2Y ℚ) - ι ℚ (sl2H ℚ) := by
    have hlie : ι ℚ ⁅sl2X ℚ, sl2Y ℚ⁆ =
        ι ℚ (sl2X ℚ) * ι ℚ (sl2Y ℚ) - ι ℚ (sl2Y ℚ) * ι ℚ (sl2X ℚ) := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    rw [sl2_bracket_X_Y] at hlie
    exact eq_sub_of_add_eq (by rw [add_comm, hlie, sub_add_cancel])
  rw [hyx, map_sub, extendLieOp_sl2_X_mul, zero_sub, extendLieOp_ι, sl2RotaBaxterOp_apply_H,
    extendLieOp_ι, extendLieOp_ι, sl2RotaBaxterOp_apply_X, map_zero, mul_zero,
    map_neg, neg_neg, ← map_zero (ι ℚ)] at h
  have h0 := TauCeti.UniversalEnvelopingAlgebra.ι_injective ℚ (sl (Fin 2) ℚ) h
  have hH0 : sl2H ℚ = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have h00 := congr_fun₂ (congrArg Subtype.val hH0) 0 0
  simp [sl2H] at h00

end NonVacuity

end Papers.arxiv_2011_14390.EnvelopingAlgebra
