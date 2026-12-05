module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Cecilia Herrera, Marcos Origlia,
   "Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups",
   arXiv:2012.11054, https://arxiv.org/abs/2012.11054. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.BiInvariant
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2012_11054.HigherCenterGeneral

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The Metric Lie Algebra Family $(\mathfrak{g}_{r,s}, \langle\cdot,\cdot\rangle)$

Formalizes the remainder of Section 5.1: the explicit family
$(\mathfrak{g}_{r,s}, \langle\cdot,\cdot\rangle)$ and its canonical strict CKY $2$-form,
structure reduction and unimodularity for $5$-dimensional metric Lie algebras with
$\dim \mathfrak{z} = 2$ (Lemma 5.2 and Remark), pairwise non-isometry and isometric
automorphism classification (Lemma 5.3), and uniqueness of strict CKY tensors up to scaling.

## Main declarations

* `Papers.arxiv_2012_11054.grsA4`, `Papers.arxiv_2012_11054.GrsRaw`,
  `Papers.arxiv_2012_11054.grsLie`, `Papers.arxiv_2012_11054.grsBasis`,
  `Papers.arxiv_2012_11054.grsCKYEnd`, `Papers.arxiv_2012_11054.grsCKYForm`,
  `Papers.arxiv_2012_11054.grsLie_isUnimodular`,
  `Papers.arxiv_2012_11054.grsCKYEnd_isCKYWith`: the canonical metric Lie algebra family
  $(\mathfrak{g}_{r,s}, \langle\cdot,\cdot\rangle)$ and its strict CKY tensor.
* `Papers.arxiv_2012_11054.isIsometricLieEquivGrsOfBasis`,
  `Papers.arxiv_2012_11054.exists_orthonormalBasis_of_isCKYWith_unit`,
  `Papers.arxiv_2012_11054.exists_isStrictCKY_iff_exists_isIsometricLieIsomorphic_grsLie`,
  `Papers.arxiv_2012_11054.exists_isStrictCKY_iff_exists_superReducedBasis`,
  `isUnimodular_of_exists_isStrictCKY`: Lemma 5.2 and Remark on unimodularity.
* `Papers.arxiv_2012_11054.grsLie_iso_params_and_matrix`,
  `Papers.arxiv_2012_11054.grsLie_isIsometricLieIsomorphic_iff`,
  `Papers.arxiv_2012_11054.grsLie_aut_pullback_grsCKYForm`,
  `Papers.arxiv_2012_11054.grsLie_isCKYWith_eq_smul`,
  `Papers.arxiv_2012_11054.isStrictCKY_unique_up_to_smul`: Lemma 5.3,
  automorphism classification, invariance of `grsCKYForm`, and uniqueness up to scaling.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 5.1: `\label{LBconditions}`, Remark after
  `\label{LBconditions}`, `\label{isometric}`.

## Formalization Notes

None.
-/

@[expose] public section

open Module TauCeti
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2012_11054

private theorem lie_right_eq_zero_of_mem_center {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (x : L) : ⁅x, z⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz x
private theorem lie_left_eq_zero_of_mem_center {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (x : L) : ⁅z, x⁆ = 0 := by
  rw [← lie_skew z x, lie_right_eq_zero_of_mem_center hz x, neg_zero]

/-! ### 1. Section 5.1: The Family $(\mathfrak{g}_{r,s}, \langle\cdot,\cdot\rangle)$ -/

section GrsModel

/-- The structure constant $a_4 = (s^2 - r^2) / s$ in `\label{super-reduced-Lie_brackets}`. -/
def grsA4 (r s : ℝ) : ℝ := (s ^ 2 - r ^ 2) / s

/-- Underlying `5`-dimensional real Lie algebra of $(\mathfrak{g}_{r,s}, \langle\cdot,\cdot\rangle)$
with basis `{ξ, z₁, z₂, x, y}`. -/
@[ext]
structure GrsRaw (_r _s : ℝ) : Type where
  /-- Coordinate vector in `Fin 5 → ℝ`. -/
  toFun : Fin 5 → ℝ

namespace GrsRaw
@[simp]
theorem mk_toFun {r s : ℝ} (f : Fin 5 → ℝ) : (⟨f⟩ : GrsRaw r s).toFun = f := rfl

instance instAdd (r s : ℝ) : Add (GrsRaw r s) := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
instance instZero (r s : ℝ) : Zero (GrsRaw r s) := ⟨⟨0⟩⟩
instance instNeg (r s : ℝ) : Neg (GrsRaw r s) := ⟨fun u ↦ ⟨-u.toFun⟩⟩
instance instSMul (r s : ℝ) : SMul ℝ (GrsRaw r s) := ⟨fun c u ↦ ⟨c • u.toFun⟩⟩

@[simp] private theorem add_toFun {r s : ℝ} (u v : GrsRaw r s) (k : Fin 5) :
    (u + v).toFun k = u.toFun k + v.toFun k := rfl
@[simp] private theorem zero_toFun {r s : ℝ} (k : Fin 5) : (0 : GrsRaw r s).toFun k = 0 := rfl
@[simp] private theorem neg_toFun {r s : ℝ} (u : GrsRaw r s) (k : Fin 5) :
    (-u).toFun k = -u.toFun k := rfl
@[simp] private theorem smul_toFun {r s : ℝ} (c : ℝ) (u : GrsRaw r s) (k : Fin 5) :
    (c • u).toFun k = c * u.toFun k := rfl

instance instAddCommGroup (r s : ℝ) : AddCommGroup (GrsRaw r s) where
  add_assoc u v w := by ext k; exact add_assoc _ _ _
  zero_add u := by ext k; exact zero_add _
  add_zero u := by ext k; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext k; exact neg_add_cancel _
  add_comm u v := by ext k; exact add_comm _ _

instance instModule (r s : ℝ) : Module ℝ (GrsRaw r s) where
  one_smul u := by ext k; exact one_mul _
  mul_smul a b u := by ext k; exact mul_assoc _ _ _
  smul_zero a := by ext k; exact mul_zero _
  smul_add a u v := by ext k; exact mul_add _ _ _
  add_smul a b u := by ext k; exact add_mul _ _ _
  zero_smul u := by ext k; exact zero_mul _

/-- Raw Lie bracket on `GrsRaw r s` matching `\label{super-reduced-Lie_brackets}`. -/
def bracket (r s : ℝ) (u v : GrsRaw r s) : GrsRaw r s :=
  ⟨![s * (u.toFun 3 * v.toFun 4 - u.toFun 4 * v.toFun 3),
     r * (u.toFun 0 * v.toFun 3 - u.toFun 3 * v.toFun 0),
     r * (u.toFun 0 * v.toFun 4 - u.toFun 4 * v.toFun 0),
     -grsA4 r s * (u.toFun 0 * v.toFun 4 - u.toFun 4 * v.toFun 0),
     grsA4 r s * (u.toFun 0 * v.toFun 3 - u.toFun 3 * v.toFun 0)]⟩

@[simp] private theorem bracket_toFun (r s : ℝ) (u v : GrsRaw r s) :
    (bracket r s u v).toFun =
      ![s * (u.toFun 3 * v.toFun 4 - u.toFun 4 * v.toFun 3),
        r * (u.toFun 0 * v.toFun 3 - u.toFun 3 * v.toFun 0),
        r * (u.toFun 0 * v.toFun 4 - u.toFun 4 * v.toFun 0),
        -grsA4 r s * (u.toFun 0 * v.toFun 4 - u.toFun 4 * v.toFun 0),
        grsA4 r s * (u.toFun 0 * v.toFun 3 - u.toFun 3 * v.toFun 0)] := rfl

instance instLieRing (r s : ℝ) : LieRing (GrsRaw r s) where
  bracket := bracket r s
  add_lie u v w := by
    ext k
    change (bracket r s (u + v) w).toFun k = (bracket r s u w).toFun k + (bracket r s v w).toFun k
    fin_cases k <;> simp only [bracket_toFun, add_toFun, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  lie_add u v w := by
    ext k
    change (bracket r s u (v + w)).toFun k = (bracket r s u v).toFun k + (bracket r s u w).toFun k
    fin_cases k <;> simp only [bracket_toFun, add_toFun, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  lie_self u := by
    ext k; change (bracket r s u u).toFun k = (0 : GrsRaw r s).toFun k
    fin_cases k <;> simp only [bracket_toFun, zero_toFun, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  leibniz_lie u v w := by
    ext k
    change (bracket r s u (bracket r s v w)).toFun k =
      (bracket r s (bracket r s u v) w).toFun k + (bracket r s v (bracket r s u w)).toFun k
    fin_cases k <;> simp only [bracket_toFun, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

instance instLieAlgebra (r s : ℝ) : LieAlgebra ℝ (GrsRaw r s) where
  lie_smul c u v := by
    ext k; change (bracket r s u (c • v)).toFun k = c * (bracket r s u v).toFun k
    fin_cases k <;> simp only [bracket_toFun, smul_toFun, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Coordinate linear equivalence `GrsRaw r s ≃ₗ[ℝ] (Fin 5 → ℝ)`. -/
def linearEquivFun (r s : ℝ) : GrsRaw r s ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := GrsRaw.toFun; invFun := GrsRaw.mk
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Coordinate basis of `GrsRaw r s`. -/
def basis (r s : ℝ) : Module.Basis (Fin 5) ℝ (GrsRaw r s) :=
  (Pi.basisFun ℝ (Fin 5)).map (linearEquivFun r s).symm

@[simp] theorem basis_toFun (r s : ℝ) (i : Fin 5) :
    (basis r s i).toFun = Pi.single i (1 : ℝ) := by simp [basis, linearEquivFun]

end GrsRaw

/-- The concrete `5`-dimensional metric Lie algebra
$(\mathfrak{g}_{r,s}, \langle\cdot,\cdot\rangle)$ of Section 5.1, built via `GramLieAlgebra`
with identity Gram matrix. -/
abbrev grsLie (r s : ℝ) : Type :=
  GramLieAlgebra 5 (GrsRaw r s) (GrsRaw.basis r s) (1 : Matrix (Fin 5) (Fin 5) ℝ) Matrix.PosDef.one

/-- Orthonormal basis `{ξ, z₁, z₂, x, y}` of `grsLie r s`. -/
def grsBasis (r s : ℝ) : OrthonormalBasis (Fin 5) ℝ (grsLie r s) :=
  (GramLieAlgebra.basis (b := GrsRaw.basis r s) (G := (1 : Matrix (Fin 5) (Fin 5) ℝ))
    (hG := Matrix.PosDef.one)).toOrthonormalBasis
    (orthonormal_iff_ite.mpr fun i j ↦ by simp [Matrix.one_apply])

@[simp] theorem grsBasis_toLie (r s : ℝ) (i : Fin 5) :
    (grsBasis r s i).toLie.toFun = Pi.single i (1 : ℝ) := by
  rw [grsBasis, Module.Basis.coe_toOrthonormalBasis, GramLieAlgebra.toLie_basis, GrsRaw.basis_toFun]

theorem grsLie_finrank (r s : ℝ) : Module.finrank ℝ (grsLie r s) = 5 := GramLieAlgebra.finrank

theorem grsLie_inner_eq (r s : ℝ) (u v : grsLie r s) :
    ⟪u, v⟫ = u.toLie.toFun 0 * v.toLie.toFun 0 + u.toLie.toFun 1 * v.toLie.toFun 1 +
      u.toLie.toFun 2 * v.toLie.toFun 2 + u.toLie.toFun 3 * v.toLie.toFun 3 +
      u.toLie.toFun 4 * v.toLie.toFun 4 := by
  rw [GramLieAlgebra.inner_eq_dotProduct]
  have heq : ∀ w : grsLie r s, (GrsRaw.basis r s).equivFun w.toLie = w.toLie.toFun := fun w ↦ by
    ext k; simp [GrsRaw.basis, GrsRaw.linearEquivFun]
  rw [heq u, heq v, Matrix.one_mulVec, dotProduct, Fin.sum_univ_five]

theorem grsLie_inner_basis (r s : ℝ) (i : Fin 5) (u : grsLie r s) :
    ⟪grsBasis r s i, u⟫ = u.toLie.toFun i := by
  rw [grsLie_inner_eq, grsBasis_toLie]; fin_cases i <;> simp

theorem grsLie_bracket_toLie (r s : ℝ) (u v : grsLie r s) :
    ⁅u, v⁆.toLie = GrsRaw.bracket r s u.toLie v.toLie := rfl

theorem grsBasis_lie_0_3 (r s : ℝ) :
    ⁅grsBasis r s 0, grsBasis r s 3⁆ = r • grsBasis r s 1 + grsA4 r s • grsBasis r s 4 := by
  apply (grsBasis r s).repr.injective; ext k
  simp only [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, grsLie_bracket_toLie,
    GrsRaw.bracket_toFun, grsBasis_toLie, inner_add_right, real_inner_smul_right]
  fin_cases k <;> simp

theorem grsBasis_lie_0_4 (r s : ℝ) :
    ⁅grsBasis r s 0, grsBasis r s 4⁆ = r • grsBasis r s 2 - grsA4 r s • grsBasis r s 3 := by
  apply (grsBasis r s).repr.injective; ext k
  simp only [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, grsLie_bracket_toLie,
    GrsRaw.bracket_toFun, grsBasis_toLie, inner_sub_right, real_inner_smul_right]
  fin_cases k <;> simp

theorem grsBasis_lie_3_4 (r s : ℝ) :
    ⁅grsBasis r s 3, grsBasis r s 4⁆ = s • grsBasis r s 0 := by
  apply (grsBasis r s).repr.injective; ext k
  simp only [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, grsLie_bracket_toLie,
    GrsRaw.bracket_toFun, grsBasis_toLie, real_inner_smul_right]
  fin_cases k <;> simp

theorem grsLie_mem_center_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : grsLie r s) :
    u ∈ LieAlgebra.center ℝ (grsLie r s) ↔
      u.toLie.toFun 0 = 0 ∧ u.toLie.toFun 3 = 0 ∧ u.toLie.toFun 4 = 0 := by
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h3, h4⟩ v ↦ ?_⟩
  · have h3' :=
      congrFun (congrArg GrsRaw.toFun (congrArg GramLieAlgebra.toLie (h (grsBasis r s 3))))
    have h4' :=
      congrFun (congrArg GrsRaw.toFun (congrArg GramLieAlgebra.toLie (h (grsBasis r s 4))))
    have ha := h3' 1; have hb := h3' 0; have hc := h4' 0
    simp only [grsLie_bracket_toLie, GrsRaw.bracket_toFun, grsBasis_toLie,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, Fin.reduceEq,
      ↓reduceIte, zero_mul, one_mul, zero_sub, sub_zero] at ha hb hc
    change r * -(u.toLie.toFun 0) = (0 : GrsRaw r s).toFun 1 at ha
    change s * u.toLie.toFun 4 = (0 : GrsRaw r s).toFun 0 at hb
    change s * -(u.toLie.toFun 3) = (0 : GrsRaw r s).toFun 0 at hc
    rw [GrsRaw.zero_toFun, mul_neg, neg_eq_zero] at ha hc
    rw [GrsRaw.zero_toFun] at hb
    exact ⟨(mul_eq_zero.mp ha).resolve_left hr.ne',
      (mul_eq_zero.mp hc).resolve_left hs.ne',
      (mul_eq_zero.mp hb).resolve_left hs.ne'⟩
  · apply (grsBasis r s).repr.injective; ext k
    simp only [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, grsLie_bracket_toLie,
      GrsRaw.bracket_toFun, map_zero, PiLp.zero_apply]
    fin_cases k <;> simp [h0, h3, h4]

theorem grsLie_mem_center_orthogonal_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : grsLie r s) :
    u ∈ (LieAlgebra.center ℝ (grsLie r s)).toSubmoduleᗮ ↔
      u.toLie.toFun 1 = 0 ∧ u.toLie.toFun 2 = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ z hz ↦ ?_⟩
  · have hz1 := (grsLie_mem_center_iff hr hs (grsBasis r s 1)).mpr (by simp)
    have hz2 := (grsLie_mem_center_iff hr hs (grsBasis r s 2)).mpr (by simp)
    exact ⟨by simpa [grsLie_inner_basis] using h _ hz1,
      by simpa [grsLie_inner_basis] using h _ hz2⟩
  · obtain ⟨hz0, hz3, hz4⟩ := (grsLie_mem_center_iff hr hs z).mp hz
    rw [grsLie_inner_eq, hz0, hz3, hz4, h1, h2]; ring

theorem grsLie_center_eq_span {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (LieAlgebra.center ℝ (grsLie r s)).toSubmodule =
      Submodule.span ℝ {grsBasis r s 1, grsBasis r s 2} := by
  ext u; rw [LieSubmodule.mem_toSubmodule, grsLie_mem_center_iff hr hs, Submodule.mem_span_pair]
  refine ⟨fun ⟨h0, h3, h4⟩ ↦ ⟨u.toLie.toFun 1, u.toLie.toFun 2, ?_⟩, ?_⟩
  · apply (grsBasis r s).repr.injective; ext k
    simp only [OrthonormalBasis.repr_apply_apply, inner_add_right, real_inner_smul_right,
      grsLie_inner_basis, grsBasis_toLie]; fin_cases k <;> simp [h0, h3, h4]
  · rintro ⟨a, b, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [← grsLie_inner_basis, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          grsLie_inner_basis, grsLie_inner_basis]; simp

theorem grsLie_finrank_center {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Module.finrank ℝ (LieAlgebra.center ℝ (grsLie r s)) = 2 := by
  change Module.finrank ℝ (LieAlgebra.center ℝ (grsLie r s)).toSubmodule = 2
  rw [grsLie_center_eq_span hr hs]
  have hli : LinearIndependent ℝ ![grsBasis r s 1, grsBasis r s 2] := by
    have hcmp : (![grsBasis r s 1, grsBasis r s 2] : Fin 2 → _) = grsBasis r s ∘ ![1, 2] := by
      ext i; fin_cases i <;> rfl
    rw [hcmp]; exact ((grsBasis r s).orthonormal.comp (f := ![1, 2]) (by decide)).linearIndependent
  have hrange : Set.range ![grsBasis r s 1, grsBasis r s 2] =
      {grsBasis r s 1, grsBasis r s 2} := by
    ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> [exact Or.inl hk.symm; exact Or.inr hk.symm],
      by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every metric Lie algebra `grsLie r s` is unimodular (`tr(ad_x) = 0`). -/
theorem grsLie_isUnimodular (r s : ℝ) : LieAlgebra.IsUnimodular ℝ (grsLie r s) := by
  rw [LieAlgebra.isUnimodular_iff]; intro x
  rw [LinearMap.trace_eq_matrix_trace ℝ (grsBasis r s).toBasis (LieAlgebra.ad ℝ (grsLie r s) x),
    Matrix.trace, Fin.sum_univ_five]
  simp [OrthonormalBasis.coe_toBasis, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply,
    LieAlgebra.ad_apply, grsLie_inner_basis, grsLie_bracket_toLie, GrsRaw.bracket_toFun,
    grsBasis_toLie]

@[simp] private theorem toLie_ofLie_grs {r s : ℝ} (v : GrsRaw r s) :
    (GramLieAlgebra.ofLie (b := GrsRaw.basis r s) (G := (1 : Matrix (Fin 5) (Fin 5) ℝ))
      (hG := Matrix.PosDef.one) v).toLie = v := rfl
@[simp] private theorem toLie_add_grs {r s : ℝ} (u v : grsLie r s) :
    (u + v).toLie = u.toLie + v.toLie := rfl
@[simp] private theorem toLie_smul_grs {r s : ℝ} (c : ℝ) (u : grsLie r s) :
    (c • u).toLie = c • u.toLie := rfl

/-- The canonical skew-symmetric endomorphism `T` on `grsLie r s` associated to the strict CKY
`2`-form `\eqref{Tisometrico}`. -/
def grsCKYEnd (r s : ℝ) : grsLie r s →ₗ[ℝ] grsLie r s where
  toFun u :=
    let α : ℝ := 2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)
    let β : ℝ := 2 / r
    let γ : ℝ := 4 / s
    (GramLieAlgebra.ofLie (b := GrsRaw.basis r s) (G := (1 : Matrix (Fin 5) (Fin 5) ℝ))
      (hG := Matrix.PosDef.one)
      ⟨![0, -α * u.toLie.toFun 2 - β * u.toLie.toFun 3,
         α * u.toLie.toFun 1 - β * u.toLie.toFun 4,
         β * u.toLie.toFun 1 - γ * u.toLie.toFun 4,
         β * u.toLie.toFun 2 + γ * u.toLie.toFun 3]⟩)
  map_add' u v := by
    apply (grsBasis r s).repr.injective; ext k
    simp only [OrthonormalBasis.repr_apply_apply, inner_add_right, grsLie_inner_basis,
      toLie_ofLie_grs, toLie_add_grs, GrsRaw.mk_toFun, GrsRaw.add_toFun]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  map_smul' c u := by
    apply (grsBasis r s).repr.injective; ext k
    simp only [OrthonormalBasis.repr_apply_apply, real_inner_smul_right, grsLie_inner_basis,
      toLie_ofLie_grs, toLie_smul_grs, GrsRaw.mk_toFun, GrsRaw.smul_toFun, RingHom.id_apply]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

@[simp] private theorem grsCKYEnd_toLie_toFun (r s : ℝ) (u : grsLie r s) :
    (grsCKYEnd r s u).toLie.toFun =
      ![0, -(2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) * u.toLie.toFun 2 - (2 / r) * u.toLie.toFun 3,
        (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) * u.toLie.toFun 1 - (2 / r) * u.toLie.toFun 4,
        (2 / r) * u.toLie.toFun 1 - (4 / s) * u.toLie.toFun 4,
        (2 / r) * u.toLie.toFun 2 + (4 / s) * u.toLie.toFun 3] := rfl

theorem isSkewSymmetric_grsCKYEnd (r s : ℝ) : IsSkewSymmetric (grsCKYEnd r s) := fun u v ↦ by
  simp only [grsLie_inner_eq, grsCKYEnd_toLie_toFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- The canonical strict CKY `2`-form `\eqref{Tisometrico}` on `grsLie r s`. -/
def grsCKYForm (r s : ℝ) : (grsLie r s) [⋀^Fin 2]→L[ℝ] ℝ :=
  twoFormOfEnd (grsCKYEnd r s) (isSkewSymmetric_grsCKYEnd r s)

/-- Explicit wedge-product expansion of `grsCKYForm r s`, matching `\eqref{Tisometrico}`:
`ω = (2(s² + 2r²)/(r²s)) z¹ ∧ z² + (2/r)(z¹ ∧ x* + z² ∧ y*) + (4/s) x* ∧ y*`. -/
theorem grsCKYForm_eq_wedge (r s : ℝ) :
    grsCKYForm r s =
      (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) •
          wedgeLeftForm (grsBasis r s 1) (dualOneForm (grsBasis r s 2)) +
        (2 / r) • (wedgeLeftForm (grsBasis r s 1) (dualOneForm (grsBasis r s 3)) +
          wedgeLeftForm (grsBasis r s 2) (dualOneForm (grsBasis r s 4))) +
        (4 / s) • wedgeLeftForm (grsBasis r s 3) (dualOneForm (grsBasis r s 4)) := by
  ext v; have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  simp only [grsCKYForm, twoFormOfEnd_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeLeftForm_one_apply, dualOneForm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, grsLie_inner_basis]
  rw [grsLie_inner_eq, grsCKYEnd_toLie_toFun]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `grsCKYEnd r s` is a strict CKY tensor on `grsLie r s` with unit associated vector
`ξ = grsBasis r s 0` (proved via Proposition 4.4). -/
theorem grsCKYEnd_isCKYWith {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsCKYWith (grsCKYEnd r s) (grsBasis r s 0) := by
  have hr0 : r ≠ 0 := hr.ne'; have hs0 : s ≠ 0 := hs.ne'
  have hz_orth : ∀ w : grsLie r s, w ∈ (LieAlgebra.center ℝ (grsLie r s)).toSubmoduleᗮ →
      ⟪w, grsBasis r s 0⟫ = 0 → w.toLie.toFun 1 = 0 ∧ w.toLie.toFun 2 = 0 ∧ w.toLie.toFun 0 = 0 :=
    fun w hw hw0 ↦ ⟨((grsLie_mem_center_orthogonal_iff hr hs w).mp hw).1,
      ((grsLie_mem_center_orthogonal_iff hr hs w).mp hw).2,
      by rwa [real_inner_comm, grsLie_inner_basis] at hw0⟩
  refine isCKYWith_of_center_equations (isSkewSymmetric_grsCKYEnd r s)
    ((grsLie_mem_center_orthogonal_iff hr hs _).mpr (by simp))
    (by
      apply (grsBasis r s).repr.injective; ext k; simp only [OrthonormalBasis.repr_apply_apply,
        grsLie_inner_basis, grsCKYEnd_toLie_toFun, grsBasis_toLie, map_zero, PiLp.zero_apply]
      fin_cases k <;> simp)
    ?h21 ?hxyz1 ?hxyz2 ?h031 ?h032 ?hxixix ?hky
  · intro z₁ hz₁ z₂ hz₂ x hx
    obtain ⟨hz10, hz13, hz14⟩ := (grsLie_mem_center_iff hr hs z₁).mp hz₁
    obtain ⟨hz20, hz23, hz24⟩ := (grsLie_mem_center_iff hr hs z₂).mp hz₂
    obtain ⟨hx1, hx2⟩ := (grsLie_mem_center_orthogonal_iff hr hs x).mp hx
    simp only [grsLie_inner_eq, grsLie_bracket_toLie, GrsRaw.bracket_toFun, grsCKYEnd_toLie_toFun,
      grsBasis_toLie, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, grsA4,
      hz10, hz13, hz14, hz20, hz23, hz24, hx1, hx2, Pi.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
    field_simp [hr0]; ring
  · intro z hz x hx y hy
    obtain ⟨hz0, hz3, hz4⟩ := (grsLie_mem_center_iff hr hs z).mp hz
    obtain ⟨hx1, hx2⟩ := (grsLie_mem_center_orthogonal_iff hr hs x).mp hx
    obtain ⟨hy1, hy2⟩ := (grsLie_mem_center_orthogonal_iff hr hs y).mp hy
    simp only [grsLie_inner_eq, grsLie_bracket_toLie, GrsRaw.bracket_toFun, grsCKYEnd_toLie_toFun,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, grsA4, hz0, hz3, hz4,
      hx1, hx2, hy1, hy2]; field_simp [hr0, hs0]; ring
  · intro z hz x hx y hy
    obtain ⟨hz0, hz3, hz4⟩ := (grsLie_mem_center_iff hr hs z).mp hz
    obtain ⟨hx1, hx2⟩ := (grsLie_mem_center_orthogonal_iff hr hs x).mp hx
    obtain ⟨hy1, hy2⟩ := (grsLie_mem_center_orthogonal_iff hr hs y).mp hy
    simp only [grsLie_inner_eq, grsLie_bracket_toLie, GrsRaw.bracket_toFun, grsCKYEnd_toLie_toFun,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, grsA4, hz0, hz3, hz4,
      hx1, hx2, hy1, hy2]; field_simp [hr0, hs0]; ring
  · intro x hx y hy hx0 hy0
    obtain ⟨hx1, hx2, hx0'⟩ := hz_orth x hx hx0
    obtain ⟨hy1, hy2, hy0'⟩ := hz_orth y hy hy0
    simp only [grsLie_inner_eq, grsLie_bracket_toLie, GrsRaw.bracket_toFun, grsCKYEnd_toLie_toFun,
      grsBasis_toLie, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, grsA4,
      hx0', hx1, hx2, hy0', hy1, hy2, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num; field_simp [hr0, hs0]; ring
  · intro x hx y hy hx0 hy0
    obtain ⟨hx1, hx2, hx0'⟩ := hz_orth x hx hx0
    obtain ⟨hy1, hy2, hy0'⟩ := hz_orth y hy hy0
    simp only [grsLie_inner_eq, grsLie_bracket_toLie, GrsRaw.bracket_toFun, grsCKYEnd_toLie_toFun,
      grsBasis_toLie, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, grsA4,
      hx0', hx1, hx2, hy0', hy1, hy2, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num; field_simp [hr0, hs0]; ring
  · intro x hx hx0
    obtain ⟨hx1, hx2, _⟩ := hz_orth x hx hx0
    simp only [grsLie_inner_eq, grsLie_bracket_toLie, GrsRaw.bracket_toFun, grsCKYEnd_toLie_toFun,
      grsBasis_toLie, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hx1, hx2, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num
  · intro x hx y hy z hz hx0 hy0 hz0
    obtain ⟨hx1, hx2, hx0'⟩ := hz_orth x hx hx0
    obtain ⟨hy1, hy2, hy0'⟩ := hz_orth y hy hy0
    obtain ⟨hz1, hz2, hz0'⟩ := hz_orth z hz hz0
    have hlhs := two_mul_ckyLHS (isSkewSymmetric_grsCKYEnd r s) x y z
    have hrhs : 2 * (⟪covariantDerivEnd x (grsCKYEnd r s) y, z⟫ +
        ⟪covariantDerivEnd y (grsCKYEnd r s) x, z⟫) = 0 := by
      rw [hlhs]
      simp only [grsLie_inner_eq, grsLie_bracket_toLie, GrsRaw.bracket_toFun, grsCKYEnd_toLie_toFun,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, grsA4,
        hx0', hx1, hx2, hy0', hy1, hy2, hz0', hz1, hz2]; field_simp [hr0, hs0]; ring
    linarith

theorem grsCKYEnd_isStrictCKY {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsStrictCKY (grsCKYEnd r s) :=
  ⟨grsBasis r s 0, (grsBasis r s).orthonormal.ne_zero 0, grsCKYEnd_isCKYWith hr hs⟩

theorem grsCKYForm_mem_ckyFormSubmodule {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    grsCKYForm r s ∈ ckyFormSubmodule (grsLie r s) 1 := by
  have h2 : 2 ≤ Module.finrank ℝ (grsLie r s) := by rw [grsLie_finrank]; decide
  rw [grsCKYForm, ← isCKY_iff_mem_ckyFormSubmodule h2]
  exact ⟨grsBasis r s 0, grsCKYEnd_isCKYWith hr hs⟩

end GrsModel

/-! ### 4. Section 5.1: Structure Reduction and Unimodularity (Lemma 5.2) -/

section CenterDimTwoReduction

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

private def mkOrthonormalBasisFin5 (h5 : Module.finrank ℝ L = 5) {v : Fin 5 → L}
    (hon : Orthonormal ℝ v) : OrthonormalBasis (Fin 5) ℝ L :=
  OrthonormalBasis.mk hon
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, h5])).ge

@[simp]
private theorem mkOrthonormalBasisFin5_apply (h5 : Module.finrank ℝ L = 5) {v : Fin 5 → L}
    (hon : Orthonormal ℝ v) (i : Fin 5) : mkOrthonormalBasisFin5 h5 hon i = v i := by
  rw [mkOrthonormalBasisFin5, OrthonormalBasis.coe_mk]

/-- Build an isometric Lie equivalence `L ≃ₗᵢ[ℝ] grsLie r s` from an orthonormal basis of `L`
satisfying the super-reduced brackets `\eqref{super-reduced-Lie_brackets}`. -/
def isIsometricLieEquivGrsOfBasis {r s : ℝ} (e : OrthonormalBasis (Fin 5) ℝ L) :
    L ≃ₗᵢ[ℝ] grsLie r s :=
  e.repr.trans (grsBasis r s).repr.symm

omit [FiniteDimensional ℝ L] in
@[simp]
theorem isIsometricLieEquivGrsOfBasis_apply {r s : ℝ} (e : OrthonormalBasis (Fin 5) ℝ L)
    (i : Fin 5) : isIsometricLieEquivGrsOfBasis (r := r) (s := s) e (e i) = grsBasis r s i := by
  simp [isIsometricLieEquivGrsOfBasis]

omit [FiniteDimensional ℝ L] in
theorem isIsometricLieEquiv_grsOfBasis {r s : ℝ} (e : OrthonormalBasis (Fin 5) ℝ L)
    (hz1 : e 1 ∈ LieAlgebra.center ℝ L) (hz2 : e 2 ∈ LieAlgebra.center ℝ L)
    (h03 : ⁅e 0, e 3⁆ = r • e 1 + grsA4 r s • e 4)
    (h04 : ⁅e 0, e 4⁆ = r • e 2 - grsA4 r s • e 3)
    (h34 : ⁅e 3, e 4⁆ = s • e 0) :
    IsIsometricLieEquiv (isIsometricLieEquivGrsOfBasis (r := r) (s := s) e) := by
  let φ := isIsometricLieEquivGrsOfBasis (r := r) (s := s) e
  have hbas : ∀ i j : Fin 5, φ ⁅e i, e j⁆ = ⁅φ (e i), φ (e j)⁆ := by
    have h1 : ∀ j, ⁅e 1, e j⁆ = 0 := fun j ↦ lie_left_eq_zero_of_mem_center hz1 _
    have h2 : ∀ j, ⁅e 2, e j⁆ = 0 := fun j ↦ lie_left_eq_zero_of_mem_center hz2 _
    have h1r : ∀ i, ⁅e i, e 1⁆ = 0 := fun i ↦ lie_right_eq_zero_of_mem_center hz1 _
    have h2r : ∀ i, ⁅e i, e 2⁆ = 0 := fun i ↦ lie_right_eq_zero_of_mem_center hz2 _
    have hgb1 : ∀ j, ⁅grsBasis r s 1, grsBasis r s j⁆ = 0 := fun j ↦ by
      apply (grsBasis r s).repr.injective; ext k
      simp only [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, grsLie_bracket_toLie,
        GrsRaw.bracket_toFun, grsBasis_toLie, map_zero, PiLp.zero_apply]
      fin_cases j <;> fin_cases k <;> simp
    have hgb2 : ∀ j, ⁅grsBasis r s 2, grsBasis r s j⁆ = 0 := fun j ↦ by
      apply (grsBasis r s).repr.injective; ext k
      simp only [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, grsLie_bracket_toLie,
        GrsRaw.bracket_toFun, grsBasis_toLie, map_zero, PiLp.zero_apply]
      fin_cases j <;> fin_cases k <;> simp
    have hgb1r : ∀ i, ⁅grsBasis r s i, grsBasis r s 1⁆ = 0 := fun i ↦ by
      rw [← lie_skew, hgb1 i, neg_zero]
    have hgb2r : ∀ i, ⁅grsBasis r s i, grsBasis r s 2⁆ = 0 := fun i ↦ by
      rw [← lie_skew, hgb2 i, neg_zero]
    have hφe : ∀ k, φ (e k) = grsBasis r s k := isIsometricLieEquivGrsOfBasis_apply e
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, lie_self, map_zero, h1, h2, h1r, h2r,
        hφe, hgb1, hgb2, hgb1r, hgb2r]
    · rw [h03, map_add, map_smul, map_smul, hφe, hφe, grsBasis_lie_0_3]
    · rw [h04, map_sub, map_smul, map_smul, hφe, hφe, grsBasis_lie_0_4]
    · rw [← lie_skew (e 3) (e 0), h03, map_neg, map_add, map_smul, map_smul, hφe, hφe,
        ← lie_skew (grsBasis r s 3), grsBasis_lie_0_3]
    · rw [h34, map_smul, hφe, grsBasis_lie_3_4]
    · rw [← lie_skew (e 4) (e 0), h04, map_neg, map_sub, map_smul, map_smul, hφe, hφe,
        ← lie_skew (grsBasis r s 4), grsBasis_lie_0_4]
    · rw [← lie_skew (e 4) (e 3), h34, map_neg, map_smul, hφe,
        ← lie_skew (grsBasis r s 4), grsBasis_lie_3_4]
  intro u v; have hu : u = ∑ i, ⟪e i, u⟫ • e i := (e.sum_repr' u).symm
  have hv : v = ∑ j, ⟪e j, v⟫ • e j := (e.sum_repr' v).symm
  conv_lhs => rw [hu, hv]
  conv_rhs => rw [hu, hv]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hbas j i]

private theorem exists_adapted_basis (h5 : Module.finrank ℝ L = 5)
    (h2 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 2) {ξ : L}
    (hξz : ξ ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ) (hξ1 : ‖ξ‖ = 1) :
    ∃ e : OrthonormalBasis (Fin 5) ℝ L, e 0 = ξ ∧ e 1 ∈ LieAlgebra.center ℝ L ∧
      e 2 ∈ LieAlgebra.center ℝ L := by
  let Z := (LieAlgebra.center ℝ L).toSubmodule
  have hZ : Module.finrank ℝ Z = 2 := h2; have hξne : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ1
  have hdisj : Z ⊓ (ℝ ∙ ξ) = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvZ, hvξ⟩; obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hvξ
    have h0 : ⟪t • ξ, ξ⟫ = 0 := hξz (t • ξ) hvZ
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hξ1, one_pow, mul_one] at h0; simp [h0]
  have hsup : Module.finrank ℝ (Z ⊔ ℝ ∙ ξ : Submodule ℝ L) = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Z (ℝ ∙ ξ)
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hξne] at h; omega
  have hW : Module.finrank ℝ (Z ⊔ ℝ ∙ ξ : Submodule ℝ L)ᗮ = 2 := by
    have := Submodule.finrank_add_finrank_orthogonal (Z ⊔ ℝ ∙ ξ : Submodule ℝ L); omega
  let bz := stdOrthonormalBasis ℝ Z; let bw := stdOrthonormalBasis ℝ (Z ⊔ ℝ ∙ ξ : Submodule ℝ L)ᗮ
  let z₁ : L := (bz ⟨0, by omega⟩ : L); let z₂ : L := (bz ⟨1, by omega⟩ : L)
  let x : L := (bw ⟨0, by omega⟩ : L); let y : L := (bw ⟨1, by omega⟩ : L)
  have hz1 : z₁ ∈ LieAlgebra.center ℝ L := (bz ⟨0, by omega⟩).2
  have hz2 : z₂ ∈ LieAlgebra.center ℝ L := (bz ⟨1, by omega⟩).2
  have hx : x ∈ (Z ⊔ ℝ ∙ ξ : Submodule ℝ L)ᗮ := (bw ⟨0, by omega⟩).2
  have hy : y ∈ (Z ⊔ ℝ ∙ ξ : Submodule ℝ L)ᗮ := (bw ⟨1, by omega⟩).2
  have hnorm_sub : ∀ {S : Submodule ℝ L} (b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S)
      (k : Fin (Module.finrank ℝ S)), ⟪(b k : L), (b k : L)⟫ = 1 := fun b k ↦ by
    rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, b.orthonormal.1 k, one_pow]
  have hon : Orthonormal ℝ ![ξ, z₁, z₂, x, y] := by
    rw [orthonormal_iff_ite]; intro i j
    have hξx := hx ξ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ξ))
    have hξy := hy ξ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ξ))
    have hxz1 := hx z₁ (Submodule.mem_sup_left hz1); have hxz2 := hx z₂ (Submodule.mem_sup_left hz2)
    have hyz1 := hy z₁ (Submodule.mem_sup_left hz1); have hyz2 := hy z₂ (Submodule.mem_sup_left hz2)
    have hzb : ⟪z₁, z₂⟫ = 0 := bz.orthonormal.2 (Fin.ne_of_val_ne (by simp))
    have hwb : ⟪x, y⟫ = 0 := bw.orthonormal.2 (Fin.ne_of_val_ne (by simp))
    have hξξ : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ1, one_pow]
    have hz11 : ⟪z₁, z₁⟫ = 1 := hnorm_sub bz _; have hz22 : ⟪z₂, z₂⟫ = 1 := hnorm_sub bz _
    have hx11 : ⟪x, x⟫ = 1 := hnorm_sub bw _; have hy22 : ⟪y, y⟫ = 1 := hnorm_sub bw _
    have hz1ξ : ⟪z₁, ξ⟫ = 0 := hξz z₁ hz1; have hz2ξ : ⟪z₂, ξ⟫ = 0 := hξz z₂ hz2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.isValue,
      Fin.reduceEq] <;>
      first | exact hξξ | exact hz11 | exact hz22 | exact hx11 | exact hy22 |
        exact hz1ξ | exact hz2ξ | exact hξx | exact hξy | exact hzb | exact hwb |
        exact hxz1 | exact hxz2 | exact hyz1 | exact hyz2 | (rw [real_inner_comm]; assumption)
  exact ⟨mkOrthonormalBasisFin5 h5 hon, by simp, by simpa using hz1, by simpa using hz2⟩

private theorem ckyTwoForm_eq_of_entries {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ)
    (eb : OrthonormalBasis (Fin 5) ℝ L) (r s : ℝ) (heb0 : eb 0 = ξ)
    (h12 : ⟪T (eb 1), eb 2⟫ = 2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s))
    (h13 : ⟪T (eb 1), eb 3⟫ = 2 / r) (h14 : ⟪T (eb 1), eb 4⟫ = 0)
    (h23 : ⟪T (eb 2), eb 3⟫ = 0) (h24 : ⟪T (eb 2), eb 4⟫ = 2 / r)
    (h34 : ⟪T (eb 3), eb 4⟫ = 4 / s) :
    twoFormOfEnd T h.1 =
      (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) • wedgeLeftForm (eb 1) (dualOneForm (eb 2)) +
      (2 / r) • (wedgeLeftForm (eb 1) (dualOneForm (eb 3)) +
        wedgeLeftForm (eb 2) (dualOneForm (eb 4))) +
      (4 / s) • wedgeLeftForm (eb 3) (dualOneForm (eb 4)) := by
  ext v; have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]; set u := v 0; set w := v 1
  have hu : u = ∑ i, ⟪eb i, u⟫ • eb i := (eb.sum_repr' u).symm
  have hw : w = ∑ j, ⟪eb j, w⟫ • eb j := (eb.sum_repr' w).symm
  simp only [twoFormOfEnd_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeLeftForm_one_apply, dualOneForm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  conv_lhs => rw [hu, hw, map_sum, sum_inner]
  simp_rw [map_smul, real_inner_smul_left, inner_sum, real_inner_smul_right, Fin.sum_univ_five]
  have h0j : ∀ j, ⟪T (eb 0), eb j⟫ = 0 := fun j ↦ by rw [heb0, h.apply_eq_zero, inner_zero_left]
  have hi0 : ∀ i, ⟪T (eb i), eb 0⟫ = 0 := fun i ↦ by
    rw [h.1, heb0, h.apply_eq_zero, inner_zero_right, neg_zero]
  have hii : ∀ i, ⟪T (eb i), eb i⟫ = 0 := fun i ↦ h.1.inner_self _
  have hskew_eb : ∀ i j, ⟪T (eb i), eb j⟫ = -⟪T (eb j), eb i⟫ := fun i j ↦ by
    rw [h.1, real_inner_comm]
  rw [h0j, h0j, h0j, h0j, h0j, hi0, hi0, hi0, hi0, hii, hii, hii, hii,
    hskew_eb 2 1, hskew_eb 3 1, hskew_eb 4 1, hskew_eb 3 2, hskew_eb 4 2, hskew_eb 4 3,
    h12, h13, h14, h23, h24, h34]; ring

private theorem exists_rotated_basis (h5 : Module.finrank ℝ L = 5)
    (h2 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 2) {T : L →ₗ[ℝ] L} {ξ : L}
    (h : IsCKYWith T ξ) (hξ1 : ‖ξ‖ = 1) :
    ∃ (r : ℝ) (e1 : OrthonormalBasis (Fin 5) ℝ L),
      0 < r ∧ e1 0 = ξ ∧ e1 1 ∈ LieAlgebra.center ℝ L ∧ e1 2 ∈ LieAlgebra.center ℝ L ∧
      ⟪⁅ξ, e1 3⁆, e1 1⟫ = r ∧ ⟪⁅ξ, e1 3⁆, e1 2⟫ = 0 := by
  have hdim2 : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L) := by omega
  have hξz : ξ ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ := h.mem_center_orthogonal hdim2
  obtain ⟨e₀, he0, hz1', hz2'⟩ := exists_adapted_basis h5 h2 hξz hξ1
  have hT_exp : ∀ u : L, T u = ⟪e₀ 1, T u⟫ • e₀ 1 + ⟪e₀ 2, T u⟫ • e₀ 2 +
      ⟪e₀ 3, T u⟫ • e₀ 3 + ⟪e₀ 4, T u⟫ • e₀ 4 := fun u ↦ by
    have hr := (e₀.sum_repr' (T u)).symm; rw [Fin.sum_univ_five, he0] at hr
    have h0 : ⟪ξ, T u⟫ = 0 := by
      rw [real_inner_comm, h.1, h.apply_eq_zero, inner_zero_right, neg_zero]
    rw [h0, zero_smul, zero_add] at hr; simpa [add_assoc] using hr
  have hl_e0 : ∀ u : L, ⁅ξ, T u⁆ = ⟪e₀ 3, T u⟫ • ⁅ξ, e₀ 3⁆ + ⟪e₀ 4, T u⟫ • ⁅ξ, e₀ 4⁆ := by
    intro u; conv_lhs => rw [hT_exp u]
    simp only [lie_add, lie_smul, lie_right_eq_zero_of_mem_center hz1',
      lie_right_eq_zero_of_mem_center hz2', smul_zero, zero_add]
  have hr0_pos : 0 < ⟪⁅ξ, e₀ 3⁆, e₀ 1⟫ ^ 2 + ⟪⁅ξ, e₀ 3⁆, e₀ 2⟫ ^ 2 := by
    by_contra hle; have ha1 : ⟪⁅ξ, e₀ 3⁆, e₀ 1⟫ = 0 := by nlinarith
    have ha2 : ⟪⁅ξ, e₀ 3⁆, e₀ 2⟫ = 0 := by nlinarith
    have h11 := (h.center_eq_lema21_1 hdim2 hz1' hz1' ξ).1
    have h12 := (h.center_eq_lema21_1 hdim2 hz1' hz2' ξ).1
    have h21 := (h.center_eq_lema21_1 hdim2 hz2' hz1' ξ).1
    have h22 := (h.center_eq_lema21_1 hdim2 hz2' hz2' ξ).1
    rw [hl_e0, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha1,
      real_inner_self_eq_norm_sq, e₀.orthonormal.1 1, real_inner_self_eq_norm_sq, hξ1] at h11
    rw [hl_e0, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha2,
      e₀.orthonormal.2 (by decide : (1 : Fin 5) ≠ 2)] at h12
    rw [hl_e0, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha1,
      e₀.orthonormal.2 (by decide : (2 : Fin 5) ≠ 1)] at h21
    rw [hl_e0, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha2,
      real_inner_self_eq_norm_sq, e₀.orthonormal.1 2, real_inner_self_eq_norm_sq, hξ1] at h22
    nlinarith
  let r : ℝ := Real.sqrt (⟪⁅ξ, e₀ 3⁆, e₀ 1⟫ ^ 2 + ⟪⁅ξ, e₀ 3⁆, e₀ 2⟫ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr0_pos
  have hr_sq : r ^ 2 = ⟪⁅ξ, e₀ 3⁆, e₀ 1⟫ ^ 2 + ⟪⁅ξ, e₀ 3⁆, e₀ 2⟫ ^ 2 := Real.sq_sqrt hr0_pos.le
  let c₁ := ⟪⁅ξ, e₀ 3⁆, e₀ 1⟫ / r; let c₂ := ⟪⁅ξ, e₀ 3⁆, e₀ 2⟫ / r
  have hc_sq : c₁ ^ 2 + c₂ ^ 2 = 1 := by dsimp [c₁, c₂]; field_simp [hr_pos.ne']; linarith
  let z₁ : L := c₁ • e₀ 1 + c₂ • e₀ 2; let z₂ : L := -c₂ • e₀ 1 + c₁ • e₀ 2
  have hz1 : z₁ ∈ LieAlgebra.center ℝ L := (LieAlgebra.center ℝ L).add_mem
    ((LieAlgebra.center ℝ L).smul_mem c₁ hz1') ((LieAlgebra.center ℝ L).smul_mem c₂ hz2')
  have hz2 : z₂ ∈ LieAlgebra.center ℝ L := (LieAlgebra.center ℝ L).add_mem
    ((LieAlgebra.center ℝ L).smul_mem (-c₂) hz1') ((LieAlgebra.center ℝ L).smul_mem c₁ hz2')
  have hon1 : Orthonormal ℝ ![ξ, z₁, z₂, e₀ 3, e₀ 4] := by
    rw [orthonormal_iff_ite]; intro i j
    have hij := fun (a b : Fin 5) ↦ orthonormal_iff_ite.mp e₀.orthonormal a b
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.isValue,
      Fin.reduceEq, z₁, z₂, ← he0, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hij] <;> first | (ring; done) | linear_combination hc_sq
  obtain ⟨e1, he1⟩ : ∃ e1 : OrthonormalBasis (Fin 5) ℝ L,
      ∀ i, e1 i = (![ξ, z₁, z₂, e₀ 3, e₀ 4] : Fin 5 → L) i :=
    ⟨mkOrthonormalBasisFin5 h5 hon1, mkOrthonormalBasisFin5_apply h5 hon1⟩
  refine ⟨r, e1, hr_pos, he1 0, by rw [he1 1]; exact hz1, by rw [he1 2]; exact hz2, ?_, ?_⟩
  · rw [he1 3, he1 1]; change ⟪⁅ξ, e₀ 3⁆, z₁⟫ = r
    simp only [z₁, c₁, c₂, inner_add_right, real_inner_smul_right]
    field_simp [hr_pos.ne']; linarith
  · rw [he1 3, he1 2]; change ⟪⁅ξ, e₀ 3⁆, z₂⟫ = 0
    simp only [z₂, c₁, c₂, inner_add_right, real_inner_smul_right]; ring

private theorem solve_rotated_basis (h5 : Module.finrank ℝ L = 5)
    (h2 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 2) {T : L →ₗ[ℝ] L} {ξ : L}
    (h : IsCKYWith T ξ) (hξ1 : ‖ξ‖ = 1) {r : ℝ} {e1 : OrthonormalBasis (Fin 5) ℝ L}
    (hr_pos : 0 < r) (he1_0 : e1 0 = ξ) (hz1 : e1 1 ∈ LieAlgebra.center ℝ L)
    (hz2 : e1 2 ∈ LieAlgebra.center ℝ L) (ha1_eq : ⟪⁅ξ, e1 3⁆, e1 1⟫ = r)
    (ha2_eq : ⟪⁅ξ, e1 3⁆, e1 2⟫ = 0) :
    ∃ (c₅' ε : ℝ), c₅' ≠ 0 ∧ ε ^ 2 = 1 ∧
      ⁅ξ, e1 3⁆ = r • e1 1 + ((c₅' ^ 2 - r ^ 2) / c₅') • e1 4 ∧
      ⁅ξ, e1 4⁆ = r • (ε • e1 2) - ((c₅' ^ 2 - r ^ 2) / c₅') • e1 3 ∧
      ⁅e1 3, e1 4⁆ = c₅' • ξ ∧
      ⟪T (e1 1), e1 2⟫ = ε * (2 * (c₅' ^ 2 + 2 * r ^ 2) / (r ^ 2 * c₅')) ∧
      ⟪T (e1 1), e1 3⟫ = 2 / r ∧ ⟪T (e1 1), e1 4⟫ = 0 ∧
      ⟪T (e1 2), e1 3⟫ = 0 ∧ ⟪T (e1 2), e1 4⟫ = ε * (2 / r) ∧
      ⟪T (e1 3), e1 4⟫ = 4 / c₅' := by
  have hdim2 : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L) := by omega
  have hξne : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ1
  have hξz : ξ ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ := h.mem_center_orthogonal hdim2
  set z₁ := e1 1; set z₂ := e1 2; set x := e1 3; set y := e1 4
  have he1_1 : e1 1 = z₁ := rfl; have he1_2 : e1 2 = z₂ := rfl
  have he1_3 : e1 3 = x := rfl; have he1_4 : e1 4 = y := rfl
  have hT_exp : ∀ u : L, T u = ⟪z₁, T u⟫ • z₁ + ⟪z₂, T u⟫ • z₂ +
      ⟪x, T u⟫ • x + ⟪y, T u⟫ • y := fun u ↦ by
    have hr := (e1.sum_repr' (T u)).symm; rw [Fin.sum_univ_five, he1_0] at hr
    have h0 : ⟪ξ, T u⟫ = 0 := by
      rw [real_inner_comm, h.1, h.apply_eq_zero, inner_zero_right, neg_zero]
    rw [h0, zero_smul, zero_add] at hr; simpa [add_assoc] using hr
  have hZ_eq : (LieAlgebra.center ℝ L).toSubmodule = Submodule.span ℝ {z₁, z₂} := by
    have hle : Submodule.span ℝ {z₁, z₂} ≤ (LieAlgebra.center ℝ L).toSubmodule := by
      rw [Submodule.span_le]; rintro v (rfl | rfl) <;> assumption
    have hli : LinearIndependent ℝ ![z₁, z₂] := by
      have hcmp : (![z₁, z₂] : Fin 2 → L) = e1 ∘ ![1, 2] := by
        ext i; fin_cases i <;> simp [he1_1, he1_2]
      rw [hcmp]; exact (e1.orthonormal.comp (f := ![1, 2]) (by decide)).linearIndependent
    have hrange : Set.range ![z₁, z₂] = {z₁, z₂} := by
      ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> [exact Or.inl hk.symm; exact Or.inr hk.symm],
        by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]; exact h2.symm)).symm
  have hxP : x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ := fun z hz ↦ by
    change z ∈ (LieAlgebra.center ℝ L).toSubmodule at hz; rw [hZ_eq, Submodule.mem_span_pair] at hz
    obtain ⟨p, q, rfl⟩ := hz; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← he1_1, ← he1_2, ← he1_3, e1.orthonormal.2 (by decide), e1.orthonormal.2 (by decide)]; ring
  have hyP : y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ := fun z hz ↦ by
    change z ∈ (LieAlgebra.center ℝ L).toSubmodule at hz; rw [hZ_eq, Submodule.mem_span_pair] at hz
    obtain ⟨p, q, rfl⟩ := hz; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← he1_1, ← he1_2, ← he1_4, e1.orthonormal.2 (by decide), e1.orthonormal.2 (by decide)]; ring
  have horth_e1 : ∀ i j : Fin 5, ⟪e1 i, e1 j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp e1.orthonormal
  have hξx : ⟪x, ξ⟫ = 0 := by rw [← he1_3, ← he1_0]; exact e1.orthonormal.2 (by decide)
  have hξy : ⟪y, ξ⟫ = 0 := by rw [← he1_4, ← he1_0]; exact e1.orthonormal.2 (by decide)
  have hxy : ⟪x, y⟫ = 0 := by rw [← he1_3, ← he1_4]; exact e1.orthonormal.2 (by decide)
  have hz12 : ⟪z₁, z₂⟫ = 0 := by rw [← he1_1, ← he1_2]; exact e1.orthonormal.2 (by decide)
  have hxx : ⟪x, x⟫ = 1 := by rw [← he1_3, horth_e1 3 3]; simp
  have hyy : ⟪y, y⟫ = 1 := by rw [← he1_4, horth_e1 4 4]; simp
  have hzz1 : ⟪z₁, z₁⟫ = 1 := by rw [← he1_1, horth_e1 1 1]; simp
  have hzz2 : ⟪z₂, z₂⟫ = 1 := by rw [← he1_2, horth_e1 2 2]; simp
  have hξξ : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ1, one_pow]
  set a := ⟪T z₁, z₂⟫; set b := ⟪T z₁, x⟫; set c := ⟪T z₁, y⟫
  set d := ⟪T z₂, x⟫; set eT := ⟪T z₂, y⟫; set f := ⟪T x, y⟫
  set a₃ := ⟪⁅ξ, x⁆, x⟫; set a₄ := ⟪⁅ξ, x⁆, y⟫
  set b₁ := ⟪⁅ξ, y⁆, z₁⟫; set b₂ := ⟪⁅ξ, y⁆, z₂⟫; set b₃ := ⟪⁅ξ, y⁆, x⟫; set b₄ := ⟪⁅ξ, y⁆, y⟫
  set c₁' := ⟪⁅x, y⁆, z₁⟫; set c₂' := ⟪⁅x, y⁆, z₂⟫
  set c₃' := ⟪⁅x, y⁆, x⟫; set c₄' := ⟪⁅x, y⁆, y⟫; set c₅' := ⟪⁅x, y⁆, ξ⟫
  have hskew_inner : ∀ u v : L, ⟪u, T v⟫ = -⟪T u, v⟫ := fun u v ↦ by rw [h.1 u v, neg_neg]
  have hTz1 : T z₁ = a • z₂ + b • x + c • y := by
    have ht := hT_exp z₁
    rw [hskew_inner z₁ z₁, h.1.inner_self, neg_zero, zero_smul, zero_add,
      real_inner_comm (T z₁) z₂, real_inner_comm (T z₁) x, real_inner_comm (T z₁) y] at ht
    simpa [add_assoc] using ht
  have hTz2 : T z₂ = (-a) • z₁ + d • x + eT • y := by
    have ht := hT_exp z₂
    rw [hskew_inner z₁ z₂, hskew_inner z₂ z₂, h.1.inner_self, neg_zero, zero_smul, add_zero,
      real_inner_comm (T z₂) x, real_inner_comm (T z₂) y] at ht
    simpa [add_assoc] using ht
  have hTx : T x = (-b) • z₁ + (-d) • z₂ + f • y := by
    have ht := hT_exp x
    rw [hskew_inner z₁ x, hskew_inner z₂ x, hskew_inner x x, h.1.inner_self, neg_zero, zero_smul,
      add_zero, real_inner_comm (T x) y] at ht
    simpa [add_assoc] using ht
  have hTy : T y = (-c) • z₁ + (-eT) • z₂ + (-f) • x := by
    have ht := hT_exp y
    rw [hskew_inner z₁ y, hskew_inner z₂ y, hskew_inner x y, hskew_inner y y, h.1.inner_self,
      neg_zero, zero_smul, add_zero] at ht
    simpa [add_assoc] using ht
  have hξx_br : ⁅ξ, x⁆ = r • z₁ + a₃ • x + a₄ • y := by
    have hr := (e1.sum_repr' ⁅ξ, x⁆).symm
    have h0 : ⟪ξ, ⁅ξ, x⁆⟫ = 0 := by rw [real_inner_comm]; exact h.inner_lie_self_eq_zero hξne x
    rw [Fin.sum_univ_five, he1_0, he1_1, he1_2, he1_3, he1_4, h0, real_inner_comm ⁅ξ, x⁆ z₁,
      ha1_eq, real_inner_comm ⁅ξ, x⁆ z₂, ha2_eq, real_inner_comm ⁅ξ, x⁆ x,
      real_inner_comm ⁅ξ, x⁆ y] at hr; simpa [add_assoc] using hr
  have hξy_br : ⁅ξ, y⁆ = b₁ • z₁ + b₂ • z₂ + b₃ • x + b₄ • y := by
    have hr := (e1.sum_repr' ⁅ξ, y⁆).symm
    have h0 : ⟪ξ, ⁅ξ, y⁆⟫ = 0 := by rw [real_inner_comm]; exact h.inner_lie_self_eq_zero hξne y
    rw [Fin.sum_univ_five, he1_0, he1_1, he1_2, he1_3, he1_4, h0, real_inner_comm ⁅ξ, y⁆ z₁,
      real_inner_comm ⁅ξ, y⁆ z₂, real_inner_comm ⁅ξ, y⁆ x, real_inner_comm ⁅ξ, y⁆ y] at hr
    simpa [add_assoc] using hr
  have hxy_br : ⁅x, y⁆ = c₅' • ξ + c₁' • z₁ + c₂' • z₂ + c₃' • x + c₄' • y := by
    have hr := (e1.sum_repr' ⁅x, y⁆).symm
    rw [Fin.sum_univ_five, he1_0, he1_1, he1_2, he1_3, he1_4, real_inner_comm ⁅x, y⁆ ξ,
      real_inner_comm ⁅x, y⁆ z₁, real_inner_comm ⁅x, y⁆ z₂, real_inner_comm ⁅x, y⁆ x,
      real_inner_comm ⁅x, y⁆ y] at hr; simpa [add_assoc] using hr
  have hAQ11 := (h.center_eq_lema21_1 hdim2 hz1 hz1 ξ).1
  have hAQ12 := (h.center_eq_lema21_1 hdim2 hz1 hz2 ξ).1
  have hAQ21 := (h.center_eq_lema21_1 hdim2 hz2 hz1 ξ).1
  have hAQ22 := (h.center_eq_lema21_1 hdim2 hz2 hz2 ξ).1
  rw [hTz1, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_right_eq_zero_of_mem_center hz2,
    smul_zero, zero_add, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha1_eq,
    hzz1, hξξ] at hAQ11
  rw [hTz1, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_right_eq_zero_of_mem_center hz2,
    smul_zero, zero_add, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha2_eq,
    hz12] at hAQ12
  rw [hTz2, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_right_eq_zero_of_mem_center hz1,
    smul_zero, zero_add, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha1_eq,
    real_inner_comm z₁ z₂, hz12] at hAQ21
  rw [hTz2, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_right_eq_zero_of_mem_center hz1,
    smul_zero, zero_add, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha2_eq,
    hzz2, hξξ] at hAQ22
  change b * r + c * b₁ = 2 * 1 * 1 at hAQ11; change b * 0 + c * b₂ = 2 * 0 * ⟪ξ, ξ⟫ at hAQ12
  change d * r + eT * b₁ = 2 * 0 * ⟪ξ, ξ⟫ at hAQ21; change d * 0 + eT * b₂ = 2 * 1 * 1 at hAQ22
  have heT_ne : eT ≠ 0 := fun h0 ↦ by rw [h0] at hAQ22; linarith
  have hb2_ne : b₂ ≠ 0 := fun h0 ↦ by rw [h0] at hAQ22; linarith
  have hc0 : c = 0 := (mul_eq_zero.mp (by linarith : c * b₂ = 0)).resolve_right hb2_ne
  have hbr : b * r = 2 := by rw [hc0] at hAQ11; linarith
  have heTb2 : eT * b₂ = 2 := by linarith
  have hb_ne : b ≠ 0 := fun h0 ↦ by rw [h0] at hbr; linarith
  have hc1_eq : c₁' = 0 := by
    have h1 := (h.center_eq_lema21_1 hdim2 hz2 hz1 x).1
    rw [hTz2, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_right_eq_zero_of_mem_center hz1,
      lie_self, smul_zero, smul_zero, zero_add, zero_add, real_inner_smul_left,
      real_inner_comm x ξ, hξx] at h1
    exact (mul_eq_zero.mp (by linarith : eT * c₁' = 0)).resolve_left heT_ne
  have hc2_eq : c₂' = 0 := by
    have h1 := (h.center_eq_lema21_1 hdim2 hz2 hz2 x).1
    rw [hTz2, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_right_eq_zero_of_mem_center hz1,
      lie_self, smul_zero, smul_zero, zero_add, zero_add, real_inner_smul_left,
      real_inner_comm x ξ, hξx] at h1
    exact (mul_eq_zero.mp (by linarith : eT * c₂' = 0)).resolve_left heT_ne
  have hTz1_x : ⁅T z₁, x⁆ = 0 := by
    rw [hTz1, hc0, zero_smul, add_zero, add_lie, smul_lie, smul_lie,
      lie_left_eq_zero_of_mem_center hz2, lie_self, smul_zero, smul_zero, add_zero]
  have hTz1_y : ⁅T z₁, y⁆ = b • ⁅x, y⁆ := by
    rw [hTz1, hc0, zero_smul, add_zero, add_lie, smul_lie, smul_lie,
      lie_left_eq_zero_of_mem_center hz2, smul_zero, zero_add]
  have hTz2_x : ⁅T z₂, x⁆ = (-eT) • ⁅x, y⁆ := by
    rw [hTz2, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
      lie_left_eq_zero_of_mem_center hz1, lie_self, smul_zero, smul_zero, zero_add, zero_add,
      ← lie_skew y x, smul_neg, neg_smul]
  have hTz2_y : ⁅T z₂, y⁆ = d • ⁅x, y⁆ := by
    rw [hTz2, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
      lie_left_eq_zero_of_mem_center hz1, lie_self, smul_zero, smul_zero, zero_add, add_zero]
  have hTx_y : ⁅T x, y⁆ = 0 := by
    rw [hTx, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
      lie_left_eq_zero_of_mem_center hz1, lie_left_eq_zero_of_mem_center hz2, lie_self,
      smul_zero, smul_zero, smul_zero, add_zero, add_zero]
  have hTy_x : ⁅T y, x⁆ = 0 := by
    rw [hTy, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
      lie_left_eq_zero_of_mem_center hz1, lie_left_eq_zero_of_mem_center hz2, lie_self,
      smul_zero, smul_zero, smul_zero, add_zero, add_zero]
  have hc3_eq : c₃' = 0 := by
    have h1 := h.center_eq_xyz2 hdim2 hz1 hxP hyP
    rw [hTz1_x, hTz1_y, hTx_y, hTy_x, inner_zero_left, real_inner_smul_left, ← lie_skew y x,
      inner_neg_left, hTz1, hc0, zero_smul, add_zero, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_zero_left] at h1
    change -0 - b * c₃' + -(a * c₂' + b * c₃') + 2 * 0 - 0 = 0 at h1
    rw [hc2_eq] at h1
    exact (mul_eq_zero.mp (by linarith : b * c₃' = 0)).resolve_left hb_ne
  have hc4_eq : c₄' = 0 := by
    have h1 := h.center_eq_xyz2 hdim2 hz2 hyP hxP
    rw [hTz2_x, hTz2_y, hTx_y, hTy_x, inner_zero_left, real_inner_smul_left, real_inner_smul_left,
      hTz2, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right] at h1
    change -(d * c₃') - -eT * c₄' + (-a * c₁' + d * c₃' + eT * c₄') + 2 * 0 - 0 = 0 at h1
    rw [hc1_eq, hc3_eq] at h1
    exact (mul_eq_zero.mp (by linarith : eT * c₄' = 0)).resolve_left heT_ne
  have hxy_simp : ⁅x, y⁆ = c₅' • ξ := by rw [hxy_br, hc1_eq, hc2_eq, hc3_eq, hc4_eq]; simp
  have hc5_ne : c₅' ≠ 0 := by
    intro hc50
    obtain ⟨w, hw, hwne⟩ := h.exists_mem_commutator_inner_ne_zero hξne (by omega)
    replace hw : w ∈ Submodule.span ℝ {⁅u, v⁆ | (u : L) (v : L)} := by
      rwa [← LieAlgebra.coe_derivedSeries_one_eq]
    suffices h0 : ∀ v ∈ Submodule.span ℝ {⁅u, v⁆ | (u : L) (v : L)}, ⟪ξ, v⟫ = 0 from hwne (h0 w hw)
    intro v hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨p, q, rfl⟩ := hu
      rw [(e1.sum_repr' p).symm, (e1.sum_repr' q).symm, sum_lie, inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [lie_sum, inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_lie, lie_smul, real_inner_smul_right, real_inner_smul_right]
      suffices ⟪ξ, ⁅e1 i, e1 j⁆⟫ = 0 by rw [this, mul_zero, mul_zero]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, he1_0, he1_1, he1_2, he1_3, he1_4,
          lie_self, lie_left_eq_zero_of_mem_center hz1, lie_left_eq_zero_of_mem_center hz2,
          lie_right_eq_zero_of_mem_center hz1, lie_right_eq_zero_of_mem_center hz2,
          inner_zero_right, hxy_simp, hc50, zero_smul]
      · rw [real_inner_comm]; exact h.inner_lie_self_eq_zero hξne x
      · rw [real_inner_comm]; exact h.inner_lie_self_eq_zero hξne y
      · rw [← lie_skew x ξ, inner_neg_right, real_inner_comm, h.inner_lie_self_eq_zero hξne x,
          neg_zero]
      · rw [← lie_skew y ξ, inner_neg_right, real_inner_comm, h.inner_lie_self_eq_zero hξne y,
          neg_zero]
      · rw [← lie_skew y x, hxy_simp, hc50, zero_smul, neg_zero, inner_zero_right]
    | zero => exact inner_zero_right _
    | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul t _ _ h1 => rw [real_inner_smul_right, h1, mul_zero]
  have hTx_x : ⁅T x, x⁆ = (-f * c₅') • ξ := by
    rw [hTx, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
      lie_left_eq_zero_of_mem_center hz1, lie_left_eq_zero_of_mem_center hz2, ← lie_skew y x,
      hxy_simp, smul_zero, smul_zero, zero_add, zero_add, smul_neg, smul_smul, ← neg_smul, neg_mul]
  have hTy_y : ⁅T y, y⁆ = (-f * c₅') • ξ := by
    rw [hTy, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
      lie_left_eq_zero_of_mem_center hz1, lie_left_eq_zero_of_mem_center hz2, hxy_simp,
      smul_zero, smul_zero, zero_add, zero_add, smul_smul]
  have hξ_Tx : ⁅ξ, T x⁆ = f • ⁅ξ, y⁆ := by
    rw [hTx, lie_add, lie_add, lie_smul, lie_smul, lie_smul,
      lie_right_eq_zero_of_mem_center hz1, lie_right_eq_zero_of_mem_center hz2,
      smul_zero, smul_zero, zero_add, zero_add]
  have hξ_Ty : ⁅ξ, T y⁆ = (-f) • ⁅ξ, x⁆ := by
    rw [hTy, lie_add, lie_add, lie_smul, lie_smul, lie_smul,
      lie_right_eq_zero_of_mem_center hz1, lie_right_eq_zero_of_mem_center hz2,
      smul_zero, smul_zero, zero_add, zero_add]
  have hTx_ξ : ⁅T x, ξ⁆ = (-f) • ⁅ξ, y⁆ := by rw [← lie_skew (T x) ξ, hξ_Tx, neg_smul]
  have hTy_ξ : ⁅T y, ξ⁆ = f • ⁅ξ, x⁆ := by rw [← lie_skew (T y) ξ, hξ_Ty, neg_smul, neg_neg]
  have h031_xx := h.center_eq_031_unit hξ1 hξx hξx
  have h031_yy := h.center_eq_031_unit hξ1 hξy hξy
  have h031_xy := h.center_eq_031_unit hξ1 hξx hξy
  have h031_yx := h.center_eq_031_unit hξ1 hξy hξx
  rw [hξ_Tx, hTx_x, hTx_ξ, ← lie_skew x ξ, inner_neg_left, hTx, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, ha1_eq, ha2_eq,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hξξ, hxx] at h031_xx
  rw [hξ_Ty, hTy_y, hTy_ξ, ← lie_skew y ξ, inner_neg_left, hTy, hc0, inner_add_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hξξ, hyy] at h031_yy
  rw [hξ_Tx, hTx_y, hTy_ξ, hTy_x, ← lie_skew y ξ, inner_neg_left, hTx, inner_add_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, inner_zero_left, hxy] at h031_xy
  rw [hξ_Ty, hTy_x, hTx_ξ, hTx_y, ← lie_skew x ξ, inner_neg_left, hTy, hc0, inner_add_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    ha1_eq, ha2_eq, real_inner_smul_left, real_inner_smul_left, inner_zero_left,
    real_inner_comm x y, hxy] at h031_yx
  change f * b₃ - -f * c₅' * 1 + -(-b * r + -d * 0 + f * a₄) + 2 * (-f * b₃) +
    2 * (-f * c₅' * 1) = -2 * 1 at h031_xx
  change -f * a₄ - -f * c₅' * 1 + -(-0 * b₁ + -eT * b₂ + -f * b₃) + 2 * (f * a₄) +
    2 * (-f * c₅' * 1) = -2 * 1 at h031_yy
  change f * b₄ - 0 + -(-b * b₁ + -d * b₂ + f * b₄) + 2 * (f * a₃) + 2 * 0 = -2 * 0 at h031_xy
  change -f * a₃ - 0 + -(-0 * r + -eT * 0 + -f * a₃) + 2 * (-f * b₄) + 2 * 0 = -2 * 0 at h031_yx
  have hfc5 : f * c₅' = 4 := by
    have hsum := congrArg₂ (· + ·) h031_xx h031_yy; linarith
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0] at hfc5; linarith
  have hb3_eq : b₃ = -a₄ := by
    have : f * (a₄ + b₃) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hf_ne]
  have hb4_eq : b₄ = 0 := (mul_eq_zero.mp (by linarith : f * b₄ = 0)).resolve_left hf_ne
  have hbbd : b * b₁ + d * b₂ = 0 := by
    have h0 : r * eT * (b * b₁ + d * b₂) =
        (b * r - 2) * (eT * b₁) + d * r * (eT * b₂ - 2) + 2 * (d * r + eT * b₁) := by ring
    have hAQ21' : d * r + eT * b₁ = 0 := by linarith
    rw [hbr, heTb2, hAQ21'] at h0
    have hprod : (r * eT) * (b * b₁ + d * b₂) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hr_pos.ne' heT_ne)
  have ha3_eq : a₃ = 0 := (mul_eq_zero.mp (by linarith : f * a₃ = 0)).resolve_left hf_ne
  have hTz1_ξ : ⁅T z₁, ξ⁆ = (-b) • ⁅ξ, x⁆ := by
    rw [hTz1, hc0, zero_smul, add_zero, add_lie, smul_lie, smul_lie,
      lie_left_eq_zero_of_mem_center hz2, smul_zero, zero_add, ← lie_skew x ξ, smul_neg, neg_smul]
  have hTz2_ξ : ⁅T z₂, ξ⁆ = (-d) • ⁅ξ, x⁆ + (-eT) • ⁅ξ, y⁆ := by
    rw [hTz2, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
      lie_left_eq_zero_of_mem_center hz1, smul_zero, zero_add, ← lie_skew x ξ, ← lie_skew y ξ,
      smul_neg, smul_neg, neg_smul, neg_smul]
  have hxyz1_x1 := h.center_eq_xyz1 hdim2 hz1 hξz hxP
  have hxyz1_y1 := h.center_eq_xyz1 hdim2 hz1 hξz hyP
  have hxyz1_x2 := h.center_eq_xyz1 hdim2 hz2 hξz hxP
  rw [h.apply_eq_zero, lie_zero, inner_zero_left, hξ_Tx, hTz1_ξ, hTz1_x, inner_zero_left,
    real_inner_smul_left, real_inner_smul_left] at hxyz1_x1
  change f * b₁ + 2 * (-b * a₃) + 2 * 0 + 0 = 0 at hxyz1_x1
  rw [ha3_eq] at hxyz1_x1
  have hb1_eq : b₁ = 0 := (mul_eq_zero.mp (by linarith : f * b₁ = 0)).resolve_left hf_ne
  have hd_eq : d = 0 :=
    (mul_eq_zero.mp (by rw [hb1_eq] at hAQ21; linarith : d * r = 0)).resolve_right hr_pos.ne'
  rw [h.apply_eq_zero, lie_zero, inner_zero_left, hξ_Ty, hTz1_ξ, hTz1_y, hxy_simp,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    ha1_eq] at hxyz1_y1
  change -f * r + 2 * (-b * a₄) + 2 * (b * (c₅' * ⟪ξ, ξ⟫)) + 0 = 0 at hxyz1_y1
  rw [hξξ, mul_one] at hxyz1_y1
  rw [hd_eq, neg_zero, zero_smul, zero_add] at hTz2_ξ
  rw [h.apply_eq_zero, lie_zero, inner_zero_left, hξ_Tx, hTz2_ξ, hTz2_x, hxy_simp,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    at hxyz1_x2
  change f * b₂ + 2 * (-eT * b₃) + 2 * (-eT * (c₅' * ⟪ξ, ξ⟫)) + 0 = 0 at hxyz1_x2
  rw [hb3_eq, hξξ, mul_one] at hxyz1_x2
  have ha4_eq : a₄ = (c₅' ^ 2 - r ^ 2) / c₅' := by
    have hmul : 4 * (c₅' ^ 2 - r ^ 2 - a₄ * c₅') =
        r * c₅' * (-f * r + 2 * (-b * a₄) + 2 * (b * c₅') + 0) +
        r ^ 2 * (f * c₅' - 4) + 2 * c₅' * (a₄ - c₅') * (b * r - 2) := by ring
    rw [hxyz1_y1, hfc5, hbr] at hmul
    have h0 : c₅' ^ 2 - r ^ 2 - a₄ * c₅' = 0 := by linarith
    field_simp [hc5_ne]; linarith
  have hb2_sq : b₂ ^ 2 = r ^ 2 := by
    have hmul : 4 * (b₂ ^ 2 - r ^ 2) =
        b₂ * c₅' * (f * b₂ + 2 * (-eT * -a₄) + 2 * (-eT * c₅') + 0) -
        b₂ ^ 2 * (f * c₅' - 4) + 2 * c₅' * (c₅' - a₄) * (eT * b₂ - 2) +
        4 * (c₅' ^ 2 - r ^ 2 - a₄ * c₅') := by ring
    have ha4' : c₅' ^ 2 - r ^ 2 - a₄ * c₅' = 0 := by rw [ha4_eq]; field_simp [hc5_ne]; ring
    rw [hxyz1_x2, hfc5, heTb2, ha4'] at hmul; linarith
  have har_eq : a * r = eT * c₅' + f * b₂ := by
    have h2 := h.center_eq_xyz2 hdim2 hz2 hxP hξz
    rw [h.apply_eq_zero, zero_lie, inner_zero_left, hTz2_x, hTz2_ξ, hxy_simp, hTx_ξ,
      hTz2, hd_eq, zero_smul, add_zero, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ha1_eq] at h2
    change -(-eT * (c₅' * ⟪ξ, ξ⟫)) - -eT * b₃ + (-a * r + eT * a₄) + 2 * 0 - -f * b₂ = 0 at h2
    rw [hb3_eq, hξξ] at h2; linarith
  let ε : ℝ := b₂ / r
  have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; field_simp [hr_pos.ne']; linarith
  have hb2_eq : b₂ = ε * r := by dsimp [ε]; field_simp [hr_pos.ne']
  have heT_val : eT = ε * (2 / r) := by
    have : eT * (ε * r) = 2 := by rwa [← hb2_eq]
    have h0 : (eT - ε * (2 / r)) * (ε * r) = 0 := by
      rw [show (eT - ε * (2 / r)) * (ε * r) = eT * (ε * r) - 2 * ε ^ 2 by
        field_simp [hr_pos.ne'], this, hε_sq]; ring
    linarith [(mul_eq_zero.mp h0).resolve_right (by rw [← hb2_eq]; exact hb2_ne)]
  have hb_val : b = 2 / r := by field_simp [hr_pos.ne']; linarith
  have hf_val : f = 4 / c₅' := by field_simp [hc5_ne]; linarith
  have ha_val : a = ε * (2 * (c₅' ^ 2 + 2 * r ^ 2) / (r ^ 2 * c₅')) := by
    rw [heT_val, hf_val, hb2_eq] at har_eq; field_simp [hr_pos.ne', hc5_ne] at har_eq ⊢; linarith
  refine ⟨c₅', ε, hc5_ne, hε_sq, ?_, ?_, hxy_simp, ha_val, hb_val, hc0, hd_eq, heT_val, hf_val⟩
  · rw [hξx_br, ha3_eq, ha4_eq]; simp
  · rw [hξy_br, hb1_eq, hb4_eq, hb3_eq, hb2_eq, ha4_eq]
    simp [smul_smul, mul_comm ε r, sub_eq_add_neg]

/-- **Lemma 5.2 (forward reduction + explicit `2`-form `\eqref{Tisometrico}`)**: given a strict
CKY tensor `T` with unit associated vector `ξ` on a
`5`-dimensional metric Lie algebra with `dim 𝔷 = 2`, there exist `r > 0`, `s > 0`, and an
orthonormal basis `{ξ, z₁, z₂, x, y}` satisfying `\eqref{super-reduced-Lie_brackets}` in which
`twoFormOfEnd T` is given by `\eqref{Tisometrico}`. -/
theorem exists_orthonormalBasis_of_isCKYWith_unit (h5 : Module.finrank ℝ L = 5)
    (h2 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 2) {T : L →ₗ[ℝ] L} {ξ : L}
    (h : IsCKYWith T ξ) (hξ1 : ‖ξ‖ = 1) :
    ∃ (r s : ℝ) (e : OrthonormalBasis (Fin 5) ℝ L),
      0 < r ∧ 0 < s ∧ e 0 = ξ ∧
      e 1 ∈ LieAlgebra.center ℝ L ∧ e 2 ∈ LieAlgebra.center ℝ L ∧
      ⁅e 0, e 3⁆ = r • e 1 + grsA4 r s • e 4 ∧
      ⁅e 0, e 4⁆ = r • e 2 - grsA4 r s • e 3 ∧
      ⁅e 3, e 4⁆ = s • e 0 ∧
      twoFormOfEnd T h.1 =
        (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) • wedgeLeftForm (e 1) (dualOneForm (e 2)) +
          (2 / r) • (wedgeLeftForm (e 1) (dualOneForm (e 3)) +
            wedgeLeftForm (e 2) (dualOneForm (e 4))) +
          (4 / s) • wedgeLeftForm (e 3) (dualOneForm (e 4)) := by
  obtain ⟨r, e1, hr_pos, he1_0, hz1, hz2, ha1_eq, ha2_eq⟩ := exists_rotated_basis h5 h2 h hξ1
  obtain ⟨c₅', ε, hc5_ne, hε_sq, hξx_simp, hξy_simp, hxy_simp,
    ha_val, hb_val, hc0, hd_eq, heT_val, hf_val⟩ :=
    solve_rotated_basis h5 h2 h hξ1 hr_pos he1_0 hz1 hz2 ha1_eq ha2_eq
  let z₂' : L := ε • e1 2
  have hz2'_mem : z₂' ∈ LieAlgebra.center ℝ L := (LieAlgebra.center ℝ L).smul_mem ε hz2
  have horth_e1 : ∀ i j : Fin 5, ⟪e1 i, e1 j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp e1.orthonormal
  rcases lt_or_gt_of_ne hc5_ne with hc5_neg | hc5_pos
  · let s : ℝ := -c₅'; have hs_pos : 0 < s := by linarith
    have hon2 : Orthonormal ℝ ![ξ, z₂', e1 1, e1 4, e1 3] := by
      rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, z₂', real_inner_smul_left, real_inner_smul_right,
        ← he1_0, horth_e1] <;> first | (ring; done) | linear_combination hε_sq
    obtain ⟨e2, he2⟩ : ∃ e2 : OrthonormalBasis (Fin 5) ℝ L,
        ∀ i, e2 i = (![ξ, z₂', e1 1, e1 4, e1 3] : Fin 5 → L) i :=
      ⟨mkOrthonormalBasisFin5 h5 hon2, mkOrthonormalBasisFin5_apply h5 hon2⟩
    have he2_0 : e2 0 = ξ := he2 0; have he2_1 : e2 1 = z₂' := he2 1
    have he2_2 : e2 2 = e1 1 := he2 2; have he2_3 : e2 3 = e1 4 := he2 3
    have he2_4 : e2 4 = e1 3 := he2 4
    have ha4_neg : -((c₅' ^ 2 - r ^ 2) / c₅') = grsA4 r s := by
      rw [grsA4]; dsimp [s]; field_simp [hc5_ne, hs_pos.ne']
    refine ⟨r, s, e2, hr_pos, hs_pos, he2_0, by rw [he2_1]; exact hz2'_mem,
      by rw [he2_2]; exact hz1, ?_, ?_, ?_, ?_⟩
    · rw [he2_0, he2_3, he2_1, he2_4, hξy_simp, ← ha4_neg]; dsimp [z₂']; module
    · rw [he2_0, he2_4, he2_2, he2_3, hξx_simp, ← ha4_neg]; module
    · rw [he2_3, he2_4, he2_0, ← lie_skew (e1 4) (e1 3), hxy_simp, neg_smul]
    · refine ckyTwoForm_eq_of_entries h e2 r s he2_0 ?_ ?_ ?_ ?_ ?_ ?_
      · rw [he2_1, he2_2]; simp only [z₂', map_smul, real_inner_smul_left, h.1 (e1 2) (e1 1),
          real_inner_comm (T (e1 1)) (e1 2), ha_val]; dsimp [s]
        rw [show ε * -(ε * (2 * (c₅' ^ 2 + 2 * r ^ 2) / (r ^ 2 * c₅'))) =
            -(ε ^ 2) * (2 * (c₅' ^ 2 + 2 * r ^ 2) / (r ^ 2 * c₅')) by ring, hε_sq]
        field_simp [hr_pos.ne', hc5_ne, hs_pos.ne']
      · rw [he2_1, he2_3]; simp only [z₂', map_smul, real_inner_smul_left, heT_val, ← mul_assoc,
          ← sq, hε_sq, one_mul]
      · rw [he2_1, he2_4]; simp only [z₂', map_smul, real_inner_smul_left, hd_eq, mul_zero]
      · rw [he2_2, he2_3]; exact hc0
      · rw [he2_2, he2_4]; exact hb_val
      · rw [he2_3, he2_4, h.1 (e1 4) (e1 3), real_inner_comm (T (e1 3)) (e1 4), hf_val]
        dsimp [s]; field_simp [hc5_ne, hs_pos.ne']
  · let s : ℝ := c₅'
    have hon2 : Orthonormal ℝ ![ξ, e1 1, z₂', e1 3, e1 4] := by
      rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, z₂', real_inner_smul_left, real_inner_smul_right,
        ← he1_0, horth_e1] <;> first | (ring; done) | linear_combination hε_sq
    obtain ⟨e2, he2⟩ : ∃ e2 : OrthonormalBasis (Fin 5) ℝ L,
        ∀ i, e2 i = (![ξ, e1 1, z₂', e1 3, e1 4] : Fin 5 → L) i :=
      ⟨mkOrthonormalBasisFin5 h5 hon2, mkOrthonormalBasisFin5_apply h5 hon2⟩
    have he2_0 : e2 0 = ξ := he2 0; have he2_1 : e2 1 = e1 1 := he2 1
    have he2_2 : e2 2 = z₂' := he2 2; have he2_3 : e2 3 = e1 3 := he2 3
    have he2_4 : e2 4 = e1 4 := he2 4
    have ha4_pos : (c₅' ^ 2 - r ^ 2) / c₅' = grsA4 r s := by rw [grsA4]
    refine ⟨r, s, e2, hr_pos, hc5_pos, he2_0, by rw [he2_1]; exact hz1,
      by rw [he2_2]; exact hz2'_mem, ?_, ?_, ?_, ?_⟩
    · rw [he2_0, he2_3, he2_1, he2_4, hξx_simp, ha4_pos]
    · rw [he2_0, he2_4, he2_2, he2_3, hξy_simp, ha4_pos]
    · rw [he2_3, he2_4, he2_0, hxy_simp]
    · refine ckyTwoForm_eq_of_entries h e2 r s he2_0 ?_ ?_ ?_ ?_ ?_ ?_
      · rw [he2_1, he2_2]; simp only [z₂', real_inner_smul_right, ha_val, ← mul_assoc, ← sq, hε_sq,
          one_mul]; rfl
      · rw [he2_1, he2_3]; exact hb_val
      · rw [he2_1, he2_4]; exact hc0
      · rw [he2_2, he2_3]; simp only [z₂', map_smul, real_inner_smul_left, hd_eq, mul_zero]
      · rw [he2_2, he2_4]; simp only [z₂', map_smul, real_inner_smul_left, heT_val, ← mul_assoc,
          ← sq, hε_sq, one_mul]
      · rw [he2_3, he2_4]; exact hf_val

/-- **Lemma 5.2 (isometric-isomorphism form)**: a `5`-dimensional metric
Lie algebra with `2`-dimensional center admits a strict CKY tensor iff it is isometrically Lie
isomorphic to `grsLie r s` for some `r > 0, s > 0`. -/
theorem exists_isStrictCKY_iff_exists_isIsometricLieIsomorphic_grsLie
    (h5 : Module.finrank ℝ L = 5) (h2 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 2) :
    (∃ T : L →ₗ[ℝ] L, IsStrictCKY T) ↔
      ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ IsIsometricLieIsomorphic L (grsLie r s) := by
  refine ⟨fun ⟨T₀, hstrict⟩ ↦ ?_, fun ⟨r, s, hr, hs, e, he⟩ ↦ ?_⟩
  · obtain ⟨c₀, ξ, _, hξ1, hcky⟩ := hstrict.unitRescale
    obtain ⟨r, s, eb, hr, hs, _, hz1, hz2, h03, h04, h34, _⟩ :=
      exists_orthonormalBasis_of_isCKYWith_unit h5 h2 hcky hξ1
    exact ⟨r, s, hr, hs, isIsometricLieEquivGrsOfBasis eb,
      isIsometricLieEquiv_grsOfBasis eb hz1 hz2 h03 h04 h34⟩
  · exact ⟨e.symm.toLinearEquiv.conj (grsCKYEnd r s), e.symm (grsBasis r s 0),
      fun h0 ↦ (grsBasis r s).orthonormal.ne_zero 0 (e.symm.injective (by simpa using h0)),
      he.symm.isCKYWith_conj (grsCKYEnd_isCKYWith hr hs)⟩

/-- **Lemma 5.2 (orthonormal-basis form)**: a `5`-dimensional metric Lie
algebra with `2`-dimensional center admits a strict CKY tensor iff there exist `r > 0, s > 0` and
an orthonormal basis `{ξ, z₁, z₂, x, y}` satisfying `\eqref{super-reduced-Lie_brackets}`. -/
theorem exists_isStrictCKY_iff_exists_superReducedBasis
    (h5 : Module.finrank ℝ L = 5) (h2 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 2) :
    (∃ T : L →ₗ[ℝ] L, IsStrictCKY T) ↔
      ∃ (r s : ℝ) (e : OrthonormalBasis (Fin 5) ℝ L),
        0 < r ∧ 0 < s ∧ e 1 ∈ LieAlgebra.center ℝ L ∧ e 2 ∈ LieAlgebra.center ℝ L ∧
        ⁅e 0, e 3⁆ = r • e 1 + grsA4 r s • e 4 ∧
        ⁅e 0, e 4⁆ = r • e 2 - grsA4 r s • e 3 ∧
        ⁅e 3, e 4⁆ = s • e 0 := by
  rw [exists_isStrictCKY_iff_exists_isIsometricLieIsomorphic_grsLie h5 h2]
  refine ⟨fun ⟨r, s, hr, hs, φ, hφ⟩ ↦ ?_, fun ⟨r, s, e, hr, hs, hz1, hz2, h03, h04, h34⟩ ↦
    ⟨r, s, hr, hs, isIsometricLieEquivGrsOfBasis e,
      isIsometricLieEquiv_grsOfBasis e hz1 hz2 h03 h04 h34⟩⟩
  refine ⟨r, s, (grsBasis r s).map φ.symm, hr, hs,
    (hφ.symm.mem_center_iff _).mpr ((grsLie_mem_center_iff hr hs _).mpr (by simp)),
    (hφ.symm.mem_center_iff _).mpr ((grsLie_mem_center_iff hr hs _).mpr (by simp)), ?_, ?_, ?_⟩
  · simp only [OrthonormalBasis.map_apply]
    rw [← hφ.symm, grsBasis_lie_0_3, map_add, map_smul, map_smul]
  · simp only [OrthonormalBasis.map_apply]
    rw [← hφ.symm, grsBasis_lie_0_4, map_sub, map_smul, map_smul]
  · simp only [OrthonormalBasis.map_apply]; rw [← hφ.symm, grsBasis_lie_3_4, map_smul]

/-- **Remark after Lemma 5.2**: every `5`-dimensional metric Lie algebra with `2`-dimensional
center admitting a strict CKY tensor is unimodular. -/
theorem isUnimodular_of_exists_isStrictCKY (h5 : Module.finrank ℝ L = 5)
    (h2 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 2) (h : ∃ T : L →ₗ[ℝ] L, IsStrictCKY T) :
    LieAlgebra.IsUnimodular ℝ L := by
  obtain ⟨r, s, _, _, φ, hφ⟩ :=
    (exists_isStrictCKY_iff_exists_isIsometricLieIsomorphic_grsLie h5 h2).mp h
  exact (hφ.toLieEquiv.isUnimodular_iff).mpr (grsLie_isUnimodular r s)

end CenterDimTwoReduction

/-! ### 3. Section 5.1: Pairwise Non-Isometry, Automorphisms, and Uniqueness (Lemma 5.3) -/

section GrsIsometries

private theorem exists_cos_sin_of_sq_add_sq_eq_one {g h : ℝ} (hgh : g ^ 2 + h ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = g ∧ Real.sin t = h := by
  have hg1 : -1 ≤ g := by nlinarith
  have hg2 : g ≤ 1 := by nlinarith
  have h1g : 1 - g ^ 2 = h ^ 2 := by linarith
  by_cases hh : 0 ≤ h
  · exact ⟨Real.arccos g, Real.cos_arccos hg1 hg2, by rw [Real.sin_arccos, h1g, Real.sqrt_sq hh]⟩
  · exact ⟨-Real.arccos g, by rw [Real.cos_neg, Real.cos_arccos hg1 hg2], by
      rw [Real.sin_neg, Real.sin_arccos, h1g, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hh),
        neg_neg]⟩

/-- **Lemma 5.3 (explicit parameter and matrix characterization)**:
every isometric Lie equivalence `φ : grsLie r s ≃ₗᵢ[ℝ] grsLie r' s'` with `r, s, r', s' > 0`
forces `r = r'`, `s = s'`, and takes the explicit `O(2) × {±1}` form of Lemma 5.3. -/
theorem grsLie_iso_params_and_matrix {r s r' s' : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hr' : 0 < r') (hs' : 0 < s') {φ : grsLie r s ≃ₗᵢ[ℝ] grsLie r' s'}
    (hφ : IsIsometricLieEquiv φ) :
    r = r' ∧ s = s' ∧ ∃ a t : ℝ, a ^ 2 = 1 ∧
      φ (grsBasis r s 0) = a • grsBasis r' s' 0 ∧
      φ (grsBasis r s 1) =
        (a * Real.cos t) • grsBasis r' s' 1 + (a * Real.sin t) • grsBasis r' s' 2 ∧
      φ (grsBasis r s 2) =
        (-Real.sin t) • grsBasis r' s' 1 + Real.cos t • grsBasis r' s' 2 ∧
      φ (grsBasis r s 3) =
        Real.cos t • grsBasis r' s' 3 + Real.sin t • grsBasis r' s' 4 ∧
      φ (grsBasis r s 4) =
        (-a * Real.sin t) • grsBasis r' s' 3 + (a * Real.cos t) • grsBasis r' s' 4 := by
  have hZ : ∀ i : Fin 5, i = 1 ∨ i = 2 →
      (φ (grsBasis r s i)).toLie.toFun 0 = 0 ∧ (φ (grsBasis r s i)).toLie.toFun 3 = 0 ∧
        (φ (grsBasis r s i)).toLie.toFun 4 = 0 := fun i hi ↦ by
    have hmem : grsBasis r s i ∈ LieAlgebra.center ℝ (grsLie r s) := by
      rcases hi with rfl | rfl <;> exact (grsLie_mem_center_iff hr hs _).mpr (by simp)
    exact (grsLie_mem_center_iff hr' hs' _).mp ((hφ.mem_center_iff _).mpr hmem)
  have hP : ∀ i : Fin 5, i = 0 ∨ i = 3 ∨ i = 4 →
      (φ (grsBasis r s i)).toLie.toFun 1 = 0 ∧ (φ (grsBasis r s i)).toLie.toFun 2 = 0 :=
    fun i hi ↦ by
    have hmem : φ (grsBasis r s i) ∈ (LieAlgebra.center ℝ (grsLie r' s')).toSubmoduleᗮ := by
      intro z hz
      have hpre : φ.symm z ∈ LieAlgebra.center ℝ (grsLie r s) :=
        (hφ.mem_center_iff (φ.symm z)).mp (by simpa using hz)
      rw [← φ.apply_symm_apply z, φ.inner_map_map]
      have hperp : grsBasis r s i ∈ (LieAlgebra.center ℝ (grsLie r s)).toSubmoduleᗮ := by
        rcases hi with rfl | rfl | rfl <;>
          exact (grsLie_mem_center_orthogonal_iff hr hs _).mpr (by simp)
      exact hperp (φ.symm z) hpre
    exact (grsLie_mem_center_orthogonal_iff hr' hs' _).mp hmem
  obtain ⟨z1_0, z1_3, z1_4⟩ := hZ 1 (Or.inl rfl)
  obtain ⟨z2_0, z2_3, z2_4⟩ := hZ 2 (Or.inr rfl)
  obtain ⟨ξ_1, ξ_2⟩ := hP 0 (Or.inl rfl)
  obtain ⟨x_1, x_2⟩ := hP 3 (Or.inr (Or.inl rfl))
  obtain ⟨y_1, y_2⟩ := hP 4 (Or.inr (Or.inr rfl))
  set ξ₀ := (φ (grsBasis r s 0)).toLie.toFun 0
  set ξ₃ := (φ (grsBasis r s 0)).toLie.toFun 3; set ξ₄ := (φ (grsBasis r s 0)).toLie.toFun 4
  set u := (φ (grsBasis r s 1)).toLie.toFun 1; set v := (φ (grsBasis r s 1)).toLie.toFun 2
  set u₂ := (φ (grsBasis r s 2)).toLie.toFun 1; set v₂ := (φ (grsBasis r s 2)).toLie.toFun 2
  set x₀ := (φ (grsBasis r s 3)).toLie.toFun 0
  set g := (φ (grsBasis r s 3)).toLie.toFun 3; set h := (φ (grsBasis r s 3)).toLie.toFun 4
  set y₀ := (φ (grsBasis r s 4)).toLie.toFun 0
  set g₂ := (φ (grsBasis r s 4)).toLie.toFun 3; set h₂ := (φ (grsBasis r s 4)).toLie.toFun 4
  have hon : ∀ i j : Fin 5,
      (φ (grsBasis r s i)).toLie.toFun 0 * (φ (grsBasis r s j)).toLie.toFun 0 +
      (φ (grsBasis r s i)).toLie.toFun 1 * (φ (grsBasis r s j)).toLie.toFun 1 +
      (φ (grsBasis r s i)).toLie.toFun 2 * (φ (grsBasis r s j)).toLie.toFun 2 +
      (φ (grsBasis r s i)).toLie.toFun 3 * (φ (grsBasis r s j)).toLie.toFun 3 +
      (φ (grsBasis r s i)).toLie.toFun 4 * (φ (grsBasis r s j)).toLie.toFun 4 =
      if i = j then 1 else 0 := fun i j ↦ by
    have h1 := φ.inner_map_map (grsBasis r s i) (grsBasis r s j)
    rw [grsLie_inner_eq, orthonormal_iff_ite.mp (grsBasis r s).orthonormal] at h1; exact h1
  have hξ_norm : ξ₀ ^ 2 + ξ₃ ^ 2 + ξ₄ ^ 2 = 1 := by
    have h' := hon 0 0; simp only [ite_true, ξ_1, ξ_2, zero_mul, add_zero] at h'; linarith
  have hx_norm : x₀ ^ 2 + g ^ 2 + h ^ 2 = 1 := by
    have h' := hon 3 3; simp only [ite_true, x_1, x_2, zero_mul, add_zero] at h'; linarith
  have hy_norm : y₀ ^ 2 + g₂ ^ 2 + h₂ ^ 2 = 1 := by
    have h' := hon 4 4; simp only [ite_true, y_1, y_2, zero_mul, add_zero] at h'; linarith
  have hxy_orth : x₀ * y₀ + g * g₂ + h * h₂ = 0 := by
    have h' := hon 3 4
    simp only [show (3 : Fin 5) ≠ 4 by decide, ite_false, x_1, x_2, y_1, y_2] at h'; linarith
  have hξx_orth : ξ₀ * x₀ + ξ₃ * g + ξ₄ * h = 0 := by
    have h' := hon 0 3
    simp only [show (0 : Fin 5) ≠ 3 by decide, ite_false, ξ_1, ξ_2, x_1, x_2] at h'; linarith
  have hξy_orth : ξ₀ * y₀ + ξ₃ * g₂ + ξ₄ * h₂ = 0 := by
    have h' := hon 0 4
    simp only [show (0 : Fin 5) ≠ 4 by decide, ite_false, ξ_1, ξ_2, y_1, y_2] at h'; linarith
  have h34_k : ∀ k : Fin 5, s * (φ (grsBasis r s 0)).toLie.toFun k =
      (GrsRaw.bracket r' s' (φ (grsBasis r s 3)).toLie (φ (grsBasis r s 4)).toLie).toFun k := by
    have h34 := hφ (grsBasis r s 3) (grsBasis r s 4)
    rw [grsBasis_lie_3_4, map_smul] at h34
    exact fun k ↦ congrFun (congrArg GrsRaw.toFun (congrArg GramLieAlgebra.toLie h34)) k
  have hxy_d1 : x₀ * g₂ = g * y₀ := by
    have h1 := h34_k 1; simp only [GrsRaw.bracket_toFun, Matrix.cons_val, ξ_1, mul_zero] at h1
    linarith [(mul_eq_zero.mp (by linarith : r' * (x₀ * g₂ - g * y₀) = 0)).resolve_left hr'.ne']
  have hxy_d2 : x₀ * h₂ = h * y₀ := by
    have h2 := h34_k 2; simp only [GrsRaw.bracket_toFun, Matrix.cons_val, ξ_2, mul_zero] at h2
    linarith [(mul_eq_zero.mp (by linarith : r' * (x₀ * h₂ - h * y₀) = 0)).resolve_left hr'.ne']
  have hy0_zero : y₀ = 0 := by
    have hcalc : y₀ * (x₀ ^ 2 + g ^ 2 + h ^ 2) = x₀ * (x₀ * y₀ + g * g₂ + h * h₂) +
        g * (g * y₀ - x₀ * g₂) + h * (h * y₀ - x₀ * h₂) := by ring
    rw [hx_norm, hxy_orth, hxy_d1, hxy_d2] at hcalc; linarith
  have hx0_zero : x₀ = 0 := by
    have hcalc : x₀ * (y₀ ^ 2 + g₂ ^ 2 + h₂ ^ 2) = y₀ * (x₀ * y₀ + g * g₂ + h * h₂) +
        g₂ * (x₀ * g₂ - g * y₀) + h₂ * (x₀ * h₂ - h * y₀) := by ring
    rw [hy_norm, hxy_orth, hxy_d1, hxy_d2] at hcalc; linarith
  have hgh_norm : g ^ 2 + h ^ 2 = 1 := by rw [hx0_zero] at hx_norm; linarith
  have hgh2_norm : g₂ ^ 2 + h₂ ^ 2 = 1 := by rw [hy0_zero] at hy_norm; linarith
  have hgh_orth : g * g₂ + h * h₂ = 0 := by rw [hx0_zero, hy0_zero] at hxy_orth; linarith
  set c := g * h₂ - h * g₂
  have hc_sq : c ^ 2 = 1 := by
    have : c ^ 2 + (g * g₂ + h * h₂) ^ 2 = (g ^ 2 + h ^ 2) * (g₂ ^ 2 + h₂ ^ 2) := by ring
    rw [hgh_norm, hgh2_norm, hgh_orth] at this; linarith
  have hg2_eq : g₂ = -c * h := by
    have : g₂ * (g ^ 2 + h ^ 2) = g * (g * g₂ + h * h₂) - c * h := by ring
    rw [hgh_norm, hgh_orth] at this; linarith
  have hh2_eq : h₂ = c * g := by
    have : h₂ * (g ^ 2 + h ^ 2) = h * (g * g₂ + h * h₂) + c * g := by ring
    rw [hgh_norm, hgh_orth] at this; linarith
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0] at hc_sq; linarith
  have hξ_gh1 : ξ₃ * g + ξ₄ * h = 0 := by rw [hx0_zero] at hξx_orth; linarith
  have hξ_gh2 : ξ₃ * g₂ + ξ₄ * h₂ = 0 := by rw [hy0_zero] at hξy_orth; linarith
  have hξ3_zero : ξ₃ = 0 := by
    have h3 : c * ξ₃ = (ξ₃ * g + ξ₄ * h) * h₂ - (ξ₃ * g₂ + ξ₄ * h₂) * h := by ring
    rw [hξ_gh1, hξ_gh2] at h3; exact (mul_eq_zero.mp (by linarith : c * ξ₃ = 0)).resolve_left hc_ne
  have hξ4_zero : ξ₄ = 0 := by
    have h3 : c * ξ₄ = (ξ₃ * g₂ + ξ₄ * h₂) * g - (ξ₃ * g + ξ₄ * h) * g₂ := by ring
    rw [hξ_gh1, hξ_gh2] at h3; exact (mul_eq_zero.mp (by linarith : c * ξ₄ = 0)).resolve_left hc_ne
  have hξ0_sq : ξ₀ ^ 2 = 1 := by rw [hξ3_zero, hξ4_zero] at hξ_norm; linarith
  have h34_0 : s * ξ₀ = s' * c := by
    have := h34_k 0; simp only [GrsRaw.bracket_toFun, Matrix.cons_val_zero] at this; linarith
  have hs_eq : s = s' := by
    have hsq : s ^ 2 = s' ^ 2 := by
      linear_combination (s * ξ₀ + s' * c) * h34_0 - s ^ 2 * hξ0_sq + s' ^ 2 * hc_sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hsq :
      (s - s') * (s + s') = 0)).resolve_right (by linarith))
  have hc_eq : c = ξ₀ := by rw [← hs_eq] at h34_0; exact (mul_left_cancel₀ hs.ne' h34_0).symm
  have h03_k : ∀ k : Fin 5, r * (φ (grsBasis r s 1)).toLie.toFun k +
      grsA4 r s * (φ (grsBasis r s 4)).toLie.toFun k =
      (GrsRaw.bracket r' s' (φ (grsBasis r s 0)).toLie (φ (grsBasis r s 3)).toLie).toFun k := by
    have h03 := hφ (grsBasis r s 0) (grsBasis r s 3)
    rw [grsBasis_lie_0_3, map_add, map_smul, map_smul] at h03
    exact fun k ↦ congrFun (congrArg GrsRaw.toFun (congrArg GramLieAlgebra.toLie h03)) k
  have h03_1 : r * u = r' * (ξ₀ * g) := by
    have := h03_k 1; simp only [GrsRaw.bracket_toFun, Matrix.cons_val, y_1, mul_zero, add_zero]
      at this; change r * u = r' * (ξ₀ * g - ξ₃ * x₀) at this
    rw [hx0_zero, mul_zero, sub_zero] at this; exact this
  have h03_2 : r * v = r' * (ξ₀ * h) := by
    have := h03_k 2; simp only [GrsRaw.bracket_toFun, Matrix.cons_val, y_2, mul_zero, add_zero]
      at this; change r * v = r' * (ξ₀ * h - ξ₄ * x₀) at this
    rw [hx0_zero, mul_zero, sub_zero] at this; exact this
  have hz1_norm : u ^ 2 + v ^ 2 = 1 := by
    have h' := hon 1 1; simp only [ite_true, z1_0, z1_3, z1_4, zero_mul, zero_add, add_zero] at h'
    linarith
  have hr_eq : r = r' := by
    have hsq : r ^ 2 = r' ^ 2 := by
      linear_combination (r * u + r' * (ξ₀ * g)) * h03_1 + (r * v + r' * (ξ₀ * h)) * h03_2 -
        r ^ 2 * hz1_norm + r' ^ 2 * (g ^ 2 + h ^ 2) * hξ0_sq + r' ^ 2 * hgh_norm
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hsq :
      (r - r') * (r + r') = 0)).resolve_right (by linarith))
  have hu_eq : u = ξ₀ * g := by rw [← hr_eq] at h03_1; exact mul_left_cancel₀ hr.ne' h03_1
  have hv_eq : v = ξ₀ * h := by rw [← hr_eq] at h03_2; exact mul_left_cancel₀ hr.ne' h03_2
  have h04_k : ∀ k : Fin 5, r * (φ (grsBasis r s 2)).toLie.toFun k -
      grsA4 r s * (φ (grsBasis r s 3)).toLie.toFun k =
      (GrsRaw.bracket r' s' (φ (grsBasis r s 0)).toLie (φ (grsBasis r s 4)).toLie).toFun k := by
    have h04 := hφ (grsBasis r s 0) (grsBasis r s 4)
    rw [grsBasis_lie_0_4, map_sub, map_smul, map_smul] at h04
    exact fun k ↦ congrFun (congrArg GrsRaw.toFun (congrArg GramLieAlgebra.toLie h04)) k
  have h04_1 : r * u₂ = r' * (ξ₀ * g₂) := by
    have := h04_k 1; simp only [GrsRaw.bracket_toFun, Matrix.cons_val, x_1, mul_zero, sub_zero]
      at this; change r * u₂ = r' * (ξ₀ * g₂ - ξ₃ * y₀) at this
    rw [hy0_zero, mul_zero, sub_zero] at this; exact this
  have h04_2 : r * v₂ = r' * (ξ₀ * h₂) := by
    have := h04_k 2; simp only [GrsRaw.bracket_toFun, Matrix.cons_val, x_2, mul_zero, sub_zero]
      at this; change r * v₂ = r' * (ξ₀ * h₂ - ξ₄ * y₀) at this
    rw [hy0_zero, mul_zero, sub_zero] at this; exact this
  have hu2_eq : u₂ = -h := mul_left_cancel₀ hr.ne' (by
    rw [h04_1, ← hr_eq, hg2_eq, hc_eq]; linear_combination -r * h * hξ0_sq)
  have hv2_eq : v₂ = g := mul_left_cancel₀ hr.ne' (by
    rw [h04_2, ← hr_eq, hh2_eq, hc_eq]; linear_combination r * g * hξ0_sq)
  obtain ⟨t, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one hgh_norm
  refine ⟨hr_eq, hs_eq, ξ₀, t, hξ0_sq, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply (grsBasis r' s').repr.injective; ext k; simp only [OrthonormalBasis.repr_apply_apply,
        grsLie_inner_basis, inner_add_right, real_inner_smul_right, grsBasis_toLie]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.single_apply,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] <;>
        first | rfl | exact ξ_1 | exact ξ_2 | exact hξ3_zero | exact hξ4_zero |
          exact z1_0 | exact z1_3 | exact z1_4 | exact z2_0 | exact z2_3 | exact z2_4 |
          exact hx0_zero | exact x_1 | exact x_2 | exact hy0_zero | exact y_1 | exact y_2 |
          (change u = _; rw [hu_eq, hcos]) | (change v = _; rw [hv_eq, hsin]) |
          (change u₂ = _; rw [hu2_eq, hsin]) | (change v₂ = _; rw [hv2_eq, hcos]) |
          (change g = _; rw [hcos]) | (change h = _; rw [hsin]) |
          (change g₂ = _; rw [hg2_eq, hc_eq, hsin]) |
          (change h₂ = _; rw [hh2_eq, hc_eq, hcos])

/-- **Lemma 5.3**: for `r, s, r', s' > 0`, `grsLie r s` and `grsLie r' s'`
are isometrically Lie isomorphic if and only if `r = r'` and `s = s'`. -/
theorem grsLie_isIsometricLieIsomorphic_iff {r s r' s' : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hr' : 0 < r') (hs' : 0 < s') :
    IsIsometricLieIsomorphic (grsLie r s) (grsLie r' s') ↔ r = r' ∧ s = s' := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨hr_eq, hs_eq⟩ ↦ ?_⟩
  · obtain ⟨h1, h2, _⟩ := grsLie_iso_params_and_matrix hr hs hr' hs' hφ; exact ⟨h1, h2⟩
  · subst hr_eq; subst hs_eq; exact IsIsometricLieIsomorphic.refl _

/-- Every isometric Lie automorphism `φ` of `grsLie r s` scales `grsCKYForm r s`, `grsCKYEnd r s`,
and `grsBasis r s 0` by the same sign `a ∈ {1, -1}`. -/
theorem grsLie_aut_pullback_grsCKYForm {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {φ : grsLie r s ≃ₗᵢ[ℝ] grsLie r s} (hφ : IsIsometricLieEquiv φ) :
    ∃ a : ℝ, a ^ 2 = 1 ∧
      pullbackFormEquiv φ 2 (grsCKYForm r s) = a • grsCKYForm r s ∧
      φ.toLinearEquiv.conj (grsCKYEnd r s) = a • grsCKYEnd r s ∧
      φ (grsBasis r s 0) = a • grsBasis r s 0 := by
  obtain ⟨_, _, a, t, ha2, h0, h1, h2, h3, h4⟩ := grsLie_iso_params_and_matrix hr hs hr hs hφ
  have hcomm_bas : ∀ i : Fin 5, grsCKYEnd r s (φ (grsBasis r s i)) =
      a • φ (grsCKYEnd r s (grsBasis r s i)) := by
    have hT_bas : ∀ (i j₁ j₂ : Fin 5) (c₁ c₂ : ℝ),
        (∀ k : Fin 5, (grsCKYEnd r s (grsBasis r s i)).toLie.toFun k =
          c₁ * (grsBasis r s j₁).toLie.toFun k + c₂ * (grsBasis r s j₂).toLie.toFun k) →
        grsCKYEnd r s (grsBasis r s i) = c₁ • grsBasis r s j₁ + c₂ • grsBasis r s j₂ := by
      intro i j₁ j₂ c₁ c₂ hk; apply (grsBasis r s).repr.injective; ext k
      simp only [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, inner_add_right,
        real_inner_smul_right]; exact hk k
    have hT0 : grsCKYEnd r s (grsBasis r s 0) = 0 := by
      apply (grsBasis r s).repr.injective; ext k; simp only [OrthonormalBasis.repr_apply_apply,
        grsLie_inner_basis, grsCKYEnd_toLie_toFun, grsBasis_toLie, map_zero, PiLp.zero_apply]
      fin_cases k <;> simp
    let c₁ := 2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)
    have hT1 : grsCKYEnd r s (grsBasis r s 1) = c₁ • grsBasis r s 2 + (2 / r) • grsBasis r s 3 :=
      hT_bas _ _ _ _ _ fun k ↦ by fin_cases k <;> simp [c₁]
    have hT2 : grsCKYEnd r s (grsBasis r s 2) = (-c₁) • grsBasis r s 1 + (2 / r) • grsBasis r s 4 :=
      hT_bas _ _ _ _ _ fun k ↦ by fin_cases k <;> simp [c₁]
    have hT3 : grsCKYEnd r s (grsBasis r s 3) =
        (-(2 / r)) • grsBasis r s 1 + (4 / s) • grsBasis r s 4 :=
      hT_bas _ _ _ _ _ fun k ↦ by fin_cases k <;> simp
    have hT4 : grsCKYEnd r s (grsBasis r s 4) =
        (-(2 / r)) • grsBasis r s 2 + (-(4 / s)) • grsBasis r s 3 :=
      hT_bas _ _ _ _ _ fun k ↦ by fin_cases k <;> simp
    have h' : ∀ c : ℝ, a * (c * (a * Real.cos t)) = c * Real.cos t ∧
        a * (c * (a * Real.sin t)) = c * Real.sin t ∧
        a * (c * (-a * Real.sin t)) = -(c * Real.sin t) := fun c ↦
      ⟨by linear_combination c * Real.cos t * ha2, by linear_combination c * Real.sin t * ha2,
        by linear_combination -(c * Real.sin t) * ha2⟩
    intro i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [h0, map_smul, hT0, smul_zero, map_zero, smul_zero]
    · rw [h1, map_add, map_smul, map_smul, hT1, hT2, map_add, map_smul, map_smul, h2, h3]
      simp only [smul_add, smul_smul]; module
    · rw [h2, map_add, map_smul, map_smul, hT1, hT2, map_add, map_smul, map_smul, h1, h4]
      simp only [smul_add, smul_smul]; rw [(h' _).1, (h' _).2.1, (h' _).1, (h' _).2.2]; module
    · rw [h3, map_add, map_smul, map_smul, hT3, hT4, map_add, map_smul, map_smul, h1, h4]
      simp only [smul_add, smul_smul]; rw [(h' _).1, (h' _).2.1, (h' _).2.2, (h' _).1]; module
    · rw [h4, map_add, map_smul, map_smul, hT3, hT4, map_add, map_smul, map_smul, h2, h3]
      simp only [smul_add, smul_smul]; module
  have hcomm : ∀ u : grsLie r s, grsCKYEnd r s (φ u) = a • φ (grsCKYEnd r s u) := fun u ↦ by
    rw [← (grsBasis r s).sum_repr' u, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, hcomm_bas i, map_smul, map_smul, smul_comm a]
  refine ⟨a, ha2, ?_, ?_, h0⟩
  · ext v; simp only [pullbackFormEquiv_apply, grsCKYForm, twoFormOfEnd_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Function.comp_apply,
      hcomm, real_inner_smul_left, φ.inner_map_map]
  · ext u; change φ (grsCKYEnd r s (φ.symm u)) = a • grsCKYEnd r s u
    have h1' := hcomm (φ.symm u); rw [φ.apply_symm_apply] at h1'
    have h2' := congrArg (a • ·) h1'; simp only [smul_smul, ← sq, ha2, one_smul] at h2'
    exact h2'.symm

/-- **Remark after Lemma 5.2 (uniqueness on `grsLie r s`)**: every strict CKY tensor on
`grsLie r s` is a nonzero scalar multiple of `grsCKYEnd r s`. -/
theorem grsLie_isCKYWith_eq_smul {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {T : grsLie r s →ₗ[ℝ] grsLie r s} {ξ : grsLie r s}
    (h : IsCKYWith T ξ) (hξ : ξ ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ T = c • grsCKYEnd r s ∧ ξ = c • grsBasis r s 0 := by
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let T₁ := ‖ξ‖⁻¹ • T; let ξ₁ := ‖ξ‖⁻¹ • ξ
  have hξ1 : ‖ξ₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hnorm]
  have hcky1 : IsCKYWith T₁ ξ₁ := h.smul ‖ξ‖⁻¹
  obtain ⟨r', s', eb, hr', hs', heb0, hz1, hz2, h03, h04, h34, hform⟩ :=
    exists_orthonormalBasis_of_isCKYWith_unit (grsLie_finrank r s) (grsLie_finrank_center hr hs)
      hcky1 hξ1
  let φ : grsLie r s ≃ₗᵢ[ℝ] grsLie r' s' := isIsometricLieEquivGrsOfBasis eb
  have hφ : IsIsometricLieEquiv φ := isIsometricLieEquiv_grsOfBasis eb hz1 hz2 h03 h04 h34
  obtain ⟨hr_eq, hs_eq, _⟩ := grsLie_iso_params_and_matrix hr hs hr' hs' hφ
  subst hr_eq; subst hs_eq
  have hinner : ∀ i u, ⟪grsBasis r s i, φ u⟫ = ⟪eb i, u⟫ := fun i u ↦ by
    change ⟪grsBasis r s i, isIsometricLieEquivGrsOfBasis eb u⟫ = ⟪eb i, u⟫
    rw [← isIsometricLieEquivGrsOfBasis_apply eb i]
    exact (isIsometricLieEquivGrsOfBasis eb).inner_map_map (eb i) u
  have hpull : pullbackFormEquiv φ 2 (grsCKYForm r s) = twoFormOfEnd T₁ hcky1.1 := by
    rw [grsCKYForm_eq_wedge, hform]; ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]; simp only [pullbackFormEquiv_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hw : ∀ (i j : Fin 5),
        wedgeLeftForm (grsBasis r s i) (dualOneForm (grsBasis r s j)) (φ ∘ ![v 0, v 1]) =
          wedgeLeftForm (eb i) (dualOneForm (eb j)) ![v 0, v 1] := fun i j ↦ by
      have hcmp : φ ∘ ![v 0, v 1] = ![φ (v 0), φ (v 1)] := by ext k; fin_cases k <;> rfl
      rw [hcmp, wedgeLeftForm_one_apply, wedgeLeftForm_one_apply, dualOneForm_apply,
        dualOneForm_apply, dualOneForm_apply, dualOneForm_apply]
      simp only [Matrix.cons_val_fin_one, hinner]
    simp only [hw]
  obtain ⟨a, ha2, hpull_a, _, hφ0⟩ := grsLie_aut_pullback_grsCKYForm hr hs hφ
  have hT1 : T₁ = a • grsCKYEnd r s := by
    rw [hpull_a] at hpull; have h1 := congrArg endOfTwoForm hpull
    rw [endOfTwoForm_smul, grsCKYForm, endOfTwoForm_twoFormOfEnd, endOfTwoForm_twoFormOfEnd] at h1
    exact h1.symm
  have hξ1_eq : ξ₁ = a • grsBasis r s 0 := by
    have h0' : φ ξ₁ = grsBasis r s 0 := by
      rw [← heb0]; exact isIsometricLieEquivGrsOfBasis_apply eb 0
    have h1' : φ (a • grsBasis r s 0) = grsBasis r s 0 := by
      rw [map_smul, hφ0, smul_smul, ← sq, ha2, one_smul]
    exact φ.injective (h0'.trans h1'.symm)
  have hT_eq : T = ‖ξ‖ • T₁ := by dsimp [T₁]; rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have hξ_eq : ξ = ‖ξ‖ • ξ₁ := by dsimp [ξ₁]; rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  refine ⟨‖ξ‖ * a, mul_ne_zero hnorm (fun h0 ↦ by simp [h0] at ha2),
    by rw [hT_eq, hT1, smul_smul], hξ_eq.trans (by rw [hξ1_eq, smul_smul])⟩

/-- **Remark after Lemma 5.2 (uniqueness on arbitrary `L`)**: any two strict CKY tensors on a
`5`-dimensional metric Lie algebra with `2`-dimensional center are nonzero scalar multiples of
each other. -/
theorem isStrictCKY_unique_up_to_smul {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) (h2 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 2)
    {T₁ T₂ : L →ₗ[ℝ] L} (h₁ : IsStrictCKY T₁) (h₂ : IsStrictCKY T₂) :
    ∃ c : ℝ, c ≠ 0 ∧ T₂ = c • T₁ := by
  obtain ⟨r, s, hr, hs, φ, hφ⟩ :=
    (exists_isStrictCKY_iff_exists_isIsometricLieIsomorphic_grsLie h5 h2).mp ⟨T₁, h₁⟩
  obtain ⟨ξ₁, hξ₁, hcky₁⟩ := h₁; obtain ⟨ξ₂, hξ₂, hcky₂⟩ := h₂
  have h1' : φ ξ₁ ≠ 0 := fun h0 ↦ hξ₁ (φ.injective (by simpa using h0))
  have h2' : φ ξ₂ ≠ 0 := fun h0 ↦ hξ₂ (φ.injective (by simpa using h0))
  obtain ⟨c₁, hc₁, hT₁', _⟩ := grsLie_isCKYWith_eq_smul hr hs (hφ.isCKYWith_conj hcky₁) h1'
  obtain ⟨c₂, hc₂, hT₂', _⟩ := grsLie_isCKYWith_eq_smul hr hs (hφ.isCKYWith_conj hcky₂) h2'
  refine ⟨c₂ / c₁, div_ne_zero hc₂ hc₁, ?_⟩
  apply φ.toLinearEquiv.conj.injective
  rw [map_smul, hT₁', hT₂', smul_smul, div_mul_cancel₀ _ hc₁]

end GrsIsometries

end Papers.arxiv_2012_11054
