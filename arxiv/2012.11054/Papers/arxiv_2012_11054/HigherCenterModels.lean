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

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Prod
public import Papers.arxiv_2012_11054.HigherCenterGrs
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.RepresentationTheory.SU2.LieAlgebra

/-!
# Explicit $5$-Dimensional Metric Lie Algebra Models with Higher-Dimensional Center

Constructs the three canonical $5$-dimensional metric Lie algebra families from Section 5.2 of
`arXiv:2012.11054`:
1. `(L_{5,9}, \langle\cdot,\cdot\rangle_r)` (`l59Lie`, `0 < r`), proved $3$-step nilpotent via
   `LieModule.lowerCentralSeries` and isometrically Lie isomorphic to `grsLie r r`;
2. `(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})` (`0 < r < s`,
   `r2Su2Lie`), built on the product `AbelianPlane × SU2Lie` via
   `TauCeti.SU2.pauliLieAlgebraEquiv`, proved non-orthogonal (Remark 5.2) and isometrically Lie
   isomorphic to `grsLie r s`;
3. `(\mathbb{R}^2 \times \mathfrak{sl}(2,\mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})`
   (`0 < s < r`, `r2Sl2Lie`), built on `AbelianPlane × LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`
   via `TauCeti.slFinTwoBasis ℝ`, proved non-orthogonal (Remark 5.2) and isometrically Lie
   isomorphic to `grsLie r s`.

## Main declarations

* `Papers.arxiv_2012_11054.L59Raw`, `Papers.arxiv_2012_11054.l59Gram`,
  `Papers.arxiv_2012_11054.l59Lie`, `Papers.arxiv_2012_11054.l59Basis`,
  `Papers.arxiv_2012_11054.l59Lie_lowerCentralSeries_two_ne_bot`,
  `Papers.arxiv_2012_11054.l59Lie_lowerCentralSeries_three_eq_bot`,
  `Papers.arxiv_2012_11054.l59Lie_isNilpotent`,
  `Papers.arxiv_2012_11054.l59ToGrsEquiv`,
  `Papers.arxiv_2012_11054.l59Lie_isIsometricLieIsomorphic_iff`.
* `Papers.arxiv_2012_11054.AbelianPlane`, `Papers.arxiv_2012_11054.SU2Lie`,
  `Papers.arxiv_2012_11054.r2Su2Gram`, `Papers.arxiv_2012_11054.r2Su2Lie`,
  `Papers.arxiv_2012_11054.r2Su2Basis`, `Papers.arxiv_2012_11054.r2Su2ToGrsEquiv`,
  `Papers.arxiv_2012_11054.r2Su2Lie_inner_Z1_X_ne_zero`,
  `Papers.arxiv_2012_11054.r2Su2Lie_inner_Z2_Y_ne_zero`,
  `Papers.arxiv_2012_11054.r2Su2Lie_isIsometricLieIsomorphic_iff`.
* `Papers.arxiv_2012_11054.r2Sl2Gram`, `Papers.arxiv_2012_11054.r2Sl2Lie`,
  `Papers.arxiv_2012_11054.r2Sl2Basis`, `Papers.arxiv_2012_11054.r2Sl2ToGrsEquiv`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_inner_Z1_X_ne_zero`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_inner_Z2_Y_ne_zero`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_isIsometricLieIsomorphic_iff`.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 5.2.1: `L59Raw`, `l59Gram`, `l59Lie`,
  `l59Lie_lowerCentralSeries_two_ne_bot`, `l59Lie_lowerCentralSeries_three_eq_bot`,
  `l59ToGrsEquiv`, `l59Lie_isIsometricLieIsomorphic_iff`.
* Section 5.2.2 and Remark 5.2: `AbelianPlane`, `SU2Lie`, `r2Su2Lie`, `r2Sl2Lie`,
  `r2Su2Lie_inner_Z1_X_ne_zero`, `r2Su2Lie_inner_Z2_Y_ne_zero`,
  `r2Sl2Lie_inner_Z1_X_ne_zero`, `r2Sl2Lie_inner_Z2_Y_ne_zero`,
  `r2Su2Lie_isIsometricLieIsomorphic_iff`, `r2Sl2Lie_isIsometricLieIsomorphic_iff`.

## Formalization Notes

None in this module (Table 3 errata are formalized in
`Papers/arxiv_2012_11054/HigherCenterClassification.lean`).
-/

public section

open Module TauCeti TauCeti.Lie Manifold
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2012_11054

section PrivateHelpers

private lemma grsA4_eq (r s : ℝ) : grsA4 r s = (s ^ 2 - r ^ 2) / s := rfl

private theorem lie_right_eq_zero_of_mem_center {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (x : L) : ⁅x, z⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz x

private theorem lie_left_eq_zero_of_mem_center {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (x : L) : ⁅z, x⁆ = 0 := by
  rw [← lie_skew z x, lie_right_eq_zero_of_mem_center hz x, neg_zero]

private def mkOrthonormalBasisFin5 {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) {v : Fin 5 → L} (hon : Orthonormal ℝ v) :
    OrthonormalBasis (Fin 5) ℝ L :=
  OrthonormalBasis.mk hon
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, h5])).ge

@[simp]
private theorem mkOrthonormalBasisFin5_apply {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) {v : Fin 5 → L} (hon : Orthonormal ℝ v) (i : Fin 5) :
    mkOrthonormalBasisFin5 h5 hon i = v i := by
  rw [mkOrthonormalBasisFin5, OrthonormalBasis.coe_mk]

private lemma posDef_of_sum_squares {G : Matrix (Fin 5) (Fin 5) ℝ}
    (hsym : Gᵀ = G) {c₀ c₃ c₄ a b : ℝ} (hc₀ : 0 < c₀) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hquad : ∀ x : Fin 5 → ℝ, star x ⬝ᵥ (G *ᵥ x) =
      c₀ * x 0 ^ 2 + (x 1 + a * x 3) ^ 2 + c₃ * x 3 ^ 2 +
        (x 2 + b * x 4) ^ 2 + c₄ * x 4 ^ 2) :
    G.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  by_contra hle
  push Not at hle
  rw [hquad] at hle
  have ht0 : 0 ≤ c₀ * x 0 ^ 2 := mul_nonneg hc₀.le (sq_nonneg _)
  have ht1 : 0 ≤ (x 1 + a * x 3) ^ 2 := sq_nonneg _
  have ht2 : 0 ≤ c₃ * x 3 ^ 2 := mul_nonneg hc₃.le (sq_nonneg _)
  have ht3 : 0 ≤ (x 2 + b * x 4) ^ 2 := sq_nonneg _
  have ht4 : 0 ≤ c₄ * x 4 ^ 2 := mul_nonneg hc₄.le (sq_nonneg _)
  have hx0 : x 0 = 0 := by
    have : c₀ * x 0 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hc₀.ne')
  have hx3 : x 3 = 0 := by
    have : c₃ * x 3 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hc₃.ne')
  have hx4 : x 4 = 0 := by
    have : c₄ * x 4 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hc₄.ne')
  have hx1 : x 1 = 0 := by
    have : (x 1 + a * x 3) ^ 2 = 0 := by linarith
    have h1 := sq_eq_zero_iff.mp this
    rwa [hx3, mul_zero, add_zero] at h1
  have hx2 : x 2 = 0 := by
    have : (x 2 + b * x 4) ^ 2 = 0 := by linarith
    have h2 := sq_eq_zero_iff.mp this
    rwa [hx4, mul_zero, add_zero] at h2
  apply hx
  ext k
  fin_cases k <;> assumption

end PrivateHelpers

/-! ### 1. Section 5.2.1: The 3-Step Nilpotent Family `(L_{5,9}, \langle\cdot,\cdot\rangle_r)` -/

section L59Model

/-- Raw `5`-dimensional real Lie algebra `L_{5,9}` with canonical basis `{E, Z₁, Z₂, X, Y}` and
non-zero brackets `[X, E] = Z₁`, `[Y, E] = Z₂`, `[X, Y] = E`. -/
@[ext]
structure L59Raw : Type where
  /-- Coordinate representation in `{E, Z₁, Z₂, X, Y}`. -/
  toFun : Fin 5 → ℝ

namespace L59Raw

@[simp]
theorem mk_toFun (f : Fin 5 → ℝ) : (⟨f⟩ : L59Raw).toFun = f := rfl

instance instAdd : Add L59Raw := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
instance instZero : Zero L59Raw := ⟨⟨0⟩⟩
instance instNeg : Neg L59Raw := ⟨fun u ↦ ⟨-u.toFun⟩⟩
instance instSMul : SMul ℝ L59Raw := ⟨fun c u ↦ ⟨c • u.toFun⟩⟩

@[simp] private theorem add_toFun (u v : L59Raw) (k : Fin 5) :
    (u + v).toFun k = u.toFun k + v.toFun k := rfl
@[simp] private theorem zero_toFun (k : Fin 5) : (0 : L59Raw).toFun k = 0 := rfl
@[simp] private theorem neg_toFun (u : L59Raw) (k : Fin 5) : (-u).toFun k = -u.toFun k := rfl
@[simp] private theorem smul_toFun (c : ℝ) (u : L59Raw) (k : Fin 5) :
    (c • u).toFun k = c * u.toFun k := rfl

instance instAddCommGroup : AddCommGroup L59Raw where
  add_assoc u v w := by ext k; exact add_assoc _ _ _
  zero_add u := by ext k; exact zero_add _
  add_zero u := by ext k; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext k; exact neg_add_cancel _
  add_comm u v := by ext k; exact add_comm _ _

instance instModule : Module ℝ L59Raw where
  one_smul u := by ext k; exact one_mul _
  mul_smul a b u := by ext k; exact mul_assoc _ _ _
  smul_zero a := by ext k; exact mul_zero _
  smul_add a u v := by ext k; exact mul_add _ _ _
  add_smul a b u := by ext k; exact add_mul _ _ _
  zero_smul u := by ext k; exact zero_mul _

/-- Lie bracket on `L59Raw` matching `\eqref{LieBracket-L59}`. -/
@[expose] def bracket (u v : L59Raw) : L59Raw :=
  ⟨![u.toFun 3 * v.toFun 4 - u.toFun 4 * v.toFun 3,
     u.toFun 3 * v.toFun 0 - u.toFun 0 * v.toFun 3,
     u.toFun 4 * v.toFun 0 - u.toFun 0 * v.toFun 4,
     0, 0]⟩

@[simp] private theorem bracket_toFun (u v : L59Raw) :
    (bracket u v).toFun =
      ![u.toFun 3 * v.toFun 4 - u.toFun 4 * v.toFun 3,
        u.toFun 3 * v.toFun 0 - u.toFun 0 * v.toFun 3,
        u.toFun 4 * v.toFun 0 - u.toFun 0 * v.toFun 4,
        0, 0] := rfl

instance instLieRing : LieRing L59Raw where
  bracket := bracket
  add_lie u v w := by
    ext k
    change (bracket (u + v) w).toFun k = (bracket u w).toFun k + (bracket v w).toFun k
    fin_cases k <;> simp only [bracket_toFun, add_toFun, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  lie_add u v w := by
    ext k
    change (bracket u (v + w)).toFun k = (bracket u v).toFun k + (bracket u w).toFun k
    fin_cases k <;> simp only [bracket_toFun, add_toFun, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  lie_self u := by
    ext k; change (bracket u u).toFun k = (0 : L59Raw).toFun k
    fin_cases k <;> simp only [bracket_toFun, zero_toFun, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  leibniz_lie u v w := by
    ext k
    change (bracket u (bracket v w)).toFun k =
      (bracket (bracket u v) w).toFun k + (bracket v (bracket u w)).toFun k
    fin_cases k <;> simp only [bracket_toFun, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

instance instLieAlgebra : LieAlgebra ℝ L59Raw where
  lie_smul c u v := by
    ext k; change (bracket u (c • v)).toFun k = c * (bracket u v).toFun k
    fin_cases k <;> simp only [bracket_toFun, smul_toFun, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Coordinate linear equivalence `L59Raw ≃ₗ[ℝ] (Fin 5 → ℝ)`. -/
@[expose] def linearEquivFun : L59Raw ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := L59Raw.toFun; invFun := L59Raw.mk
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Canonical basis `{E, Z₁, Z₂, X, Y}` of `L59Raw`. -/
@[expose] def basis : Module.Basis (Fin 5) ℝ L59Raw :=
  (Pi.basisFun ℝ (Fin 5)).map linearEquivFun.symm

@[simp] theorem basis_toFun (i : Fin 5) : (basis i).toFun = Pi.single i (1 : ℝ) := by
  simp [basis, linearEquivFun]

theorem equivFun_basis (u : L59Raw) : basis.equivFun u = u.toFun := by
  ext k; simp [basis, linearEquivFun]

end L59Raw

/-- Diagonal Gram matrix `diag(r^2, r^4, r^4, 1, 1)` of `(L_{5,9}, \langle\cdot,\cdot\rangle_r)`
in the basis `{E, Z₁, Z₂, X, Y}`. -/
@[expose] def l59Gram (r : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![r ^ 2, r ^ 4, r ^ 4, 1, 1]

theorem l59Gram_eq (r : ℝ) : l59Gram r = Matrix.diagonal ![r ^ 2, r ^ 4, r ^ 4, 1, 1] := rfl

/-- Positive definiteness of `l59Gram r` for `r > 0`. -/
theorem l59Gram_posDef {r : ℝ} (hr : 0 < r) : (l59Gram r).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [pow_pos hr]

/-- The `5`-dimensional metric Lie algebra `(L_{5,9}, \langle\cdot,\cdot\rangle_r)` for `r > 0`. -/
abbrev l59Lie (r : ℝ) (hr : 0 < r) : Type :=
  GramLieAlgebra 5 L59Raw L59Raw.basis (l59Gram r) (l59Gram_posDef hr)

/-- Canonical basis `{E, Z₁, Z₂, X, Y}` of `l59Lie r hr`. -/
@[expose] def l59Basis (r : ℝ) (hr : 0 < r) : Module.Basis (Fin 5) ℝ (l59Lie r hr) :=
  GramLieAlgebra.basis

@[simp] theorem l59Basis_toLie (r : ℝ) (hr : 0 < r) (i : Fin 5) :
    (l59Basis r hr i).toLie.toFun = Pi.single i (1 : ℝ) := by
  rw [l59Basis, GramLieAlgebra.toLie_basis, L59Raw.basis_toFun]

theorem l59Basis_equivFun (r : ℝ) (hr : 0 < r) (u : l59Lie r hr) :
    (l59Basis r hr).equivFun u = u.toLie.toFun := by
  ext k; rfl

theorem l59Lie_finrank (r : ℝ) (hr : 0 < r) : Module.finrank ℝ (l59Lie r hr) = 5 :=
  GramLieAlgebra.finrank

theorem l59Lie_inner_basis {r : ℝ} (hr : 0 < r) (i j : Fin 5) :
    ⟪l59Basis r hr i, l59Basis r hr j⟫ = l59Gram r i j :=
  GramLieAlgebra.inner_basis i j

theorem l59Lie_inner_eq {r : ℝ} (hr : 0 < r) (u v : l59Lie r hr) :
    ⟪u, v⟫ = r ^ 2 * (u.toLie.toFun 0 * v.toLie.toFun 0) +
      r ^ 4 * (u.toLie.toFun 1 * v.toLie.toFun 1) +
      r ^ 4 * (u.toLie.toFun 2 * v.toLie.toFun 2) +
      u.toLie.toFun 3 * v.toLie.toFun 3 + u.toLie.toFun 4 * v.toLie.toFun 4 := by
  rw [GramLieAlgebra.inner_eq_dotProduct]
  simp_rw [L59Raw.equivFun_basis]
  change u.toLie.toFun ⬝ᵥ (Matrix.diagonal ![r ^ 2, r ^ 4, r ^ 4, 1, 1] *ᵥ v.toLie.toFun) = _
  rw [dotProduct, Fin.sum_univ_five]
  simp only [Matrix.mulVec_diagonal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem l59Lie_bracket_toLie {r : ℝ} {hr : 0 < r} (u v : l59Lie r hr) :
    ⁅u, v⁆.toLie = L59Raw.bracket u.toLie v.toLie := rfl

theorem l59Basis_lie_3_0 {r : ℝ} (hr : 0 < r) :
    ⁅l59Basis r hr 3, l59Basis r hr 0⁆ = l59Basis r hr 1 := by
  apply (l59Basis r hr).repr.injective; ext k
  change (L59Raw.basis.equivFun ⁅l59Basis r hr 3, l59Basis r hr 0⁆.toLie) k =
    (L59Raw.basis.equivFun (l59Basis r hr 1).toLie) k
  rw [L59Raw.equivFun_basis, L59Raw.equivFun_basis, l59Lie_bracket_toLie,
    L59Raw.bracket_toFun, l59Basis_toLie, l59Basis_toLie, l59Basis_toLie]
  fin_cases k <;> simp

theorem l59Basis_lie_4_0 {r : ℝ} (hr : 0 < r) :
    ⁅l59Basis r hr 4, l59Basis r hr 0⁆ = l59Basis r hr 2 := by
  apply (l59Basis r hr).repr.injective; ext k
  change (L59Raw.basis.equivFun ⁅l59Basis r hr 4, l59Basis r hr 0⁆.toLie) k =
    (L59Raw.basis.equivFun (l59Basis r hr 2).toLie) k
  rw [L59Raw.equivFun_basis, L59Raw.equivFun_basis, l59Lie_bracket_toLie,
    L59Raw.bracket_toFun, l59Basis_toLie, l59Basis_toLie, l59Basis_toLie]
  fin_cases k <;> simp

theorem l59Basis_lie_3_4 {r : ℝ} (hr : 0 < r) :
    ⁅l59Basis r hr 3, l59Basis r hr 4⁆ = l59Basis r hr 0 := by
  apply (l59Basis r hr).repr.injective; ext k
  change (L59Raw.basis.equivFun ⁅l59Basis r hr 3, l59Basis r hr 4⁆.toLie) k =
    (L59Raw.basis.equivFun (l59Basis r hr 0).toLie) k
  rw [L59Raw.equivFun_basis, L59Raw.equivFun_basis, l59Lie_bracket_toLie,
    L59Raw.bracket_toFun, l59Basis_toLie, l59Basis_toLie, l59Basis_toLie]
  fin_cases k <;> simp

theorem l59Basis_mem_center {r : ℝ} (hr : 0 < r) (i : Fin 5) (hi : i = 1 ∨ i = 2) :
    l59Basis r hr i ∈ LieAlgebra.center ℝ (l59Lie r hr) := by
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]; intro x
  apply (l59Basis r hr).repr.injective; ext k
  change (L59Raw.basis.equivFun ⁅x, l59Basis r hr i⁆.toLie) k = 0
  rw [L59Raw.equivFun_basis, l59Lie_bracket_toLie, L59Raw.bracket_toFun, l59Basis_toLie]
  rcases hi with rfl | rfl <;> fin_cases k <;> simp

/-- Step 2 of the lower central series of `l59Lie r hr` is nonzero (`Z₁ ∈ γ₂(L)`). -/
theorem l59Lie_lowerCentralSeries_two_ne_bot (r : ℝ) (hr : 0 < r) :
    LieModule.lowerCentralSeries ℝ (l59Lie r hr) (l59Lie r hr) 2 ≠ ⊥ := by
  intro hbot
  have hmem : l59Basis r hr 1 ∈ LieModule.lowerCentralSeries ℝ (l59Lie r hr) (l59Lie r hr) 2 := by
    rw [← l59Basis_lie_3_0 hr, ← l59Basis_lie_3_4 hr]
    rw [show (2 : ℕ) = 1 + 1 by rfl, LieModule.lowerCentralSeries_succ]
    refine LieSubmodule.lie_mem_lie (by trivial) ?_
    rw [show (1 : ℕ) = 0 + 1 by rfl, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (by trivial) (by trivial)
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact (l59Basis r hr).ne_zero 1 hmem

/-- Step 3 of the lower central series of `l59Lie r hr` vanishes, proving 3-step nilpotency. -/
theorem l59Lie_lowerCentralSeries_three_eq_bot (r : ℝ) (hr : 0 < r) :
    LieModule.lowerCentralSeries ℝ (l59Lie r hr) (l59Lie r hr) 3 = ⊥ := by
  let S₁ : Submodule ℝ (l59Lie r hr) :=
    { carrier := {u | u.toLie.toFun 3 = 0 ∧ u.toLie.toFun 4 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ⟨ha3, ha4⟩ ⟨hb3, hb4⟩ ↦ by
        change (a.toLie + b.toLie).toFun 3 = 0 ∧ (a.toLie + b.toLie).toFun 4 = 0
        simp [ha3, ha4, hb3, hb4]
      smul_mem' := fun c {a} ⟨ha3, ha4⟩ ↦ by
        change (c • a.toLie).toFun 3 = 0 ∧ (c • a.toLie).toFun 4 = 0
        simp [ha3, ha4] }
  let S₂ : Submodule ℝ (l59Lie r hr) :=
    { carrier := {u | u.toLie.toFun 0 = 0 ∧ u.toLie.toFun 3 = 0 ∧ u.toLie.toFun 4 = 0}
      zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun {a b} ⟨ha0, ha3, ha4⟩ ⟨hb0, hb3, hb4⟩ ↦ by
        change (a.toLie + b.toLie).toFun 0 = 0 ∧ (a.toLie + b.toLie).toFun 3 = 0 ∧
          (a.toLie + b.toLie).toFun 4 = 0
        simp [ha0, ha3, ha4, hb0, hb3, hb4]
      smul_mem' := fun c {a} ⟨ha0, ha3, ha4⟩ ↦ by
        change (c • a.toLie).toFun 0 = 0 ∧ (c • a.toLie).toFun 3 = 0 ∧
          (c • a.toLie).toFun 4 = 0
        simp [ha0, ha3, ha4] }
  have h1 : (LieModule.lowerCentralSeries ℝ (l59Lie r hr) (l59Lie r hr) 1).toSubmodule ≤ S₁ := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨a, _, b, _, rfl⟩
    change (L59Raw.bracket a.toLie b.toLie).toFun 3 = 0 ∧
      (L59Raw.bracket a.toLie b.toLie).toFun 4 = 0
    simp
  have h2 : (LieModule.lowerCentralSeries ℝ (l59Lie r hr) (l59Lie r hr) 2).toSubmodule ≤ S₂ := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨a, _, b, hb, rfl⟩
    obtain ⟨hb3, hb4⟩ := h1 hb
    change (L59Raw.bracket a.toLie b.toLie).toFun 0 = 0 ∧
      (L59Raw.bracket a.toLie b.toLie).toFun 3 = 0 ∧
      (L59Raw.bracket a.toLie b.toLie).toFun 4 = 0
    simp [hb3, hb4]
  rw [eq_bot_iff, ← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.bot_toSubmodule,
    show (3 : ℕ) = 2 + 1 by rfl, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨a, _, b, hb, rfl⟩
  obtain ⟨hb0, hb3, hb4⟩ := h2 hb
  rw [SetLike.mem_coe, Submodule.mem_bot]
  apply (l59Basis r hr).repr.injective; ext k
  change (L59Raw.basis.equivFun ⁅a, b⁆.toLie) k = 0
  rw [L59Raw.equivFun_basis, l59Lie_bracket_toLie, L59Raw.bracket_toFun]
  fin_cases k <;> simp [hb0, hb3, hb4]

/-- `l59Lie r hr` is nilpotent (`LieRing.IsNilpotent`). -/
theorem l59Lie_isNilpotent (r : ℝ) (hr : 0 < r) : LieRing.IsNilpotent (l59Lie r hr) :=
  (LieModule.isNilpotent_iff ℝ (l59Lie r hr) (l59Lie r hr)).mpr
    ⟨3, l59Lie_lowerCentralSeries_three_eq_bot r hr⟩

private noncomputable def l59Onb (r : ℝ) (hr : 0 < r) :
    OrthonormalBasis (Fin 5) ℝ (l59Lie r hr) :=
  mkOrthonormalBasisFin5 (l59Lie_finrank r hr) (v := ![
    (1 / r) • l59Basis r hr 0,
    (-(1 / r ^ 2)) • l59Basis r hr 1,
    (-(1 / r ^ 2)) • l59Basis r hr 2,
    l59Basis r hr 3,
    l59Basis r hr 4]) (by
    rw [orthonormal_iff_ite]; intro i j
    have hr0 : r ≠ 0 := hr.ne'
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        real_inner_smul_left, real_inner_smul_right, l59Lie_inner_basis, l59Gram_eq,
        Matrix.diagonal_apply, one_div]
    all_goals field_simp [hr0]
    all_goals ring)

/-- Explicit isometric Lie equivalence `l59Lie r hr ≃ₗᵢ[ℝ] grsLie r r` corresponding to
`{E = r ξ, Z₁ = -r² z₁, Z₂ = -r² z₂, X = x, Y = y}`. -/
def l59ToGrsEquiv (r : ℝ) (hr : 0 < r) : l59Lie r hr ≃ₗᵢ[ℝ] grsLie r r :=
  isIsometricLieEquivGrsOfBasis (l59Onb r hr)

theorem l59ToGrsEquiv_isIsometricLieEquiv (r : ℝ) (hr : 0 < r) :
    IsIsometricLieEquiv (l59ToGrsEquiv r hr) := by
  have hr0 : r ≠ 0 := hr.ne'
  refine isIsometricLieEquiv_grsOfBasis (l59Onb r hr) ?_ ?_ ?_ ?_ ?_
  · rw [l59Onb, mkOrthonormalBasisFin5_apply]
    exact (LieAlgebra.center ℝ _).smul_mem _ (l59Basis_mem_center hr 1 (Or.inl rfl))
  · rw [l59Onb, mkOrthonormalBasisFin5_apply]
    exact (LieAlgebra.center ℝ _).smul_mem _ (l59Basis_mem_center hr 2 (Or.inr rfl))
  · simp only [l59Onb, mkOrthonormalBasisFin5_apply, Matrix.cons_val_zero,
      Matrix.cons_val, smul_lie, ← lie_skew (l59Basis r hr 0), l59Basis_lie_3_0 hr, grsA4_eq,
      sub_self, zero_div, zero_smul, add_zero]
    rw [smul_neg, smul_smul, ← neg_smul]; congr 1; field_simp [hr0]
  · simp only [l59Onb, mkOrthonormalBasisFin5_apply, Matrix.cons_val_zero,
      Matrix.cons_val, smul_lie, ← lie_skew (l59Basis r hr 0), l59Basis_lie_4_0 hr, grsA4_eq,
      sub_self, zero_div, zero_smul, sub_zero]
    rw [smul_neg, smul_smul, ← neg_smul]; congr 1; field_simp [hr0]
  · simp only [l59Onb, mkOrthonormalBasisFin5_apply, Matrix.cons_val_zero, Matrix.cons_val]
    rw [l59Basis_lie_3_4 hr, smul_smul, show r * (1 / r) = 1 by field_simp [hr0], one_smul]

theorem l59ToGrsEquiv_symm_basis (r : ℝ) (hr : 0 < r) :
    (l59ToGrsEquiv r hr).symm (grsBasis r r 0) = (1 / r) • l59Basis r hr 0 ∧
    (l59ToGrsEquiv r hr).symm (grsBasis r r 1) = (-(1 / r ^ 2)) • l59Basis r hr 1 ∧
    (l59ToGrsEquiv r hr).symm (grsBasis r r 2) = (-(1 / r ^ 2)) • l59Basis r hr 2 ∧
    (l59ToGrsEquiv r hr).symm (grsBasis r r 3) = l59Basis r hr 3 ∧
    (l59ToGrsEquiv r hr).symm (grsBasis r r 4) = l59Basis r hr 4 := by
  have h : ∀ i : Fin 5, (l59ToGrsEquiv r hr).symm (grsBasis r r i) = l59Onb r hr i := fun i ↦ by
    apply (l59ToGrsEquiv r hr).injective
    rw [(l59ToGrsEquiv r hr).apply_symm_apply]
    exact (isIsometricLieEquivGrsOfBasis_apply (l59Onb r hr) i).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [h, l59Onb, mkOrthonormalBasisFin5_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem l59ToGrsEquiv_basis (r : ℝ) (hr : 0 < r) :
    l59ToGrsEquiv r hr (l59Basis r hr 0) = r • grsBasis r r 0 ∧
    l59ToGrsEquiv r hr (l59Basis r hr 1) = (-(r ^ 2)) • grsBasis r r 1 ∧
    l59ToGrsEquiv r hr (l59Basis r hr 2) = (-(r ^ 2)) • grsBasis r r 2 ∧
    l59ToGrsEquiv r hr (l59Basis r hr 3) = grsBasis r r 3 ∧
    l59ToGrsEquiv r hr (l59Basis r hr 4) = grsBasis r r 4 := by
  have hr0 : r ≠ 0 := hr.ne'
  obtain ⟨h0, h1, h2, h3, h4⟩ := l59ToGrsEquiv_symm_basis r hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (l59ToGrsEquiv r hr).symm.injective
    rw [(l59ToGrsEquiv r hr).symm_apply_apply, map_smul, h0, smul_smul,
      show r * (1 / r) = 1 by field_simp [hr0], one_smul]
  · apply (l59ToGrsEquiv r hr).symm.injective
    rw [(l59ToGrsEquiv r hr).symm_apply_apply, map_smul, h1, smul_smul,
      show -(r ^ 2) * -(1 / r ^ 2) = 1 by field_simp [hr0], one_smul]
  · apply (l59ToGrsEquiv r hr).symm.injective
    rw [(l59ToGrsEquiv r hr).symm_apply_apply, map_smul, h2, smul_smul,
      show -(r ^ 2) * -(1 / r ^ 2) = 1 by field_simp [hr0], one_smul]
  · apply (l59ToGrsEquiv r hr).symm.injective
    rw [(l59ToGrsEquiv r hr).symm_apply_apply, h3]
  · apply (l59ToGrsEquiv r hr).symm.injective
    rw [(l59ToGrsEquiv r hr).symm_apply_apply, h4]

/-- Coordinate formula for `l59ToGrsEquiv r hr` in the canonical basis of `grsLie r r`. -/
theorem l59ToGrsEquiv_coord (r : ℝ) (hr : 0 < r) (u : l59Lie r hr) :
    (l59ToGrsEquiv r hr u).toLie.toFun =
      ![r * u.toLie.toFun 0, -(r ^ 2) * u.toLie.toFun 1, -(r ^ 2) * u.toLie.toFun 2,
        u.toLie.toFun 3, u.toLie.toFun 4] := by
  have hu : u = ∑ i : Fin 5, u.toLie.toFun i • l59Basis r hr i := by
    simpa only [l59Basis_equivFun] using ((l59Basis r hr).sum_equivFun u).symm
  obtain ⟨h0, h1, h2, h3, h4⟩ := l59ToGrsEquiv_basis r hr
  have hφu : l59ToGrsEquiv r hr u =
      (r * u.toLie.toFun 0) • grsBasis r r 0 +
      (-(r ^ 2) * u.toLie.toFun 1) • grsBasis r r 1 +
      (-(r ^ 2) * u.toLie.toFun 2) • grsBasis r r 2 +
      u.toLie.toFun 3 • grsBasis r r 3 +
      u.toLie.toFun 4 • grsBasis r r 4 := by
    conv_lhs => rw [hu, map_sum, Fin.sum_univ_five]
    simp only [map_smul, h0, h1, h2, h3, h4, smul_smul]
    module
  ext k
  rw [← grsLie_inner_basis r r k, hφu]
  simp only [inner_add_right, real_inner_smul_right, grsLie_inner_basis, grsBasis_toLie]
  fin_cases k <;> simp

theorem l59Lie_isIsometricLieIsomorphic_grsLie (r : ℝ) (hr : 0 < r) :
    IsIsometricLieIsomorphic (l59Lie r hr) (grsLie r r) :=
  ⟨l59ToGrsEquiv r hr, l59ToGrsEquiv_isIsometricLieEquiv r hr⟩

/-- Pairwise non-isometry of `(L_{5,9}, \langle\cdot,\cdot\rangle_r)` across `r > 0`. -/
theorem l59Lie_isIsometricLieIsomorphic_iff {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    IsIsometricLieIsomorphic (l59Lie r hr) (l59Lie r' hr') ↔ r = r' := by
  constructor
  · intro h
    have hgrs := (l59Lie_isIsometricLieIsomorphic_grsLie r hr).symm.trans
      (h.trans (l59Lie_isIsometricLieIsomorphic_grsLie r' hr'))
    exact ((grsLie_isIsometricLieIsomorphic_iff hr hr hr' hr').mp hgrs).1
  · rintro rfl; exact IsIsometricLieIsomorphic.refl _

end L59Model

/-! ### 2. Section 5.2.2 (Part A):
`(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})` -/

section R2Su2Model

open scoped ContDiff Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Two-dimensional abelian real Lie algebra `ℝ²` with trivial Lie bracket. -/
@[ext]
structure AbelianPlane : Type where
  /-- Coordinate vector in `Fin 2 → ℝ`. -/
  toFun : Fin 2 → ℝ

namespace AbelianPlane

@[simp] theorem mk_toFun (f : Fin 2 → ℝ) : (⟨f⟩ : AbelianPlane).toFun = f := rfl

instance instAdd : Add AbelianPlane := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
instance instZero : Zero AbelianPlane := ⟨⟨0⟩⟩
instance instNeg : Neg AbelianPlane := ⟨fun u ↦ ⟨-u.toFun⟩⟩
instance instSMul : SMul ℝ AbelianPlane := ⟨fun c u ↦ ⟨c • u.toFun⟩⟩

@[simp] private theorem add_toFun (u v : AbelianPlane) (k : Fin 2) :
    (u + v).toFun k = u.toFun k + v.toFun k := rfl
@[simp] private theorem zero_toFun (k : Fin 2) : (0 : AbelianPlane).toFun k = 0 := rfl
@[simp] private theorem neg_toFun (u : AbelianPlane) (k : Fin 2) : (-u).toFun k = -u.toFun k := rfl
@[simp] private theorem smul_toFun (c : ℝ) (u : AbelianPlane) (k : Fin 2) :
    (c • u).toFun k = c * u.toFun k := rfl

instance instAddCommGroup : AddCommGroup AbelianPlane where
  add_assoc u v w := by ext k; exact add_assoc _ _ _
  zero_add u := by ext k; exact zero_add _
  add_zero u := by ext k; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext k; exact neg_add_cancel _
  add_comm u v := by ext k; exact add_comm _ _

instance instModule : Module ℝ AbelianPlane where
  one_smul u := by ext k; exact one_mul _
  mul_smul a b u := by ext k; exact mul_assoc _ _ _
  smul_zero a := by ext k; exact mul_zero _
  smul_add a u v := by ext k; exact mul_add _ _ _
  add_smul a b u := by ext k; exact add_mul _ _ _
  zero_smul u := by ext k; exact zero_mul _

instance instLieRing : LieRing AbelianPlane where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

instance instLieAlgebra : LieAlgebra ℝ AbelianPlane where
  lie_smul _ _ _ := (smul_zero _).symm

@[simp] theorem bracket_eq_zero (u v : AbelianPlane) : ⁅u, v⁆ = 0 := rfl

end AbelianPlane

/-- The native Lie algebra `𝔰𝔲₂` of `SU(2)` from `TauCeti.RepresentationTheory.SU2.LieAlgebra`. -/
abbrev SU2Lie : Type :=
  lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (GLSpecialUnitary (Fin 2) ℂ)

/-- Standard basis element `E` of `𝔰𝔲₂` satisfying `[E, X] = Y`, `[X, Y] = E`, `[Y, E] = X`. -/
def su2E : SU2Lie := (-(1 / 2 : ℝ)) • TauCeti.SU2.pauliLieAlgebraEquiv ![1, 0, 0]
/-- Standard basis element `X` of `𝔰𝔲₂`. -/
def su2X : SU2Lie := (-(1 / 2 : ℝ)) • TauCeti.SU2.pauliLieAlgebraEquiv ![0, 1, 0]
/-- Standard basis element `Y` of `𝔰𝔲₂`. -/
def su2Y : SU2Lie := (-(1 / 2 : ℝ)) • TauCeti.SU2.pauliLieAlgebraEquiv ![0, 0, 1]

theorem lie_su2E_su2X : ⁅su2E, su2X⁆ = su2Y := by
  simp only [su2E, su2X, su2Y, TauCeti.SU2.lie_pauliLieAlgebraEquiv, ← map_smul, smul_smul]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

theorem lie_su2X_su2Y : ⁅su2X, su2Y⁆ = su2E := by
  simp only [su2E, su2X, su2Y, TauCeti.SU2.lie_pauliLieAlgebraEquiv, ← map_smul, smul_smul]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

theorem lie_su2Y_su2E : ⁅su2Y, su2E⁆ = su2X := by
  simp only [su2E, su2X, su2Y, TauCeti.SU2.lie_pauliLieAlgebraEquiv, ← map_smul, smul_smul]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

/-- Coordinate linear equivalence `(Fin 5 → ℝ) ≃ₗ[ℝ] (AbelianPlane × SU2Lie)` sending
`(c₀, c₁, c₂, c₃, c₄)` to `c₀ E + c₁ Z₁ + c₂ Z₂ + c₃ X + c₄ Y`. -/
@[expose] def r2Su2EquivFun : (Fin 5 → ℝ) ≃ₗ[ℝ] (AbelianPlane × SU2Lie) where
  toFun c :=
    (⟨![c 1, c 2]⟩,
      TauCeti.SU2.pauliLieAlgebraEquiv ![-(1 / 2) * c 0, -(1 / 2) * c 3, -(1 / 2) * c 4])
  invFun u :=
    let w := TauCeti.SU2.pauliLieAlgebraEquiv.symm u.2
    ![-(2 * w 0), u.1.toFun 0, u.1.toFun 1, -(2 * w 1), -(2 * w 2)]
  map_add' a b := by
    apply Prod.ext
    · ext k; fin_cases k <;> rfl
    · simp only [Prod.snd_add, ← map_add]; congr 1; ext i; fin_cases i <;> simp [mul_add]
  map_smul' c a := by
    apply Prod.ext
    · ext k; fin_cases k <;> rfl
    · change TauCeti.SU2.pauliLieAlgebraEquiv _ = c • TauCeti.SU2.pauliLieAlgebraEquiv _
      rw [← map_smul]
      exact congrArg TauCeti.SU2.pauliLieAlgebraEquiv (by ext i; fin_cases i <;> simp <;> ring)
  left_inv c := by
    ext k
    simp only [LinearEquiv.symm_apply_apply]
    fin_cases k <;> simp
  right_inv u := by
    apply Prod.ext
    · ext k; fin_cases k <;> rfl
    · dsimp only
      conv_rhs => rw [← TauCeti.SU2.pauliLieAlgebraEquiv.apply_symm_apply u.2]
      change TauCeti.SU2.pauliLieAlgebraEquiv _ = TauCeti.SU2.pauliLieAlgebraEquiv _
      congr 1; ext i; fin_cases i <;> simp

/-- Canonical basis `{E, Z₁, Z₂, X, Y}` of `AbelianPlane × SU2Lie`. -/
@[expose] def r2Su2ProdBasis : Module.Basis (Fin 5) ℝ (AbelianPlane × SU2Lie) :=
  (Pi.basisFun ℝ (Fin 5)).map r2Su2EquivFun

@[simp] theorem r2Su2ProdBasis_0 : r2Su2ProdBasis 0 = (0, su2E) := by
  simp only [r2Su2ProdBasis, Module.Basis.map_apply, Pi.basisFun_apply, r2Su2EquivFun,
    LinearEquiv.coe_mk]
  refine Prod.ext (by ext k; fin_cases k <;> rfl) ?_
  simp only [su2E, ← map_smul]
  exact congrArg TauCeti.SU2.pauliLieAlgebraEquiv (by ext i; fin_cases i <;> simp)

@[simp] theorem r2Su2ProdBasis_1 : r2Su2ProdBasis 1 = (⟨![1, 0]⟩, 0) := by
  simp only [r2Su2ProdBasis, Module.Basis.map_apply, Pi.basisFun_apply, r2Su2EquivFun,
    LinearEquiv.coe_mk]
  refine Prod.ext (by ext k; fin_cases k <;> rfl) ?_
  rw [← TauCeti.SU2.pauliLieAlgebraEquiv.map_zero]
  exact congrArg TauCeti.SU2.pauliLieAlgebraEquiv (by ext i; fin_cases i <;> simp)

@[simp] theorem r2Su2ProdBasis_2 : r2Su2ProdBasis 2 = (⟨![0, 1]⟩, 0) := by
  simp only [r2Su2ProdBasis, Module.Basis.map_apply, Pi.basisFun_apply, r2Su2EquivFun,
    LinearEquiv.coe_mk]
  refine Prod.ext (by ext k; fin_cases k <;> rfl) ?_
  rw [← TauCeti.SU2.pauliLieAlgebraEquiv.map_zero]
  exact congrArg TauCeti.SU2.pauliLieAlgebraEquiv (by ext i; fin_cases i <;> simp)

@[simp] theorem r2Su2ProdBasis_3 : r2Su2ProdBasis 3 = (0, su2X) := by
  simp only [r2Su2ProdBasis, Module.Basis.map_apply, Pi.basisFun_apply, r2Su2EquivFun,
    LinearEquiv.coe_mk]
  refine Prod.ext (by ext k; fin_cases k <;> rfl) ?_
  simp only [su2X, ← map_smul]
  exact congrArg TauCeti.SU2.pauliLieAlgebraEquiv (by ext i; fin_cases i <;> simp)

@[simp] theorem r2Su2ProdBasis_4 : r2Su2ProdBasis 4 = (0, su2Y) := by
  simp only [r2Su2ProdBasis, Module.Basis.map_apply, Pi.basisFun_apply, r2Su2EquivFun,
    LinearEquiv.coe_mk]
  refine Prod.ext (by ext k; fin_cases k <;> rfl) ?_
  simp only [su2Y, ← map_smul]
  exact congrArg TauCeti.SU2.pauliLieAlgebraEquiv (by ext i; fin_cases i <;> simp)

theorem r2Su2ProdBasis_equivFun (u : AbelianPlane × SU2Lie) :
    r2Su2ProdBasis.equivFun u = r2Su2EquivFun.symm u := by
  ext k; simp [r2Su2ProdBasis]

/-- Non-diagonal Gram matrix `\langle\cdot,\cdot\rangle_{r,s}` of
`\mathbb{R}^2 \times \mathfrak{su}(2)` in the basis `{E, Z₁, Z₂, X, Y}` (`0 < r < s`). -/
@[expose] def r2Su2Gram (r s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let a4 := grsA4 r s
  let u := r / Real.sqrt (a4 ^ 3 * s)
  let v := (r ^ 2 + a4 ^ 2) / (a4 ^ 3 * s)
  Matrix.of ![![1 / a4 ^ 2, 0, 0, 0, 0],
    ![0, 1, 0, u, 0],
    ![0, 0, 1, 0, -u],
    ![0, u, 0, v, 0],
    ![0, 0, -u, 0, v]]

/-- Positive definiteness of `r2Su2Gram r s` for `0 < r < s`. -/
theorem r2Su2Gram_posDef {r s : ℝ} (hr : 0 < r) (hrs : r < s) : (r2Su2Gram r s).PosDef := by
  have hs : 0 < s := hr.trans hrs
  have ha4 : 0 < grsA4 r s := by rw [grsA4_eq]; exact div_pos (by nlinarith) hs
  have hden : 0 < grsA4 r s ^ 3 * s := mul_pos (pow_pos ha4 3) hs
  have hsqrt : Real.sqrt (grsA4 r s ^ 3 * s) ^ 2 = grsA4 r s ^ 3 * s := Real.sq_sqrt hden.le
  let a4 := grsA4 r s
  let u := r / Real.sqrt (a4 ^ 3 * s)
  let v := (r ^ 2 + a4 ^ 2) / (a4 ^ 3 * s)
  have hvu : v - u ^ 2 = 1 / (a4 * s) := by
    dsimp [a4, u, v]; rw [div_pow, hsqrt]; field_simp [ha4.ne', hs.ne']; ring
  refine posDef_of_sum_squares (by ext i j; fin_cases i <;> fin_cases j <;> simp [r2Su2Gram])
    (div_pos one_pos (pow_pos ha4 2)) (div_pos one_pos (mul_pos ha4 hs))
    (div_pos one_pos (mul_pos ha4 hs)) (a := u) (b := -u) fun x ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_five, r2Su2Gram,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (x 3 ^ 2 + x 4 ^ 2) * hvu

/-- The `5`-dimensional metric Lie algebra
`(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})` for `0 < r < s`. -/
abbrev r2Su2Lie (r s : ℝ) (hr : 0 < r) (hrs : r < s) : Type :=
  GramLieAlgebra 5 (AbelianPlane × SU2Lie) r2Su2ProdBasis (r2Su2Gram r s)
    (r2Su2Gram_posDef hr hrs)

/-- Canonical basis `{E, Z₁, Z₂, X, Y}` of `r2Su2Lie r s hr hrs`. -/
@[expose] def r2Su2Basis (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    Module.Basis (Fin 5) ℝ (r2Su2Lie r s hr hrs) :=
  GramLieAlgebra.basis

theorem r2Su2Basis_equivFun (r s : ℝ) (hr : 0 < r) (hrs : r < s)
    (u : r2Su2Lie r s hr hrs) :
    (r2Su2Basis r s hr hrs).equivFun u = r2Su2ProdBasis.equivFun u.toLie := by
  ext k; rfl

theorem r2Su2Lie_finrank (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    Module.finrank ℝ (r2Su2Lie r s hr hrs) = 5 :=
  GramLieAlgebra.finrank

theorem r2Su2Lie_inner_basis {r s : ℝ} (hr : 0 < r) (hrs : r < s) (i j : Fin 5) :
    ⟪r2Su2Basis r s hr hrs i, r2Su2Basis r s hr hrs j⟫ = r2Su2Gram r s i j :=
  GramLieAlgebra.inner_basis i j

/-- **Remark 5.2 (part 1)**: the factors `ℝ²` and `𝔰𝔲₂` in `r2Su2Lie r s` are not orthogonal
(`⟪Z₁, X⟫ ≠ 0`). -/
theorem r2Su2Lie_inner_Z1_X_ne_zero {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ⟪r2Su2Basis r s hr hrs 1, r2Su2Basis r s hr hrs 3⟫ ≠ 0 := by
  rw [r2Su2Lie_inner_basis hr hrs 1 3]
  have hs : 0 < s := hr.trans hrs
  have ha4 : 0 < grsA4 r s := by rw [grsA4_eq]; exact div_pos (by nlinarith) hs
  have hsqrt_ne : Real.sqrt (grsA4 r s ^ 3 * s) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (pow_pos ha4 3) hs)).ne'
  simp only [r2Su2Gram, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact div_ne_zero hr.ne' hsqrt_ne

/-- **Remark 5.2 (part 2)**: `⟪Z₂, Y⟫ ≠ 0` in `r2Su2Lie r s`. -/
theorem r2Su2Lie_inner_Z2_Y_ne_zero {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ⟪r2Su2Basis r s hr hrs 2, r2Su2Basis r s hr hrs 4⟫ ≠ 0 := by
  rw [r2Su2Lie_inner_basis hr hrs 2 4]
  have hs : 0 < s := hr.trans hrs
  have ha4 : 0 < grsA4 r s := by rw [grsA4_eq]; exact div_pos (by nlinarith) hs
  have hsqrt_ne : Real.sqrt (grsA4 r s ^ 3 * s) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (pow_pos ha4 3) hs)).ne'
  simp only [r2Su2Gram, Matrix.of_apply, Matrix.cons_val]
  exact neg_ne_zero.mpr (div_ne_zero hr.ne' hsqrt_ne)

theorem r2Su2Basis_mem_center {r s : ℝ} (hr : 0 < r) (hrs : r < s) (i : Fin 5)
    (hi : i = 1 ∨ i = 2) :
    r2Su2Basis r s hr hrs i ∈ LieAlgebra.center ℝ (r2Su2Lie r s hr hrs) := by
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]; intro x
  change (GramLieAlgebra.ofLie ⁅x.toLie, r2Su2ProdBasis i⁆ : r2Su2Lie r s hr hrs) = 0
  have hbr : ⁅x.toLie, r2Su2ProdBasis i⁆ = 0 := by
    rcases hi with rfl | rfl
    · rw [r2Su2ProdBasis_1]; apply Prod.ext <;> simp
    · rw [r2Su2ProdBasis_2]; apply Prod.ext <;> simp
  rw [hbr]; rfl

theorem r2Su2Basis_lie_0_3 {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ⁅r2Su2Basis r s hr hrs 0, r2Su2Basis r s hr hrs 3⁆ = r2Su2Basis r s hr hrs 4 := by
  change (GramLieAlgebra.ofLie ⁅r2Su2ProdBasis 0, r2Su2ProdBasis 3⁆ : r2Su2Lie r s hr hrs) =
    GramLieAlgebra.ofLie (r2Su2ProdBasis 4)
  congr 1; rw [r2Su2ProdBasis_0, r2Su2ProdBasis_3, r2Su2ProdBasis_4]
  apply Prod.ext <;> simp [lie_su2E_su2X]

theorem r2Su2Basis_lie_3_4 {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ⁅r2Su2Basis r s hr hrs 3, r2Su2Basis r s hr hrs 4⁆ = r2Su2Basis r s hr hrs 0 := by
  change (GramLieAlgebra.ofLie ⁅r2Su2ProdBasis 3, r2Su2ProdBasis 4⁆ : r2Su2Lie r s hr hrs) =
    GramLieAlgebra.ofLie (r2Su2ProdBasis 0)
  congr 1; rw [r2Su2ProdBasis_3, r2Su2ProdBasis_4, r2Su2ProdBasis_0]
  apply Prod.ext <;> simp [lie_su2X_su2Y]

theorem r2Su2Basis_lie_4_0 {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ⁅r2Su2Basis r s hr hrs 4, r2Su2Basis r s hr hrs 0⁆ = r2Su2Basis r s hr hrs 3 := by
  change (GramLieAlgebra.ofLie ⁅r2Su2ProdBasis 4, r2Su2ProdBasis 0⁆ : r2Su2Lie r s hr hrs) =
    GramLieAlgebra.ofLie (r2Su2ProdBasis 3)
  congr 1; rw [r2Su2ProdBasis_4, r2Su2ProdBasis_0, r2Su2ProdBasis_3]
  apply Prod.ext <;> simp [lie_su2Y_su2E]

private noncomputable def r2Su2Onb (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    OrthonormalBasis (Fin 5) ℝ (r2Su2Lie r s hr hrs) :=
  let a4 := grsA4 r s
  let w := Real.sqrt (a4 * s)
  let b := r2Su2Basis r s hr hrs
  mkOrthonormalBasisFin5 (r2Su2Lie_finrank r s hr hrs) (v := ![
    (-a4) • b 0,
    b 1,
    b 2,
    (r / a4) • b 2 + w • b 4,
    (-(r / a4)) • b 1 + w • b 3]) (by
    have hs : 0 < s := hr.trans hrs
    have ha4 : 0 < grsA4 r s := by rw [grsA4_eq]; exact div_pos (by nlinarith) hs
    have hw_pos : 0 < Real.sqrt (grsA4 r s * s) := Real.sqrt_pos.mpr (mul_pos ha4 hs)
    have hw_sq : Real.sqrt (grsA4 r s * s) ^ 2 = grsA4 r s * s :=
      Real.sq_sqrt (mul_pos ha4 hs).le
    have hsq : Real.sqrt (grsA4 r s ^ 3 * s) = grsA4 r s * Real.sqrt (grsA4 r s * s) := by
      rw [show grsA4 r s ^ 3 * s = grsA4 r s ^ 2 * (grsA4 r s * s) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha4.le]
    rw [orthonormal_iff_ite]; intro i j
    dsimp only [b, a4, w]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        r2Su2Lie_inner_basis, r2Su2Gram, Matrix.of_apply, hsq]
    all_goals field_simp [ha4.ne', hs.ne', hw_pos.ne']
    all_goals first | (rw [hw_sq]; ring) | ring1)

/-- Explicit isometric Lie equivalence `r2Su2Lie r s hr hrs ≃ₗᵢ[ℝ] grsLie r s`. -/
def r2Su2ToGrsEquiv (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    r2Su2Lie r s hr hrs ≃ₗᵢ[ℝ] grsLie r s :=
  isIsometricLieEquivGrsOfBasis (r2Su2Onb r s hr hrs)

theorem r2Su2ToGrsEquiv_isIsometricLieEquiv (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    IsIsometricLieEquiv (r2Su2ToGrsEquiv r s hr hrs) := by
  have hs : 0 < s := hr.trans hrs
  have ha4 : 0 < grsA4 r s := by rw [grsA4_eq]; exact div_pos (by nlinarith) hs
  have hw_sq : Real.sqrt (grsA4 r s * s) ^ 2 = grsA4 r s * s :=
    Real.sq_sqrt (mul_pos ha4 hs).le
  refine isIsometricLieEquiv_grsOfBasis (r2Su2Onb r s hr hrs) ?_ ?_ ?_ ?_ ?_
  · rw [r2Su2Onb, mkOrthonormalBasisFin5_apply]
    exact r2Su2Basis_mem_center hr hrs 1 (Or.inl rfl)
  · rw [r2Su2Onb, mkOrthonormalBasisFin5_apply]
    exact r2Su2Basis_mem_center hr hrs 2 (Or.inr rfl)
  · simp only [r2Su2Onb, mkOrthonormalBasisFin5_apply, Matrix.cons_val_zero,
      Matrix.cons_val, lie_add, smul_lie, lie_smul, lie_right_eq_zero_of_mem_center
        (r2Su2Basis_mem_center hr hrs 2 (Or.inr rfl)), smul_zero, zero_add,
      ← lie_skew (r2Su2Basis r s hr hrs 0), r2Su2Basis_lie_4_0 hr hrs]
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    have hc1 : grsA4 r s * (-(r / grsA4 r s)) = -r := by field_simp [ha4.ne']
    rw [hc1]; module
  · simp only [r2Su2Onb, mkOrthonormalBasisFin5_apply, Matrix.cons_val_zero,
      Matrix.cons_val, lie_add, smul_lie, lie_smul, lie_right_eq_zero_of_mem_center
        (r2Su2Basis_mem_center hr hrs 1 (Or.inl rfl)), smul_zero, zero_add,
      r2Su2Basis_lie_0_3 hr hrs]
    have hc1 : grsA4 r s * (r / grsA4 r s) = r := by field_simp [ha4.ne']
    rw [smul_add, smul_smul, smul_smul, smul_smul, hc1]; module
  · simp only [r2Su2Onb, mkOrthonormalBasisFin5_apply, Matrix.cons_val_zero,
      Matrix.cons_val, add_lie, lie_add, smul_lie, lie_smul,
      lie_left_eq_zero_of_mem_center (r2Su2Basis_mem_center hr hrs 2 (Or.inr rfl)),
      lie_right_eq_zero_of_mem_center (r2Su2Basis_mem_center hr hrs 1 (Or.inl rfl)),
      smul_zero, zero_add, ← lie_skew (r2Su2Basis r s hr hrs 4),
      r2Su2Basis_lie_3_4 hr hrs, smul_neg, smul_smul]
    rw [← sq, hw_sq]; module

/-- Coordinate formula for `r2Su2ToGrsEquiv r s hr hrs` in the canonical basis of `grsLie r s`. -/
theorem r2Su2ToGrsEquiv_coord (r s : ℝ) (hr : 0 < r) (hrs : r < s) (u : r2Su2Lie r s hr hrs) :
    let c := r2Su2ProdBasis.equivFun u.toLie
    let a4 := grsA4 r s
    (r2Su2ToGrsEquiv r s hr hrs u).toLie.toFun =
      ![-(1 / a4) * c 0,
        c 1 + (r / Real.sqrt (a4 ^ 3 * s)) * c 3,
        c 2 - (r / Real.sqrt (a4 ^ 3 * s)) * c 4,
        c 4 / Real.sqrt (a4 * s),
        c 3 / Real.sqrt (a4 * s)] := by
  have hs : 0 < s := hr.trans hrs
  have ha4 : 0 < grsA4 r s := by rw [grsA4_eq]; exact div_pos (by nlinarith) hs
  have hw_pos : 0 < Real.sqrt (grsA4 r s * s) := Real.sqrt_pos.mpr (mul_pos ha4 hs)
  have hw_sq : Real.sqrt (grsA4 r s * s) ^ 2 = grsA4 r s * s :=
    Real.sq_sqrt (mul_pos ha4 hs).le
  have hsq : Real.sqrt (grsA4 r s ^ 3 * s) = grsA4 r s * Real.sqrt (grsA4 r s * s) := by
    rw [show grsA4 r s ^ 3 * s = grsA4 r s ^ 2 * (grsA4 r s * s) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha4.le]
  have hinner : ∀ k : Fin 5,
      (r2Su2ToGrsEquiv r s hr hrs u).toLie.toFun k = ⟪r2Su2Onb r s hr hrs k, u⟫ := fun k ↦ by
    rw [← grsLie_inner_basis r s k]
    have hsym : (r2Su2ToGrsEquiv r s hr hrs).symm (grsBasis r s k) = r2Su2Onb r s hr hrs k := by
      apply (r2Su2ToGrsEquiv r s hr hrs).injective
      rw [(r2Su2ToGrsEquiv r s hr hrs).apply_symm_apply]
      exact (isIsometricLieEquivGrsOfBasis_apply (r2Su2Onb r s hr hrs) k).symm
    have hi := (r2Su2ToGrsEquiv r s hr hrs).inner_map_map
      ((r2Su2ToGrsEquiv r s hr hrs).symm (grsBasis r s k)) u
    rw [(r2Su2ToGrsEquiv r s hr hrs).apply_symm_apply] at hi
    rw [← hsym, ← hi]
  have hu : u = ∑ j : Fin 5, r2Su2ProdBasis.equivFun u.toLie j • r2Su2Basis r s hr hrs j := by
    simpa only [r2Su2Basis_equivFun] using ((r2Su2Basis r s hr hrs).sum_equivFun u).symm
  ext k
  rw [hinner k]
  conv_lhs => rw [hu]
  rw [inner_sum, Fin.sum_univ_five]
  simp only [real_inner_smul_right, r2Su2Onb, mkOrthonormalBasisFin5_apply]
  generalize r2Su2ProdBasis.equivFun u.toLie = c
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      real_inner_smul_left, r2Su2Lie_inner_basis, r2Su2Gram, Matrix.of_apply]
    field_simp [ha4.ne']; ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      r2Su2Lie_inner_basis, r2Su2Gram, Matrix.of_apply]
    ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      r2Su2Lie_inner_basis, r2Su2Gram, Matrix.of_apply]
    ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      inner_add_left, real_inner_smul_left, r2Su2Lie_inner_basis, r2Su2Gram, Matrix.of_apply]
    rw [hsq]; field_simp [ha4.ne', hs.ne', hw_pos.ne']
    rw [hw_sq]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      inner_add_left, real_inner_smul_left, r2Su2Lie_inner_basis, r2Su2Gram, Matrix.of_apply]
    rw [hsq]; field_simp [ha4.ne', hs.ne', hw_pos.ne']
    rw [hw_sq]; ring

theorem r2Su2Lie_isIsometricLieIsomorphic_grsLie (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    IsIsometricLieIsomorphic (r2Su2Lie r s hr hrs) (grsLie r s) :=
  ⟨r2Su2ToGrsEquiv r s hr hrs, r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs⟩

/-- Pairwise non-isometry of
`(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})` for `0 < r < s`. -/
theorem r2Su2Lie_isIsometricLieIsomorphic_iff {r s r' s' : ℝ} (hr : 0 < r) (hrs : r < s)
    (hr' : 0 < r') (hrs' : r' < s') :
    IsIsometricLieIsomorphic (r2Su2Lie r s hr hrs) (r2Su2Lie r' s' hr' hrs') ↔
      r = r' ∧ s = s' := by
  constructor
  · intro h
    have hgrs := (r2Su2Lie_isIsometricLieIsomorphic_grsLie r s hr hrs).symm.trans
      (h.trans (r2Su2Lie_isIsometricLieIsomorphic_grsLie r' s' hr' hrs'))
    exact (grsLie_isIsometricLieIsomorphic_iff hr (hr.trans hrs) hr' (hr'.trans hrs')).mp hgrs
  · rintro ⟨rfl, rfl⟩; exact IsIsometricLieIsomorphic.refl _

end R2Su2Model

/-! ### 3. Section 5.2.2 (Part B):
`(\mathbb{R}^2 \times \mathfrak{sl}(2, \mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})` -/

section R2Sl2Model

/-- Standard generator `E` of `sl(2, ℝ)` satisfying `[E, X] = Y`, `[X, Y] = -E`, `[Y, E] = X`. -/
def sl2E : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (TauCeti.slFinTwoBasis ℝ 1 - TauCeti.slFinTwoBasis ℝ 0)
/-- Standard generator `X` of `sl(2, ℝ)`. -/
def sl2X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  (1 / 2 : ℝ) • TauCeti.slFinTwoBasis ℝ 2
/-- Standard generator `Y` of `sl(2, ℝ)`. -/
def sl2Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (TauCeti.slFinTwoBasis ℝ 0 + TauCeti.slFinTwoBasis ℝ 1)

theorem lie_sl2E_sl2X : ⁅sl2E, sl2X⁆ = sl2Y := by
  simp only [sl2E, sl2X, sl2Y, smul_lie, lie_smul, sub_lie, ← lie_skew (TauCeti.slFinTwoBasis ℝ 1),
    ← lie_skew (TauCeti.slFinTwoBasis ℝ 0), TauCeti.lie_slFinTwoBasis_two_zero,
    TauCeti.lie_slFinTwoBasis_two_one]
  module

theorem lie_sl2X_sl2Y : ⁅sl2X, sl2Y⁆ = -sl2E := by
  simp only [sl2E, sl2X, sl2Y, smul_lie, lie_smul, lie_add,
    TauCeti.lie_slFinTwoBasis_two_zero, TauCeti.lie_slFinTwoBasis_two_one]
  module

theorem lie_sl2Y_sl2E : ⁅sl2Y, sl2E⁆ = sl2X := by
  simp only [sl2E, sl2X, sl2Y, smul_lie, lie_smul, add_lie, lie_sub, lie_self,
    ← lie_skew (TauCeti.slFinTwoBasis ℝ 1) (TauCeti.slFinTwoBasis ℝ 0),
    TauCeti.lie_slFinTwoBasis_zero_one]
  module

/-- Coordinate linear equivalence
`(Fin 5 → ℝ) ≃ₗ[ℝ] (AbelianPlane × LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)` sending
`(c₀, c₁, c₂, c₃, c₄)` to `c₀ E + c₁ Z₁ + c₂ Z₂ + c₃ X + c₄ Y`. -/
@[expose] def r2Sl2EquivFun :
    (Fin 5 → ℝ) ≃ₗ[ℝ] (AbelianPlane × LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) where
  toFun c :=
    (⟨![c 1, c 2]⟩,
      (TauCeti.slFinTwoEquivFun ℝ).symm ![(c 4 - c 0) / 2, (c 4 + c 0) / 2, c 3 / 2])
  invFun u :=
    let w := TauCeti.slFinTwoEquivFun ℝ u.2
    ![w 1 - w 0, u.1.toFun 0, u.1.toFun 1, 2 * w 2, w 0 + w 1]
  map_add' a b := by
    apply Prod.ext
    · ext k; fin_cases k <;> rfl
    · simp only [Prod.snd_add, ← map_add]; congr 1; ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by
    apply Prod.ext
    · ext k; fin_cases k <;> rfl
    · change (TauCeti.slFinTwoEquivFun ℝ).symm _ = c • (TauCeti.slFinTwoEquivFun ℝ).symm _
      rw [← map_smul]
      exact congrArg (TauCeti.slFinTwoEquivFun ℝ).symm (by ext i; fin_cases i <;> simp <;> ring)
  left_inv c := by
    ext k
    simp only [LinearEquiv.apply_symm_apply]
    fin_cases k <;> simp <;> ring
  right_inv u := by
    apply Prod.ext
    · ext k; fin_cases k <;> rfl
    · dsimp only
      conv_rhs => rw [← (TauCeti.slFinTwoEquivFun ℝ).symm_apply_apply u.2]
      change (TauCeti.slFinTwoEquivFun ℝ).symm _ = (TauCeti.slFinTwoEquivFun ℝ).symm _
      congr 1; ext i; fin_cases i <;> simp <;> ring

/-- Canonical basis `{E, Z₁, Z₂, X, Y}` of `AbelianPlane × sl(2, ℝ)`. -/
@[expose] def r2Sl2ProdBasis :
    Module.Basis (Fin 5) ℝ (AbelianPlane × LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  (Pi.basisFun ℝ (Fin 5)).map r2Sl2EquivFun

private lemma slFinTwoEquivFun_basis (j : Fin 3) :
    TauCeti.slFinTwoEquivFun ℝ (TauCeti.slFinTwoBasis ℝ j) = Pi.single j 1 := by
  rw [TauCeti.slFinTwoEquivFun_apply]
  ext i
  fin_cases j <;> fin_cases i <;> simp

@[simp] theorem r2Sl2ProdBasis_0 : r2Sl2ProdBasis 0 = (0, sl2E) := by
  simp only [r2Sl2ProdBasis, Module.Basis.map_apply, Pi.basisFun_apply, r2Sl2EquivFun,
    LinearEquiv.coe_mk]
  refine Prod.ext (by ext k; fin_cases k <;> rfl) ?_
  apply (TauCeti.slFinTwoEquivFun ℝ).injective
  simp only [sl2E, map_smul, map_sub, slFinTwoEquivFun_basis]
  ext i; fin_cases i <;> simp; norm_num

@[simp] theorem r2Sl2ProdBasis_1 : r2Sl2ProdBasis 1 = (⟨![1, 0]⟩, 0) := by
  simp only [r2Sl2ProdBasis, Module.Basis.map_apply, Pi.basisFun_apply, r2Sl2EquivFun,
    LinearEquiv.coe_mk]
  refine Prod.ext (by ext k; fin_cases k <;> rfl) ?_
  apply (TauCeti.slFinTwoEquivFun ℝ).injective
  simp only [map_zero]
  ext i; fin_cases i <;> simp

@[simp] theorem r2Sl2ProdBasis_2 : r2Sl2ProdBasis 2 = (⟨![0, 1]⟩, 0) := by
  simp only [r2Sl2ProdBasis, Module.Basis.map_apply, Pi.basisFun_apply, r2Sl2EquivFun,
    LinearEquiv.coe_mk]
  refine Prod.ext (by ext k; fin_cases k <;> rfl) ?_
  apply (TauCeti.slFinTwoEquivFun ℝ).injective
  simp only [map_zero]
  ext i; fin_cases i <;> simp

@[simp] theorem r2Sl2ProdBasis_3 : r2Sl2ProdBasis 3 = (0, sl2X) := by
  simp only [r2Sl2ProdBasis, Module.Basis.map_apply, Pi.basisFun_apply, r2Sl2EquivFun,
    LinearEquiv.coe_mk]
  refine Prod.ext (by ext k; fin_cases k <;> rfl) ?_
  apply (TauCeti.slFinTwoEquivFun ℝ).injective
  simp only [sl2X, map_smul, slFinTwoEquivFun_basis]
  ext i; fin_cases i <;> simp

@[simp] theorem r2Sl2ProdBasis_4 : r2Sl2ProdBasis 4 = (0, sl2Y) := by
  simp only [r2Sl2ProdBasis, Module.Basis.map_apply, Pi.basisFun_apply, r2Sl2EquivFun,
    LinearEquiv.coe_mk]
  refine Prod.ext (by ext k; fin_cases k <;> rfl) ?_
  apply (TauCeti.slFinTwoEquivFun ℝ).injective
  simp only [sl2Y, map_smul, map_add, slFinTwoEquivFun_basis]
  ext i; fin_cases i <;> simp

theorem r2Sl2ProdBasis_equivFun
    (u : AbelianPlane × LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    r2Sl2ProdBasis.equivFun u = r2Sl2EquivFun.symm u := by
  ext k; simp [r2Sl2ProdBasis]

/-- Non-diagonal Gram matrix `\langle\cdot,\cdot\rangle_{r,s}` of
`\mathbb{R}^2 \times \mathfrak{sl}(2, \mathbb{R})` in the basis `{E, Z₁, Z₂, X, Y}`
(`0 < s < r`). -/
@[expose] def r2Sl2Gram (r s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let absA4 := |grsA4 r s|
  let u := r / Real.sqrt (absA4 ^ 3 * s)
  let v := (r ^ 2 + grsA4 r s ^ 2) / (absA4 ^ 3 * s)
  Matrix.of ![![1 / grsA4 r s ^ 2, 0, 0, 0, 0],
    ![0, 1, 0, u, 0],
    ![0, 0, 1, 0, u],
    ![0, u, 0, v, 0],
    ![0, 0, u, 0, v]]

/-- Positive definiteness of `r2Sl2Gram r s` for `0 < s < r`. -/
theorem r2Sl2Gram_posDef {r s : ℝ} (hs : 0 < s) (hsr : s < r) : (r2Sl2Gram r s).PosDef := by
  have ha4_neg : grsA4 r s < 0 := by rw [grsA4_eq]; exact div_neg_of_neg_of_pos (by nlinarith) hs
  have ha4_ne : grsA4 r s ≠ 0 := ha4_neg.ne
  have habs_pos : 0 < |grsA4 r s| := abs_pos.mpr ha4_ne
  have hden : 0 < |grsA4 r s| ^ 3 * s := mul_pos (pow_pos habs_pos 3) hs
  have hsqrt : Real.sqrt (|grsA4 r s| ^ 3 * s) ^ 2 = |grsA4 r s| ^ 3 * s :=
    Real.sq_sqrt hden.le
  let absA4 := |grsA4 r s|
  let u := r / Real.sqrt (absA4 ^ 3 * s)
  let v := (r ^ 2 + grsA4 r s ^ 2) / (absA4 ^ 3 * s)
  have hvu : v - u ^ 2 = 1 / (absA4 * s) := by
    dsimp [absA4, u, v]
    rw [div_pow, hsqrt, ← sq_abs (grsA4 r s)]
    field_simp [habs_pos.ne', hs.ne']; ring
  refine posDef_of_sum_squares (by ext i j; fin_cases i <;> fin_cases j <;> simp [r2Sl2Gram])
    (div_pos one_pos (sq_pos_of_neg ha4_neg)) (div_pos one_pos (mul_pos habs_pos hs))
    (div_pos one_pos (mul_pos habs_pos hs)) (a := u) (b := u) fun x ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_five, r2Sl2Gram,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (x 3 ^ 2 + x 4 ^ 2) * hvu

/-- The `5`-dimensional metric Lie algebra
`(\mathbb{R}^2 \times \mathfrak{sl}(2, \mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})`
for `0 < s < r`. -/
abbrev r2Sl2Lie (r s : ℝ) (hs : 0 < s) (hsr : s < r) : Type :=
  GramLieAlgebra 5 (AbelianPlane × LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    r2Sl2ProdBasis (r2Sl2Gram r s) (r2Sl2Gram_posDef hs hsr)

/-- Canonical basis `{E, Z₁, Z₂, X, Y}` of `r2Sl2Lie r s hs hsr`. -/
@[expose] def r2Sl2Basis (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    Module.Basis (Fin 5) ℝ (r2Sl2Lie r s hs hsr) :=
  GramLieAlgebra.basis

theorem r2Sl2Basis_equivFun (r s : ℝ) (hs : 0 < s) (hsr : s < r)
    (u : r2Sl2Lie r s hs hsr) :
    (r2Sl2Basis r s hs hsr).equivFun u = r2Sl2ProdBasis.equivFun u.toLie := by
  ext k; rfl

theorem r2Sl2Lie_finrank (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    Module.finrank ℝ (r2Sl2Lie r s hs hsr) = 5 :=
  GramLieAlgebra.finrank

theorem r2Sl2Lie_inner_basis {r s : ℝ} (hs : 0 < s) (hsr : s < r) (i j : Fin 5) :
    ⟪r2Sl2Basis r s hs hsr i, r2Sl2Basis r s hs hsr j⟫ = r2Sl2Gram r s i j :=
  GramLieAlgebra.inner_basis i j

/-- **Remark 5.2 (part 3)**: the factors `ℝ²` and `sl(2, ℝ)` in `r2Sl2Lie r s` are not orthogonal
(`⟪Z₁, X⟫ ≠ 0`). -/
theorem r2Sl2Lie_inner_Z1_X_ne_zero {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ⟪r2Sl2Basis r s hs hsr 1, r2Sl2Basis r s hs hsr 3⟫ ≠ 0 := by
  rw [r2Sl2Lie_inner_basis hs hsr 1 3]
  have hr : 0 < r := hs.trans hsr
  have ha4_neg : grsA4 r s < 0 := by rw [grsA4_eq]; exact div_neg_of_neg_of_pos (by nlinarith) hs
  have hsqrt_ne : Real.sqrt (|grsA4 r s| ^ 3 * s) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (pow_pos (abs_pos.mpr ha4_neg.ne) 3) hs)).ne'
  simp only [r2Sl2Gram, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact div_ne_zero hr.ne' hsqrt_ne

/-- **Remark 5.2 (part 4)**: `⟪Z₂, Y⟫ ≠ 0` in `r2Sl2Lie r s`. -/
theorem r2Sl2Lie_inner_Z2_Y_ne_zero {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ⟪r2Sl2Basis r s hs hsr 2, r2Sl2Basis r s hs hsr 4⟫ ≠ 0 := by
  rw [r2Sl2Lie_inner_basis hs hsr 2 4]
  have hr : 0 < r := hs.trans hsr
  have ha4_neg : grsA4 r s < 0 := by rw [grsA4_eq]; exact div_neg_of_neg_of_pos (by nlinarith) hs
  have hsqrt_ne : Real.sqrt (|grsA4 r s| ^ 3 * s) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (pow_pos (abs_pos.mpr ha4_neg.ne) 3) hs)).ne'
  simp only [r2Sl2Gram, Matrix.of_apply, Matrix.cons_val]
  exact div_ne_zero hr.ne' hsqrt_ne

theorem r2Sl2Basis_mem_center {r s : ℝ} (hs : 0 < s) (hsr : s < r) (i : Fin 5)
    (hi : i = 1 ∨ i = 2) :
    r2Sl2Basis r s hs hsr i ∈ LieAlgebra.center ℝ (r2Sl2Lie r s hs hsr) := by
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]; intro x
  change (GramLieAlgebra.ofLie ⁅x.toLie, r2Sl2ProdBasis i⁆ : r2Sl2Lie r s hs hsr) = 0
  have hbr : ⁅x.toLie, r2Sl2ProdBasis i⁆ = 0 := by
    rcases hi with rfl | rfl
    · rw [r2Sl2ProdBasis_1]; apply Prod.ext <;> simp
    · rw [r2Sl2ProdBasis_2]; apply Prod.ext <;> simp
  rw [hbr]; rfl

theorem r2Sl2Basis_lie_0_3 {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ⁅r2Sl2Basis r s hs hsr 0, r2Sl2Basis r s hs hsr 3⁆ = r2Sl2Basis r s hs hsr 4 := by
  change (GramLieAlgebra.ofLie ⁅r2Sl2ProdBasis 0, r2Sl2ProdBasis 3⁆ : r2Sl2Lie r s hs hsr) =
    GramLieAlgebra.ofLie (r2Sl2ProdBasis 4)
  congr 1; rw [r2Sl2ProdBasis_0, r2Sl2ProdBasis_3, r2Sl2ProdBasis_4]
  apply Prod.ext <;> simp [lie_sl2E_sl2X]

theorem r2Sl2Basis_lie_3_4 {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ⁅r2Sl2Basis r s hs hsr 3, r2Sl2Basis r s hs hsr 4⁆ = -r2Sl2Basis r s hs hsr 0 := by
  change (GramLieAlgebra.ofLie ⁅r2Sl2ProdBasis 3, r2Sl2ProdBasis 4⁆ : r2Sl2Lie r s hs hsr) =
    GramLieAlgebra.ofLie (-r2Sl2ProdBasis 0)
  congr 1; rw [r2Sl2ProdBasis_3, r2Sl2ProdBasis_4, r2Sl2ProdBasis_0]
  apply Prod.ext <;> simp [lie_sl2X_sl2Y]

theorem r2Sl2Basis_lie_4_0 {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ⁅r2Sl2Basis r s hs hsr 4, r2Sl2Basis r s hs hsr 0⁆ = r2Sl2Basis r s hs hsr 3 := by
  change (GramLieAlgebra.ofLie ⁅r2Sl2ProdBasis 4, r2Sl2ProdBasis 0⁆ : r2Sl2Lie r s hs hsr) =
    GramLieAlgebra.ofLie (r2Sl2ProdBasis 3)
  congr 1; rw [r2Sl2ProdBasis_4, r2Sl2ProdBasis_0, r2Sl2ProdBasis_3]
  apply Prod.ext <;> simp [lie_sl2Y_sl2E]

private noncomputable def r2Sl2Onb (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    OrthonormalBasis (Fin 5) ℝ (r2Sl2Lie r s hs hsr) :=
  let absA4 := |grsA4 r s|
  let w := Real.sqrt (absA4 * s)
  let b := r2Sl2Basis r s hs hsr
  mkOrthonormalBasisFin5 (r2Sl2Lie_finrank r s hs hsr) (v := ![
    (-absA4) • b 0,
    b 1,
    b 2,
    (-(r / absA4)) • b 2 + w • b 4,
    (r / absA4) • b 1 + (-w) • b 3]) (by
    have ha4_neg : grsA4 r s < 0 := by rw [grsA4_eq]; exact div_neg_of_neg_of_pos (by nlinarith) hs
    have habs : 0 < |grsA4 r s| := abs_pos.mpr ha4_neg.ne
    have habs_sq : grsA4 r s ^ 2 = |grsA4 r s| ^ 2 := by rw [sq_abs]
    have hw_pos : 0 < Real.sqrt (|grsA4 r s| * s) := Real.sqrt_pos.mpr (mul_pos habs hs)
    have hw_sq : Real.sqrt (|grsA4 r s| * s) ^ 2 = |grsA4 r s| * s :=
      Real.sq_sqrt (mul_pos habs hs).le
    have hsq : Real.sqrt (|grsA4 r s| ^ 3 * s) = |grsA4 r s| * Real.sqrt (|grsA4 r s| * s) := by
      rw [show |grsA4 r s| ^ 3 * s = |grsA4 r s| ^ 2 * (|grsA4 r s| * s) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq habs.le]
    rw [orthonormal_iff_ite]; intro i j
    dsimp only [b, absA4, w]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        r2Sl2Lie_inner_basis, r2Sl2Gram, Matrix.of_apply, hsq, habs_sq]
    all_goals field_simp [habs.ne', hs.ne', hw_pos.ne']
    all_goals first | (rw [hw_sq]; ring) | ring1)

/-- Explicit isometric Lie equivalence `r2Sl2Lie r s hs hsr ≃ₗᵢ[ℝ] grsLie r s`. -/
def r2Sl2ToGrsEquiv (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    r2Sl2Lie r s hs hsr ≃ₗᵢ[ℝ] grsLie r s :=
  isIsometricLieEquivGrsOfBasis (r2Sl2Onb r s hs hsr)

theorem r2Sl2ToGrsEquiv_isIsometricLieEquiv (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    IsIsometricLieEquiv (r2Sl2ToGrsEquiv r s hs hsr) := by
  have ha4_neg : grsA4 r s < 0 := by rw [grsA4_eq]; exact div_neg_of_neg_of_pos (by nlinarith) hs
  have habs_eq : |grsA4 r s| = -grsA4 r s := abs_of_neg ha4_neg
  have habs : 0 < |grsA4 r s| := abs_pos.mpr ha4_neg.ne
  have hw_sq : Real.sqrt (|grsA4 r s| * s) ^ 2 = |grsA4 r s| * s :=
    Real.sq_sqrt (mul_pos habs hs).le
  refine isIsometricLieEquiv_grsOfBasis (r2Sl2Onb r s hs hsr) ?_ ?_ ?_ ?_ ?_
  · rw [r2Sl2Onb, mkOrthonormalBasisFin5_apply]
    exact r2Sl2Basis_mem_center hs hsr 1 (Or.inl rfl)
  · rw [r2Sl2Onb, mkOrthonormalBasisFin5_apply]
    exact r2Sl2Basis_mem_center hs hsr 2 (Or.inr rfl)
  · simp only [r2Sl2Onb, mkOrthonormalBasisFin5_apply, Matrix.cons_val_zero,
      Matrix.cons_val, lie_add, smul_lie, lie_smul, lie_right_eq_zero_of_mem_center
        (r2Sl2Basis_mem_center hs hsr 2 (Or.inr rfl)), smul_zero, zero_add,
      ← lie_skew (r2Sl2Basis r s hs hsr 0), r2Sl2Basis_lie_4_0 hs hsr]
    have hc1 : grsA4 r s * (r / |grsA4 r s|) = -r := by rw [habs_eq]; field_simp [ha4_neg.ne]
    rw [smul_add, smul_smul, smul_smul, smul_smul, hc1, smul_neg, ← neg_smul, habs_eq]
    simp only [neg_neg]
    rw [show -(Real.sqrt (-grsA4 r s * s) * grsA4 r s) =
        grsA4 r s * -Real.sqrt (-grsA4 r s * s) by ring]
    module
  · simp only [r2Sl2Onb, mkOrthonormalBasisFin5_apply, Matrix.cons_val_zero,
      Matrix.cons_val, lie_add, smul_lie, lie_smul, lie_right_eq_zero_of_mem_center
        (r2Sl2Basis_mem_center hs hsr 1 (Or.inl rfl)), smul_zero, zero_add,
      r2Sl2Basis_lie_0_3 hs hsr]
    have hc1 : grsA4 r s * -(r / |grsA4 r s|) = r := by rw [habs_eq]; field_simp [ha4_neg.ne]
    rw [smul_add, smul_smul, smul_smul, smul_smul, hc1, habs_eq]
    simp only [neg_neg]
    rw [show -Real.sqrt (-grsA4 r s * s) * grsA4 r s =
        -(grsA4 r s * Real.sqrt (-grsA4 r s * s)) by ring]
    module
  · simp only [r2Sl2Onb, mkOrthonormalBasisFin5_apply, Matrix.cons_val_zero,
      Matrix.cons_val, add_lie, lie_add, neg_lie, lie_neg, smul_lie, lie_smul,
      lie_left_eq_zero_of_mem_center (r2Sl2Basis_mem_center hs hsr 2 (Or.inr rfl)),
      lie_right_eq_zero_of_mem_center (r2Sl2Basis_mem_center hs hsr 1 (Or.inl rfl)),
      smul_zero, neg_zero, zero_add, ← lie_skew (r2Sl2Basis r s hs hsr 4),
      r2Sl2Basis_lie_3_4 hs hsr, smul_neg, neg_smul, smul_smul]
    rw [← sq, hw_sq]; module

/-- Coordinate formula for `r2Sl2ToGrsEquiv r s hs hsr` in the canonical basis of `grsLie r s`. -/
theorem r2Sl2ToGrsEquiv_coord (r s : ℝ) (hs : 0 < s) (hsr : s < r) (u : r2Sl2Lie r s hs hsr) :
    let c := r2Sl2ProdBasis.equivFun u.toLie
    let absA4 := |grsA4 r s|
    (r2Sl2ToGrsEquiv r s hs hsr u).toLie.toFun =
      ![-(1 / absA4) * c 0,
        c 1 + (r / Real.sqrt (absA4 ^ 3 * s)) * c 3,
        c 2 + (r / Real.sqrt (absA4 ^ 3 * s)) * c 4,
        c 4 / Real.sqrt (absA4 * s),
        -(c 3 / Real.sqrt (absA4 * s))] := by
  have ha4_neg : grsA4 r s < 0 := by rw [grsA4_eq]; exact div_neg_of_neg_of_pos (by nlinarith) hs
  have habs_eq : |grsA4 r s| = -grsA4 r s := abs_of_neg ha4_neg
  have habs_pos : 0 < |grsA4 r s| := abs_pos.mpr ha4_neg.ne
  have habs_sq : grsA4 r s ^ 2 = |grsA4 r s| ^ 2 := by rw [sq_abs]
  have hw_pos : 0 < Real.sqrt (|grsA4 r s| * s) := Real.sqrt_pos.mpr (mul_pos habs_pos hs)
  have hw_sq : Real.sqrt (|grsA4 r s| * s) ^ 2 = |grsA4 r s| * s :=
    Real.sq_sqrt (mul_pos habs_pos hs).le
  have hsq : Real.sqrt (|grsA4 r s| ^ 3 * s) = |grsA4 r s| * Real.sqrt (|grsA4 r s| * s) := by
    rw [show |grsA4 r s| ^ 3 * s = |grsA4 r s| ^ 2 * (|grsA4 r s| * s) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq habs_pos.le]
  have hinner : ∀ k : Fin 5,
      (r2Sl2ToGrsEquiv r s hs hsr u).toLie.toFun k = ⟪r2Sl2Onb r s hs hsr k, u⟫ := fun k ↦ by
    rw [← grsLie_inner_basis r s k]
    have hsym : (r2Sl2ToGrsEquiv r s hs hsr).symm (grsBasis r s k) = r2Sl2Onb r s hs hsr k := by
      apply (r2Sl2ToGrsEquiv r s hs hsr).injective
      rw [(r2Sl2ToGrsEquiv r s hs hsr).apply_symm_apply]
      exact (isIsometricLieEquivGrsOfBasis_apply (r2Sl2Onb r s hs hsr) k).symm
    have hi := (r2Sl2ToGrsEquiv r s hs hsr).inner_map_map
      ((r2Sl2ToGrsEquiv r s hs hsr).symm (grsBasis r s k)) u
    rw [(r2Sl2ToGrsEquiv r s hs hsr).apply_symm_apply] at hi
    rw [← hsym, ← hi]
  have hu : u = ∑ j : Fin 5, r2Sl2ProdBasis.equivFun u.toLie j • r2Sl2Basis r s hs hsr j := by
    simpa only [r2Sl2Basis_equivFun] using ((r2Sl2Basis r s hs hsr).sum_equivFun u).symm
  ext k
  rw [hinner k]
  conv_lhs => rw [hu]
  rw [inner_sum, Fin.sum_univ_five]
  simp only [real_inner_smul_right, r2Sl2Onb, mkOrthonormalBasisFin5_apply]
  generalize r2Sl2ProdBasis.equivFun u.toLie = c
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      real_inner_smul_left, r2Sl2Lie_inner_basis, r2Sl2Gram, Matrix.of_apply]
    rw [habs_eq]; field_simp [ha4_neg.ne]; ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      r2Sl2Lie_inner_basis, r2Sl2Gram, Matrix.of_apply]
    ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      r2Sl2Lie_inner_basis, r2Sl2Gram, Matrix.of_apply]
    ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      inner_add_left, real_inner_smul_left, r2Sl2Lie_inner_basis, r2Sl2Gram, Matrix.of_apply]
    rw [hsq, habs_sq]; field_simp [habs_pos.ne', hs.ne', hw_pos.ne']
    rw [hw_sq]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      inner_add_left, real_inner_smul_left, r2Sl2Lie_inner_basis, r2Sl2Gram, Matrix.of_apply]
    rw [hsq, habs_sq]; field_simp [habs_pos.ne', hs.ne', hw_pos.ne']
    rw [hw_sq]; ring

theorem r2Sl2Lie_isIsometricLieIsomorphic_grsLie (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    IsIsometricLieIsomorphic (r2Sl2Lie r s hs hsr) (grsLie r s) :=
  ⟨r2Sl2ToGrsEquiv r s hs hsr, r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr⟩

/-- Pairwise non-isometry of
`(\mathbb{R}^2 \times \mathfrak{sl}(2, \mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})`
for `0 < s < r`. -/
theorem r2Sl2Lie_isIsometricLieIsomorphic_iff {r s r' s' : ℝ} (hs : 0 < s) (hsr : s < r)
    (hs' : 0 < s') (hsr' : s' < r') :
    IsIsometricLieIsomorphic (r2Sl2Lie r s hs hsr) (r2Sl2Lie r' s' hs' hsr') ↔
      r = r' ∧ s = s' := by
  constructor
  · intro h
    have hgrs := (r2Sl2Lie_isIsometricLieIsomorphic_grsLie r s hs hsr).symm.trans
      (h.trans (r2Sl2Lie_isIsometricLieIsomorphic_grsLie r' s' hs' hsr'))
    exact (grsLie_isIsometricLieIsomorphic_iff (hs.trans hsr) hs (hs'.trans hsr') hs').mp hgrs
  · rintro ⟨rfl, rfl⟩; exact IsIsometricLieIsomorphic.refl _

end R2Sl2Model

end Papers.arxiv_2012_11054

end
