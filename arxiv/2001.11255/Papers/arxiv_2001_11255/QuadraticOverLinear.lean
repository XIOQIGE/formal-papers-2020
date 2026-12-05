module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Xiang, Lei Lei, Symeon Chatzinotas,
   Björn Ottersten, Robert Schober, "Towards Power-Efficient Aerial Communications via Dynamic
   Multi-UAV Cooperation", arXiv:2001.11255 (v1), https://arxiv.org/abs/2001.11255. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Mul

/-!
# Complex Quadratic-Over-Linear Lower Bound and Joint Convexity (Lemma 1)

This module formalizes Lemma 1 (eq. `(11)`) of arXiv:2001.11255v1:

For any complex matrix `G ∈ ℂ^{N × M}`, complex vector `w ∈ ℂ^N`, and positive real scalar
`τ > 0`, the quadratic-over-linear function
`f(w, τ) = ‖G^H w‖² / τ`
equals the real-lifted perspective function
`f̃(w̃, τ) = ‖G̃^T w̃‖² / τ`,
where `w̃ = [Re(w); Im(w)] ∈ ℝ^{2N}` and `G̃ = [[Re(G), -Im(G)]; [Im(G), Re(G)]] ∈ ℝ^{2N × 2M}`.
We prove:

1. **Exact real-lifting norm identity** (`norm_realLiftMat_transpose_mulVec_sq`):
   `‖G̃^T w̃‖² = ‖G^H w‖²`.
2. **Joint convexity** (`convexOn_quadOverLinRealLift`): `(w̃, τ) ↦ ‖G̃^T w̃‖² / τ` is jointly
   convex on `ℝ^{2N} × (0, ∞)` via `PaperLib.convexOn_realPerspective`.
3. **First-order affine lower bound** (`quadOverLinComplex_ge_tangent`, Lemma 1 / eq. `(11)`):
   for every `(w, τ)` and `(w₀, τ₀)` with `0 < τ` and `0 < τ₀`,
   `f(w, τ) ≥ f(w₀, τ₀) + (w̃₀^T G̃ G̃^T / τ₀) (2 w̃ - ((τ + τ₀) / τ₀) w̃₀)`,
   with exact sum-of-squares remainder `‖G̃^T (w̃ - (τ / τ₀) w̃₀)‖² / τ ≥ 0`.

## Main declarations

- `Papers.arxiv_2001_11255.realLiftVec`
- `Papers.arxiv_2001_11255.realLiftMat`
- `Papers.arxiv_2001_11255.quadOverLinComplex`
- `Papers.arxiv_2001_11255.quadOverLinRealLift`
- `Papers.arxiv_2001_11255.norm_realLiftMat_transpose_mulVec_sq`
- `Papers.arxiv_2001_11255.convexOn_quadOverLinRealLift`
- `Papers.arxiv_2001_11255.quadOverLinComplex_ge_tangent`

## Source correspondence

- `UAV20200130.tex`: Section IV-B, Lemma 1
  (lines 620–645) and eq. `(11)` (domain `ℝ₊` of `τ, τ₀` guarded as `0 < τ` and `0 < τ₀`).
-/

@[expose] public section

namespace Papers.arxiv_2001_11255

open scoped InnerProductSpace Matrix

/-- Real vector lifting `w̃ = [Re(w); Im(w)] ∈ ℝ^{N ⊕ N}` of a complex vector `w ∈ ℂ^N`. -/
noncomputable def realLiftVec {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ (w.ofLp i).re) (fun i ↦ (w.ofLp i).im))

lemma realLiftVec_def {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    realLiftVec w =
      WithLp.toLp 2 (Sum.elim (fun i ↦ (w.ofLp i).re) (fun i ↦ (w.ofLp i).im)) := rfl

@[simp]
lemma realLiftVec_inl {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (realLiftVec w).ofLp (Sum.inl i) = (w.ofLp i).re := rfl

@[simp]
lemma realLiftVec_inr {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (realLiftVec w).ofLp (Sum.inr i) = (w.ofLp i).im := rfl

@[simp]
lemma realLiftVec_zero {N : ℕ} : realLiftVec (0 : EuclideanSpace ℂ (Fin N)) = 0 := by
  ext x; cases x <;> simp

@[simp]
lemma realLiftVec_add {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    realLiftVec (u + v) = realLiftVec u + realLiftVec v := by
  ext x; cases x <;> simp

@[simp]
lemma realLiftVec_smul {N : ℕ} (c : ℝ) (w : EuclideanSpace ℂ (Fin N)) :
    realLiftVec (c • w) = c • realLiftVec w := by
  ext x; cases x <;> simp

/-- Real block matrix lifting
`G̃ = [[Re(G), -Im(G)]; [Im(G), Re(G)]] ∈ ℝ^{(N ⊕ N) × (M ⊕ M)}`
of a complex matrix `G ∈ ℂ^{N × M}`. -/
def realLiftMat {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin M ⊕ Fin M) ℝ :=
  Matrix.fromBlocks (G.map Complex.re) (-G.map Complex.im) (G.map Complex.im) (G.map Complex.re)

lemma realLiftMat_def {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) :
    realLiftMat G =
      Matrix.fromBlocks (G.map Complex.re) (-G.map Complex.im)
        (G.map Complex.im) (G.map Complex.re) := rfl

/-- Complex quadratic-over-linear function `f(w, τ) = ‖G^H w‖² / τ`. -/
noncomputable def quadOverLinComplex {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (τ : ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Gᴴ *ᵥ w.ofLp)‖ ^ 2 / τ

lemma quadOverLinComplex_def {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (τ : ℝ) :
    quadOverLinComplex G w τ = ‖WithLp.toLp 2 (Gᴴ *ᵥ w.ofLp)‖ ^ 2 / τ := rfl

/-- Real-lifted quadratic-over-linear function `f̃(wLift, τ) = ‖G̃^T wLift‖² / τ`. -/
noncomputable def quadOverLinRealLift {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (wLift : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (τ : ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ wLift.ofLp)‖ ^ 2 / τ

lemma quadOverLinRealLift_def {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (wLift : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (τ : ℝ) :
    quadOverLinRealLift G wLift τ = ‖WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ wLift.ofLp)‖ ^ 2 / τ := rfl

private lemma realLiftMat_transpose_mulVec_inl {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (j : Fin M) :
    ((realLiftMat G)ᵀ *ᵥ (realLiftVec w).ofLp) (Sum.inl j) =
      ((Gᴴ *ᵥ w.ofLp) j).re := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
    realLiftMat_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.map_apply,
    realLiftVec_inl, realLiftVec_inr, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
    Finset.sum_add_distrib]

private lemma realLiftMat_transpose_mulVec_inr {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (j : Fin M) :
    ((realLiftMat G)ᵀ *ᵥ (realLiftVec w).ofLp) (Sum.inr j) =
      ((Gᴴ *ᵥ w.ofLp) j).im := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
    realLiftMat_def, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
    Matrix.neg_apply, realLiftVec_inl, realLiftVec_inr, Matrix.conjTranspose_apply,
    Complex.im_sum, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    neg_mul, Finset.sum_add_distrib]
  ring

/-- **Real-lifting norm preservation**: `‖G̃^T w̃‖² = ‖G^H w‖²` for every `G ∈ ℂ^{N × M}` and
`w ∈ ℂ^N`. -/
theorem norm_realLiftMat_transpose_mulVec_sq {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ (realLiftVec w).ofLp)‖ ^ 2 =
      ‖WithLp.toLp 2 (Gᴴ *ᵥ w.ofLp)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, realLiftMat_transpose_mulVec_inl,
    realLiftMat_transpose_mulVec_inr, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `f(w, τ) = f̃(w̃, τ)` for all `w ∈ ℂ^N` and `τ ∈ ℝ`. -/
theorem quadOverLinComplex_eq_realLift {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (τ : ℝ) :
    quadOverLinComplex G w τ = quadOverLinRealLift G (realLiftVec w) τ := by
  rw [quadOverLinComplex_def, quadOverLinRealLift_def, norm_realLiftMat_transpose_mulVec_sq]

local notation "PaperLib.realPerspective" => TauCeti.realPerspective

/-- On the open upper half-space `0 < p.2`, `quadOverLinRealLift G p.1 p.2` equals the real
perspective `PaperLib.realPerspective (fun wLift ↦ ‖G̃^T wLift‖²) p`. -/
theorem quadOverLinRealLift_eq_realPerspective {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    {p : EuclideanSpace ℝ (Fin N ⊕ Fin N) × ℝ} (hp : 0 < p.2) :
    quadOverLinRealLift G p.1 p.2 =
      PaperLib.realPerspective
        (fun wLift : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
          ‖WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ wLift.ofLp)‖ ^ 2) p := by
  rw [TauCeti.realPerspective_def, ite_eq_left hp, quadOverLinRealLift_def]
  have hlin : (realLiftMat G)ᵀ *ᵥ (p.2⁻¹ • p.1).ofLp = p.2⁻¹ • ((realLiftMat G)ᵀ *ᵥ p.1.ofLp) := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum, mul_left_comm]
  have hlp : WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ (p.2⁻¹ • p.1).ofLp) =
      p.2⁻¹ • WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ p.1.ofLp) := by
    ext i; exact congr_fun hlin i
  rw [hlp, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le), mul_pow, inv_pow]
  field_simp [hp.ne']

/-- **Joint convexity of `f̃(wLift, τ)`** (Lemma 1 proof ingredient):
`(wLift, τ) ↦ ‖G̃^T wLift‖² / τ` is jointly convex on `ℝ^{N ⊕ N} × (0, ∞)`. -/
theorem convexOn_quadOverLinRealLift {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
      (fun p : EuclideanSpace ℝ (Fin N ⊕ Fin N) × ℝ ↦ quadOverLinRealLift G p.1 p.2) := by
  let L : EuclideanSpace ℝ (Fin N ⊕ Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin M) :=
    { toFun := fun wLift ↦ WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ wLift.ofLp)
      map_add' := fun u v ↦ by
        ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by
        ext i
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum, mul_left_comm] }
  have hquad : ConvexOn ℝ Set.univ
      (fun wLift : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
        ‖WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ wLift.ofLp)‖ ^ 2) := by
    have hnorm : ConvexOn ℝ Set.univ (fun wLift ↦ ‖L wLift‖) :=
      (convexOn_norm convex_univ).comp_linearMap L
    exact (hnorm.pow (fun _ _ ↦ norm_nonneg _) 2 : ConvexOn ℝ Set.univ (fun wLift ↦ ‖L wLift‖ ^ 2))
  have hpersp := TauCeti.convexOn_realPerspective hquad
  have hset : {p : EuclideanSpace ℝ (Fin N ⊕ Fin N) × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.univ} =
      Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
    ext p; simp
  rw [hset] at hpersp
  refine ⟨hpersp.1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a • p₁ + b • p₂ ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) := hpersp.1 hp₁ hp₂ ha hb hab
  dsimp only
  rw [quadOverLinRealLift_eq_realPerspective G hcomb.2,
    quadOverLinRealLift_eq_realPerspective G hp₁.2,
    quadOverLinRealLift_eq_realPerspective G hp₂.2]
  exact hpersp.2 hp₁ hp₂ ha hb hab

/-- Exact algebraic sum-of-squares remainder identity for a real inner-product quadratic-over-linear
function: for `0 < τ` and `0 < τ₀`,
`‖y‖² / τ - (‖y₀‖² / τ₀ + ⟪y₀, 2 • y - ((τ + τ₀) / τ₀) • y₀⟫ / τ₀) = ‖y - (τ / τ₀) • y₀‖² / τ`.
-/
theorem inner_sq_div_sub_tangent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y y₀ : E) {τ τ₀ : ℝ} (hτ : 0 < τ) (hτ₀ : 0 < τ₀) :
    ‖y‖ ^ 2 / τ -
        (‖y₀‖ ^ 2 / τ₀ + ⟪y₀, (2 : ℝ) • y - ((τ + τ₀) / τ₀) • y₀⟫_ℝ / τ₀) =
      ‖y - (τ / τ₀) • y₀‖ ^ 2 / τ := by
  have h1 : ⟪y₀, (2 : ℝ) • y - ((τ + τ₀) / τ₀) • y₀⟫_ℝ =
      2 * ⟪y₀, y⟫_ℝ - ((τ + τ₀) / τ₀) * ‖y₀‖ ^ 2 := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h2 : ‖y - (τ / τ₀) • y₀‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * (τ / τ₀) * ⟪y₀, y⟫_ℝ + (τ / τ₀) ^ 2 * ‖y₀‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_nonneg hτ.le hτ₀.le),
      inner_smul_right, real_inner_comm]
    ring
  rw [h1, h2]
  field_simp [hτ.ne', hτ₀.ne']
  ring

/-- **Lemma 1 (eq. `(11)`)**: For any `G ∈ ℂ^{N × M}`,
`w, w₀ ∈ ℂ^N`, and `τ, τ₀ > 0`, the quadratic-over-linear function `f(w, τ) = ‖G^H w‖² / τ` is
lower bounded at `(w₀, τ₀)` by
`f(w₀, τ₀) + (w̃₀^T G̃ G̃^T / τ₀) (2 w̃ - ((τ + τ₀) / τ₀) w̃₀)`. -/
theorem quadOverLinComplex_ge_tangent {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (w w₀ : EuclideanSpace ℂ (Fin N)) {τ τ₀ : ℝ} (hτ : 0 < τ) (hτ₀ : 0 < τ₀) :
    quadOverLinComplex G w₀ τ₀ +
        ⟪WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ (realLiftVec w₀).ofLp),
          WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ
            ((2 : ℝ) • realLiftVec w - ((τ + τ₀) / τ₀) • realLiftVec w₀).ofLp)⟫_ℝ / τ₀ ≤
      quadOverLinComplex G w τ := by
  let y : EuclideanSpace ℝ (Fin M ⊕ Fin M) :=
    WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ (realLiftVec w).ofLp)
  let y₀ : EuclideanSpace ℝ (Fin M ⊕ Fin M) :=
    WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ (realLiftVec w₀).ofLp)
  have hlin :
      WithLp.toLp 2 ((realLiftMat G)ᵀ *ᵥ
        ((2 : ℝ) • realLiftVec w - ((τ + τ₀) / τ₀) • realLiftVec w₀).ofLp) =
      (2 : ℝ) • y - ((τ + τ₀) / τ₀) • y₀ := by
    ext j
    simp only [y, y₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hlin, quadOverLinComplex_eq_realLift G w τ, quadOverLinComplex_eq_realLift G w₀ τ₀,
    quadOverLinRealLift_def, quadOverLinRealLift_def, ← sub_nonneg]
  change 0 ≤ ‖y‖ ^ 2 / τ - (‖y₀‖ ^ 2 / τ₀ + ⟪y₀, (2 : ℝ) • y - ((τ + τ₀) / τ₀) • y₀⟫_ℝ / τ₀)
  rw [inner_sq_div_sub_tangent y y₀ hτ hτ₀]
  exact div_nonneg (sq_nonneg _) hτ.le

end Papers.arxiv_2001_11255
