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

public import PaperLib.Optimization.SumOfSquares.SOSConvex
public import Papers.arxiv_2005_01136.PolynomialMinimization

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv

/-!
# Polynomial Hessian Convexity and Matrix Putinar Weighted Sum-of-Squares

This module formalizes under standard Lean axioms the polynomial Hessian convexity
characterization on $\mathcal{D} = [-1, 1]^m$, matrix Putinar weighted sum-of-squares (WSOS)
soundness, and the Hessian interpolation operator underlying shape-constrained convex regression
from Coey, Kapelevich, and Vielma, *Solving natural conic formulations with Hypatia.jl*
(`arXiv:2005.01136`, Subsection 5.7):

1. **Exact Hessian-PSD convexity characterization on $[-1, 1]^m$**: pointwise evaluated Hessian
   matrices `hessianEval f x` and the two-sided equivalence
   `convexOn_hypercubeSet_iff_posSemidef_hessianEval` proving that a multivariate real polynomial
   $f \in \mathbb{R}[x_1, \dots, x_m]$ is convex on $[-1, 1]^m$ if and only if
   $\nabla^2 f(x) \succeq 0$ for every $x \in [-1, 1]^m$.
2. **Matrix Putinar weighted SOS soundness and Hessian interpolation operator**: polynomial-matrix
   Lagrange interpolation `matPutinarInterpMat`, pointwise positive semidefiniteness
   `matPutinar_matWsosCone_posSemidef` on `hypercubeSet m` for every vector in
   `matWsosCone m (putinarMatrices g gtilde oBar)`, and the explicit Hessian interpolation operator
   `hessianCoefOp` and matrix `hessianCoefMatrix`.

## Main declarations

- `Papers.arxiv_2005_01136.hessianEval`, `Papers.arxiv_2005_01136.hessianEval_isSymm`,
  `Papers.arxiv_2005_01136.hessianEval_sum`,
  `Papers.arxiv_2005_01136.convexOn_hypercubeSet_iff_posSemidef_hessianEval`.
- `Papers.arxiv_2005_01136.matPutinarInterpMat`,
  `Papers.arxiv_2005_01136.matPutinarInterpMat_isSymm`,
  `Papers.arxiv_2005_01136.matPutinar_matWsosCone_posSemidef`.
- `Papers.arxiv_2005_01136.shapeConRegrPoly`,
  `Papers.arxiv_2005_01136.shapeConRegrPoly_totalDegree_le`,
  `Papers.arxiv_2005_01136.hessianMatrix_totalDegree_le`,
  `Papers.arxiv_2005_01136.shapeConRegrEvalMatrix`,
  `Papers.arxiv_2005_01136.shapeConRegrEvalMatrix_mulVec_apply`,
  `Papers.arxiv_2005_01136.hessianCoefOp`, `Papers.arxiv_2005_01136.hessianCoefMatrix`,
  `Papers.arxiv_2005_01136.hessianCoefMatrix_mulVec_eq`,
  `Papers.arxiv_2005_01136.hessianCoefMatrix_matWsosSlice`.

## Source correspondence

- `sections/testing/shapeconregr.tex` (,
  , , lines 5–23):
  `hessianEval`, `convexOn_hypercubeSet_iff_posSemidef_hessianEval`, `matPutinarInterpMat`,
  `matPutinar_matWsosCone_posSemidef`, `shapeConRegrPoly`, `shapeConRegrEvalMatrix`,
  `hessianCoefOp`, `hessianCoefMatrix`.

## Formalization Notes

- In `sections/testing/polymin.tex` line 13 (referenced by `sections/testing/shapeconregr.tex` line
  21 for the Putinar basis matrices $P$ on $[-1, 1]^m$), the weighted matrix entries are printed as
  $(P_{1 + i})_{u, j} = g_j(o_u)(1 - o_{u, i}^2)$; because the congruence $P_{1 + i} \Theta_{1 + i}
  P_{1 + i}^\top$ squares each factor of $P_{1 + i}$, the exact degree-$2d$ Putinar weight
  $1 - x_i^2 \ge 0$ on $[-1, 1]^m$ requires the square-root factor $\sqrt{1 - o_{u, i}^2}$, which is
  used in `putinarMatrices` (`matPutinar_matWsosCone_posSemidef`; see
  `shapeConRegr_raw_counterexample_m2_k2` in `ShapeConstrainedRegression.lean`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2005_01136

/-! ### 1. Evaluated Hessians and exact convexity characterization on `hypercubeSet m` -/

/-- Pointwise evaluation $\nabla^2 f(x) \in \mathbb{R}^{m \times m}$ of the formal Hessian matrix of
$f \in \mathbb{R}[x_1, \dots, x_m]$ at $x \in \mathbb{R}^m$. -/
noncomputable def hessianEval {m : ℕ} (f : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (Optimization.SumOfSquares.hessianMatrix f).map (MvPolynomial.eval x)

lemma hessianEval_def {m : ℕ} (f : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    hessianEval f x = (Optimization.SumOfSquares.hessianMatrix f).map (MvPolynomial.eval x) :=
  rfl

@[simp, grind =] lemma hessianEval_apply {m : ℕ} (f : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ)
    (a b : Fin m) :
    hessianEval f x a b =
      MvPolynomial.eval x (MvPolynomial.pderiv a (MvPolynomial.pderiv b f)) := rfl

/-- The evaluated Hessian matrix $\nabla^2 f(x)$ is symmetric at every point $x \in \mathbb{R}^m$.
-/
theorem hessianEval_isSymm {m : ℕ} (f : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    (hessianEval f x).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, hessianEval_apply, MvPolynomial.pderiv_comm]

/-- The evaluated Hessian matrix $\nabla^2 f(x)$ is real Hermitian at every $x \in \mathbb{R}^m$. -/
theorem hessianEval_isHermitian {m : ℕ} (f : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    (hessianEval f x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (hessianEval_isSymm f x)

@[simp] lemma hessianEval_zero {m : ℕ} (x : Fin m → ℝ) :
    hessianEval (0 : MvPolynomial (Fin m) ℝ) x = 0 := by ext a b; simp

@[simp] lemma hessianEval_add {m : ℕ} (f g : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    hessianEval (f + g) x = hessianEval f x + hessianEval g x := by ext a b; simp

@[simp] lemma hessianEval_smul {m : ℕ} (c : ℝ) (f : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    hessianEval (c • f) x = c • hessianEval f x := by ext a b; simp

/-- `hessianEval` commutes with finite sums of multivariate polynomials. -/
theorem hessianEval_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) :
    hessianEval (∑ k ∈ s, f k) x = ∑ k ∈ s, hessianEval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih => rw [Finset.sum_insert hk, hessianEval_add, ih, Finset.sum_insert hk]

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ k ∈ s, f k).eval t = ∑ k ∈ s, (f k).eval t := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom t) f s

private noncomputable def linePoly {m : ℕ} (z v : Fin m → ℝ) :
    MvPolynomial (Fin m) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval fun i : Fin m ↦ Polynomial.C (z i) + Polynomial.C (v i) * Polynomial.X

private lemma eval_linePoly {m : ℕ} (z v : Fin m → ℝ) (f : MvPolynomial (Fin m) ℝ) (t : ℝ) :
    (linePoly z v f).eval t = MvPolynomial.eval (z + t • v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [linePoly, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X] at hp ⊢
    rw [hp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma pderiv_X_ite {m : ℕ} (a j : Fin m) :
    MvPolynomial.pderiv a (MvPolynomial.X j : MvPolynomial (Fin m) ℝ) =
      if j = a then 1 else 0 := by
  by_cases h : j = a
  · subst h; simp
  · simp [MvPolynomial.pderiv_X_of_ne h, h]

private lemma derivative_linePoly {m : ℕ} (z v : Fin m → ℝ) (f : MvPolynomial (Fin m) ℝ) :
    Polynomial.derivative (linePoly z v f) =
      ∑ i : Fin m, Polynomial.C (v i) * linePoly z v (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hX : Polynomial.derivative (linePoly z v (MvPolynomial.X j)) = Polynomial.C (v j) := by
      simp [linePoly]
    rw [map_mul, Polynomial.derivative_mul, hp, hX, Finset.sum_mul]
    have hterm : ∀ i : Fin m,
        Polynomial.C (v i) * linePoly z v (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
          Polynomial.C (v i) * linePoly z v (MvPolynomial.pderiv i p) *
            linePoly z v (MvPolynomial.X j) +
          if j = i then linePoly z v p * Polynomial.C (v i) else 0 := fun i ↦ by
      rw [MvPolynomial.pderiv_mul, pderiv_X_ite]
      split_ifs
      · simp only [mul_one, map_add, map_mul]; ring
      · simp only [mul_zero, add_zero, map_mul]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma derivative_two_linePoly_eval {m : ℕ} (z v : Fin m → ℝ)
    (f : MvPolynomial (Fin m) ℝ) (t : ℝ) :
    (Polynomial.derivative (Polynomial.derivative (linePoly z v f))).eval t =
      star v ⬝ᵥ (hessianEval f (z + t • v) *ᵥ v) := by
  rw [derivative_linePoly, map_sum, poly_eval_sum]
  simp only [star_trivial, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.derivative_C_mul, derivative_linePoly, Polynomial.eval_mul, Polynomial.eval_C,
    poly_eval_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_linePoly, hessianEval_apply,
    MvPolynomial.pderiv_comm j i f, mul_comm (v j)]

private lemma deriv_eval_poly_eq (P : Polynomial ℝ) :
    deriv (fun s : ℝ ↦ P.eval s) = fun s : ℝ ↦ P.derivative.eval s :=
  funext fun s ↦ (P.hasDerivAt s).deriv

private lemma deriv2_eval_poly_eq (P : Polynomial ℝ) (s : ℝ) :
    (deriv^[2] fun r : ℝ ↦ P.eval r) s = P.derivative.derivative.eval s := by
  change deriv (deriv fun r : ℝ ↦ P.eval r) s = _
  rw [deriv_eval_poly_eq, deriv_eval_poly_eq]

private lemma tendsto_sum_fin {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_mvEval {m : ℕ} {seq : ℕ → Fin m → ℝ} {x : Fin m → ℝ}
    (hseq : Filter.Tendsto seq Filter.atTop (nhds x)) (p : MvPolynomial (Fin m) ℝ) :
    Filter.Tendsto (fun n ↦ MvPolynomial.eval (seq n) p) Filter.atTop
      (nhds (MvPolynomial.eval x p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact tendsto_const_nhds
  | add q r hq hr => simp only [map_add]; exact hq.add hr
  | mul_X q i hq =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hq.mul (tendsto_pi_nhds.mp hseq i)

private lemma posSemidef_hessianEval_of_mem_openBox {m : ℕ} {f : MvPolynomial (Fin m) ℝ}
    (hf : ConvexOn ℝ (hypercubeSet m) (fun x ↦ MvPolynomial.eval x f)) {z : Fin m → ℝ}
    (hz : ∀ i : Fin m, z i ∈ Set.Ioo (-1 : ℝ) 1) :
    (hessianEval f z).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hessianEval_isHermitian f z) fun v ↦ ?_
  have hmem_nhds :
      (⋂ i : Fin m, {t : ℝ | z i + t * v i ∈ Set.Ioo (-1 : ℝ) 1}) ∈ nhds (0 : ℝ) :=
    Filter.iInter_mem.mpr fun i ↦
      ((continuous_const.add (continuous_id.mul continuous_const)).isOpen_preimage _
        isOpen_Ioo).mem_nhds (by simpa using hz i)
  obtain ⟨a, b, hab0, hab_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hmem_nhds
  have hab_box : ∀ t ∈ Set.Ioo a b, z + t • v ∈ hypercubeSet m := fun t ht i ↦
    Set.Ioo_subset_Icc_self (Set.mem_iInter.mp (hab_sub ht) i)
  let P : Polynomial ℝ := linePoly z v f
  have hconvP : ConvexOn ℝ (Set.Ioo a b) (fun t : ℝ ↦ P.eval t) := by
    refine ⟨convex_Ioo a b, fun s hs t ht α β hα hβ hαβ ↦ ?_⟩
    have hlin : z + (α * s + β * t) • v = α • (z + s • v) + β • (z + t • v) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc z i + (α * s + β * t) * v i
          = (α + β) * z i + (α * s + β * t) * v i := by rw [hαβ, one_mul]
        _ = α * (z i + s * v i) + β * (z i + t * v i) := by ring
    simp only [P, eval_linePoly, smul_eq_mul, hlin]
    exact hf.2 (hab_box s hs) (hab_box t ht) hα hβ hαβ
  have hmono : MonotoneOn (fun t : ℝ ↦ P.derivative.eval t) (Set.Ioo a b) := by
    rw [← deriv_eval_poly_eq P]
    exact hconvP.monotoneOn_deriv fun t _ ↦ (P.hasDerivAt t).differentiableAt
  have hsl : Filter.Tendsto (slope (fun t : ℝ ↦ P.derivative.eval t) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P.derivative.derivative.eval 0)) :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
      (P.derivative.hasDerivAt 0).hasDerivWithinAt
  have hnonneg : 0 ≤ P.derivative.derivative.eval 0 := by
    refine ge_of_tendsto hsl ?_
    filter_upwards [Ioo_mem_nhdsGT hab0.2] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hmono hab0 ⟨hab0.1.trans ht.1, ht.2⟩ ht.1.le)) ht.1.le
  simpa only [P, derivative_two_linePoly_eval, zero_smul, add_zero] using hnonneg

/-- **Exact Hessian-PSD Characterization of Polynomial Convexity on $[-1, 1]^m$**: for every
dimension $m$ and every multivariate polynomial $f \in \mathbb{R}[x_1, \dots, x_m]$, $f$ is convex
on `hypercubeSet m = [-1, 1]^m` if and only if $\nabla^2 f(x)$ is positive semidefinite for all
$x \in [-1, 1]^m$. -/
theorem convexOn_hypercubeSet_iff_posSemidef_hessianEval {m : ℕ} (f : MvPolynomial (Fin m) ℝ) :
    ConvexOn ℝ (hypercubeSet m) (fun x ↦ MvPolynomial.eval x f) ↔
      ∀ x ∈ hypercubeSet m, (hessianEval f x).PosSemidef := by
  refine ⟨fun hf x hx ↦ ?_,
    fun hpsd ↦ ⟨convex_hypercubeSet m, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hessianEval_isHermitian f x) fun v ↦ ?_
    let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hr_pos : ∀ n : ℕ, 0 ≤ r n := fun n ↦ by
      dsimp only [r]
      linarith [show 1 / ((n : ℝ) + 2) ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)]
    have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
      dsimp only [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hmem_open : ∀ (n : ℕ) (i : Fin m), (r n • x) i ∈ Set.Ioo (-1 : ℝ) 1 := fun n i ↦ by
      have hxi := hx i
      simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo]
      exact ⟨by nlinarith [hxi.1, hxi.2, hr_pos n, hr_lt n],
        by nlinarith [hxi.1, hxi.2, hr_pos n, hr_lt n]⟩
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun n ↦ by dsimp; push_cast; ring
    have hr_lim : Filter.Tendsto r Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hx_lim : Filter.Tendsto (fun n : ℕ ↦ r n • x) Filter.atTop (nhds x) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using hr_lim.mul_const (x i)
    have hq_lim : Filter.Tendsto (fun n : ℕ ↦ star v ⬝ᵥ (hessianEval f (r n • x) *ᵥ v))
        Filter.atTop (nhds (star v ⬝ᵥ (hessianEval f x *ᵥ v))) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, hessianEval_apply]
      exact tendsto_sum_fin Finset.univ fun i _ ↦
        Filter.Tendsto.const_mul (v i) (tendsto_sum_fin Finset.univ fun j _ ↦
          (tendsto_mvEval hx_lim _).mul_const (v j))
    exact ge_of_tendsto hq_lim
      (Filter.Eventually.of_forall fun n ↦
        (posSemidef_hessianEval_of_mem_openBox hf (hmem_open n)).dotProduct_mulVec_nonneg v)
  · let P : Polynomial ℝ := linePoly x (y - x) f
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • (y - x) ∈ hypercubeSet m := fun s hs ↦ by
      have hlin : x + s • (y - x) = (1 - s) • x + s • y := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin]
      exact convex_hypercubeSet m hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have hconvP : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s : ℝ ↦ P.eval s) := by
      refine convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
        (fun s _ ↦ (P.hasDerivAt s).differentiableAt.differentiableWithinAt) ?_ fun s hs ↦ ?_
      · rw [deriv_eval_poly_eq]
        exact fun s _ ↦ (P.derivative.hasDerivAt s).differentiableAt.differentiableWithinAt
      · rw [deriv2_eval_poly_eq, derivative_two_linePoly_eval]
        exact (hpsd _ (hseg s hs)).dotProduct_mulVec_nonneg (y - x)
    have hineq := hconvP.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      ha hb hab
    have hb_eq : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
    have hpt : x + b • (y - x) = a • x + b • y := by
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hb_eq] at hineq
    simpa only [P, eval_linePoly, zero_smul, add_zero, one_smul, add_sub_cancel, hpt,
      smul_eq_mul] using hineq

/-! ### 2. Matrix Putinar WSOS soundness and Hessian interpolation operator -/

private lemma totalDegree_finset_sum_le_nat {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {D : ℕ} (hf : ∀ k ∈ s, (f k).totalDegree ≤ D) :
    (∑ k ∈ s, f k).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    rw [Finset.sum_insert hk]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf k (Finset.mem_insert_self k t))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma totalDegree_C_mul_le {σ : Type*} (c : ℝ) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])

private lemma totalDegree_sub_le_max {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    have hq : -q = MvPolynomial.C (-1) * q := by simp
    rw [hq]; exact totalDegree_C_mul_le (-1) q
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left p.totalDegree hneg)

private lemma totalDegree_pderiv_le {σ : Type*} (i : σ) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  change ((MvPolynomial.pderiv i p).support.sup fun s ↦ s.sum fun _ e ↦ e) ≤ p.totalDegree - 1
  refine Finset.sup_le fun s hs ↦ ?_
  have hne : (MvPolynomial.pderiv i p).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hne
  have hdeg := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have hsum : ((s + Finsupp.single i 1).sum fun _ e ↦ e) = (s.sum fun _ e ↦ e) + 1 := by
    change (s + Finsupp.single i 1).degree = s.degree + 1
    rw [map_add, Finsupp.degree_single]
  omega

/-- Every entry of the formal Hessian matrix `hessianMatrix p` has total degree at most
`p.totalDegree - 2`. -/
theorem hessianMatrix_totalDegree_le {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (a b : Fin m) :
    (Optimization.SumOfSquares.hessianMatrix p a b).totalDegree ≤ p.totalDegree - 2 := by
  rw [Optimization.SumOfSquares.hessianMatrix_apply]
  have h1 := totalDegree_pderiv_le b p
  have h2 := totalDegree_pderiv_le a (MvPolynomial.pderiv b p)
  omega

/-- Reconstructs the $m \times m$ symmetric polynomial matrix
$H_{a, b}(x) = \sum_{u=1}^{\bar{U}} W_{a, b, u} \bar{b}_u(x)$ from an interpolant vector
$w \in \mathbb{R}^{\mathrm{sd}(m)\bar{U}}$. -/
noncomputable def matPutinarInterpMat {m Ubar : ℕ}
    (lagrBar : Fin Ubar → MvPolynomial (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin (sdim m * Ubar))) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) ℝ) :=
  Matrix.of fun a b ↦ ∑ u : Fin Ubar, MvPolynomial.C (matWsosSlice w a b u) * lagrBar u

lemma matPutinarInterpMat_def {m Ubar : ℕ}
    (lagrBar : Fin Ubar → MvPolynomial (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin (sdim m * Ubar))) :
    matPutinarInterpMat lagrBar w =
      Matrix.of fun a b ↦ ∑ u : Fin Ubar, MvPolynomial.C (matWsosSlice w a b u) * lagrBar u := rfl

@[simp, grind =] lemma matPutinarInterpMat_apply {m Ubar : ℕ}
    (lagrBar : Fin Ubar → MvPolynomial (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin (sdim m * Ubar))) (a b : Fin m) :
    matPutinarInterpMat lagrBar w a b =
      ∑ u : Fin Ubar, MvPolynomial.C (matWsosSlice w a b u) * lagrBar u := rfl

/-- Every polynomial matrix interpolated via `matPutinarInterpMat` is symmetric. -/
theorem matPutinarInterpMat_isSymm {m Ubar : ℕ}
    (lagrBar : Fin Ubar → MvPolynomial (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin (sdim m * Ubar))) :
    (matPutinarInterpMat lagrBar w).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, matPutinarInterpMat_apply, matWsosSlice_symm w b a]

private lemma quadBlock_nonneg {m s : ℕ} {M : Matrix (Fin (m * s)) (Fin (m * s)) ℝ}
    (hM : M.PosSemidef) (y : Fin m → ℝ) (ξ : Fin s → ℝ) :
    0 ≤ ∑ a : Fin m, ∑ b : Fin m,
      y a * (∑ j₁ : Fin s, ∑ j₂ : Fin s, matBlock M a b j₁ j₂ * ξ j₁ * ξ j₂) * y b := by
  let ζ : Fin (m * s) → ℝ := fun p ↦ y (finProdFinEquiv.symm p).1 * ξ (finProdFinEquiv.symm p).2
  have hζ : ∀ (a : Fin m) (j : Fin s), ζ (finProdFinEquiv (a, j)) = y a * ξ j := fun a j ↦ by
    simp only [ζ, Equiv.symm_apply_apply]
  have hnn := hM.dotProduct_mulVec_nonneg ζ
  have heq : star ζ ⬝ᵥ (M *ᵥ ζ) = ∑ a : Fin m, ∑ b : Fin m,
      y a * (∑ j₁ : Fin s, ∑ j₂ : Fin s, matBlock M a b j₁ j₂ * ξ j₁ * ξ j₂) * y b := by
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have h1 : (∑ a : Fin m, ∑ j₁ : Fin s,
          ζ (finProdFinEquiv (a, j₁)) * ∑ q : Fin (m * s), M (finProdFinEquiv (a, j₁)) q * ζ q) =
        ∑ a : Fin m, ∑ j₁ : Fin s, ∑ b : Fin m, ∑ j₂ : Fin s,
          (y a * ξ j₁) * (matBlock M a b j₁ j₂ * (y b * ξ j₂)) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, hζ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j₂ _ ↦ by rw [hζ, matBlock_apply]
    rw [h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rwa [heq] at hnn

/-- **Matrix Putinar WSOS Soundness on $[-1, 1]^m$**: if `lagrBar` is a unisolvent Lagrange basis
of degree at most `2 * d` (`1 ≤ d`) at nodes `oBar` in `hypercubeSet m`, `g` has total degree at
most `d`, and `gtilde` has total degree at most `d - 1`, then for every
`w ∈ matWsosCone m (putinarMatrices g gtilde oBar)`, the interpolated symmetric polynomial matrix
`matPutinarInterpMat lagrBar w` evaluates to a positive semidefinite matrix at every
`x ∈ hypercubeSet m`. -/
theorem matPutinar_matWsosCone_posSemidef {m d Ubar L Ltilde : ℕ} (hd : 1 ≤ d)
    (g : Fin L → MvPolynomial (Fin m) ℝ) (hg : ∀ j : Fin L, (g j).totalDegree ≤ d)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (hgtilde : ∀ j : Fin Ltilde, (gtilde j).totalDegree ≤ d - 1)
    (oBar : Fin Ubar → (Fin m → ℝ)) (hoBar : ∀ u : Fin Ubar, oBar u ∈ hypercubeSet m)
    (lagrBar : Fin Ubar → MvPolynomial (Fin m) ℝ)
    (hlagrBar : IsUnisolventLagrangeBasis (2 * d) oBar lagrBar)
    {w : EuclideanSpace ℝ (Fin (sdim m * Ubar))}
    (hw : w ∈ matWsosCone m (putinarMatrices g gtilde oBar))
    {x : Fin m → ℝ} (hx : x ∈ hypercubeSet m) :
    ((matPutinarInterpMat lagrBar w).map (MvPolynomial.eval x)).PosSemidef := by
  obtain ⟨Θ, hΘ, hall⟩ := mem_matWsosCone_iff_forall.mp hw
  let B₀ : Fin m → Fin m → Matrix (Fin L) (Fin L) ℝ := fun a b ↦ matBlock (Θ 0) a b
  let Bi : Fin m → Fin m → Fin m → Matrix (Fin Ltilde) (Fin Ltilde) ℝ :=
    fun i a b ↦ matBlock (Θ i.succ) a b
  let S₀ : Fin m → Fin m → MvPolynomial (Fin m) ℝ := fun a b ↦
    ∑ j₁ : Fin L, ∑ j₂ : Fin L, MvPolynomial.C (B₀ a b j₁ j₂) * g j₁ * g j₂
  let Si : Fin m → Fin m → Fin m → MvPolynomial (Fin m) ℝ := fun i a b ↦
    (1 - (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) ^ 2) *
      ∑ j₁ : Fin Ltilde, ∑ j₂ : Fin Ltilde,
        MvPolynomial.C (Bi i a b j₁ j₂) * gtilde j₁ * gtilde j₂
  let QPoly : Fin m → Fin m → MvPolynomial (Fin m) ℝ := fun a b ↦ S₀ a b + ∑ i : Fin m, Si i a b
  have hdeg_weight : ∀ i : Fin m,
      (1 - (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) ^ 2).totalDegree ≤ 2 := fun i ↦
    (totalDegree_sub_le_max _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])))
  have hQ_deg : ∀ a b : Fin m, (QPoly a b).totalDegree ≤ 2 * d := fun a b ↦ by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine totalDegree_finset_sum_le_nat Finset.univ _ fun j₁ _ ↦
        totalDegree_finset_sum_le_nat Finset.univ _ fun j₂ _ ↦ ?_
      calc (MvPolynomial.C (B₀ a b j₁ j₂) * g j₁ * g j₂).totalDegree
          ≤ (MvPolynomial.C (B₀ a b j₁ j₂) * g j₁).totalDegree +
              (g j₂).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ (g j₁).totalDegree + (g j₂).totalDegree :=
            Nat.add_le_add_right (totalDegree_C_mul_le _ _) _
        _ ≤ d + d := Nat.add_le_add (hg j₁) (hg j₂)
        _ = 2 * d := (two_mul d).symm
    · refine totalDegree_finset_sum_le_nat Finset.univ _ fun i _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hgt_deg : (∑ j₁ : Fin Ltilde, ∑ j₂ : Fin Ltilde,
          MvPolynomial.C (Bi i a b j₁ j₂) * gtilde j₁ * gtilde j₂).totalDegree ≤
          2 * (d - 1) := by
        refine totalDegree_finset_sum_le_nat Finset.univ _ fun j₁ _ ↦
          totalDegree_finset_sum_le_nat Finset.univ _ fun j₂ _ ↦ ?_
        calc (MvPolynomial.C (Bi i a b j₁ j₂) * gtilde j₁ * gtilde j₂).totalDegree
            ≤ (MvPolynomial.C (Bi i a b j₁ j₂) * gtilde j₁).totalDegree +
                (gtilde j₂).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ (gtilde j₁).totalDegree + (gtilde j₂).totalDegree :=
              Nat.add_le_add_right (totalDegree_C_mul_le _ _) _
          _ ≤ (d - 1) + (d - 1) := Nat.add_le_add (hgtilde j₁) (hgtilde j₂)
          _ = 2 * (d - 1) := (two_mul (d - 1)).symm
      have hsum_deg := Nat.add_le_add (hdeg_weight i) hgt_deg
      omega
  have hsandwich : ∀ {n : ℕ} (A : Matrix (Fin Ubar) (Fin n) ℝ)
      (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin Ubar),
      (A * M * Aᵀ) u u = ∑ j₁ : Fin n, ∑ j₂ : Fin n, M j₁ j₂ * A u j₁ * A u j₂ := by
    intro n A M u
    rw [Matrix.mul_apply]
    trans ∑ j₂ : Fin n, ∑ j₁ : Fin n, M j₁ j₂ * A u j₁ * A u j₂
    · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j₁ _ ↦ by ring
    · exact Finset.sum_comm
  have hQ_nodes : ∀ (a b : Fin m) (u : Fin Ubar),
      MvPolynomial.eval (oBar u) (QPoly a b) = matWsosSlice w a b u := fun a b u ↦ by
    rw [hall a b u, Fin.sum_univ_succ]
    have hQ_def : QPoly a b = S₀ a b + ∑ i : Fin m, Si i a b := rfl
    rw [hQ_def, map_add]
    congr 1
    · let P₀ : Matrix (Fin Ubar) (Fin L) ℝ := putinarMatrices g gtilde oBar 0
      change MvPolynomial.eval (oBar u) (S₀ a b) = (P₀ * B₀ a b * P₀ᵀ) u u
      rw [hsandwich P₀ (B₀ a b) u]
      simp only [S₀, P₀, map_sum, map_mul, MvPolynomial.eval_C, putinarMatrices_zero_apply]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let Pᵢ : Matrix (Fin Ubar) (Fin Ltilde) ℝ := putinarMatrices g gtilde oBar i.succ
      change MvPolynomial.eval (oBar u) (Si i a b) = (Pᵢ * Bi i a b * Pᵢᵀ) u u
      rw [hsandwich Pᵢ (Bi i a b) u]
      have hsqrt : Real.sqrt (1 - (oBar u i) ^ 2) * Real.sqrt (1 - (oBar u i) ^ 2) =
          1 - (oBar u i) ^ 2 := Real.mul_self_sqrt (hypercubeSet_sub_sq_nonneg (hoBar u) i)
      simp only [Si, Pᵢ, map_mul, map_sub, map_one, map_pow, MvPolynomial.eval_X, map_sum,
        MvPolynomial.eval_C, putinarMatrices_succ_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      calc (1 - (oBar u i) ^ 2) *
            (Bi i a b j₁ j₂ * MvPolynomial.eval (oBar u) (gtilde j₁) *
              MvPolynomial.eval (oBar u) (gtilde j₂))
          = (Real.sqrt (1 - (oBar u i) ^ 2) * Real.sqrt (1 - (oBar u i) ^ 2)) *
              (Bi i a b j₁ j₂ * MvPolynomial.eval (oBar u) (gtilde j₁) *
                MvPolynomial.eval (oBar u) (gtilde j₂)) := by rw [hsqrt]
        _ = Bi i a b j₁ j₂ *
              (MvPolynomial.eval (oBar u) (gtilde j₁) * Real.sqrt (1 - (oBar u i) ^ 2)) *
              (MvPolynomial.eval (oBar u) (gtilde j₂) * Real.sqrt (1 - (oBar u i) ^ 2)) := by ring
  have hH_eq : ∀ a b : Fin m, matPutinarInterpMat lagrBar w a b = QPoly a b := fun a b ↦ by
    have hrep := hlagrBar.2.2 (QPoly a b) (hQ_deg a b)
    rw [matPutinarInterpMat_apply]
    simpa only [hQ_nodes a b] using hrep.symm
  have hHerm : ((matPutinarInterpMat lagrBar w).map (MvPolynomial.eval x)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    rw [(matPutinarInterpMat_isSymm lagrBar w).apply a b]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun y ↦ ?_
  let val : Fin m → Fin m → Fin m → ℝ := fun i a b ↦
    ∑ j₁ : Fin Ltilde, ∑ j₂ : Fin Ltilde,
      Bi i a b j₁ j₂ * MvPolynomial.eval x (gtilde j₁) * MvPolynomial.eval x (gtilde j₂)
  have hquad_eq : star y ⬝ᵥ (((matPutinarInterpMat lagrBar w).map (MvPolynomial.eval x)) *ᵥ y) =
      (∑ a : Fin m, ∑ b : Fin m,
        y a * (∑ j₁ : Fin L, ∑ j₂ : Fin L, B₀ a b j₁ j₂ *
          MvPolynomial.eval x (g j₁) * MvPolynomial.eval x (g j₂)) * y b) +
      ∑ i : Fin m, (1 - (x i) ^ 2) * (∑ a : Fin m, ∑ b : Fin m, y a * val i a b * y b) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, hH_eq, QPoly, S₀, Si,
      map_add, map_sum, map_mul, map_sub, map_one, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    · change (∑ a : Fin m, y a * ∑ b : Fin m, (∑ i : Fin m, (1 - x i ^ 2) * val i a b) * y b) =
        ∑ i : Fin m, (1 - x i ^ 2) * ∑ a : Fin m, ∑ b : Fin m, y a * val i a b * y b
      calc (∑ a : Fin m, y a * ∑ b : Fin m, (∑ i : Fin m, (1 - x i ^ 2) * val i a b) * y b)
          = ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m,
              (1 - x i ^ 2) * (y a * val i a b * y b) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ a : Fin m, ∑ i : Fin m, ∑ b : Fin m,
              (1 - x i ^ 2) * (y a * val i a b * y b) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin m, ∑ a : Fin m, ∑ b : Fin m,
              (1 - x i ^ 2) * (y a * val i a b * y b) := Finset.sum_comm
        _ = ∑ i : Fin m, (1 - x i ^ 2) * ∑ a : Fin m, ∑ b : Fin m, y a * val i a b * y b := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
  rw [hquad_eq]
  refine add_nonneg (quadBlock_nonneg (hΘ 0) y fun j ↦ MvPolynomial.eval x (g j)) ?_
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hypercubeSet_sub_sq_nonneg hx i)
    (quadBlock_nonneg (hΘ i.succ) y fun j ↦ MvPolynomial.eval x (gtilde j))

/-- Interpolant polynomial $f_\rho(x) = \sum_{v=1}^U \rho_v b_v(x)$ associated to coefficient vector
$\rho \in \mathbb{R}^U$ in basis `lagr`. -/
noncomputable def shapeConRegrPoly {m U : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    MvPolynomial (Fin m) ℝ :=
  ∑ v : Fin U, MvPolynomial.C (ρ v) * lagr v

lemma shapeConRegrPoly_def {m U : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    shapeConRegrPoly lagr ρ = ∑ v : Fin U, MvPolynomial.C (ρ v) * lagr v := rfl

@[simp] lemma shapeConRegrPoly_zero {m U : ℕ} (lagr : Fin U → MvPolynomial (Fin m) ℝ) :
    shapeConRegrPoly lagr 0 = 0 := by simp [shapeConRegrPoly_def]

lemma shapeConRegrPoly_add {m U : ℕ} (lagr : Fin U → MvPolynomial (Fin m) ℝ)
    (ρ₁ ρ₂ : EuclideanSpace ℝ (Fin U)) :
    shapeConRegrPoly lagr (ρ₁ + ρ₂) = shapeConRegrPoly lagr ρ₁ + shapeConRegrPoly lagr ρ₂ := by
  simp only [shapeConRegrPoly_def, PiLp.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma shapeConRegrPoly_smul {m U : ℕ} (lagr : Fin U → MvPolynomial (Fin m) ℝ)
    (c : ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    shapeConRegrPoly lagr (c • ρ) = c • shapeConRegrPoly lagr ρ := by
  simp only [shapeConRegrPoly_def, PiLp.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul,
    Finset.mul_sum, map_mul, mul_assoc]

/-- Pointwise evaluation formula for `shapeConRegrPoly lagr ρ`. -/
theorem shapeConRegrPoly_eval {m U : ℕ} (lagr : Fin U → MvPolynomial (Fin m) ℝ)
    (ρ : EuclideanSpace ℝ (Fin U)) (x : Fin m → ℝ) :
    MvPolynomial.eval x (shapeConRegrPoly lagr ρ) =
      ∑ v : Fin U, ρ v * MvPolynomial.eval x (lagr v) := by
  simp [shapeConRegrPoly_def]

/-- Total-degree bound for `shapeConRegrPoly lagr ρ` from a uniform bound on `lagr`. -/
theorem shapeConRegrPoly_totalDegree_le {m U D : ℕ}
    {lagr : Fin U → MvPolynomial (Fin m) ℝ} (hlagr : ∀ v : Fin U, (lagr v).totalDegree ≤ D)
    (ρ : EuclideanSpace ℝ (Fin U)) :
    (shapeConRegrPoly lagr ρ).totalDegree ≤ D :=
  totalDegree_finset_sum_le_nat Finset.univ _ fun v _ ↦
    (totalDegree_C_mul_le _ _).trans (hlagr v)

/-- Design evaluation matrix $B \in \mathbb{R}^{N \times U}$ with entries $B_{i, v} = b_v(z_i)$ at
feature observations $z_1, \dots, z_N \in \mathbb{R}^m$. -/
noncomputable def shapeConRegrEvalMatrix {m N U : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (z : Fin N → (Fin m → ℝ)) :
    Matrix (Fin N) (Fin U) ℝ :=
  Matrix.of fun i v ↦ MvPolynomial.eval (z i) (lagr v)

lemma shapeConRegrEvalMatrix_def {m N U : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (z : Fin N → (Fin m → ℝ)) :
    shapeConRegrEvalMatrix lagr z = Matrix.of fun i v ↦ MvPolynomial.eval (z i) (lagr v) := rfl

@[simp, grind =] lemma shapeConRegrEvalMatrix_apply {m N U : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (z : Fin N → (Fin m → ℝ)) (i : Fin N) (v : Fin U) :
    shapeConRegrEvalMatrix lagr z i v = MvPolynomial.eval (z i) (lagr v) := rfl

/-- Multiplying `shapeConRegrEvalMatrix lagr z` by `ρ` evaluates `shapeConRegrPoly lagr ρ` at each
observation `z i`. -/
theorem shapeConRegrEvalMatrix_mulVec_apply {m N U : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (z : Fin N → (Fin m → ℝ))
    (ρ : EuclideanSpace ℝ (Fin U)) (i : Fin N) :
    (shapeConRegrEvalMatrix lagr z *ᵥ ρ.ofLp) i =
      MvPolynomial.eval (z i) (shapeConRegrPoly lagr ρ) := by
  simp only [Matrix.mulVec, dotProduct, shapeConRegrEvalMatrix_apply, shapeConRegrPoly_eval]
  exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-- Continuous linear Hessian evaluation-vectorization operator
$\rho \mapsto \mathrm{ofPointSymmMat}((\nabla^2 f_\rho(\bar{o}_u))_{u=1}^{\bar{U}}) \in
\mathbb{R}^{\mathrm{sd}(m)\bar{U}}$. -/
noncomputable def hessianCoefOp {m U Ubar : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (oBar : Fin Ubar → (Fin m → ℝ)) :
    EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin (sdim m * Ubar)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ρ ↦
        ofPointSymmMat fun u : Fin Ubar ↦ hessianEval (shapeConRegrPoly lagr ρ) (oBar u)
      map_add' := fun ρ₁ ρ₂ ↦ by
        have hfun : (fun u : Fin Ubar ↦ hessianEval (shapeConRegrPoly lagr (ρ₁ + ρ₂)) (oBar u)) =
            (fun u ↦ hessianEval (shapeConRegrPoly lagr ρ₁) (oBar u)) +
              (fun u ↦ hessianEval (shapeConRegrPoly lagr ρ₂) (oBar u)) := by
          ext u a b; simp [shapeConRegrPoly_add]
        rw [hfun, ofPointSymmMat_add]
      map_smul' := fun c ρ ↦ by
        have hfun : (fun u : Fin Ubar ↦ hessianEval (shapeConRegrPoly lagr (c • ρ)) (oBar u)) =
            c • (fun u ↦ hessianEval (shapeConRegrPoly lagr ρ) (oBar u)) := by
          ext u a b; simp [shapeConRegrPoly_smul]
        rw [RingHom.id_apply, hfun, ofPointSymmMat_smul] }

@[simp, grind =] lemma hessianCoefOp_apply {m U Ubar : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (oBar : Fin Ubar → (Fin m → ℝ))
    (ρ : EuclideanSpace ℝ (Fin U)) :
    hessianCoefOp lagr oBar ρ =
      ofPointSymmMat fun u : Fin Ubar ↦ hessianEval (shapeConRegrPoly lagr ρ) (oBar u) := rfl

/-- The `(a, b)` symmetric slice of `hessianCoefOp lagr oBar ρ` at node `u` equals the `(a, b)`
entry of `∇² f_ρ(oBar u)`. -/
theorem hessianCoefOp_matWsosSlice {m U Ubar : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (oBar : Fin Ubar → (Fin m → ℝ))
    (ρ : EuclideanSpace ℝ (Fin U)) (a b : Fin m) (u : Fin Ubar) :
    matWsosSlice (hessianCoefOp lagr oBar ρ) a b u =
      MvPolynomial.eval (oBar u)
        (Optimization.SumOfSquares.hessianMatrix (shapeConRegrPoly lagr ρ) a b) := by
  rw [hessianCoefOp_apply,
    matWsosSlice_ofPointSymmMat (fun u' ↦ hessianEval_isSymm _ (oBar u')) a b u]
  rfl

/-- Explicit Hessian interpolation matrix $F \in \mathbb{R}^{(\mathrm{sd}(m)\bar{U}) \times U}$
whose $v$-th column is the symmetric-scaled vectorization of
$(\nabla^2 b_v(\bar{o}_u))_{u=1}^{\bar{U}}$. -/
noncomputable def hessianCoefMatrix {m U Ubar : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (oBar : Fin Ubar → (Fin m → ℝ)) :
    Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ :=
  Matrix.of fun idx v ↦ ofPointSymmMat (fun u : Fin Ubar ↦ hessianEval (lagr v) (oBar u)) idx

lemma hessianCoefMatrix_def {m U Ubar : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (oBar : Fin Ubar → (Fin m → ℝ)) :
    hessianCoefMatrix lagr oBar =
      Matrix.of fun idx v ↦
        ofPointSymmMat (fun u : Fin Ubar ↦ hessianEval (lagr v) (oBar u)) idx := rfl

@[simp, grind =] lemma hessianCoefMatrix_apply {m U Ubar : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (oBar : Fin Ubar → (Fin m → ℝ))
    (idx : Fin (sdim m * Ubar)) (v : Fin U) :
    hessianCoefMatrix lagr oBar idx v =
      ofPointSymmMat (fun u : Fin Ubar ↦ hessianEval (lagr v) (oBar u)) idx := rfl

private lemma ofPointSymmMat_finset_sum {t d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin d → Matrix (Fin t) (Fin t) ℝ) :
    ofPointSymmMat (∑ v ∈ s, f v) = ∑ v ∈ s, ofPointSymmMat (f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert v r hv ih => rw [Finset.sum_insert hv, ofPointSymmMat_add, ih, Finset.sum_insert hv]

/-- Matrix–vector action of `hessianCoefMatrix lagr oBar` coincides identically with
`hessianCoefOp lagr oBar`. -/
theorem hessianCoefMatrix_mulVec_eq {m U Ubar : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (oBar : Fin Ubar → (Fin m → ℝ))
    (ρ : EuclideanSpace ℝ (Fin U)) :
    WithLp.toLp 2 (hessianCoefMatrix lagr oBar *ᵥ ρ.ofLp) = hessianCoefOp lagr oBar ρ := by
  have hfun : (fun u : Fin Ubar ↦ hessianEval (shapeConRegrPoly lagr ρ) (oBar u)) =
      ∑ v : Fin U, ρ v • (fun u : Fin Ubar ↦ hessianEval (lagr v) (oBar u)) := by
    ext u a b
    simp only [shapeConRegrPoly_def, hessianEval_sum, Matrix.sum_apply, Finset.sum_apply,
      Pi.smul_apply, Matrix.smul_apply, ← MvPolynomial.smul_eq_C_mul, hessianEval_smul]
  rw [hessianCoefOp_apply, hfun, ofPointSymmMat_finset_sum]
  ext idx
  simp only [Matrix.mulVec, dotProduct, hessianCoefMatrix_apply, ofPointSymmMat_smul]
  change (∑ v : Fin U, ofPointSymmMat (fun u ↦ hessianEval (lagr v) (oBar u)) idx * ρ v) =
    (∑ v : Fin U, ρ v • ofPointSymmMat (fun u ↦ hessianEval (lagr v) (oBar u))) idx
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-- The `(a, b)` slice of `hessianCoefMatrix lagr oBar *ᵥ ρ` equals the `(a, b)` Hessian polynomial
evaluated at `oBar u`. -/
theorem hessianCoefMatrix_matWsosSlice {m U Ubar : ℕ}
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (oBar : Fin Ubar → (Fin m → ℝ))
    (ρ : EuclideanSpace ℝ (Fin U)) (a b : Fin m) (u : Fin Ubar) :
    matWsosSlice (WithLp.toLp 2 (hessianCoefMatrix lagr oBar *ᵥ ρ.ofLp)) a b u =
      MvPolynomial.eval (oBar u)
        (Optimization.SumOfSquares.hessianMatrix (shapeConRegrPoly lagr ρ) a b) := by
  rw [hessianCoefMatrix_mulVec_eq, hessianCoefOp_matWsosSlice]

end Papers.arxiv_2005_01136
