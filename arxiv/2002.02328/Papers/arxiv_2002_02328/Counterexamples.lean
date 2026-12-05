module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Chalvidal, Emilie Chouzenoux,
   "Block Distributed Majorize-Minimize Memory Gradient Algorithm and its application to 3D
   image restoration", arXiv:2002.02328 (v1), https://arxiv.org/abs/2002.02328v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02328.QuadraticMajorant

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples for Source Statements Under Standing Assumptions

This module formalizes concrete counterexamples on genuine Euclidean, matrix, and Master/Worker
state carriers for the literal statements in Chalvidal and Chouzenoux (`arXiv:2002.02328v1`),
verified under standard Lean axioms. Every witness satisfies all standing smoothness,
lower-boundedness, semialgebraicity, Lipschitz-gradient, positive-definite majorant, block
disjointness, delay, and curvature assumptions applicable to its setting.

## Main declarations

- `Papers.arxiv_2002_02328.cFoldDisjointBlocks_fin_one_iff`,
  `counterexample_cFoldDisjointBlocks_single_worker`,
  `counterexample_cFoldDisjointBlocks_overlap_and_activeUnion`: contrast between the literal
  $C$-fold intersection condition `CFoldDisjointBlocks` and `PairwiseDisjointBlocks`, including
  failure of the active-union update identity when two workers share a coordinate.
- `Papers.arxiv_2002_02328.counterexample_literalMinimizerCoeffFinTwo`: failure of both
  `+literalMinimizerCoeffFinTwo` and `-literalMinimizerCoeffFinTwo` to minimize the quadratic
  majorant on $\mathbb{R}^2$, whereas `bd3mgWorkerStep` attains the exact minimum `0`.
- `Papers.arxiv_2002_02328.counterexample_async_mm_descent_display`: three-worker asynchronous
  execution on $\mathbb{R}^3$ where $Q_{(\mathcal{S}_c^k)}(x^{k+1}_{(\mathcal{S}_c^k)},
  x^{k,\delta_k}) < f(x^{k+1})$ strictly at $k = 2$.
- `Papers.arxiv_2002_02328.counterexample_theo_bd3mg_unbounded_trajectory`: synchronous bounded,
  smooth, semialgebraic rational objective $(1 + x_0^2)^{-1}$ on $\mathbb{R}^1$ whose `BD3MG`
  iterates strictly increase without bound and admit no limit point.
- `Papers.arxiv_2002_02328.counterexample_theo_bd3mg_activeUnion_starvation`,
  `counterexample_paperLatencyDelay_stale_worker`: two-worker executions on the coercive quadratic
  $\frac{1}{2}\|x\|^2$ showing coordinate starvation under `HasBoundedActiveUnionDelay` and nonzero
  in-flight worker latency when `paperLatencyDelay` of `activeUnion` vanishes identically.
- `Papers.arxiv_2002_02328.counterexample_theo_bd3mg_gamma_upper_bound_freezing`: round-robin
  two-worker `MasterState` execution on $\frac{1}{2}\|x\|^2$ satisfying `HasEssentialCyclicBlocks`,
  iterate boundedness, and `HasLiteralMajorantCurvature` while growing $A(x^{k,\delta_k})$ freezes
  the iterates at a non-stationary limit.

## Source correspondence

- `main.tex` (, line 159;
  , lines 184, 201–203): `CFoldDisjointBlocks` vs
  `PairwiseDisjointBlocks` and the active-union update formula.
- `main.tex` (, line 170;
  , lines 219–220): `literalMinimizerCoeffFinTwo` vs `bd3mgWorkerStep`.
- `main.tex` (, line 249): asynchronous
  majorant evaluation vs global objective value $f(x^{k+1})$.
- `main.tex` (, , ,
  , lines 273–379): necessity of iterate boundedness, updated-block progress
  with actual worker read delays, and upper curvature control on
  $A_{(\mathcal{S}_k)}(x^{k,\delta_k})$.

## Formalization Notes

Each theorem in this module supplies a concrete, assumption-satisfying counterexample corresponding
to the repaired formulations in `QuadraticMajorant.lean` and `Convergence.lean` (documented in
`README.md#formalization-notes` against `arXiv:2002.02328v1`).
-/

@[expose] public section

open scoped Matrix InnerProductSpace MatrixOrder Gradient NNReal Topology

namespace Papers.arxiv_2002_02328

/-! ### 1. Reusable Objective Calculus and Isotropic Step Helpers -/

section ObjectiveHelpers

/-- Isotropic `bd3mgWorkerStep` evaluation: for `0 < α`, `bd3mgWorkerStep` with `α • 1` equals
`-(α⁻¹ • blockGrad f S x)` for any block `S` and memory vector `dMem`. -/
private lemma bd3mgWorkerStep_smul_one {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) {α : ℝ}
    (hα : 0 < α) (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (dMem : EuclideanSpace ℝ S) :
    bd3mgWorkerStep f S (α • (1 : Matrix S S ℝ)) x dMem = -(α⁻¹ • blockGrad f S x) := by
  rw [← asyncCGStep_def, asyncCGStep_eq_asyncGDStep f hα S x dMem, asyncGDStep_eq f hα S x]

private lemma smul_one_le_smul_one {I : Type*} [Finite I] [DecidableEq I] {a b : ℝ}
    (hab : a ≤ b) : a • (1 : Matrix I I ℝ) ≤ b • (1 : Matrix I I ℝ) := by
  cases nonempty_fintype I
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (sub_nonneg.mpr hab)

/-- Half-squared-norm objective `z ↦ (1 / 2) * ‖z‖ ^ 2` on `EuclideanSpace ℝ (Fin N)`. -/
private noncomputable def halfNormSqObj {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ‖z‖ ^ 2

private lemma halfNormSqObj_apply {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    halfNormSqObj z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl

private lemma hasGradientAt_halfNormSqObj {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt halfNormSqObj z z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext y
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  ring

private lemma gradient_halfNormSqObj {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    gradient halfNormSqObj z = z :=
  (hasGradientAt_halfNormSqObj z).gradient

private lemma isSmoothSemialgebraicObjective_halfNormSqObj (N : ℕ) :
    IsSmoothSemialgebraicObjective (halfNormSqObj (N := N)) 1 := by
  rw [isSmoothSemialgebraicObjective_iff]
  refine ⟨fun z ↦ (hasGradientAt_halfNormSqObj z).differentiableAt,
    ⟨0, by rintro _ ⟨z, rfl⟩; rw [halfNormSqObj_apply]; positivity⟩, ?_, zero_lt_one, ?_⟩
  · let p : Unit → MvPolynomial (Fin N) ℝ :=
      fun _ ↦ ∑ i : Fin N, MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X i ^ 2
    rw [← TauCeti.isSemialgebraicOn_univ]
    refine (TauCeti.isSemialgebraicMap_eval p).isSemialgebraicOn
      TauCeti.isSemialgebraic_univ |>.congr fun x _ ↦ ?_
    funext u
    simp only [p, halfNormSqObj_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      Finset.mul_sum, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
  · have hgrad : gradient (halfNormSqObj (N := N)) = id := funext gradient_halfNormSqObj
    rw [hgrad, Real.toNNReal_one]
    exact LipschitzWith.id

/-- Gradient of a half-squared affine functional `x ↦ (1 / 2) * (⟪u, x⟫_ℝ + c) ^ 2`. -/
private lemma hasGradientAt_half_inner_add_sq {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * (⟪u, z⟫_ℝ + c) ^ 2) ((⟪u, x⟫_ℝ + c) • u) x := by
  let s : ℝ := ⟪u, x⟫_ℝ + c
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ ⟪u, z⟫_ℝ + c) (innerSL ℝ u) x := by
    simpa using (innerSL ℝ u).hasFDerivAt.add_const c
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) s s := by
    convert (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) using 1; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hsq.comp_hasFDerivAt x hlin).congr_fderiv ?_
  ext y
  simp only [innerSL_apply_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real, s]

/-- Coupled quadratic objective `(1 / 2) * (x₀ - x₂) ^ 2 + (1 / 2) * (x₂ + 156) ^ 2` on `ℝ^3`. -/
private noncomputable def asyncDescentObj (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp 0 - x.ofLp 2) ^ 2 + (1 / 2 : ℝ) * (x.ofLp 2 + 156) ^ 2

private lemma asyncDescentObj_apply (x : EuclideanSpace ℝ (Fin 3)) :
    asyncDescentObj x =
      (1 / 2 : ℝ) * (x.ofLp 0 - x.ofLp 2) ^ 2 + (1 / 2 : ℝ) * (x.ofLp 2 + 156) ^ 2 := rfl

private lemma hasGradientAt_asyncDescentObj (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt asyncDescentObj
      (WithLp.toLp 2 ![x.ofLp 0 - x.ofLp 2, 0, -x.ofLp 0 + 2 * x.ofLp 2 + 156]) x := by
  let u₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, -1]
  let u₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hu₁ : ∀ z : EuclideanSpace ℝ (Fin 3), ⟪u₁, z⟫_ℝ + 0 = z.ofLp 0 - z.ofLp 2 := fun z ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_three, u₁]; ring
  have hu₂ : ∀ z : EuclideanSpace ℝ (Fin 3), ⟪u₂, z⟫_ℝ + 156 = z.ofLp 2 + 156 := fun z ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_three, u₂]
  have h1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_half_inner_add_sq u₁ 0 x)
  have h2 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_half_inner_add_sq u₂ 156 x)
  have hfun : asyncDescentObj = fun z ↦
      (1 / 2 : ℝ) * (⟪u₁, z⟫_ℝ + 0) ^ 2 + (1 / 2 : ℝ) * (⟪u₂, z⟫_ℝ + 156) ^ 2 := by
    ext z; rw [asyncDescentObj_apply, hu₁ z, hu₂ z]
  have hvec : (⟪u₁, x⟫_ℝ + 0) • u₁ + (⟪u₂, x⟫_ℝ + 156) • u₂ =
      WithLp.toLp 2 ![x.ofLp 0 - x.ofLp 2, 0, -x.ofLp 0 + 2 * x.ofLp 2 + 156] := by
    rw [hu₁ x, hu₂ x]; ext i; fin_cases i
    · simp [u₁, u₂]
    · simp [u₁, u₂]
    · simp [u₁, u₂]; ring
  rw [hfun, ← hvec, hasGradientAt_iff_hasFDerivAt, map_add]
  exact h1.add h2

private lemma gradient_asyncDescentObj (x : EuclideanSpace ℝ (Fin 3)) :
    gradient asyncDescentObj x =
      WithLp.toLp 2 ![x.ofLp 0 - x.ofLp 2, 0, -x.ofLp 0 + 2 * x.ofLp 2 + 156] :=
  (hasGradientAt_asyncDescentObj x).gradient

private lemma isSmoothSemialgebraicObjective_asyncDescentObj :
    IsSmoothSemialgebraicObjective asyncDescentObj 3 := by
  rw [isSmoothSemialgebraicObjective_iff]
  refine ⟨fun x ↦ (hasGradientAt_asyncDescentObj x).differentiableAt,
    ⟨0, by rintro _ ⟨x, rfl⟩; rw [asyncDescentObj_apply]; positivity⟩, ?_, by norm_num, ?_⟩
  · let p : Unit → MvPolynomial (Fin 3) ℝ := fun _ ↦
      MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 0 - MvPolynomial.X 2) ^ 2 +
        MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 2 + MvPolynomial.C 156) ^ 2
    rw [← TauCeti.isSemialgebraicOn_univ]
    refine (TauCeti.isSemialgebraicMap_eval p).isSemialgebraicOn
      TauCeti.isSemialgebraic_univ |>.congr fun x _ ↦ ?_
    funext u; simp [p, asyncDescentObj_apply]
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.coe_toNNReal 3 (by norm_num), dist_eq_norm, dist_eq_norm, gradient_asyncDescentObj,
      gradient_asyncDescentObj]
    let a : ℝ := x.ofLp 0 - y.ofLp 0
    let b : ℝ := x.ofLp 1 - y.ofLp 1
    let c : ℝ := x.ofLp 2 - y.ofLp 2
    have hxy : ‖x - y‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, a, b, c]
    have hgrad_sq : ‖WithLp.toLp 2 ![x.ofLp 0 - x.ofLp 2, 0, -x.ofLp 0 + 2 * x.ofLp 2 + 156] -
        WithLp.toLp 2 ![y.ofLp 0 - y.ofLp 2, 0, -y.ofLp 0 + 2 * y.ofLp 2 + 156]‖ ^ 2 =
        (a - c) ^ 2 + (-a + 2 * c) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [a, c]; ring
    have hring : (3 * ‖x - y‖) ^ 2 - ((a - c) ^ 2 + (-a + 2 * c) ^ 2) =
        9 * (‖x - y‖ ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) + 4 * a ^ 2 + 3 * (a + c) ^ 2 + c ^ 2 +
          9 * b ^ 2 := by ring
    have hsq : ‖WithLp.toLp 2 ![x.ofLp 0 - x.ofLp 2, 0, -x.ofLp 0 + 2 * x.ofLp 2 + 156] -
        WithLp.toLp 2 ![y.ofLp 0 - y.ofLp 2, 0, -y.ofLp 0 + 2 * y.ofLp 2 + 156]‖ ^ 2 ≤
        (3 * ‖x - y‖) ^ 2 := by
      nlinarith [hxy, hgrad_sq, hring, sq_nonneg a, sq_nonneg (a + c), sq_nonneg c, sq_nonneg b]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x.ofLp 0 - x.ofLp 2, 0,
        -x.ofLp 0 + 2 * x.ofLp 2 + 156] -
      WithLp.toLp 2 ![y.ofLp 0 - y.ofLp 2, 0, -y.ofLp 0 + 2 * y.ofLp 2 + 156]),
      norm_nonneg (x - y)]

/-- Rational smooth semialgebraic objective `x ↦ (1 + x₀ ^ 2)⁻¹` on `EuclideanSpace ℝ (Fin 1)`. -/
private noncomputable def invOneAddSqObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 + (x.ofLp 0) ^ 2)⁻¹

private lemma invOneAddSqObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    invOneAddSqObj x = (1 + (x.ofLp 0) ^ 2)⁻¹ := rfl

private lemma hasGradientAt_invOneAddSqObj (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt invOneAddSqObj
      (WithLp.toLp 2 ![-2 * x.ofLp 0 / (1 + (x.ofLp 0) ^ 2) ^ 2]) x := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let t : ℝ := x.ofLp 0
  have he₀ : ∀ z : EuclideanSpace ℝ (Fin 1), ⟪e₀, z⟫_ℝ = z.ofLp 0 := fun z ↦ by
    simp [PiLp.inner_apply, e₀]
  have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t) using 1; ring
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) (-2 * t / (1 + t ^ 2) ^ 2) t := by
    convert hpoly.inv (by positivity : (1 : ℝ) + t ^ 2 ≠ 0) using 1; ring
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (innerSL ℝ e₀) x := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) = fun z ↦ ⟪e₀, z⟫_ℝ :=
      funext fun z ↦ (he₀ z).symm
    rw [hfun]; exact (innerSL ℝ e₀).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hinv.comp_hasFDerivAt x hlin).congr_fderiv ?_
  ext y
  simp only [innerSL_apply_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply', RCLike.conj_to_real, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero, he₀ y, t]

private lemma gradient_invOneAddSqObj (x : EuclideanSpace ℝ (Fin 1)) :
    gradient invOneAddSqObj x = WithLp.toLp 2 ![-2 * x.ofLp 0 / (1 + (x.ofLp 0) ^ 2) ^ 2] :=
  (hasGradientAt_invOneAddSqObj x).gradient

private lemma abs_invOneAddSq_deriv_sub_le (s t : ℝ) :
    |-2 * s / (1 + s ^ 2) ^ 2 - -2 * t / (1 + t ^ 2) ^ 2| ≤ 2 * |s - t| := by
  let numFac : ℝ := -2 + 4 * s * t + 2 * s * t * (s ^ 2 + s * t + t ^ 2)
  let denFac : ℝ := (1 + s ^ 2) ^ 2 * (1 + t ^ 2) ^ 2
  have hden_pos : 0 < denFac := by positivity
  have hdiff : -2 * s / (1 + s ^ 2) ^ 2 - -2 * t / (1 + t ^ 2) ^ 2 =
      (s - t) * (numFac / denFac) := by
    have hs : (1 + s ^ 2) ^ 2 ≠ 0 := by positivity
    have ht : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
    dsimp only [numFac, denFac]; field_simp; ring
  have hlo : -2 * denFac ≤ numFac := by
    have hsos : 2 * denFac + numFac =
        (2 * s + t) ^ 2 + 3 * t ^ 2 + (s ^ 2 + s * t) ^ 2 + (t ^ 2 + s * t) ^ 2 + s ^ 4 + t ^ 4 +
          8 * (s * t) ^ 2 + 4 * (s ^ 2 * t) ^ 2 + 4 * (s * t ^ 2) ^ 2 +
          2 * (s ^ 2 * t ^ 2) ^ 2 := by dsimp only [numFac, denFac]; ring
    linarith [show (0 : ℝ) ≤ 2 * denFac + numFac by rw [hsos]; positivity]
  have hhi : numFac ≤ 2 * denFac := by
    have hsos : 2 * denFac - numFac =
        4 + (2 * s - t) ^ 2 + 3 * t ^ 2 + (s ^ 2 - s * t) ^ 2 + (t ^ 2 - s * t) ^ 2 + s ^ 4 +
          t ^ 4 + 4 * (s * t) ^ 2 + 4 * (s ^ 2 * t) ^ 2 + 4 * (s * t ^ 2) ^ 2 +
          2 * (s ^ 2 * t ^ 2) ^ 2 := by dsimp only [numFac, denFac]; ring
    linarith [show (0 : ℝ) ≤ 2 * denFac - numFac by rw [hsos]; positivity]
  have hquot : |numFac / denFac| ≤ 2 := by
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]; exact abs_le.mpr ⟨by linarith, hhi⟩
  rw [hdiff, abs_mul, mul_comm 2 |s - t|]
  exact mul_le_mul_of_nonneg_left hquot (abs_nonneg (s - t))

private lemma isSmoothSemialgebraicObjective_invOneAddSqObj :
    IsSmoothSemialgebraicObjective invOneAddSqObj 2 := by
  rw [isSmoothSemialgebraicObjective_iff]
  refine ⟨fun x ↦ (hasGradientAt_invOneAddSqObj x).differentiableAt,
    ⟨0, by rintro _ ⟨x, rfl⟩; rw [invOneAddSqObj_apply]; positivity⟩, ?_, by norm_num, ?_⟩
  · rw [← TauCeti.isSemialgebraicOn_univ]
    let p : Unit → MvPolynomial (Fin 1 ⊕ Unit) ℝ := fun _ ↦
      (1 + MvPolynomial.X (Sum.inl 0) ^ 2) * MvPolynomial.X (Sum.inr ()) - 1
    refine TauCeti.isSemialgebraicOn_of_forall_eq_iff TauCeti.isSemialgebraic_univ p fun x _ y ↦ ?_
    simp only [p, invOneAddSqObj_apply, Unique.forall_iff, funext_iff, map_sub, map_mul,
      map_add, map_one, map_pow, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    have hpos : (1 : ℝ) + x 0 ^ 2 ≠ 0 := by positivity
    refine ⟨fun hy ↦ by rw [← hy, mul_inv_cancel₀ hpos, sub_self], fun hzero ↦ ?_⟩
    have hmul : (1 + x 0 ^ 2) * y () = 1 := sub_eq_zero.mp hzero
    exact (mul_left_cancel₀ hpos (by rw [hmul, mul_inv_cancel₀ hpos])).symm
  · rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [Real.coe_toNNReal 2 (by norm_num), dist_eq_norm, dist_eq_norm, gradient_invOneAddSqObj,
      gradient_invOneAddSqObj]
    have hnorm1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z.ofLp 0| := fun z ↦ by
      have hsq : ‖z‖ ^ 2 = |z.ofLp 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Real.norm_eq_abs]
      nlinarith [norm_nonneg z, abs_nonneg (z.ofLp 0)]
    rw [hnorm1, hnorm1]; exact abs_invOneAddSq_deriv_sub_le (x.ofLp 0) (y.ofLp 0)

end ObjectiveHelpers

/-! ### 2. `CFoldDisjointBlocks` vs `PairwiseDisjointBlocks` -/

section DisjointnessCounterexamples

/-- For a single worker (`C = 1`), the literal $C$-fold intersection condition `CFoldDisjointBlocks`
holds if and only if the worker's coordinate block is empty. -/
theorem cFoldDisjointBlocks_fin_one_iff {N : ℕ} (blocks : Fin 1 → Finset (Fin N)) :
    CFoldDisjointBlocks blocks ↔ blocks 0 = ∅ := by
  rw [cFoldDisjointBlocks_iff, Set.eq_empty_iff_forall_notMem, Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun j ↦ not_congr ?_
  simp only [Set.mem_iInter, Fin.forall_fin_one, Finset.mem_coe]

/-- Single-worker separation (`N = 1, C = 1`): assigning the full coordinate block `Finset.univ`
to the sole worker satisfies `PairwiseDisjointBlocks` and `(blocks 0).Nonempty`, yet violates
`CFoldDisjointBlocks`. -/
theorem counterexample_cFoldDisjointBlocks_single_worker :
    let blocks : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
    PairwiseDisjointBlocks blocks ∧ (blocks 0).Nonempty ∧ ¬ CFoldDisjointBlocks blocks := by
  intro blocks; refine ⟨?_, ⟨0, Finset.mem_univ 0⟩, ?_⟩
  · rw [pairwiseDisjointBlocks_iff]; intro c₁ c₂ hne; exact absurd (Subsingleton.elim c₁ c₂) hne
  · rw [cFoldDisjointBlocks_fin_one_iff]
    intro hemp; exact Finset.notMem_empty (0 : Fin 1) (hemp ▸ Finset.mem_univ 0)

/-- Three-worker overlap separation (`N = 2, C = 3`): `blocks = ![{0}, {0}, ∅]` satisfies
`CFoldDisjointBlocks` because Worker `2` holds `∅`, yet violates `PairwiseDisjointBlocks` because
Workers `0` and `1` both hold coordinate `0`, and reassigning Worker `0` to `∅` violates the
set-difference active-union update formula `activeUnion = (activeUnion \ blocks 0) ∪ S_next`. -/
theorem counterexample_cFoldDisjointBlocks_overlap_and_activeUnion :
    let blocks : Fin 3 → Finset (Fin 2) := ![{0}, {0}, ∅]
    CFoldDisjointBlocks blocks ∧ (0 : Fin 2) ∈ blocks 0 ∩ blocks 1 ∧
      ¬ PairwiseDisjointBlocks blocks ∧
      (∅ : Finset (Fin 2)) ⊆ Finset.univ \ (activeUnion blocks \ blocks 0) ∧
      activeUnion (masterUpdateBlocks blocks 0 ∅) = {0} ∧
      (activeUnion blocks \ blocks 0) ∪ ∅ = ∅ ∧
      activeUnion (masterUpdateBlocks blocks 0 ∅) ≠ (activeUnion blocks \ blocks 0) ∪ ∅ := by
  intro blocks
  have hcfold : CFoldDisjointBlocks blocks := by
    rw [cFoldDisjointBlocks_iff, Set.eq_empty_iff_forall_notMem]; intro j hj
    have hj2 : j ∈ (blocks 2 : Set (Fin 2)) := Set.mem_iInter.mp hj 2
    simp [blocks] at hj2
  have hinter : (0 : Fin 2) ∈ blocks 0 ∩ blocks 1 := by simp [blocks]
  have hnot_pair : ¬ PairwiseDisjointBlocks blocks := by
    rw [pairwiseDisjointBlocks_iff]; intro hpair
    exact Finset.disjoint_left.mp (hpair (by decide : (0 : Fin 3) ≠ 1))
      (by simp [blocks] : (0 : Fin 2) ∈ blocks 0) (by simp [blocks] : (0 : Fin 2) ∈ blocks 1)
  have hupd_union : activeUnion (masterUpdateBlocks blocks 0 ∅) = {0} := by
    ext j; rw [mem_activeUnion_iff, masterUpdateBlocks_def]; constructor
    · rintro ⟨c, hj⟩; fin_cases c <;> simp_all [blocks]
    · intro hj; exact ⟨1, by simpa [blocks] using hj⟩
  have hsdiff_union : (activeUnion blocks \ blocks 0) ∪ ∅ = ∅ := by
    ext j
    simp only [Finset.union_empty, Finset.mem_sdiff, mem_activeUnion_iff, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨c, hj⟩; fin_cases c <;> simp_all [blocks]
  refine ⟨hcfold, hinter, hnot_pair, Finset.empty_subset _, hupd_union, hsdiff_union, ?_⟩
  rw [hupd_union, hsdiff_union]; exact Finset.singleton_ne_empty 0

end DisjointnessCounterexamples

/-! ### 3. Literal Subspace Minimizer Formula Counterexample -/

section LiteralMinimizerCounterexample

/-- On `ℝ^2` with smooth semialgebraic objective `f z = (1 / 2) * ‖z‖ ^ 2`, positive-definite
metric `A = 1`, iterate `x = (1, 1)`, and memory vector `d = (1, 0)`, both
`+literalMinimizerCoeffFinTwo` and `-literalMinimizerCoeffFinTwo` strictly increase the quadratic
majorant from `f x = 1` to `2`, whereas the repaired `bd3mgWorkerStep` attains the global subspace
minimum `0`. -/
theorem counterexample_literalMinimizerCoeffFinTwo :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let d : Fin 2 → ℝ := ![1, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then -(gradient f x).ofLp i else d i
    let uLit : Fin 2 → ℝ := literalMinimizerCoeffFinTwo A D (gradient f x).ofLp
    let S : Finset (Fin 2) := Finset.univ
    let dMem : EuclideanSpace ℝ S := WithLp.toLp 2 fun i : S ↦ d i.1
    IsSmoothSemialgebraicObjective f 1 ∧ A.PosDef ∧
      IsGlobalQuadraticMajorant f (fun _ ↦ A) ∧ f x = 1 ∧
      f (x + WithLp.toLp 2 (D *ᵥ uLit)) = 2 ∧ f (x + WithLp.toLp 2 (D *ᵥ (-uLit))) = 2 ∧
      ¬ IsLeast {r : ℝ | ∃ u : Fin 2 → ℝ, r = f (x + WithLp.toLp 2 (D *ᵥ u))}
          (f (x + WithLp.toLp 2 (D *ᵥ uLit))) ∧
      ¬ IsLeast {r : ℝ | ∃ u : Fin 2 → ℝ, r = f (x + WithLp.toLp 2 (D *ᵥ u))}
          (f (x + WithLp.toLp 2 (D *ᵥ (-uLit)))) ∧
      blockQuadMajorant f (principalSubmatrix A S) x
          (blockRestrict S x + bd3mgWorkerStep f S (principalSubmatrix A S) x dMem) = 0 ∧
      f (blockUpdate S x (bd3mgWorkerStep f S (principalSubmatrix A S) x dMem)) = 0 := by
  intro f A x d D uLit S dMem
  have hf_eq : f = halfNormSqObj (N := 2) := rfl
  have hf_smooth : IsSmoothSemialgebraicObjective f 1 := by
    rw [hf_eq]; exact isSmoothSemialgebraicObjective_halfNormSqObj 2
  have hgrad_x : gradient f x = x := by rw [hf_eq]; exact gradient_halfNormSqObj x
  have hA_maj : IsGlobalQuadraticMajorant f (fun _ ↦ A) := by
    simpa only [one_smul] using isGlobalQuadraticMajorant_smul_one_of_lipschitz (α := 1)
      hf_smooth.1 hf_smooth.2.2.2.2 zero_lt_one (by rw [Real.coe_toNNReal 1 zero_le_one])
  have hfx : f x = 1 := by
    simp only [f, x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]; norm_num
  have hD_apply : ∀ i j : Fin 2,
      D i j = if j = 0 then -(1 : ℝ) else if i = 0 then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [D, hgrad_x, x, d]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Dᵀ * A * D
  let Ginv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 0 then 1 else 2
  have hG_entry : ∀ i j : Fin 2,
      G i j = if i = 0 then (if j = 0 then 2 else -1) else (if j = 0 then -1 else 1) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [G, A, Matrix.mul_apply, hD_apply]
  have hGGinv : G * Ginv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hG_entry, Ginv] <;> norm_num
  have hGinvG : Ginv * G = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hG_entry, Ginv] <;> norm_num
  have hpinv : G.pinv = Ginv := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff,
      hGGinv, hGinvG, one_mul, one_mul]
    exact ⟨rfl, rfl, Matrix.isHermitian_one, Matrix.isHermitian_one⟩
  have huLit : uLit = ![-1, -2] := by
    change G.pinv *ᵥ (D *ᵥ (gradient f x).ofLp) = ![-1, -2]
    rw [hpinv, hgrad_x]; ext i
    fin_cases i <;> simp [Ginv, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD_apply]
  have hDuLit : D *ᵥ uLit = ![-1, 1] := by
    rw [huLit]; ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD_apply]; norm_num
  have hval_pos : f (x + WithLp.toLp 2 (D *ᵥ uLit)) = 2 := by
    rw [hDuLit]
    simp only [f, x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]; norm_num
  have hval_neg : f (x + WithLp.toLp 2 (D *ᵥ (-uLit))) = 2 := by
    rw [Matrix.mulVec_neg, hDuLit]
    simp only [f, x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]; norm_num
  have hzero_mem : f x ∈ {r : ℝ | ∃ u : Fin 2 → ℝ, r = f (x + WithLp.toLp 2 (D *ᵥ u))} :=
    ⟨0, by simp⟩
  have hstep : bd3mgWorkerStep f S (principalSubmatrix A S) x dMem = -blockRestrict S x := by
    have hsub : principalSubmatrix A S = (1 : ℝ) • (1 : Matrix S S ℝ) := by simp [A]
    rw [hsub, bd3mgWorkerStep_smul_one f zero_lt_one S x dMem, inv_one, one_smul, blockGrad_def,
      hgrad_x]
  have hupd_zero : blockUpdate S x (bd3mgWorkerStep f S (principalSubmatrix A S) x dMem) = 0 := by
    rw [hstep]; ext j; simp [S]
  have hQ_upd : blockQuadMajorant f (principalSubmatrix A S) x
      (blockRestrict S x + bd3mgWorkerStep f S (principalSubmatrix A S) x dMem) = 0 := by
    have hsub : principalSubmatrix A S = (1 : ℝ) • (1 : Matrix S S ℝ) := by simp [A]
    rw [hstep, hsub, blockQuadMajorant_add_eq, blockGrad_def, hgrad_x, inner_neg_right,
      real_inner_self_eq_norm_sq, energyQuad_smul_one, norm_neg, norm_blockRestrict_sq]
    have hnormS : ∑ j ∈ S, ‖x.ofLp j‖ ^ 2 = 2 := by simp [S, Fin.sum_univ_two, x]; norm_num
    rw [hnormS, hfx]; norm_num
  refine ⟨hf_smooth, Matrix.PosDef.one, hA_maj, hfx, hval_pos, hval_neg,
    fun h ↦ by linarith [h.2 hzero_mem, hfx, hval_pos],
    fun h ↦ by linarith [h.2 hzero_mem, hfx, hval_neg],
    hQ_upd, by rw [hupd_zero]; simp [f]⟩

end LiteralMinimizerCounterexample

/-! ### 4. Asynchronous Global MM Descent Display Counterexample -/

section AsyncDescentDisplayCounterexample

/-- Prefix-history builder generating a causal `IsSubspaceBD3MGSequence` for any predetermined
block schedule `S_upd` and bounded coordinate delay `δ`. -/
private noncomputable def buildDelayedHistory {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (x0 : EuclideanSpace ℝ (Fin N)) (S_upd : ℕ → Finset (Fin N)) (δ : ℕ → Fin N → ℕ) :
    ∀ k : ℕ, Fin (k + 1) → EuclideanSpace ℝ (Fin N)
  | 0 => fun _ ↦ x0
  | k + 1 =>
    let prev := buildDelayedHistory f A x0 S_upd δ k
    let xR : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun n : Fin N ↦ (prev ⟨k - δ k n, Nat.lt_succ_of_le (Nat.sub_le k _)⟩).ofLp n
    Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin N)) prev
      (blockUpdate (S_upd k) (prev (Fin.last k))
        (bd3mgWorkerStep f (S_upd k) (A (S_upd k) xR) xR 0))

private lemma buildDelayedHistory_eq_last {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (x0 : EuclideanSpace ℝ (Fin N)) (S_upd : ℕ → Finset (Fin N)) (δ : ℕ → Fin N → ℕ) :
    ∀ (k : ℕ) (j : Fin (k + 1)),
      buildDelayedHistory f A x0 S_upd δ k j =
        buildDelayedHistory f A x0 S_upd δ j.1 (Fin.last j.1) := by
  intro k; induction k with
  | zero => intro j; rw [Fin.eq_zero j]; rfl
  | succ k ih =>
    refine Fin.lastCases rfl fun i ↦ ?_
    change Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin N))
      (buildDelayedHistory f A x0 S_upd δ k) _ (Fin.castSucc i) = _
    rw [Fin.snoc_castSucc]; exact ih i

private lemma isSubspaceBD3MGSequence_buildDelayedHistory {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (x0 : EuclideanSpace ℝ (Fin N)) (S_upd : ℕ → Finset (Fin N)) (δ : ℕ → Fin N → ℕ)
    (hδ_le : ∀ k n, δ k n ≤ k) (hδ_zero : ∀ k, ∀ n ∈ S_upd k, δ k n = 0) :
    let x : ℕ → EuclideanSpace ℝ (Fin N) :=
      fun k ↦ buildDelayedHistory f A x0 S_upd δ k (Fin.last k)
    x 0 = x0 ∧ IsSubspaceBD3MGSequence f A x S_upd δ (fun _ ↦ 0) := by
  intro x; refine ⟨rfl, ?_⟩
  rw [isSubspaceBD3MGSequence_iff]
  refine ⟨hδ_le, hδ_zero, fun k ↦ ?_⟩
  have hread : (WithLp.toLp 2 fun n : Fin N ↦
      (buildDelayedHistory f A x0 S_upd δ k
        ⟨k - δ k n, Nat.lt_succ_of_le (Nat.sub_le k _)⟩).ofLp n) = delayedReadVec x δ k := by
    ext n; rw [delayedReadVec_ofLp]; dsimp only
    rw [buildDelayedHistory_eq_last]
  change Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin N))
    (buildDelayedHistory f A x0 S_upd δ k) _ (Fin.last (k + 1)) = _
  rw [Fin.snoc_last, hread]

/-- Asynchronous descent-display counterexample on `ℝ^3` (`N = 3, C = 3, τ = 2`): under
`IsSmoothSemialgebraicObjective`, `IsBlockQuadraticMajorant`, `PairwiseDisjointBlocks`,
`CFoldDisjointBlocks`, `HasBoundedActiveUnionDelay`, `HasLiteralMajorantCurvature`,
`HasMajorantCurvatureSqrt`, and `IsSubspaceBD3MGSequence` with `paperLatencyDelay`, at `k = 2`
and reporting worker `c = 1` (`blocks 2 1 = {1}`) the delayed quadratic majorant satisfies
`Q_{({1})}(x^3_{({1})}, x^{2, δ_2}) < f(x^3)` strictly (`11709 < 23425 / 2`). -/
theorem counterexample_async_mm_descent_display :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦
      (1 / 2 : ℝ) * (z.ofLp 0 - z.ofLp 2) ^ 2 + (1 / 2 : ℝ) * (z.ofLp 2 + 156) ^ 2
    let A : ∀ S : Finset (Fin 3), EuclideanSpace ℝ (Fin 3) → Matrix S S ℝ :=
      fun S _ ↦ (12 : ℝ) • (1 : Matrix S S ℝ)
    let blocks : ℕ → Fin 3 → Finset (Fin 3) := fun k ↦
      if k = 0 then ![{0}, {1}, {2}] else if k ≤ 2 then ![∅, {1}, {2}] else ![∅, {0, 1}, {2}]
    let cSeq : ℕ → Fin 3 := fun k ↦ if k = 0 then 0 else if k % 2 = 1 then 2 else 1
    let S_upd : ℕ → Finset (Fin 3) := fun k ↦ blocks k (cSeq k)
    let δ : ℕ → Fin 3 → ℕ := paperLatencyDelay (fun k ↦ activeUnion (blocks k))
    IsSmoothSemialgebraicObjective f 3 ∧
      IsBlockQuadraticMajorant f A ∧
      (∀ k, PairwiseDisjointBlocks (blocks k) ∧ CFoldDisjointBlocks (blocks k)) ∧
      (∃ SNext : ℕ → Finset (Fin 3), ∀ k,
        SNext k ⊆ Finset.univ \ (activeUnion (blocks k) \ blocks k (cSeq k)) ∧
          blocks (k + 1) = masterUpdateBlocks (blocks k) (cSeq k) (SNext k)) ∧
      HasBoundedActiveUnionDelay (fun k ↦ activeUnion (blocks k)) 2 ∧
      ∃ x : ℕ → EuclideanSpace ℝ (Fin 3),
        IsSubspaceBD3MGSequence f A x S_upd δ (fun _ ↦ 0) ∧
        HasLiteralMajorantCurvature A x δ blocks 3 2 1 12 ∧
        HasMajorantCurvatureSqrt A x δ S_upd 3 2 1 12 ∧
        x 0 = WithLp.toLp 2 ![0, 0, 12] ∧
        x 1 = WithLp.toLp 2 ![1, 0, 12] ∧
        x 2 = WithLp.toLp 2 ![1, 0, -3] ∧
        delayedReadVec x δ 2 = WithLp.toLp 2 ![0, 0, -3] ∧
        x 3 = WithLp.toLp 2 ![1, 0, -3] ∧
        blockQuadMajorant f (A (blocks 2 1) (delayedReadVec x δ 2)) (delayedReadVec x δ 2)
            (blockRestrict (blocks 2 1) (x 3)) < f (x 3) := by
  intro f A blocks cSeq S_upd δ
  have hf_eq : f = asyncDescentObj := rfl
  have hf_smooth : IsSmoothSemialgebraicObjective f 3 := by
    rw [hf_eq]; exact isSmoothSemialgebraicObjective_asyncDescentObj
  have hA_maj : IsBlockQuadraticMajorant f A :=
    isBlockQuadraticMajorant_smul_one_of_lipschitz hf_smooth.1 hf_smooth.2.2.2.2 (by norm_num)
      (by rw [Real.coe_toNNReal 3 (by norm_num)]; norm_num)
  have hpair : ∀ k, PairwiseDisjointBlocks (blocks k) := by
    intro k; rw [pairwiseDisjointBlocks_iff]; intro c₁ c₂ hne
    dsimp only [blocks, Function.onFun]
    split_ifs <;> (fin_cases c₁ <;> fin_cases c₂ <;> simp_all)
  have hunion0 : activeUnion (blocks 0) = Finset.univ := by
    ext j; rw [mem_activeUnion_iff]
    fin_cases j
    · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨0, by simp [blocks]⟩⟩
    · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨1, by simp [blocks]⟩⟩
    · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨2, by simp [blocks]⟩⟩
  have hunion_mid : ∀ k, k = 1 ∨ k = 2 → activeUnion (blocks k) = {1, 2} := by
    rintro k (rfl | rfl) <;> {
      ext j; rw [mem_activeUnion_iff]; constructor
      · rintro ⟨c, hj⟩; fin_cases c <;> simp_all [blocks]
      · intro hj; rcases Finset.mem_insert.mp hj with rfl | hj2
        · exact ⟨1, by simp [blocks]⟩
        · rw [Finset.mem_singleton.mp hj2]; exact ⟨2, by simp [blocks]⟩ }
  have hunion_ge3 : ∀ k, 3 ≤ k → activeUnion (blocks k) = Finset.univ := by
    intro k hk; have hk0 : k ≠ 0 := by omega
    have hk2 : ¬ k ≤ 2 := by omega
    ext j; rw [mem_activeUnion_iff]; fin_cases j
    · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨1, by simp [blocks, hk0, hk2]⟩⟩
    · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨1, by simp [blocks, hk0, hk2]⟩⟩
    · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨2, by simp [blocks, hk0, hk2]⟩⟩
  have hmaster_trans : ∃ SNext : ℕ → Finset (Fin 3), ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (blocks k) \ blocks k (cSeq k)) ∧
        blocks (k + 1) = masterUpdateBlocks (blocks k) (cSeq k) (SNext k) := by
    refine ⟨fun k ↦ blocks (k + 1) (cSeq k), fun k ↦ ⟨?_, ?_⟩⟩
    · intro j hj; rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ j, fun hmem ↦ ?_⟩
      rcases Finset.mem_sdiff.mp hmem with ⟨hact, hnot⟩
      by_cases hk0 : k = 0
      · subst hk0; simp [blocks, cSeq] at hj
      · by_cases hk1 : k = 1
        · subst hk1; simp_all [blocks, cSeq]
        · by_cases hk2 : k = 2
          · subst hk2; rw [hunion_mid 2 (Or.inr rfl)] at hact
            fin_cases j <;> simp [blocks, cSeq] at hj hnot hact
          · have hle2 : ¬ k ≤ 2 := by omega
            have hle2' : ¬ k + 1 ≤ 2 := by omega
            by_cases hodd : k % 2 = 1 <;>
              (fin_cases j <;> simp [blocks, cSeq, hk0, hle2, hle2', hodd] at hj hnot)
    · ext c
      by_cases hc : c = cSeq k
      · subst hc; rw [masterUpdateBlocks_self]
      · rw [masterUpdateBlocks_of_ne _ _ hc]
        by_cases hk0 : k = 0
        · subst hk0; fin_cases c <;> simp [blocks, cSeq] at hc ⊢
        · by_cases hk1 : k = 1
          · subst hk1; fin_cases c <;> simp [blocks, cSeq] at hc ⊢
          · by_cases hk2 : k = 2
            · subst hk2; fin_cases c <;> simp [blocks, cSeq] at hc ⊢
            · have hle2 : ¬ k ≤ 2 := by omega
              have hle2' : ¬ k + 1 ≤ 2 := by omega
              by_cases hodd : k % 2 = 1 <;>
                (fin_cases c <;> simp [blocks, cSeq, hk0, hle2, hle2', hodd] at hc ⊢)
  have hdelay_union : HasBoundedActiveUnionDelay (fun k ↦ activeUnion (blocks k)) 2 := by
    rw [hasBoundedActiveUnionDelay_iff]; intro k n _; rw [Finset.mem_biUnion]
    by_cases hk : k ≤ 2
    · exact ⟨0, by simp; omega, by rw [hunion0]; exact Finset.mem_univ n⟩
    · exact ⟨k, by simp, by rw [hunion_ge3 k (by omega)]; exact Finset.mem_univ n⟩
  let x0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 12]
  let x : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ buildDelayedHistory f A x0 S_upd δ k (Fin.last k)
  have hδ_zero : ∀ k, ∀ n ∈ S_upd k, δ k n = 0 := fun k n hn ↦
    paperLatencyDelay_eq_zero_of_mem (mem_activeUnion_iff.mpr ⟨cSeq k, hn⟩)
  have hseq_pair := isSubspaceBD3MGSequence_buildDelayedHistory f A x0 S_upd δ
    (paperLatencyDelay_le _) hδ_zero
  have hx0 : x 0 = x0 := hseq_pair.1
  have hseq : IsSubspaceBD3MGSequence f A x S_upd δ (fun _ ↦ 0) := hseq_pair.2
  have hgamma_eq : ∀ (S : Finset (Fin 3)) (z₁ z₂ : EuclideanSpace ℝ (Fin 3)),
      gammaMatrix A S z₁ z₂ = (6 : ℝ) • (1 : Matrix S S ℝ) := by
    intro S z₁ z₂; ext i j; simp [gammaMatrix_def, A]; ring
  have hsqrt2_le : 3 * Real.sqrt (2 : ℕ) + 1 ≤ (6 : ℝ) := by
    have hsq : (3 * Real.sqrt (2 : ℝ)) ^ 2 ≤ (5 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hnn : 0 ≤ 3 * Real.sqrt (2 : ℝ) := by positivity
    have hle5 : 3 * Real.sqrt (2 : ℝ) ≤ 5 := by nlinarith
    push_cast; linarith
  have hcurv_lit : HasLiteralMajorantCurvature A x δ blocks 3 2 1 12 := by
    rw [hasLiteralMajorantCurvature_iff]
    refine ⟨zero_lt_one, by norm_num, fun k c ↦ ?_⟩
    rw [hgamma_eq]; exact ⟨smul_one_le_smul_one hsqrt2_le, smul_one_le_smul_one (by norm_num)⟩
  have hcurv_sqrt : HasMajorantCurvatureSqrt A x δ S_upd 3 2 1 12 := by
    rw [hasMajorantCurvatureSqrt_iff]
    refine ⟨zero_lt_one, by norm_num, fun k ↦ ?_⟩
    rw [hgamma_eq]
    exact ⟨smul_one_le_smul_one hsqrt2_le, smul_one_le_smul_one (by norm_num), le_rfl⟩
  have hδ0 : ∀ n, δ 0 n = 0 := fun n ↦
    paperLatencyDelay_eq_zero_of_mem (by rw [hunion0]; exact Finset.mem_univ n)
  have hS0 : S_upd 0 = {0} := by simp [S_upd, blocks, cSeq]
  have hx1 : x 1 = WithLp.toLp 2 ![1, 0, 12] := by
    have hstep0 := hseq.2.2 0; dsimp only at hstep0
    rw [delayedReadVec_of_zero_delay x hδ0, hx0, hS0] at hstep0; dsimp only [A] at hstep0
    rw [bd3mgWorkerStep_smul_one f (by norm_num : (0 : ℝ) < 12) {0} x0 0] at hstep0
    rw [hstep0]; ext j; fin_cases j
    · simp [blockUpdate_def, blockGrad_def, hf_eq, gradient_asyncDescentObj, x0]
    · simp [x0]
    · simp [x0]
  have hδ1_0 : δ 1 0 = 1 := by
    rw [show δ 1 0 = paperLatencyDelay (fun k ↦ activeUnion (blocks k)) 1 0 from rfl,
      paperLatencyDelay_def]
    have hfilt : ((Finset.range 2).filter (fun k' ↦ (0 : Fin 3) ∈ activeUnion (blocks k'))) =
        {0} := by
      ext k'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨hk', hmem⟩ ↦ ?_, ?_⟩
      · interval_cases k'
        · rfl
        · rw [hunion_mid 1 (Or.inl rfl)] at hmem; simp at hmem
      · rintro rfl; exact ⟨by decide, by rw [hunion0]; exact Finset.mem_univ 0⟩
    rw [hfilt, Finset.max_singleton]
  have hread1 : delayedReadVec x δ 1 = x0 := by
    have hδ1_1 : δ 1 1 = 0 :=
      paperLatencyDelay_eq_zero_of_mem (by rw [hunion_mid 1 (Or.inl rfl)]; simp)
    have hδ1_2 : δ 1 2 = 0 :=
      paperLatencyDelay_eq_zero_of_mem (by rw [hunion_mid 1 (Or.inl rfl)]; simp)
    ext j; fin_cases j
    · simp [delayedReadVec_ofLp, hδ1_0, hx0]
    · simp [delayedReadVec_ofLp, hδ1_1, hx1, x0]
    · simp [delayedReadVec_ofLp, hδ1_2, hx1, x0]
  have hS1 : S_upd 1 = {2} := by simp [S_upd, blocks, cSeq]
  have hx2 : x 2 = WithLp.toLp 2 ![1, 0, -3] := by
    have hstep1 := hseq.2.2 1; dsimp only at hstep1
    rw [hread1, hS1] at hstep1; dsimp only [A] at hstep1
    rw [bd3mgWorkerStep_smul_one f (by norm_num : (0 : ℝ) < 12) {2} x0 0, hx1] at hstep1
    rw [hstep1]; ext j; fin_cases j
    · simp
    · simp
    · simp [blockUpdate_def, blockGrad_def, hf_eq, gradient_asyncDescentObj, x0]; norm_num
  have hδ2_0 : δ 2 0 = 2 := by
    rw [show δ 2 0 = paperLatencyDelay (fun k ↦ activeUnion (blocks k)) 2 0 from rfl,
      paperLatencyDelay_def]
    have hfilt : ((Finset.range 3).filter (fun k' ↦ (0 : Fin 3) ∈ activeUnion (blocks k'))) =
        {0} := by
      ext k'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨hk', hmem⟩ ↦ ?_, ?_⟩
      · interval_cases k'
        · rfl
        · rw [hunion_mid 1 (Or.inl rfl)] at hmem; simp at hmem
        · rw [hunion_mid 2 (Or.inr rfl)] at hmem; simp at hmem
      · rintro rfl; exact ⟨by decide, by rw [hunion0]; exact Finset.mem_univ 0⟩
    rw [hfilt, Finset.max_singleton]
  have hread2 : delayedReadVec x δ 2 = WithLp.toLp 2 ![0, 0, -3] := by
    have hδ2_1 : δ 2 1 = 0 :=
      paperLatencyDelay_eq_zero_of_mem (by rw [hunion_mid 2 (Or.inr rfl)]; simp)
    have hδ2_2 : δ 2 2 = 0 :=
      paperLatencyDelay_eq_zero_of_mem (by rw [hunion_mid 2 (Or.inr rfl)]; simp)
    ext j; fin_cases j
    · simp [delayedReadVec_ofLp, hδ2_0, hx0, x0]
    · simp [delayedReadVec_ofLp, hδ2_1, hx2]
    · simp [delayedReadVec_ofLp, hδ2_2, hx2]
  have hS2 : S_upd 2 = {1} := by simp [S_upd, blocks, cSeq]
  have hx3 : x 3 = WithLp.toLp 2 ![1, 0, -3] := by
    have hstep2 := hseq.2.2 2; dsimp only at hstep2
    rw [hread2, hS2] at hstep2; dsimp only [A] at hstep2
    rw [bd3mgWorkerStep_smul_one f (by norm_num : (0 : ℝ) < 12) {1}
      (WithLp.toLp 2 ![0, 0, -3]) 0] at hstep2
    have hgrad1 : blockGrad f {1} (WithLp.toLp 2 ![0, 0, -3]) = 0 := by
      ext ⟨j, hj⟩; have hj1 := Finset.mem_singleton.mp hj; subst hj1
      simp [blockGrad_ofLp, hf_eq, gradient_asyncDescentObj]
    rw [hgrad1, smul_zero, neg_zero, blockUpdate_zero, hx2] at hstep2
    exact hstep2
  have hstrict_lt : blockQuadMajorant f (A (blocks 2 1) (delayedReadVec x δ 2))
      (delayedReadVec x δ 2) (blockRestrict (blocks 2 1) (x 3)) < f (x 3) := by
    have hb21 : blocks 2 1 = {1} := by simp [blocks]
    have hrest_eq : blockRestrict {1} (x 3) = blockRestrict {1} (delayedReadVec x δ 2) := by
      ext ⟨j, hj⟩; have hj1 := Finset.mem_singleton.mp hj; subst hj1; simp [hx3, hread2]
    rw [hb21, hrest_eq, blockQuadMajorant_self, hread2, hx3]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_two]; norm_num
  exact ⟨hf_smooth, hA_maj, fun k ↦ ⟨hpair k, (hpair k).cFoldDisjointBlocks (by decide)⟩,
    hmaster_trans, hdelay_union, x, hseq, hcurv_lit, hcurv_sqrt, hx0, hx1, hx2, hread2, hx3,
    hstrict_lt⟩

end AsyncDescentDisplayCounterexample

/-! ### 5. Convergence Theorem Counterexamples Under Standing Assumptions -/

section ConvergenceCounterexamples

private lemma pairwiseDisjointBlocks_two_singletons :
    PairwiseDisjointBlocks (![{0}, {1}] : Fin 2 → Finset (Fin 2)) := by
  rw [pairwiseDisjointBlocks_iff]
  intro c₁ c₂ hne; fin_cases c₁ <;> fin_cases c₂ <;> simp_all [Function.onFun]

private lemma activeUnion_two_singletons :
    activeUnion (![{0}, {1}] : Fin 2 → Finset (Fin 2)) = Finset.univ := by
  ext j; rw [mem_activeUnion_iff]
  fin_cases j
  · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨0, by simp⟩⟩
  · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨1, by simp⟩⟩

private lemma hasEssentialCyclicBlocks_roundRobin_two :
    HasEssentialCyclicBlocks
      (fun k : ℕ ↦ (![{0}, {1}] : Fin 2 → Finset (Fin 2)) ⟨k % 2, Nat.mod_lt k (by decide)⟩) 1 := by
  rw [hasEssentialCyclicBlocks_iff]; intro k n _; rw [Finset.mem_biUnion]
  by_cases hk : k % 2 = 0
  · fin_cases n
    · exact ⟨k, by simp, by simp [hk]⟩
    · have hk1 : (k + 1) % 2 = 1 := by omega
      exact ⟨k + 1, by simp, by simp [hk1]⟩
  · have hk_odd : k % 2 = 1 := by omega
    fin_cases n
    · have hk1 : (k + 1) % 2 = 0 := by omega
      exact ⟨k + 1, by simp, by simp [hk1]⟩
    · exact ⟨k, by simp, by simp [hk_odd]⟩

/-- Missing iterate boundedness counterexample (`N = 1, C = 1, τ = 0`): on the smooth, positive,
semialgebraic rational objective `f(x) = (1 + x₀^2)⁻¹` with `A = 4 • 1` and synchronous single
worker `MasterState` execution from `x^0 = (1)`, all smoothness, delay, and curvature assumptions
hold (`HasBoundedActiveUnionDelay _ 0`, `HasEssentialCyclicBlocks _ 0`,
`HasLiteralMajorantCurvature`, `HasMajorantCurvatureSqrt`), yet `x^k` is strictly increasing and
unbounded with no convergent limit. -/
theorem counterexample_theo_bd3mg_unbounded_trajectory :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 + (x.ofLp 0) ^ 2)⁻¹
    let A : ∀ S : Finset (Fin 1), EuclideanSpace ℝ (Fin 1) → Matrix S S ℝ :=
      fun S _ ↦ (4 : ℝ) • (1 : Matrix S S ℝ)
    let blocks0 : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let state : ℕ → MasterState 1 1 :=
      fun k ↦ Nat.rec (initMasterState x0 blocks0)
        (fun _ st ↦ masterStep f A st 0 Finset.univ) k
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (state k).x
    let S_upd : ℕ → Finset (Fin 1) := fun k ↦ (state k).blocks 0
    let δ : ℕ → Fin 1 → ℕ := fun _ _ ↦ 0
    let dMem : ∀ k, EuclideanSpace ℝ (S_upd k) :=
      fun k ↦ blockRestrict (S_upd k) ((state k).memSent 0)
    IsSmoothSemialgebraicObjective f 2 ∧
      IsBlockQuadraticMajorant f A ∧
      (∀ k, PairwiseDisjointBlocks (state k).blocks) ∧
      HasBoundedActiveUnionDelay (fun k ↦ activeUnion (state k).blocks) 0 ∧
      HasEssentialCyclicBlocks S_upd 0 ∧
      HasLiteralMajorantCurvature A x δ (fun k ↦ (state k).blocks) 2 0 1 4 ∧
      HasMajorantCurvatureSqrt A x δ S_upd 2 0 1 4 ∧
      IsSubspaceBD3MGSequence f A x S_upd δ dMem ∧
      StrictMono (fun k ↦ (x k).ofLp 0) ∧
      (∀ k, 1 ≤ (x k).ofLp 0) ∧
      ¬ Bornology.IsBounded (Set.range x) ∧
      ¬ ∃ xStar, Filter.Tendsto x Filter.atTop (nhds xStar) ∧ gradient f xStar = 0 := by
  intro f A blocks0 x0 state x S_upd δ dMem
  have hf_eq : f = invOneAddSqObj := rfl
  have hf_smooth : IsSmoothSemialgebraicObjective f 2 := by
    rw [hf_eq]; exact isSmoothSemialgebraicObjective_invOneAddSqObj
  have hA_maj : IsBlockQuadraticMajorant f A :=
    isBlockQuadraticMajorant_smul_one_of_lipschitz hf_smooth.1 hf_smooth.2.2.2.2 (by norm_num)
      (by rw [Real.coe_toNNReal 2 (by norm_num)]; norm_num)
  have hdisj0 : PairwiseDisjointBlocks blocks0 := by
    rw [pairwiseDisjointBlocks_iff]; intro c₁ c₂ hne; exact absurd (Subsingleton.elim c₁ c₂) hne
  have hstep_state : ∀ k, state (k + 1) = masterStep f A (state k) 0 Finset.univ := fun _ ↦ rfl
  have hblocks_eq : ∀ k, (state k).blocks = blocks0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [hstep_state k, masterStep_blocks, ih, masterUpdateBlocks_def, Function.update_eq_self]
  have hS_valid : ∀ k, Finset.univ ⊆
      Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks 0) := by
    intro k j _; rw [Finset.mem_sdiff, hblocks_eq k]
    exact ⟨Finset.mem_univ j, fun hm ↦ (Finset.mem_sdiff.mp hm).2 (Finset.mem_univ j)⟩
  have hinv := masterState_booking_invariant hdisj0 rfl hstep_state hS_valid
  have hSupd_eq : ∀ k, S_upd k = Finset.univ := fun k ↦ by
    change (state k).blocks 0 = Finset.univ; rw [hblocks_eq k]
  have hseq_raw := isSubspaceBD3MGSequence_of_masterStep hdisj0
    (state := state) (cSeq := fun _ ↦ 0) (SNext := fun _ ↦ Finset.univ) rfl hstep_state hS_valid
  dsimp only at hseq_raw
  have hδ_eq : (fun k n ↦ if n ∈ S_upd k then 0 else (state k).iter - (state k).dispatchIter 0) =
      δ := by
    ext k n; have hn : n ∈ S_upd k := by rw [hSupd_eq k]; exact Finset.mem_univ n
    simp [hn, δ]
  have hseq : IsSubspaceBD3MGSequence f A x S_upd δ dMem := by
    change IsSubspaceBD3MGSequence f A (fun k ↦ (state k).x) S_upd δ dMem
    rw [← hδ_eq]; exact hseq_raw
  have hdelay_union : HasBoundedActiveUnionDelay (fun k ↦ activeUnion (state k).blocks) 0 := by
    rw [hasBoundedActiveUnionDelay_iff]; intro k n _; rw [Finset.mem_biUnion]
    exact ⟨k, by simp, mem_activeUnion_iff.mpr ⟨0, by rw [hblocks_eq k]; exact Finset.mem_univ n⟩⟩
  have hcyclic : HasEssentialCyclicBlocks S_upd 0 := by
    rw [hasEssentialCyclicBlocks_iff]; intro k n _; rw [Finset.mem_biUnion]
    exact ⟨k, by simp, by rw [hSupd_eq k]; exact Finset.mem_univ n⟩
  have hgamma_eq : ∀ (S : Finset (Fin 1)) (z₁ z₂ : EuclideanSpace ℝ (Fin 1)),
      gammaMatrix A S z₁ z₂ = (2 : ℝ) • (1 : Matrix S S ℝ) := by
    intro S z₁ z₂; ext i j; simp [gammaMatrix_def, A]; ring
  have hcurv_lit : HasLiteralMajorantCurvature A x δ (fun k ↦ (state k).blocks) 2 0 1 4 := by
    rw [hasLiteralMajorantCurvature_iff]
    refine ⟨zero_lt_one, by norm_num, fun k c ↦ ?_⟩
    rw [hgamma_eq]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add]
    exact ⟨smul_one_le_smul_one (by norm_num), smul_one_le_smul_one (by norm_num)⟩
  have hcurv_sqrt : HasMajorantCurvatureSqrt A x δ S_upd 2 0 1 4 := by
    rw [hasMajorantCurvatureSqrt_iff]
    refine ⟨zero_lt_one, by norm_num, fun k ↦ ?_⟩
    rw [hgamma_eq]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add]
    exact ⟨smul_one_le_smul_one (by norm_num), smul_one_le_smul_one (by norm_num), le_rfl⟩
  have hrec : ∀ k, (x (k + 1)).ofLp 0 =
      (x k).ofLp 0 + (x k).ofLp 0 / (2 * (1 + ((x k).ofLp 0) ^ 2) ^ 2) := by
    intro k
    have hstep_x := hseq.2.2 k
    rw [delayedReadVec_of_zero_delay x fun _ ↦ rfl] at hstep_x
    have hval := congr_fun (congrArg WithLp.ofLp hstep_x) 0
    have hmem0 : (0 : Fin 1) ∈ S_upd k := by rw [hSupd_eq k]; exact Finset.mem_univ 0
    rw [blockUpdate_ofLp_of_mem _ _ _ hmem0] at hval
    dsimp only [A] at hval
    rw [bd3mgWorkerStep_smul_one f (by norm_num : (0 : ℝ) < 4) (S_upd k) (x k) (dMem k)] at hval
    simp only [PiLp.neg_apply, PiLp.smul_apply, blockGrad_ofLp, smul_eq_mul, hf_eq,
      gradient_invOneAddSqObj, WithLp.ofLp_toLp, Matrix.cons_val_zero] at hval
    rw [hval]; field_simp; ring
  have hge1 : ∀ k, 1 ≤ (x k).ofLp 0 := by
    intro k; induction k with
    | zero => simp [x, state, x0]
    | succ k ih =>
      rw [hrec k]
      linarith [show 0 < (x k).ofLp 0 / (2 * (1 + ((x k).ofLp 0) ^ 2) ^ 2) by positivity]
  have hstrict : StrictMono (fun k ↦ (x k).ofLp 0) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      rw [hrec k]; have hk1 := hge1 k
      linarith [show 0 < (x k).ofLp 0 / (2 * (1 + ((x k).ofLp 0) ^ 2) ^ 2) by positivity]
  have hno_coord_lim : ¬ ∃ s : ℝ, Filter.Tendsto (fun k ↦ (x k).ofLp 0) Filter.atTop (nhds s) := by
    rintro ⟨s, hs⟩
    have hs1 : 1 ≤ s := ge_of_tendsto' hs hge1
    have hs_succ : Filter.Tendsto (fun k ↦ (x (k + 1)).ofLp 0) Filter.atTop (nhds s) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr hs
    have hden_ne : 2 * (1 + s ^ 2) ^ 2 ≠ 0 := by positivity
    have hlim_rhs : Filter.Tendsto
        (fun k ↦ (x k).ofLp 0 + (x k).ofLp 0 / (2 * (1 + ((x k).ofLp 0) ^ 2) ^ 2))
        Filter.atTop (nhds (s + s / (2 * (1 + s ^ 2) ^ 2))) :=
      hs.add (hs.div (((tendsto_const_nhds.add (hs.pow 2)).pow 2).const_mul 2) hden_ne)
    have hs_eq : s = s + s / (2 * (1 + s ^ 2) ^ 2) :=
      tendsto_nhds_unique hs_succ (by simpa only [← hrec] using hlim_rhs)
    linarith [show 0 < s / (2 * (1 + s ^ 2) ^ 2) by positivity]
  have hnot_bdd : ¬ Bornology.IsBounded (Set.range x) := by
    intro hbdd; obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    have hbdd_above : BddAbove (Set.range fun k ↦ (x k).ofLp 0) := by
      refine ⟨R, ?_⟩; rintro _ ⟨k, rfl⟩
      have hmem := hR (Set.mem_range_self k)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hsq : ‖x k‖ ^ 2 = ((x k).ofLp 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
      have hle_norm : (x k).ofLp 0 ≤ ‖x k‖ := by nlinarith [norm_nonneg (x k), hge1 k]
      exact hle_norm.trans hmem
    exact hno_coord_lim ⟨_, tendsto_atTop_ciSup hstrict.monotone hbdd_above⟩
  have hno_stat : ¬ ∃ xStar, Filter.Tendsto x Filter.atTop (nhds xStar) ∧
      gradient f xStar = 0 := by
    rintro ⟨xStar, hxStar, _⟩
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    exact hno_coord_lim ⟨xStar.ofLp 0, hcont.continuousAt.tendsto.comp hxStar⟩
  exact ⟨hf_smooth, hA_maj, fun k ↦ (hinv k).2.1, hdelay_union, hcyclic,
    hcurv_lit, hcurv_sqrt, hseq, hstrict, hge1, hnot_bdd, hno_stat⟩

/-- Active-union delay starvation counterexample (`N = 2, C = 2, τ = 0`): on the coercive quadratic
`f(x) = (1 / 2) * ‖x‖ ^ 2` with `A = 4 • 1` and initial blocks `![{0}, {1}]`, if Worker `0` reports
at every step while Worker `1` remains in flight, `HasBoundedActiveUnionDelay _ 0`,
`HasLiteralMajorantCurvature`, and `Bornology.IsBounded (Set.range x)` all hold, yet `x^k`
converges to `(0, 1)` where `gradient f (0, 1) ≠ 0`. -/
theorem counterexample_theo_bd3mg_activeUnion_starvation :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let A : ∀ S : Finset (Fin 2), EuclideanSpace ℝ (Fin 2) → Matrix S S ℝ :=
      fun S _ ↦ (4 : ℝ) • (1 : Matrix S S ℝ)
    let blocks0 : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let state : ℕ → MasterState 2 2 :=
      fun k ↦ Nat.rec (initMasterState x0 blocks0) (fun _ st ↦ masterStep f A st 0 {0}) k
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).x
    let δ : ℕ → Fin 2 → ℕ := paperLatencyDelay (fun k ↦ activeUnion (state k).blocks)
    IsSmoothSemialgebraicObjective f 1 ∧
      IsBlockQuadraticMajorant f A ∧
      (∀ k, PairwiseDisjointBlocks (state k).blocks ∧ CFoldDisjointBlocks (state k).blocks) ∧
      HasBoundedActiveUnionDelay (fun k ↦ activeUnion (state k).blocks) 0 ∧
      HasLiteralMajorantCurvature A x δ (fun k ↦ (state k).blocks) 1 0 (1 / 2) 4 ∧
      IsSubspaceBD3MGSequence f A x (fun k ↦ (state k).blocks 0) δ
        (fun k ↦ blockRestrict ((state k).blocks 0) ((state k).memSent 0)) ∧
      Bornology.IsBounded (Set.range x) ∧
      Filter.Tendsto x Filter.atTop (nhds (WithLp.toLp 2 ![0, 1])) ∧
      gradient f (WithLp.toLp 2 ![0, 1]) ≠ 0 ∧
      ¬ ∃ xStar, Filter.Tendsto x Filter.atTop (nhds xStar) ∧ gradient f xStar = 0 := by
  intro f A blocks0 x0 state x δ
  have hf_eq : f = halfNormSqObj (N := 2) := rfl
  have hf_smooth : IsSmoothSemialgebraicObjective f 1 := by
    rw [hf_eq]; exact isSmoothSemialgebraicObjective_halfNormSqObj 2
  have hA_maj : IsBlockQuadraticMajorant f A :=
    isBlockQuadraticMajorant_smul_one_of_lipschitz hf_smooth.1 hf_smooth.2.2.2.2 (by norm_num)
      (by rw [Real.coe_toNNReal 1 zero_le_one]; norm_num)
  have hdisj0 : PairwiseDisjointBlocks blocks0 := pairwiseDisjointBlocks_two_singletons
  have hstep_state : ∀ k, state (k + 1) = masterStep f A (state k) 0 {0} := fun _ ↦ rfl
  have hblocks_eq : ∀ k, (state k).blocks = blocks0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [hstep_state k, masterStep_blocks, ih]
      exact Function.update_eq_self 0 blocks0
  have hunion_univ : ∀ k, activeUnion (state k).blocks = Finset.univ := fun k ↦ by
    rw [hblocks_eq k]; exact activeUnion_two_singletons
  have hS_valid : ∀ k, ({0} : Finset (Fin 2)) ⊆
      Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks 0) := by
    intro k j hj; rw [Finset.mem_sdiff, hblocks_eq k]
    exact ⟨Finset.mem_univ j, fun hm ↦ (Finset.mem_sdiff.mp hm).2 hj⟩
  have hinv := masterState_booking_invariant hdisj0 rfl hstep_state hS_valid
  have hdisp0 : ∀ k, (state k).dispatchIter 0 = k := by
    intro k; induction k with
    | zero => rfl
    | succ k _ => rw [hstep_state k, masterStep_def]; simp [(hinv k).1]
  have hδ_zero : ∀ k n, δ k n = 0 := fun k n ↦
    paperLatencyDelay_eq_zero_of_mem (by rw [hunion_univ k]; exact Finset.mem_univ n)
  have hseq_raw := isSubspaceBD3MGSequence_of_masterStep hdisj0
    (state := state) (cSeq := fun _ ↦ 0) (SNext := fun _ ↦ {0}) rfl hstep_state hS_valid
  dsimp only at hseq_raw
  have hδ_eq : (fun k n ↦ if n ∈ (state k).blocks 0 then 0 else
      (state k).iter - (state k).dispatchIter 0) = δ := by
    ext k n; rw [(hinv k).1, hdisp0 k, Nat.sub_self, ite_self, hδ_zero k n]
  have hseq : IsSubspaceBD3MGSequence f A x (fun k ↦ (state k).blocks 0) δ
      (fun k ↦ blockRestrict ((state k).blocks 0) ((state k).memSent 0)) := by
    change IsSubspaceBD3MGSequence f A (fun k ↦ (state k).x) _ δ _
    rw [← hδ_eq]; exact hseq_raw
  have hdelay_union : HasBoundedActiveUnionDelay (fun k ↦ activeUnion (state k).blocks) 0 := by
    rw [hasBoundedActiveUnionDelay_iff]; intro k n _; rw [Finset.mem_biUnion]
    exact ⟨k, by simp, by rw [hunion_univ k]; exact Finset.mem_univ n⟩
  have hcurv_lit : HasLiteralMajorantCurvature A x δ (fun k ↦ (state k).blocks) 1 0 (1 / 2) 4 := by
    rw [hasLiteralMajorantCurvature_iff]
    refine ⟨by norm_num, by norm_num, fun k c ↦ ?_⟩
    have hgam : gammaMatrix A ((state k).blocks c) (delayedReadVec x δ k) (x k) =
        (2 : ℝ) • (1 : Matrix ((state k).blocks c) ((state k).blocks c) ℝ) := by
      ext i j; simp [gammaMatrix_def, A]; ring
    rw [hgam]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add]
    exact ⟨smul_one_le_smul_one (by norm_num), smul_one_le_smul_one (by norm_num)⟩
  have hx_closed : ∀ k, x k = WithLp.toLp 2 ![(3 / 4 : ℝ) ^ k, 1] := by
    intro k; induction k with
    | zero => ext j; fin_cases j <;> simp [x, state, x0]
    | succ k ih =>
      have hstep_x := hseq.2.2 k
      dsimp only at hstep_x
      rw [delayedReadVec_of_zero_delay x (hδ_zero k)] at hstep_x
      have hb0 : (state k).blocks 0 = {0} := by rw [hblocks_eq k]; rfl
      rw [hb0] at hstep_x
      dsimp only [A] at hstep_x
      rw [bd3mgWorkerStep_smul_one f (by norm_num : (0 : ℝ) < 4) {0} (x k) _] at hstep_x
      rw [hstep_x]; ext j; fin_cases j
      · simp [blockUpdate_def, blockGrad_def, hf_eq, gradient_halfNormSqObj, ih, pow_succ]; ring
      · simp [ih]
  have hbdd : Bornology.IsBounded (Set.range x) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨2, ?_⟩
    rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, hx_closed k]
    have hpow_le : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow_nn : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
    have hsq : ‖(WithLp.toLp 2 ![(3 / 4 : ℝ) ^ k, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(3 / 4 : ℝ) ^ k, 1] : EuclideanSpace ℝ (Fin 2))]
  have htendsto : Filter.Tendsto x Filter.atTop (nhds (WithLp.toLp 2 ![0, 1])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : (fun k ↦ ‖x k - WithLp.toLp 2 ![0, 1]‖) = fun k ↦ (3 / 4 : ℝ) ^ k := by
      ext k; rw [hx_closed k]
      have hpow_nn : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
      have hsq : ‖(WithLp.toLp 2 ![(3 / 4 : ℝ) ^ k, 1] : EuclideanSpace ℝ (Fin 2)) -
          WithLp.toLp 2 ![0, 1]‖ ^ 2 = ((3 / 4 : ℝ) ^ k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs]; ring
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![(3 / 4 : ℝ) ^ k, 1] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![0, 1])]
    rw [hnorm_eq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgrad_ne : gradient f (WithLp.toLp 2 ![0, 1]) ≠ 0 := by
    rw [hf_eq, gradient_halfNormSqObj]; intro h0
    have h1 := congr_fun (congrArg WithLp.ofLp h0) 1; simp at h1
  exact ⟨hf_smooth, hA_maj,
    fun k ↦ ⟨(hinv k).2.1, ((hinv k).2.1).cFoldDisjointBlocks (by decide)⟩,
    hdelay_union, hcurv_lit, hseq, hbdd, htendsto, hgrad_ne,
    fun ⟨_, hxStar, hstat⟩ ↦ hgrad_ne (tendsto_nhds_unique htendsto hxStar ▸ hstat)⟩

/-- Stale in-flight worker delay separation (`N = 2, C = 2`): under round-robin returns
`cSeq k = k % 2` with blocks `![{0}, {1}]` on `f(x) = (1 / 2) * ‖x‖ ^ 2`, both
`HasEssentialCyclicBlocks _ 1` and `HasBoundedActiveUnionDelay _ 0` hold and `paperLatencyDelay` of
`activeUnion` vanishes identically, yet at `k = 1` the reporting worker's actual read vector
`(state 1).xSent 1` differs from `delayedReadVec _ δ_paper 1 = (state 1).x` on coordinate `0`. -/
theorem counterexample_paperLatencyDelay_stale_worker :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let A : ∀ S : Finset (Fin 2), EuclideanSpace ℝ (Fin 2) → Matrix S S ℝ :=
      fun S _ ↦ (4 : ℝ) • (1 : Matrix S S ℝ)
    let blocks0 : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let cSeq : ℕ → Fin 2 := fun k ↦ ⟨k % 2, Nat.mod_lt k (by decide)⟩
    let state : ℕ → MasterState 2 2 :=
      fun k ↦ Nat.rec (initMasterState x0 blocks0)
        (fun m st ↦ masterStep f A st (cSeq m) (blocks0 (cSeq m))) k
    let δPaper : ℕ → Fin 2 → ℕ := paperLatencyDelay (fun m ↦ activeUnion (state m).blocks)
    HasEssentialCyclicBlocks (fun k ↦ (state k).blocks (cSeq k)) 1 ∧
      HasBoundedActiveUnionDelay (fun k ↦ activeUnion (state k).blocks) 0 ∧
      (∀ k n, δPaper k n = 0) ∧
      ((state 1).xSent (cSeq 1)).ofLp 0 = 1 ∧
      ((state 1).x).ofLp 0 = 3 / 4 ∧
      (state 1).xSent (cSeq 1) ≠ delayedReadVec (fun m ↦ (state m).x) δPaper 1 := by
  intro f A blocks0 x0 cSeq state δPaper
  have hblocks_eq : ∀ k, (state k).blocks = blocks0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      change masterUpdateBlocks (state k).blocks (cSeq k) (blocks0 (cSeq k)) = blocks0
      rw [ih, masterUpdateBlocks_def, Function.update_eq_self]
  have hunion_univ : ∀ k, activeUnion (state k).blocks = Finset.univ := fun k ↦ by
    rw [hblocks_eq k]; exact activeUnion_two_singletons
  have hcyclic : HasEssentialCyclicBlocks (fun k ↦ (state k).blocks (cSeq k)) 1 := by
    simpa only [hblocks_eq] using hasEssentialCyclicBlocks_roundRobin_two
  have hdelay0 : HasBoundedActiveUnionDelay (fun k ↦ activeUnion (state k).blocks) 0 := by
    rw [hasBoundedActiveUnionDelay_iff]; intro k n _; rw [Finset.mem_biUnion]
    exact ⟨k, by simp, by rw [hunion_univ k]; exact Finset.mem_univ n⟩
  have hδ0 : ∀ k n, δPaper k n = 0 := fun k n ↦
    paperLatencyDelay_eq_zero_of_mem (by rw [hunion_univ k]; exact Finset.mem_univ n)
  have hxSent1 : ((state 1).xSent (cSeq 1)).ofLp 0 = 1 := by
    change ((masterStep f A (initMasterState x0 blocks0) 0 {0}).xSent 1).ofLp 0 = 1
    rw [masterStep_def]; simp [x0]
  have hx1 : ((state 1).x).ofLp 0 = 3 / 4 := by
    change ((masterStep f A (initMasterState x0 blocks0) 0 {0}).x).ofLp 0 = 3 / 4
    rw [masterStep_def]
    simp only [initMasterState_blocks, initMasterState_xSent, initMasterState_x,
      initMasterState_memSent]
    have hb0 : blocks0 0 = {0} := rfl
    rw [hb0]; dsimp only [A]
    rw [bd3mgWorkerStep_smul_one f (by norm_num : (0 : ℝ) < 4) {0} x0 _]
    have hf_eq : f = halfNormSqObj (N := 2) := rfl
    simp only [blockUpdate_ofLp_of_mem _ _ _ (Finset.mem_singleton_self (0 : Fin 2)),
      PiLp.neg_apply, PiLp.smul_apply, blockGrad_ofLp, smul_eq_mul, hf_eq,
      gradient_halfNormSqObj, x0, WithLp.ofLp_toLp, Matrix.cons_val_zero]; norm_num
  refine ⟨hcyclic, hdelay0, hδ0, hxSent1, hx1, ?_⟩
  rw [delayedReadVec_of_zero_delay _ (hδ0 1)]
  intro heq
  have h0 := congr_fun (congrArg WithLp.ofLp heq) 0
  linarith [hxSent1, hx1]

/-- Exponentially growing curvature sequence `a k = 4 + 2 ^ (k + 2)` whose delayed difference
`a (k - 1) - (1 / 2) * a k` stays bounded in `[2, 4]`. -/
private noncomputable def freezingCurvatureSeq (k : ℕ) : ℝ :=
  4 + (2 : ℝ) ^ (k + 2)

/-- Target round-robin iterate sequence on `ℝ^2` under `freezingCurvatureSeq`. -/
private noncomputable def freezingTraj : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 2]
  | k + 1 =>
    let c : Fin 2 := ⟨k % 2, Nat.mod_lt k (by decide)⟩
    WithLp.toLp 2 fun j : Fin 2 ↦
      if j = c then (1 - (freezingCurvatureSeq (k - 1))⁻¹) * (freezingTraj k).ofLp j
      else (freezingTraj k).ofLp j

private lemma freezingCurvatureSeq_ge_eight (k : ℕ) : 8 ≤ freezingCurvatureSeq k := by
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hexp : freezingCurvatureSeq k = 4 + 4 * (2 : ℝ) ^ k := by
    dsimp only [freezingCurvatureSeq]; ring
  linarith

private lemma freezingTraj_bounds (k : ℕ) (j : Fin 2) :
    0 < (freezingTraj k).ofLp j ∧ (freezingTraj k).ofLp j ≤ 2 := by
  induction k with
  | zero => fin_cases j <;> simp [freezingTraj]
  | succ k ih =>
    dsimp only [freezingTraj, WithLp.ofLp_toLp]
    split_ifs with hj
    · have ha8 : 8 ≤ freezingCurvatureSeq (k - 1) := freezingCurvatureSeq_ge_eight (k - 1)
      have ha_pos : 0 < freezingCurvatureSeq (k - 1) := by linarith
      have hinv_pos : 0 < (freezingCurvatureSeq (k - 1))⁻¹ := inv_pos.mpr ha_pos
      have hinv_le : (freezingCurvatureSeq (k - 1))⁻¹ ≤ (8 : ℝ)⁻¹ :=
        (inv_le_inv₀ ha_pos (by norm_num : (0 : ℝ) < 8)).mpr ha8
      have hfac_pos : 0 < 1 - (freezingCurvatureSeq (k - 1))⁻¹ := by norm_num at hinv_le; linarith
      have hfac_le : 1 - (freezingCurvatureSeq (k - 1))⁻¹ ≤ 1 := by linarith
      exact ⟨mul_pos hfac_pos ih.1,
        (mul_le_mul_of_nonneg_right hfac_le ih.1.le).trans (by simpa using ih.2)⟩
    · exact ih

private lemma freezingTraj_sum_step (k : ℕ) :
    let c : Fin 2 := ⟨k % 2, Nat.mod_lt k (by decide)⟩
    (freezingTraj (k + 1)).ofLp 0 + (freezingTraj (k + 1)).ofLp 1 =
      (freezingTraj k).ofLp 0 + (freezingTraj k).ofLp 1 -
        (freezingCurvatureSeq (k - 1))⁻¹ * (freezingTraj k).ofLp c := by
  intro c
  dsimp only [freezingTraj, WithLp.ofLp_toLp]
  by_cases hk : k % 2 = 0
  · have hc0 : c = 0 := Fin.ext hk
    have h0 : (0 : Fin 2) = ⟨k % 2, Nat.mod_lt k (by decide)⟩ := hc0.symm
    have h1 : (1 : Fin 2) ≠ ⟨k % 2, Nat.mod_lt k (by decide)⟩ := fun heq ↦ by
      have hv := congrArg Fin.val heq; simp [hk] at hv
    simp only [h0, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h1, hc0]; ring
  · have hk1 : k % 2 = 1 := by omega
    have hc1 : c = 1 := Fin.ext hk1
    have h1 : (1 : Fin 2) = ⟨k % 2, Nat.mod_lt k (by decide)⟩ := hc1.symm
    have h0 : (0 : Fin 2) ≠ ⟨k % 2, Nat.mod_lt k (by decide)⟩ := fun heq ↦ by
      have hv := congrArg Fin.val heq; simp [hk1] at hv
    simp only [h1, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h0, hc1]; ring

private lemma freezingTraj_strictAnti_sum :
    StrictAnti (fun k ↦ (freezingTraj k).ofLp 0 + (freezingTraj k).ofLp 1) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  let c : Fin 2 := ⟨k % 2, Nat.mod_lt k (by decide)⟩
  have ha_pos : 0 < freezingCurvatureSeq (k - 1) :=
    lt_of_lt_of_le (by norm_num) (freezingCurvatureSeq_ge_eight (k - 1))
  have hdrop_pos : 0 < (freezingCurvatureSeq (k - 1))⁻¹ * (freezingTraj k).ofLp c :=
    mul_pos (inv_pos.mpr ha_pos) (freezingTraj_bounds k c).1
  linarith [freezingTraj_sum_step k]

private lemma freezingTraj_injective : Function.Injective freezingTraj := fun _ _ heq ↦
  freezingTraj_strictAnti_sum.injective (by rw [heq])

/-- State-dependent isotropic majorant scale evaluating to `freezingCurvatureSeq k` along
`freezingTraj k` and to `8` elsewhere. -/
private noncomputable def freezingScale (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @dite ℝ (∃ k, z = freezingTraj k) (Classical.propDecidable _)
    (fun h ↦ freezingCurvatureSeq (Classical.choose h)) (fun _ ↦ 8)

private lemma freezingScale_traj (k : ℕ) :
    freezingScale (freezingTraj k) = freezingCurvatureSeq k := by
  dsimp only [freezingScale]; split_ifs with h
  · exact congrArg freezingCurvatureSeq (freezingTraj_injective (Classical.choose_spec h).symm)
  · exact absurd ⟨k, rfl⟩ h

private lemma eight_le_freezingScale (z : EuclideanSpace ℝ (Fin 2)) : 8 ≤ freezingScale z := by
  dsimp only [freezingScale]; split_ifs with h
  · exact freezingCurvatureSeq_ge_eight (Classical.choose h)
  · exact le_rfl

/-- Upper curvature necessity counterexample (`N = 2, C = 2, τ = 1`): on the coercive quadratic
`f(x) = (1 / 2) * ‖x‖ ^ 2` with round-robin `MasterState` updates (`HasEssentialCyclicBlocks _ 1`,
bounded `MasterState` delay `≤ 1`, bounded iterates), there exists a state-dependent majorant `A`
satisfying `IsBlockQuadraticMajorant f A` and `HasLiteralMajorantCurvature`
(`(3 / 2) • 1 ≤ Γ^k_c ≤ 4 • 1` for all `k, c`), yet `A(x^{k, δ_k})` is unbounded and the iterates
converge to a non-stationary limit `xLim` with `gradient f xLim ≠ 0`. -/
theorem counterexample_theo_bd3mg_gamma_upper_bound_freezing :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let blocks0 : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let cSeq : ℕ → Fin 2 := fun k ↦ ⟨k % 2, Nat.mod_lt k (by decide)⟩
    IsSmoothSemialgebraicObjective f 1 ∧
      ∃ A : ∀ S : Finset (Fin 2), EuclideanSpace ℝ (Fin 2) → Matrix S S ℝ,
        let state : ℕ → MasterState 2 2 :=
          fun k ↦ Nat.rec (initMasterState x0 blocks0)
            (fun m st ↦ masterStep f A st (cSeq m) (blocks0 (cSeq m))) k
        let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).x
        let S_upd : ℕ → Finset (Fin 2) := fun k ↦ (state k).blocks (cSeq k)
        let δ : ℕ → Fin 2 → ℕ := fun k n ↦
          if n ∈ S_upd k then 0 else (state k).iter - (state k).dispatchIter (cSeq k)
        let dMem : ∀ k, EuclideanSpace ℝ (S_upd k) :=
          fun k ↦ blockRestrict (S_upd k) ((state k).memSent (cSeq k))
        IsBlockQuadraticMajorant f A ∧
          (∀ k, PairwiseDisjointBlocks (state k).blocks ∧ CFoldDisjointBlocks (state k).blocks) ∧
          HasBoundedActiveUnionDelay (fun k ↦ activeUnion (state k).blocks) 0 ∧
          HasEssentialCyclicBlocks S_upd 1 ∧
          (∀ k n, δ k n ≤ 1) ∧
          HasLiteralMajorantCurvature A x δ (fun k ↦ (state k).blocks) 1 1 (1 / 2) 4 ∧
          IsSubspaceBD3MGSequence f A x S_upd δ dMem ∧
          Bornology.IsBounded (Set.range x) ∧
          (∀ k, 2 ≤ (x k).ofLp 0 + (x k).ofLp 1) ∧
          (∃ xLim, Filter.Tendsto x Filter.atTop (nhds xLim) ∧ gradient f xLim ≠ 0) ∧
          ¬ ∃ xStar, Filter.Tendsto x Filter.atTop (nhds xStar) ∧ gradient f xStar = 0 := by
  intro f blocks0 x0 cSeq
  have hf_eq : f = halfNormSqObj (N := 2) := rfl
  have hf_smooth : IsSmoothSemialgebraicObjective f 1 := by
    rw [hf_eq]; exact isSmoothSemialgebraicObjective_halfNormSqObj 2
  let A : ∀ S : Finset (Fin 2), EuclideanSpace ℝ (Fin 2) → Matrix S S ℝ :=
    fun S z ↦ freezingScale z • (1 : Matrix S S ℝ)
  refine ⟨hf_smooth, A, ?_⟩
  intro state x S_upd δ dMem
  have hA_maj : IsBlockQuadraticMajorant f A := by
    rw [isBlockQuadraticMajorant_iff]
    refine ⟨fun S xTilde ↦ Matrix.PosDef.smul Matrix.PosDef.one
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (eight_le_freezingScale xTilde)),
      fun S xTilde v ↦ ?_⟩
    rw [blockSlice_def, blockQuadMajorant_def, energyQuad_smul_one]
    let d := v - blockRestrict S xTilde
    have hlip := le_add_inner_gradient_add_half_lipschitz hf_smooth.1 hf_smooth.2.2.2.2 xTilde
      (blockUpdate S xTilde d)
    rw [Real.coe_toNNReal 1 zero_le_one, blockUpdate_sub_self, inner_blockEmbed_right,
      norm_blockEmbed, ← blockGrad_def] at hlip
    have hscale : 1 ≤ freezingScale xTilde :=
      le_trans (by norm_num) (eight_le_freezingScale xTilde)
    nlinarith [sq_nonneg ‖d‖]
  have hdisj0 : PairwiseDisjointBlocks blocks0 := pairwiseDisjointBlocks_two_singletons
  have hstep_state : ∀ k,
      state (k + 1) = masterStep f A (state k) (cSeq k) (blocks0 (cSeq k)) := fun _ ↦ rfl
  have hblocks_eq : ∀ k, (state k).blocks = blocks0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [hstep_state k, masterStep_blocks, ih, masterUpdateBlocks_def, Function.update_eq_self]
  have hS_valid : ∀ k, blocks0 (cSeq k) ⊆
      Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k)) := by
    intro k j hj; rw [Finset.mem_sdiff, hblocks_eq k]
    exact ⟨Finset.mem_univ j, fun hm ↦ (Finset.mem_sdiff.mp hm).2 hj⟩
  have hinv := masterState_booking_invariant hdisj0 rfl hstep_state hS_valid
  have hseq : IsSubspaceBD3MGSequence f A x S_upd δ dMem :=
    isSubspaceBD3MGSequence_of_masterStep hdisj0 rfl hstep_state hS_valid
  have hcSeq_succ_ne : ∀ k, cSeq (k + 1) ≠ cSeq k := by
    intro k heq; have hv := congrArg Fin.val heq; dsimp only [cSeq] at hv; omega
  have hcSeq_add_two : ∀ k, cSeq (k + 2) = cSeq k := fun k ↦ by ext; simp [cSeq]
  have htraj_unchanged : ∀ k,
      (freezingTraj k).ofLp (cSeq k) = (freezingTraj (k - 1)).ofLp (cSeq k) := by
    intro k; cases k with
    | zero => rfl
    | succ m =>
      dsimp only [freezingTraj, WithLp.ofLp_toLp, Nat.add_sub_cancel]
      split_ifs with h
      · exact absurd h (hcSeq_succ_ne m)
      · rfl
  have hSc_eq : ∀ k, (state k).blocks (cSeq k) = {cSeq k} := fun k ↦ by
    rw [hblocks_eq k]
    by_cases hk : k % 2 = 0
    · have hc0 : cSeq k = 0 := Fin.ext hk; rw [hc0]; rfl
    · have hk1 : k % 2 = 1 := by omega
      have hc1 : cSeq k = 1 := Fin.ext hk1; rw [hc1]; rfl
  have hsync_state : ∀ k,
      (state k).x = freezingTraj k ∧
        (state k).dispatchIter (cSeq k) = k - 1 ∧
        (state k).xSent (cSeq k) = freezingTraj (k - 1) ∧
        (state k).dispatchIter (cSeq (k + 1)) = k ∧
        (state k).xSent (cSeq (k + 1)) = freezingTraj k := by
    intro k; induction k with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨hx_k, _, hxSent_cur, hdisp_next, hxSent_next⟩
      have hne : cSeq (k + 1) ≠ cSeq k := hcSeq_succ_ne k
      have hx_succ : (state (k + 1)).x = freezingTraj (k + 1) := by
        rw [hstep_state k, masterStep_def]; dsimp only
        rw [hSc_eq k, hxSent_cur, hx_k]; dsimp only [A]
        rw [freezingScale_traj (k - 1),
          bd3mgWorkerStep_smul_one f
            (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (freezingCurvatureSeq_ge_eight (k - 1)))
            {cSeq k} (freezingTraj (k - 1)) _]
        ext j
        by_cases hj : j = cSeq k
        · subst hj
          simp only [blockUpdate_ofLp_of_mem _ _ _ (Finset.mem_singleton_self (cSeq k)),
            PiLp.neg_apply, PiLp.smul_apply, blockGrad_ofLp, smul_eq_mul, hf_eq,
            gradient_halfNormSqObj, ← htraj_unchanged k, freezingTraj, WithLp.ofLp_toLp]
          have hc_eq : cSeq k = ⟨k % 2, Nat.mod_lt k (by decide)⟩ := rfl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc_eq h]; ring
        · have hj_ne : j ≠ ⟨k % 2, Nat.mod_lt k (by decide)⟩ := hj
          simp only [blockUpdate_ofLp_of_notMem _ _ _ (Finset.notMem_singleton.mpr hj),
            freezingTraj, WithLp.ofLp_toLp, ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne]
      refine ⟨hx_succ, ?_, ?_, ?_, ?_⟩
      · rw [hstep_state k, masterStep_def]; simp [hne, hdisp_next]
      · rw [hstep_state k, masterStep_def]; simp [hne, hxSent_next]
      · rw [hcSeq_add_two k, hstep_state k, masterStep_def]; simp [(hinv k).1]
      · rw [hcSeq_add_two k, hstep_state k, masterStep_def, ← hx_succ, hstep_state k,
          masterStep_def]; simp
  have hx_eq : ∀ k, x k = freezingTraj k := fun k ↦ (hsync_state k).1
  have hδ_le_one : ∀ k n, δ k n ≤ 1 := by
    intro k n; dsimp only [δ]; split_ifs
    · exact zero_le_one
    · rw [(hinv k).1, (hsync_state k).2.1]; omega
  have hread_eq : ∀ k, delayedReadVec x δ k = freezingTraj (k - 1) := by
    intro k; ext n; rw [delayedReadVec_ofLp]; dsimp only [δ]; split_ifs with hn
    · have hnc : n = cSeq k := Finset.mem_singleton.mp (hSc_eq k ▸ hn)
      subst hnc; rw [Nat.sub_zero, hx_eq k, htraj_unchanged k]
    · rw [(hinv k).1, (hsync_state k).2.1, hx_eq]
      have hk_sub : k - (k - (k - 1)) = k - 1 := by omega
      rw [hk_sub]
  have hunion_univ : ∀ k, activeUnion (state k).blocks = Finset.univ := fun k ↦ by
    rw [hblocks_eq k]; exact activeUnion_two_singletons
  have hdelay0 : HasBoundedActiveUnionDelay (fun k ↦ activeUnion (state k).blocks) 0 := by
    rw [hasBoundedActiveUnionDelay_iff]; intro k n _; rw [Finset.mem_biUnion]
    exact ⟨k, by simp, by rw [hunion_univ k]; exact Finset.mem_univ n⟩
  have hcyclic : HasEssentialCyclicBlocks S_upd 1 := by
    simpa only [S_upd, hblocks_eq] using hasEssentialCyclicBlocks_roundRobin_two
  have hcurv_lit : HasLiteralMajorantCurvature A x δ (fun k ↦ (state k).blocks) 1 1 (1 / 2) 4 := by
    rw [hasLiteralMajorantCurvature_iff]
    refine ⟨by norm_num, by norm_num, fun k c ↦ ?_⟩
    rw [hread_eq k, hx_eq k]
    have hgam_val : freezingCurvatureSeq (k - 1) - (1 / 2 : ℝ) * freezingCurvatureSeq k =
        if k = 0 then 4 else 2 := by
      cases k with
      | zero => simp [freezingCurvatureSeq]; norm_num
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, freezingCurvatureSeq]; ring
    have hgam : gammaMatrix A ((state k).blocks c) (freezingTraj (k - 1)) (freezingTraj k) =
        (if k = 0 then (4 : ℝ) else 2) •
          (1 : Matrix ((state k).blocks c) ((state k).blocks c) ℝ) := by
      ext i j
      dsimp only [gammaMatrix_def, A]
      rw [freezingScale_traj (k - 1), freezingScale_traj k]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← hgam_val]; ring
    rw [hgam]; simp only [Nat.cast_one, Real.sqrt_one, mul_one]
    exact ⟨smul_one_le_smul_one (by split_ifs <;> norm_num),
      smul_one_le_smul_one (by split_ifs <;> norm_num)⟩
  have hsum_lower : ∀ k, 2 + 2 * (1 / 2 : ℝ) ^ k ≤
      (freezingTraj k).ofLp 0 + (freezingTraj k).ofLp 1 := by
    intro k; induction k with
    | zero => simp [freezingTraj]
    | succ k ih =>
      have hstep_sum := freezingTraj_sum_step k
      dsimp only at hstep_sum
      have hc_le : (freezingTraj k).ofLp (cSeq k) ≤ 2 := (freezingTraj_bounds k (cSeq k)).2
      have ha_pos : 0 < freezingCurvatureSeq (k - 1) :=
        lt_of_lt_of_le (by norm_num) (freezingCurvatureSeq_ge_eight (k - 1))
      have h1 : (freezingCurvatureSeq (k - 1))⁻¹ * (freezingTraj k).ofLp (cSeq k) ≤
          2 / freezingCurvatureSeq (k - 1) := by
        rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hc_le (inv_nonneg.mpr ha_pos.le)
      have h2 : 2 / freezingCurvatureSeq (k - 1) ≤ (1 / 2 : ℝ) ^ k := by
        rw [div_le_iff₀ ha_pos]
        cases k with
        | zero => simp [freezingCurvatureSeq]; norm_num
        | succ m =>
          simp only [Nat.add_sub_cancel, freezingCurvatureSeq]
          have hcancel : (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) = 1 := by
            rw [← mul_pow]; norm_num
          have hmul : (1 / 2 : ℝ) ^ (m + 1) * (4 + (2 : ℝ) ^ (m + 2)) =
              4 * (1 / 2 : ℝ) ^ (m + 1) + 2 := by
            calc (1 / 2 : ℝ) ^ (m + 1) * (4 + (2 : ℝ) ^ (m + 2))
                = 4 * (1 / 2 : ℝ) ^ (m + 1) +
                    ((1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1)) * 2 := by ring
              _ = 4 * (1 / 2 : ℝ) ^ (m + 1) + 2 := by rw [hcancel, one_mul]
          linarith [show 0 ≤ 4 * (1 / 2 : ℝ) ^ (m + 1) by positivity]
      have hdrop_le := h1.trans h2
      have hpow_step : 2 + 2 * (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ k =
          2 + 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
      linarith
  have hsum_ge_two : ∀ k, 2 ≤ (x k).ofLp 0 + (x k).ofLp 1 := fun k ↦ by
    rw [hx_eq k]
    linarith [hsum_lower k, show 0 ≤ 2 * (1 / 2 : ℝ) ^ k by positivity]
  have hbdd : Bornology.IsBounded (Set.range x) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨3, ?_⟩
    rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, hx_eq k]
    have hb0 := freezingTraj_bounds k 0; have hb1 := freezingTraj_bounds k 1
    have hsq : ‖freezingTraj k‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; nlinarith
    nlinarith [norm_nonneg (freezingTraj k)]
  have hanti : ∀ j : Fin 2, Antitone (fun k ↦ (x k).ofLp j) := by
    intro j; refine antitone_nat_of_succ_le fun k ↦ ?_
    dsimp only; rw [hx_eq (k + 1), hx_eq k]
    dsimp only [freezingTraj, WithLp.ofLp_toLp]; split_ifs
    · have ha_pos : 0 < freezingCurvatureSeq (k - 1) :=
        lt_of_lt_of_le (by norm_num) (freezingCurvatureSeq_ge_eight (k - 1))
      have hfac_le : 1 - (freezingCurvatureSeq (k - 1))⁻¹ ≤ 1 := by linarith [inv_pos.mpr ha_pos]
      exact (mul_le_mul_of_nonneg_right hfac_le (freezingTraj_bounds k j).1.le).trans (by simp)
    · exact le_rfl
  have hlim_coord : ∀ j : Fin 2, ∃ l : ℝ,
      Filter.Tendsto (fun k ↦ (x k).ofLp j) Filter.atTop (nhds l) := by
    intro j; refine ⟨_, tendsto_atTop_ciInf (hanti j) ⟨0, ?_⟩⟩
    rintro _ ⟨k, rfl⟩; dsimp only; rw [hx_eq k]; exact (freezingTraj_bounds k j).1.le
  obtain ⟨l₀, hl₀⟩ := hlim_coord 0
  obtain ⟨l₁, hl₁⟩ := hlim_coord 1
  let xLim : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![l₀, l₁]
  have htendsto_lim : Filter.Tendsto x Filter.atTop (nhds xLim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun k ↦ ((x k).ofLp 0 - l₀) ^ 2) Filter.atTop (nhds 0) := by
      simpa using (hl₀.sub_const l₀).pow 2
    have h1 : Filter.Tendsto (fun k ↦ ((x k).ofLp 1 - l₁) ^ 2) Filter.atTop (nhds 0) := by
      simpa using (hl₁.sub_const l₁).pow 2
    have hsq_tendsto : Filter.Tendsto (fun k ↦ ((x k).ofLp 0 - l₀) ^ 2 + ((x k).ofLp 1 - l₁) ^ 2)
        Filter.atTop (nhds 0) := by simpa using h0.add h1
    have hnorm_eq : (fun k ↦ ‖x k - xLim‖) =
        fun k ↦ Real.sqrt (((x k).ofLp 0 - l₀) ^ 2 + ((x k).ofLp 1 - l₁) ^ 2) := by
      ext k
      have hsq : ‖x k - xLim‖ ^ 2 = ((x k).ofLp 0 - l₀) ^ 2 + ((x k).ofLp 1 - l₁) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [xLim, Real.norm_eq_abs, sq_abs]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_eq, ← Real.sqrt_zero]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
  have hl_sum : 2 ≤ l₀ + l₁ := ge_of_tendsto' (hl₀.add hl₁) hsum_ge_two
  have hgrad_lim_ne : gradient f xLim ≠ 0 := by
    rw [hf_eq, gradient_halfNormSqObj]; intro h0
    have h00 := congr_fun (congrArg WithLp.ofLp h0) 0
    have h01 := congr_fun (congrArg WithLp.ofLp h0) 1
    simp [xLim] at h00 h01; linarith
  exact ⟨hA_maj,
    fun k ↦ ⟨(hinv k).2.1, ((hinv k).2.1).cFoldDisjointBlocks (by decide)⟩,
    hdelay0, hcyclic, hδ_le_one, hcurv_lit,
    hseq, hbdd, hsum_ge_two, ⟨xLim, htendsto_lim, hgrad_lim_ne⟩,
    fun ⟨_, hxStar, hstat⟩ ↦ hgrad_lim_ne (tendsto_nhds_unique htendsto_lim hxStar ▸ hstat)⟩

end ConvergenceCounterexamples

end Papers.arxiv_2002_02328
