module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Meng and Xiuxian Li, "Aug-PDG: Linear Convergence of Convex Optimization with Inequality
Constraints", arXiv:2011.08569 (v1), https://arxiv.org/abs/2011.08569. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_08569.Convergence

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Section 4 Power-System Optimization Example and Nonlinear Intended-Domain Witness

Formalization of the Section 4 optimization model (Problem (53)) and a
complete non-degenerate nonlinearly constrained witness instantiating Theorem 1
(`augPdgSeq_linear_convergence` and `augPdgMap_semiGlobal_radius`):

1. **Section 4 power-system model (Problem (53))**: `powerSystemObj`,
   `powerSystemQuadCon`, `powerSystemLowerCon`, `powerSystemUpperCon`, their global convexity
   (`convexOn_powerSystemObj`, `convexOn_powerSystemQuadCon`, `convexOn_powerSystemLowerCon`,
   `convexOn_powerSystemUpperCon`), gradient formulas, quadratic gradient growth and smoothness
   of `powerSystemObj`, and KKT/LICQ characterization for the one-bus (`n = 1`) instance.
2. **Non-degenerate nonlinearly constrained witness**: `witnessObj`, `witnessCon`, `witnessXStar`,
   `witnessLamStar`, verification of all Assumptions 1–3 (`isKKT_witness`, `hasActiveLICQ_witness`,
   `hasQuadraticGradGrowth_witness`, `hasLipschitzGrad_witnessObj`, `hasLipschitzGrad_witnessCon`,
   `norm_grad_witnessCon_le`), and concrete instantiation of `augPdgSeq_linear_convergence` and
   `augPdgMap_semiGlobal_radius` (`witness_augPdgSeq_linear_convergence`,
   `witness_augPdgMap_semiGlobal_radius`).

## Main declarations

- `Papers.arxiv_2011_08569.powerSystemObj`, `Papers.arxiv_2011_08569.powerSystemQuadCon`,
  `Papers.arxiv_2011_08569.powerSystemLowerCon`,
  `Papers.arxiv_2011_08569.powerSystemUpperCon`,
  `Papers.arxiv_2011_08569.convexOn_powerSystemObj`,
  `Papers.arxiv_2011_08569.convexOn_powerSystemQuadCon`,
  `Papers.arxiv_2011_08569.convexOn_powerSystemLowerCon`,
  `Papers.arxiv_2011_08569.convexOn_powerSystemUpperCon`,
  `Papers.arxiv_2011_08569.hasQuadraticGradGrowth_powerSystemObj`,
  `Papers.arxiv_2011_08569.hasLipschitzGrad_powerSystemObj`,
  `Papers.arxiv_2011_08569.powerSystemOneBusCon`,
  `Papers.arxiv_2011_08569.isKKT_powerSystemOneBus`,
  `Papers.arxiv_2011_08569.hasActiveLICQ_powerSystemOneBus`.
- `Papers.arxiv_2011_08569.witnessObj`, `Papers.arxiv_2011_08569.witnessCon`,
  `Papers.arxiv_2011_08569.witnessXStar`, `Papers.arxiv_2011_08569.witnessLamStar`,
  `Papers.arxiv_2011_08569.isKKT_witness`, `Papers.arxiv_2011_08569.hasActiveLICQ_witness`,
  `Papers.arxiv_2011_08569.witness_augPdgSeq_linear_convergence`,
  `Papers.arxiv_2011_08569.witness_augPdgMap_semiGlobal_radius`.

## Source correspondence

Anchored to `Linear_Convergence_Nonlinear_Constriants.tex` (`arXiv:2011.08569v1`):

- Section 4, Problem (53): `powerSystemObj`,
  `powerSystemQuadCon`, `powerSystemLowerCon`, `powerSystemUpperCon`, `powerSystemOneBusCon`,
  `isKKT_powerSystemOneBus`, `hasActiveLICQ_powerSystemOneBus`.
- Section 3.1, Theorem 1 & Definition 1:
  `witness_augPdgSeq_linear_convergence`, `witness_augPdgMap_semiGlobal_radius`.

## Formalization notes

See `README.md` (`## Formalization Notes`). Section 4 numerical simulation curves in Figure 1 are
empirical plots; the underlying constrained optimization formulation (53) and a globally
gradient-bounded nonlinear instance of Theorem 1 are formalized here.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2011_08569

/-! ### 1. Section 4 Power-System Constrained Optimization Model (Problem (53)) -/

section PowerSystemExample

/-- Section 4 objective function `f(p, q) = ∑ i, ((p_i - p_{v,i})^2 + q_i^2)` on
`EuclideanSpace ℝ (Fin (n + n))` where `x (Fin.castAdd n i) = p_i` and
`x (Fin.natAdd n i) = q_i`. -/
def powerSystemObj {n : ℕ} (pv : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  ∑ i : Fin n, ((x (Fin.castAdd n i) - pv i) ^ 2 + x (Fin.natAdd n i) ^ 2)

/-- Definitional unfolding of `powerSystemObj`. -/
theorem powerSystemObj_def {n : ℕ} (pv : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin (n + n))) :
    powerSystemObj pv x =
      ∑ i : Fin n, ((x (Fin.castAdd n i) - pv i) ^ 2 + x (Fin.natAdd n i) ^ 2) := rfl

/-- Section 4 nonlinear quadratic inequality constraint `g_i(p, q) = p_1^2 + q_i^2 - S_i ≤ 0`. -/
def powerSystemQuadCon {n : ℕ} [NeZero n] (S : Fin n → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  x (Fin.castAdd n 0) ^ 2 + x (Fin.natAdd n i) ^ 2 - S i

/-- Definitional unfolding of `powerSystemQuadCon`. -/
theorem powerSystemQuadCon_def {n : ℕ} [NeZero n] (S : Fin n → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + n))) :
    powerSystemQuadCon S i x =
      x (Fin.castAdd n 0) ^ 2 + x (Fin.natAdd n i) ^ 2 - S i := rfl

/-- Section 4 lower bound constraint `-p_i ≤ 0` (`0 ≤ p_i`). -/
def powerSystemLowerCon {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  -x (Fin.castAdd n i)

/-- Definitional unfolding of `powerSystemLowerCon`. -/
theorem powerSystemLowerCon_def {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin (n + n))) :
    powerSystemLowerCon i x = -x (Fin.castAdd n i) := rfl

/-- Section 4 upper bound constraint `p_i - p_{v,i} ≤ 0` (`p_i ≤ p_{v,i}`). -/
def powerSystemUpperCon {n : ℕ} (pv : Fin n → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  x (Fin.castAdd n i) - pv i

/-- Definitional unfolding of `powerSystemUpperCon`. -/
theorem powerSystemUpperCon_def {n : ℕ} (pv : Fin n → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + n))) :
    powerSystemUpperCon pv i x = x (Fin.castAdd n i) - pv i := rfl

private lemma convexOn_coord_sub_sq {d : ℕ} (k : Fin d) (c : ℝ) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x k - c) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : a * x k + b * y k - c = a * (x k - c) + b * (y k - c) := by
    have hc : (a + b) * c = c := by rw [hab, one_mul]
    linarith
  rw [hlin]
  have hdiff : a * (x k - c) ^ 2 + b * (y k - c) ^ 2 -
      (a * (x k - c) + b * (y k - c)) ^ 2 = a * b * ((x k - c) - (y k - c)) ^ 2 := by
    have ha' : a = 1 - b := by linarith
    rw [ha']; ring
  have hnn : 0 ≤ a * b * ((x k - c) - (y k - c)) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- Global convexity of the Section 4 objective `powerSystemObj`. -/
theorem convexOn_powerSystemObj {n : ℕ} (pv : Fin n → ℝ) :
    ConvexOn ℝ univ (powerSystemObj pv) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [powerSystemObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := (convexOn_coord_sub_sq (Fin.castAdd n i) (pv i)).2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := (convexOn_coord_sub_sq (Fin.natAdd n i) 0).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul, sub_zero] at h1 h2
  linarith

/-- Global convexity of each Section 4 quadratic constraint `powerSystemQuadCon`. -/
theorem convexOn_powerSystemQuadCon {n : ℕ} [NeZero n] (S : Fin n → ℝ) (i : Fin n) :
    ConvexOn ℝ univ (powerSystemQuadCon S i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [powerSystemQuadCon_def, smul_eq_mul]
  have h1 := (convexOn_coord_sub_sq (Fin.castAdd n 0) 0).2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := (convexOn_coord_sub_sq (Fin.natAdd n i) 0).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul, sub_zero] at h1 h2
  have hS : (a + b) * S i = S i := by rw [hab, one_mul]
  linarith

/-- Global convexity of each Section 4 lower bound constraint `powerSystemLowerCon`. -/
theorem convexOn_powerSystemLowerCon {n : ℕ} (i : Fin n) :
    ConvexOn ℝ univ (powerSystemLowerCon i) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [powerSystemLowerCon_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linarith

/-- Global convexity of each Section 4 upper bound constraint `powerSystemUpperCon`. -/
theorem convexOn_powerSystemUpperCon {n : ℕ} (pv : Fin n → ℝ) (i : Fin n) :
    ConvexOn ℝ univ (powerSystemUpperCon pv i) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [powerSystemUpperCon_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hpv : (a + b) * pv i = pv i := by rw [hab, one_mul]
  linarith

private lemma hasFDerivAt_coord {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z k)
      (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))) x := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) =
      (innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
    ext z; simp [EuclideanSpace.inner_single_left]
  rw [hfun]
  exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt

private lemma hasFDerivAt_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f' x : E} (h : HasGradientAt f f' x) :
    HasFDerivAt f (innerSL ℝ f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h
  have heq : InnerProductSpace.toDual ℝ E f' = innerSL ℝ f' :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rwa [heq] at h

private lemma hasGradientAt_coord_sub_sq {d : ℕ} (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z k - c) ^ 2)
      ((2 * (x k - c)) • EuclideanSpace.single k (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasFDerivAt_coord k x).sub_const c).pow 2
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      ((2 * (x k - c)) • EuclideanSpace.single k (1 : ℝ)) =
      innerSL ℝ ((2 * (x k - c)) • EuclideanSpace.single k (1 : ℝ)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  refine h1.congr_fderiv ?_
  ext v
  simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_apply, innerSL_apply_apply,
    real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul, smul_eq_mul]

/-- Exact gradient formula for `powerSystemObj`. -/
theorem hasGradientAt_powerSystemObj {n : ℕ} (pv : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + n))) :
    HasGradientAt (powerSystemObj pv)
      (∑ i : Fin n,
        ((2 * (x (Fin.castAdd n i) - pv i)) • EuclideanSpace.single (Fin.castAdd n i) (1 : ℝ) +
         (2 * x (Fin.natAdd n i)) • EuclideanSpace.single (Fin.natAdd n i) (1 : ℝ))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + n)))
      (∑ i : Fin n,
        ((2 * (x (Fin.castAdd n i) - pv i)) • EuclideanSpace.single (Fin.castAdd n i) (1 : ℝ) +
         (2 * x (Fin.natAdd n i)) • EuclideanSpace.single (Fin.natAdd n i) (1 : ℝ))) =
      innerSL ℝ (∑ i : Fin n,
        ((2 * (x (Fin.castAdd n i) - pv i)) • EuclideanSpace.single (Fin.castAdd n i) (1 : ℝ) +
         (2 * x (Fin.natAdd n i)) • EuclideanSpace.single (Fin.natAdd n i) (1 : ℝ))) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq, map_sum]
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + n)) ↦
          (z (Fin.castAdd n i) - pv i) ^ 2 + z (Fin.natAdd n i) ^ 2)
        (innerSL ℝ ((2 * (x (Fin.castAdd n i) - pv i)) •
            EuclideanSpace.single (Fin.castAdd n i) (1 : ℝ) +
          (2 * x (Fin.natAdd n i)) • EuclideanSpace.single (Fin.natAdd n i) (1 : ℝ))) x :=
    fun i ↦ by
      rw [map_add]
      have h1 := hasFDerivAt_of_hasGradientAt
        (hasGradientAt_coord_sub_sq (Fin.castAdd n i) (pv i) x)
      have h2 := hasFDerivAt_of_hasGradientAt
        (hasGradientAt_coord_sub_sq (Fin.natAdd n i) 0 x)
      simp only [sub_zero] at h2
      exact h1.fun_add h2
  have hfun : powerSystemObj pv = fun z ↦
      ∑ i : Fin n, ((z (Fin.castAdd n i) - pv i) ^ 2 + z (Fin.natAdd n i) ^ 2) := rfl
  rw [hfun]
  exact HasFDerivAt.fun_sum fun i _ ↦ hterm i

private lemma gradient_powerSystemObj_sub_eq {n : ℕ} (pv : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin (n + n))) :
    ∇ (powerSystemObj pv) x - ∇ (powerSystemObj pv) y = (2 : ℝ) • (x - y) := by
  rw [(hasGradientAt_powerSystemObj pv x).gradient, (hasGradientAt_powerSystemObj pv y).gradient]
  ext k
  simp only [WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.sub_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  have hne_idx : ∀ a b : Fin n, Fin.castAdd n a ≠ Fin.addNat b n := fun a b h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_addNat] at hv
    omega
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · rw [Finset.sum_eq_single i]
    · simp [hne_idx i i]; ring
    · intro j _ hj; simp [hj, hne_idx i j]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Finset.sum_eq_single i]
    · simp [(hne_idx i i).symm]; ring
    · intro j _ hj; simp [hj, (hne_idx j i).symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `powerSystemObj` satisfies global quadratic gradient growth with modulus `μ = 2`. -/
theorem hasQuadraticGradGrowth_powerSystemObj {n : ℕ} (pv : Fin n → ℝ)
    (xStar : EuclideanSpace ℝ (Fin (n + n))) :
    HasQuadraticGradGrowth (powerSystemObj pv) xStar 2 := by
  refine ⟨two_pos, fun x ↦ ?_⟩
  rw [gradient_powerSystemObj_sub_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- `powerSystemObj` has `2`-Lipschitz gradient globally. -/
theorem hasLipschitzGrad_powerSystemObj {n : ℕ} (pv : Fin n → ℝ) :
    TauCeti.HasLipschitzGrad 2 (powerSystemObj pv) (∇ (powerSystemObj pv)) := by
  refine ⟨two_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [(hasGradientAt_powerSystemObj pv x).gradient]
    exact hasFDerivAt_of_hasGradientAt (hasGradientAt_powerSystemObj pv x)
  · rw [gradient_powerSystemObj_sub_eq, norm_smul, Real.norm_of_nonneg two_pos.le]

/-- Three-constraint family `(g₀, g₁, g₂)` for the one-bus (`n = 1`) Section 4 problem (53) on
`EuclideanSpace ℝ (Fin 2)`: `g₀(x) = x₀^2 + x₁^2 - S₀`, `g₁(x) = -x₀`, `g₂(x) = x₀ - pv₀`. -/
def powerSystemOneBusCon (S₀ pv₀ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => powerSystemQuadCon (n := 1) ![S₀] 0
  | 1 => powerSystemLowerCon (n := 1) 0
  | 2 => powerSystemUpperCon (n := 1) ![pv₀] 0

/-- Optimal primal-dual pair `(x*, λ*)` for the one-bus Section 4 problem when `0 < S₀` and
`√S₀ < pv₀`: `x* = (√S₀, 0)` and `λ* = ((pv₀ - √S₀) / √S₀, 0, 0)`. -/
def powerSystemOneBusXStar (S₀ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt S₀, 0]

/-- Optimal dual multiplier `λ* = ((pv₀ - √S₀) / √S₀, 0, 0)` for `powerSystemOneBusCon`. -/
def powerSystemOneBusLamStar (S₀ pv₀ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(pv₀ - Real.sqrt S₀) / Real.sqrt S₀, 0, 0]

private lemma hasGradientAt_oneBus_0 (S₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (powerSystemOneBusCon S₀ 0 0)
      ((2 * x 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * x 1) • EuclideanSpace.single 1 (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      ((2 * x 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * x 1) • EuclideanSpace.single 1 (1 : ℝ)) =
      innerSL ℝ ((2 * x 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * x 1) • EuclideanSpace.single 1 (1 : ℝ)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq, map_add]
  have h1 := hasFDerivAt_of_hasGradientAt (hasGradientAt_coord_sub_sq (0 : Fin 2) 0 x)
  have h2 := hasFDerivAt_of_hasGradientAt (hasGradientAt_coord_sub_sq (1 : Fin 2) 0 x)
  simp only [sub_zero] at h1 h2
  have hfun : powerSystemOneBusCon S₀ 0 0 =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 + z 1 ^ 2 - S₀ := by
    ext z; simp [powerSystemOneBusCon, powerSystemQuadCon_def]
  rw [hfun]
  exact (h1.fun_add h2).sub_const S₀

private lemma hasGradientAt_oneBus_1 (S₀ pv₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (powerSystemOneBusCon S₀ pv₀ 1)
      (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      innerSL ℝ (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq, map_neg]
  have hfun : powerSystemOneBusCon S₀ pv₀ 1 = fun z : EuclideanSpace ℝ (Fin 2) ↦ -(z 0) := by
    ext z; simp [powerSystemOneBusCon, powerSystemLowerCon_def]
  rw [hfun]
  exact (hasFDerivAt_coord (0 : Fin 2) x).fun_neg

private lemma hasGradientAt_oneBus_2 (S₀ pv₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (powerSystemOneBusCon S₀ pv₀ 2)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  have hfun : powerSystemOneBusCon S₀ pv₀ 2 = fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - pv₀ := by
    ext z; simp [powerSystemOneBusCon, powerSystemUpperCon_def]
  rw [hfun]
  exact (hasFDerivAt_coord (0 : Fin 2) x).sub_const pv₀

/-- KKT optimality of `(powerSystemOneBusXStar S₀, powerSystemOneBusLamStar S₀ pv₀)` for the
one-bus Section 4 problem whenever `0 < S₀` and `√S₀ < pv₀`. -/
theorem isKKT_powerSystemOneBus {S₀ pv₀ : ℝ} (hS : 0 < S₀) (hpv : Real.sqrt S₀ < pv₀) :
    IsKKT (powerSystemObj ![pv₀]) (powerSystemOneBusCon S₀ pv₀)
      (powerSystemOneBusXStar S₀) (powerSystemOneBusLamStar S₀ pv₀) := by
  have hsq : Real.sqrt S₀ ^ 2 = S₀ := Real.sq_sqrt hS.le
  have hrt_pos : 0 < Real.sqrt S₀ := Real.sqrt_pos.mpr hS
  have hg0 : powerSystemOneBusCon S₀ pv₀ 0 (powerSystemOneBusXStar S₀) = 0 := by
    simp [powerSystemOneBusCon, powerSystemQuadCon_def, powerSystemOneBusXStar, hsq]
  have hg1 : powerSystemOneBusCon S₀ pv₀ 1 (powerSystemOneBusXStar S₀) ≤ 0 := by
    simp [powerSystemOneBusCon, powerSystemLowerCon_def, powerSystemOneBusXStar, hrt_pos.le]
  have hg2 : powerSystemOneBusCon S₀ pv₀ 2 (powerSystemOneBusXStar S₀) ≤ 0 := by
    simp [powerSystemOneBusCon, powerSystemUpperCon_def, powerSystemOneBusXStar, hpv.le]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hg0.le
    · exact hg1
    · exact hg2
  · fin_cases i
    · simp only [powerSystemOneBusLamStar, WithLp.ofLp_toLp]
      exact div_nonneg (sub_nonneg.mpr hpv.le) hrt_pos.le
    · simp [powerSystemOneBusLamStar]
    · simp [powerSystemOneBusLamStar]
  · fin_cases i
    · simp [hg0]
    · simp [powerSystemOneBusLamStar]
    · simp [powerSystemOneBusLamStar]
  · have hcon0 : powerSystemOneBusCon S₀ pv₀ 0 = powerSystemOneBusCon S₀ 0 0 := by
      ext z; simp [powerSystemOneBusCon]
    rw [(hasGradientAt_powerSystemObj ![pv₀] (powerSystemOneBusXStar S₀)).gradient,
      Fin.sum_univ_three, hcon0,
      (hasGradientAt_oneBus_0 S₀ (powerSystemOneBusXStar S₀)).gradient,
      (hasGradientAt_oneBus_1 S₀ pv₀ (powerSystemOneBusXStar S₀)).gradient,
      (hasGradientAt_oneBus_2 S₀ pv₀ (powerSystemOneBusXStar S₀)).gradient]
    ext k
    fin_cases k
    · simp [powerSystemOneBusXStar, powerSystemOneBusLamStar]
      field_simp [hrt_pos.ne']
      ring
    · simp [powerSystemOneBusXStar, powerSystemOneBusLamStar]

/-- Active-set LICQ holds at `powerSystemOneBusXStar S₀` whenever `0 < S₀` and `√S₀ < pv₀`. -/
theorem hasActiveLICQ_powerSystemOneBus {S₀ pv₀ : ℝ} (hS : 0 < S₀) (hpv : Real.sqrt S₀ < pv₀) :
    HasActiveLICQ (powerSystemOneBusCon S₀ pv₀) (powerSystemOneBusXStar S₀) := by
  have hrt_pos : 0 < Real.sqrt S₀ := Real.sqrt_pos.mpr hS
  rw [hasActiveLICQ_iff, Fintype.linearIndependent_iff]
  intro c hc i
  have hcon0 : powerSystemOneBusCon S₀ pv₀ 0 = powerSystemOneBusCon S₀ 0 0 := by
    ext z; simp [powerSystemOneBusCon]
  have hact1 : ¬powerSystemOneBusCon S₀ pv₀ 1 (powerSystemOneBusXStar S₀) = 0 := by
    simp [powerSystemOneBusCon, powerSystemLowerCon_def, powerSystemOneBusXStar, hrt_pos.ne']
  have hact2 : ¬powerSystemOneBusCon S₀ pv₀ 2 (powerSystemOneBusXStar S₀) = 0 := by
    simp [powerSystemOneBusCon, powerSystemUpperCon_def, powerSystemOneBusXStar,
      sub_eq_zero, hpv.ne]
  have hi0 : i.1 = 0 := by
    have hprop := i.2
    match hi : i.1 with
    | 0 => rfl
    | 1 => rw [hi] at hprop; exact absurd hprop hact1
    | 2 => rw [hi] at hprop; exact absurd hprop hact2
  have hsum : ∑ j : {j : Fin 3 // powerSystemOneBusCon S₀ pv₀ j (powerSystemOneBusXStar S₀) = 0},
      c j • ∇ (powerSystemOneBusCon S₀ pv₀ j.1) (powerSystemOneBusXStar S₀) =
      c i • ∇ (powerSystemOneBusCon S₀ pv₀ 0) (powerSystemOneBusXStar S₀) := by
    rw [Finset.sum_eq_single i]
    · rw [hi0]
    · intro j _ hji
      exfalso
      apply hji
      ext
      have hjprop := j.2
      match hj : j.1 with
      | 0 => rw [hi0]
      | 1 => rw [hj] at hjprop; exact absurd hjprop hact1
      | 2 => rw [hj] at hjprop; exact absurd hjprop hact2
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, hcon0, (hasGradientAt_oneBus_0 S₀ (powerSystemOneBusXStar S₀)).gradient] at hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  simp only [powerSystemOneBusXStar, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.single_apply, ↓reduceIte,
    mul_one, mul_zero, zero_mul, add_zero, WithLp.ofLp_zero, Pi.zero_apply, mul_eq_zero] at h0
  rcases h0 with hc0 | h2 | hrt0
  · exact hc0
  · norm_num at h2
  · exact absurd hrt0 hrt_pos.ne'

end PowerSystemExample

/-! ### 2. Non-Degenerate Nonlinearly Constrained Witness for Theorem 1 -/

section NonlinearWitness

/-- Smooth strongly-convex objective `f(x) = (x₀ - 2)^2 + (x₁ - 2)^2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - 2) ^ 2 + (x 1 - 2) ^ 2

/-- Two-constraint nonlinear convex family on `EuclideanSpace ℝ (Fin 2)`:
- `g₀(x) = √(1 + x₀^2 + x₁^2) - √2` (nonlinear, active at `x* = (1/√2, 1/√2)`, globally `2`-smooth
  and globally `1`-gradient-bounded),
- `g₁(x) = -x₀ - 2` (linear, strictly inactive at `x*`). -/
def witnessCon : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) - Real.sqrt 2
  | 1 => fun x ↦ -x 0 - 2

/-- Optimal primal point `x* = (1/√2, 1/√2)` on the boundary `x₀^2 + x₁^2 = 1`. -/
def witnessXStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]

/-- Optimal dual multiplier `λ* = (8 - 2√2, 0)` with strictly positive active multiplier
`λ* 0 > 0`. -/
def witnessLamStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![8 - 2 * Real.sqrt 2, 0]

private lemma one_add_norm_sq_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by
  positivity

private lemma hasGradientAt_witnessObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessObj
      ((2 * (x 0 - 2)) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * (x 1 - 2)) • EuclideanSpace.single 1 (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      ((2 * (x 0 - 2)) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * (x 1 - 2)) • EuclideanSpace.single 1 (1 : ℝ)) =
      innerSL ℝ ((2 * (x 0 - 2)) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * (x 1 - 2)) • EuclideanSpace.single 1 (1 : ℝ)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq, map_add]
  have h1 := hasFDerivAt_of_hasGradientAt (hasGradientAt_coord_sub_sq (0 : Fin 2) 2 x)
  have h2 := hasFDerivAt_of_hasGradientAt (hasGradientAt_coord_sub_sq (1 : Fin 2) 2 x)
  exact h1.fun_add h2

/-- `witnessObj` satisfies quadratic gradient growth at `witnessXStar` with `μ = 2`. -/
theorem hasQuadraticGradGrowth_witness :
    HasQuadraticGradGrowth witnessObj witnessXStar 2 := by
  refine ⟨two_pos, fun x ↦ ?_⟩
  have hdiff : ∇ witnessObj x - ∇ witnessObj witnessXStar = (2 : ℝ) • (x - witnessXStar) := by
    rw [(hasGradientAt_witnessObj x).gradient, (hasGradientAt_witnessObj witnessXStar).gradient]
    ext k
    fin_cases k <;> simp <;> ring
  rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- `witnessObj` has `2`-Lipschitz gradient globally. -/
theorem hasLipschitzGrad_witnessObj :
    TauCeti.HasLipschitzGrad 2 witnessObj (∇ witnessObj) := by
  refine ⟨two_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [(hasGradientAt_witnessObj x).gradient]
    exact hasFDerivAt_of_hasGradientAt (hasGradientAt_witnessObj x)
  · have hdiff : ∇ witnessObj x - ∇ witnessObj y = (2 : ℝ) • (x - y) := by
      rw [(hasGradientAt_witnessObj x).gradient, (hasGradientAt_witnessObj y).gradient]
      ext k
      fin_cases k <;> simp <;> ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg two_pos.le]

private lemma hasGradientAt_witnessCon0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (witnessCon 0)
      ((1 / Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2)) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hs_pos := one_add_norm_sq_pos x
  have h1 := hasFDerivAt_of_hasGradientAt (hasGradientAt_coord_sub_sq (0 : Fin 2) 0 x)
  have h2 := hasFDerivAt_of_hasGradientAt (hasGradientAt_coord_sub_sq (1 : Fin 2) 0 x)
  simp only [sub_zero] at h1 h2
  have hinner_add : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + z 0 ^ 2 + z 1 ^ 2)
      (innerSL ℝ ((2 : ℝ) • x)) x := by
    have hsum := ((hasFDerivAt_const (1 : ℝ) x).fun_add h1).fun_add h2
    refine hsum.congr_fderiv ?_
    ext v
    simp only [zero_add, add_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.single_apply, ↓reduceIte, one_ne_zero, zero_ne_one, mul_one, mul_zero]
    ring
  have hsqrt := (Real.hasDerivAt_sqrt hs_pos.ne').comp_hasFDerivAt x hinner_add
  have hsub := hsqrt.sub_const (Real.sqrt 2)
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      ((1 / Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2)) • x) =
      innerSL ℝ ((1 / Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2)) • x) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  have hfun : witnessCon 0 =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 + z 0 ^ 2 + z 1 ^ 2) - Real.sqrt 2 := rfl
  rw [hfun]
  refine hsub.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  have hs_ne : Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  field_simp [hs_ne]

private lemma hasGradientAt_witnessCon1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (witnessCon 1) (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      innerSL ℝ (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq, map_neg]
  have hfun : witnessCon 1 = fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0 - 2 := rfl
  rw [hfun]
  exact (hasFDerivAt_coord (0 : Fin 2) x).fun_neg.sub_const 2

private lemma witness_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Global gradient norm bound `‖∇ (witnessCon i) z‖ ≤ 1` for both constraints. -/
theorem norm_grad_witnessCon_le (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ (witnessCon i) z‖ ≤ 1 := by
  match i with
  | 0 =>
    rw [(hasGradientAt_witnessCon0 z).gradient, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hs_pos : 0 < Real.sqrt (1 + z 0 ^ 2 + z 1 ^ 2) :=
      Real.sqrt_pos.mpr (one_add_norm_sq_pos z)
    rw [one_div, inv_mul_eq_div, div_le_one hs_pos]
    have hsq : ‖z‖ ^ 2 ≤ Real.sqrt (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 := by
      rw [witness_norm_sq_eq, Real.sq_sqrt (one_add_norm_sq_pos z).le]
      linarith
    exact (sq_le_sq₀ (norm_nonneg z) hs_pos.le).mp hsq
  | 1 =>
    rw [(hasGradientAt_witnessCon1 z).gradient, norm_neg, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp

/-- Global `2`-Lipschitz gradient property for both constraints `witnessCon i`. -/
theorem hasLipschitzGrad_witnessCon (i : Fin 2) :
    TauCeti.HasLipschitzGrad 2 (witnessCon i) (∇ (witnessCon i)) := by
  match i with
  | 0 =>
    refine ⟨two_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [(hasGradientAt_witnessCon0 x).gradient]
      exact hasFDerivAt_of_hasGradientAt (hasGradientAt_witnessCon0 x)
    · rw [(hasGradientAt_witnessCon0 x).gradient, (hasGradientAt_witnessCon0 y).gradient]
      set sx := Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2)
      set sy := Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2)
      have hsx_ge : 1 ≤ sx := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      have hsy_ge : 1 ≤ sy := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 0), sq_nonneg (y 1)])
      have hsx_pos : 0 < sx := zero_lt_one.trans_le hsx_ge
      have hsy_pos : 0 < sy := zero_lt_one.trans_le hsy_ge
      have hy_le_sy : ‖y‖ ≤ sy := by
        have hsq : ‖y‖ ^ 2 ≤ sy ^ 2 := by
          rw [witness_norm_sq_eq, Real.sq_sqrt (one_add_norm_sq_pos y).le]; linarith
        exact (sq_le_sq₀ (norm_nonneg y) hsy_pos.le).mp hsq
      have hx_le_sx : ‖x‖ ≤ sx := by
        have hsq : ‖x‖ ^ 2 ≤ sx ^ 2 := by
          rw [witness_norm_sq_eq, Real.sq_sqrt (one_add_norm_sq_pos x).le]; linarith
        exact (sq_le_sq₀ (norm_nonneg x) hsx_pos.le).mp hsq
      have hs_diff : |sy - sx| ≤ ‖x - y‖ := by
        have hprod : (sy - sx) * (sy + sx) = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
          have hsqx : sx ^ 2 = 1 + ‖x‖ ^ 2 := by
            rw [witness_norm_sq_eq, Real.sq_sqrt (one_add_norm_sq_pos x).le]; ring
          have hsqy : sy ^ 2 = 1 + ‖y‖ ^ 2 := by
            rw [witness_norm_sq_eq, Real.sq_sqrt (one_add_norm_sq_pos y).le]; ring
          nlinarith
        have hsum_pos : 0 < sy + sx := by linarith
        have habs : |sy - sx| * (sy + sx) ≤ ‖x - y‖ * (sy + sx) := by
          have h1 : |(sy - sx) * (sy + sx)| = |sy - sx| * (sy + sx) := by
            rw [abs_mul, abs_of_pos hsum_pos]
          rw [← h1, hprod]
          have hfac : ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) := by ring
          rw [hfac, abs_mul]
          have hnx : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
          have hny : |‖y‖ + ‖x‖| ≤ sy + sx := by
            rw [abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
            linarith
          exact mul_le_mul hnx hny (abs_nonneg _) (norm_nonneg _)
        exact le_of_mul_le_mul_right habs hsum_pos
      have hsplit : (1 / sx) • x - (1 / sy) • y =
          (1 / sx) • (x - y) + ((sy - sx) / (sx * sy)) • y := by
        ext k
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hsx_pos.ne', hsy_pos.ne']
        ring
      rw [hsplit]
      have htri := norm_add_le ((1 / sx) • (x - y)) (((sy - sx) / (sx * sy)) • y)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
        abs_div, abs_of_pos (mul_pos hsx_pos hsy_pos)] at htri
      have ht1 : 1 / sx * ‖x - y‖ ≤ ‖x - y‖ := by
        have hle : 1 / sx ≤ 1 := (div_le_one hsx_pos).mpr hsx_ge
        nlinarith [norm_nonneg (x - y)]
      have ht2 : |sy - sx| / (sx * sy) * ‖y‖ ≤ ‖x - y‖ := by
        have hrew : |sy - sx| / (sx * sy) * ‖y‖ = (|sy - sx| / sx) * (‖y‖ / sy) := by ring
        rw [hrew]
        have ha : |sy - sx| / sx ≤ ‖x - y‖ := by
          rw [div_le_iff₀ hsx_pos]
          nlinarith [abs_nonneg (sy - sx)]
        have hb : ‖y‖ / sy ≤ 1 := (div_le_one hsy_pos).mpr hy_le_sy
        nlinarith [div_nonneg (abs_nonneg (sy - sx)) hsx_pos.le,
          div_nonneg (norm_nonneg y) hsy_pos.le]
      linarith
  | 1 =>
    refine ⟨two_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [(hasGradientAt_witnessCon1 x).gradient]
      exact hasFDerivAt_of_hasGradientAt (hasGradientAt_witnessCon1 x)
    · rw [(hasGradientAt_witnessCon1 x).gradient, (hasGradientAt_witnessCon1 y).gradient, sub_self,
        norm_zero]
      positivity

/-- Global convexity of both constraints `witnessCon i`. -/
theorem convexOn_witnessCon (i : Fin 2) :
    ConvexOn ℝ univ (witnessCon i) := by
  match i with
  | 0 =>
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [witnessCon, smul_eq_mul]
    set sx := Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2)
    set sy := Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2)
    set sz := Real.sqrt (1 + (a • x + b • y) 0 ^ 2 + (a • x + b • y) 1 ^ 2)
    have hsqx : sx ^ 2 = 1 + x 0 ^ 2 + x 1 ^ 2 :=
      Real.sq_sqrt (one_add_norm_sq_pos x).le
    have hsqy : sy ^ 2 = 1 + y 0 ^ 2 + y 1 ^ 2 :=
      Real.sq_sqrt (one_add_norm_sq_pos y).le
    have hsqz : sz ^ 2 = 1 + (a • x + b • y) 0 ^ 2 + (a • x + b • y) 1 ^ 2 :=
      Real.sq_sqrt (one_add_norm_sq_pos (a • x + b • y)).le
    have hcs : (1 + x 0 * y 0 + x 1 * y 1) ^ 2 ≤ sx ^ 2 * sy ^ 2 := by
      rw [hsqx, hsqy]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
        sq_nonneg (x 0 * y 1 - x 1 * y 0)]
    have hcs_lin : 1 + x 0 * y 0 + x 1 * y 1 ≤ sx * sy := by
      have hsq : (1 + x 0 * y 0 + x 1 * y 1) ^ 2 ≤ (sx * sy) ^ 2 := by
        rw [mul_pow]; exact hcs
      rcases le_total (1 + x 0 * y 0 + x 1 * y 1) 0 with hneg | hpos
      · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · exact (sq_le_sq₀ hpos (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq
    have hsq_le : sz ^ 2 ≤ (a * sx + b * sy) ^ 2 := by
      rw [hsqz, add_sq, mul_pow, mul_pow, hsqx, hsqy]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hab2 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
      nlinarith [mul_nonneg ha hb]
    have hsz_le : sz ≤ a * sx + b * sy :=
      (sq_le_sq₀ (Real.sqrt_nonneg _)
        (add_nonneg (mul_nonneg ha (Real.sqrt_nonneg _))
          (mul_nonneg hb (Real.sqrt_nonneg _)))).mp hsq_le
    have hrt2 : (a + b) * Real.sqrt 2 = Real.sqrt 2 := by rw [hab, one_mul]
    linarith
  | 1 =>
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [witnessCon, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have h2 : (a + b) * 2 = 2 := by rw [hab, one_mul]
    linarith

/-- KKT optimality of `(witnessXStar, witnessLamStar)` for `(witnessObj, witnessCon)`. -/
theorem isKKT_witness :
    IsKKT witnessObj witnessCon witnessXStar witnessLamStar := by
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hg0 : witnessCon 0 witnessXStar = 0 := by
    have harg : 1 + witnessXStar 0 ^ 2 + witnessXStar 1 ^ 2 = 2 := by
      simp only [witnessXStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hrt2_pos.ne']
      linarith
    simp only [witnessCon, harg, sub_self]
  have hg1 : witnessCon 1 witnessXStar < 0 := by
    simp only [witnessCon, witnessXStar, Matrix.cons_val_zero]
    have hpos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one hrt2_pos
    linarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hg0.le
    · exact hg1.le
  · fin_cases i
    · simp only [witnessLamStar, WithLp.ofLp_toLp, Fin.zero_eta, Matrix.cons_val_zero]
      nlinarith
    · simp [witnessLamStar]
  · fin_cases i
    · simp [hg0]
    · simp [witnessLamStar]
  · rw [(hasGradientAt_witnessObj witnessXStar).gradient, Fin.sum_univ_two,
      (hasGradientAt_witnessCon0 witnessXStar).gradient,
      (hasGradientAt_witnessCon1 witnessXStar).gradient]
    have harg : 1 + witnessXStar 0 ^ 2 + witnessXStar 1 ^ 2 = 2 := by
      simp only [witnessXStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hrt2_pos.ne']
      linarith
    ext k
    fin_cases k
    · simp [witnessXStar, witnessLamStar]
      field_simp [hrt2_pos.ne']
      nlinarith
    · simp [witnessXStar, witnessLamStar]
      field_simp [hrt2_pos.ne']
      nlinarith

/-- Active-set LICQ holds at `witnessXStar` with `activeSet witnessCon witnessXStar = {0}` and
nonempty inactive set `{1}`. -/
theorem hasActiveLICQ_witness :
    HasActiveLICQ witnessCon witnessXStar := by
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hg1 : witnessCon 1 witnessXStar ≠ 0 := by
    simp only [witnessCon, witnessXStar, Matrix.cons_val_zero, ne_eq]
    have hpos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one hrt2_pos
    linarith
  rw [hasActiveLICQ_iff, Fintype.linearIndependent_iff]
  intro c hc i
  have hi0 : i.1 = 0 := by
    have hprop := i.2
    match hi : i.1 with
    | 0 => rfl
    | 1 => rw [hi] at hprop; exact absurd hprop hg1
  have hsum : ∑ j : {j : Fin 2 // witnessCon j witnessXStar = 0},
      c j • ∇ (witnessCon j.1) witnessXStar =
      c i • ∇ (witnessCon 0) witnessXStar := by
    rw [Finset.sum_eq_single i]
    · rw [hi0]
    · intro j _ hji
      exfalso; apply hji; ext
      have hjprop := j.2
      match hj : j.1 with
      | 0 => rw [hi0]
      | 1 => rw [hj] at hjprop; exact absurd hjprop hg1
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, (hasGradientAt_witnessCon0 witnessXStar).gradient] at hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply,
    mul_eq_zero] at h0
  rcases h0 with hc0 | hrt0 | hx0
  · exact hc0
  · have hpos : 0 < 1 / Real.sqrt (1 + witnessXStar 0 ^ 2 + witnessXStar 1 ^ 2) := by positivity
    exact absurd hrt0 hpos.ne'
  · simp [witnessXStar, hrt2_pos.ne'] at hx0

/-- Active set at `witnessXStar` is nonempty (`0 ∈ activeSet witnessCon witnessXStar`). -/
theorem activeSet_witness_nonempty : (activeSet witnessCon witnessXStar).Nonempty := by
  refine ⟨0, ?_⟩
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have harg : 1 + witnessXStar 0 ^ 2 + witnessXStar 1 ^ 2 = 2 := by
    simp only [witnessXStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hrt2_pos.ne']
    linarith
  simp [activeSet_def, witnessCon, harg]

/-- Inactive set at `witnessXStar` is also nonempty (`1 ∉ activeSet witnessCon witnessXStar`). -/
theorem inactive_witness_mem : (1 : Fin 2) ∉ activeSet witnessCon witnessXStar := by
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  simp only [mem_activeSet_iff, witnessCon, witnessXStar, Matrix.cons_val_zero]
  have hpos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one hrt2_pos
  linarith

/-- **Joint intended-domain instantiation of Theorem 1 (`augPdgSeq_linear_convergence`)**:
for any `ρ > 0` and any nonnegative dual initialization `(x₀, λ₀)`, there exist valid Lyapunov and
stepsize parameters `(δ, α, γ)` (`0 < γ < 1`) such that `augPdgSeq` on `(witnessObj, witnessCon)`
converges linearly to `(witnessXStar, witnessLamStar)`. -/
theorem witness_augPdgSeq_linear_convergence {ρ : ℝ} (hρ : 0 < ρ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {lam₀ : EuclideanSpace ℝ (Fin 2)}
    (hlam₀ : ∀ i : Fin 2, 0 ≤ lam₀ i) :
    ∃ δ α γ : ℝ, 0 < δ ∧ 0 < α ∧ 0 < γ ∧ γ < 1 ∧
      ∀ k : ℕ,
        ‖(augPdgSeq witnessObj witnessCon ρ α x₀ lam₀ k).1 - witnessXStar‖ ^ 2 +
          ‖(augPdgSeq witnessObj witnessCon ρ α x₀ lam₀ k).2 - witnessLamStar‖ ^ 2 ≤
        condQDelta (jacobianMat witnessCon witnessXStar) δ * (1 - γ) ^ k *
          (‖x₀ - witnessXStar‖ ^ 2 + ‖lam₀ - witnessLamStar‖ ^ 2) := by
  set LgVec : Fin 2 → ℝ := ![2, 2]
  set BgVec : Fin 2 → ℝ := ![1, 1]
  have hgLip : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (LgVec i) (witnessCon i)
      (∇ (witnessCon i)) := fun i ↦ by
    fin_cases i <;> exact hasLipschitzGrad_witnessCon _
  have hgBound : ∀ i : Fin 2, ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖∇ (witnessCon i) z‖ ≤ BgVec i := fun i z ↦ by
    fin_cases i <;> exact norm_grad_witnessCon_le _ z
  have hκ_pos : 0 < kappaParam witnessCon witnessXStar :=
    kappaParam_pos activeSet_witness_nonempty hasActiveLICQ_witness
  have hκBg : kappaParam witnessCon witnessXStar ≤ bgParam BgVec ^ 2 :=
    kappaParam_le_bgParam_sq activeSet_witness_nonempty (fun i ↦ hgBound i witnessXStar)
  have hBg_pos : 0 < bgParam BgVec := by
    have h : 0 < bgParam BgVec ^ 2 := lt_of_lt_of_le hκ_pos hκBg
    exact lt_of_le_of_ne (bgParam_nonneg BgVec) fun h0 ↦ by rw [← h0] at h; norm_num at h
  have hJ : ‖jacobianMat witnessCon witnessXStar‖ ≤ bgParam BgVec :=
    l2_opNorm_jacobianMat_le fun i ↦ hgBound i witnessXStar
  set d₀ : ℝ := Real.sqrt (‖x₀ - witnessXStar‖ ^ 2 + ‖lam₀ - witnessLamStar‖ ^ 2)
  by_cases hd₀_zero : d₀ = 0
  · obtain ⟨δ, α, γ, hδ, hα, hγ_pos, hγ_lt, _⟩ :=
      exists_validDelta_validAlpha (l := 2) isKKT_witness.1
        (jacobianMat witnessCon witnessXStar) hJ
        hρ two_pos hBg_pos (lgParam_nonneg LgVec) hκ_pos hκBg
        (norm_nonneg witnessLamStar) one_pos
    have hsq0 : ‖x₀ - witnessXStar‖ ^ 2 + ‖lam₀ - witnessLamStar‖ ^ 2 = 0 :=
      (Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hd₀_zero
    have hx_nn : 0 ≤ ‖x₀ - witnessXStar‖ ^ 2 := sq_nonneg _
    have hlam_nn : 0 ≤ ‖lam₀ - witnessLamStar‖ ^ 2 := sq_nonneg _
    have hx0 : x₀ = witnessXStar :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    have hlam0 : lam₀ = witnessLamStar :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    have hfix : augPdgStep witnessObj witnessCon ρ α (witnessXStar, witnessLamStar) =
        (witnessXStar, witnessLamStar) :=
      (isFixedPoint_augPdgStep_iff_isKKT witnessObj witnessCon hρ hα.1
        witnessXStar witnessLamStar).mpr isKKT_witness
    have hseq : ∀ k : ℕ, augPdgSeq witnessObj witnessCon ρ α x₀ lam₀ k =
        (witnessXStar, witnessLamStar) := by
      intro k
      induction k with
      | zero => simp [hx0, hlam0]
      | succ k ih => rw [augPdgSeq_succ, ih, hfix]
    refine ⟨δ, α, γ, hδ.1, hα.1, hγ_pos, hγ_lt, fun k ↦ ?_⟩
    rw [hseq k]
    simp [hx0, hlam0]
  · have hd₀_pos : 0 < d₀ :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd₀_zero)
    obtain ⟨δ, α, γ, hδ, hα, hγ_pos, hγ_lt, hγ_le⟩ :=
      exists_validDelta_validAlpha (l := 2) isKKT_witness.1
        (jacobianMat witnessCon witnessXStar) hJ
        hρ two_pos hBg_pos (lgParam_nonneg LgVec) hκ_pos hκBg
        (norm_nonneg witnessLamStar) hd₀_pos
    refine ⟨δ, α, γ, hδ.1, hα.1, hγ_pos, hγ_lt, fun k ↦ ?_⟩
    have hconv := augPdgSeq_linear_convergence (f := witnessObj) (g := witnessCon)
      (LgVec := LgVec) (BgVec := BgVec) hρ hasLipschitzGrad_witnessObj
      hasQuadraticGradGrowth_witness convexOn_witnessCon hgLip hgBound
      isKKT_witness activeSet_witness_nonempty hasActiveLICQ_witness hlam₀
      hδ hα hγ_pos hγ_le k
    have hd₀_sq : (Real.sqrt (‖x₀ - witnessXStar‖ ^ 2 + ‖lam₀ - witnessLamStar‖ ^ 2)) ^ 2 =
        ‖x₀ - witnessXStar‖ ^ 2 + ‖lam₀ - witnessLamStar‖ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rwa [hd₀_sq] at hconv

/-- **Joint intended-domain instantiation of Definition 1 semi-global linear stability**:
for any `ρ > 0` and radius `h > 0`, `augPdgMap witnessObj witnessCon ρ α` is semi-globally
linearly stable at `(witnessXStar, witnessLamStar)` over nonnegative dual initializations. -/
theorem witness_augPdgMap_semiGlobal_radius {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) :
    ∃ α > 0, ∃ c > 0, ∃ γRate ∈ Set.Ioo (0 : ℝ) 1,
      augPdgMap witnessObj witnessCon ρ α (WithLp.toLp 2 (witnessXStar, witnessLamStar)) =
        WithLp.toLp 2 (witnessXStar, witnessLamStar) ∧
      ∀ z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        (∀ i : Fin 2, 0 ≤ (WithLp.ofLp z₀).2 i) →
        ‖z₀ - WithLp.toLp 2 (witnessXStar, witnessLamStar)‖ ≤ h →
        ∀ t : ℕ,
          ‖(augPdgMap witnessObj witnessCon ρ α)^[t] z₀ -
              WithLp.toLp 2 (witnessXStar, witnessLamStar)‖ ≤
            c * γRate ^ t * ‖z₀ - WithLp.toLp 2 (witnessXStar, witnessLamStar)‖ := by
  set LgVec : Fin 2 → ℝ := ![2, 2]
  set BgVec : Fin 2 → ℝ := ![1, 1]
  have hgLip : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (LgVec i) (witnessCon i)
      (∇ (witnessCon i)) := fun i ↦ by
    fin_cases i <;> exact hasLipschitzGrad_witnessCon _
  have hgBound : ∀ i : Fin 2, ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖∇ (witnessCon i) z‖ ≤ BgVec i := fun i z ↦ by
    fin_cases i <;> exact norm_grad_witnessCon_le _ z
  exact augPdgMap_semiGlobal_radius hρ hasLipschitzGrad_witnessObj
    hasQuadraticGradGrowth_witness convexOn_witnessCon hgLip hgBound
    isKKT_witness activeSet_witness_nonempty hasActiveLICQ_witness hh

end NonlinearWitness

end Papers.arxiv_2011_08569

end
