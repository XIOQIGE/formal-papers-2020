module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Meng and Xiuxian Li, "Aug-PDG: Linear Convergence of Convex Optimization with Inequality
Constraints", arXiv:2011.08569 (v1), https://arxiv.org/abs/2011.08569. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inequality-Constrained Augmented Lagrangian and Calculus Rules

Foundational objects, Karush–Kuhn–Tucker conditions, augmented Lagrangian calculus, convexity/
concavity properties, and the piecewise-linear mean-value lemma for the discrete-time augmented
primal-dual gradient method (`Aug-PDG`) on finite-dimensional Euclidean spaces:

1. **Constrained optimization problem & KKT conditions**:
   `Papers.arxiv_2011_08569.toNonlinearProgram`, `Papers.arxiv_2011_08569.IsFeasible`,
   `Papers.arxiv_2011_08569.activeSet`, `Papers.arxiv_2011_08569.IsKKT`, and the equivalence
   with `Optimization.NonlinearProgram.IsKKTPoint`.
2. **Augmented Lagrangian (`U_ρ` and `L`)**: `Papers.arxiv_2011_08569.augPenalty` and
   `Papers.arxiv_2011_08569.augLagrangian`, primal convexity for convex constraints, dual
   concavity, and exact primal/dual gradient formulas (`hasGradientAt_augPenalty_primal`,
   `hasGradientAt_augPenalty_dual`, `hasGradientAt_augLagrangian_primal`,
   `hasGradientAt_augLagrangian_dual`).
3. **Positive-part mean-value slope**: `Papers.arxiv_2011_08569.posPartSlope` and
   `Papers.arxiv_2011_08569.exists_posPart_sub_eq_mul`.

## Main declarations

- `Papers.arxiv_2011_08569.toNonlinearProgram`, `Papers.arxiv_2011_08569.IsFeasible`,
  `Papers.arxiv_2011_08569.activeSet`, `Papers.arxiv_2011_08569.IsKKT`,
  `Papers.arxiv_2011_08569.isKKTPoint_toNonlinearProgram_iff`.
- `Papers.arxiv_2011_08569.augPenalty`, `Papers.arxiv_2011_08569.augLagrangian`,
  `Papers.arxiv_2011_08569.convexOn_augPenalty_primal`,
  `Papers.arxiv_2011_08569.concaveOn_augPenalty_dual`,
  `Papers.arxiv_2011_08569.hasGradientAt_augPenalty_primal`,
  `Papers.arxiv_2011_08569.gradient_augPenalty_primal`,
  `Papers.arxiv_2011_08569.hasGradientAt_augPenalty_dual`,
  `Papers.arxiv_2011_08569.gradient_augPenalty_dual`,
  `Papers.arxiv_2011_08569.gradient_augPenalty_dual_apply`,
  `Papers.arxiv_2011_08569.hasGradientAt_augLagrangian_primal`,
  `Papers.arxiv_2011_08569.gradient_augLagrangian_primal`,
  `Papers.arxiv_2011_08569.hasGradientAt_augLagrangian_dual`,
  `Papers.arxiv_2011_08569.gradient_augLagrangian_dual`,
  `Papers.arxiv_2011_08569.augPenalty_sub_le_inner_primal`,
  `Papers.arxiv_2011_08569.inner_dual_le_augPenalty_sub`.
- `Papers.arxiv_2011_08569.posPartSlope`, `Papers.arxiv_2011_08569.posPartSlope_mem_Icc`,
  `Papers.arxiv_2011_08569.posPart_sub_eq_posPartSlope_mul`,
  `Papers.arxiv_2011_08569.exists_posPart_sub_eq_mul`.

## Source correspondence

Anchored to `Linear_Convergence_Nonlinear_Constriants.tex` (`arXiv:2011.08569v1`):

- Problem (1) & Section 2 equations (3)–(6): `toNonlinearProgram`, `IsFeasible`, `activeSet`,
  `IsKKT`, `augPenalty`, `augLagrangian`, `convexOn_augPenalty_primal`,
  `concaveOn_augPenalty_dual`, `hasGradientAt_augPenalty_primal`, `hasGradientAt_augPenalty_dual`.
- Proof inequalities (30) & (34): `augPenalty_sub_le_inner_primal`,
  `inner_dual_le_augPenalty_sub`.
- Section 3.2, Lemma 3: `posPartSlope`, `posPartSlope_mem_Icc`,
  `posPart_sub_eq_posPartSlope_mul`, `exists_posPart_sub_eq_mul`.

## Formalization notes

See `README.md` (`## Formalization Notes`). None in the declarations of this module (informal
prose in Section 2 line 297 writes $n$ instead of $m$ for the dimension of $e_i$; `e_i` is
properly formalized in $\mathbb{R}^m$ matching equation (6)).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2011_08569

/-! ### 1. Inequality-Constrained Problem Setup and KKT Conditions -/

section ProblemSetup

variable {n m : ℕ}

/-- Bridge from an inequality-constrained problem `min {f(x) | ∀ i, g_i(x) ≤ 0}` on
`EuclideanSpace ℝ (Fin n)` to `Optimization.NonlinearProgram` with `ineqCon i x = -g i x`. -/
def toNonlinearProgram (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) Empty (Fin m) :=
  ⟨f, isEmptyElim, fun i x ↦ -g i x⟩

/-- Definitional unfolding of `Papers.arxiv_2011_08569.toNonlinearProgram`. -/
theorem toNonlinearProgram_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    toNonlinearProgram f g = ⟨f, isEmptyElim, fun i x ↦ -g i x⟩ := rfl

@[simp, grind =] theorem toNonlinearProgram_obj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    (toNonlinearProgram f g).obj = f := rfl

@[simp, grind =] theorem toNonlinearProgram_ineqCon (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    (toNonlinearProgram f g).ineqCon i x = -g i x := rfl

/-- Primal feasibility predicate `∀ i, g i x ≤ 0`. -/
def IsFeasible (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin m, g i x ≤ 0

/-- Definitional unfolding of `Papers.arxiv_2011_08569.IsFeasible`. -/
theorem isFeasible_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsFeasible g x = ∀ i : Fin m, g i x ≤ 0 := rfl

@[simp, grind =] theorem isFeasible_iff (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsFeasible g x ↔ ∀ i : Fin m, g i x ≤ 0 := Iff.rfl

/-- Feasibility equivalence with `Optimization.NonlinearProgram.IsFeasible`. -/
theorem isFeasible_toNonlinearProgram_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (toNonlinearProgram f g).IsFeasible x ↔ IsFeasible g x := by
  simp [Optimization.NonlinearProgram.isFeasible_iff, isFeasible_iff]

/-- The set of active constraint indices `{i | g i x = 0}` at `x`. -/
def activeSet (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (Fin m) :=
  {i : Fin m | g i x = 0}

/-- Definitional unfolding of `Papers.arxiv_2011_08569.activeSet`. -/
theorem activeSet_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeSet g x = {i : Fin m | g i x = 0} := rfl

@[simp, grind =] theorem mem_activeSet_iff (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    i ∈ activeSet g x ↔ g i x = 0 := Iff.rfl

/-- Active set agreement with `Optimization.NonlinearProgram.activeSet`. -/
theorem activeSet_toNonlinearProgram_eq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (toNonlinearProgram f g).activeSet x = activeSet g x := by
  ext i
  simp [Optimization.NonlinearProgram.mem_activeSet_iff, mem_activeSet_iff]

/-- Karush–Kuhn–Tucker optimality condition for `(f, g)` at primal-dual pair `(x, lam)`:
`g i x ≤ 0`, `0 ≤ lam i`, `lam i * g i x = 0`, and `∇ f x + ∑ i, lam i • ∇ (g i) x = 0`. -/
def IsKKT (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsFeasible g x ∧ (∀ i : Fin m, 0 ≤ lam i) ∧ (∀ i : Fin m, lam i * g i x = 0) ∧
    ∇ f x + ∑ i : Fin m, lam i • ∇ (g i) x = 0

/-- Definitional unfolding of `Papers.arxiv_2011_08569.IsKKT`. -/
theorem isKKT_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    IsKKT f g x lam = (IsFeasible g x ∧ (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, lam i * g i x = 0) ∧ ∇ f x + ∑ i : Fin m, lam i • ∇ (g i) x = 0) :=
  rfl

@[simp, grind =] theorem isKKT_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    IsKKT f g x lam ↔ IsFeasible g x ∧ (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, lam i * g i x = 0) ∧ ∇ f x + ∑ i : Fin m, lam i • ∇ (g i) x = 0 :=
  Iff.rfl

private lemma gradient_neg_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (x : E) : ∇ (fun y ↦ -h y) x = -∇ h x := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (-h) x) =
    -((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x))
  rw [fderiv_neg, map_neg]

/-- Equivalence between `Optimization.NonlinearProgram.IsKKTPoint` on `toNonlinearProgram f g`
and `Papers.arxiv_2011_08569.IsKKT`. -/
theorem isKKTPoint_toNonlinearProgram_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    (toNonlinearProgram f g).IsKKTPoint x isEmptyElim lam.ofLp ↔ IsKKT f g x lam := by
  rw [(toNonlinearProgram f g).isKKTPoint_iff_gradient x isEmptyElim lam.ofLp,
    isFeasible_toNonlinearProgram_iff, isKKT_iff]
  simp only [toNonlinearProgram_obj, toNonlinearProgram_ineqCon, Fintype.sum_empty, sub_zero,
    mul_neg, neg_eq_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hstat : ∇ f x - ∑ j : Fin m, lam.ofLp j • ∇ ((toNonlinearProgram f g).ineqCon j) x =
      ∇ f x + ∑ j : Fin m, lam j • ∇ (g j) x := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (toNonlinearProgram f g).ineqCon j = fun y ↦ -g j y := rfl
    change -(lam j • ∇ ((toNonlinearProgram f g).ineqCon j) x) = lam j • ∇ (g j) x
    rw [hfun, gradient_neg_apply, smul_neg, neg_neg]
  rw [hstat]

end ProblemSetup

/-! ### 2. Augmented Penalty and Augmented Lagrangian -/

section AugmentedLagrangianDefs

variable {n m : ℕ}

/-- Inequality augmented Lagrangian penalty term
`U_ρ(x, λ) = ∑ i, (max (ρ * g_i(x) + λ_i) 0 ^ 2 - λ_i ^ 2) / (2 * ρ)`. -/
def augPenalty (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, (max (ρ * g i x + lam i) 0 ^ 2 - lam i ^ 2) / (2 * ρ)

/-- Definitional unfolding of `Papers.arxiv_2011_08569.augPenalty`. -/
theorem augPenalty_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    augPenalty g ρ x lam =
      ∑ i : Fin m, (max (ρ * g i x + lam i) 0 ^ 2 - lam i ^ 2) / (2 * ρ) := rfl

@[simp, grind =] theorem augPenalty_apply (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    augPenalty g ρ x lam =
      ∑ i : Fin m, (max (ρ * g i x + lam i) 0 ^ 2 - lam i ^ 2) / (2 * ρ) := rfl

/-- Augmented Lagrangian `L(x, λ) = f(x) + U_ρ(x, λ)` associated with `min {f(x) | g(x) ≤ 0}`. -/
def augLagrangian (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f x + augPenalty g ρ x lam

/-- Definitional unfolding of `Papers.arxiv_2011_08569.augLagrangian`. -/
theorem augLagrangian_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    augLagrangian f g ρ x lam = f x + augPenalty g ρ x lam := rfl

@[simp, grind =] theorem augLagrangian_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    augLagrangian f g ρ x lam = f x + augPenalty g ρ x lam := rfl

end AugmentedLagrangianDefs

/-! ### 3. Primal Convexity and Dual Concavity of `augPenalty` -/

section ConvexityConcavity

variable {n m : ℕ}

private lemma posPart_sq_combo_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    max (a * u + b * v) 0 ^ 2 ≤ a * max u 0 ^ 2 + b * max v 0 ^ 2 := by
  set p := max u 0
  set q := max v 0
  have hp : 0 ≤ p := le_max_right u 0
  have hq : 0 ≤ q := le_max_right v 0
  have hlin : a * u + b * v ≤ a * p + b * q :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left u 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left v 0) hb)
  have hmax : max (a * u + b * v) 0 ≤ a * p + b * q :=
    max_le hlin (add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq))
  have hsq : max (a * u + b * v) 0 ^ 2 ≤ (a * p + b * q) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax 2
  have hident : a * p ^ 2 + b * q ^ 2 - (a * p + b * q) ^ 2 = a * b * (p - q) ^ 2 := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    ring
  have hdiff : 0 ≤ a * b * (p - q) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma dual_term_eq_sub_neg_posPart (c t : ℝ) :
    max (c + t) 0 ^ 2 - t ^ 2 = c ^ 2 + 2 * c * t - max (-(c + t)) 0 ^ 2 := by
  rcases le_total 0 (c + t) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

/-- For `0 < ρ` and convex constraints `g_i`, `x ↦ augPenalty g ρ x lam` is globally convex. -/
theorem convexOn_augPenalty_primal {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : ∀ i : Fin m, ConvexOn ℝ univ (g i)) (lam : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ univ (fun x ↦ augPenalty g ρ x lam) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [augPenalty_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hgconv := (hg i).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hgconv
  have harg : ρ * g i (a • x + b • y) + lam i ≤
      a * (ρ * g i x + lam i) + b * (ρ * g i y + lam i) := by
    have hmul := mul_le_mul_of_nonneg_left hgconv hρ.le
    have hlam : (a + b) * lam i = lam i := by rw [hab, one_mul]
    linarith
  have hmax : max (ρ * g i (a • x + b • y) + lam i) 0 ≤
      max (a * (ρ * g i x + lam i) + b * (ρ * g i y + lam i)) 0 :=
    max_le_max_right 0 harg
  have hsq : max (ρ * g i (a • x + b • y) + lam i) 0 ^ 2 ≤
      a * max (ρ * g i x + lam i) 0 ^ 2 + b * max (ρ * g i y + lam i) 0 ^ 2 :=
    (pow_le_pow_left₀ (le_max_right _ _) hmax 2).trans (posPart_sq_combo_le ha hb hab)
  have h2ρ : 0 < 2 * ρ := by positivity
  have hnum : max (ρ * g i (a • x + b • y) + lam i) 0 ^ 2 - lam i ^ 2 ≤
      a * (max (ρ * g i x + lam i) 0 ^ 2 - lam i ^ 2) +
        b * (max (ρ * g i y + lam i) 0 ^ 2 - lam i ^ 2) := by
    have hlam2 : (a + b) * lam i ^ 2 = lam i ^ 2 := by rw [hab, one_mul]
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum h2ρ.le
  simpa only [add_div, mul_div_assoc] using hdiv

/-- For `0 < ρ`, `lam ↦ augPenalty g ρ x lam` is globally concave. -/
theorem concaveOn_augPenalty_dual (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ univ (fun lam : EuclideanSpace ℝ (Fin m) ↦ augPenalty g ρ x lam) := by
  refine ⟨convex_univ, fun l₁ _ l₂ _ a b ha hb hab ↦ ?_⟩
  simp only [augPenalty_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h2ρ : 0 < 2 * ρ := by positivity
  set c := ρ * g i x
  have hc_comb : (a • l₁ + b • l₂) i = a * l₁ i + b * l₂ i := by simp
  rw [hc_comb, dual_term_eq_sub_neg_posPart c (a * l₁ i + b * l₂ i),
    dual_term_eq_sub_neg_posPart c (l₁ i), dual_term_eq_sub_neg_posPart c (l₂ i)]
  have hneg : -(c + (a * l₁ i + b * l₂ i)) = a * (-(c + l₁ i)) + b * (-(c + l₂ i)) := by
    have hcab : (a + b) * c = c := by rw [hab, one_mul]
    linarith
  have hconv := posPart_sq_combo_le (u := -(c + l₁ i)) (v := -(c + l₂ i)) ha hb hab
  rw [← hneg] at hconv
  have hnum : a * (c ^ 2 + 2 * c * l₁ i - max (-(c + l₁ i)) 0 ^ 2) +
      b * (c ^ 2 + 2 * c * l₂ i - max (-(c + l₂ i)) 0 ^ 2) ≤
      c ^ 2 + 2 * c * (a * l₁ i + b * l₂ i) - max (-(c + (a * l₁ i + b * l₂ i))) 0 ^ 2 := by
    have hc2 : (a + b) * c ^ 2 = c ^ 2 := by rw [hab, one_mul]
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum h2ρ.le
  simpa only [add_div, mul_div_assoc] using hdiv

end ConvexityConcavity

/-! ### 4. Fréchet Derivatives and Gradients of `augPenalty` and `augLagrangian` -/

section Gradients

variable {n m : ℕ}

private lemma abs_posPart_sq_sub_le (t h : ℝ) :
    |max (t + h) 0 ^ 2 - max t 0 ^ 2 - 2 * max t 0 * h| ≤ h ^ 2 := by
  rcases le_total 0 t with ht | ht <;> rcases le_total 0 (t + h) with hth | hth
  · rw [max_eq_left hth, max_eq_left ht]
    have heq : (t + h) ^ 2 - t ^ 2 - 2 * t * h = h ^ 2 := by ring
    rw [heq, abs_of_nonneg (sq_nonneg h)]
  · rw [max_eq_right hth, max_eq_left ht, zero_pow two_ne_zero]
    have heq : 0 - t ^ 2 - 2 * t * h = h ^ 2 - (t + h) ^ 2 := by ring
    rw [heq, abs_le]
    have h2 : (t + h) ^ 2 ≤ h ^ 2 := by nlinarith
    exact ⟨by linarith [sq_nonneg h, sq_nonneg (t + h)], by linarith [sq_nonneg (t + h)]⟩
  · rw [max_eq_left hth, max_eq_right ht]
    have hsq : (t + h) ^ 2 ≤ h ^ 2 := by nlinarith
    simpa [abs_of_nonneg (sq_nonneg (t + h))] using hsq
  · rw [max_eq_right hth, max_eq_right ht]
    simp [sq_nonneg h]

/-- Derivative of `t ↦ max t 0 ^ 2` at `t` is `2 * max t 0`. -/
private lemma hasDerivAt_posPart_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max s 0 ^ 2) (2 * max t 0) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm h]
  calc |max (t + h) 0 ^ 2 - max t 0 ^ 2 - 2 * max t 0 * h|
      ≤ h ^ 2 := abs_posPart_sq_sub_le t h
    _ = |h| * |h| := by rw [← abs_mul, sq, abs_of_nonneg (mul_self_nonneg h)]
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f' x : E} :
    HasGradientAt f f' x ↔ HasFDerivAt f (innerSL ℝ f') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : InnerProductSpace.toDual ℝ E f' = innerSL ℝ f' :=
    ContinuousLinearMap.ext fun v ↦ rfl
  rw [h]

/-- Primal gradient formula (5) for `U_ρ(·, lam)`:
`∇_x U_ρ(x, lam) = ∑ i, max (ρ * g_i(x) + lam_i) 0 • ∇ g_i(x)`. -/
theorem hasGradientAt_augPenalty_primal {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x) :
    HasGradientAt (fun y ↦ augPenalty g ρ y lam)
      (∑ i : Fin m, max (ρ * g i x + lam i) 0 • ∇ (g i) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hterm : ∀ i : Fin m, HasFDerivAt
      (fun y ↦ (max (ρ * g i y + lam i) 0 ^ 2 - lam i ^ 2) / (2 * ρ))
      (innerSL ℝ (max (ρ * g i x + lam i) 0 • ∇ (g i) x)) x := fun i ↦ by
    have hgi : HasFDerivAt (fun y ↦ ρ * g i y + lam i) (ρ • innerSL ℝ (∇ (g i) x)) x :=
      ((hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg i).hasGradientAt).const_mul ρ).add_const
        (lam i)
    have hcomp := (hasDerivAt_posPart_sq (ρ * g i x + lam i)).comp_hasFDerivAt x hgi
    have hdiv : HasFDerivAt
        (fun y ↦ (2 * ρ)⁻¹ * (max (ρ * g i y + lam i) 0 ^ 2 - lam i ^ 2))
        ((2 * ρ)⁻¹ • ((2 * max (ρ * g i x + lam i) 0) • (ρ • innerSL ℝ (∇ (g i) x)))) x :=
      (hcomp.sub_const (lam i ^ 2)).const_mul (2 * ρ)⁻¹
    have hfun : (fun y ↦ (2 * ρ)⁻¹ * (max (ρ * g i y + lam i) 0 ^ 2 - lam i ^ 2)) =
        fun y ↦ (max (ρ * g i y + lam i) 0 ^ 2 - lam i ^ 2) / (2 * ρ) := by
      ext y; rw [div_eq_inv_mul]
    rw [hfun] at hdiv
    refine hdiv.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    field_simp [hρ.ne']
  have haug : (fun y ↦ augPenalty g ρ y lam) =
      fun y ↦ ∑ i : Fin m, (max (ρ * g i y + lam i) 0 ^ 2 - lam i ^ 2) / (2 * ρ) := rfl
  rw [haug, map_sum]
  exact HasFDerivAt.fun_sum fun i _ ↦ hterm i

/-- Primal `gradient` evaluation for `augPenalty`. -/
theorem gradient_augPenalty_primal {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x) :
    ∇ (fun y ↦ augPenalty g ρ y lam) x =
      ∑ i : Fin m, max (ρ * g i x + lam i) 0 • ∇ (g i) x :=
  (hasGradientAt_augPenalty_primal hρ lam hg).gradient

/-- Dual gradient formula (6) for `U_ρ(x, ·)`:
`∇_λ U_ρ(x, lam) = ∑ i, ((max (ρ * g_i(x) + lam_i) 0 - lam_i) / ρ) • e_i`. -/
theorem hasGradientAt_augPenalty_dual (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun l : EuclideanSpace ℝ (Fin m) ↦ augPenalty g ρ x l)
      (∑ i : Fin m, ((max (ρ * g i x + lam i) 0 - lam i) / ρ) •
        EuclideanSpace.single i (1 : ℝ)) lam := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hcoord : ∀ i : Fin m,
      HasFDerivAt (fun l : EuclideanSpace ℝ (Fin m) ↦ l i)
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) lam := fun i ↦ by
    have hfun : (fun l : EuclideanSpace ℝ (Fin m) ↦ l i) =
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin m) → ℝ) := by
      ext l
      simp [EuclideanSpace.inner_single_left]
    rw [hfun]
    exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
  have hterm : ∀ i : Fin m, HasFDerivAt
      (fun l : EuclideanSpace ℝ (Fin m) ↦ (max (ρ * g i x + l i) 0 ^ 2 - l i ^ 2) / (2 * ρ))
      (innerSL ℝ (((max (ρ * g i x + lam i) 0 - lam i) / ρ) •
        EuclideanSpace.single i (1 : ℝ))) lam := fun i ↦ by
    have hlin : HasFDerivAt (fun l : EuclideanSpace ℝ (Fin m) ↦ ρ * g i x + l i)
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) lam :=
      (hcoord i).const_add (ρ * g i x)
    have hcomp := (hasDerivAt_posPart_sq (ρ * g i x + lam i)).comp_hasFDerivAt lam hlin
    have hsq : HasFDerivAt (fun l : EuclideanSpace ℝ (Fin m) ↦ l i ^ 2)
        ((2 * lam i) • innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) lam := by
      simpa using (hcoord i).pow 2
    have hdiv : HasFDerivAt
        (fun l : EuclideanSpace ℝ (Fin m) ↦ (2 * ρ)⁻¹ * (max (ρ * g i x + l i) 0 ^ 2 - l i ^ 2))
        ((2 * ρ)⁻¹ • ((2 * max (ρ * g i x + lam i) 0) •
            innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) -
          (2 * lam i) • innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))) lam :=
      (hcomp.fun_sub hsq).const_mul (2 * ρ)⁻¹
    have hfun : (fun l : EuclideanSpace ℝ (Fin m) ↦
          (2 * ρ)⁻¹ * (max (ρ * g i x + l i) 0 ^ 2 - l i ^ 2)) =
        fun l : EuclideanSpace ℝ (Fin m) ↦
          (max (ρ * g i x + l i) 0 ^ 2 - l i ^ 2) / (2 * ρ) := by
      ext l; rw [div_eq_inv_mul]
    rw [hfun] at hdiv
    refine hdiv.congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    field_simp [hρ.ne']
  have haug : (fun l : EuclideanSpace ℝ (Fin m) ↦ augPenalty g ρ x l) =
      fun l ↦ ∑ i : Fin m, (max (ρ * g i x + l i) 0 ^ 2 - l i ^ 2) / (2 * ρ) := rfl
  rw [haug, map_sum]
  exact HasFDerivAt.fun_sum fun i _ ↦ hterm i

/-- Dual `gradient` evaluation for `augPenalty`. -/
theorem gradient_augPenalty_dual (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun l : EuclideanSpace ℝ (Fin m) ↦ augPenalty g ρ x l) lam =
      ∑ i : Fin m, ((max (ρ * g i x + lam i) 0 - lam i) / ρ) •
        EuclideanSpace.single i (1 : ℝ) :=
  (hasGradientAt_augPenalty_dual g hρ x lam).gradient

/-- Coordinatewise dual gradient evaluation for `augPenalty`. -/
theorem gradient_augPenalty_dual_apply (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∇ (fun l : EuclideanSpace ℝ (Fin m) ↦ augPenalty g ρ x l) lam) i =
      (max (ρ * g i x + lam i) 0 - lam i) / ρ := by
  rw [gradient_augPenalty_dual g hρ x lam]
  simp [Pi.single_apply]

/-- Primal `HasGradientAt` formula for `augLagrangian`. -/
theorem hasGradientAt_augLagrangian_primal {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x) :
    HasGradientAt (fun y ↦ augLagrangian f g ρ y lam)
      (∇ f x + ∑ i : Fin m, max (ρ * g i x + lam i) 0 • ∇ (g i) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_add]
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp hf.hasGradientAt).fun_add
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_augPenalty_primal hρ lam hg))

/-- Primal `gradient` formula for `augLagrangian`. -/
theorem gradient_augLagrangian_primal {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x) :
    ∇ (fun y ↦ augLagrangian f g ρ y lam) x =
      ∇ f x + ∑ i : Fin m, max (ρ * g i x + lam i) 0 • ∇ (g i) x :=
  (hasGradientAt_augLagrangian_primal hρ lam hf hg).gradient

/-- Dual `HasGradientAt` formula for `augLagrangian`. -/
theorem hasGradientAt_augLagrangian_dual (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun l : EuclideanSpace ℝ (Fin m) ↦ augLagrangian f g ρ x l)
      (∑ i : Fin m, ((max (ρ * g i x + lam i) 0 - lam i) / ρ) •
        EuclideanSpace.single i (1 : ℝ)) lam := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  simpa only [augLagrangian_def, zero_add] using
    (hasFDerivAt_const (f x) lam).fun_add
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_augPenalty_dual g hρ x lam))

/-- Dual `gradient` formula for `augLagrangian`. -/
theorem gradient_augLagrangian_dual (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun l : EuclideanSpace ℝ (Fin m) ↦ augLagrangian f g ρ x l) lam =
      ∑ i : Fin m, ((max (ρ * g i x + lam i) 0 - lam i) / ρ) •
        EuclideanSpace.single i (1 : ℝ) :=
  (hasGradientAt_augLagrangian_dual f g hρ x lam).gradient

/-- Primal convexity supporting-hyperplane inequality (30) for `augPenalty`:
`⟪∇_x U_ρ(x', lam), x - x'⟫_ℝ ≤ U_ρ(x, lam) - U_ρ(x', lam)`. -/
theorem augPenalty_sub_le_inner_primal {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hgConv : ∀ i : Fin m, ConvexOn ℝ univ (g i))
    (hgDiff : ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ (g i) z)
    (lam : EuclideanSpace ℝ (Fin m)) (x x' : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ (fun y ↦ augPenalty g ρ y lam) x', x - x'⟫_ℝ ≤
      augPenalty g ρ x lam - augPenalty g ρ x' lam := by
  have hconv := convexOn_augPenalty_primal hρ hgConv lam
  have hd : HasFDerivAt (fun y ↦ augPenalty g ρ y lam)
      (innerSL ℝ (∇ (fun y ↦ augPenalty g ρ y lam) x')) x' := by
    rw [← hasGradientAt_iff_hasFDerivAt_innerSL,
      gradient_augPenalty_primal hρ lam fun i ↦ hgDiff i x']
    exact hasGradientAt_augPenalty_primal hρ lam fun i ↦ hgDiff i x'
  linarith only [hconv.add_inner_le_of_hasFDerivAt hd x]

/-- Dual concavity supporting-hyperplane inequality (34) for `augPenalty`:
`⟪∇_λ U_ρ(x, lam), lam - lam'⟫_ℝ ≤ U_ρ(x, lam) - U_ρ(x, lam')`. -/
theorem inner_dual_le_augPenalty_sub (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin n)) (lam lam' : EuclideanSpace ℝ (Fin m)) :
    ⟪∇ (fun l ↦ augPenalty g ρ x l) lam, lam - lam'⟫_ℝ ≤
      augPenalty g ρ x lam - augPenalty g ρ x lam' := by
  have hconv : ConvexOn ℝ univ (fun l : EuclideanSpace ℝ (Fin m) ↦ -augPenalty g ρ x l) :=
    (concaveOn_augPenalty_dual g hρ x).neg
  have hd : HasFDerivAt (fun l : EuclideanSpace ℝ (Fin m) ↦ -augPenalty g ρ x l)
      (innerSL ℝ (-∇ (fun l ↦ augPenalty g ρ x l) lam)) lam := by
    have hg : HasFDerivAt (fun l ↦ augPenalty g ρ x l)
        (innerSL ℝ (∇ (fun l ↦ augPenalty g ρ x l) lam)) lam := by
      rw [← hasGradientAt_iff_hasFDerivAt_innerSL, gradient_augPenalty_dual g hρ x lam]
      exact hasGradientAt_augPenalty_dual g hρ x lam
    simpa only [map_neg] using hg.fun_neg
  have hle := hconv.add_inner_le_of_hasFDerivAt
    (g := fun _ ↦ -∇ (fun l ↦ augPenalty g ρ x l) lam) hd lam'
  rw [inner_neg_left, show lam' - lam = -(lam - lam') by abel, inner_neg_right, neg_neg] at hle
  linarith only [hle]

end Gradients

/-! ### 5. Positive-Part Mean-Value Slope (Lemma 3) -/

section PosPartSlope

/-- Explicit mean-value slope `ξ` for `[y]_+ - [y*]_+ = ξ * (y - y*)`:
`(max y 0 - max y* 0) / (y - y*)` if `y ≠ y*`, and `0` if `y = y*`. -/
def posPartSlope (y yStar : ℝ) : ℝ :=
  if y = yStar then 0 else (max y 0 - max yStar 0) / (y - yStar)

/-- Definitional unfolding of `Papers.arxiv_2011_08569.posPartSlope`. -/
theorem posPartSlope_def (y yStar : ℝ) :
    posPartSlope y yStar = if y = yStar then 0 else (max y 0 - max yStar 0) / (y - yStar) :=
  rfl

@[simp, grind =] theorem posPartSlope_self (y : ℝ) : posPartSlope y y = 0 := by
  simp [posPartSlope_def]

/-- `posPartSlope y yStar` always lies in `[0, 1]`. -/
theorem posPartSlope_mem_Icc (y yStar : ℝ) : posPartSlope y yStar ∈ Set.Icc (0 : ℝ) 1 := by
  rw [posPartSlope_def]
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · rcases lt_trichotomy y yStar with hlt | heq | hgt
    · have hden : yStar - y > 0 := sub_pos.mpr hlt
      have hnum0 : 0 ≤ max yStar 0 - max y 0 := sub_nonneg.mpr (max_le_max_right 0 hlt.le)
      have hnum1 : max yStar 0 - max y 0 ≤ yStar - y := by
        rcases le_total y 0 with hy | hy <;> rcases le_total yStar 0 with hys | hys
        · simp [max_eq_right hy, max_eq_right hys]; linarith
        · simp [max_eq_right hy, max_eq_left hys]; linarith
        · simp [max_eq_left hy, max_eq_right hys]; linarith
        · simp [max_eq_left hy, max_eq_left hys]
      have hfrac : (max y 0 - max yStar 0) / (y - yStar) =
          (max yStar 0 - max y 0) / (yStar - y) := by
        rw [← neg_sub (max yStar 0), ← neg_sub yStar y, neg_div_neg_eq]
      rw [hfrac]
      exact ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr hnum1⟩
    · exact absurd heq h
    · have hden : y - yStar > 0 := sub_pos.mpr hgt
      have hnum0 : 0 ≤ max y 0 - max yStar 0 := sub_nonneg.mpr (max_le_max_right 0 hgt.le)
      have hnum1 : max y 0 - max yStar 0 ≤ y - yStar := by
        rcases le_total y 0 with hy | hy <;> rcases le_total yStar 0 with hys | hys
        · simp [max_eq_right hy, max_eq_right hys]; linarith
        · simp [max_eq_right hy, max_eq_left hys]; linarith
        · simp [max_eq_left hy, max_eq_right hys]; linarith
        · simp [max_eq_left hy, max_eq_left hys]
      exact ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr hnum1⟩

/-- Exact secant factorization `[y]_+ - [y*]_+ = posPartSlope y y* * (y - y*)`. -/
theorem posPart_sub_eq_posPartSlope_mul (y yStar : ℝ) :
    max y 0 - max yStar 0 = posPartSlope y yStar * (y - yStar) := by
  rw [posPartSlope_def]
  split_ifs with h
  · simp [h]
  · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr h)).symm

/-- **Lemma 3 (`\label{lem3}`)**: for any `y, y* ∈ ℝ`, there exists `ξ ∈ [0, 1]` such that
`[y]_+ - [y*]_+ = ξ * (y - y*)`. -/
theorem exists_posPart_sub_eq_mul (y yStar : ℝ) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1, max y 0 - max yStar 0 = ξ * (y - yStar) :=
  ⟨posPartSlope y yStar, posPartSlope_mem_Icc y yStar, posPart_sub_eq_posPartSlope_mul y yStar⟩

end PosPartSlope

end Papers.arxiv_2011_08569

end
