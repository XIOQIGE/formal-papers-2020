module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Goyal, "Constructing Segmented
   Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial
   Functions", arXiv:2012.01420 (v1), https://arxiv.org/abs/2012.01420v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01420.PiecewiseQuadratic
public import Papers.arxiv_2012_01420.ConcavityAndAccuracy
public import Papers.arxiv_2012_01420.MultivariableSeparability
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Algorithmic Runtime Models, Non-Polynomial Families, Dyadic Recurrences, and Asymptotics

Formalization of Section 3.1 (Table 1 algorithmic runtime polynomials), Section 3.2 (Table 2
non-polynomial segment families), and Section 4.1–4.2 (dyadic and translation recurrences, global
continuous dyadic piecewise quadratic approximation to $\log_2 x$, uniform $O(1)$ error bound,
$\Theta(\log_2 x)$ asymptotic equivalence, and Table 2 integral accuracy) from Ananth Goyal,
*Constructing Segmented Differentiable Quadratics to Determine Algorithmic Run Times and Model
Non-Polynomial Functions* (`arXiv:2012.01420v1`), under standard Lean axioms.

## Main declarations

- **Dyadic $\log_2 x$ family and global piecewise model**: `dyadicNode`, `dyadicLog2Val`,
  `logb_dyadicNode`, `dyadicLog2SegPoly`, `dyadicLog2SegPoly_eq`, `table2_log2_seg0_eq`,
  `table2_log2_seg1_eq`, `table2_log2_seg2_eq`, `dyadicLog2SegPoly_strictConcaveOn`,
  `dyadicLog2SegPoly_recurrence`, `dyadicLog2SegIdx`, `dyadicLog2Piecewise`,
  `dyadicLog2Piecewise_eqOn_Icc`, `continuous_dyadicLog2Piecewise`,
  `dyadicLog2Piecewise_sub_logb_bounds`, `theorem_dyadicLog2Piecewise_isTheta`,
  `table2_log2_symmetricAccuracy`.
- **Dyadic $(x - 1) / x$, exponential $2^x$, and trigonometric $\cos(\pi x)$ families**:
  `dyadicRationalSegPoly`, `dyadicRationalSegPoly_eq`, `table2_rational_seg0_eq`,
  `table2_rational_seg1_eq`, `table2_rational_seg2_eq`,
  `dyadicRationalSegPoly_strictConcaveOn`, `dyadicRationalSegPoly_recurrence`,
  `table2_rational_symmetricAccuracy`, `exp2LagrangeSegPoly`, `exp2LagrangeSegPoly_eq`,
  `table2_exp2_seg0_eq`, `table2_exp2_seg1_eq`, `table2_exp2_seg2_eq`,
  `exp2LagrangeSegPoly_strictConvexOn`, `exp2LagrangeSegPoly_recurrence`,
  `exp2LagrangeSegPoly_transitions`, `table2_exp2_symmetricAccuracy`, `cosPiNodes`, `cosPiVals`,
  `cosPiApproxPiecewise`, `table2_cosPi_seg0_eq`, `table2_cosPi_seg1_eq`, `table2_cosPi_seg2_eq`,
  `continuous_cosPiApproxPiecewise`.
- **Algorithmic runtime models**: `table1LogSegPoly`, `table1XLogXSegPoly`,
  `table1LinearMSegPoly`, `table1LogLogBSegPoly`, strict concavity/convexity, transition
  continuity at $x = 100$ and $x = 505$, and $\Theta$ invariance corollaries.

## Source correspondence

- `Template.tex` (`arXiv:2012.01420v1`): Section 3.1 Table 1
  (lines 362–393), Section 3.2 Table 2 (lines 408–427), and Section 4.1–4.2 (lines 470–472).

## Formalization Notes

- Table 2 line 409 of `Template.tex` (`arXiv:2012.01420v1`) prints $-\frac{1}{196}x^2$ instead of
  $-\frac{1}{192}x^2 = -\frac{1}{3 \cdot 4^3}x^2$ for the $8 \le x \le 16$ segment of $\log_2 x$,
  and Table 2 line 424 prints $+\frac{1}{4}$ instead of $-\frac{1}{4}$ for the constant term of
  the $2 \le x \le 4$ segment of $\frac{x - 1}{x}$.
- On $[8, 16]$ (and hence on every dyadic interval $[2^{k+3}, 2^{k+4}]$), the Lagrange-secant
  average for $\log_2 x$ slightly underestimates $\log_2 x$ near $x \approx 9.65$ (reaching
  $\approx -0.00971$) and slightly overestimates it near $x \approx 14.35$ (reaching
  $\approx +0.00534$), yielding the two-sided uniform bound $|F(x) - \log_2 x| \le \frac{1}{3}$.
-/

@[expose] public section

namespace Papers.arxiv_2012_01420

open scoped Polynomial
open Filter

noncomputable section

section Helpers

private lemma strictConcaveOn_poly_of_eq {P : ℝ[X]} (a b c : ℝ) {u v : ℝ} (huv : u < v)
    (ha : a < 0) (hP : ∀ x, P.eval x = a * x ^ 2 + b * x + c) :
    StrictConcaveOn ℝ (Set.Icc u v) (fun x ↦ P.eval x) := by
  rw [show (fun x ↦ P.eval x) = (fun x : ℝ ↦ a * x ^ 2 + b * x + c) from funext hP]
  exact (theorem_2_4_strictConcaveOn_iff a b c u v huv).mp ha

private lemma strictConvexOn_poly_of_eq {P : ℝ[X]} (a b c : ℝ) {u v : ℝ} (huv : u < v)
    (ha : 0 < a) (hP : ∀ x, P.eval x = a * x ^ 2 + b * x + c) :
    StrictConvexOn ℝ (Set.Icc u v) (fun x ↦ P.eval x) := by
  rw [show (fun x ↦ P.eval x) = (fun x : ℝ ↦ a * x ^ 2 + b * x + c) from funext hP]
  exact (theorem_2_4_strictConvexOn_iff a b c u v huv).mp ha

private lemma quadLagrangePoly_eq_of_eval {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ} (P : ℝ[X])
    (hdeg : P.natDegree ≤ 2) (h0 : P.eval x₀ = y₀) (h1 : P.eval x₁ = y₁) (h2 : P.eval x₂ = y₂)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂ = P := by
  rw [quadLagrangePoly_def, ← lagrangeInterpolant_def]; symm
  refine lemma_2_2_lagrange_interpolation_unique 3 ![x₀, x₁, x₂] ![y₀, y₁, y₂]
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all) P
    (lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))) ?_
  intro k; fin_cases k <;> assumption

private lemma quadExpr_natDegree_le (a b c : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤
      2 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_mul_le).trans (by simp))
      ((Polynomial.natDegree_mul_le).trans (by simp)))) (by simp))

private lemma logb_two_mem_Icc {u : ℝ} (hu_pos : 0 < u) {a b : ℝ} (hab : u ∈ Set.Icc a b)
    (ha_pos : 0 < a) (p₁ q₁ p₂ q₂ : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hlo : (2 : ℝ) ^ p₁ ≤ a ^ q₁) (hhi : b ^ q₂ ≤ (2 : ℝ) ^ p₂) :
    (p₁ : ℝ) / (q₁ : ℝ) ≤ Real.logb 2 u ∧ Real.logb 2 u ≤ (p₂ : ℝ) / (q₂ : ℝ) := by
  have hmono := (Real.strictMonoOn_logb one_lt_two).monotoneOn
  have hb_pos : 0 < b := ha_pos.trans_le (hab.1.trans hab.2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (p₁ : ℝ) / (q₁ : ℝ) ≤ Real.logb 2 a := by
    have hlog := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [Real.logb, div_le_div_iff₀ (Nat.cast_pos.mpr hq₁) hlog2]; linarith
  have h2 : Real.logb 2 b ≤ (p₂ : ℝ) / (q₂ : ℝ) := by
    have hlog := Real.log_le_log (pow_pos hb_pos q₂) hhi
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [Real.logb, div_le_div_iff₀ hlog2 (Nat.cast_pos.mpr hq₂)]; linarith
  exact ⟨h1.trans (hmono ha_pos hu_pos hab.1), (hmono hu_pos hb_pos hab.2).trans h2⟩

private lemma quadPoly_congr {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    Polynomial.C a₁ * Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C c₁ =
      Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C b₂ * Polynomial.X + Polynomial.C c₂ := by
  subst ha hb hc; rfl

end Helpers

section DyadicLog2Family

/-- Dyadic interpolation node $2^{k + 2}$ for the logarithmic family. -/
def dyadicNode (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 2)

/-- Definitional unfolding of `dyadicNode`. -/
theorem dyadicNode_def (k : ℕ) : dyadicNode k = (2 : ℝ) ^ (k + 2) := rfl

/-- Pointwise evaluation of `dyadicNode`. -/
@[simp, grind =]
theorem dyadicNode_apply (k : ℕ) : dyadicNode k = (2 : ℝ) ^ (k + 2) := rfl

/-- Target value $k + 2 = \log_2(2^{k + 2})$ at the `k`-th dyadic node. -/
def dyadicLog2Val (k : ℕ) : ℝ := ((k + 2 : ℕ) : ℝ)

/-- Definitional unfolding of `dyadicLog2Val`. -/
theorem dyadicLog2Val_def (k : ℕ) : dyadicLog2Val k = ((k + 2 : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `dyadicLog2Val`. -/
@[simp, grind =]
theorem dyadicLog2Val_apply (k : ℕ) : dyadicLog2Val k = ((k + 2 : ℕ) : ℝ) := rfl

/-- Positivity of `dyadicNode k`. -/
theorem dyadicNode_pos (k : ℕ) : 0 < dyadicNode k := by rw [dyadicNode_def]; positivity

/-- Doubling recurrence for `dyadicNode`. -/
theorem dyadicNode_succ (k : ℕ) : dyadicNode (k + 1) = 2 * dyadicNode k := by
  rw [dyadicNode_def, dyadicNode_def, pow_succ']

/-- Strict monotonicity of the dyadic node sequence `k ↦ dyadicNode k`. -/
theorem dyadicNode_strictMono : StrictMono dyadicNode :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [dyadicNode_succ]; linarith [dyadicNode_pos k]

/-- Exact base-2 logarithm identity $\log_2(2^{k + 2}) = k + 2$ at every dyadic node. -/
theorem logb_dyadicNode (k : ℕ) : Real.logb 2 (dyadicNode k) = dyadicLog2Val k := by
  rw [dyadicNode_def, dyadicLog2Val_def, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- Quadratic Lagrange-secant average polynomial for $\log_2 x$ on $[2^{k + 3}, 2^{k + 4}]$
using nodes $2^{k + 2}, 2^{k + 3}, 2^{k + 4}$. -/
def dyadicLog2SegPoly (k : ℕ) : ℝ[X] :=
  segmentQuadPoly (dyadicNode k) (dyadicLog2Val k)
    (dyadicNode (k + 1)) (dyadicLog2Val (k + 1)) (dyadicNode (k + 2)) (dyadicLog2Val (k + 2))

/-- Definitional unfolding of `dyadicLog2SegPoly`. -/
theorem dyadicLog2SegPoly_def (k : ℕ) :
    dyadicLog2SegPoly k = segmentQuadPoly (dyadicNode k) (dyadicLog2Val k)
      (dyadicNode (k + 1)) (dyadicLog2Val (k + 1)) (dyadicNode (k + 2)) (dyadicLog2Val (k + 2)) :=
  rfl

/-- Pointwise evaluation of `dyadicLog2SegPoly k` at `x`. -/
@[simp, grind =]
theorem dyadicLog2SegPoly_eval (k : ℕ) (x : ℝ) :
    (dyadicLog2SegPoly k).eval x = (segmentQuadPoly (dyadicNode k) (dyadicLog2Val k)
      (dyadicNode (k + 1)) (dyadicLog2Val (k + 1))
      (dyadicNode (k + 2)) (dyadicLog2Val (k + 2))).eval x := rfl

/-- Explicit closed-form quadratic representation of `dyadicLog2SegPoly k`. -/
theorem dyadicLog2SegPoly_eq (k : ℕ) :
    dyadicLog2SegPoly k =
      Polynomial.C (-1 / (3 * (4 : ℝ) ^ (k + 3))) * Polynomial.X ^ 2 +
        Polynomial.C (1 / (2 : ℝ) ^ (k + 2)) * Polynomial.X + Polynomial.C ((k : ℝ) + 4 / 3) := by
  have h01 := (dyadicNode_strictMono (by omega : k < k + 1)).ne
  have h02 := (dyadicNode_strictMono (by omega : k < k + 2)).ne
  have h12 := (dyadicNode_strictMono (by omega : k + 1 < k + 2)).ne
  have hu : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ (k + 3) = 4 * ((2 : ℝ) ^ (k + 2)) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, pow_succ', ← pow_mul, mul_comm 2, pow_mul]
  rw [dyadicLog2SegPoly_def, segmentQuadPoly_eq_quadratic,
    segmentQuadPoly_coeff_two _ _ _ _ _ _ h01 h02 h12,
    segmentQuadPoly_coeff_one _ _ _ _ _ _ h01 h02 h12,
    segmentQuadPoly_coeff_zero _ _ _ _ _ _ h01 h02 h12]
  simp only [dyadicNode_def, dyadicLog2Val_def, Nat.cast_add, Nat.cast_ofNat]
  rw [h4, pow_succ' 2 (k + 3), pow_succ' 2 (k + 2)]
  generalize (2 : ℝ) ^ (k + 2) = u at hu ⊢
  refine quadPoly_congr ?_ ?_ ?_ <;> · field_simp; ring

/-- Quadratic coefficient of `dyadicLog2SegPoly k`. -/
@[simp, grind =] theorem dyadicLog2SegPoly_coeff_two (k : ℕ) :
    (dyadicLog2SegPoly k).coeff 2 = -1 / (3 * (4 : ℝ) ^ (k + 3)) := by
  rw [dyadicLog2SegPoly_eq]; simp [Polynomial.coeff_X_pow]

/-- Linear coefficient of `dyadicLog2SegPoly k`. -/
@[simp, grind =] theorem dyadicLog2SegPoly_coeff_one (k : ℕ) :
    (dyadicLog2SegPoly k).coeff 1 = 1 / (2 : ℝ) ^ (k + 2) := by
  rw [dyadicLog2SegPoly_eq]; simp [Polynomial.coeff_X_pow]

/-- Constant coefficient of `dyadicLog2SegPoly k`. -/
@[simp, grind =] theorem dyadicLog2SegPoly_coeff_zero (k : ℕ) :
    (dyadicLog2SegPoly k).coeff 0 = (k : ℝ) + 4 / 3 := by
  rw [dyadicLog2SegPoly_eq]; simp [Polynomial.coeff_X_pow]

/-- Explicit quadratic polynomial for the `[8, 16]` segment (`k = 0`) of $\log_2 x$. -/
theorem table2_log2_seg0_eq : dyadicLog2SegPoly 0 = Polynomial.C (-1 / 192 : ℝ) *
    Polynomial.X ^ 2 + Polynomial.C (1 / 4 : ℝ) * Polynomial.X + Polynomial.C (4 / 3 : ℝ) := by
  rw [dyadicLog2SegPoly_eq]; norm_num

/-- Explicit quadratic polynomial for the `[16, 32]` segment (`k = 1`) of $\log_2 x$. -/
theorem table2_log2_seg1_eq : dyadicLog2SegPoly 1 = Polynomial.C (-1 / 768 : ℝ) *
    Polynomial.X ^ 2 + Polynomial.C (1 / 8 : ℝ) * Polynomial.X + Polynomial.C (7 / 3 : ℝ) := by
  rw [dyadicLog2SegPoly_eq]; norm_num

/-- Explicit quadratic polynomial for the `[32, 64]` segment (`k = 2`) of $\log_2 x$. -/
theorem table2_log2_seg2_eq : dyadicLog2SegPoly 2 = Polynomial.C (-1 / 3072 : ℝ) *
    Polynomial.X ^ 2 + Polynomial.C (1 / 16 : ℝ) * Polynomial.X + Polynomial.C (10 / 3 : ℝ) := by
  rw [dyadicLog2SegPoly_eq]; norm_num

/-- Each dyadic quadratic segment `dyadicLog2SegPoly k` is strictly concave on
`[dyadicNode (k + 1), dyadicNode (k + 2)]`. -/
theorem dyadicLog2SegPoly_strictConcaveOn (k : ℕ) :
    StrictConcaveOn ℝ (Set.Icc (dyadicNode (k + 1)) (dyadicNode (k + 2)))
      (fun x ↦ (dyadicLog2SegPoly k).eval x) := by
  refine strictConcaveOn_poly_of_eq (-1 / (3 * (4 : ℝ) ^ (k + 3))) (1 / (2 : ℝ) ^ (k + 2))
    ((k : ℝ) + 4 / 3) (dyadicNode_strictMono (Nat.lt_succ_self (k + 1))) ?_ (fun x ↦ ?_)
  · rw [neg_div, neg_lt_zero]; positivity
  · rw [dyadicLog2SegPoly_eq]; simp

/-- Dyadic recurrence between consecutive logarithmic quadratic segments: scaling $x \mapsto 2x$
divides the quadratic coefficient by $4$, divides the linear coefficient by $2$, and increments
the constant coefficient and polynomial value by $1$. -/
theorem dyadicLog2SegPoly_recurrence (k : ℕ) (x : ℝ) :
    (dyadicLog2SegPoly (k + 1)).coeff 2 = (dyadicLog2SegPoly k).coeff 2 / 4 ∧
      (dyadicLog2SegPoly (k + 1)).coeff 1 = (dyadicLog2SegPoly k).coeff 1 / 2 ∧
      (dyadicLog2SegPoly (k + 1)).coeff 0 = (dyadicLog2SegPoly k).coeff 0 + 1 ∧
      (dyadicLog2SegPoly (k + 1)).eval (2 * x) = (dyadicLog2SegPoly k).eval x + 1 := by
  rw [dyadicLog2SegPoly_coeff_two, dyadicLog2SegPoly_coeff_two,
    dyadicLog2SegPoly_coeff_one, dyadicLog2SegPoly_coeff_one,
    dyadicLog2SegPoly_coeff_zero, dyadicLog2SegPoly_coeff_zero,
    dyadicLog2SegPoly_eq (k + 1), dyadicLog2SegPoly_eq k]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_succ (4 : ℝ) (k + 3)]; ring
  · rw [pow_succ (2 : ℝ) (k + 2)]; ring
  · ring
  · rw [pow_succ (4 : ℝ) (k + 3), pow_succ (2 : ℝ) (k + 2)]; ring

/-- Active dyadic segment index `(Int.log 2 x - 3).toNat` for the global $\log_2 x$ piecewise
quadratic model. -/
def dyadicLog2SegIdx (x : ℝ) : ℕ := (Int.log 2 x - 3).toNat

/-- Definitional unfolding of `dyadicLog2SegIdx`. -/
theorem dyadicLog2SegIdx_def (x : ℝ) : dyadicLog2SegIdx x = (Int.log 2 x - 3).toNat := rfl

/-- Pointwise evaluation of `dyadicLog2SegIdx`. -/
@[simp, grind =]
theorem dyadicLog2SegIdx_apply (x : ℝ) : dyadicLog2SegIdx x = (Int.log 2 x - 3).toNat := rfl

/-- Global piecewise quadratic approximation to $\log_2 x$ built from the dyadic segment
polynomials `dyadicLog2SegPoly k`. -/
def dyadicLog2Piecewise (x : ℝ) : ℝ := (dyadicLog2SegPoly (dyadicLog2SegIdx x)).eval x

/-- Definitional unfolding of `dyadicLog2Piecewise`. -/
theorem dyadicLog2Piecewise_def (x : ℝ) :
    dyadicLog2Piecewise x = (dyadicLog2SegPoly (dyadicLog2SegIdx x)).eval x := rfl

/-- Pointwise evaluation of `dyadicLog2Piecewise`. -/
@[simp, grind =]
theorem dyadicLog2Piecewise_apply (x : ℝ) :
    dyadicLog2Piecewise x = (dyadicLog2SegPoly (dyadicLog2SegIdx x)).eval x := rfl

private lemma dyadicLog2SegIdx_eq_of_Ico (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (dyadicNode (k + 1)) (dyadicNode (k + 2))) :
    dyadicLog2SegIdx x = k := by
  rw [dyadicLog2SegIdx_def]
  have hx_pos : 0 < x := (dyadicNode_pos (k + 1)).trans_le hx.1
  have h1 := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hx_pos).mp
    (by rw [zpow_natCast]; simpa [dyadicNode_def, Nat.add_assoc] using hx.1)
  have h2 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hx_pos).mp
    (by rw [zpow_natCast]; simpa [dyadicNode_def, Nat.add_assoc] using hx.2)
  push_cast at h1 h2; omega

/-- On each closed dyadic segment `[dyadicNode (k + 1), dyadicNode (k + 2)]`,
`dyadicLog2Piecewise` coincides with `(dyadicLog2SegPoly k).eval`. -/
theorem dyadicLog2Piecewise_eqOn_Icc (k : ℕ) :
    Set.EqOn dyadicLog2Piecewise (fun x ↦ (dyadicLog2SegPoly k).eval x)
      (Set.Icc (dyadicNode (k + 1)) (dyadicNode (k + 2))) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [dyadicLog2Piecewise_apply, dyadicLog2SegIdx_eq_of_Ico (k + 1)
      ⟨le_rfl, dyadicNode_strictMono (Nat.lt_succ_self (k + 2))⟩]
    have hL := segmentQuadPoly_eval_left (dyadicNode (k + 1)) (dyadicLog2Val (k + 1))
      (dyadicNode (k + 2)) (dyadicLog2Val (k + 2)) (dyadicNode (k + 3)) (dyadicLog2Val (k + 3))
      (dyadicNode_strictMono (by omega)).ne (dyadicNode_strictMono (by omega)).ne
      (dyadicNode_strictMono (by omega)).ne
    have hR := segmentQuadPoly_eval_right (dyadicNode k) (dyadicLog2Val k)
      (dyadicNode (k + 1)) (dyadicLog2Val (k + 1)) (dyadicNode (k + 2)) (dyadicLog2Val (k + 2))
      (dyadicNode_strictMono (by omega)).ne (dyadicNode_strictMono (by omega)).ne
      (dyadicNode_strictMono (by omega)).ne
    simpa [dyadicLog2SegPoly_def, Nat.add_assoc] using hL.trans hR.symm
  · rw [dyadicLog2Piecewise_apply, dyadicLog2SegIdx_eq_of_Ico k ⟨hx.1, hlt⟩]

private lemma dyadicLog2Piecewise_eqOn_Iic :
    Set.EqOn dyadicLog2Piecewise (fun x ↦ (dyadicLog2SegPoly 0).eval x)
      (Set.Iic (dyadicNode 2)) := by
  intro x hx
  by_cases hx8 : x < dyadicNode 1
  · rw [dyadicLog2Piecewise_apply, dyadicLog2SegIdx_def]
    by_cases hx_pos : 0 < x
    · rw [Int.toNat_of_nonpos (Int.sub_nonpos_of_le (le_of_lt
        ((Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hx_pos).mp
          (by simpa [dyadicNode_def] using hx8))))]
    · rw [Int.log_of_right_le_zero 2 (not_lt.mp hx_pos)]; rfl
  · exact dyadicLog2Piecewise_eqOn_Icc 0 ⟨not_lt.mp hx8, hx⟩

/-- Global continuity on `ℝ` of the dyadic piecewise quadratic approximation
`dyadicLog2Piecewise`. -/
theorem continuous_dyadicLog2Piecewise : Continuous dyadicLog2Piecewise := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx0 : x₀ < dyadicNode 2
  · exact ((dyadicLog2SegPoly 0).continuous.continuousOn.congr
      dyadicLog2Piecewise_eqOn_Iic).continuousAt (Iic_mem_nhds hx0)
  · have hx_pos : 0 < x₀ := (dyadicNode_pos 2).trans_le (not_lt.mp hx0)
    have hlog4 : (4 : ℤ) ≤ Int.log 2 x₀ := (Int.zpow_le_iff_le_log (b := 2) (by norm_num)
      hx_pos).mp (by simpa [dyadicNode_def] using not_lt.mp hx0)
    let k : ℕ := dyadicLog2SegIdx x₀
    have hk_pos : 0 < k := by dsimp [k, dyadicLog2SegIdx]; omega
    have hx_mem : x₀ ∈ Set.Ioo (dyadicNode k) (dyadicNode (k + 2)) := by
      have hlo := Int.zpow_log_le_self (by norm_num : (1 : ℕ) < 2) hx_pos
      have hhi := Int.lt_zpow_succ_log_self (by norm_num : (1 : ℕ) < 2) x₀
      have hlog_eq : Int.log 2 x₀ = (k + 3 : ℤ) := by dsimp [k, dyadicLog2SegIdx]; omega
      rw [hlog_eq, show (k : ℤ) + 3 = ((k + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at hlo
      rw [hlog_eq, show (k : ℤ) + 3 + 1 = ((k + 4 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast] at hhi
      exact ⟨(dyadicNode_strictMono (Nat.lt_succ_self k)).trans_le
        (by simpa [dyadicNode_def, Nat.add_assoc] using hlo),
        by simpa [dyadicNode_def, Nat.add_assoc] using hhi⟩
    have hsub : Set.Ioo (dyadicNode k) (dyadicNode (k + 2)) ⊆ Set.Icc (dyadicNode k)
        (dyadicNode (k + 1)) ∪ Set.Icc (dyadicNode (k + 1)) (dyadicNode (k + 2)) := fun y hy ↦ by
      rcases le_total y (dyadicNode (k + 1)) with hle | hge
      exacts [Or.inl ⟨hy.1.le, hle⟩, Or.inr ⟨hge, hy.2.le⟩]
    have h1 : ContinuousOn dyadicLog2Piecewise (Set.Icc (dyadicNode k) (dyadicNode (k + 1))) := by
      have hcongr := dyadicLog2Piecewise_eqOn_Icc (k - 1)
      rw [Nat.sub_add_cancel hk_pos, show (k - 1) + 2 = k + 1 by omega] at hcongr
      exact (dyadicLog2SegPoly (k - 1)).continuous.continuousOn.congr hcongr
    have h2 : ContinuousOn dyadicLog2Piecewise
        (Set.Icc (dyadicNode (k + 1)) (dyadicNode (k + 2))) :=
      (dyadicLog2SegPoly k).continuous.continuousOn.congr (dyadicLog2Piecewise_eqOn_Icc k)
    exact ((h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).mono hsub).continuousAt
      (isOpen_Ioo.mem_nhds hx_mem)

private lemma dyadicLog2SegPoly_pow_mul (k : ℕ) (u : ℝ) :
    (dyadicLog2SegPoly k).eval ((2 : ℝ) ^ k * u) = (dyadicLog2SegPoly 0).eval u + (k : ℝ) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have hrec := (dyadicLog2SegPoly_recurrence k ((2 : ℝ) ^ k * u)).2.2.2
    rw [show (2 : ℝ) ^ (k + 1) * u = 2 * ((2 : ℝ) ^ k * u) by rw [pow_succ']; ring, hrec, ih u]
    push_cast; ring

private lemma dyadicLog2SegPoly_zero_monoOn :
    MonotoneOn (fun u ↦ (dyadicLog2SegPoly 0).eval u) (Set.Icc 8 16) := by
  intro u hu v hv huv; rw [table2_log2_seg0_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  nlinarith [hu.1, hu.2, hv.1, hv.2]

private lemma dyadicLog2SegPoly_zero_sub_Icc {u a b : ℝ} (hu : u ∈ Set.Icc (8 : ℝ) 16)
    (hab : u ∈ Set.Icc a b) (ha8 : 8 ≤ a) (hb16 : b ≤ 16)
    (p₁ q₁ p₂ q₂ : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hlo : (2 : ℝ) ^ p₁ ≤ a ^ q₁) (hhi : b ^ q₂ ≤ (2 : ℝ) ^ p₂)
    (hgap1 : -1 / 3 ≤ (dyadicLog2SegPoly 0).eval a - (p₂ : ℝ) / (q₂ : ℝ))
    (hgap2 : (dyadicLog2SegPoly 0).eval b - (p₁ : ℝ) / (q₁ : ℝ) ≤ 1 / 3) :
    -1 / 3 ≤ (dyadicLog2SegPoly 0).eval u - Real.logb 2 u ∧
      (dyadicLog2SegPoly 0).eval u - Real.logb 2 u ≤ 1 / 3 := by
  have ha_pos : 0 < a := by linarith
  have hPlo := dyadicLog2SegPoly_zero_monoOn ⟨ha8, hab.1.trans (hab.2.trans hb16)⟩ hu hab.1
  have hPhi := dyadicLog2SegPoly_zero_monoOn hu ⟨ha8.trans (hab.1.trans hab.2), hb16⟩ hab.2
  obtain ⟨hLlo, hLhi⟩ :=
    logb_two_mem_Icc (ha_pos.trans_le hab.1) hab ha_pos p₁ q₁ p₂ q₂ hq₁ hq₂ hlo hhi
  constructor <;> linarith

private lemma dyadicLog2SegPoly_zero_sub_logb_bounds {u : ℝ} (hu : u ∈ Set.Icc (8 : ℝ) 16) :
    -1 / 3 ≤ (dyadicLog2SegPoly 0).eval u - Real.logb 2 u ∧
      (dyadicLog2SegPoly 0).eval u - Real.logb 2 u ≤ 1 / 3 := by
  have hP8 : (dyadicLog2SegPoly 0).eval 8 = 3 := by rw [table2_log2_seg0_eq]; simp; norm_num
  have hP10 : (dyadicLog2SegPoly 0).eval 10 = 53 / 16 := by rw [table2_log2_seg0_eq]; simp; norm_num
  have hP12 : (dyadicLog2SegPoly 0).eval 12 = 43 / 12 := by rw [table2_log2_seg0_eq]; simp; norm_num
  have hP14 : (dyadicLog2SegPoly 0).eval 14 = 61 / 16 := by rw [table2_log2_seg0_eq]; simp; norm_num
  have hP16 : (dyadicLog2SegPoly 0).eval 16 = 4 := by rw [table2_log2_seg0_eq]; simp; norm_num
  rcases le_total u 12 with hu12 | hu12
  · rcases le_total u 10 with hu10 | hu10
    · exact dyadicLog2SegPoly_zero_sub_Icc hu ⟨hu.1, hu10⟩ (by norm_num) (by norm_num) 3 1 10 3
        (by decide) (by decide) (by norm_num) (by norm_num)
        (by rw [hP8]; norm_num) (by rw [hP10]; norm_num)
    · exact dyadicLog2SegPoly_zero_sub_Icc hu ⟨hu10, hu12⟩ (by norm_num) (by norm_num) 33 10 18 5
        (by decide) (by decide) (by norm_num) (by norm_num)
        (by rw [hP10]; norm_num) (by rw [hP12]; norm_num)
  · rcases le_total u 14 with hu14 | hu14
    · exact dyadicLog2SegPoly_zero_sub_Icc hu ⟨hu12, hu14⟩ (by norm_num) (by norm_num) 25 7 23 6
        (by decide) (by decide) (by norm_num) (by norm_num)
        (by rw [hP12]; norm_num) (by rw [hP14]; norm_num)
    · exact dyadicLog2SegPoly_zero_sub_Icc hu ⟨hu14, hu.2⟩ (by norm_num) (by norm_num) 15 4 4 1
        (by decide) (by decide) (by norm_num) (by norm_num)
        (by rw [hP14]; norm_num) (by rw [hP16]; norm_num)

/-- Uniform $O(1)$ approximation error bound on $[8, \infty)$: for every $x \ge 8$, the global
dyadic piecewise quadratic `dyadicLog2Piecewise x` differs from $\log_2 x$ by at most $1 / 3$. -/
theorem dyadicLog2Piecewise_sub_logb_bounds {x : ℝ} (hx : 8 ≤ x) :
    -1 / 3 ≤ dyadicLog2Piecewise x - Real.logb 2 x ∧
      dyadicLog2Piecewise x - Real.logb 2 x ≤ 1 / 3 := by
  have hx_pos : 0 < x := by linarith
  have hlog3 : (3 : ℤ) ≤ Int.log 2 x :=
    (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hx_pos).mp (by norm_num; exact hx)
  let k : ℕ := dyadicLog2SegIdx x
  have hk_log : Int.log 2 x = (k + 3 : ℤ) := by dsimp [k, dyadicLog2SegIdx]; omega
  have hx_lo : dyadicNode (k + 1) ≤ x := by
    have h := Int.zpow_log_le_self (by norm_num : (1 : ℕ) < 2) hx_pos
    rw [hk_log, show (k : ℤ) + 3 = ((k + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at h
    simpa [dyadicNode_def, Nat.add_assoc] using h
  have hx_hi : x ≤ dyadicNode (k + 2) := by
    have h := Int.lt_zpow_succ_log_self (by norm_num : (1 : ℕ) < 2) x
    rw [hk_log, show (k : ℤ) + 3 + 1 = ((k + 4 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at h
    exact le_of_lt (by simpa [dyadicNode_def, Nat.add_assoc] using h)
  rw [dyadicLog2Piecewise_eqOn_Icc k ⟨hx_lo, hx_hi⟩]
  let u : ℝ := x / (2 : ℝ) ^ k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hu_mem : u ∈ Set.Icc (8 : ℝ) 16 := by
    rw [show dyadicNode (k + 1) = 8 * (2 : ℝ) ^ k by
      rw [dyadicNode_def, add_comm k 1, add_assoc, pow_add]; norm_num; ring] at hx_lo
    rw [show dyadicNode (k + 2) = 16 * (2 : ℝ) ^ k by
      rw [dyadicNode_def, add_comm k 2, add_assoc, pow_add]; norm_num; ring] at hx_hi
    exact ⟨(le_div_iff₀ h2k_pos).mpr hx_lo, (div_le_iff₀ h2k_pos).mpr hx_hi⟩
  have hx_eq : x = (2 : ℝ) ^ k * u := by dsimp [u]; field_simp
  have hpoly_eq : (dyadicLog2SegPoly k).eval x = (dyadicLog2SegPoly 0).eval u + (k : ℝ) := by
    conv_lhs => rw [hx_eq]; exact dyadicLog2SegPoly_pow_mul k u
  have hlog_eq : Real.logb 2 x = (k : ℝ) + Real.logb 2 u := by
    rw [hx_eq, Real.logb_mul (by positivity) (by linarith [hu_mem.1]), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  change (dyadicLog2SegPoly k).eval x - Real.logb 2 x ∈ Set.Icc (-1 / 3) (1 / 3)
  rw [hpoly_eq, hlog_eq, Set.mem_Icc, show (dyadicLog2SegPoly 0).eval u + (k : ℝ) -
    ((k : ℝ) + Real.logb 2 u) = (dyadicLog2SegPoly 0).eval u - Real.logb 2 u by ring]
  exact dyadicLog2SegPoly_zero_sub_logb_bounds hu_mem

/-- Absolute error bound `|dyadicLog2Piecewise x - Real.logb 2 x| ≤ 1 / 3` for all `x ≥ 8`. -/
theorem abs_dyadicLog2Piecewise_sub_logb_le {x : ℝ} (hx : 8 ≤ x) :
    |dyadicLog2Piecewise x - Real.logb 2 x| ≤ 1 / 3 := by
  obtain ⟨hlo, hhi⟩ := dyadicLog2Piecewise_sub_logb_bounds hx
  rw [abs_le]; constructor <;> linarith

/-- Global asymptotic equivalence `dyadicLog2Piecewise =Θ[Filter.atTop] (fun x ↦ Real.logb 2 x)`
for the dyadic piecewise quadratic approximation to $\log_2 x$. -/
theorem theorem_dyadicLog2Piecewise_isTheta :
    dyadicLog2Piecewise =Θ[Filter.atTop] (fun x ↦ Real.logb 2 x) := by
  have hlog_ge : ∀ {x : ℝ}, 8 ≤ x → 3 ≤ Real.logb 2 x := fun {x} hx ↦ by
    have hmono := (Real.strictMonoOn_logb one_lt_two).monotoneOn
    have hlog8 : (3 : ℝ) ≤ Real.logb 2 8 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hpow := Real.log_le_log (by positivity) (by norm_num : (2 : ℝ) ^ 3 ≤ 8)
      rw [Real.log_pow] at hpow; norm_num at hpow; rw [Real.logb, le_div_iff₀ hlog2]; linarith
    have hx_pos : (0 : ℝ) < x := by linarith
    exact hlog8.trans (hmono (by norm_num) hx_pos hx)
  refine ⟨Asymptotics.IsBigO.of_bound (4 / 3) ?_, Asymptotics.IsBigO.of_bound (3 / 2) ?_⟩ <;>
  · filter_upwards [Filter.eventually_ge_atTop (8 : ℝ)] with x hx
    have hl := hlog_ge hx
    obtain ⟨hlo, hhi⟩ := dyadicLog2Piecewise_sub_logb_bounds hx
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]; linarith

private lemma intervalIntegral_logb_two_of_pos {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ x in u..v, Real.logb 2 x =
      ((v * Real.log v - v) - (u * Real.log u - u)) / Real.log 2 := by
  let F : ℝ → ℝ := fun x ↦ x * Real.log x - x
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt F (Real.log x) x := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    have hx_pos : 0 < x := hu.trans_le hx.1
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
    have h2 : HasDerivAt F (1 * Real.log x + x * x⁻¹ - 1) x := h1.sub (hasDerivAt_id x)
    convert h2 using 1
    field_simp [hx_pos.ne']
    ring
  have hint : IntervalIntegrable Real.log MeasureTheory.volume u v := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le huv]
    exact Real.continuousOn_log.mono fun x hx ↦ (hu.trans_le hx.1).ne'
  have hlog : ∫ x in u..v, Real.log x = F v - F u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Real.logb, intervalIntegral.integral_div, hlog, F]

private lemma intervalIntegral_dyadicLog2Piecewise (k : ℕ) :
    ∫ x in ((2 : ℝ) ^ (k + 3))..((2 : ℝ) ^ (k + 4)), dyadicLog2Piecewise x =
      ((2 : ℝ) ^ (k + 4) - (2 : ℝ) ^ (k + 3)) *
        ((-1 / (3 * (4 : ℝ) ^ (k + 3))) / 3 *
            (((2 : ℝ) ^ (k + 3)) ^ 2 + (2 : ℝ) ^ (k + 3) * (2 : ℝ) ^ (k + 4) +
              ((2 : ℝ) ^ (k + 4)) ^ 2) +
          (1 / (2 : ℝ) ^ (k + 2)) / 2 * ((2 : ℝ) ^ (k + 3) + (2 : ℝ) ^ (k + 4)) +
          ((k : ℝ) + 4 / 3)) := by
  have hle : dyadicNode (k + 1) ≤ dyadicNode (k + 2) :=
    (dyadicNode_strictMono (Nat.lt_succ_self (k + 1))).le
  have hne : dyadicNode (k + 1) ≠ dyadicNode (k + 2) :=
    (dyadicNode_strictMono (Nat.lt_succ_self (k + 1))).ne
  have hcongr :
      ∫ x in (dyadicNode (k + 1))..(dyadicNode (k + 2)), dyadicLog2Piecewise x =
        ∫ x in (dyadicNode (k + 1))..(dyadicNode (k + 2)),
          ((dyadicLog2SegPoly k).coeff 2 * x ^ 2 +
            (dyadicLog2SegPoly k).coeff 1 * x + (dyadicLog2SegPoly k).coeff 0) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hle] at hx
    rw [dyadicLog2Piecewise_eqOn_Icc k hx]
    conv_lhs => rw [dyadicLog2SegPoly_eq k]
    simp
  have havg := segmentAverage_quadFun ((dyadicLog2SegPoly k).coeff 2)
    ((dyadicLog2SegPoly k).coeff 1) ((dyadicLog2SegPoly k).coeff 0)
    (dyadicNode (k + 1)) (dyadicNode (k + 2)) hne
  have hsub : dyadicNode (k + 2) - dyadicNode (k + 1) ≠ 0 := sub_ne_zero.mpr hne.symm
  have hint := hcongr.trans (((div_eq_iff hsub).mp havg).trans (mul_comm _ _))
  rw [dyadicNode_def, dyadicNode_def, dyadicLog2SegPoly_coeff_two, dyadicLog2SegPoly_coeff_one,
    dyadicLog2SegPoly_coeff_zero] at hint
  simpa [Nat.add_assoc] using hint

/-- Exact segment-integral totals and Table 2 accuracy bound (`> 99.96%`, `≤ 1`) comparing
$\log_2 x$ and `dyadicLog2Piecewise` across `[8, 16]`, `[16, 32]`, and `[32, 64]`. -/
theorem table2_log2_symmetricAccuracy :
    let a : Fin 3 → ℝ := ![8, 16, 32]
    let b : Fin 3 → ℝ := ![16, 32, 64]
    (∑ k : Fin 3, ∫ x in (a k)..(b k), dyadicLog2Piecewise x) = 2512 / 9 ∧
      (∑ k : Fin 3, ∫ x in (a k)..(b k), Real.logb 2 x) = 360 - 56 / Real.log 2 ∧
      9996 / 10000 < symmetricAccuracy (fun x ↦ Real.logb 2 x) dyadicLog2Piecewise a b ∧
      symmetricAccuracy (fun x ↦ Real.logb 2 x) dyadicLog2Piecewise a b ≤ 1 := by
  intro a b
  have hF0 : ∫ x in (8 : ℝ)..16, dyadicLog2Piecewise x = 256 / 9 := by
    convert intervalIntegral_dyadicLog2Piecewise 0 using 2 <;> norm_num
  have hF1 : ∫ x in (16 : ℝ)..32, dyadicLog2Piecewise x = 656 / 9 := by
    convert intervalIntegral_dyadicLog2Piecewise 1 using 2 <;> norm_num
  have hF2 : ∫ x in (32 : ℝ)..64, dyadicLog2Piecewise x = 1600 / 9 := by
    convert intervalIntegral_dyadicLog2Piecewise 2 using 2 <;> norm_num
  have hsumF : (∑ k : Fin 3, ∫ x in (a k)..(b k), dyadicLog2Piecewise x) = 2512 / 9 := by
    rw [Fin.sum_univ_three]
    change (∫ x in (8 : ℝ)..16, dyadicLog2Piecewise x) +
        (∫ x in (16 : ℝ)..32, dyadicLog2Piecewise x) +
        (∫ x in (32 : ℝ)..64, dyadicLog2Piecewise x) = 2512 / 9
    rw [hF0, hF1, hF2]
    norm_num
  have hG0 : ∫ x in (8 : ℝ)..16, Real.logb 2 x =
      ((16 * Real.log 16 - 16) - (8 * Real.log 8 - 8)) / Real.log 2 :=
    intervalIntegral_logb_two_of_pos (by norm_num) (by norm_num)
  have hG1 : ∫ x in (16 : ℝ)..32, Real.logb 2 x =
      ((32 * Real.log 32 - 32) - (16 * Real.log 16 - 16)) / Real.log 2 :=
    intervalIntegral_logb_two_of_pos (by norm_num) (by norm_num)
  have hG2 : ∫ x in (32 : ℝ)..64, Real.logb 2 x =
      ((64 * Real.log 64 - 64) - (32 * Real.log 32 - 32)) / Real.log 2 :=
    intervalIntegral_logb_two_of_pos (by norm_num) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsumG : (∑ k : Fin 3, ∫ x in (a k)..(b k), Real.logb 2 x) = 360 - 56 / Real.log 2 := by
    rw [Fin.sum_univ_three]
    dsimp [a, b]
    rw [hG0, hG1, hG2]
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h64 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
    have hcomb :
        ((16 * Real.log 16 - 16) - (8 * Real.log 8 - 8)) / Real.log 2 +
            ((32 * Real.log 32 - 32) - (16 * Real.log 16 - 16)) / Real.log 2 +
            ((64 * Real.log 64 - 64) - (32 * Real.log 32 - 32)) / Real.log 2 =
          (360 * Real.log 2 - 56) / Real.log 2 := by
      rw [h8, h64]
      ring
    rw [hcomb]
    field_simp [hlog2_pos.ne']
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hG_lo : (279209 / 1000 : ℝ) < ∑ k : Fin 3, ∫ x in (a k)..(b k), Real.logb 2 x := by
    rw [hsumG]
    have hdiv : 56 / Real.log 2 < 56 / (0.6931471803 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog2_gt
    linarith
  have hnot : ¬ (∑ k : Fin 3, ∫ x in (a k)..(b k), Real.logb 2 x) ≤
      ∑ k : Fin 3, ∫ x in (a k)..(b k), dyadicLog2Piecewise x := by
    rw [hsumF]
    linarith
  refine ⟨hsumF, hsumG, ?_, ?_⟩
  · rw [symmetricAccuracy_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
      accuracyRatio_def, hsumF]
    have hG_pos : 0 < ∑ k : Fin 3, ∫ x in (a k)..(b k), Real.logb 2 x := by linarith
    rw [lt_div_iff₀ hG_pos, hsumG]
    have hdiv : 56 / (0.6931471808 : ℝ) < 56 / Real.log 2 :=
      div_lt_div_of_pos_left (by norm_num) hlog2_pos hlog2_lt
    linarith
  · exact symmetricAccuracy_le_one (fun x ↦ Real.logb 2 x) dyadicLog2Piecewise a b
      (by linarith) (by rw [hsumF]; norm_num)

end DyadicLog2Family

section DyadicRationalFamily

/-- Quadratic Lagrange-secant average polynomial for $(x - 1) / x$ on $[2^{k + 1}, 2^{k + 2}]$
using dyadic nodes $2^k, 2^{k + 1}, 2^{k + 2}$. -/
def dyadicRationalSegPoly (k : ℕ) : ℝ[X] :=
  segmentQuadPoly ((2 : ℝ) ^ k) (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k)
    ((2 : ℝ) ^ (k + 1)) (((2 : ℝ) ^ (k + 1) - 1) / (2 : ℝ) ^ (k + 1))
    ((2 : ℝ) ^ (k + 2)) (((2 : ℝ) ^ (k + 2) - 1) / (2 : ℝ) ^ (k + 2))

/-- Definitional unfolding of `dyadicRationalSegPoly`. -/
theorem dyadicRationalSegPoly_def (k : ℕ) :
    dyadicRationalSegPoly k = segmentQuadPoly ((2 : ℝ) ^ k) (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k)
      ((2 : ℝ) ^ (k + 1)) (((2 : ℝ) ^ (k + 1) - 1) / (2 : ℝ) ^ (k + 1))
      ((2 : ℝ) ^ (k + 2)) (((2 : ℝ) ^ (k + 2) - 1) / (2 : ℝ) ^ (k + 2)) := rfl

/-- Pointwise evaluation of `dyadicRationalSegPoly k` at `x`. -/
@[simp, grind =]
theorem dyadicRationalSegPoly_eval (k : ℕ) (x : ℝ) :
    (dyadicRationalSegPoly k).eval x =
      (segmentQuadPoly ((2 : ℝ) ^ k) (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k)
        ((2 : ℝ) ^ (k + 1)) (((2 : ℝ) ^ (k + 1) - 1) / (2 : ℝ) ^ (k + 1))
        ((2 : ℝ) ^ (k + 2)) (((2 : ℝ) ^ (k + 2) - 1) / (2 : ℝ) ^ (k + 2))).eval x := rfl

private lemma pow_two_ne_succ (k : ℕ) : (2 : ℝ) ^ k ≠ (2 : ℝ) ^ (k + 1) := by
  have h : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [pow_succ']
  linarith

private lemma pow_two_ne_add_two (k : ℕ) : (2 : ℝ) ^ k ≠ (2 : ℝ) ^ (k + 2) := by
  have h : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [pow_succ', pow_succ']
  linarith

/-- Explicit closed-form quadratic representation of `dyadicRationalSegPoly k`. -/
theorem dyadicRationalSegPoly_eq (k : ℕ) :
    dyadicRationalSegPoly k =
      Polynomial.C (-1 / (16 * (8 : ℝ) ^ k)) * Polynomial.X ^ 2 +
        Polynomial.C (1 / (2 * (4 : ℝ) ^ k)) * Polynomial.X +
        Polynomial.C (1 - 5 / (4 * (2 : ℝ) ^ k)) := by
  have h01 := pow_two_ne_succ k; have h02 := pow_two_ne_add_two k
  have h12 := pow_two_ne_succ (k + 1); have hu : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
  have h8 : (8 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3 k, pow_mul]
  rw [dyadicRationalSegPoly_def, segmentQuadPoly_eq_quadratic,
    segmentQuadPoly_coeff_two _ _ _ _ _ _ h01 h02 h12,
    segmentQuadPoly_coeff_one _ _ _ _ _ _ h01 h02 h12,
    segmentQuadPoly_coeff_zero _ _ _ _ _ _ h01 h02 h12, h4, h8, pow_succ' 2 (k + 1), pow_succ' 2 k]
  generalize (2 : ℝ) ^ k = u at hu ⊢
  refine quadPoly_congr ?_ ?_ ?_ <;> · field_simp; ring

/-- Quadratic coefficient of `dyadicRationalSegPoly k`. -/
@[simp, grind =] theorem dyadicRationalSegPoly_coeff_two (k : ℕ) :
    (dyadicRationalSegPoly k).coeff 2 = -1 / (16 * (8 : ℝ) ^ k) := by
  rw [dyadicRationalSegPoly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Linear coefficient of `dyadicRationalSegPoly k`. -/
@[simp, grind =] theorem dyadicRationalSegPoly_coeff_one (k : ℕ) :
    (dyadicRationalSegPoly k).coeff 1 = 1 / (2 * (4 : ℝ) ^ k) := by
  rw [dyadicRationalSegPoly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Constant coefficient of `dyadicRationalSegPoly k`. -/
@[simp, grind =] theorem dyadicRationalSegPoly_coeff_zero (k : ℕ) :
    (dyadicRationalSegPoly k).coeff 0 = 1 - 5 / (4 * (2 : ℝ) ^ k) := by
  rw [dyadicRationalSegPoly_eq]; simp [Polynomial.coeff_X_pow]

/-- Explicit quadratic polynomial for the `[2, 4]` segment (`k = 0`) of `(x - 1) / x`. -/
theorem table2_rational_seg0_eq : dyadicRationalSegPoly 0 = Polynomial.C (-1 / 16 : ℝ) *
    Polynomial.X ^ 2 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X - Polynomial.C (1 / 4 : ℝ) := by
  rw [dyadicRationalSegPoly_eq]; simp only [pow_zero, mul_one]; norm_num; ring

/-- Explicit quadratic polynomial for the `[4, 8]` segment (`k = 1`) of `(x - 1) / x`. -/
theorem table2_rational_seg1_eq : dyadicRationalSegPoly 1 = Polynomial.C (-1 / 128 : ℝ) *
    Polynomial.X ^ 2 + Polynomial.C (1 / 8 : ℝ) * Polynomial.X + Polynomial.C (3 / 8 : ℝ) := by
  rw [dyadicRationalSegPoly_eq]; norm_num

/-- Explicit quadratic polynomial for the `[8, 16]` segment (`k = 2`) of `(x - 1) / x`. -/
theorem table2_rational_seg2_eq : dyadicRationalSegPoly 2 = Polynomial.C (-1 / 1024 : ℝ) *
    Polynomial.X ^ 2 + Polynomial.C (1 / 32 : ℝ) * Polynomial.X + Polynomial.C (11 / 16 : ℝ) := by
  rw [dyadicRationalSegPoly_eq]; norm_num

/-- Each dyadic quadratic segment `dyadicRationalSegPoly k` is strictly concave on
`[(2 : ℝ) ^ (k + 1), (2 : ℝ) ^ (k + 2)]`. -/
theorem dyadicRationalSegPoly_strictConcaveOn (k : ℕ) :
    StrictConcaveOn ℝ (Set.Icc ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2)))
      (fun x ↦ (dyadicRationalSegPoly k).eval x) := by
  have hlt : (2 : ℝ) ^ (k + 1) < (2 : ℝ) ^ (k + 2) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rw [pow_succ' 2 (k + 1)]
    linarith
  refine strictConcaveOn_poly_of_eq (-1 / (16 * (8 : ℝ) ^ k)) (1 / (2 * (4 : ℝ) ^ k))
    (1 - 5 / (4 * (2 : ℝ) ^ k)) hlt (by rw [neg_div, neg_lt_zero]; positivity) fun x ↦ ?_
  rw [dyadicRationalSegPoly_eq]; simp

/-- Dyadic recurrence between consecutive rational quadratic segments: $a_{k+1} = a_k / 8$,
$b_{k+1} = b_k / 4$, $c_{k+1} = (c_k + 1) / 2$, and $F_{k+1}(2x) = (F_k(x) + 1) / 2$. -/
theorem dyadicRationalSegPoly_recurrence (k : ℕ) (x : ℝ) :
    (dyadicRationalSegPoly (k + 1)).coeff 2 = (dyadicRationalSegPoly k).coeff 2 / 8 ∧
      (dyadicRationalSegPoly (k + 1)).coeff 1 = (dyadicRationalSegPoly k).coeff 1 / 4 ∧
      (dyadicRationalSegPoly (k + 1)).coeff 0 = ((dyadicRationalSegPoly k).coeff 0 + 1) / 2 ∧
      (dyadicRationalSegPoly (k + 1)).eval (2 * x) =
        ((dyadicRationalSegPoly k).eval x + 1) / 2 := by
  rw [dyadicRationalSegPoly_coeff_two, dyadicRationalSegPoly_coeff_two,
    dyadicRationalSegPoly_coeff_one, dyadicRationalSegPoly_coeff_one,
    dyadicRationalSegPoly_coeff_zero, dyadicRationalSegPoly_coeff_zero,
    dyadicRationalSegPoly_eq (k + 1), dyadicRationalSegPoly_eq k]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_succ (8 : ℝ) k]; ring
  · rw [pow_succ (4 : ℝ) k]; ring
  · rw [pow_succ (2 : ℝ) k]; ring
  · rw [pow_succ (8 : ℝ) k, pow_succ (4 : ℝ) k, pow_succ (2 : ℝ) k]; ring

private lemma intervalIntegral_sub_one_div {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ x in u..v, (x - 1) / x = (v - Real.log v) - (u - Real.log u) := by
  let F : ℝ → ℝ := fun x ↦ x - Real.log x
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt F ((x - 1) / x) x := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    have hx_pos : 0 < x := hu.trans_le hx.1
    have hd : HasDerivAt (fun t : ℝ ↦ t - Real.log t) (1 - x⁻¹) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_log hx_pos.ne')
    convert hd using 1
    rw [sub_div, div_self hx_pos.ne', one_div]
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x - 1) / x) MeasureTheory.volume u v := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le huv]
    exact (continuous_id.sub continuous_const).continuousOn.div continuous_id.continuousOn
      fun x hx ↦ (hu.trans_le hx.1).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact segment-integral totals and Table 2 accuracy bound (`99.33% < A < 99.34%`) comparing
$(x - 1) / x$ and the three-segment dyadic quadratic approximation across `[2, 4]`, `[4, 8]`, and
`[8, 16]`. -/
theorem table2_rational_symmetricAccuracy :
    let F : ℝ → ℝ := fun x ↦
      if x ≤ 4 then (dyadicRationalSegPoly 0).eval x
      else if x ≤ 8 then (dyadicRationalSegPoly 1).eval x
      else (dyadicRationalSegPoly 2).eval x
    let a : Fin 3 → ℝ := ![2, 4, 8]
    let b : Fin 3 → ℝ := ![4, 8, 16]
    (∑ k : Fin 3, ∫ x in (a k)..(b k), F x) = 12 ∧
      (∑ k : Fin 3, ∫ x in (a k)..(b k), (x - 1) / x) = 14 - 3 * Real.log 2 ∧
      9933 / 10000 < symmetricAccuracy (fun x : ℝ ↦ (x - 1) / x) F a b ∧
      symmetricAccuracy (fun x : ℝ ↦ (x - 1) / x) F a b < 9934 / 10000 := by
  intro F a b
  have h04 : (dyadicRationalSegPoly 0).eval 4 = 3 / 4 := by
    rw [table2_rational_seg0_eq]; simp; norm_num
  have h18 : (dyadicRationalSegPoly 1).eval 8 = 7 / 8 := by
    rw [table2_rational_seg1_eq]; simp; norm_num
  have hF0 : ∫ x in (2 : ℝ)..4, F x = 4 / 3 := by
    have hcongr : ∫ x in (2 : ℝ)..4, F x =
        ∫ x in (2 : ℝ)..4, ((-1 / 16 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x + (-1 / 4 : ℝ)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only [F]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2)), table2_rational_seg0_eq]
      simp; ring
    have havg := segmentAverage_quadFun (-1 / 16) (1 / 2) (-1 / 4) 2 4 (by norm_num)
    rw [hcongr]
    linarith
  have hF1 : ∫ x in (4 : ℝ)..8, F x = 10 / 3 := by
    have hcongr : ∫ x in (4 : ℝ)..8, F x =
        ∫ x in (4 : ℝ)..8, ((-1 / 128 : ℝ) * x ^ 2 + (1 / 8 : ℝ) * x + (3 / 8 : ℝ)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only [F]
      by_cases hx4 : x ≤ 4
      · obtain rfl : x = 4 := le_antisymm hx4 hx.1
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), h04]
        norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx4 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2)), table2_rational_seg1_eq]
        simp
    have havg := segmentAverage_quadFun (-1 / 128) (1 / 8) (3 / 8) 4 8 (by norm_num)
    rw [hcongr]
    linarith
  have hF2 : ∫ x in (8 : ℝ)..16, F x = 22 / 3 := by
    have hcongr : ∫ x in (8 : ℝ)..16, F x =
        ∫ x in (8 : ℝ)..16, ((-1 / 1024 : ℝ) * x ^ 2 + (1 / 32 : ℝ) * x + (11 / 16 : ℝ)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only [F]
      have hx4 : ¬ x ≤ 4 := by linarith [hx.1]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx4 h))]
      by_cases hx8 : x ≤ 8
      · obtain rfl : x = 8 := le_antisymm hx8 hx.1
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), h18]
        norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx8 h)), table2_rational_seg2_eq]
        simp
    have havg := segmentAverage_quadFun (-1 / 1024) (1 / 32) (11 / 16) 8 16 (by norm_num)
    rw [hcongr]
    linarith
  have hsumF : (∑ k : Fin 3, ∫ x in (a k)..(b k), F x) = 12 := by
    rw [Fin.sum_univ_three]
    change (∫ x in (2 : ℝ)..4, F x) + (∫ x in (4 : ℝ)..8, F x) + (∫ x in (8 : ℝ)..16, F x) = 12
    rw [hF0, hF1, hF2]
    norm_num
  have hsumG : (∑ k : Fin 3, ∫ x in (a k)..(b k), (x - 1) / x) = 14 - 3 * Real.log 2 := by
    rw [Fin.sum_univ_three]
    dsimp [a, b]
    rw [intervalIntegral_sub_one_div (by norm_num) (by norm_num),
      intervalIntegral_sub_one_div (by norm_num) (by norm_num),
      intervalIntegral_sub_one_div (by norm_num) (by norm_num)]
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [h16]
    ring
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hle : (∑ k : Fin 3, ∫ x in (a k)..(b k), (x - 1) / x) ≤
      ∑ k : Fin 3, ∫ x in (a k)..(b k), F x := by
    rw [hsumG, hsumF]
    linarith
  have hacc : symmetricAccuracy (fun x : ℝ ↦ (x - 1) / x) F a b = (14 - 3 * Real.log 2) / 12 := by
    rw [symmetricAccuracy_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)),
      accuracyRatio_def, hsumG, hsumF]
  refine ⟨hsumF, hsumG, ?_, ?_⟩
  · rw [hacc]
    linarith
  · rw [hacc]
    linarith

end DyadicRationalFamily

section Exponential2Family

/-- Three-point quadratic Lagrange interpolant for $2^x$ on $[k, k + 2]$ at nodes
$k, k + 1, k + 2$. -/
def exp2LagrangeSegPoly (k : ℕ) : ℝ[X] :=
  quadLagrangePoly (k : ℝ) ((2 : ℝ) ^ k) ((k + 1 : ℕ) : ℝ) ((2 : ℝ) ^ (k + 1))
    ((k + 2 : ℕ) : ℝ) ((2 : ℝ) ^ (k + 2))

/-- Definitional unfolding of `exp2LagrangeSegPoly`. -/
theorem exp2LagrangeSegPoly_def (k : ℕ) :
    exp2LagrangeSegPoly k = quadLagrangePoly (k : ℝ) ((2 : ℝ) ^ k)
      ((k + 1 : ℕ) : ℝ) ((2 : ℝ) ^ (k + 1)) ((k + 2 : ℕ) : ℝ) ((2 : ℝ) ^ (k + 2)) := rfl

/-- Pointwise evaluation of `exp2LagrangeSegPoly k` at `x`. -/
@[simp, grind =]
theorem exp2LagrangeSegPoly_eval (k : ℕ) (x : ℝ) :
    (exp2LagrangeSegPoly k).eval x = (quadLagrangePoly (k : ℝ) ((2 : ℝ) ^ k)
      ((k + 1 : ℕ) : ℝ) ((2 : ℝ) ^ (k + 1)) ((k + 2 : ℕ) : ℝ) ((2 : ℝ) ^ (k + 2))).eval x := rfl

/-- Explicit closed-form quadratic representation of `exp2LagrangeSegPoly k`. -/
theorem exp2LagrangeSegPoly_eq (k : ℕ) :
    exp2LagrangeSegPoly k =
      Polynomial.C ((2 : ℝ) ^ k / 2) * Polynomial.X ^ 2 +
        Polynomial.C (-((2 * (k : ℝ) - 1) * (2 : ℝ) ^ k) / 2) * Polynomial.X +
        Polynomial.C ((((k : ℝ) ^ 2 - (k : ℝ) + 2) * (2 : ℝ) ^ k) / 2) := by
  rw [exp2LagrangeSegPoly_def]
  refine quadLagrangePoly_eq_of_eval _ (quadExpr_natDegree_le _ _ _) (by simp; ring) ?_ ?_
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Nat.cast_add, Nat.cast_one]; rw [pow_succ (2 : ℝ) k]; ring
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Nat.cast_add, Nat.cast_ofNat]; rw [pow_add (2 : ℝ) k 2]; ring

/-- Explicit quadratic polynomial for the `[3, 4]` segment (`k = 2`) of $2^x$. -/
theorem table2_exp2_seg0_eq : exp2LagrangeSegPoly 2 = Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 -
    Polynomial.C (6 : ℝ) * Polynomial.X + Polynomial.C (8 : ℝ) := by
  rw [exp2LagrangeSegPoly_eq]; norm_num; ring

/-- Explicit quadratic polynomial for the `[4, 5]` segment (`k = 3`) of $2^x$. -/
theorem table2_exp2_seg1_eq : exp2LagrangeSegPoly 3 = Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 -
    Polynomial.C (20 : ℝ) * Polynomial.X + Polynomial.C (32 : ℝ) := by
  rw [exp2LagrangeSegPoly_eq]; norm_num; ring

/-- Explicit quadratic polynomial for the `[5, 6]` segment (`k = 4`) of $2^x$. -/
theorem table2_exp2_seg2_eq : exp2LagrangeSegPoly 4 = Polynomial.C (8 : ℝ) * Polynomial.X ^ 2 -
    Polynomial.C (56 : ℝ) * Polynomial.X + Polynomial.C (112 : ℝ) := by
  rw [exp2LagrangeSegPoly_eq]; norm_num; ring

/-- Each quadratic Lagrange segment `exp2LagrangeSegPoly k` is strictly convex on
`[((k + 1 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ)]`. -/
theorem exp2LagrangeSegPoly_strictConvexOn (k : ℕ) :
    StrictConvexOn ℝ (Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ))
      (fun x ↦ (exp2LagrangeSegPoly k).eval x) := by
  refine strictConvexOn_poly_of_eq ((2 : ℝ) ^ k / 2)
    (-((2 * (k : ℝ) - 1) * (2 : ℝ) ^ k) / 2)
    ((((k : ℝ) ^ 2 - (k : ℝ) + 2) * (2 : ℝ) ^ k) / 2) (by push_cast; linarith) (by positivity)
    fun x ↦ by rw [exp2LagrangeSegPoly_eq]; simp

/-- Translation recurrence for `exp2LagrangeSegPoly`: shifting $k \mapsto k + 1$ satisfies
$P_{k + 1}(x) = 2 P_k(x - 1)$ for all $x \in \mathbb{R}$. -/
theorem exp2LagrangeSegPoly_recurrence (k : ℕ) (x : ℝ) :
    (exp2LagrangeSegPoly (k + 1)).eval x = 2 * (exp2LagrangeSegPoly k).eval (x - 1) := by
  rw [exp2LagrangeSegPoly_eq (k + 1), exp2LagrangeSegPoly_eq k]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_add, Nat.cast_one]
  rw [pow_succ (2 : ℝ) k]; ring

/-- Exact transition continuity of `exp2LagrangeSegPoly` at `x = 4` (`16`) and `x = 5` (`32`). -/
theorem exp2LagrangeSegPoly_transitions :
    ((exp2LagrangeSegPoly 2).eval 4 = 16 ∧ (exp2LagrangeSegPoly 3).eval 4 = 16) ∧
    ((exp2LagrangeSegPoly 3).eval 5 = 32 ∧ (exp2LagrangeSegPoly 4).eval 5 = 32) := by
  rw [table2_exp2_seg0_eq, table2_exp2_seg1_eq, table2_exp2_seg2_eq]
  simp; norm_num

private lemma intervalIntegral_two_rpow {u v : ℝ} :
    ∫ x in u..v, (2 : ℝ) ^ x = ((2 : ℝ) ^ v - (2 : ℝ) ^ u) / Real.log 2 := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  let F : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ x / Real.log 2
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt F ((2 : ℝ) ^ x) x := by
    intro x _
    have hpow : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ t)
        (0 * x * (2 : ℝ) ^ (x - 1) + 1 * (2 : ℝ) ^ x * Real.log 2) x :=
      HasDerivAt.rpow (hasDerivAt_const x (2 : ℝ)) (hasDerivAt_id x) (by norm_num)
    convert hpow.div_const (Real.log 2) using 1
    simp [hlog2_ne]
  have hint : IntervalIntegrable (fun x : ℝ ↦ (2 : ℝ) ^ x) MeasureTheory.volume u v :=
    (Continuous.rpow continuous_const continuous_id
      (fun _ ↦ Or.inl (by norm_num))).intervalIntegrable u v
  simpa [F, sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact segment-integral totals and Table 2 accuracy bound (`98.92% < A < 98.93%`) comparing
$2^x$ and the three-segment quadratic Lagrange approximation across `[3, 4]`, `[4, 5]`, and
`[5, 6]`. -/
theorem table2_exp2_symmetricAccuracy :
    let F : ℝ → ℝ := fun x ↦
      if x ≤ 4 then (exp2LagrangeSegPoly 2).eval x
      else if x ≤ 5 then (exp2LagrangeSegPoly 3).eval x
      else (exp2LagrangeSegPoly 4).eval x
    let a : Fin 3 → ℝ := ![3, 4, 5]
    let b : Fin 3 → ℝ := ![4, 5, 6]
    (∑ k : Fin 3, ∫ x in (a k)..(b k), F x) = 245 / 3 ∧
      (∑ k : Fin 3, ∫ x in (a k)..(b k), (2 : ℝ) ^ x) = 56 / Real.log 2 ∧
      9892 / 10000 < symmetricAccuracy (fun x : ℝ ↦ (2 : ℝ) ^ x) F a b ∧
      symmetricAccuracy (fun x : ℝ ↦ (2 : ℝ) ^ x) F a b < 9893 / 10000 := by
  intro F a b
  have h04 : (exp2LagrangeSegPoly 2).eval 4 = 16 := exp2LagrangeSegPoly_transitions.1.1
  have h14 : (exp2LagrangeSegPoly 3).eval 4 = 16 := exp2LagrangeSegPoly_transitions.1.2
  have h15 : (exp2LagrangeSegPoly 3).eval 5 = 32 := exp2LagrangeSegPoly_transitions.2.1
  have h25 : (exp2LagrangeSegPoly 4).eval 5 = 32 := exp2LagrangeSegPoly_transitions.2.2
  have hF0 : ∫ x in (3 : ℝ)..4, F x = 35 / 3 := by
    have hcongr : ∫ x in (3 : ℝ)..4, F x = ∫ x in (3 : ℝ)..4, (2 * x ^ 2 + (-6) * x + 8) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only [F]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2)), table2_exp2_seg0_eq]
      simp; ring
    have havg := segmentAverage_quadFun 2 (-6) 8 3 4 (by norm_num)
    rw [hcongr]
    linarith
  have hF1 : ∫ x in (4 : ℝ)..5, F x = 70 / 3 := by
    have hcongr : ∫ x in (4 : ℝ)..5, F x = ∫ x in (4 : ℝ)..5, (4 * x ^ 2 + (-20) * x + 32) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only [F]
      by_cases hx4 : x ≤ 4
      · obtain rfl : x = 4 := le_antisymm hx4 hx.1
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), h04]
        norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx4 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2)), table2_exp2_seg1_eq]
        simp; ring
    have havg := segmentAverage_quadFun 4 (-20) 32 4 5 (by norm_num)
    rw [hcongr]
    linarith
  have hF2 : ∫ x in (5 : ℝ)..6, F x = 140 / 3 := by
    have hcongr : ∫ x in (5 : ℝ)..6, F x =
        ∫ x in (5 : ℝ)..6, (8 * x ^ 2 + (-56) * x + 112) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only [F]
      have hx4 : ¬ x ≤ 4 := by linarith [hx.1]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx4 h))]
      by_cases hx5 : x ≤ 5
      · obtain rfl : x = 5 := le_antisymm hx5 hx.1
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), h15]
        norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx5 h)), table2_exp2_seg2_eq]
        simp; ring
    have havg := segmentAverage_quadFun 8 (-56) 112 5 6 (by norm_num)
    rw [hcongr]
    linarith
  have hsumF : (∑ k : Fin 3, ∫ x in (a k)..(b k), F x) = 245 / 3 := by
    rw [Fin.sum_univ_three]
    change (∫ x in (3 : ℝ)..4, F x) + (∫ x in (4 : ℝ)..5, F x) + (∫ x in (5 : ℝ)..6, F x) =
      245 / 3
    rw [hF0, hF1, hF2]
    norm_num
  have hsumG : (∑ k : Fin 3, ∫ x in (a k)..(b k), (2 : ℝ) ^ x) = 56 / Real.log 2 := by
    rw [Fin.sum_univ_three]
    dsimp [a, b]
    rw [intervalIntegral_two_rpow, intervalIntegral_two_rpow, intervalIntegral_two_rpow]
    norm_num; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hle : (∑ k : Fin 3, ∫ x in (a k)..(b k), (2 : ℝ) ^ x) ≤
      ∑ k : Fin 3, ∫ x in (a k)..(b k), F x := by
    rw [hsumG, hsumF]
    have hdiv : 56 / Real.log 2 < 56 / (0.6931471803 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog2_gt
    linarith
  have hacc : symmetricAccuracy (fun x : ℝ ↦ (2 : ℝ) ^ x) F a b = 24 / (35 * Real.log 2) := by
    rw [symmetricAccuracy_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)),
      accuracyRatio_def, hsumG, hsumF]
    field_simp
    norm_num
  refine ⟨hsumF, hsumG, ?_, ?_⟩
  · rw [hacc, lt_div_iff₀ (by positivity)]
    linarith
  · rw [hacc, div_lt_iff₀ (by positivity)]
    linarith

end Exponential2Family

section TrigonometricCosPiFamily

/-- Uniform node grid `![0, 1/4, 1/2, 3/4, 1, 5/4, 3/2]` for the three-macro-segment quadratic
Lagrange approximation to $\cos(\pi x)$. -/
def cosPiNodes : Fin 7 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4, 1, 5 / 4, 3 / 2]

/-- Definitional unfolding of `cosPiNodes`. -/
theorem cosPiNodes_def : cosPiNodes = ![0, 1 / 4, 1 / 2, 3 / 4, 1, 5 / 4, 3 / 2] := rfl

/-- Pointwise evaluation of `cosPiNodes`. -/
@[simp, grind =]
theorem cosPiNodes_apply (i : Fin 7) :
    cosPiNodes i = (![0, 1 / 4, 1 / 2, 3 / 4, 1, 5 / 4, 3 / 2] : Fin 7 → ℝ) i := rfl

/-- Sampled values `![1, 707/1000, 0, -707/1000, -1, -707/1000, 0]` of $\cos(\pi x)$ at
`cosPiNodes`. -/
def cosPiVals : Fin 7 → ℝ := ![1, 707 / 1000, 0, -707 / 1000, -1, -707 / 1000, 0]

/-- Definitional unfolding of `cosPiVals`. -/
theorem cosPiVals_def :
    cosPiVals = ![1, 707 / 1000, 0, -707 / 1000, -1, -707 / 1000, 0] := rfl

/-- Pointwise evaluation of `cosPiVals`. -/
@[simp, grind =]
theorem cosPiVals_apply (i : Fin 7) :
    cosPiVals i = (![1, 707 / 1000, 0, -707 / 1000, -1, -707 / 1000, 0] : Fin 7 → ℝ) i := rfl

/-- Strict monotonicity of `cosPiNodes`. -/
theorem cosPiNodes_strictMono : StrictMono cosPiNodes := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;>
    first | exact absurd hab (by decide) | (dsimp [cosPiNodes]; norm_num)

/-- Three-macro-segment continuous piecewise quadratic approximation to $\cos(\pi x)$ on
$[0, 3 / 2]$. -/
def cosPiApproxPiecewise (x : ℝ) : ℝ :=
  macroSegmentedQuadratic (by decide : 1 ≤ 3) cosPiNodes cosPiVals x

/-- Definitional unfolding of `cosPiApproxPiecewise`. -/
theorem cosPiApproxPiecewise_def (x : ℝ) :
    cosPiApproxPiecewise x =
      macroSegmentedQuadratic (by decide : 1 ≤ 3) cosPiNodes cosPiVals x := rfl

/-- Pointwise evaluation of `cosPiApproxPiecewise`. -/
@[simp, grind =]
theorem cosPiApproxPiecewise_apply (x : ℝ) :
    cosPiApproxPiecewise x =
      macroSegmentedQuadratic (by decide : 1 ≤ 3) cosPiNodes cosPiVals x := rfl

private lemma cosPi_seg_eq (x₀ y₀ x₁ y₁ x₂ y₂ a b_neg c : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂)
    (h0 : a * x₀ ^ 2 - b_neg * x₀ + c = y₀) (h1 : a * x₁ ^ 2 - b_neg * x₁ + c = y₁)
    (h2 : a * x₂ ^ 2 - b_neg * x₂ + c = y₂) :
    quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂ =
      Polynomial.C a * Polynomial.X ^ 2 - Polynomial.C b_neg * Polynomial.X + Polynomial.C c := by
  rw [show Polynomial.C a * Polynomial.X ^ 2 - Polynomial.C b_neg * Polynomial.X + Polynomial.C c =
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (-b_neg) * Polynomial.X + Polynomial.C c
    from by rw [map_neg]; ring]
  exact quadLagrangePoly_eq_of_eval _ (quadExpr_natDegree_le a (-b_neg) c)
    (by simpa [sub_eq_add_neg] using h0) (by simpa [sub_eq_add_neg] using h1)
    (by simpa [sub_eq_add_neg] using h2) h₀₁ h₀₂ h₁₂

/-- Explicit quadratic polynomial for the `[0, 0.5]` macro-segment of $\cos(\pi x)$. -/
theorem table2_cosPi_seg0_eq :
    macroSegPoly cosPiNodes cosPiVals (0 : Fin 3) = Polynomial.C (-414 / 125 : ℝ) *
      Polynomial.X ^ 2 - Polynomial.C (43 / 125 : ℝ) * Polynomial.X + Polynomial.C (1 : ℝ) := by
  rw [macroSegPoly_def]; dsimp [cosPiNodes, cosPiVals]
  exact cosPi_seg_eq 0 1 (1 / 4) (707 / 1000) (1 / 2) 0 (-414 / 125) (43 / 125) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Explicit quadratic polynomial for the `[0.5, 1]` macro-segment of $\cos(\pi x)$. -/
theorem table2_cosPi_seg1_eq :
    macroSegPoly cosPiNodes cosPiVals (1 : Fin 3) =
      Polynomial.C (414 / 125 : ℝ) * Polynomial.X ^ 2 -
        Polynomial.C (871 / 125 : ℝ) * Polynomial.X + Polynomial.C (332 / 125 : ℝ) := by
  rw [macroSegPoly_def]; dsimp [cosPiNodes, cosPiVals]
  exact cosPi_seg_eq (1 / 2) 0 (3 / 4) (-707 / 1000) 1 (-1) (414 / 125) (871 / 125) (332 / 125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Explicit quadratic polynomial for the `[1, 1.5]` macro-segment of $\cos(\pi x)$. -/
theorem table2_cosPi_seg2_eq :
    macroSegPoly cosPiNodes cosPiVals (2 : Fin 3) =
      Polynomial.C (414 / 125 : ℝ) * Polynomial.X ^ 2 -
        Polynomial.C (157 / 25 : ℝ) * Polynomial.X + Polynomial.C (246 / 125 : ℝ) := by
  rw [macroSegPoly_def]; dsimp [cosPiNodes, cosPiVals]
  exact cosPi_seg_eq 1 (-1) (5 / 4) (-707 / 1000) (3 / 2) 0 (414 / 125) (157 / 25) (246 / 125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Global continuity on `ℝ` of the piecewise quadratic approximation `cosPiApproxPiecewise`. -/
theorem continuous_cosPiApproxPiecewise : Continuous cosPiApproxPiecewise :=
  theorem_2_3_macro_continuous (m := 3) (by decide) cosPiNodes_strictMono cosPiVals

/-- Exact transition value `0` of `cosPiApproxPiecewise` at `x = 1 / 2` (matching both adjacent
segments and $\cos(\pi / 2)$). -/
theorem cosPiApproxPiecewise_transition_half :
    cosPiApproxPiecewise (1 / 2) = 0 ∧
      (macroSegPoly cosPiNodes cosPiVals (0 : Fin 3)).eval (1 / 2) = 0 ∧
      (macroSegPoly cosPiNodes cosPiVals (1 : Fin 3)).eval (1 / 2) = 0 ∧
      cosPiApproxPiecewise (1 / 2) = Real.cos (Real.pi * (1 / 2)) := by
  have hval : cosPiApproxPiecewise (1 / 2) = 0 := by
    simpa [cosPiApproxPiecewise_apply] using
      macroSegmentedQuadratic_at_node (by decide : 1 ≤ 3) cosPiNodes_strictMono cosPiVals
        (2 : Fin 7)
  refine ⟨hval, ?_, ?_, hval.trans (by rw [mul_one_div, Real.cos_pi_div_two])⟩
  · rw [table2_cosPi_seg0_eq]; simp; norm_num
  · rw [table2_cosPi_seg1_eq]; simp; norm_num

/-- Exact transition value `-1` of `cosPiApproxPiecewise` at `x = 1` (matching both adjacent
segments and $\cos(\pi)$). -/
theorem cosPiApproxPiecewise_transition_one :
    cosPiApproxPiecewise 1 = -1 ∧
      (macroSegPoly cosPiNodes cosPiVals (1 : Fin 3)).eval 1 = -1 ∧
      (macroSegPoly cosPiNodes cosPiVals (2 : Fin 3)).eval 1 = -1 ∧
      cosPiApproxPiecewise 1 = Real.cos (Real.pi * 1) := by
  have hval : cosPiApproxPiecewise 1 = -1 := by
    simpa [cosPiApproxPiecewise_apply] using
      macroSegmentedQuadratic_at_node (by decide : 1 ≤ 3) cosPiNodes_strictMono cosPiVals
        (4 : Fin 7)
  refine ⟨hval, ?_, ?_, hval.trans (by rw [mul_one, Real.cos_pi])⟩
  · rw [table2_cosPi_seg1_eq]; simp; norm_num
  · rw [table2_cosPi_seg2_eq]; simp; norm_num

end TrigonometricCosPiFamily

section AlgorithmicRuntimeModels

/-- Constructed quadratic segments for the $O(\log x)$ binary search runtime model on
$[45, 95]$, $[95, 205]$, and $[205, 385]$. -/
def table1LogSegPoly (j : Fin 3) : ℝ[X] :=
  ![Polynomial.C (-17 / 2400000 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (203 / 120000 : ℝ) * Polynomial.X + Polynomial.C (1947 / 6400 : ℝ),
    Polynomial.C (-3 / 2200000 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (149 / 220000 : ℝ) * Polynomial.X + Polynomial.C (6133 / 17600 : ℝ),
    Polynomial.C (-151 / 574200000 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (15289 / 57420000 : ℝ) * Polynomial.X + Polynomial.C (270373 / 696000 : ℝ)] j

/-- Definitional unfolding of `table1LogSegPoly`. -/
theorem table1LogSegPoly_def (j : Fin 3) :
    table1LogSegPoly j =
      ![Polynomial.C (-17 / 2400000 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (203 / 120000 : ℝ) * Polynomial.X + Polynomial.C (1947 / 6400 : ℝ),
        Polynomial.C (-3 / 2200000 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (149 / 220000 : ℝ) * Polynomial.X + Polynomial.C (6133 / 17600 : ℝ),
        Polynomial.C (-151 / 574200000 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (15289 / 57420000 : ℝ) * Polynomial.X +
          Polynomial.C (270373 / 696000 : ℝ)] j := rfl

/-- Pointwise evaluation of `table1LogSegPoly`. -/
@[simp, grind =]
theorem table1LogSegPoly_eval (j : Fin 3) (x : ℝ) :
    (table1LogSegPoly j).eval x =
      ![(-17 / 2400000 : ℝ) * x ^ 2 + (203 / 120000 : ℝ) * x + (1947 / 6400 : ℝ),
        (-3 / 2200000 : ℝ) * x ^ 2 + (149 / 220000 : ℝ) * x + (6133 / 17600 : ℝ),
        (-151 / 574200000 : ℝ) * x ^ 2 + (15289 / 57420000 : ℝ) * x +
          (270373 / 696000 : ℝ)] j := by
  fin_cases j <;> simp [table1LogSegPoly]

/-- Strict concavity of the three $O(\log x)$ quadratic runtime segments on `[45, 95]`,
`[95, 205]`, and `[205, 385]`. -/
theorem table1LogSegPoly_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Icc 45 95) (fun x ↦ (table1LogSegPoly 0).eval x) ∧
      StrictConcaveOn ℝ (Set.Icc 95 205) (fun x ↦ (table1LogSegPoly 1).eval x) ∧
      StrictConcaveOn ℝ (Set.Icc 205 385) (fun x ↦ (table1LogSegPoly 2).eval x) :=
  ⟨strictConcaveOn_poly_of_eq (-17 / 2400000) (203 / 120000) (1947 / 6400)
      (by norm_num) (by norm_num) (by simp),
    strictConcaveOn_poly_of_eq (-3 / 2200000) (149 / 220000) (6133 / 17600)
      (by norm_num) (by norm_num) (by simp),
    strictConcaveOn_poly_of_eq (-151 / 574200000) (15289 / 57420000) (270373 / 696000)
      (by norm_num) (by norm_num) (by simp)⟩

/-- Constructed quadratic segments for the $O(x \log x)$ runtime model on $[50, 100]$,
$[100, 125]$, and $[125, 150]$. -/
def table1XLogXSegPoly (j : Fin 3) : ℝ[X] :=
  ![Polynomial.C (19 / 625000 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (4 / 3125 : ℝ) * Polynomial.X + Polynomial.C (69 / 500 : ℝ),
    Polynomial.C (3 / 312500 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (123 / 25000 : ℝ) * Polynomial.X - Polynomial.C (9 / 500 : ℝ),
    Polynomial.C (19 / 625000 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (4 / 3125 : ℝ) * Polynomial.X + Polynomial.C (69 / 500 : ℝ)] j

/-- Definitional unfolding of `table1XLogXSegPoly`. -/
theorem table1XLogXSegPoly_def (j : Fin 3) :
    table1XLogXSegPoly j = ![Polynomial.C (19 / 625000 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (4 / 3125 : ℝ) * Polynomial.X + Polynomial.C (69 / 500 : ℝ),
      Polynomial.C (3 / 312500 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (123 / 25000 : ℝ) * Polynomial.X - Polynomial.C (9 / 500 : ℝ),
      Polynomial.C (19 / 625000 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (4 / 3125 : ℝ) * Polynomial.X + Polynomial.C (69 / 500 : ℝ)] j := rfl

/-- Pointwise evaluation of `table1XLogXSegPoly`. -/
@[simp, grind =]
theorem table1XLogXSegPoly_eval (j : Fin 3) (x : ℝ) :
    (table1XLogXSegPoly j).eval x =
      ![(19 / 625000 : ℝ) * x ^ 2 + (4 / 3125 : ℝ) * x + (69 / 500 : ℝ),
        (3 / 312500 : ℝ) * x ^ 2 + (123 / 25000 : ℝ) * x + (-9 / 500 : ℝ),
        (19 / 625000 : ℝ) * x ^ 2 + (4 / 3125 : ℝ) * x + (69 / 500 : ℝ)] j := by
  fin_cases j <;> simp [table1XLogXSegPoly]; ring

/-- Strict convexity of the three $O(x \log x)$ quadratic runtime segments on `[50, 100]`,
`[100, 125]`, and `[125, 150]`. -/
theorem table1XLogXSegPoly_strictConvexOn :
    StrictConvexOn ℝ (Set.Icc 50 100) (fun x ↦ (table1XLogXSegPoly 0).eval x) ∧
      StrictConvexOn ℝ (Set.Icc 100 125) (fun x ↦ (table1XLogXSegPoly 1).eval x) ∧
      StrictConvexOn ℝ (Set.Icc 125 150) (fun x ↦ (table1XLogXSegPoly 2).eval x) :=
  ⟨strictConvexOn_poly_of_eq (19 / 625000) (4 / 3125) (69 / 500) (by norm_num) (by norm_num)
      (by simp),
    strictConvexOn_poly_of_eq (3 / 312500) (123 / 25000) (-9 / 500) (by norm_num) (by norm_num)
      (by simp),
    strictConvexOn_poly_of_eq (19 / 625000) (4 / 3125) (69 / 500) (by norm_num) (by norm_num)
      (by simp)⟩

/-- Exact transition continuity of `table1XLogXSegPoly` at `x = 100`, where both adjacent
segments evaluate to `57 / 100`. -/
theorem table1XLogXSegPoly_transition_100 :
    (table1XLogXSegPoly 0).eval 100 = 57 / 100 ∧
      (table1XLogXSegPoly 1).eval 100 = 57 / 100 := by simp; norm_num

/-- Constructed linear segments for $F_m$ on $[0, 10]$, $[10, 20]$, and $[20, 30]$. -/
def table1LinearMSegPoly (j : Fin 3) : ℝ[X] :=
  ![Polynomial.C (1892 : ℝ) * Polynomial.X,
    Polynomial.C (1837 : ℝ) * Polynomial.X - Polynomial.C (33461 : ℝ),
    Polynomial.C (2066 : ℝ) * Polynomial.X - Polynomial.C (56184 : ℝ)] j

/-- Definitional unfolding of `table1LinearMSegPoly`. -/
theorem table1LinearMSegPoly_def (j : Fin 3) :
    table1LinearMSegPoly j = ![Polynomial.C (1892 : ℝ) * Polynomial.X,
      Polynomial.C (1837 : ℝ) * Polynomial.X - Polynomial.C (33461 : ℝ),
      Polynomial.C (2066 : ℝ) * Polynomial.X - Polynomial.C (56184 : ℝ)] j := rfl

/-- Pointwise evaluation of `table1LinearMSegPoly`. -/
@[simp, grind =]
theorem table1LinearMSegPoly_eval (j : Fin 3) (m : ℝ) :
    (table1LinearMSegPoly j).eval m =
      ![(1892 : ℝ) * m, (1837 : ℝ) * m - (33461 : ℝ), (2066 : ℝ) * m - (56184 : ℝ)] j := by
  fin_cases j <;> simp [table1LinearMSegPoly]

/-- Constructed quadratic segments for $F_b$ modeling the $\log\log b$ component on
$[5, 305]$, $[305, 505]$, and $[505, 705]$. -/
def table1LogLogBSegPoly (j : Fin 3) : ℝ[X] :=
  ![Polynomial.C (-13 / 12000000 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (863 / 1200000 : ℝ) * Polynomial.X + Polynomial.C (138949 / 160000 : ℝ),
    Polynomial.C (-3 / 8000000 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (363 / 800000 : ℝ) * Polynomial.X + Polynomial.C (283677 / 320000 : ℝ),
    Polynomial.C (-1 / 15000000 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (51 / 250000 : ℝ) * Polynomial.X + Polynomial.C (560389 / 600000 : ℝ)] j

/-- Definitional unfolding of `table1LogLogBSegPoly`. -/
theorem table1LogLogBSegPoly_def (j : Fin 3) :
    table1LogLogBSegPoly j = ![Polynomial.C (-13 / 12000000 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (863 / 1200000 : ℝ) * Polynomial.X + Polynomial.C (138949 / 160000 : ℝ),
      Polynomial.C (-3 / 8000000 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (363 / 800000 : ℝ) * Polynomial.X + Polynomial.C (283677 / 320000 : ℝ),
      Polynomial.C (-1 / 15000000 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (51 / 250000 : ℝ) * Polynomial.X + Polynomial.C (560389 / 600000 : ℝ)] j := rfl

/-- Pointwise evaluation of `table1LogLogBSegPoly`. -/
@[simp, grind =]
theorem table1LogLogBSegPoly_eval (j : Fin 3) (x : ℝ) :
    (table1LogLogBSegPoly j).eval x =
      ![(-13 / 12000000 : ℝ) * x ^ 2 + (863 / 1200000 : ℝ) * x + (138949 / 160000 : ℝ),
        (-3 / 8000000 : ℝ) * x ^ 2 + (363 / 800000 : ℝ) * x + (283677 / 320000 : ℝ),
        (-1 / 15000000 : ℝ) * x ^ 2 + (51 / 250000 : ℝ) * x + (560389 / 600000 : ℝ)] j := by
  fin_cases j <;> simp [table1LogLogBSegPoly]

/-- Strict concavity of the three $F_b$ quadratic runtime segments on `[5, 305]`, `[305, 505]`,
and `[505, 705]`. -/
theorem table1LogLogBSegPoly_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Icc 5 305) (fun x ↦ (table1LogLogBSegPoly 0).eval x) ∧
      StrictConcaveOn ℝ (Set.Icc 305 505) (fun x ↦ (table1LogLogBSegPoly 1).eval x) ∧
      StrictConcaveOn ℝ (Set.Icc 505 705) (fun x ↦ (table1LogLogBSegPoly 2).eval x) :=
  ⟨strictConcaveOn_poly_of_eq (-13 / 12000000) (863 / 1200000) (138949 / 160000)
      (by norm_num) (by norm_num) (by simp),
    strictConcaveOn_poly_of_eq (-3 / 8000000) (363 / 800000) (283677 / 320000)
      (by norm_num) (by norm_num) (by simp),
    strictConcaveOn_poly_of_eq (-1 / 15000000) (51 / 250000) (560389 / 600000)
      (by norm_num) (by norm_num) (by simp)⟩

/-- Exact transition continuity of `table1LogLogBSegPoly` at `x = 505`, where both adjacent
segments evaluate to `51 / 50`. -/
theorem table1LogLogBSegPoly_transition_505 :
    (table1LogLogBSegPoly 1).eval 505 = 51 / 50 ∧
      (table1LogLogBSegPoly 2).eval 505 = 51 / 50 := by simp; norm_num

/-- Affine asymptotic equivalence for the predicted complexity `(1 / 11) * log x + 22 / 100`
along `Filter.atTop`. -/
theorem predicted_log_isTheta :
    (fun x : ℝ ↦ (1 / 11 : ℝ) * Real.log x + 22 / 100) =Θ[Filter.atTop] Real.log :=
  isTheta_const_mul_add_of_tendsto (by norm_num) Real.tendsto_log_atTop

/-- Proportional asymptotic equivalence for the predicted complexity `(1 / 350) * (x * log x)`
along `Filter.atTop`. -/
theorem predicted_x_log_isTheta :
    (fun x : ℝ ↦ (1 / 350 : ℝ) * (x * Real.log x)) =Θ[Filter.atTop]
      (fun x : ℝ ↦ x * Real.log x) :=
  isTheta_const_mul_atTop (by norm_num) (fun x : ℝ ↦ x * Real.log x)

end AlgorithmicRuntimeModels

end

end Papers.arxiv_2012_01420
