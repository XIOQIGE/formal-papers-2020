module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "An Accurate Numerical Method and Algorithm for Constructing Solutions
of Chaotic Systems", arXiv:2011.10664 (v1), https://arxiv.org/abs/2011.10664 (DOI:
10.5890/JAND.2020.06.004; Journal of Applied Nonlinear Dynamics 9(2) (2020) 207-221). Original
paper copyright (c) 2020 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2011_10664.QuadraticPowerSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Firmly Grounded Backward--Forward Integration (FGBFI) Algorithm

Formalization of the attractor-bounding ball $B_a(R)$, uniform minimum step length
$\Delta t_{\min}(R, \delta)$, the 14-step forward/backward FGBFI algorithm (Section 3,
Steps 1--14) via well-founded recursion, unconditional step-count termination, convergence-disk
admissibility, exact trajectory reproduction, and exact forward-backward reversibility.

## Main declarations

- `attractorBall`, `QuadraticODE.l1LipConst`, `QuadraticODE.minBallStep`,
  `QuadraticODE.minBallStep_pos`, `QuadraticODE.minBallStep_le_stepLength`: attractor ball and
  uniform step lower bound.
- `fgbfiDtMag`, `fgbfiNextTime`, `fgbfiSignedDt`, `fgbfiStepState`, `fgbfiStepStatePair`,
  `fgbfiRunFrom`, `fgbfiTrace`, `fgbfiSucceeded`, `fgbfiStepCount`, `fgbfiFinalState`: 14-step
  FGBFI algorithm.
- `fgbfi_terminates`, `fgbfi_signedDt_le_stepLength`, `fgbfi_exact_matches_ode_solution`,
  `fgbfi_exact_forward_backward_return`: termination, admissibility, exact trajectory matching,
  and reversibility.

## Source correspondence

- `Pchelintsev_article_2020.tex` (`arXiv:2011.10664v1`, Section 3,
  lines 384--467): ball $B_a$ and Steps 1--14 (Step 5).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_10664

section AttractorBall

/-- The closed Euclidean ball $B_a(R) = \{x \in \mathbb{R}^d : \|x\|_2 \le R\}$ bounding the
attractor. -/
def attractorBall (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  {x | ‖WithLp.toLp 2 x‖ ≤ R}

/-- Unfolding lemma for `attractorBall`. -/
theorem attractorBall_def (d : ℕ) (R : ℝ) :
    attractorBall d R = {x : Fin d → ℝ | ‖WithLp.toLp 2 x‖ ≤ R} :=
  rfl

/-- Membership characterization for `attractorBall`. -/
@[simp, grind =]
theorem mem_attractorBall_iff {d : ℕ} {R : ℝ} {x : Fin d → ℝ} :
    x ∈ attractorBall d R ↔ ‖WithLp.toLp 2 x‖ ≤ R :=
  Iff.rfl

/-- Any vector in `attractorBall d R` witnesses `0 ≤ R`. -/
theorem nonneg_of_mem_attractorBall {d : ℕ} {R : ℝ} {x : Fin d → ℝ}
    (hx : x ∈ attractorBall d R) : 0 ≤ R :=
  (norm_nonneg (WithLp.toLp 2 x)).trans hx

/-- The origin belongs to `attractorBall d R` whenever `0 ≤ R`. -/
theorem zero_mem_attractorBall {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : Fin d → ℝ) ∈ attractorBall d R := by
  simpa [mem_attractorBall_iff] using hR

/-- On `attractorBall d R`, the $\ell^1$ norm is bounded by $\sqrt{d}\,R$. -/
theorem l1VecNorm_le_of_mem_attractorBall {d : ℕ} {R : ℝ} {x : Fin d → ℝ}
    (hx : x ∈ attractorBall d R) : l1VecNorm x ≤ Real.sqrt d * R :=
  (l1VecNorm_le_sqrt_mul_euclidean_norm x).trans
    (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg d))

/-- Triangle bound `‖a‖₂ ≤ ‖b‖₂ + ‖a - b‖₁` on `Fin d → ℝ`. -/
theorem euclidean_norm_le_add_l1VecNorm {d : ℕ} (a b : Fin d → ℝ) :
    ‖WithLp.toLp 2 a‖ ≤ ‖WithLp.toLp 2 b‖ + l1VecNorm (a - b) := by
  calc
    ‖WithLp.toLp 2 a‖ = ‖WithLp.toLp 2 b + WithLp.toLp 2 (a - b)‖ := by congr 1; ext i; simp
    _ ≤ ‖WithLp.toLp 2 b‖ + ‖WithLp.toLp 2 (a - b)‖ := norm_add_le _ _
    _ ≤ ‖WithLp.toLp 2 b‖ + l1VecNorm (a - b) := add_le_add le_rfl (euclidean_norm_le_l1VecNorm _)

namespace QuadraticODE

/-- Uniform $\ell^1$ Lipschitz constant $L = \|A\|_1 + 2 \mu \sqrt{d}\,R$ for `ode.rhs` on
`attractorBall d R`. -/
def l1LipConst {d : ℕ} (ode : QuadraticODE d) (R : ℝ) : ℝ :=
  l1MatrixNorm ode.lin + 2 * ode.mu * (Real.sqrt d * R)

/-- Unfolding lemma for `QuadraticODE.l1LipConst`. -/
theorem l1LipConst_def {d : ℕ} (ode : QuadraticODE d) (R : ℝ) :
    ode.l1LipConst R = l1MatrixNorm ode.lin + 2 * ode.mu * (Real.sqrt d * R) := rfl

/-- Nonnegativity of `ode.l1LipConst R` for `0 ≤ R`. -/
theorem l1LipConst_nonneg {d : ℕ} (ode : QuadraticODE d) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ ode.l1LipConst R := by
  rw [l1LipConst_def]; have hA := l1MatrixNorm_nonneg ode.lin; have hmu := ode.mu_nonneg; positivity

/-- Uniform $\ell^1$ Lipschitz inequality for `ode.rhs` on `attractorBall d R`. -/
theorem l1VecNorm_rhs_sub_le_of_mem_attractorBall {d : ℕ} (ode : QuadraticODE d) {R : ℝ}
    {x y : Fin d → ℝ} (hx : x ∈ attractorBall d R) (hy : y ∈ attractorBall d R) :
    l1VecNorm (ode.rhs x - ode.rhs y) ≤ ode.l1LipConst R * l1VecNorm (x - y) := by
  have hx1 := l1VecNorm_le_of_mem_attractorBall hx
  have hy1 := l1VecNorm_le_of_mem_attractorBall hy
  have hsum : l1VecNorm x + l1VecNorm y ≤ 2 * (Real.sqrt d * R) := by linarith
  have hle : l1MatrixNorm ode.lin + ode.mu * (l1VecNorm x + l1VecNorm y) ≤ ode.l1LipConst R := by
    rw [l1LipConst_def]; linarith [mul_le_mul_of_nonneg_left hsum ode.mu_nonneg]
  exact (ode.l1VecNorm_rhs_sub_le x y).trans (mul_le_mul_of_nonneg_right hle (l1VecNorm_nonneg _))

/-- Explicit minimum guaranteed integration step length on `attractorBall d R` for margin
$\delta > 0$. -/
def minBallStep {d : ℕ} (ode : QuadraticODE d) (R δ : ℝ) : ℝ :=
  (max (l1MatrixNorm ode.lin + ode.mu) (ode.mu * (Real.sqrt d * R) ^ 2 +
    (l1MatrixNorm ode.lin + 2 * ode.mu) * (Real.sqrt d * R)) + δ)⁻¹

/-- Unfolding lemma for `QuadraticODE.minBallStep`. -/
theorem minBallStep_def {d : ℕ} (ode : QuadraticODE d) (R δ : ℝ) :
    ode.minBallStep R δ = (max (l1MatrixNorm ode.lin + ode.mu) (ode.mu * (Real.sqrt d * R) ^ 2 +
      (l1MatrixNorm ode.lin + 2 * ode.mu) * (Real.sqrt d * R)) + δ)⁻¹ := rfl

/-- Positivity of `ode.minBallStep R δ` for every `0 < δ`. -/
theorem minBallStep_pos {d : ℕ} (ode : QuadraticODE d) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < ode.minBallStep R δ := by
  rw [minBallStep_def]
  exact inv_pos.mpr (add_pos_of_nonneg_of_pos
    (le_max_of_le_left (add_nonneg (l1MatrixNorm_nonneg ode.lin) ode.mu_nonneg)) hδ)

/-- Uniform positive lower bound: on `attractorBall d R`, every step length `ode.stepLength δ x`
is at least `ode.minBallStep R δ`. -/
theorem minBallStep_le_stepLength {d : ℕ} (ode : QuadraticODE d) {R δ : ℝ} (hδ : 0 < δ)
    {x : Fin d → ℝ} (hx : x ∈ attractorBall d R) :
    ode.minBallStep R δ ≤ ode.stepLength δ x := by
  rw [minBallStep_def]
  exact ode.stepLength_ge_of_l1VecNorm_le hδ (l1VecNorm_le_of_mem_attractorBall hx)

end QuadraticODE

end AttractorBall

section FGBFIStepAndExecution

/-- Step 6 positive step-magnitude clamp $\min(\Delta t(x), T - t)$. -/
def fgbfiDtMag {d : ℕ} (ode : QuadraticODE d) (δ T t : ℝ) (x : Fin d → ℝ) : ℝ :=
  min (ode.stepLength δ x) (T - t)

/-- Unfolding lemma for `fgbfiDtMag`. -/
theorem fgbfiDtMag_def {d : ℕ} (ode : QuadraticODE d) (δ T t : ℝ) (x : Fin d → ℝ) :
    fgbfiDtMag ode δ T t x = min (ode.stepLength δ x) (T - t) := rfl

/-- Nonnegativity of `fgbfiDtMag` when `0 < δ` and `t ≤ T`. -/
theorem fgbfiDtMag_nonneg {d : ℕ} (ode : QuadraticODE d) {δ T t : ℝ} (hδ : 0 < δ) (ht : t ≤ T)
    (x : Fin d → ℝ) : 0 ≤ fgbfiDtMag ode δ T t x :=
  le_min (ode.stepLength_pos hδ x).le (sub_nonneg.mpr ht)

/-- Step magnitude is bounded by `ode.stepLength δ x`. -/
theorem fgbfiDtMag_le_stepLength {d : ℕ} (ode : QuadraticODE d) (δ T t : ℝ) (x : Fin d → ℝ) :
    fgbfiDtMag ode δ T t x ≤ ode.stepLength δ x := min_le_left _ _

/-- Step magnitude is bounded by the remaining time horizon `T - t`. -/
theorem fgbfiDtMag_le_sub {d : ℕ} (ode : QuadraticODE d) (δ T t : ℝ) (x : Fin d → ℝ) :
    fgbfiDtMag ode δ T t x ≤ T - t := min_le_right _ _

/-- Step 6 time update: `T` when `T - t < ode.stepLength δ x`, and `t + ode.stepLength δ x`
otherwise. -/
def fgbfiNextTime {d : ℕ} (ode : QuadraticODE d) (δ T t : ℝ) (x : Fin d → ℝ) : ℝ :=
  if T - t < ode.stepLength δ x then T else t + ode.stepLength δ x

/-- Unfolding lemma for `fgbfiNextTime`. -/
theorem fgbfiNextTime_def {d : ℕ} (ode : QuadraticODE d) (δ T t : ℝ) (x : Fin d → ℝ) :
    fgbfiNextTime ode δ T t x =
      if T - t < ode.stepLength δ x then T else t + ode.stepLength δ x := rfl

/-- Step 6 always satisfies `tNext = t + dtMag`. -/
theorem fgbfiNextTime_eq_add_dtMag {d : ℕ} (ode : QuadraticODE d) (δ T t : ℝ) (x : Fin d → ℝ) :
    fgbfiNextTime ode δ T t x = t + fgbfiDtMag ode δ T t x := by
  rw [fgbfiNextTime_def, fgbfiDtMag_def]
  split_ifs with h
  · rw [min_eq_right h.le]; ring
  · rw [min_eq_left (not_lt.mp h)]

/-- Time monotonicity in Step 6 for `0 < δ` and `t ≤ T`. -/
theorem le_fgbfiNextTime {d : ℕ} (ode : QuadraticODE d) {δ T t : ℝ} (hδ : 0 < δ) (ht : t ≤ T)
    (x : Fin d → ℝ) : t ≤ fgbfiNextTime ode δ T t x := by
  rw [fgbfiNextTime_eq_add_dtMag]; exact le_add_of_nonneg_right (fgbfiDtMag_nonneg ode hδ ht x)

/-- Step 6 never overshoots the horizon `T`. -/
theorem fgbfiNextTime_le {d : ℕ} (ode : QuadraticODE d) (δ T t : ℝ) (x : Fin d → ℝ) :
    fgbfiNextTime ode δ T t x ≤ T := by
  rw [fgbfiNextTime_eq_add_dtMag]; linarith [fgbfiDtMag_le_sub ode δ T t x]

/-- Step 7 signed integration step $\mathrm{way} \cdot \Delta t$. -/
def fgbfiSignedDt {d : ℕ} (ode : QuadraticODE d) (δ way T t : ℝ) (x : Fin d → ℝ) : ℝ :=
  way * fgbfiDtMag ode δ T t x

/-- Unfolding lemma for `fgbfiSignedDt`. -/
theorem fgbfiSignedDt_def {d : ℕ} (ode : QuadraticODE d) (δ way T t : ℝ) (x : Fin d → ℝ) :
    fgbfiSignedDt ode δ way T t x = way * fgbfiDtMag ode δ T t x := rfl

/-- Relating the signed step to the signed time endpoints:
`way * t + fgbfiSignedDt ... = way * fgbfiNextTime ...`. -/
theorem mul_add_fgbfiSignedDt_eq {d : ℕ} (ode : QuadraticODE d) (δ way T t : ℝ) (x : Fin d → ℝ) :
    way * t + fgbfiSignedDt ode δ way T t x = way * fgbfiNextTime ode δ T t x := by
  rw [fgbfiSignedDt_def, fgbfiNextTime_eq_add_dtMag]; ring

/-- Single-step admissibility: for `0 < δ`, `t ≤ T`, and `|way| ≤ 1`, the signed step lies inside
the power-series convergence bound `|signedDt| ≤ ode.stepLength δ x`. -/
theorem abs_fgbfiSignedDt_le_stepLength {d : ℕ} (ode : QuadraticODE d) {δ way T t : ℝ}
    (hδ : 0 < δ) (ht : t ≤ T) (hway : |way| ≤ 1) (x : Fin d → ℝ) :
    |fgbfiSignedDt ode δ way T t x| ≤ ode.stepLength δ x := by
  rw [fgbfiSignedDt_def, abs_mul, abs_of_nonneg (fgbfiDtMag_nonneg ode hδ ht x)]
  exact (mul_le_mul_of_nonneg_right hway (fgbfiDtMag_nonneg ode hδ ht x)).trans
    ((one_mul _).le.trans (fgbfiDtMag_le_stepLength ode δ T t x))

/-- Step 8 state update `evalStep x signedDt`. -/
def fgbfiStepState {d : ℕ} (ode : QuadraticODE d)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (δ way T t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  evalStep x (fgbfiSignedDt ode δ way T t x)

/-- Unfolding lemma for `fgbfiStepState`. -/
theorem fgbfiStepState_def {d : ℕ} (ode : QuadraticODE d)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (δ way T t : ℝ) (x : Fin d → ℝ) :
    fgbfiStepState ode evalStep δ way T t x = evalStep x (fgbfiSignedDt ode δ way T t x) := rfl

/-- Combined state-time transition `(t, x) ↦ (tNext, xNext)` for Steps 5--8 and 13. -/
def fgbfiStepStatePair {d : ℕ} (ode : QuadraticODE d) (δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)
  | (t, x) => (fgbfiNextTime ode δ T t x, fgbfiStepState ode evalStep δ way T t x)

/-- Unfolding lemma for `fgbfiStepStatePair`. -/
theorem fgbfiStepStatePair_def {d : ℕ} (ode : QuadraticODE d) (δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (t : ℝ) (x : Fin d → ℝ) :
    fgbfiStepStatePair ode δ way T evalStep (t, x) =
      (fgbfiNextTime ode δ T t x, fgbfiStepState ode evalStep δ way T t x) := rfl

private lemma fgbfi_termination_step {d : ℕ} (ode : QuadraticODE d) {R δ T t : ℝ} (hδ : 0 < δ)
    {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ R) (hne : fgbfiNextTime ode δ T t x ≠ T) :
    Nat.floor ((T - fgbfiNextTime ode δ T t x) / ode.minBallStep R δ) <
      Nat.floor ((T - t) / ode.minBallStep R δ) := by
  have hm_pos : 0 < ode.minBallStep R δ := ode.minBallStep_pos R hδ
  have hm_le : ode.minBallStep R δ ≤ ode.stepLength δ x :=
    ode.minBallStep_le_stepLength hδ ((mem_attractorBall_iff).mpr hx)
  have hnot : ¬ T - t < ode.stepLength δ x := fun hlt ↦
    hne (by rw [fgbfiNextTime_def, ite_eq_left hlt])
  have hnext_eq : fgbfiNextTime ode δ T t x = t + ode.stepLength δ x := by
    rw [fgbfiNextTime_def, ite_eq_right hnot]
  have hrem_nn : 0 ≤ (T - fgbfiNextTime ode δ T t x) / ode.minBallStep R δ :=
    div_nonneg (by rw [hnext_eq]; linarith [not_lt.mp hnot]) hm_pos.le
  have hdiv_le : (T - fgbfiNextTime ode δ T t x) / ode.minBallStep R δ + 1 ≤
      (T - t) / ode.minBallStep R δ := by
    rw [hnext_eq, div_add_one hm_pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  calc
    Nat.floor ((T - fgbfiNextTime ode δ T t x) / ode.minBallStep R δ)
        < Nat.floor ((T - fgbfiNextTime ode δ T t x) / ode.minBallStep R δ) + 1 :=
      Nat.lt_succ_self _
    _ = Nat.floor ((T - fgbfiNextTime ode δ T t x) / ode.minBallStep R δ + 1) :=
      (Nat.floor_add_one hrem_nn).symm
    _ ≤ Nat.floor ((T - t) / ode.minBallStep R δ) := Nat.floor_mono hdiv_le

/-- Well-founded multi-step execution of the 14-step FGBFI loop starting from `(t, x)`.
Returns the list of printed pairs `(way * tNext, xNext)` from Step 9 together with the success
flag indicating termination at `t = T` inside `attractorBall d R` without triggering Step 10. -/
def fgbfiRunFrom {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ)
    (t : ℝ) (x : Fin d → ℝ) : List (ℝ × (Fin d → ℝ)) × Bool :=
  let tNext := fgbfiNextTime ode δ T t x
  let xNext := fgbfiStepState ode evalStep δ way T t x
  let recPair := (way * tNext, xNext)
  if _h : (‖WithLp.toLp 2 x‖ ≤ R ∧ t ≤ T) ∧ (‖WithLp.toLp 2 xNext‖ ≤ R ∧ tNext ≠ T) then
    let rest := fgbfiRunFrom ode R δ way T evalStep hδ tNext xNext
    (recPair :: rest.1, rest.2)
  else
    ([recPair], if ‖WithLp.toLp 2 xNext‖ ≤ R ∧ tNext = T then true else false)
termination_by Nat.floor ((T - t) / ode.minBallStep R δ)
decreasing_by
  exact fgbfi_termination_step ode hδ _h.1.1 _h.2.2

/-- Stopping-branch unfolding of `fgbfiRunFrom`. -/
theorem fgbfiRunFrom_eq_singleton {d : ℕ} (ode : QuadraticODE d) {R δ way T t : ℝ}
    {evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)} (hδ : 0 < δ) {x : Fin d → ℝ}
    (hend : ¬ ((x ∈ attractorBall d R ∧ t ≤ T) ∧
      (fgbfiStepState ode evalStep δ way T t x ∈ attractorBall d R ∧
        fgbfiNextTime ode δ T t x ≠ T))) :
    fgbfiRunFrom ode R δ way T evalStep hδ t x =
      ([(way * fgbfiNextTime ode δ T t x, fgbfiStepState ode evalStep δ way T t x)],
        if ‖WithLp.toLp 2 (fgbfiStepState ode evalStep δ way T t x)‖ ≤ R ∧
            fgbfiNextTime ode δ T t x = T then true else false) := by
  rw [fgbfiRunFrom]; simp only [mem_attractorBall_iff] at hend; simp [hend]

/-- Continuing-branch unfolding of `fgbfiRunFrom`. -/
theorem fgbfiRunFrom_eq_cons {d : ℕ} (ode : QuadraticODE d) {R δ way T t : ℝ}
    {evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)} (hδ : 0 < δ) {x : Fin d → ℝ}
    (hx : x ∈ attractorBall d R) (ht : t ≤ T)
    (hxNext : fgbfiStepState ode evalStep δ way T t x ∈ attractorBall d R)
    (htNext : fgbfiNextTime ode δ T t x ≠ T) :
    fgbfiRunFrom ode R δ way T evalStep hδ t x = ((way * fgbfiNextTime ode δ T t x,
          fgbfiStepState ode evalStep δ way T t x) :: (fgbfiRunFrom ode R δ way T evalStep hδ
            (fgbfiNextTime ode δ T t x) (fgbfiStepState ode evalStep δ way T t x)).1,
        (fgbfiRunFrom ode R δ way T evalStep hδ (fgbfiNextTime ode δ T t x)
          (fgbfiStepState ode evalStep δ way T t x)).2) := by
  rw [fgbfiRunFrom]
  exact dite_eq_left
    ⟨⟨(mem_attractorBall_iff).mp hx, ht⟩, ⟨(mem_attractorBall_iff).mp hxNext, htNext⟩⟩

/-- Every call to `fgbfiRunFrom` outputs a nonempty trace. -/
theorem fgbfiRunFrom_fst_ne_nil {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (t : ℝ) (x : Fin d → ℝ) :
    (fgbfiRunFrom ode R δ way T evalStep hδ t x).1 ≠ [] := by
  rw [fgbfiRunFrom]; split_ifs <;> simp

/-- The sequence of Step-9 output pairs `(way * t_k, X_k)` produced by the FGBFI algorithm
starting from `t = 0`, `X(0) = x₀`. -/
def fgbfiTrace {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) :
    List (ℝ × (Fin d → ℝ)) :=
  (fgbfiRunFrom ode R δ way T evalStep hδ 0 x₀).1

/-- Unfolding lemma for `fgbfiTrace`. -/
theorem fgbfiTrace_def {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) :
    fgbfiTrace ode R δ way T evalStep hδ x₀ = (fgbfiRunFrom ode R δ way T evalStep hδ 0 x₀).1 := rfl

/-- `fgbfiTrace` is always nonempty. -/
theorem fgbfiTrace_ne_nil {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) :
    fgbfiTrace ode R δ way T evalStep hδ x₀ ≠ [] :=
  fgbfiRunFrom_fst_ne_nil ode R δ way T evalStep hδ 0 x₀

/-- Boolean indicator of whether the FGBFI execution reached `t = T` without leaving
`attractorBall d R`. -/
def fgbfiSucceeded {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) : Bool :=
  (fgbfiRunFrom ode R δ way T evalStep hδ 0 x₀).2

/-- Unfolding lemma for `fgbfiSucceeded`. -/
theorem fgbfiSucceeded_def {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) :
    fgbfiSucceeded ode R δ way T evalStep hδ x₀ =
      (fgbfiRunFrom ode R δ way T evalStep hδ 0 x₀).2 := rfl

/-- Total number of iterations executed by the FGBFI algorithm. -/
def fgbfiStepCount {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) : ℕ :=
  (fgbfiTrace ode R δ way T evalStep hδ x₀).length

/-- Unfolding lemma for `fgbfiStepCount`. -/
theorem fgbfiStepCount_def {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) :
    fgbfiStepCount ode R δ way T evalStep hδ x₀ =
      (fgbfiTrace ode R δ way T evalStep hδ x₀).length := rfl

/-- Positivity of `fgbfiStepCount`. -/
theorem fgbfiStepCount_pos {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) :
    0 < fgbfiStepCount ode R δ way T evalStep hδ x₀ :=
  List.length_pos_of_ne_nil (fgbfiTrace_ne_nil ode R δ way T evalStep hδ x₀)

/-- The terminal state $X_K$ computed by the FGBFI algorithm. -/
def fgbfiFinalState {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) : Fin d → ℝ :=
  ((fgbfiTrace ode R δ way T evalStep hδ x₀).getLast?.elim (0, x₀) id).2

/-- Unfolding lemma for `fgbfiFinalState`. -/
theorem fgbfiFinalState_def {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) :
    fgbfiFinalState ode R δ way T evalStep hδ x₀ =
      ((fgbfiTrace ode R δ way T evalStep hδ x₀).getLast?.elim (0, x₀) id).2 := rfl

/-- Identification of `fgbfiFinalState` with the `getLast` entry of `fgbfiTrace`. -/
theorem fgbfiFinalState_eq_getLast {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) (x₀ : Fin d → ℝ) :
    fgbfiFinalState ode R δ way T evalStep hδ x₀ =
      ((fgbfiTrace ode R δ way T evalStep hδ x₀).getLast
        (fgbfiTrace_ne_nil ode R δ way T evalStep hδ x₀)).2 := by
  rw [fgbfiFinalState_def,
    List.getLast?_eq_some_getLast (fgbfiTrace_ne_nil ode R δ way T evalStep hδ x₀)]; rfl

private lemma fgbfiRunFrom_spec_aux {d : ℕ} (ode : QuadraticODE d) (R δ way T : ℝ)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (hδ : 0 < δ) :
    ∀ n : ℕ, ∀ t : ℝ, ∀ x : Fin d → ℝ, Nat.floor ((T - t) / ode.minBallStep R δ) = n →
      x ∈ attractorBall d R → t ≤ T →
      let res := fgbfiRunFrom ode R δ way T evalStep hδ t x
      let seq := fun k : ℕ ↦ (fgbfiStepStatePair ode δ way T evalStep)^[k] (t, x)
      1 ≤ res.1.length ∧ res.1.length ≤ n + 1 ∧
      res.1 = List.ofFn (fun k : Fin res.1.length ↦ (way * (seq (k.1 + 1)).1, (seq (k.1 + 1)).2)) ∧
      (∀ k < res.1.length, (seq k).1 ≤ T ∧ (seq k).2 ∈ attractorBall d R) ∧
      (∀ k, k + 1 < res.1.length → ode.minBallStep R δ ≤ (seq (k + 1)).1 - (seq k).1) ∧
      (res.2 = true ↔ (seq res.1.length).2 ∈ attractorBall d R ∧ (seq res.1.length).1 = T) ∧
      (res.2 = false → (seq res.1.length).2 ∉ attractorBall d R) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t x hn hx ht
    let tNext := fgbfiNextTime ode δ T t x
    let xNext := fgbfiStepState ode evalStep δ way T t x
    by_cases hcont : xNext ∈ attractorBall d R ∧ tNext ≠ T
    · have hdrop : Nat.floor ((T - tNext) / ode.minBallStep R δ) < n :=
        hn ▸ fgbfi_termination_step ode hδ ((mem_attractorBall_iff).mp hx) hcont.2
      rcases ih _ hdrop tNext xNext rfl hcont.1 (fgbfiNextTime_le ode δ T t x) with
        ⟨hlen1, hlen_le, hofFn, hinv, hstep_min, hsucc, hfail⟩
      have hrun := fgbfiRunFrom_eq_cons ode hδ hx ht hcont.1 hcont.2
      set rest := fgbfiRunFrom ode R δ way T evalStep hδ tNext xNext
      have hlen_eq : (fgbfiRunFrom ode R δ way T evalStep hδ t x).1.length = rest.1.length + 1 := by
        rw [hrun, List.length_cons]
      have hseq_shift : ∀ m : ℕ, (fgbfiStepStatePair ode δ way T evalStep)^[m] (tNext, xNext) =
          (fgbfiStepStatePair ode δ way T evalStep)^[m + 1] (t, x) := fun m ↦ by
        rw [Function.iterate_succ_apply]; rfl
      have hnot_lt : ¬ T - t < ode.stepLength δ x := fun hlt ↦
        hcont.2 (by change fgbfiNextTime ode δ T t x = T; rw [fgbfiNextTime_def, ite_eq_left hlt])
      have hdiff_eq : tNext - t = ode.stepLength δ x := by
        dsimp only [tNext]; rw [fgbfiNextTime_def, ite_eq_right hnot_lt]; ring
      have hmin0 : ode.minBallStep R δ ≤ ((fgbfiStepStatePair ode δ way T evalStep)^[1] (t, x)).1 -
          ((fgbfiStepStatePair ode δ way T evalStep)^[0] (t, x)).1 := by
        simpa [fgbfiStepStatePair_def, tNext, hdiff_eq] using ode.minBallStep_le_stepLength hδ hx
      refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [congrArg Prod.fst hrun]; simp only [List.length_cons, List.ofFn_succ]
        refine List.cons_eq_cons.mpr ⟨rfl, ?_⟩; rw [hofFn]
        refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
        simp only [List.getElem_ofFn]; rw [hseq_shift (i + 1)]; rfl
      · intro k hk; rw [hlen_eq] at hk; cases k with
        | zero => exact ⟨ht, hx⟩
        | succ m => dsimp only; rw [← hseq_shift m]; exact hinv m (by omega)
      · intro k hk; rw [hlen_eq] at hk; cases k with
        | zero => exact hmin0
        | succ m =>
          dsimp only; rw [← hseq_shift m, ← hseq_shift (m + 1)]; exact hstep_min m (by omega)
      · dsimp only; rw [hrun, List.length_cons, ← hseq_shift rest.1.length]; exact hsucc
      · intro hf; dsimp only at hf ⊢; rw [hrun] at hf ⊢
        rw [List.length_cons, ← hseq_shift rest.1.length]; exact hfail hf
    · have hrun := fgbfiRunFrom_eq_singleton ode hδ (fun ⟨_, h⟩ ↦ hcont h :
          ¬ ((x ∈ attractorBall d R ∧ t ≤ T) ∧ (fgbfiStepState ode evalStep δ way T t x ∈
            attractorBall d R ∧ fgbfiNextTime ode δ T t x ≠ T)))
      have hlen1 : (fgbfiRunFrom ode R δ way T evalStep hδ t x).1.length = 1 := by
        rw [hrun, List.length_singleton]
      have hseq1 : (fgbfiStepStatePair ode δ way T evalStep)^[1] (t, x) = (tNext, xNext) := rfl
      refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [congrArg Prod.fst hrun]; simp [List.ofFn_succ, fgbfiStepStatePair_def]
      · intro k hk; rw [hlen1] at hk; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact ⟨ht, hx⟩
      · intro k hk; rw [hlen1] at hk; omega
      · dsimp only; rw [hrun, List.length_singleton, hseq1]; simp only [mem_attractorBall_iff]
        dsimp only [tNext, xNext]; split_ifs with h <;> simpa using h
      · intro hf; dsimp only at hf ⊢; rw [hrun] at hf ⊢; rw [List.length_singleton, hseq1]
        by_cases hxN : xNext ∈ attractorBall d R
        · exfalso; have htN : tNext = T := by by_contra hne; exact hcont ⟨hxN, hne⟩
          dsimp only [tNext, xNext] at hxN htN
          simp only [mem_attractorBall_iff.mp hxN, htN, and_self, ↓reduceIte] at hf
          exact Bool.noConfusion hf
        · exact hxN

/-- Unconditional finite termination of the 14-step FGBFI algorithm for any `0 < δ`, `0 ≤ T`,
and `x₀ ∈ attractorBall d R`, bounded by `⌊T / ode.minBallStep R δ⌋₊ + 1` steps. -/
theorem fgbfi_terminates {d : ℕ} (ode : QuadraticODE d) {R δ way T : ℝ} (hδ : 0 < δ)
    (hT : 0 ≤ T) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ attractorBall d R)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) :
    let K := fgbfiStepCount ode R δ way T evalStep hδ x₀
    let seq := fun k : ℕ ↦ (fgbfiStepStatePair ode δ way T evalStep)^[k] (0, x₀)
    1 ≤ K ∧ K ≤ Nat.floor (T / ode.minBallStep R δ) + 1 ∧
    fgbfiTrace ode R δ way T evalStep hδ x₀ =
      List.ofFn (fun k : Fin K ↦ (way * (seq (k.1 + 1)).1, (seq (k.1 + 1)).2)) ∧
    (∀ k < K, (seq k).1 ≤ T ∧ (seq k).2 ∈ attractorBall d R) ∧
    (∀ k, k + 1 < K → ode.minBallStep R δ ≤ (seq (k + 1)).1 - (seq k).1) ∧
    fgbfiFinalState ode R δ way T evalStep hδ x₀ = (seq K).2 ∧
    (fgbfiSucceeded ode R δ way T evalStep hδ x₀ = true ↔
      (seq K).2 ∈ attractorBall d R ∧ (seq K).1 = T) ∧
    (fgbfiSucceeded ode R δ way T evalStep hδ x₀ = false → (seq K).2 ∉ attractorBall d R) := by
  rcases fgbfiRunFrom_spec_aux ode R δ way T evalStep hδ
      (Nat.floor (T / ode.minBallStep R δ)) 0 x₀ (by rw [sub_zero]) hx₀ hT with
    ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, h3, h4, h5, ?_, h6, h7⟩
  rw [fgbfiFinalState_def, fgbfiTrace_def, h3, List.getLast?_eq_getElem?, List.length_ofFn]
  have hlen_ofFn : (fgbfiRunFrom ode R δ way T evalStep hδ 0 x₀).1.length - 1 <
      (List.ofFn fun k : Fin (fgbfiRunFrom ode R δ way T evalStep hδ 0 x₀).1.length ↦
        (way * ((fgbfiStepStatePair ode δ way T evalStep)^[k.1 + 1] (0, x₀)).1,
          ((fgbfiStepStatePair ode δ way T evalStep)^[k.1 + 1] (0, x₀)).2)).length := by
    rw [List.length_ofFn]; exact Nat.sub_lt h1 zero_lt_one
  rw [List.getElem?_eq_getElem hlen_ofFn, List.getElem_ofFn]; dsimp only
  rw [fgbfiStepCount_def, fgbfiTrace_def, Nat.sub_add_cancel h1]; rfl

/-- Explicit upper bound `fgbfiStepCount ≤ ⌊T / ode.minBallStep R δ⌋₊ + 1`. -/
theorem fgbfiStepCount_le {d : ℕ} (ode : QuadraticODE d) {R δ way T : ℝ} (hδ : 0 < δ)
    (hT : 0 ≤ T) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ attractorBall d R)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) :
    fgbfiStepCount ode R δ way T evalStep hδ x₀ ≤ Nat.floor (T / ode.minBallStep R δ) + 1 :=
  (fgbfi_terminates ode hδ hT hx₀ evalStep).2.1

/-- Multi-step admissibility: at every active step `k < fgbfiStepCount` with `|way| ≤ 1`,
the signed step size `fgbfiSignedDt` lies strictly within the proven power-series convergence
radius (`|signedDt| ≤ ode.stepLength δ X_k` and `ode.h2 X_k * |signedDt| < 1`). -/
theorem fgbfi_signedDt_le_stepLength {d : ℕ} (ode : QuadraticODE d) {R δ way T : ℝ} (hδ : 0 < δ)
    (hT : 0 ≤ T) (hway : |way| ≤ 1) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ attractorBall d R)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) :
    ∀ k < fgbfiStepCount ode R δ way T evalStep hδ x₀,
      let st := (fgbfiStepStatePair ode δ way T evalStep)^[k] (0, x₀)
      |fgbfiSignedDt ode δ way T st.1 st.2| ≤ ode.stepLength δ st.2 ∧
      ode.h2 st.2 * |fgbfiSignedDt ode δ way T st.1 st.2| < 1 := by
  have hinv := (fgbfi_terminates ode (way := way) hδ hT hx₀ evalStep).2.2.2.1
  intro k hk
  have hadm := abs_fgbfiSignedDt_le_stepLength ode hδ (hinv k hk).1 hway
    ((fgbfiStepStatePair ode δ way T evalStep)^[k] (0, x₀)).2
  exact ⟨hadm, (mul_le_mul_of_nonneg_left hadm (ode.h2_nonneg _)).trans_lt
    (ode.h2_mul_stepLength_lt_one hδ _)⟩

end FGBFIStepAndExecution

section ExactTrajectory

private lemma mul_mem_uIcc_of_abs_eq_one {way T t : ℝ} (hway : way = 1 ∨ way = -1)
    (ht0 : 0 ≤ t) (htT : t ≤ T) : way * t ∈ Set.uIcc 0 (way * T) := by
  rcases hway with rfl | rfl
  · rw [one_mul, one_mul, Set.uIcc_of_le (ht0.trans htT)]; exact ⟨ht0, htT⟩
  · rw [neg_one_mul, neg_one_mul, Set.uIcc_of_ge (neg_nonpos.mpr (ht0.trans htT))]
    exact ⟨neg_le_neg htT, neg_nonpos.mpr ht0⟩

/-- Exact multi-step trajectory theorem: when local evaluation uses `ode.seriesSum`
($\varepsilon_p = 0$), every ODE solution `y` on `Set.uIcc 0 (way * T)` (`way = 1` or
`way = -1`) remaining inside `attractorBall d R` is reproduced identically by the FGBFI algorithm
without triggering Step 10, reaching `fgbfiFinalState = y (way * T)` in at most
`⌊T / ode.minBallStep R δ⌋₊ + 1` steps. -/
theorem fgbfi_exact_matches_ode_solution {d : ℕ} (ode : QuadraticODE d) {R δ way T : ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ T) (hway : way = 1 ∨ way = -1) {x₀ : Fin d → ℝ}
    {y : ℝ → (Fin d → ℝ)} (hy0 : y 0 = x₀)
    (hy_deriv : ∀ s ∈ Set.uIcc 0 (way * T),
      HasDerivWithinAt y (ode.rhs (y s)) (Set.uIcc 0 (way * T)) s)
    (hy_ball : ∀ s ∈ Set.uIcc 0 (way * T), y s ∈ attractorBall d R) :
    fgbfiSucceeded ode R δ way T ode.seriesSum hδ x₀ = true ∧
    fgbfiStepCount ode R δ way T ode.seriesSum hδ x₀ ≤ Nat.floor (T / ode.minBallStep R δ) + 1 ∧
    (∀ p ∈ fgbfiTrace ode R δ way T ode.seriesSum hδ x₀, p.2 = y p.1 ∧ p.1 ∈ Set.uIcc 0 (way * T)) ∧
    (fgbfiTrace ode R δ way T ode.seriesSum hδ x₀).getLast? = some (way * T, y (way * T)) ∧
    fgbfiFinalState ode R δ way T ode.seriesSum hδ x₀ = y (way * T) := by
  have hx0_ball : x₀ ∈ attractorBall d R := hy0 ▸ hy_ball 0 Set.left_mem_uIcc
  rcases fgbfi_terminates ode (way := way) hδ hT hx0_ball ode.seriesSum with
    ⟨hK_pos, hK_le, htrace, hinv, _, hfinal, hsucc_iff, hfail_imp⟩
  let K := fgbfiStepCount ode R δ way T ode.seriesSum hδ x₀
  let seq := fun k : ℕ ↦ (fgbfiStepStatePair ode δ way T ode.seriesSum)^[k] (0, x₀)
  have hway_abs : |way| ≤ 1 := by rcases hway with rfl | rfl <;> norm_num
  have hseq : ∀ k ≤ K, 0 ≤ (seq k).1 ∧ (seq k).1 ≤ T ∧ (seq k).2 = y (way * (seq k).1) := by
    intro k hk
    induction k with
    | zero => exact ⟨le_rfl, hT, by simp [seq, hy0]⟩
    | succ j ih =>
      have hjK : j < K := Nat.lt_of_succ_le hk
      rcases ih hjK.le with ⟨hj0, _, hj_eq⟩
      have hjT : (seq j).1 ≤ T := (hinv j hjK).1
      have hsucc_pair : seq (j + 1) = (fgbfiNextTime ode δ T (seq j).1 (seq j).2,
          fgbfiStepState ode ode.seriesSum δ way T (seq j).1 (seq j).2) := by
        simp [seq, Function.iterate_succ_apply']; rfl
      have hfst : (seq (j + 1)).1 = fgbfiNextTime ode δ T (seq j).1 (seq j).2 := by rw [hsucc_pair]
      have ht_le : (seq j).1 ≤ (seq (j + 1)).1 := hfst ▸ le_fgbfiNextTime ode hδ hjT (seq j).2
      have htNext_leT : (seq (j + 1)).1 ≤ T := hfst ▸ fgbfiNextTime_le ode δ T (seq j).1 (seq j).2
      let dt := fgbfiSignedDt ode δ way T (seq j).1 (seq j).2
      have hwt_next_eq : way * (seq j).1 + dt = way * (seq (j + 1)).1 := by
        dsimp [dt]; rw [hfst, mul_add_fgbfiSignedDt_eq]
      have hsub : Set.uIcc (way * (seq j).1) (way * (seq j).1 + dt) ⊆ Set.uIcc 0 (way * T) := by
        rw [hwt_next_eq]
        exact Set.uIcc_subset_uIcc (mul_mem_uIcc_of_abs_eq_one hway hj0 hjT)
          (mul_mem_uIcc_of_abs_eq_one hway (hj0.trans ht_le) htNext_leT)
      have hdt_adm : |dt| ≤ ode.stepLength δ (y (way * (seq j).1)) := by
        simpa [dt, hj_eq] using abs_fgbfiSignedDt_le_stepLength ode hδ hjT hway_abs (seq j).2
      have hsnd : (seq (j + 1)).2 = ode.seriesSum (y (way * (seq j).1)) dt := by
        rw [hsucc_pair, fgbfiStepState_def, ← hj_eq]
      refine ⟨hj0.trans ht_le, htNext_leT, ?_⟩
      rw [hsnd, ← hwt_next_eq]
      exact (ode.eq_seriesSum_shift hδ hdt_adm (fun s hs ↦ (hy_deriv s (hsub hs)).mono hsub)).symm
  have hK := hseq K le_rfl
  have hK_ball : (seq K).2 ∈ attractorBall d R :=
    hK.2.2 ▸ hy_ball (way * (seq K).1) (mul_mem_uIcc_of_abs_eq_one hway hK.1 hK.2.1)
  have hsucc : fgbfiSucceeded ode R δ way T ode.seriesSum hδ x₀ = true := by
    by_contra hf; exact hfail_imp (Bool.eq_false_iff.mpr hf) hK_ball
  have hK_time : (seq K).1 = T := (hsucc_iff.mp hsucc).2
  have hlast : (fgbfiTrace ode R δ way T ode.seriesSum hδ x₀).getLast? =
      some (way * T, y (way * T)) := by
    have hlt : K - 1 < (fgbfiTrace ode R δ way T ode.seriesSum hδ x₀).length :=
      Nat.sub_lt hK_pos zero_lt_one
    rw [List.getLast?_eq_getElem?, show (fgbfiTrace ode R δ way T ode.seriesSum hδ x₀).length = K
      from rfl, List.getElem?_eq_getElem hlt]
    congr 1; simp only [htrace, List.getElem_ofFn]
    have hsub1 : K - 1 + 1 = K := Nat.sub_add_cancel hK_pos
    exact Prod.ext (congrArg (way * ·) (by simpa [hsub1] using hK_time))
      (by simpa [hsub1, hK_time] using hK.2.2)
  refine ⟨hsucc, hK_le, fun p hp ↦ ?_, hlast, by rw [hfinal, hK.2.2, hK_time]⟩
  rw [htrace, List.mem_ofFn] at hp; rcases hp with ⟨k, rfl⟩
  exact ⟨(hseq _ k.isLt).2.2, mul_mem_uIcc_of_abs_eq_one hway (hseq _ k.isLt).1 (hseq _ k.isLt).2.1⟩

/-- Exact forward-backward time-reversibility: for any exact ODE solution `y` on `[0, T]` staying
inside `attractorBall d R`, forward FGBFI from `y 0` yields `y T`, and backward FGBFI (`way = -1`)
from `y T` recovers `y 0` identically. -/
theorem fgbfi_exact_forward_backward_return {d : ℕ} (ode : QuadraticODE d) {R δ T : ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ T) {x₀ : Fin d → ℝ} {y : ℝ → (Fin d → ℝ)} (hy0 : y 0 = x₀)
    (hy_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (ode.rhs (y s)) (Set.Icc 0 T) s)
    (hy_ball : ∀ s ∈ Set.Icc 0 T, y s ∈ attractorBall d R) :
    let xFwd := fgbfiFinalState ode R δ 1 T ode.seriesSum hδ x₀
    let xRet := fgbfiFinalState ode R δ (-1) T ode.seriesSum hδ xFwd
    xFwd = y T ∧ xRet = x₀ ∧ fgbfiSucceeded ode R δ 1 T ode.seriesSum hδ x₀ = true ∧
    fgbfiSucceeded ode R δ (-1) T ode.seriesSum hδ xFwd = true := by
  have hfwd := fgbfi_exact_matches_ode_solution ode hδ hT (Or.inl rfl) hy0
    (by simpa [Set.uIcc_of_le hT] using hy_deriv) (by simpa [Set.uIcc_of_le hT] using hy_ball)
  let yb : ℝ → (Fin d → ℝ) := fun s ↦ y (T + s)
  have hyb_deriv : ∀ s ∈ Set.uIcc 0 ((-1) * T),
      HasDerivWithinAt yb (ode.rhs (yb s)) (Set.uIcc 0 ((-1) * T)) s := fun s hs ↦ by
    rw [neg_one_mul, Set.uIcc_of_ge (neg_nonpos.mpr hT)] at hs ⊢
    have hmap : Set.MapsTo (fun u : ℝ ↦ T + u) (Set.Icc (-T) 0) (Set.Icc 0 T) :=
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa only [Function.comp_def, one_smul, yb] using
      (hy_deriv (T + s) (hmap hs)).scomp s ((hasDerivAt_id s).const_add T).hasDerivWithinAt hmap
  have hbwd := fgbfi_exact_matches_ode_solution ode hδ hT (Or.inr rfl) (x₀ := y T) (y := yb)
    (by simp [yb]) hyb_deriv (fun s hs ↦ by
      rw [neg_one_mul, Set.uIcc_of_ge (neg_nonpos.mpr hT)] at hs
      exact hy_ball (T + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  dsimp only
  have hfwd_eq : fgbfiFinalState ode R δ 1 T ode.seriesSum hδ x₀ = y T := by
    simpa only [one_mul] using hfwd.2.2.2.2
  have hbwd_eq : fgbfiFinalState ode R δ (-1) T ode.seriesSum hδ (y T) = x₀ := by
    simpa only [yb, neg_one_mul, add_neg_cancel, hy0] using hbwd.2.2.2.2
  exact ⟨hfwd_eq, hfwd_eq ▸ hbwd_eq, hfwd.1, hfwd_eq ▸ hbwd.1⟩

end ExactTrajectory

end Papers.arxiv_2011_10664
