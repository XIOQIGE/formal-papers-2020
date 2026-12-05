module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Zhao, Hongwei Liu, Zexian Liu, "New
   subspace minimization conjugate gradient methods based on regularization model for
   unconstrained optimization", arXiv:2004.01455 (v1), https://arxiv.org/abs/2004.01455v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Initial Stepsizes and Modified Zhang–Hager Nonmonotone Wolfe Line Search

Formalization in Lean 4 under standard Lean axioms of the initial stepsize selection rules, the
modified Zhang–Hager nonmonotone Wolfe line-search conditions, step-length existence, and basic
monotonicity and step-length lower-bound lemmas from Zhao, Liu, and Liu (`arXiv:2004.01455v1`,
Sections 3.2 and 5).

## Main declarations

- **Quadratic interpolation and initial stepsizes**:
  `Papers.arxiv_2004_01455.quadInterpMin`, `Papers.arxiv_2004_01455.quadInterpMin_isMinOn`,
  `Papers.arxiv_2004_01455.quadInterpMin_pos`, `Papers.arxiv_2004_01455.bb1Step`,
  `Papers.arxiv_2004_01455.bb2Step`, `Papers.arxiv_2004_01455.bb1Step_pos`,
  `Papers.arxiv_2004_01455.bb2Step_pos`, `Papers.arxiv_2004_01455.bb2Step_le_bb1Step`,
  `Papers.arxiv_2004_01455.initialStepSubspace`,
  `Papers.arxiv_2004_01455.initialStepSubspace_pos`,
  `Papers.arxiv_2004_01455.initialStepNegGrad`,
  `Papers.arxiv_2004_01455.initialStepNegGrad_bounds`.
- **Modified Zhang–Hager weight and reference sequences**:
  `Papers.arxiv_2004_01455.zhWindow`, `Papers.arxiv_2004_01455.zhWindow_ge_twenty`,
  `Papers.arxiv_2004_01455.zhWindow_pos`, `Papers.arxiv_2004_01455.zhEta`,
  `Papers.arxiv_2004_01455.zhEta_mem_Icc`,
  `Papers.arxiv_2004_01455.zhEta_le_0999_of_mod_eq_zero`,
  `Papers.arxiv_2004_01455.zhEta_eq_one_of_mod_ne_zero`,
  `Papers.arxiv_2004_01455.zhQCoeffs`, `Papers.arxiv_2004_01455.zhQ`,
  `Papers.arxiv_2004_01455.zhC`, `Papers.arxiv_2004_01455.zhQ_zero`,
  `Papers.arxiv_2004_01455.zhQ_one`, `Papers.arxiv_2004_01455.zhQ_add_two`,
  `Papers.arxiv_2004_01455.zhQ_succ_of_pos`, `Papers.arxiv_2004_01455.zhC_zero`,
  `Papers.arxiv_2004_01455.zhC_one`, `Papers.arxiv_2004_01455.zhC_add_two`,
  `Papers.arxiv_2004_01455.zhC_succ_of_pos`, `Papers.arxiv_2004_01455.zhQ_ge_one`,
  `Papers.arxiv_2004_01455.zhQ_upper_bound`, `Papers.arxiv_2004_01455.zhQ_k1_formula_disproof`.
- **Modified Zhang–Hager Wolfe conditions and existence**:
  `Papers.arxiv_2004_01455.SatisfiesZHArmijo`,
  `Papers.arxiv_2004_01455.SatisfiesZHWolfe`,
  `Papers.arxiv_2004_01455.exists_satisfiesZHWolfe_of_bddBelow`,
  `Papers.arxiv_2004_01455.curvature_pos_of_zhWolfe`.
- **Reference monotonicity, step-size lower bound, and decrease bounds**:
  `Papers.arxiv_2004_01455.lemma5_1_of_descent`,
  `Papers.arxiv_2004_01455.lemma5_1_strict_antitone`, `Papers.arxiv_2004_01455.lemma5_2`,
  `Papers.arxiv_2004_01455.zh_armijo_decrease_step`,
  `Papers.arxiv_2004_01455.zh_ref_decrease_step`,
  `Papers.arxiv_2004_01455.zh_ref_decrease_step_uniform`,
  `Papers.arxiv_2004_01455.zh_ref_decrease_step_zero`,
  `Papers.arxiv_2004_01455.zhLineSearch_half_sq_witness`.

## Source correspondence

- `template.tex` (`arXiv:2004.01455v1`):
  - Section 3.2.1: quadratic interpolation and initial stepsizes for subspace/HS directions and
    the negative-gradient direction (`quadInterpMin`, `bb1Step`, `bb2Step`, `initialStepSubspace`,
    `initialStepNegGrad`).
  - Section 3.2.2: eqs. (1.4)–(1.8) (`zhWindow`, `zhEta`, `zhQCoeffs`, `zhQ`, `zhC`,
    `SatisfiesZHArmijo`, `SatisfiesZHWolfe`, `exists_satisfiesZHWolfe_of_bddBelow`).
  - Section 5: Lemma 5.1 (`lemma5_1_of_descent`, `lemma5_1_strict_antitone`),
    Lemma 5.2 eq. (5.1) (`lemma5_2`), eq. (5.3) (`zh_armijo_decrease_step`), eq. (5.4)
    (`zhQ_upper_bound`), and the reference decrease eq. (5.5)/(80) for `k ≥ 1`
    (`zh_ref_decrease_step`, `zh_ref_decrease_step_uniform`) together with the separate `k = 0`
    initialization bound (`zh_ref_decrease_step_zero`).

## Formalization Notes

- **Section 5, proof of Theorem 5.3 (`arXiv:2004.01455v1`, unnumbered display
  preceding eq. (5.4))**: for `k ≥ 1`, the source writes an exact piecewise formula for
  $Q_{k+1}$ with constant $\eta$ that reads
  $1 + \bmod(k, l) + (l + 1)\sum_{i=1}^{\lfloor k/l\rfloor} \eta^i$ when $\bmod(k, l) \ne 0$.
  Already at $l = 20$ and $k = 1$ (`zhQ_k1_formula_disproof`), the modified update rules
  (1.6)–(1.8) give $Q_1 = 2$ and $\eta_1 = 1$, hence $Q_2 = 3$, whereas the displayed formula
  evaluates to $1 + 1 + 21 \cdot 0 = 2 \ne 3$; moreover, in general $\eta_k$ varies dynamically
  with $k$ at multiples of $l$ rather than remaining a single constant $\eta$. The resulting
  upper bound `eq:5.4` (`zhQ_upper_bound`) nonetheless holds for all `k` with the upper threshold
  $\eta_{\max} = 0.999$.
-/

@[expose] public section

namespace Papers.arxiv_2004_01455

open Filter Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### Section 1: Quadratic Interpolation and Initial Stepsizes -/

section InitialStepsize

/-- Unique stationary point of the quadratic interpolant matching `φ(0) = φ0`, `φ'(0) = φ0'`, and
`φ(b) = φb`: `-(b ^ 2 * φ0') / (2 * (φb - φ0 - b * φ0'))`. -/
noncomputable def quadInterpMin (φ0 φ0' b φb : ℝ) : ℝ :=
  -(b ^ 2 * φ0') / (2 * (φb - φ0 - b * φ0'))

theorem quadInterpMin_def (φ0 φ0' b φb : ℝ) :
    quadInterpMin φ0 φ0' b φb = -(b ^ 2 * φ0') / (2 * (φb - φ0 - b * φ0')) := rfl

/-- When `0 < b` and the curvature numerator `φb - φ0 - b * φ0'` is positive,
`quadInterpMin φ0 φ0' b φb` is the unique global minimizer on `ℝ` of the quadratic interpolant
`α ↦ φ0 + φ0' * α + ((φb - φ0 - b * φ0') / b ^ 2) * α ^ 2`, and is strictly positive when
`φ0' < 0`. -/
theorem quadInterpMin_isMinOn {φ0 φ0' b φb : ℝ}
    (hb : 0 < b) (hcurv : 0 < φb - φ0 - b * φ0') :
    IsMinOn (fun α : ℝ ↦ φ0 + φ0' * α + ((φb - φ0 - b * φ0') / b ^ 2) * α ^ 2)
        Set.univ (quadInterpMin φ0 φ0' b φb) ∧
      (∀ α : ℝ,
        IsMinOn (fun t : ℝ ↦ φ0 + φ0' * t + ((φb - φ0 - b * φ0') / b ^ 2) * t ^ 2)
          Set.univ α → α = quadInterpMin φ0 φ0' b φb) ∧
      (φ0' < 0 → 0 < quadInterpMin φ0 φ0' b φb) := by
  let q : ℝ → ℝ := fun α ↦ φ0 + φ0' * α + ((φb - φ0 - b * φ0') / b ^ 2) * α ^ 2
  let αstar : ℝ := quadInterpMin φ0 φ0' b φb
  let c : ℝ := (φb - φ0 - b * φ0') / b ^ 2
  have hc_pos : 0 < c := div_pos hcurv (sq_pos_of_pos hb)
  have hlin_zero : φ0' + 2 * c * αstar = 0 := by
    let u : ℝ := φb - φ0 - b * φ0'
    have hu : u ≠ 0 := hcurv.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    change φ0' + 2 * (u / b ^ 2) * (-(b ^ 2 * φ0') / (2 * u)) = 0
    field_simp [hb_ne, hu]
    ring
  have hdiff : ∀ α : ℝ, q α - q αstar = c * (α - αstar) ^ 2 := by
    intro α
    have hid : q α - q αstar - c * (α - αstar) ^ 2 = (φ0' + 2 * c * αstar) * (α - αstar) := by
      dsimp only [q, c]
      ring
    rw [hlin_zero, zero_mul] at hid
    linarith
  have hmin : IsMinOn q Set.univ αstar := by
    intro α _
    change q αstar ≤ q α
    have hnn : 0 ≤ c * (α - αstar) ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
    linarith [hdiff α]
  have huniq : ∀ α : ℝ, IsMinOn q Set.univ α → α = αstar := by
    intro α hα
    have hle : q α ≤ q αstar := hα (Set.mem_univ αstar)
    have hsq_le : c * (α - αstar) ^ 2 ≤ 0 := by
      have hd := hdiff α
      linarith
    have hsq_nonpos : (α - αstar) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le hc_pos
    have hsq_zero : (α - αstar) ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hpos : φ0' < 0 → 0 < αstar := fun hneg ↦ by
    dsimp only [αstar, quadInterpMin]
    have hnum : 0 < -(b ^ 2 * φ0') := by nlinarith [sq_pos_of_pos hb]
    exact div_pos hnum (by linarith)
  exact ⟨hmin, huniq, hpos⟩

/-- Strict positivity of `quadInterpMin φ0 φ0' b φb` when `0 < b`, `0 < φb - φ0 - b * φ0'`, and
`φ0' < 0`. -/
theorem quadInterpMin_pos {φ0 φ0' b φb : ℝ}
    (hb : 0 < b) (hcurv : 0 < φb - φ0 - b * φ0') (hneg : φ0' < 0) :
    0 < quadInterpMin φ0 φ0' b φb :=
  (quadInterpMin_isMinOn hb hcurv).2.2 hneg

section HilbertStepsize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First Barzilai–Borwein stepsize `‖s‖ ^ 2 / ⟪s, y⟫_ℝ`. -/
noncomputable def bb1Step (s y : E) : ℝ := ‖s‖ ^ 2 / ⟪s, y⟫_ℝ

theorem bb1Step_def (s y : E) : bb1Step s y = ‖s‖ ^ 2 / ⟪s, y⟫_ℝ := rfl

/-- Second Barzilai–Borwein stepsize `⟪s, y⟫_ℝ / ‖y‖ ^ 2`. -/
noncomputable def bb2Step (s y : E) : ℝ := ⟪s, y⟫_ℝ / ‖y‖ ^ 2

theorem bb2Step_def (s y : E) : bb2Step s y = ⟪s, y⟫_ℝ / ‖y‖ ^ 2 := rfl

/-- Positivity of `bb1Step s y` whenever `0 < ⟪s, y⟫_ℝ`. -/
theorem bb1Step_pos {s y : E} (hsy : 0 < ⟪s, y⟫_ℝ) : 0 < bb1Step s y := by
  have hs : s ≠ 0 := by
    intro hs0
    rw [hs0, inner_zero_left] at hsy
    exact lt_irrefl 0 hsy
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hs)) hsy

/-- Positivity of `bb2Step s y` whenever `0 < ⟪s, y⟫_ℝ`. -/
theorem bb2Step_pos {s y : E} (hsy : 0 < ⟪s, y⟫_ℝ) : 0 < bb2Step s y := by
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0, inner_zero_right] at hsy
    exact lt_irrefl 0 hsy
  exact div_pos hsy (sq_pos_of_pos (norm_pos_iff.mpr hy))

/-- Cauchy–Schwarz ordering `bb2Step s y ≤ bb1Step s y` whenever `0 < ⟪s, y⟫_ℝ`. -/
theorem bb2Step_le_bb1Step {s y : E} (hsy : 0 < ⟪s, y⟫_ℝ) : bb2Step s y ≤ bb1Step s y := by
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0, inner_zero_right] at hsy
    exact lt_irrefl 0 hsy
  have hy_sq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  rw [bb2Step_def, bb1Step_def, div_le_div_iff₀ hy_sq hsy]
  have hcs := abs_real_inner_le_norm s y
  have hsq : ⟪s, y⟫_ℝ ^ 2 ≤ (‖s‖ * ‖y‖) ^ 2 := by
    rw [← sq_abs ⟪s, y⟫_ℝ]
    exact sq_le_sq' (by linarith [abs_nonneg ⟪s, y⟫_ℝ, hcs]) hcs
  nlinarith

/-- Initial stepsize rule for the subspace and Hestenes–Stiefel search directions: when `cond32`
holds and the quadratic-interpolant minimizer `αbar` at `b = 1` is strictly positive, clamp `αbar`
to `[lamMin, lamMax]`; otherwise take `1`. -/
noncomputable def initialStepSubspace (φ0 φ0' φ1 : ℝ) (cond32 : Bool)
    (lamMin lamMax : ℝ) : ℝ :=
  let αbar := quadInterpMin φ0 φ0' 1 φ1
  if cond32 = true ∧ 0 < αbar then min (max αbar lamMin) lamMax else 1

theorem initialStepSubspace_def (φ0 φ0' φ1 : ℝ) (cond32 : Bool) (lamMin lamMax : ℝ) :
    initialStepSubspace φ0 φ0' φ1 cond32 lamMin lamMax =
      let αbar := quadInterpMin φ0 φ0' 1 φ1
      if cond32 = true ∧ 0 < αbar then min (max αbar lamMin) lamMax else 1 := rfl

/-- Positivity of `initialStepSubspace` whenever `0 < lamMin ≤ lamMax`. -/
theorem initialStepSubspace_pos (φ0 φ0' φ1 : ℝ) (cond32 : Bool) {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    0 < initialStepSubspace φ0 φ0' φ1 cond32 lamMin lamMax := by
  rw [initialStepSubspace_def]
  dsimp only
  split_ifs
  · exact lt_of_lt_of_le hmin (le_min (le_max_right _ _) hle)
  · exact one_pos

/-- Initial stepsize rule for the negative-gradient search direction: forms the adaptive scaled
Barzilai–Borwein step `αbarbar` clamped to `[lamMin, lamMax]`, and accepts the clamped quadratic
interpolation step at `αbarbar` when `cond32`, `prevNotNegGrad`, `‖g‖ ^ 2 ≤ 1`, and
`0 < αtildetilde` hold. -/
noncomputable def initialStepNegGrad (n numgra : ℕ) (f : E → ℝ) (x d g s y : E)
    (cond32 prevNotNegGrad : Bool) (lamMin lamMax : ℝ) : ℝ :=
  let lamK : ℝ := if 10 < n ∧ 12 < numgra then (0.999 : ℝ) else 1
  let bb := if 0 < ⟪g, s⟫_ℝ then bb2Step s y else bb1Step s y
  let αbarbar := max (min (lamK * bb) lamMax) lamMin
  let αtildetilde := quadInterpMin (f x) ⟪g, d⟫_ℝ αbarbar (f (x + αbarbar • d))
  if cond32 = true ∧ prevNotNegGrad = true ∧ ‖g‖ ^ 2 ≤ 1 ∧ 0 < αtildetilde then
    min (max αtildetilde lamMin) lamMax
  else
    αbarbar

theorem initialStepNegGrad_def (n numgra : ℕ) (f : E → ℝ) (x d g s y : E)
    (cond32 prevNotNegGrad : Bool) (lamMin lamMax : ℝ) :
    initialStepNegGrad n numgra f x d g s y cond32 prevNotNegGrad lamMin lamMax =
      let lamK : ℝ := if 10 < n ∧ 12 < numgra then (0.999 : ℝ) else 1
      let bb := if 0 < ⟪g, s⟫_ℝ then bb2Step s y else bb1Step s y
      let αbarbar := max (min (lamK * bb) lamMax) lamMin
      let αtildetilde := quadInterpMin (f x) ⟪g, d⟫_ℝ αbarbar (f (x + αbarbar • d))
      if cond32 = true ∧ prevNotNegGrad = true ∧ ‖g‖ ^ 2 ≤ 1 ∧ 0 < αtildetilde then
        min (max αtildetilde lamMin) lamMax
      else
        αbarbar := rfl

/-- Bounds `lamMin ≤ α₀ ≤ lamMax` and strict positivity `0 < α₀` for `initialStepNegGrad`
whenever `0 < lamMin ≤ lamMax`. -/
theorem initialStepNegGrad_bounds (n numgra : ℕ) (f : E → ℝ) (x d g s y : E)
    (cond32 prevNotNegGrad : Bool) {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    lamMin ≤ initialStepNegGrad n numgra f x d g s y cond32 prevNotNegGrad lamMin lamMax ∧
      initialStepNegGrad n numgra f x d g s y cond32 prevNotNegGrad lamMin lamMax ≤ lamMax ∧
      0 < initialStepNegGrad n numgra f x d g s y cond32 prevNotNegGrad lamMin lamMax := by
  rw [initialStepNegGrad_def]
  dsimp only
  split_ifs
  all_goals
    first
    | exact ⟨le_min (le_max_right _ _) hle, min_le_right _ _,
        lt_of_lt_of_le hmin (le_min (le_max_right _ _) hle)⟩
    | exact ⟨le_max_right _ _, max_le (min_le_right _ _) hle,
        lt_of_lt_of_le hmin (le_max_right _ _)⟩

end HilbertStepsize

end InitialStepsize

/-! ### Section 2: Modified Zhang–Hager Weights, Reference Sequence, and Q-Bound -/

section ModifiedZHSequence

/-- Periodic reset window `l = max 20 n` in the modified Zhang–Hager line search. -/
def zhWindow (n : ℕ) : ℕ := max 20 n

theorem zhWindow_def (n : ℕ) : zhWindow n = max 20 n := rfl

theorem zhWindow_ge_twenty (n : ℕ) : 20 ≤ zhWindow n := le_max_left 20 n

theorem zhWindow_pos (n : ℕ) : 0 < zhWindow n :=
  lt_of_lt_of_le (by norm_num) (zhWindow_ge_twenty n)

/-- Dynamic Zhang–Hager weight `η_k`: `1` unless `k ≥ 1` and `k % l = 0`, in which case it drops
to `0.7` when `0.999 * |C_k| < C_k - f_{k+1}` and otherwise takes `0.999`. -/
noncomputable def zhEta (l k : ℕ) (Ck fkSucc : ℝ) : ℝ :=
  if k = 0 then 1
  else if k % l = 0 then
    (if (0.999 : ℝ) * |Ck| < Ck - fkSucc then (0.7 : ℝ) else (0.999 : ℝ))
  else 1

theorem zhEta_def (l k : ℕ) (Ck fkSucc : ℝ) :
    zhEta l k Ck fkSucc =
      if k = 0 then 1
      else if k % l = 0 then
        (if (0.999 : ℝ) * |Ck| < Ck - fkSucc then (0.7 : ℝ) else (0.999 : ℝ))
      else 1 := rfl

/-- Every dynamic weight `zhEta l k Ck fkSucc` lies in `[0.7, 1]`. -/
theorem zhEta_mem_Icc (l k : ℕ) (Ck fkSucc : ℝ) :
    zhEta l k Ck fkSucc ∈ Set.Icc (0.7 : ℝ) 1 := by
  rw [zhEta_def]
  split_ifs <;> constructor <;> norm_num

/-- At periodic indices `k ≥ 1` with `k % l = 0`, `zhEta l k Ck fkSucc ≤ 0.999`. -/
theorem zhEta_le_0999_of_mod_eq_zero {l k : ℕ} (hk : 1 ≤ k) (hmod : k % l = 0)
    (Ck fkSucc : ℝ) :
    zhEta l k Ck fkSucc ≤ (0.999 : ℝ) := by
  have hne : k ≠ 0 := by omega
  simp only [zhEta_def, hne, hmod, ↓reduceIte]
  split_ifs <;> norm_num

/-- At non-periodic indices `k ≥ 1` with `k % l ≠ 0`, `zhEta l k Ck fkSucc = 1`. -/
theorem zhEta_eq_one_of_mod_ne_zero {l k : ℕ} (hk : 1 ≤ k) (hmod : k % l ≠ 0)
    (Ck fkSucc : ℝ) :
    zhEta l k Ck fkSucc = 1 := by
  have hne : k ≠ 0 := by omega
  simp only [zhEta_def, hne, hmod, ↓reduceIte]

/-- Coupled state `(Q_k, C_k)` of the modified Zhang–Hager reference sequence:
`(Q_0, C_0) = (1, fSeq 0)`, `(Q_1, C_1) = (2, min (fSeq 0) (fSeq 1 + 1))`, and for `k = n + 1 ≥ 1`,
`Q_{k+1} = η_k Q_k + 1` and `C_{k+1} = (η_k Q_k C_k + fSeq (k + 1)) / Q_{k+1}`. -/
noncomputable def zhQCoeffs (l : ℕ) (fSeq : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, fSeq 0)
  | 1 => (2, min (fSeq 0) (fSeq 1 + 1))
  | n + 2 =>
    let prev := zhQCoeffs l fSeq (n + 1)
    let η := zhEta l (n + 1) prev.2 (fSeq (n + 2))
    let Q' := η * prev.1 + 1
    (Q', (η * prev.1 * prev.2 + fSeq (n + 2)) / Q')

/-- Weight denominator `Q_k` of the modified Zhang–Hager reference sequence. -/
noncomputable def zhQ (l : ℕ) (fSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  (zhQCoeffs l fSeq k).1

/-- Nonmonotone reference value `C_k` of the modified Zhang–Hager sequence. -/
noncomputable def zhC (l : ℕ) (fSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  (zhQCoeffs l fSeq k).2

theorem zhQ_def (l : ℕ) (fSeq : ℕ → ℝ) (k : ℕ) : zhQ l fSeq k = (zhQCoeffs l fSeq k).1 := rfl

theorem zhC_def (l : ℕ) (fSeq : ℕ → ℝ) (k : ℕ) : zhC l fSeq k = (zhQCoeffs l fSeq k).2 := rfl

@[simp, grind =]
theorem zhQ_zero (l : ℕ) (fSeq : ℕ → ℝ) : zhQ l fSeq 0 = 1 := rfl

@[simp, grind =]
theorem zhQ_one (l : ℕ) (fSeq : ℕ → ℝ) : zhQ l fSeq 1 = 2 := rfl

@[simp, grind =]
theorem zhQ_add_two (l : ℕ) (fSeq : ℕ → ℝ) (n : ℕ) :
    zhQ l fSeq (n + 2) =
      zhEta l (n + 1) (zhC l fSeq (n + 1)) (fSeq (n + 2)) * zhQ l fSeq (n + 1) + 1 := rfl

theorem zhQ_succ_of_pos (l : ℕ) (fSeq : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    zhQ l fSeq (k + 1) =
      zhEta l k (zhC l fSeq k) (fSeq (k + 1)) * zhQ l fSeq k + 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨n, rfl⟩
  exact zhQ_add_two l fSeq n

@[simp, grind =]
theorem zhC_zero (l : ℕ) (fSeq : ℕ → ℝ) : zhC l fSeq 0 = fSeq 0 := rfl

@[simp, grind =]
theorem zhC_one (l : ℕ) (fSeq : ℕ → ℝ) : zhC l fSeq 1 = min (fSeq 0) (fSeq 1 + 1) := rfl

@[simp, grind =]
theorem zhC_add_two (l : ℕ) (fSeq : ℕ → ℝ) (n : ℕ) :
    zhC l fSeq (n + 2) =
      (zhEta l (n + 1) (zhC l fSeq (n + 1)) (fSeq (n + 2)) * zhQ l fSeq (n + 1) *
        zhC l fSeq (n + 1) + fSeq (n + 2)) / zhQ l fSeq (n + 2) := rfl

theorem zhC_succ_of_pos (l : ℕ) (fSeq : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    zhC l fSeq (k + 1) =
      (zhEta l k (zhC l fSeq k) (fSeq (k + 1)) * zhQ l fSeq k * zhC l fSeq k + fSeq (k + 1)) /
        zhQ l fSeq (k + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨n, rfl⟩
  exact zhC_add_two l fSeq n

/-- Every `zhQ l fSeq k` satisfies `1 ≤ zhQ l fSeq k`. -/
theorem zhQ_ge_one (l : ℕ) (fSeq : ℕ → ℝ) : ∀ k : ℕ, 1 ≤ zhQ l fSeq k
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [zhQ_add_two]
    have hη : 0 ≤ zhEta l (n + 1) (zhC l fSeq (n + 1)) (fSeq (n + 2)) :=
      le_trans (by norm_num) (zhEta_mem_Icc _ _ _ _).1
    have hQ : 1 ≤ zhQ l fSeq (n + 1) := zhQ_ge_one l fSeq (n + 1)
    nlinarith

private lemma zhQ_eq_succ_of_le {l : ℕ} (fSeq : ℕ → ℝ) :
    ∀ r : ℕ, 1 ≤ r → r ≤ l → zhQ l fSeq r = (r : ℝ) + 1
  | 0, h1, _ => by omega
  | 1, _, _ => by simp; norm_num
  | n + 2, _, hle => by
    have hn1 : 1 ≤ n + 1 := by omega
    have hn_lt : n + 1 < l := by omega
    have hih := zhQ_eq_succ_of_le fSeq (n + 1) hn1 hn_lt.le
    have hmod : (n + 1) % l ≠ 0 := by
      rw [Nat.mod_eq_of_lt hn_lt]
      omega
    rw [zhQ_add_two, zhEta_eq_one_of_mod_ne_zero hn1 hmod, one_mul, hih]
    push_cast
    ring

private lemma zhQ_mul_add_le {l : ℕ} (hl : 0 < l) (fSeq : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∀ r : ℕ, 1 ≤ r → r ≤ l → zhQ l fSeq (m * l + r) ≤ (0.999 : ℝ) * zhQ l fSeq (m * l) + r
  | 0, h1, _ => by omega
  | 1, _, _ => by
    have hml : 0 < m * l := Nat.mul_pos hm hl
    rw [zhQ_succ_of_pos l fSeq hml]
    have hη := zhEta_le_0999_of_mod_eq_zero hml (Nat.mul_mod_left m l) (zhC l fSeq (m * l))
      (fSeq (m * l + 1))
    have hQ : 0 ≤ zhQ l fSeq (m * l) := le_trans zero_le_one (zhQ_ge_one l fSeq (m * l))
    have hmul := mul_le_mul_of_nonneg_right hη hQ
    push_cast
    linarith
  | r + 2, _, hle => by
    have hr1 : 1 ≤ r + 1 := by omega
    have hr_lt : r + 1 < l := by omega
    have hih := zhQ_mul_add_le hl fSeq hm (r + 1) hr1 hr_lt.le
    have hk_pos : 0 < m * l + (r + 1) := by omega
    have hmod : (m * l + (r + 1)) % l ≠ 0 := by
      rw [mul_comm m l, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      omega
    have hsucc : m * l + (r + 2) = (m * l + (r + 1)) + 1 := by omega
    rw [hsucc, zhQ_succ_of_pos l fSeq hk_pos, zhEta_eq_one_of_mod_ne_zero hk_pos hmod, one_mul]
    push_cast at hih ⊢
    linarith

private lemma zhQ_mul_le_geom {l : ℕ} (hl : 0 < l) (fSeq : ℕ → ℝ) :
    ∀ m : ℕ, 1 ≤ m → zhQ l fSeq (m * l) ≤ ((l : ℝ) + 1) * ∑ i ∈ Finset.range m, (0.999 : ℝ) ^ i
  | 0, h => by omega
  | 1, _ => by
    rw [one_mul, zhQ_eq_succ_of_le fSeq l hl le_rfl]
    simp
  | m + 2, _ => by
    have hm1 : 1 ≤ m + 1 := by omega
    have hih := zhQ_mul_le_geom hl fSeq (m + 1) hm1
    have hstep := zhQ_mul_add_le hl fSeq hm1 l hl le_rfl
    have hmul_eq : (m + 2) * l = (m + 1) * l + l := by ring
    rw [hmul_eq]
    have h1 : zhQ l fSeq ((m + 1) * l + l) ≤
        (0.999 : ℝ) * (((l : ℝ) + 1) * ∑ i ∈ Finset.range (m + 1), (0.999 : ℝ) ^ i) +
          ((l : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℝ) ≤ 0.999)
      linarith
    have hgeom : (0.999 : ℝ) * ∑ i ∈ Finset.range (m + 1), (0.999 : ℝ) ^ i + 1 =
        ∑ i ∈ Finset.range (m + 2), (0.999 : ℝ) ^ i := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [Finset.mul_sum]
      have hpow : ∀ i : ℕ, (0.999 : ℝ) * (0.999 : ℝ) ^ i = (0.999 : ℝ) ^ (i + 1) := fun i ↦ by
        rw [pow_succ']
      simp only [hpow, pow_zero]
    have hsum : (0.999 : ℝ) * (((l : ℝ) + 1) * ∑ i ∈ Finset.range (m + 1), (0.999 : ℝ) ^ i) +
          ((l : ℝ) + 1) =
        ((l : ℝ) + 1) * ∑ i ∈ Finset.range (m + 2), (0.999 : ℝ) ^ i := by
      rw [← hgeom]
      ring
    exact h1.trans_eq hsum

private lemma geom_sum_0999_le (m : ℕ) :
    ∑ i ∈ Finset.range m, (0.999 : ℝ) ^ i ≤ 1 / (1 - (0.999 : ℝ)) := by
  have hmul : (1 - (0.999 : ℝ)) * ∑ i ∈ Finset.range m, (0.999 : ℝ) ^ i =
      1 - (0.999 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      ring
  have hle : (1 - (0.999 : ℝ)) * ∑ i ∈ Finset.range m, (0.999 : ℝ) ^ i ≤ 1 := by
    rw [hmul]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.999) m]
  exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 1 - 0.999)).mpr hle

/-- Global upper bound `zhQ l fSeq k ≤ 1 + (l + 1) / (1 - 0.999)` for all `k` whenever `0 < l`. -/
theorem zhQ_upper_bound {l : ℕ} (hl : 0 < l) (fSeq : ℕ → ℝ) (k : ℕ) :
    zhQ l fSeq k ≤ 1 + ((l : ℝ) + 1) / (1 - (0.999 : ℝ)) := by
  have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hbound_pos : (0 : ℝ) < ((l : ℝ) + 1) / (1 - (0.999 : ℝ)) :=
    div_pos hl1_pos (by norm_num)
  have hdiv_ge : (l : ℝ) + 1 ≤ ((l : ℝ) + 1) / (1 - (0.999 : ℝ)) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 0.999)]
    linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [zhQ_zero]
    linarith
  · have hk_eq : k = (k / l) * l + k % l := by
      have h := Nat.div_add_mod k l
      rw [mul_comm] at h
      exact h.symm
    have hr_lt : k % l < l := Nat.mod_lt k hl
    rcases Nat.eq_zero_or_pos (k / l) with hm0 | hm_pos
    · have hk_le : k ≤ l := by
        rw [hk_eq, hm0, zero_mul, zero_add]
        exact hr_lt.le
      rw [zhQ_eq_succ_of_le fSeq k hk_pos hk_le]
      have hk_real : (k : ℝ) ≤ l := by exact_mod_cast hk_le
      linarith
    · have hm_mul_le : zhQ l fSeq ((k / l) * l) ≤ ((l : ℝ) + 1) / (1 - (0.999 : ℝ)) := by
        have h1 := zhQ_mul_le_geom hl fSeq (k / l) hm_pos
        have h2 := mul_le_mul_of_nonneg_left (geom_sum_0999_le (k / l)) hl1_pos.le
        rw [mul_one_div] at h2
        exact h1.trans h2
      rcases Nat.eq_zero_or_pos (k % l) with hr0 | hr_pos
      · have hkm : k = (k / l) * l := by
          calc
            k = (k / l) * l + k % l := hk_eq
            _ = (k / l) * l := by rw [hr0, add_zero]
        rw [hkm]
        linarith
      · have hstep := zhQ_mul_add_le hl fSeq hm_pos (k % l) hr_pos hr_lt.le
        rw [hk_eq]
        have hr_le_real : ((k % l : ℕ) : ℝ) ≤ (l : ℝ) + 1 := by
          have : ((k % l : ℕ) : ℝ) ≤ l := by exact_mod_cast hr_lt.le
          linarith
        have hcomb : zhQ l fSeq ((k / l) * l + k % l) ≤
            (0.999 : ℝ) * (((l : ℝ) + 1) / (1 - (0.999 : ℝ))) + ((l : ℝ) + 1) := by
          have hmul := mul_le_mul_of_nonneg_left hm_mul_le (by norm_num : (0 : ℝ) ≤ 0.999)
          linarith
        have hid : (0.999 : ℝ) * (((l : ℝ) + 1) / (1 - (0.999 : ℝ))) + ((l : ℝ) + 1) =
            ((l : ℝ) + 1) / (1 - (0.999 : ℝ)) := by
          field_simp
          ring
        linarith [hcomb.trans_eq hid]

/-- Counterexample witnessing the off-by-one discrepancy in the unnumbered piecewise formula for
`Q_{k+1}` in the source proof: for `l = 20`, `k = 1`, and `fSeq = fun _ ↦ 0`, `zhQ 20 fSeq 2 = 3`,
whereas `1 + (1 % 20 : ℕ) + (20 + 1) * ∑ i ∈ Finset.Icc 1 (1 / 20), 0.999 ^ i = 2 ≠ 3`. -/
theorem zhQ_k1_formula_disproof :
    let l : ℕ := 20
    let k : ℕ := 1
    let fSeq : ℕ → ℝ := fun _ ↦ 0
    zhQ l fSeq (k + 1) = 3 ∧
      (1 : ℝ) + ((k % l : ℕ) : ℝ) +
        ((l : ℝ) + 1) * ∑ i ∈ Finset.Icc 1 (k / l), (0.999 : ℝ) ^ i = 2 ∧
      (2 : ℝ) ≠ 3 := by
  dsimp only
  refine ⟨?_, ?_, by norm_num⟩
  · have hmod : (1 : ℕ) % 20 ≠ 0 := by norm_num
    rw [zhQ_succ_of_pos 20 (fun _ ↦ (0 : ℝ)) (by norm_num),
      zhEta_eq_one_of_mod_ne_zero le_rfl hmod, zhQ_one]
    norm_num
  · have hdiv : (1 : ℕ) / 20 = 0 := by norm_num
    have hmod : (1 : ℕ) % 20 = 1 := by norm_num
    rw [hdiv, hmod]
    simp
    norm_num

end ModifiedZHSequence

/-! ### Section 3: Modified Zhang–Hager Wolfe Line-Search Conditions and Step Existence -/

section ZHWolfe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Modified Zhang–Hager Armijo sufficient-decrease condition with reference value `C` and
parameter `δ`: `0 < α` and `f (x + α • d) ≤ C + δ * α * ⟪∇ f x, d⟫_ℝ`. -/
def SatisfiesZHArmijo (f : E → ℝ) (C δ α : ℝ) (x d : E) : Prop :=
  0 < α ∧ f (x + α • d) ≤ C + δ * α * ⟪∇ f x, d⟫_ℝ

theorem satisfiesZHArmijo_def (f : E → ℝ) (C δ α : ℝ) (x d : E) :
    SatisfiesZHArmijo f C δ α x d =
      (0 < α ∧ f (x + α • d) ≤ C + δ * α * ⟪∇ f x, d⟫_ℝ) := rfl

@[simp, grind =]
theorem satisfiesZHArmijo_iff (f : E → ℝ) (C δ α : ℝ) (x d : E) :
    SatisfiesZHArmijo f C δ α x d ↔
      0 < α ∧ f (x + α • d) ≤ C + δ * α * ⟪∇ f x, d⟫_ℝ := Iff.rfl

/-- Modified Zhang–Hager weak Wolfe line-search conditions with reference value `C` and
parameters `(δ, σ)`. -/
def SatisfiesZHWolfe (f : E → ℝ) (C δ σ α : ℝ) (x d : E) : Prop :=
  SatisfiesZHArmijo f C δ α x d ∧ σ * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f (x + α • d), d⟫_ℝ

theorem satisfiesZHWolfe_def (f : E → ℝ) (C δ σ α : ℝ) (x d : E) :
    SatisfiesZHWolfe f C δ σ α x d =
      (SatisfiesZHArmijo f C δ α x d ∧ σ * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f (x + α • d), d⟫_ℝ) := rfl

@[simp, grind =]
theorem satisfiesZHWolfe_iff (f : E → ℝ) (C δ σ α : ℝ) (x d : E) :
    SatisfiesZHWolfe f C δ σ α x d ↔
      0 < α ∧ f (x + α • d) ≤ C + δ * α * ⟪∇ f x, d⟫_ℝ ∧
        σ * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f (x + α • d), d⟫_ℝ := by
  rw [satisfiesZHWolfe_def, satisfiesZHArmijo_def, and_assoc]

theorem SatisfiesZHArmijo.pos {f : E → ℝ} {C δ α : ℝ} {x d : E}
    (h : SatisfiesZHArmijo f C δ α x d) : 0 < α := h.1

theorem SatisfiesZHArmijo.armijo_le {f : E → ℝ} {C δ α : ℝ} {x d : E}
    (h : SatisfiesZHArmijo f C δ α x d) : f (x + α • d) ≤ C + δ * α * ⟪∇ f x, d⟫_ℝ := h.2

theorem SatisfiesZHWolfe.satisfiesZHArmijo {f : E → ℝ} {C δ σ α : ℝ} {x d : E}
    (h : SatisfiesZHWolfe f C δ σ α x d) : SatisfiesZHArmijo f C δ α x d := h.1

theorem SatisfiesZHWolfe.pos {f : E → ℝ} {C δ σ α : ℝ} {x d : E}
    (h : SatisfiesZHWolfe f C δ σ α x d) : 0 < α := h.1.1

theorem SatisfiesZHWolfe.armijo_le {f : E → ℝ} {C δ σ α : ℝ} {x d : E}
    (h : SatisfiesZHWolfe f C δ σ α x d) : f (x + α • d) ≤ C + δ * α * ⟪∇ f x, d⟫_ℝ := h.1.2

theorem SatisfiesZHWolfe.curvature_le {f : E → ℝ} {C δ σ α : ℝ} {x d : E}
    (h : SatisfiesZHWolfe f C δ σ α x d) :
    σ * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f (x + α • d), d⟫_ℝ := h.2

/-- Step-length existence for the modified Zhang–Hager Wolfe conditions along any directional ray
bounded below whenever `f x ≤ C`, `⟪∇ f x, d⟫_ℝ < 0`, and `0 < δ < σ < 1`. -/
theorem exists_satisfiesZHWolfe_of_bddBelow {f : E → ℝ} {C δ σ : ℝ} {x d : E}
    (hδ : 0 < δ) (hδσ : δ < σ) (hσ : σ < 1)
    (hf : Differentiable ℝ f)
    (hbdd : BddBelow (Set.range (fun t : ℝ ↦ f (x + t • d))))
    (hfx : f x ≤ C) (hdesc : ⟪∇ f x, d⟫_ℝ < 0) :
    ∃ α > 0, SatisfiesZHWolfe f C δ σ α x d := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • d)
  have hφ_diff : Differentiable ℝ φ :=
    hf.comp ((differentiable_const x).add (differentiable_id.smul_const d))
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := hφ_diff.continuous.continuousOn
  have hφ_bdd : BddBelow (φ '' Set.Ici 0) := hbdd.mono (Set.image_subset_range _ _)
  have hd0 : HasDerivAt φ ⟪∇ f x, d⟫_ℝ 0 := by
    simpa using Optimization.hasDerivAt_line_eq_inner_gradient (x := x) (d := d) (t := 0)
      (by simpa using hf x)
  have hderiv_neg : deriv φ 0 < 0 := by rwa [hd0.deriv]
  obtain ⟨α, hα_pos, hww⟩ := Optimization.exists_satisfiesWeakWolfe_of_bddBelow hφ_cont
    (hφ_diff 0) (fun t _ ↦ hφ_diff t) hφ_bdd hderiv_neg hδ (hδσ.trans hσ) hδσ.le
  rw [Optimization.satisfiesWeakWolfe_line_iff (hf x) (hf (x + α • d))] at hww
  refine ⟨α, hα_pos, ?_⟩
  rw [satisfiesZHWolfe_iff]
  exact ⟨hww.1, hww.2.1.trans (by linarith), hww.2.2⟩

/-- Weak Wolfe curvature and strict descent `⟪∇ f x, d⟫_ℝ < 0` with `σ < 1` yield strict
curvature positivity `0 < ⟪∇ f (x + α • d) - ∇ f x, d⟫_ℝ`. -/
theorem curvature_pos_of_zhWolfe {f : E → ℝ} {σ α : ℝ} {x d : E}
    (hσ : σ < 1) (hdesc : ⟪∇ f x, d⟫_ℝ < 0)
    (hcurv : σ * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f (x + α • d), d⟫_ℝ) :
    0 < ⟪∇ f (x + α • d) - ∇ f x, d⟫_ℝ := by
  rw [inner_sub_left]
  have hpos : 0 < (1 - σ) * (-⟪∇ f x, d⟫_ℝ) := mul_pos (sub_pos.mpr hσ) (neg_pos.mpr hdesc)
  linarith

end ZHWolfe

/-! ### Section 4: Reference Monotonicity, Step-Length Lower Bound, and Decrease Bounds -/

section ConvergenceLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Objective dominance `f (x k) ≤ C k`, nonincreasing reference sequence `Antitone C`, and
sublevel-set invariance along any descent trajectory satisfying the modified Zhang–Hager Armijo
condition. -/
theorem lemma5_1_of_descent {f : E → ℝ} {x d : ℕ → E} {α : ℕ → ℝ} {l : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hα : ∀ k, 0 < α k)
    (hstep : ∀ k, x (k + 1) = x k + α k • d k)
    (hdesc : ∀ k, ⟪∇ f (x k), d k⟫_ℝ ≤ 0)
    (harm : ∀ k, SatisfiesZHArmijo f (zhC l (fun j ↦ f (x j)) k) δ (α k) (x k) (d k)) :
    (∀ k, f (x k) ≤ zhC l (fun j ↦ f (x j)) k) ∧
      Antitone (fun k ↦ zhC l (fun j ↦ f (x j)) k) ∧
      (∀ k, x k ∈ Optimization.sublevelSet f (x 0)) := by
  let fSeq : ℕ → ℝ := fun j ↦ f (x j)
  let C : ℕ → ℝ := zhC l fSeq
  have hf_lt_C : ∀ k, fSeq (k + 1) ≤ C k := fun k ↦ by
    have ha := (satisfiesZHArmijo_iff _ _ _ _ _ _).mp (harm k)
    have hprod : δ * α k * ⟪∇ f (x k), d k⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ (hα k).le) (hdesc k)
    dsimp only [fSeq]
    rw [hstep k]
    linarith [ha.2]
  have hle : ∀ k, fSeq k ≤ C k := by
    intro k
    rcases k with _ | k
    · simp [C]
    · rcases k with _ | k
      · dsimp only [C]
        exact le_min (hf_lt_C 0) (by linarith)
      · have hk1 : 0 < k + 1 := Nat.succ_pos k
        rw [show C (k + 2) = zhC l fSeq (k + 2) from rfl, zhC_succ_of_pos l fSeq hk1]
        have hη : 0 ≤ zhEta l (k + 1) (C (k + 1)) (fSeq (k + 2)) :=
          le_trans (by norm_num) (zhEta_mem_Icc _ _ _ _).1
        have hQ1 : 0 ≤ zhQ l fSeq (k + 1) :=
          le_trans zero_le_one (zhQ_ge_one l fSeq (k + 1))
        have hQ2_pos : 0 < zhQ l fSeq (k + 2) :=
          lt_of_lt_of_le zero_lt_one (zhQ_ge_one l fSeq (k + 2))
        rw [le_div_iff₀ hQ2_pos, zhQ_add_two]
        have hmul : zhEta l (k + 1) (C (k + 1)) (fSeq (k + 2)) * zhQ l fSeq (k + 1) *
            fSeq (k + 2) ≤
            zhEta l (k + 1) (C (k + 1)) (fSeq (k + 2)) * zhQ l fSeq (k + 1) * C (k + 1) :=
          mul_le_mul_of_nonneg_left (hf_lt_C (k + 1)) (mul_nonneg hη hQ1)
        linarith
  have hanti : Antitone C := antitone_nat_of_succ_le fun k ↦ by
    rcases k with _ | k
    · simp only [C, zhC_zero]
      exact min_le_left _ _
    · have hk1 : 0 < k + 1 := Nat.succ_pos k
      rw [show C (k + 2) = zhC l fSeq (k + 2) from rfl, zhC_succ_of_pos l fSeq hk1]
      have hQ2_pos : 0 < zhQ l fSeq (k + 2) :=
        lt_of_lt_of_le zero_lt_one (zhQ_ge_one l fSeq (k + 2))
      rw [div_le_iff₀ hQ2_pos, zhQ_add_two]
      linarith [hf_lt_C (k + 1)]
  have hsub : ∀ k, x k ∈ Optimization.sublevelSet f (x 0) := fun k ↦ by
    rw [Optimization.mem_sublevelSet_iff]
    exact (hle k).trans (hanti (Nat.zero_le k))
  exact ⟨hle, hanti, hsub⟩

/-- Strict decrease properties when `0 < δ` and every search direction is a strict descent
direction: `f (x (k + 1)) < C k` and `f (x (k + 1)) < C (k + 1)` for all `k`, strict reference
decrease `C (k + 1) < C k` for all `k ≥ 1`, and at `k = 0` nonstrict `C 1 ≤ C 0` with equality
iff `C 0 ≤ f (x 1) + 1`. -/
theorem lemma5_1_strict_antitone {f : E → ℝ} {x d : ℕ → E} {α : ℕ → ℝ} {l : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hα : ∀ k, 0 < α k)
    (hstep : ∀ k, x (k + 1) = x k + α k • d k)
    (hdesc : ∀ k, ⟪∇ f (x k), d k⟫_ℝ < 0)
    (harm : ∀ k, SatisfiesZHArmijo f (zhC l (fun j ↦ f (x j)) k) δ (α k) (x k) (d k)) :
    (∀ k, f (x (k + 1)) < zhC l (fun j ↦ f (x j)) k) ∧
      (∀ k, f (x (k + 1)) < zhC l (fun j ↦ f (x j)) (k + 1)) ∧
      (∀ k, 1 ≤ k → zhC l (fun j ↦ f (x j)) (k + 1) < zhC l (fun j ↦ f (x j)) k) ∧
      (zhC l (fun j ↦ f (x j)) 1 ≤ zhC l (fun j ↦ f (x j)) 0 ∧
        (zhC l (fun j ↦ f (x j)) 1 = zhC l (fun j ↦ f (x j)) 0 ↔
          zhC l (fun j ↦ f (x j)) 0 ≤ f (x 1) + 1)) := by
  let fSeq : ℕ → ℝ := fun j ↦ f (x j)
  let C : ℕ → ℝ := zhC l fSeq
  have hf_lt_C : ∀ k, fSeq (k + 1) < C k := fun k ↦ by
    have ha := (satisfiesZHArmijo_iff _ _ _ _ _ _).mp (harm k)
    have hprod : δ * α k * ⟪∇ f (x k), d k⟫_ℝ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hδ (hα k)) (hdesc k)
    dsimp only [fSeq]
    rw [hstep k]
    linarith [ha.2]
  have hf_lt_C_succ : ∀ k, fSeq (k + 1) < C (k + 1) := fun k ↦ by
    rcases k with _ | k
    · dsimp only [C]
      exact lt_min (hf_lt_C 0) (by linarith)
    · have hk1 : 0 < k + 1 := Nat.succ_pos k
      rw [show C (k + 2) = zhC l fSeq (k + 2) from rfl, zhC_succ_of_pos l fSeq hk1]
      have hη : 0 < zhEta l (k + 1) (C (k + 1)) (fSeq (k + 2)) :=
        lt_of_lt_of_le (by norm_num) (zhEta_mem_Icc _ _ _ _).1
      have hQ1 : 0 < zhQ l fSeq (k + 1) :=
        lt_of_lt_of_le zero_lt_one (zhQ_ge_one l fSeq (k + 1))
      have hQ2_pos : 0 < zhQ l fSeq (k + 2) :=
        lt_of_lt_of_le zero_lt_one (zhQ_ge_one l fSeq (k + 2))
      rw [lt_div_iff₀ hQ2_pos, zhQ_add_two]
      have hmul : zhEta l (k + 1) (C (k + 1)) (fSeq (k + 2)) * zhQ l fSeq (k + 1) *
          fSeq (k + 2) <
          zhEta l (k + 1) (C (k + 1)) (fSeq (k + 2)) * zhQ l fSeq (k + 1) * C (k + 1) :=
        mul_lt_mul_of_pos_left (hf_lt_C (k + 1)) (mul_pos hη hQ1)
      linarith
  have hC_strict : ∀ k, 1 ≤ k → C (k + 1) < C k := fun k hk ↦ by
    rw [show C (k + 1) = zhC l fSeq (k + 1) from rfl, zhC_succ_of_pos l fSeq hk]
    have hQ_succ : 0 < zhQ l fSeq (k + 1) :=
      lt_of_lt_of_le zero_lt_one (zhQ_ge_one l fSeq (k + 1))
    rw [div_lt_iff₀ hQ_succ, zhQ_succ_of_pos l fSeq hk]
    linarith [hf_lt_C k]
  have hC1_le : C 1 ≤ C 0 := by
    simp only [C, zhC_one, zhC_zero]
    exact min_le_left _ _
  have hC1_eq : C 1 = C 0 ↔ C 0 ≤ fSeq 1 + 1 := by
    simp only [C, zhC_one, zhC_zero, min_eq_left_iff]
  exact ⟨hf_lt_C, hf_lt_C_succ, hC_strict, hC1_le, hC1_eq⟩

/-- Step-length lower bound under the weak Wolfe curvature condition and local Lipschitz continuity
of the gradient: `((1 - σ) / L) * (|⟪∇ f x, d⟫_ℝ| / ‖d‖ ^ 2) ≤ α`. -/
theorem lemma5_2 {f : E → ℝ} {x xNext d : E} {α σ L : ℝ}
    (hσ : σ < 1) (hL : 0 < L) (hα : 0 < α)
    (hstep : xNext = x + α • d) (hdesc : ⟪∇ f x, d⟫_ℝ < 0)
    (hcurv : σ * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f xNext, d⟫_ℝ)
    (hlip : ‖∇ f xNext - ∇ f x‖ ≤ L * ‖xNext - x‖) :
    ((1 - σ) / L) * (|⟪∇ f x, d⟫_ℝ| / ‖d‖ ^ 2) ≤ α := by
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, inner_zero_right] at hdesc
    exact lt_irrefl 0 hdesc
  have hdn_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hdn_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hdn_pos
  have hdiff_inner : (σ - 1) * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f xNext - ∇ f x, d⟫_ℝ := by
    rw [inner_sub_left]
    linarith
  have hcs : ⟪∇ f xNext - ∇ f x, d⟫_ℝ ≤ ‖∇ f xNext - ∇ f x‖ * ‖d‖ := real_inner_le_norm _ _
  have hstep_norm : ‖xNext - x‖ = α * ‖d‖ := by
    rw [hstep, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα.le]
  have hlip_d : ‖∇ f xNext - ∇ f x‖ * ‖d‖ ≤ L * α * ‖d‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hlip hdn_pos.le
    rw [hstep_norm] at h1
    linarith [show L * (α * ‖d‖) * ‖d‖ = L * α * ‖d‖ ^ 2 by ring]
  have habs : |⟪∇ f x, d⟫_ℝ| = -⟪∇ f x, d⟫_ℝ := abs_of_neg hdesc
  have hle_prod : (1 - σ) * |⟪∇ f x, d⟫_ℝ| ≤ L * α * ‖d‖ ^ 2 := by
    rw [habs]
    linarith
  have hlhs_eq : ((1 - σ) / L) * (|⟪∇ f x, d⟫_ℝ| / ‖d‖ ^ 2) =
      ((1 - σ) * |⟪∇ f x, d⟫_ℝ|) / (L * ‖d‖ ^ 2) := by
    field_simp [hL.ne', hdn_pos.ne']
  rw [hlhs_eq, div_le_iff₀ (mul_pos hL hdn_sq_pos)]
  linarith

/-- Single-step Armijo decrease bound with respect to reference level `C` combining
`SatisfiesZHWolfe` with `lemma5_2`. -/
theorem zh_armijo_decrease_step {f : E → ℝ} {x xNext d : E} {C α δ σ L : ℝ}
    (hδ : 0 ≤ δ) (hσ : σ < 1) (hL : 0 < L)
    (hstep : xNext = x + α • d) (hdesc : ⟪∇ f x, d⟫_ℝ < 0)
    (hwolfe : SatisfiesZHWolfe f C δ σ α x d)
    (hlip : ‖∇ f xNext - ∇ f x‖ ≤ L * ‖xNext - x‖) :
    f xNext ≤ C - (δ * (1 - σ) / L) * (⟪∇ f x, d⟫_ℝ ^ 2 / ‖d‖ ^ 2) := by
  rw [satisfiesZHWolfe_iff] at hwolfe
  have hα := hwolfe.1
  have harm := hwolfe.2.1
  have hcurv := hwolfe.2.2
  rw [← hstep] at harm hcurv
  have hα_low := lemma5_2 hσ hL hα hstep hdesc hcurv hlip
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, inner_zero_right] at hdesc
    exact lt_irrefl 0 hdesc
  have hdn_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hneg_pos : 0 < -⟪∇ f x, d⟫_ℝ := neg_pos.mpr hdesc
  have hmul := mul_le_mul_of_nonneg_left hα_low (mul_nonneg hδ hneg_pos.le)
  have hsq_eq : |⟪∇ f x, d⟫_ℝ| = -⟪∇ f x, d⟫_ℝ := abs_of_neg hdesc
  have hcalc : δ * (-⟪∇ f x, d⟫_ℝ) * (((1 - σ) / L) * (|⟪∇ f x, d⟫_ℝ| / ‖d‖ ^ 2)) =
      (δ * (1 - σ) / L) * (⟪∇ f x, d⟫_ℝ ^ 2 / ‖d‖ ^ 2) := by
    rw [hsq_eq]
    field_simp [hL.ne', hdn_pos.ne']
  linarith

/-- Reference-sequence step decrease for `k ≥ 1`:
`C (k + 1) ≤ C k - (δ * (1 - σ) / (L * Q (k + 1))) * (⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2)`. -/
theorem zh_ref_decrease_step {f : E → ℝ} {x d : ℕ → E} {α : ℕ → ℝ} {l k : ℕ} {δ σ L : ℝ}
    (hk : 1 ≤ k) (hδ : 0 ≤ δ) (hσ : σ < 1) (hL : 0 < L)
    (hstep : x (k + 1) = x k + α k • d k) (hdesc : ⟪∇ f (x k), d k⟫_ℝ < 0)
    (hwolfe : SatisfiesZHWolfe f (zhC l (fun j ↦ f (x j)) k) δ σ (α k) (x k) (d k))
    (hlip : ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ≤ L * ‖x (k + 1) - x k‖) :
    zhC l (fun j ↦ f (x j)) (k + 1) ≤
      zhC l (fun j ↦ f (x j)) k -
        (δ * (1 - σ) / (L * zhQ l (fun j ↦ f (x j)) (k + 1))) *
          (⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2) := by
  let fSeq : ℕ → ℝ := fun j ↦ f (x j)
  have harm := zh_armijo_decrease_step hδ hσ hL hstep hdesc hwolfe hlip
  have hQ_pos : 0 < zhQ l fSeq (k + 1) :=
    lt_of_lt_of_le zero_lt_one (zhQ_ge_one l fSeq (k + 1))
  have hC_eq : zhC l fSeq (k + 1) =
      zhC l fSeq k + (fSeq (k + 1) - zhC l fSeq k) / zhQ l fSeq (k + 1) := by
    rw [zhC_succ_of_pos l fSeq hk]
    field_simp [hQ_pos.ne']
    rw [zhQ_succ_of_pos l fSeq hk]
    ring
  have hsub : fSeq (k + 1) - zhC l fSeq k ≤
      -((δ * (1 - σ) / L) * (⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2)) := by
    dsimp only [fSeq]
    linarith
  have hdiv : (fSeq (k + 1) - zhC l fSeq k) / zhQ l fSeq (k + 1) ≤
      -((δ * (1 - σ) / (L * zhQ l fSeq (k + 1))) * (⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2)) := by
    have h1 := div_le_div_of_nonneg_right hsub hQ_pos.le
    have h2 : -((δ * (1 - σ) / L) * (⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2)) /
          zhQ l fSeq (k + 1) =
        -((δ * (1 - σ) / (L * zhQ l fSeq (k + 1))) * (⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2)) := by
      field_simp [hL.ne', hQ_pos.ne']
    exact h1.trans_eq h2
  dsimp only [fSeq] at hC_eq hdiv
  linarith

/-- Uniform reference-sequence step decrease for `0 < l` and `k ≥ 1` using `zhQ_upper_bound`. -/
theorem zh_ref_decrease_step_uniform {f : E → ℝ} {x d : ℕ → E} {α : ℕ → ℝ} {l k : ℕ}
    {δ σ L : ℝ} (hl : 0 < l) (hk : 1 ≤ k) (hδ : 0 ≤ δ) (hσ : σ < 1) (hL : 0 < L)
    (hstep : x (k + 1) = x k + α k • d k) (hdesc : ⟪∇ f (x k), d k⟫_ℝ < 0)
    (hwolfe : SatisfiesZHWolfe f (zhC l (fun j ↦ f (x j)) k) δ σ (α k) (x k) (d k))
    (hlip : ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ≤ L * ‖x (k + 1) - x k‖) :
    zhC l (fun j ↦ f (x j)) (k + 1) ≤
      zhC l (fun j ↦ f (x j)) k -
        (δ * (1 - σ) / (L * (1 + ((l : ℝ) + 1) / (1 - (0.999 : ℝ))))) *
          (⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2) := by
  let fSeq : ℕ → ℝ := fun j ↦ f (x j)
  let M : ℝ := 1 + ((l : ℝ) + 1) / (1 - (0.999 : ℝ))
  have href := zh_ref_decrease_step (l := l) hk hδ hσ hL hstep hdesc hwolfe hlip
  have hQ_pos : 0 < zhQ l fSeq (k + 1) :=
    lt_of_lt_of_le zero_lt_one (zhQ_ge_one l fSeq (k + 1))
  have hQ_le : zhQ l fSeq (k + 1) ≤ M := zhQ_upper_bound hl fSeq (k + 1)
  have hden_le : L * zhQ l fSeq (k + 1) ≤ L * M := mul_le_mul_of_nonneg_left hQ_le hL.le
  have hcoef_le : δ * (1 - σ) / (L * M) ≤ δ * (1 - σ) / (L * zhQ l fSeq (k + 1)) :=
    div_le_div_of_nonneg_left (mul_nonneg hδ (sub_pos.mpr hσ).le) (mul_pos hL hQ_pos) hden_le
  have hsq_nn : 0 ≤ ⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hprod_le := mul_le_mul_of_nonneg_right hcoef_le hsq_nn
  dsimp only [fSeq, M] at href hprod_le
  linarith

/-- Initial step (`k = 0`) bounds under the modified Zhang–Hager initialization `C_1 = min C_0
(f_1 + 1)`: objective step decrease `f (x 1) ≤ C 0 - (δ * (1 - σ) / L) * ...` and `C 1 ≤ C 0`. -/
theorem zh_ref_decrease_step_zero {f : E → ℝ} {x d : ℕ → E} {α : ℕ → ℝ} {l : ℕ} {δ σ L : ℝ}
    (hδ : 0 ≤ δ) (hσ : σ < 1) (hL : 0 < L)
    (hstep : x 1 = x 0 + α 0 • d 0) (hdesc : ⟪∇ f (x 0), d 0⟫_ℝ < 0)
    (hwolfe : SatisfiesZHWolfe f (zhC l (fun j ↦ f (x j)) 0) δ σ (α 0) (x 0) (d 0))
    (hlip : ‖∇ f (x 1) - ∇ f (x 0)‖ ≤ L * ‖x 1 - x 0‖) :
    f (x 1) ≤ zhC l (fun j ↦ f (x j)) 0 -
        (δ * (1 - σ) / L) * (⟪∇ f (x 0), d 0⟫_ℝ ^ 2 / ‖d 0‖ ^ 2) ∧
      zhC l (fun j ↦ f (x j)) 1 ≤ zhC l (fun j ↦ f (x j)) 0 :=
  ⟨zh_armijo_decrease_step hδ hσ hL hstep hdesc hwolfe hlip,
    by simp only [zhC_one, zhC_zero, min_le_left]⟩

end ConvergenceLemmas

/-! ### Section 5: Concrete Hilbert-Space Witness -/

section Witness

private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h1 : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := h1.const_mul (1 / 2 : ℝ)
  have hsmul : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) = InnerProductSpace.toDual ℝ E x := by
    ext v
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hsmul ▸ h2

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: steepest descent on
`f z = (1 / 2) * ‖z‖ ^ 2` from `x 0 = (1, 0)` with `α k = 1 / 2`, `δ = 1 / 4`, `σ = 3 / 4`,
`L = 1`, and `l = zhWindow 2 = 20` satisfies `SatisfiesZHWolfe` at every step, yielding
`zhC 20 fSeq 1 = zhC 20 fSeq 0` (witnessing non-strict decrease at `k = 0`) and strict reference
decrease for all `k ≥ 1`. -/
theorem zhLineSearch_half_sq_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let e₀ : E := EuclideanSpace.single 0 1
    let x : ℕ → E := fun n ↦ ((1 / 2 : ℝ) ^ n) • e₀
    let d : ℕ → E := fun n ↦ -∇ f (x n)
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let l : ℕ := zhWindow 2
    (∀ k, SatisfiesZHWolfe f (zhC l (fun j ↦ f (x j)) k) (1 / 4) (3 / 4) (α k) (x k) (d k)) ∧
      Antitone (fun k ↦ zhC l (fun j ↦ f (x j)) k) ∧
      zhC l (fun j ↦ f (x j)) 1 = zhC l (fun j ↦ f (x j)) 0 ∧
      (∀ k, 1 ≤ k → zhC l (fun j ↦ f (x j)) (k + 1) < zhC l (fun j ↦ f (x j)) k) ∧
      (∀ k, zhQ l (fun j ↦ f (x j)) k ≤ 1 + ((l : ℝ) + 1) / (1 - (0.999 : ℝ))) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e₀ : E := EuclideanSpace.single 0 1
  let x : ℕ → E := fun n ↦ ((1 / 2 : ℝ) ^ n) • e₀
  let d : ℕ → E := fun n ↦ -∇ f (x n)
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let l : ℕ := zhWindow 2
  have hgrad : ∀ z : E, ∇ f z = z := fun z ↦ (hasGradientAt_half_norm_sq z).gradient
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have hx_norm : ∀ n, ‖x n‖ = (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hstep : ∀ n, x (n + 1) = x n + α n • d n := fun n ↦ by
    dsimp only [x, d, α]
    rw [hgrad, smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]
    congr 1
    ring
  have hα : ∀ n, 0 < α n := fun _ ↦ by norm_num
  have hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0 := fun n ↦ by
    dsimp only [d]
    rw [hgrad, inner_neg_right, real_inner_self_eq_norm_sq, hx_norm]
    have hpos : (0 : ℝ) < ((1 / 2 : ℝ) ^ n) ^ 2 := by positivity
    linarith
  have hfx_nonneg : ∀ n, 0 ≤ f (x n) := fun n ↦ by dsimp [f]; positivity
  have hcurv : ∀ n, (3 / 4 : ℝ) * ⟪∇ f (x n), d n⟫_ℝ ≤ ⟪∇ f (x n + α n • d n), d n⟫_ℝ :=
    fun n ↦ by
    rw [← hstep n]
    dsimp only [d]
    rw [hgrad, hgrad, inner_neg_right, inner_neg_right]
    have hinner1 : ⟪x (n + 1), x n⟫_ℝ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by
      dsimp only [x]
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
      simp only [conj_trivial, one_pow, mul_one]
      ring
    have hinner0 : ⟪x n, x n⟫_ℝ = ((1 / 2 : ℝ) ^ n) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hx_norm]
    rw [hinner1, hinner0]
    have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := sq_nonneg _
    linarith
  have harm_self : ∀ n, f (x n + α n • d n) ≤
      f (x n) + (1 / 4 : ℝ) * α n * ⟪∇ f (x n), d n⟫_ℝ := fun n ↦ by
    rw [← hstep n]
    dsimp only [f, d, α]
    rw [hgrad, inner_neg_right, real_inner_self_eq_norm_sq, hx_norm (n + 1), hx_norm n]
    have hpow : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by ring
    have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := sq_nonneg _
    nlinarith
  have hwolfe : ∀ k, SatisfiesZHWolfe f (zhC l (fun j ↦ f (x j)) k) (1 / 4) (3 / 4)
      (α k) (x k) (d k) := by
    have hmain : ∀ k, SatisfiesZHWolfe f (zhC l (fun j ↦ f (x j)) k) (1 / 4) (3 / 4)
          (α k) (x k) (d k) ∧ f (x k) ≤ zhC l (fun j ↦ f (x j)) k := by
      intro k
      induction k with
      | zero =>
        have hfx0 : f (x 0) ≤ zhC l (fun j ↦ f (x j)) 0 := by simp
        refine ⟨(satisfiesZHWolfe_iff ..).mpr
          ⟨hα 0, (harm_self 0).trans (by linarith), hcurv 0⟩, hfx0⟩
      | succ k ih =>
        have hfx_le_Ck : f (x (k + 1)) ≤ zhC l (fun j ↦ f (x j)) k := by
          have ha := harm_self k
          rw [← hstep k] at ha
          have hprod : (1 / 4 : ℝ) * α k * ⟪∇ f (x k), d k⟫_ℝ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hα k).le) (hdesc k).le
          linarith [ih.2]
        have hfx_succ : f (x (k + 1)) ≤ zhC l (fun j ↦ f (x j)) (k + 1) := by
          rcases k with _ | k
          · exact le_min hfx_le_Ck (by linarith)
          · have hk1 : 0 < k + 1 := Nat.succ_pos k
            rw [zhC_succ_of_pos l (fun j ↦ f (x j)) hk1]
            have hη : 0 ≤ zhEta l (k + 1) (zhC l (fun j ↦ f (x j)) (k + 1)) (f (x (k + 2))) :=
              le_trans (by norm_num) (zhEta_mem_Icc _ _ _ _).1
            have hQ1 : 0 ≤ zhQ l (fun j ↦ f (x j)) (k + 1) :=
              le_trans zero_le_one (zhQ_ge_one l (fun j ↦ f (x j)) (k + 1))
            have hQ2 : 0 < zhQ l (fun j ↦ f (x j)) (k + 2) :=
              lt_of_lt_of_le zero_lt_one (zhQ_ge_one l (fun j ↦ f (x j)) (k + 2))
            rw [le_div_iff₀ hQ2, zhQ_add_two]
            have hmul := mul_le_mul_of_nonneg_left hfx_le_Ck (mul_nonneg hη hQ1)
            linarith
        refine ⟨(satisfiesZHWolfe_iff ..).mpr
          ⟨hα (k + 1), (harm_self (k + 1)).trans (by linarith), hcurv (k + 1)⟩, hfx_succ⟩
    exact fun k ↦ (hmain k).1
  have harm : ∀ k, SatisfiesZHArmijo f (zhC l (fun j ↦ f (x j)) k) (1 / 4) (α k) (x k) (d k) :=
    fun k ↦ (hwolfe k).1
  have h51 := lemma5_1_of_descent (by norm_num : (0 : ℝ) ≤ 1 / 4) hα hstep
    (fun k ↦ (hdesc k).le) harm
  have h51s := lemma5_1_strict_antitone (by norm_num : (0 : ℝ) < 1 / 4) hα hstep hdesc harm
  have hC1_eq : zhC l (fun j ↦ f (x j)) 1 = zhC l (fun j ↦ f (x j)) 0 := by
    rw [h51s.2.2.2.2, zhC_zero]
    have hf0 : f (x 0) = 1 / 2 := by simp [f, hx_norm 0]
    linarith [hfx_nonneg 1]
  exact ⟨hwolfe, h51.2.1, hC1_eq, h51s.2.2.1, fun k ↦ zhQ_upper_bound (zhWindow_pos 2) _ k⟩

end Witness

end Papers.arxiv_2004_01455
