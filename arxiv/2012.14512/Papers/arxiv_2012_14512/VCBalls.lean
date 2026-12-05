module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robi Bhattacharjee, Michal Moshkovitz,
   "No-substitution k-means Clustering with Adversarial Order", arXiv:2012.14512,
   https://arxiv.org/abs/2012.14512. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.MachineLearning.PACLearning.DoubleSample
import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative-Deviation VC Generalization Bound for Euclidean Balls (`lem_VC`)

This module gives an unconditional proof under standard Lean axioms of **Lemma `lem_VC`**
(`main.tex:684-688`, originally Lemma 1 of Dasgupta–Hsu–Monteleoni 2007) from Robi Bhattacharjee
and Michal Moshkovitz, *No-substitution k-means Clustering with Adversarial Order*
(`arXiv:2012.14512`):

- `vcDim_openBallClass_le` and `vcDim_closedBallClass_le`: the VC dimension of open and closed
  Euclidean balls in `EuclideanSpace ℝ (Fin d)` is at most `d + 1` (via Radon's linear-dependence
  argument in $\mathbb{R}^{d+1}$).
- `vc_openBall_relative_deviation` and `vc_closedBall_relative_deviation` (**Lemma `lem_VC`**):
  for any probability measure $\mu$ on $\mathbb{R}^d$, $n \ge 1$, and $0 < \delta < 1$, with
  $\alpha_n = \sqrt{4(d+2)\ln(16n/\delta)/n}$, with probability at least $1 - \delta$ over an
  i.i.d. sample $S \sim \mu^n$, every ball $B \subset \mathbb{R}^d$ satisfies
  $\frac{|S \cap B|}{n} \le \mu(B) + \alpha_n^2 + \alpha_n \sqrt{\mu(B)}$.
-/

public section

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.PACLearning
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2012_14512

/-! ### Definitions: Ball Concept Classes, Empirical Counts, and $\alpha_n$ -/

/-- Concept class of open Euclidean balls in `EuclideanSpace ℝ (Fin d)`. -/
def openBallClass (d : ℕ) : ConceptClass (EuclideanSpace ℝ (Fin d)) Bool :=
  {c | ∃ (center : EuclideanSpace ℝ (Fin d)) (r : ℝ),
    ∀ x, c x = true ↔ x ∈ Metric.ball center r}

/-- Concept class of closed Euclidean balls in `EuclideanSpace ℝ (Fin d)`. -/
def closedBallClass (d : ℕ) : ConceptClass (EuclideanSpace ℝ (Fin d)) Bool :=
  {c | ∃ (center : EuclideanSpace ℝ (Fin d)) (r : ℝ),
    ∀ x, c x = true ↔ x ∈ Metric.closedBall center r}

/-- Number of indices `i : Fin n` with `S i ∈ B`. -/
noncomputable def empiricalBallCount {d n : ℕ}
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ S i ∈ B).card

/-- The relative-deviation parameter $\alpha_n = \sqrt{\frac{4(d+2)\ln(16n/\delta)}{n}}$
from Lemma `lem_VC` (`main.tex:685`). -/
noncomputable def vcAlpha (d n : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (4 * ((d : ℝ) + 2) * Real.log (16 * (n : ℝ) / δ) / (n : ℝ))

/-- `0 ≤ vcAlpha d n δ`. -/
theorem vcAlpha_nonneg (d n : ℕ) (δ : ℝ) : 0 ≤ vcAlpha d n δ :=
  Real.sqrt_nonneg _

/-- `empiricalBallCount S B ≤ n`. -/
theorem empiricalBallCount_le {d n : ℕ} (S : Fin n → EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) : empiricalBallCount S B ≤ n := by
  classical
  unfold empiricalBallCount
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Monotonicity of `empiricalBallCount` in the set `B`. -/
theorem empiricalBallCount_mono {d n : ℕ} (S : Fin n → EuclideanSpace ℝ (Fin d))
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))} (h : B₁ ⊆ B₂) :
    empiricalBallCount S B₁ ≤ empiricalBallCount S B₂ := by
  classical
  unfold empiricalBallCount
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h (Finset.mem_filter.1 hi).2⟩

/-! ### Step 1: VC Dimension of Euclidean Balls is at Most $d + 1$ -/

/-- Helper: Radon linear dependence on any set `W` of `d + 2` points in `EuclideanSpace ℝ (Fin d)`
yields nonzero weights `w : W → ℝ` with `∑ w = 0`, `∑ w • x = 0`, and `∑ w * ‖x‖^2 ≥ 0`. -/
private theorem exists_radon_weights {d : ℕ} (W : Finset (EuclideanSpace ℝ (Fin d)))
    (hcard : d + 2 ≤ W.card) :
    ∃ w : W → ℝ, (∑ x : W, w x = 0) ∧ (∑ x : W, w x • x.val = 0) ∧
      (0 ≤ ∑ x : W, w x * ‖x.val‖ ^ 2) ∧ (∃ x₀ : W, w x₀ ≠ 0) := by
  let lift : W → EuclideanSpace ℝ (Fin (d + 1)) := fun x ↦
    WithLp.toLp 2 fun i : Fin (d + 1) ↦ if h : i.val < d then x.val ⟨i.val, h⟩ else (1 : ℝ)
  have hnot_li : ¬ LinearIndependent ℝ lift := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, finrank_euclideanSpace_fin] at hle
    omega
  obtain ⟨w, hw_sum, x₀, hx₀⟩ := Fintype.not_linearIndependent_iff.1 hnot_li
  have hw_one : ∑ x : W, w x = 0 := by
    have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v ⟨d, Nat.lt_succ_self d⟩)
      hw_sum
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, lift, lt_irrefl, ↓reduceDIte, mul_one] at hlast
    exact hlast
  have hw_vec : ∑ x : W, w x • x.val = 0 := by
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦
      v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hw_sum
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, lift, j.isLt, ↓reduceDIte, Fin.eta] at hj ⊢
    exact hj
  by_cases hsq : 0 ≤ ∑ x : W, w x * ‖x.val‖ ^ 2
  · exact ⟨w, hw_one, hw_vec, hsq, x₀, hx₀⟩
  · refine ⟨fun x ↦ -w x, ?_, ?_, ?_, x₀, neg_ne_zero.2 hx₀⟩
    · rw [Finset.sum_neg_distrib, hw_one, neg_zero]
    · simp_rw [neg_smul]
      rw [Finset.sum_neg_distrib, hw_vec, neg_zero]
    · have : ∑ x : W, -w x * ‖x.val‖ ^ 2 = -(∑ x : W, w x * ‖x.val‖ ^ 2) := by
        simp [neg_mul, Finset.sum_neg_distrib]
      linarith

/-- Helper: when `∑ w = 0` and `∑ w • x = 0`, `∑ w * dist x a ^ 2 = ∑ w * ‖x‖ ^ 2` for every
center `a`. -/
private theorem sum_weights_dist_sq_eq {d : ℕ} {W : Finset (EuclideanSpace ℝ (Fin d))}
    {w : W → ℝ} (hw1 : ∑ x : W, w x = 0) (hwv : ∑ x : W, w x • x.val = 0)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∑ x : W, w x * dist x.val a ^ 2 = ∑ x : W, w x * ‖x.val‖ ^ 2 := by
  have hexp : ∀ x : W, w x * dist x.val a ^ 2 =
      w x * ‖x.val‖ ^ 2 - 2 * ⟪w x • x.val, a⟫ + w x * ‖a‖ ^ 2 := by
    intro x
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner, hwv,
    inner_zero_left, mul_zero, sub_zero, ← Finset.sum_mul, hw1, zero_mul, add_zero]

/-- Open Euclidean balls in $\mathbb{R}^d$ cannot shatter any set of size $\ge d + 2$. -/
theorem vcDim_openBallClass_le (d : ℕ) (W : Finset (EuclideanSpace ℝ (Fin d)))
    (hW : SetShatters (openBallClass d) (W : Set (EuclideanSpace ℝ (Fin d)))) :
    W.card ≤ d + 1 := by
  classical
  by_contra hgt
  obtain ⟨w, hw1, hwv, hwsq, x₀, hx₀⟩ := exists_radon_weights W (by omega)
  -- Since `∑ w = 0` and `w x₀ ≠ 0`, `∃ x⁺, 0 < w x⁺`.
  have hex_pos : ∃ x : W, 0 < w x := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x ∈ (Finset.univ : Finset W), w x = 0 := by
      have hneg_sum : ∑ x ∈ (Finset.univ : Finset W), (-w x) = 0 := by
        rw [Finset.sum_neg_distrib, hw1, neg_zero]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ neg_nonneg.2 (hall x)).1 hneg_sum
      intro x hx
      linarith [this x hx]
    exact hx₀ (hzero x₀ (Finset.mem_univ _))
  let Wpos : Set (EuclideanSpace ℝ (Fin d)) := {u | ∃ h : u ∈ W, 0 < w ⟨u, h⟩}
  have hWpos_sub : Wpos ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) := fun _ ⟨h, _⟩ ↦ h
  obtain ⟨c, hc_mem, hc_eq⟩ := hW Wpos hWpos_sub
  rcases hc_mem with ⟨a, r, hc_ball⟩
  -- Since `Wpos` is nonempty and `Wpos ⊆ Metric.ball a r`, we have `0 < r`.
  obtain ⟨x_pos, hx_pos⟩ := hex_pos
  have hx_pos_in : x_pos.val ∈ Metric.ball a r := by
    have hmem : x_pos.val ∈ c ⁻¹' {true} ∩ (W : Set _) := by
      rw [hc_eq]; exact ⟨x_pos.2, hx_pos⟩
    exact (hc_ball _).1 hmem.1
  have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hx_pos_in)
  -- For every `x : W`, `w x * dist x a ^ 2 ≤ w x * r ^ 2`, strictly for `x_pos`.
  have hterm_le : ∀ x : W, w x * dist x.val a ^ 2 ≤ w x * r ^ 2 := by
    intro x
    rcases lt_trichotomy (w x) 0 with hneg | hzero | hpos
    · have hnot_in : x.val ∉ Metric.ball a r := by
        intro hin
        have hmem : x.val ∈ c ⁻¹' {true} ∩ (W : Set _) :=
          ⟨(hc_ball _).2 hin, x.2⟩
        rw [hc_eq] at hmem
        rcases hmem with ⟨_, hgt0⟩
        linarith
      have hge : r ≤ dist x.val a := not_lt.1 (Metric.mem_ball.not.1 hnot_in)
      have hsq : r ^ 2 ≤ dist x.val a ^ 2 := pow_le_pow_left₀ hr_pos.le hge 2
      nlinarith
    · simp [hzero]
    · have hin : x.val ∈ Metric.ball a r := by
        have hmem : x.val ∈ c ⁻¹' {true} ∩ (W : Set _) := by
          rw [hc_eq]; exact ⟨x.2, hpos⟩
        exact (hc_ball _).1 hmem.1
      have hlt : dist x.val a < r := Metric.mem_ball.1 hin
      have hsq : dist x.val a ^ 2 < r ^ 2 := pow_lt_pow_left₀ hlt dist_nonneg two_ne_zero
      nlinarith
  have hterm_lt : w x_pos * dist x_pos.val a ^ 2 < w x_pos * r ^ 2 := by
    have hlt : dist x_pos.val a < r := Metric.mem_ball.1 hx_pos_in
    have hsq : dist x_pos.val a ^ 2 < r ^ 2 := pow_lt_pow_left₀ hlt dist_nonneg two_ne_zero
    nlinarith
  have hsum_lt : ∑ x : W, w x * dist x.val a ^ 2 < ∑ x : W, w x * r ^ 2 :=
    Finset.sum_lt_sum (fun x _ ↦ hterm_le x) ⟨x_pos, Finset.mem_univ _, hterm_lt⟩
  rw [sum_weights_dist_sq_eq hw1 hwv a, ← Finset.sum_mul, hw1, zero_mul] at hsum_lt
  linarith

/-- Closed Euclidean balls in $\mathbb{R}^d$ cannot shatter any set of size $\ge d + 2$. -/
theorem vcDim_closedBallClass_le (d : ℕ) (W : Finset (EuclideanSpace ℝ (Fin d)))
    (hW : SetShatters (closedBallClass d) (W : Set (EuclideanSpace ℝ (Fin d)))) :
    W.card ≤ d + 1 := by
  classical
  by_contra hgt
  obtain ⟨w0, hw10, hwv0, hwsq0, x₀, hx₀⟩ := exists_radon_weights W (by omega)
  -- Negate weights so `∑ w * ‖x‖ ^ 2 ≤ 0`.
  let w : W → ℝ := fun x ↦ -w0 x
  have hw1 : ∑ x : W, w x = 0 := by
    change ∑ x : W, -w0 x = 0
    rw [Finset.sum_neg_distrib, hw10, neg_zero]
  have hwv : ∑ x : W, w x • x.val = 0 := by
    change ∑ x : W, (-w0 x) • x.val = 0
    simp_rw [neg_smul]
    rw [Finset.sum_neg_distrib, hwv0, neg_zero]
  have hwsq : ∑ x : W, w x * ‖x.val‖ ^ 2 ≤ 0 := by
    have : ∑ x : W, w x * ‖x.val‖ ^ 2 = -(∑ x : W, w0 x * ‖x.val‖ ^ 2) := by
      simp [w, neg_mul, Finset.sum_neg_distrib]
    linarith
  have hx₀' : w x₀ ≠ 0 := neg_ne_zero.2 hx₀
  have hex_pos : ∃ x : W, 0 < w x := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x ∈ (Finset.univ : Finset W), w x = 0 := by
      have hneg_sum : ∑ x ∈ (Finset.univ : Finset W), (-w x) = 0 := by
        rw [Finset.sum_neg_distrib, hw1, neg_zero]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ neg_nonneg.2 (hall x)).1 hneg_sum
      intro x hx
      linarith [this x hx]
    exact hx₀' (hzero x₀ (Finset.mem_univ _))
  have hex_neg : ∃ x : W, w x < 0 := by
    by_contra hall
    push Not at hall
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hall x).1 hw1
    exact hx₀' (hzero x₀ (Finset.mem_univ _))
  let Wneg : Set (EuclideanSpace ℝ (Fin d)) := {u | ∃ h : u ∈ W, w ⟨u, h⟩ < 0}
  have hWneg_sub : Wneg ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) := fun _ ⟨h, _⟩ ↦ h
  obtain ⟨c, hc_mem, hc_eq⟩ := hW Wneg hWneg_sub
  rcases hc_mem with ⟨a, r, hc_ball⟩
  obtain ⟨x_neg, hx_neg⟩ := hex_neg
  have hx_neg_in : x_neg.val ∈ Metric.closedBall a r := by
    have hmem : x_neg.val ∈ c ⁻¹' {true} ∩ (W : Set _) := by
      rw [hc_eq]; exact ⟨x_neg.2, hx_neg⟩
    exact (hc_ball _).1 hmem.1
  have hr_nonneg : 0 ≤ r := le_trans dist_nonneg (Metric.mem_closedBall.1 hx_neg_in)
  obtain ⟨x_pos, hx_pos⟩ := hex_pos
  have hterm_le : ∀ x : W, w x * r ^ 2 ≤ w x * dist x.val a ^ 2 := by
    intro x
    rcases lt_trichotomy (w x) 0 with hneg | hzero | hpos
    · have hin : x.val ∈ Metric.closedBall a r := by
        have hmem : x.val ∈ c ⁻¹' {true} ∩ (W : Set _) := by
          rw [hc_eq]; exact ⟨x.2, hneg⟩
        exact (hc_ball _).1 hmem.1
      have hle : dist x.val a ≤ r := Metric.mem_closedBall.1 hin
      have hsq : dist x.val a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hle 2
      nlinarith
    · simp [hzero]
    · have hnot_in : x.val ∉ Metric.closedBall a r := by
        intro hin
        have hmem : x.val ∈ c ⁻¹' {true} ∩ (W : Set _) :=
          ⟨(hc_ball _).2 hin, x.2⟩
        rw [hc_eq] at hmem
        rcases hmem with ⟨_, hlt0⟩
        linarith
      have hgt' : r < dist x.val a := not_le.1 (Metric.mem_closedBall.not.1 hnot_in)
      have hsq : r ^ 2 < dist x.val a ^ 2 := pow_lt_pow_left₀ hgt' hr_nonneg two_ne_zero
      nlinarith
  have hterm_lt : w x_pos * r ^ 2 < w x_pos * dist x_pos.val a ^ 2 := by
    have hnot_in : x_pos.val ∉ Metric.closedBall a r := by
      intro hin
      have hmem : x_pos.val ∈ c ⁻¹' {true} ∩ (W : Set _) :=
        ⟨(hc_ball _).2 hin, x_pos.2⟩
      rw [hc_eq] at hmem
      rcases hmem with ⟨_, hlt0⟩
      linarith
    have hgt' : r < dist x_pos.val a := not_le.1 (Metric.mem_closedBall.not.1 hnot_in)
    have hsq : r ^ 2 < dist x_pos.val a ^ 2 := pow_lt_pow_left₀ hgt' hr_nonneg two_ne_zero
    nlinarith
  have hsum_lt : ∑ x : W, w x * r ^ 2 < ∑ x : W, w x * dist x.val a ^ 2 :=
    Finset.sum_lt_sum (fun x _ ↦ hterm_le x) ⟨x_pos, Finset.mem_univ _, hterm_lt⟩
  rw [sum_weights_dist_sq_eq hw1 hwv a, ← Finset.sum_mul, hw1, zero_mul] at hsum_lt
  linarith

/-! ### Step 2: Rational Open-Ball Reduction (Measurability Without Countability) -/

/-- Rational center in `EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def ratCenter {d : ℕ} (q : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (q i : ℝ)

/-- Open ball with rational center and rational radius. -/
private noncomputable def ratOpenBall {d : ℕ} (b : (Fin d → ℚ) × ℚ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball (ratCenter b.1) (b.2 : ℝ)

/-- Any open ball containing at least one sample point `S i` contains a rational open ball
`ratOpenBall b` with the exact same sample intersection (`∀ i, S i ∈ ratOpenBall b ↔ S i ∈ B`). -/
private theorem exists_ratOpenBall_subset_same_inter {d n : ℕ}
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (hne : ∃ i : Fin n, S i ∈ Metric.ball a r) :
    ∃ b : (Fin d → ℚ) × ℚ, ratOpenBall b ⊆ Metric.ball a r ∧
      ∀ i : Fin n, S i ∈ ratOpenBall b ↔ S i ∈ Metric.ball a r := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ S i ∈ Metric.ball a r
  have hIne : I.Nonempty := by
    rcases hne with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i_max, hi_max_mem, hi_max⟩ := Finset.exists_max_image I (fun i ↦ dist (S i) a) hIne
  let M : ℝ := dist (S i_max) a
  have hM_lt : M < r := Metric.mem_ball.1 (Finset.mem_filter.1 hi_max_mem).2
  let gap : ℝ := r - M
  have hgap_pos : 0 < gap := sub_pos.2 hM_lt
  let eps : ℝ := gap / (4 * ((d : ℝ) + 1))
  have heps_pos : 0 < eps := by positivity
  have hq_ex : ∀ j : Fin d, ∃ q : ℚ, a j - eps < (q : ℝ) ∧ (q : ℝ) < a j + eps := fun j ↦
    exists_rat_btwn (by linarith)
  choose q hq_lo hq_hi using hq_ex
  have hdist_qa : dist (ratCenter q) a < gap / 4 := by
    have hsq : dist (ratCenter q) a ^ 2 < (gap / 4) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hcoord : ∀ j : Fin d, dist ((ratCenter q) j) (a j) ^ 2 ≤ eps ^ 2 := by
        intro j
        have habs : |(q j : ℝ) - a j| ≤ eps := by
          rw [abs_le]
          exact ⟨by linarith [hq_lo j], by linarith [hq_hi j]⟩
        rw [Real.dist_eq, sq_abs]
        change ((q j : ℝ) - a j) ^ 2 ≤ eps ^ 2
        have : |(q j : ℝ) - a j| ^ 2 ≤ eps ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs] at this
      calc ∑ j : Fin d, dist ((ratCenter q) j) (a j) ^ 2
          ≤ ∑ _j : Fin d, eps ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
        _ = (d : ℝ) * eps ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < ((d : ℝ) + 1) ^ 2 * eps ^ 2 := by
            have hd_lt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) d]
            exact mul_lt_mul_of_pos_right hd_lt (sq_pos_of_pos heps_pos)
        _ = (gap / 4) ^ 2 := by
            have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
            simp only [eps]
            field_simp [hd1]
    nlinarith [dist_nonneg (x := ratCenter q) (y := a)]
  obtain ⟨rq, hrq_lo, hrq_hi⟩ := exists_rat_btwn (show M + gap / 4 < r - gap / 4 by linarith)
  refine ⟨(q, rq), ?_, ?_⟩
  · intro x hx
    rw [ratOpenBall, Metric.mem_ball] at hx
    rw [Metric.mem_ball]
    have htri := dist_triangle x (ratCenter q) a
    linarith
  · intro i
    constructor
    · intro hi
      rw [ratOpenBall, Metric.mem_ball] at hi
      rw [Metric.mem_ball]
      have htri := dist_triangle (S i) (ratCenter q) a
      linarith
    · intro hi
      have hiI : i ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      have hdi : dist (S i) a ≤ M := hi_max i hiI
      rw [ratOpenBall, Metric.mem_ball]
      have htri := dist_triangle (S i) a (ratCenter q)
      rw [dist_comm a (ratCenter q)] at htri
      linarith

/-- Helper: the count `empiricalBallCount S B` is measurable in `S` whenever `MeasurableSet B`. -/
private theorem measurable_empiricalBallCount {d n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    Measurable fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ (empiricalBallCount S B : ℝ) := by
  classical
  have hEq : (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ (empiricalBallCount S B : ℝ)) =
      fun S ↦ ∑ i : Fin n, Set.indicator B (fun _ ↦ (1 : ℝ)) (S i) := by
    ext S
    unfold empiricalBallCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Set.indicator_apply]
  rw [hEq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact (measurable_const.indicator hB).comp (measurable_pi_apply i)

/-! ### Step 3: Ghost-Sample Chebyshev Bound ($\ge 1/2$) -/

/-- Helper: Chebyshev bound for the empirical frequency of a measurable set `B` in an i.i.d. sample
of size `n ≥ 1`: with probability at least `1 / 2`, `|S' ∩ B| / n ≤ μ(B) + √(2 * μ(B) / n)`. -/
private theorem ghost_sample_prob_ge_half {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    (1 / 2 : ℝ≥0∞) ≤
      Measure.pi (fun _ : Fin n ↦ μ)
        {S' | (empiricalBallCount S' B : ℝ) / (n : ℝ) ≤
          μ.real B + Real.sqrt (2 * μ.real B / (n : ℝ))} := by
  classical
  let μn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ : Fin n ↦ μ)
  let p : ℝ := μ.real B
  have hp_nonneg : 0 ≤ p := measureReal_nonneg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  let good : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {S' | (empiricalBallCount S' B : ℝ) / (n : ℝ) ≤ p + Real.sqrt (2 * p / (n : ℝ))}
  let bad : Set (Fin n → EuclideanSpace ℝ (Fin d)) := goodᶜ
  have hmeas_good : MeasurableSet good :=
    measurableSet_le ((measurable_empiricalBallCount hB).div_const _) measurable_const
  have hmeas_bad : MeasurableSet bad := hmeas_good.compl
  suffices hbad_le : μn bad ≤ (1 / 2 : ℝ≥0∞) by
    have hcompl : μn bad = 1 - μn good := prob_compl_eq_one_sub hmeas_good
    rw [hcompl] at hbad_le
    have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
      rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    have h1 := tsub_le_iff_right.1 hbad_le
    have h2 : (1 / 2 : ℝ≥0∞) + 1 / 2 ≤ μn good + 1 / 2 := by
      rw [hhalf, add_comm]
      exact h1
    exact (ENNReal.add_le_add_iff_right (by norm_num)).1 h2
  rcases eq_or_lt_of_le hp_nonneg with hp0 | hp_pos
  · -- When `p = 0`, `μ B = 0`, so `bad ⊆ ⋃ i, {S' | S' i ∈ B}` has measure `0`.
    have hμB0 : μ B = 0 := by
      have hne : μ B ≠ ∞ := measure_ne_top _ _
      exact (ENNReal.toReal_eq_zero_iff (μ B)).1 hp0.symm |>.resolve_right hne
    have hbad_sub : bad ⊆ ⋃ i : Fin n, {S' | S' i ∈ B} := by
      intro S' hS'
      simp only [bad, good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ← hp0, mul_zero,
        zero_div, Real.sqrt_zero, add_zero] at hS'
      have hpos_cnt : 0 < empiricalBallCount S' B := by
        by_contra h0
        have : empiricalBallCount S' B = 0 := by omega
        rw [this, Nat.cast_zero, zero_div] at hS'
        exact lt_irrefl _ hS'
      obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos_cnt
      exact Set.mem_iUnion.2 ⟨i, (Finset.mem_filter.1 hi).2⟩
    calc μn bad ≤ μn (⋃ i : Fin n, {S' | S' i ∈ B}) := measure_mono hbad_sub
      _ ≤ ∑ i : Fin n, μn {S' | S' i ∈ B} := measure_iUnion_fintype_le _ _
      _ = ∑ _i : Fin n, μ B := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).measure_preimage hB.nullMeasurableSet
      _ = 0 := by simp [hμB0]
      _ ≤ (1 / 2 : ℝ≥0∞) := zero_le
  · -- Positive `p > 0`: centered variance bound `∫ (∑ (1_B(S'_i) - p))^2 ≤ n * p`.
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Set.indicator B (fun _ ↦ (1 : ℝ)) x - p
    have hf_meas : Measurable f := (measurable_const.indicator hB).sub measurable_const
    have hf_int : Integrable f μ :=
      ((integrable_const (1 : ℝ)).indicator hB).sub (integrable_const p)
    have hf_mean : ∫ x, f x ∂μ = 0 := by
      have h1 : ∫ x, f x ∂μ = (∫ x, Set.indicator B (fun _ ↦ (1 : ℝ)) x ∂μ) - ∫ _x, p ∂μ :=
        integral_sub ((integrable_const (1 : ℝ)).indicator hB) (integrable_const p)
      rw [h1, integral_indicator_const _ hB, smul_eq_mul, mul_one, integral_const, probReal_univ,
        one_smul, sub_self]
    have hf_sq_le : ∫ x, f x ^ 2 ∂μ ≤ p := by
      have hsq_eq : ∀ x, f x ^ 2 =
          (1 - 2 * p) * Set.indicator B (fun _ ↦ (1 : ℝ)) x + p ^ 2 := by
        intro x
        by_cases hx : x ∈ B
        · simp [f, hx]; ring
        · simp [f, hx]
      simp_rw [hsq_eq]
      have hi1 : Integrable (fun x ↦ (1 - 2 * p) * Set.indicator B (fun _ ↦ (1 : ℝ)) x) μ :=
        ((integrable_const (1 : ℝ)).indicator hB).const_mul _
      rw [integral_add hi1 (integrable_const _), integral_const_mul,
        integral_indicator_const _ hB, smul_eq_mul, mul_one, integral_const, probReal_univ,
        one_smul]
      nlinarith [sq_nonneg p]
    -- Independence of coordinates `i ≠ j` under `μn`.
    have hindep :
        iIndepFun (fun (i : Fin n) (S' : Fin n → EuclideanSpace ℝ (Fin d)) ↦ f (S' i)) μn :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ hf_meas.aemeasurable
    have hprod_int : ∀ i j : Fin n, Integrable (fun S' ↦ f (S' i) * f (S' j)) μn := by
      intro i j
      have hbd : ∀ S' : Fin n → EuclideanSpace ℝ (Fin d), ‖f (S' i) * f (S' j)‖ ≤ (1 + p) ^ 2 := by
        intro S'
        have h1 : |f (S' i)| ≤ 1 + p := by
          by_cases hx : S' i ∈ B
          · simp only [f, Set.indicator_of_mem hx, abs_le]; constructor <;> linarith
          · simp only [f, Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg hp_nonneg]
            linarith
        have h2 : |f (S' j)| ≤ 1 + p := by
          by_cases hx : S' j ∈ B
          · simp only [f, Set.indicator_of_mem hx, abs_le]; constructor <;> linarith
          · simp only [f, Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg hp_nonneg]
            linarith
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      exact Integrable.of_bound
        ((hf_meas.comp (measurable_pi_apply i)).mul
          (hf_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
        ((1 + p) ^ 2) (Filter.Eventually.of_forall hbd)
    have hcross_zero : ∀ i j : Fin n, i ≠ j → ∫ S', f (S' i) * f (S' j) ∂μn = 0 := by
      intro i j hij
      have hpair := hindep.indepFun hij
      rw [hpair.integral_fun_mul_eq_mul_integral
        (hf_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hf_meas.comp (measurable_pi_apply j)).aestronglyMeasurable]
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
      have hi : ∫ S', f (S' i) ∂μn = ∫ x, f x ∂μ := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable]
      rw [hi, hf_mean, zero_mul]
    have hdiag_le : ∀ i : Fin n, ∫ S', f (S' i) * f (S' i) ∂μn ≤ p := by
      intro i
      simp_rw [← sq]
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
      have hi : ∫ S', f (S' i) ^ 2 ∂μn = ∫ x, f x ^ 2 ∂μ := by
        rw [← hmp.map_eq,
          integral_map hmp.measurable.aemeasurable (hf_meas.pow_const 2).aestronglyMeasurable]
      rw [hi]
      exact hf_sq_le
    let Y : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun S' ↦ (∑ i : Fin n, f (S' i)) ^ 2
    have hY_eq : ∀ S', Y S' = ∑ i : Fin n, ∑ j : Fin n, f (S' i) * f (S' j) := fun S' ↦ by
      simp only [Y, sq, Finset.sum_mul_sum]
    have hint_sum_gen : ∀ (s : Finset (Fin n))
        (g : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ),
        (∀ a ∈ s, Integrable (g a) μn) →
        Integrable (fun S' ↦ ∑ a ∈ s, g a S') μn ∧
          ∫ S', (∑ a ∈ s, g a S') ∂μn = ∑ a ∈ s, ∫ S', g a S' ∂μn := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hga := hg a (Finset.mem_insert_self _ _)
        have hgs := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
        have heq : (fun S' ↦ ∑ x ∈ insert a s, g x S') =
            fun S' ↦ g a S' + ∑ x ∈ s, g x S' := by
          ext S'; exact Finset.sum_insert ha
        rw [heq, Finset.sum_insert ha]
        exact ⟨hga.add hgs.1, by rw [integral_add hga hgs.1, hgs.2]⟩
    have hY_int : Integrable Y μn := by
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun S' ↦ ∑ j : Fin n, f (S' i) * f (S' j)) μn := fun i _ ↦
        (hint_sum_gen Finset.univ (fun j S' ↦ f (S' i) * f (S' j))
          fun j _ ↦ hprod_int i j).1
      have hY_fn : Y = fun S' ↦ ∑ i : Fin n, ∑ j : Fin n, f (S' i) * f (S' j) := funext hY_eq
      rw [hY_fn]
      exact (hint_sum_gen Finset.univ _ h1).1
    have hY_integral_le : ∫ S', Y S' ∂μn ≤ (n : ℝ) * p := by
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun S' ↦ ∑ j : Fin n, f (S' i) * f (S' j)) μn := fun i _ ↦
        (hint_sum_gen Finset.univ (fun j S' ↦ f (S' i) * f (S' j))
          fun j _ ↦ hprod_int i j).1
      calc ∫ S', Y S' ∂μn
          = ∑ i : Fin n, ∫ S', (∑ j : Fin n, f (S' i) * f (S' j)) ∂μn := by
            simp_rw [hY_eq]
            exact (hint_sum_gen Finset.univ _ h1).2
        _ = ∑ i : Fin n, ∑ j : Fin n, ∫ S', f (S' i) * f (S' j) ∂μn := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (hint_sum_gen Finset.univ (fun j S' ↦ f (S' i) * f (S' j))
              fun j _ ↦ hprod_int i j).2
        _ = ∑ i : Fin n, ∫ S', f (S' i) * f (S' i) ∂μn := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · intro j _ hji; exact hcross_zero i j hji.symm
            · intro h; exact absurd (Finset.mem_univ i) h
        _ ≤ ∑ _i : Fin n, p := Finset.sum_le_sum fun i _ ↦ hdiag_le i
        _ = (n : ℝ) * p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- On `bad`, `2 * n * p ≤ Y S'`.
    have hbad_ge : ∀ S' ∈ bad, 2 * (n : ℝ) * p ≤ Y S' := by
      intro S' hS'
      simp only [bad, good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hS'
      have hsum_eq : ∑ i : Fin n, f (S' i) = (empiricalBallCount S' B : ℝ) - (n : ℝ) * p := by
        simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        congr 1
        unfold empiricalBallCount
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Set.indicator_apply]
      have hdiff_gt : (n : ℝ) * Real.sqrt (2 * p / (n : ℝ)) < ∑ i : Fin n, f (S' i) := by
        rw [hsum_eq]
        have hmul := (lt_div_iff₀ hn_pos).1 (show p + Real.sqrt (2 * p / (n : ℝ)) <
          (empiricalBallCount S' B : ℝ) / (n : ℝ) from hS')
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hdiff_gt.le 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hsimp : (n : ℝ) ^ 2 * (2 * p / (n : ℝ)) = 2 * (n : ℝ) * p := by
        field_simp [hn_pos.ne']
      linarith
    have hmarkov : (2 * (n : ℝ) * p) * μn.real bad ≤ ∫ S', Y S' ∂μn := by
      calc (2 * (n : ℝ) * p) * μn.real bad
          = ∫ _S' in bad, (2 * (n : ℝ) * p) ∂μn := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ S' in bad, Y S' ∂μn := by
            apply setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              hY_int.integrableOn hmeas_bad
            exact hbad_ge
        _ ≤ ∫ S', Y S' ∂μn :=
            setIntegral_le_integral hY_int (Filter.Eventually.of_forall fun S' ↦ sq_nonneg _)
    have hreal_le : μn.real bad ≤ 1 / 2 := by
      have h2np : 0 < 2 * (n : ℝ) * p := by positivity
      have : (2 * (n : ℝ) * p) * μn.real bad ≤ (2 * (n : ℝ) * p) * (1 / 2) := by linarith
      exact le_of_mul_le_mul_left this h2np
    calc μn bad = ENNReal.ofReal (μn.real bad) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_le_ofReal hreal_le
      _ = (1 / 2 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-! ### Step 4: Algebraic Ratio & Completing-the-Square Helpers -/

/-- Algebraic core of the relative-deviation symmetrization:
if `p̂₁ > p + α^2 + α √p` and `0 ≤ p̂₂ ≤ p + η α √p` with `0 ≤ η ≤ 1` and `0 < α`, then
`((1 - η)^2 / 2) * α^2 * (p̂₁ + p̂₂) ≤ (p̂₁ - p̂₂)^2` and `0 ≤ p̂₁ - p̂₂`. -/
private theorem relative_dev_ratio_sq {p p1 p2 α η : ℝ}
    (hp : 0 ≤ p) (hα : 0 < α) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (h1 : p + α ^ 2 + α * Real.sqrt p < p1) (h2 : p2 ≤ p + η * α * Real.sqrt p) :
    0 < p1 - p2 ∧ ((1 - η) ^ 2 / 2) * α ^ 2 * (p1 + p2) ≤ (p1 - p2) ^ 2 := by
  let δ1 : ℝ := p1 - (p + α ^ 2 + α * Real.sqrt p)
  let δ2 : ℝ := (p + η * α * Real.sqrt p) - p2
  have hδ1 : 0 < δ1 := sub_pos.2 h1
  have hδ2 : 0 ≤ δ2 := sub_nonneg.2 h2
  have hs_eq : p1 - p2 = α ^ 2 + (1 - η) * α * Real.sqrt p + δ1 + δ2 := by
    simp only [δ1, δ2]; ring
  have ht_eq : p1 + p2 = 2 * p + (1 + η) * α * Real.sqrt p + α ^ 2 + δ1 - δ2 := by
    simp only [δ1, δ2]; ring
  have hs_pos : 0 < p1 - p2 := by
    rw [hs_eq]
    have hsp : 0 ≤ (1 - η) * α * Real.sqrt p := by positivity
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
    linarith
  refine ⟨hs_pos, ?_⟩
  have hp_sq : p = Real.sqrt p ^ 2 := (Real.sq_sqrt hp).symm
  let r := Real.sqrt p
  have hr : 0 ≤ r := Real.sqrt_nonneg p
  let A : ℝ := α ^ 2 + (1 - η) * α * r
  have hA_nonneg : 0 ≤ A := by positivity
  have hbase : ((1 - η) ^ 2 / 2) * α ^ 2 * (2 * r ^ 2 + (1 + η) * α * r + α ^ 2) ≤ A ^ 2 := by
    have h1η : 0 ≤ 1 - η := by linarith
    have h1η_le : (1 - η) ^ 2 ≤ 1 := by nlinarith
    have hcross : ((1 - η) ^ 2 / 2) * (1 + η) ≤ 2 * (1 - η) := by nlinarith
    have hdiff : A ^ 2 - ((1 - η) ^ 2 / 2) * α ^ 2 * (2 * r ^ 2 + (1 + η) * α * r + α ^ 2) =
        α ^ 4 * (1 - (1 - η) ^ 2 / 2) +
          α ^ 3 * r * (2 * (1 - η) - ((1 - η) ^ 2 / 2) * (1 + η)) := by
      simp only [A]; ring
    have ht1 : 0 ≤ α ^ 4 * (1 - (1 - η) ^ 2 / 2) := by
      have : 0 ≤ 1 - (1 - η) ^ 2 / 2 := by linarith
      positivity
    have ht2 : 0 ≤ α ^ 3 * r * (2 * (1 - η) - ((1 - η) ^ 2 / 2) * (1 + η)) := by
      have : 0 ≤ 2 * (1 - η) - ((1 - η) ^ 2 / 2) * (1 + η) := by linarith
      positivity
    linarith
  have hcoeff_δ1 : ((1 - η) ^ 2 / 2) * α ^ 2 * δ1 ≤ 2 * α ^ 2 * δ1 := by
    have h1η_le : (1 - η) ^ 2 ≤ 1 := by nlinarith
    have hα2δ : 0 ≤ α ^ 2 * δ1 := by positivity
    nlinarith
  have hδ2_nonneg : 0 ≤ ((1 - η) ^ 2 / 2) * α ^ 2 * δ2 := by positivity
  have hs_sq_ge : A ^ 2 + 2 * α ^ 2 * δ1 ≤ (p1 - p2) ^ 2 := by
    rw [hs_eq]
    have h1' : (A + (δ1 + δ2)) ^ 2 = A ^ 2 + 2 * A * (δ1 + δ2) + (δ1 + δ2) ^ 2 := by ring
    have h2' : 2 * α ^ 2 * δ1 ≤ 2 * A * (δ1 + δ2) := by
      have hA_ge : α ^ 2 ≤ A := by
        simp only [A]; linarith [show 0 ≤ (1 - η) * α * r by positivity]
      nlinarith
    have h3' : A + (δ1 + δ2) = α ^ 2 + (1 - η) * α * r + δ1 + δ2 := by simp only [A]; ring
    nlinarith [sq_nonneg (δ1 + δ2)]
  have ht_eq' : p1 + p2 = 2 * r ^ 2 + (1 + η) * α * r + α ^ 2 + δ1 - δ2 := by
    have hr2 : r ^ 2 = p := Real.sq_sqrt hp
    rw [hr2]
    exact ht_eq
  rw [ht_eq']
  linarith

/-- Completing-the-square numerical bound for Lemma `lem_VC`:
for `d ≥ 1`, `n ≥ 1`, `0 < δ < 1`, `L = log (16 * n / δ)`, and `η = 1 / √(2 * (d + 2) * L)`,
`2 * (e * (2 * n) / (d + 1)) ^ (d + 1) * exp (-(1 - η)^2 * (d + 2) * L) ≤ δ`. -/
private theorem vc_final_exp_bound {d n : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := Real.log (16 * (n : ℝ) / δ)
    let η := 1 / Real.sqrt (2 * ((d : ℝ) + 2) * L)
    2 * (Real.exp 1 * (2 * (n : ℝ)) / ((d : ℝ) + 1)) ^ (d + 1) *
        Real.exp (-((1 - η) ^ 2 * ((d : ℝ) + 2) * L)) ≤ δ := by
  intro L η
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have harg_gt : 1 < 16 * (n : ℝ) / δ := by
    rw [one_lt_div hδ0]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hL_pos : 0 < L := Real.log_pos harg_gt
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  -- Expand `(1 - η)^2 * (d + 2) * L = (d + 1) * L + L - √(2 * (d + 2) * L) + 1 / 2`.
  have hexp_split : -((1 - η) ^ 2 * ((d : ℝ) + 2) * L) ≤
      -((d : ℝ) + 1) * L + ((d : ℝ) + 1) / 2 := by
    have h2dL_pos : 0 < 2 * ((d : ℝ) + 2) * L := by positivity
    have hη_sq : η ^ 2 * ((d : ℝ) + 2) * L = 1 / 2 := by
      simp only [η, one_div, inv_pow, Real.sq_sqrt h2dL_pos.le]
      field_simp [h2dL_pos.ne']
    have h2η : 2 * η * ((d : ℝ) + 2) * L = Real.sqrt (2 * ((d : ℝ) + 2) * L) := by
      simp only [η, one_div]
      have hsr : Real.sqrt (2 * ((d : ℝ) + 2) * L) ≠ 0 := (Real.sqrt_pos.2 h2dL_pos).ne'
      have hsq := Real.sq_sqrt h2dL_pos.le
      rw [sq] at hsq
      calc 2 * (Real.sqrt (2 * ((d : ℝ) + 2) * L))⁻¹ * ((d : ℝ) + 2) * L
          = (Real.sqrt (2 * ((d : ℝ) + 2) * L))⁻¹ * (2 * ((d : ℝ) + 2) * L) := by ring
        _ = (Real.sqrt (2 * ((d : ℝ) + 2) * L))⁻¹ *
              (Real.sqrt (2 * ((d : ℝ) + 2) * L) * Real.sqrt (2 * ((d : ℝ) + 2) * L)) := by
            rw [hsq]
        _ = Real.sqrt (2 * ((d : ℝ) + 2) * L) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsr, one_mul]
    have hcs : Real.sqrt (2 * ((d : ℝ) + 2) * L) ≤ L + ((d : ℝ) + 2) / 2 := by
      have hsq_nonneg : 0 ≤ (Real.sqrt L - Real.sqrt (((d : ℝ) + 2) / 2)) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt L * Real.sqrt (((d : ℝ) + 2) / 2) =
          Real.sqrt (2 * ((d : ℝ) + 2) * L) / 2 := by
        rw [← Real.sqrt_mul hL_pos.le]
        have heq : L * (((d : ℝ) + 2) / 2) = (2 * ((d : ℝ) + 2) * L) / 4 := by ring
        rw [heq, Real.sqrt_div h2dL_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      nlinarith [Real.sq_sqrt hL_pos.le, Real.sq_sqrt (show 0 ≤ ((d : ℝ) + 2) / 2 by positivity)]
    have hexpand : (1 - η) ^ 2 * ((d : ℝ) + 2) * L =
        ((d : ℝ) + 2) * L - 2 * η * ((d : ℝ) + 2) * L + η ^ 2 * ((d : ℝ) + 2) * L := by ring
    rw [hexpand, h2η, hη_sq]
    linarith
  have hexp_le : Real.exp (-((1 - η) ^ 2 * ((d : ℝ) + 2) * L)) ≤
      (δ / (16 * (n : ℝ))) ^ (d + 1) * Real.exp (1 / 2) ^ (d + 1) := by
    calc Real.exp (-((1 - η) ^ 2 * ((d : ℝ) + 2) * L))
        ≤ Real.exp (-((d : ℝ) + 1) * L + ((d : ℝ) + 1) / 2) := Real.exp_le_exp.2 hexp_split
      _ = Real.exp (-((d : ℝ) + 1) * L) * Real.exp (((d : ℝ) + 1) / 2) := Real.exp_add _ _
      _ = (Real.exp (-L)) ^ (d + 1) * (Real.exp (1 / 2)) ^ (d + 1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 2 <;> (push_cast; ring)
      _ = (δ / (16 * (n : ℝ))) ^ (d + 1) * Real.exp (1 / 2) ^ (d + 1) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hprod_eq :
      (Real.exp 1 * (2 * (n : ℝ)) / ((d : ℝ) + 1)) ^ (d + 1) *
        ((δ / (16 * (n : ℝ))) ^ (d + 1) * Real.exp (1 / 2) ^ (d + 1)) =
      (Real.exp 1 * Real.exp (1 / 2) / (8 * ((d : ℝ) + 1))) ^ (d + 1) * δ ^ (d + 1) := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    field_simp [hn_pos.ne', hd1_pos.ne']
    ring
  -- `e^(3/2) < 5` and `8 * (d + 1) ≥ 16`, so `e^(3/2) / (8 * (d + 1)) ≤ 5 / 16 < 1 / 2`.
  have he32 : Real.exp 1 * Real.exp (1 / 2) < 5 := by
    have hsq : (Real.exp 1 * Real.exp (1 / 2)) ^ 2 < 5 ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      have h3 : (2 : ℕ) * (1 : ℝ) + (2 : ℕ) * (1 / 2 : ℝ) = 3 := by norm_num
      rw [h3, show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : Real.exp 1 ^ 3 < (2.72 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.72 : ℝ) ^ 3 < 5 ^ 2 by norm_num]
    nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2)]
  have hfrac_le : Real.exp 1 * Real.exp (1 / 2) / (8 * ((d : ℝ) + 1)) ≤ 1 / 2 := by
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpow_half : (Real.exp 1 * Real.exp (1 / 2) / (8 * ((d : ℝ) + 1))) ^ (d + 1) ≤ 1 / 4 := by
    calc (Real.exp 1 * Real.exp (1 / 2) / (8 * ((d : ℝ) + 1))) ^ (d + 1)
        ≤ (1 / 2 : ℝ) ^ (d + 1) := pow_le_pow_left₀ (by positivity) hfrac_le (d + 1)
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hδ_pow : δ ^ (d + 1) ≤ δ := by
    calc δ ^ (d + 1) = δ ^ d * δ := pow_succ δ d
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (pow_le_one₀ hδ0.le hδ1.le) hδ0.le
      _ = δ := one_mul δ
  calc 2 * (Real.exp 1 * (2 * (n : ℝ)) / ((d : ℝ) + 1)) ^ (d + 1) *
          Real.exp (-((1 - η) ^ 2 * ((d : ℝ) + 2) * L))
      ≤ 2 * (Real.exp 1 * (2 * (n : ℝ)) / ((d : ℝ) + 1)) ^ (d + 1) *
          ((δ / (16 * (n : ℝ))) ^ (d + 1) * Real.exp (1 / 2) ^ (d + 1)) := by
        gcongr
    _ = 2 * ((Real.exp 1 * Real.exp (1 / 2) / (8 * ((d : ℝ) + 1))) ^ (d + 1) * δ ^ (d + 1)) := by
        rw [mul_assoc, hprod_eq]
    _ ≤ 2 * ((1 / 4 : ℝ) * δ) := by
        gcongr
    _ ≤ δ := by linarith

/-! ### Step 5: Main Theorems — Lemma `lem_VC` for Open and Closed Balls -/

/-- **Lemma `lem_VC` (open balls)** (`main.tex:684-688`):
for any dimension `d`, sample size `n ≥ 1`, confidence `0 < δ < 1`, and probability distribution
`μ` over `EuclideanSpace ℝ (Fin d)`, with probability at least `1 - δ` over an i.i.d. sample
`S ~ μ^n`, EVERY open ball `B = Metric.ball a r` satisfies
`|S ∩ B| / n ≤ μ(B) + α_n^2 + α_n * √(μ(B))`, where `α_n = vcAlpha d n δ`. -/
theorem vc_openBall_relative_deviation {d n : ℕ} {δ : ℝ} (hn : 1 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (1 - δ) ≤
      Measure.pi (fun _ : Fin n ↦ μ)
        {S | ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ),
          (empiricalBallCount S (Metric.ball a r) : ℝ) / (n : ℝ) ≤
            μ.real (Metric.ball a r) + vcAlpha d n δ ^ 2 +
              vcAlpha d n δ * Real.sqrt (μ.real (Metric.ball a r))} := by
  classical
  let μn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ : Fin n ↦ μ)
  let α : ℝ := vcAlpha d n δ
  have hα_nonneg : 0 ≤ α := vcAlpha_nonneg d n δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  -- Trivial case 0: `d = 0` (`EuclideanSpace ℝ (Fin 0)` is a subsingleton, so every ball is `∅` or
  -- `Set.univ`, whence `|S ∩ B| / n = μ.real B` identically!).
  by_cases hd0 : d = 0
  · subst hd0
    have hall : ∀ S : Fin n → EuclideanSpace ℝ (Fin 0),
        ∀ (a : EuclideanSpace ℝ (Fin 0)) (r : ℝ),
          (empiricalBallCount S (Metric.ball a r) : ℝ) / (n : ℝ) ≤
            μ.real (Metric.ball a r) + α ^ 2 + α * Real.sqrt (μ.real (Metric.ball a r)) := by
      intro S a r
      by_cases hr : 0 < r
      · have hball_univ : Metric.ball a r = Set.univ := by
          ext x
          have hxa : x = a := Subsingleton.elim x a
          simp [hxa, hr]
        rw [hball_univ, probReal_univ]
        have hcnt : (empiricalBallCount S Set.univ : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]
          exact_mod_cast empiricalBallCount_le S Set.univ
        nlinarith [sq_nonneg α, Real.sqrt_nonneg (1 : ℝ)]
      · have hball_emp : Metric.ball a r = ∅ := Metric.ball_eq_empty.2 (not_lt.1 hr)
        rw [hball_emp]
        have hcnt0 : empiricalBallCount S ∅ = 0 := by simp [empiricalBallCount]
        rw [hcnt0, Nat.cast_zero, zero_div]
        positivity
    have huniv : {S : Fin n → EuclideanSpace ℝ (Fin 0) |
        ∀ a r, (empiricalBallCount S (Metric.ball a r) : ℝ) / (n : ℝ) ≤
          μ.real (Metric.ball a r) + α ^ 2 + α * Real.sqrt (μ.real (Metric.ball a r))} =
        Set.univ := Set.eq_univ_iff_forall.2 hall
    rw [show Measure.pi (fun _ : Fin n ↦ μ) _ = 1 by rw [huniv]; exact measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  have hd : 1 ≤ d := by omega
  -- Trivial case 1: `1 ≤ α` (then `α^2 ≥ 1 ≥ |S ∩ B| / n` holds for all `S, a, r`).
  by_cases hα1 : 1 ≤ α
  · have hall : ∀ S : Fin n → EuclideanSpace ℝ (Fin d),
        ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ),
          (empiricalBallCount S (Metric.ball a r) : ℝ) / (n : ℝ) ≤
            μ.real (Metric.ball a r) + α ^ 2 + α * Real.sqrt (μ.real (Metric.ball a r)) := by
      intro S a r
      have hcnt : (empiricalBallCount S (Metric.ball a r) : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast empiricalBallCount_le S (Metric.ball a r)
      have hα2 : 1 ≤ α ^ 2 := by nlinarith
      have h0 : 0 ≤ μ.real (Metric.ball a r) := measureReal_nonneg
      have h0' : 0 ≤ α * Real.sqrt (μ.real (Metric.ball a r)) := by positivity
      linarith
    have huniv : {S : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ a r, (empiricalBallCount S (Metric.ball a r) : ℝ) / (n : ℝ) ≤
          μ.real (Metric.ball a r) + α ^ 2 + α * Real.sqrt (μ.real (Metric.ball a r))} =
        Set.univ := Set.eq_univ_iff_forall.2 hall
    rw [show Measure.pi (fun _ : Fin n ↦ μ) _ = 1 by rw [huniv]; exact measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  -- Main case: `1 ≤ d` and `α < 1`.
  push Not at hα1
  let L : ℝ := Real.log (16 * (n : ℝ) / δ)
  have h16_gt : 16 < 16 * (n : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos 1]
    have hlog := Real.log_lt_log (Real.exp_pos 2) (lt_trans he2 h16_gt)
    rwa [Real.log_exp] at hlog
  have hL_pos : 0 < L := by linarith
  have hα_sq : α ^ 2 = 4 * ((d : ℝ) + 2) * L / (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hα_pos : 0 < α := Real.sqrt_pos.2 (by positivity)
  -- From `α < 1`, we get `4 * (d + 2) * L < n`, hence `d + 1 ≤ 2 * n`.
  have hd1_le_2n : d + 1 ≤ 2 * n := by
    have hlt1 : 4 * ((d : ℝ) + 2) * L / (n : ℝ) < 1 := by
      rw [← hα_sq]; nlinarith
    have hlt2 : 4 * ((d : ℝ) + 2) * L < (n : ℝ) := (div_lt_one hn_pos).1 hlt1
    have hlt3 : ((d : ℝ) + 1) ≤ 2 * (n : ℝ) := by nlinarith
    exact_mod_cast hlt3
  let η : ℝ := 1 / Real.sqrt (2 * ((d : ℝ) + 2) * L)
  have hη_pos : 0 < η := by positivity
  have hη_lt1 : η < 1 := by
    simp only [η, one_div]
    rw [inv_lt_one_iff₀]
    right
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  -- Exact identity: `η * α * √p = √(2 * p / n)`.
  have hηα_eq : ∀ p : ℝ, 0 ≤ p → η * α * Real.sqrt p = Real.sqrt (2 * p / (n : ℝ)) := by
    intro p hp
    have hsq : (η * α * Real.sqrt p) ^ 2 = 2 * p / (n : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hp, hα_sq]
      simp only [η, one_div, inv_pow, Real.sq_sqrt (show 0 ≤ 2 * ((d : ℝ) + 2) * L by positivity)]
      have hne : 2 * ((d : ℝ) + 2) * L ≠ 0 := by positivity
      field_simp [hne, hn_pos.ne']
      ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  -- Define bad event `E` and rational double-sample event `J`.
  let good : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {S | ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      (empiricalBallCount S (Metric.ball a r) : ℝ) / (n : ℝ) ≤
        μ.real (Metric.ball a r) + α ^ 2 + α * Real.sqrt (μ.real (Metric.ball a r))}
  let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) := goodᶜ
  -- Show `E` equals the countable union over rational open balls `b : (Fin d → ℚ) × ℚ`.
  have hE_eq : E = ⋃ b : (Fin d → ℚ) × ℚ,
      {S | μ.real (ratOpenBall b) + α ^ 2 + α * Real.sqrt (μ.real (ratOpenBall b)) <
        (empiricalBallCount S (ratOpenBall b) : ℝ) / (n : ℝ)} := by
    ext S
    simp only [E, good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion]
    constructor
    · rintro ⟨a, r, hgt⟩
      have hne : ∃ i : Fin n, S i ∈ Metric.ball a r := by
        have hpos_cnt : 0 < empiricalBallCount S (Metric.ball a r) := by
          by_contra h0
          have heq0 : empiricalBallCount S (Metric.ball a r) = 0 := by omega
          rw [heq0, Nat.cast_zero, zero_div] at hgt
          have : 0 ≤ μ.real (Metric.ball a r) + α ^ 2 +
              α * Real.sqrt (μ.real (Metric.ball a r)) := by
            have := measureReal_nonneg (μ := μ) (s := Metric.ball a r)
            positivity
          linarith
        obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos_cnt
        exact ⟨i, (Finset.mem_filter.1 hi).2⟩
      obtain ⟨b, hb_sub, hb_iff⟩ := exists_ratOpenBall_subset_same_inter S a r hne
      refine ⟨b, ?_⟩
      have hcnt_eq : empiricalBallCount S (ratOpenBall b) =
          empiricalBallCount S (Metric.ball a r) := by
        unfold empiricalBallCount
        congr 1
        ext i
        simp [hb_iff i]
      have hμ_le : μ.real (ratOpenBall b) ≤ μ.real (Metric.ball a r) :=
        measureReal_mono hb_sub (measure_ne_top _ _)
      have hsr_le : Real.sqrt (μ.real (ratOpenBall b)) ≤ Real.sqrt (μ.real (Metric.ball a r)) :=
        Real.sqrt_le_sqrt hμ_le
      rw [hcnt_eq]
      nlinarith
    · rintro ⟨b, hgt⟩
      exact ⟨ratCenter b.1, b.2, hgt⟩
  have hmeas_E : MeasurableSet E := by
    rw [hE_eq]
    refine MeasurableSet.iUnion fun b ↦ ?_
    exact measurableSet_lt measurable_const
      ((measurable_empiricalBallCount Metric.isOpen_ball.measurableSet).div_const _)
  have hmeas_good : MeasurableSet good := by
    have : good = Eᶜ := (compl_compl good).symm
    rw [this]; exact hmeas_E.compl
  let J : Set ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
    ⋃ b : (Fin d → ℚ) × ℚ,
      {z | μ.real (ratOpenBall b) + α ^ 2 + α * Real.sqrt (μ.real (ratOpenBall b)) <
          (empiricalBallCount z.1 (ratOpenBall b) : ℝ) / (n : ℝ) ∧
        (empiricalBallCount z.2 (ratOpenBall b) : ℝ) / (n : ℝ) ≤
          μ.real (ratOpenBall b) + η * α * Real.sqrt (μ.real (ratOpenBall b))}
  have hmeas_J : MeasurableSet J := by
    refine MeasurableSet.iUnion fun b ↦ ?_
    have hB : MeasurableSet (ratOpenBall b) := Metric.isOpen_ball.measurableSet
    exact (measurableSet_lt measurable_const
        (((measurable_empiricalBallCount hB).comp measurable_fst).div_const _)).inter
      (measurableSet_le (((measurable_empiricalBallCount hB).comp measurable_snd).div_const _)
        measurable_const)
  -- Ghost-sample fiber bound: `∀ S ∈ E, 1 / 2 ≤ μn (Prod.mk S ⁻¹' J)`.
  have hfib : ∀ S ∈ E, (1 / 2 : ℝ≥0∞) ≤ μn (Prod.mk S ⁻¹' J) := by
    intro S hS
    rw [hE_eq] at hS
    rcases Set.mem_iUnion.1 hS with ⟨b, hb⟩
    have hB : MeasurableSet (ratOpenBall b) := Metric.isOpen_ball.measurableSet
    have hghost := ghost_sample_prob_ge_half hn μ hB
    refine hghost.trans (measure_mono ?_)
    intro S' hS'
    rw [Set.mem_preimage]
    refine Set.mem_iUnion.2 ⟨b, hb, ?_⟩
    rw [hηα_eq _ measureReal_nonneg]
    exact hS'
  -- Step A: `μn E ≤ 2 * (μn.prod μn) J`.
  have hsymm_step1 : μn E ≤ 2 * μn.prod μn J :=
    measure_le_two_mul_measure_prod μn μn E hmeas_J hfib
  -- Step B: Swap Hoeffding bound on EVERY fixed `z = (S, S')`.
  let Kreal : ℝ := (Real.exp 1 * (2 * (n : ℝ)) / ((d : ℝ) + 1)) ^ (d + 1) *
    Real.exp (-((1 - η) ^ 2 * ((d : ℝ) + 2) * L))
  have hKreal_nonneg : 0 ≤ Kreal := by positivity
  have hswap_bound : ∀ z : (Fin n → EuclideanSpace ℝ (Fin d)) ×
      (Fin n → EuclideanSpace ℝ (Fin d)),
      ((Finset.univ.filter fun σ : Fin n → Bool ↦ swapSamples σ z ∈ J).card : ℝ≥0∞) ≤
        (2 ^ n : ℝ≥0∞) * ENNReal.ofReal Kreal := by
    intro z
    -- Combined sample `x : Fin (2 * n) → EuclideanSpace ℝ (Fin d)`.
    let x : Fin (2 * n) → EuclideanSpace ℝ (Fin d) := fun idx ↦
      if h : idx.val < n then z.1 ⟨idx.val, h⟩ else z.2 ⟨idx.val - n, by omega⟩
    let Rfin : Finset (Fin (2 * n) → Bool) :=
      Finset.univ.filter fun v ↦ v ∈ restriction (openBallClass d) x
    have hRfin_card : (Rfin.card : ℝ) ≤ (Real.exp 1 * (2 * (n : ℝ)) / ((d : ℝ) + 1)) ^ (d + 1) := by
      have hcoe : (Rfin : Set (Fin (2 * n) → Bool)) = restriction (openBallClass d) x := by
        ext v; simp [Rfin]
      have hncard : Rfin.card = (restriction (openBallClass d) x).ncard := by
        rw [← hcoe, Set.ncard_coe_finset]
      have hle1 : (Rfin.card : ℝ) ≤ (growthFunction (openBallClass d) (2 * n) : ℝ) := by
        rw [hncard]
        exact_mod_cast ncard_restriction_le_growthFunction (openBallClass d) x
      have hle2 := growthFunction_le_exp_one_mul_div_pow
        (C := openBallClass d) (d := d + 1) (m := 2 * n)
        (vcDim_openBallClass_le d) hd1_le_2n
      push_cast at hle2
      exact hle1.trans hle2
    -- For each pattern `v : Fin (2 * n) → Bool`, define the set of bad swaps `badSwaps v`.
    let ksum (v : Fin (2 * n) → Bool) : ℕ :=
      ∑ i : Fin n, ((v ⟨i.val, by omega⟩).toNat + (v ⟨n + i.val, by omega⟩).toNat)
    let coeff (v : Fin (2 * n) → Bool) (i : Fin n) : ℝ :=
      2 * (((v ⟨n + i.val, by omega⟩).toNat : ℝ) - ((v ⟨i.val, by omega⟩).toNat : ℝ))
    let thr (v : Fin (2 * n) → Bool) : ℝ :=
      Real.sqrt (((1 - η) ^ 2 / 2) * ((n : ℝ) * α ^ 2) * (ksum v : ℝ))
    let badSwaps (v : Fin (2 * n) → Bool) : Finset (Fin n → Bool) :=
      Finset.univ.filter fun σ : Fin n → Bool ↦
        0 < ksum v ∧ thr v ≤ ∑ i : Fin n, coeff v i * (((σ i).toNat : ℝ) - 1 / 2)
    -- Show `{σ | swapSamples σ z ∈ J} ⊆ Rfin.biUnion badSwaps`.
    have hcov : (Finset.univ.filter fun σ : Fin n → Bool ↦ swapSamples σ z ∈ J) ⊆
        Rfin.biUnion badSwaps := by
      intro σ hσ
      have hmemJ : swapSamples σ z ∈ J := (Finset.mem_filter.1 hσ).2
      rcases Set.mem_iUnion.1 hmemJ with ⟨b, h1, h2⟩
      let v : Fin (2 * n) → Bool := fun idx ↦ decide (x idx ∈ ratOpenBall b)
      have hv_R : v ∈ Rfin := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_restriction).2 ?_⟩
        refine ⟨fun u ↦ decide (u ∈ ratOpenBall b),
          ⟨ratCenter b.1, b.2, fun _ ↦ decide_eq_true_iff⟩, fun _ ↦ rfl⟩
      refine Finset.mem_biUnion.2 ⟨v, hv_R, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      let k1 : ℕ := empiricalBallCount (swapSamples σ z).1 (ratOpenBall b)
      let k2 : ℕ := empiricalBallCount (swapSamples σ z).2 (ratOpenBall b)
      -- Express `k1 + k2 = ksum v` and `k1 - k2 = ∑ i, coeff v i * ((σ i).toNat - 1/2)`.
      have hk1_eq : (k1 : ℝ) = ∑ i : Fin n,
          (if σ i then ((v ⟨n + i.val, by omega⟩).toNat : ℝ)
           else ((v ⟨i.val, by omega⟩).toNat : ℝ)) := by
        simp only [k1, empiricalBallCount, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fst_swapSamples_apply]
        have hnot : ¬ (n + i.val < n) := by omega
        cases hσi : σ i
        · simp only [Bool.false_eq_true, ↓reduceIte, v, x, i.isLt, ↓reduceDIte]
          by_cases hm : z.1 i ∈ ratOpenBall b <;> simp [hm]
        · simp only [↓reduceIte, v, x, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
          by_cases hm : z.2 i ∈ ratOpenBall b <;> simp [hm]
      have hk2_eq : (k2 : ℝ) = ∑ i : Fin n,
          (if σ i then ((v ⟨i.val, by omega⟩).toNat : ℝ)
           else ((v ⟨n + i.val, by omega⟩).toNat : ℝ)) := by
        simp only [k2, empiricalBallCount, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [snd_swapSamples_apply]
        have hnot : ¬ (n + i.val < n) := by omega
        cases hσi : σ i
        · simp only [Bool.false_eq_true, ↓reduceIte, v, x, hnot, ↓reduceDIte,
            Nat.add_sub_cancel_left]
          by_cases hm : z.2 i ∈ ratOpenBall b <;> simp [hm]
        · simp only [↓reduceIte, v, x, i.isLt, ↓reduceDIte]
          by_cases hm : z.1 i ∈ ratOpenBall b <;> simp [hm]
      have hsum_eq : (k1 : ℝ) + (k2 : ℝ) = (ksum v : ℝ) := by
        rw [hk1_eq, hk2_eq, ← Finset.sum_add_distrib]
        simp only [ksum, Nat.cast_sum, Nat.cast_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases σ i
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]; ring
      have hdiff_eq : (k1 : ℝ) - (k2 : ℝ) =
          ∑ i : Fin n, coeff v i * (((σ i).toNat : ℝ) - 1 / 2) := by
        rw [hk1_eq, hk2_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [coeff]
        cases σ i <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, Bool.toNat_false,
            Nat.cast_one, Nat.cast_zero] <;> ring
      have hratio := relative_dev_ratio_sq measureReal_nonneg hα_pos hη_pos.le
        hη_lt1.le h1 h2
      have hksum_pos : 0 < ksum v := by
        have hk12_pos : 0 < (k1 : ℝ) + (k2 : ℝ) := by
          have : 0 < ((k1 : ℝ) - (k2 : ℝ)) / (n : ℝ) := by
            rw [sub_div]; exact hratio.1
          have : 0 < (k1 : ℝ) - (k2 : ℝ) := (div_pos_iff_of_pos_right hn_pos).1 this
          linarith [Nat.cast_nonneg (α := ℝ) k2]
        rw [hsum_eq] at hk12_pos
        exact_mod_cast hk12_pos
      refine ⟨hksum_pos, ?_⟩
      rw [← hdiff_eq]
      have hdiff_nonneg : 0 ≤ (k1 : ℝ) - (k2 : ℝ) := by
        have : 0 < ((k1 : ℝ) - (k2 : ℝ)) / (n : ℝ) := by rw [sub_div]; exact hratio.1
        exact le_of_lt ((div_pos_iff_of_pos_right hn_pos).1 this)
      apply Real.sqrt_le_iff.2
      refine ⟨hdiff_nonneg, ?_⟩
      have hscaled := mul_le_mul_of_nonneg_left hratio.2 (sq_nonneg (n : ℝ))
      have hlhs : (n : ℝ) ^ 2 * (((1 - η) ^ 2 / 2) * α ^ 2 *
          ((k1 : ℝ) / (n : ℝ) + (k2 : ℝ) / (n : ℝ))) =
          ((1 - η) ^ 2 / 2) * ((n : ℝ) * α ^ 2) * (ksum v : ℝ) := by
        rw [← add_div, hsum_eq]
        field_simp [hn_pos.ne']
      have hrhs : (n : ℝ) ^ 2 * ((k1 : ℝ) / (n : ℝ) - (k2 : ℝ) / (n : ℝ)) ^ 2 =
          ((k1 : ℝ) - (k2 : ℝ)) ^ 2 := by
        rw [← sub_div, div_pow]
        field_simp [hn_pos.ne']
      linarith
    -- Bound each `(badSwaps v).card` via Hoeffding.
    have hbad_v : ∀ v : Fin (2 * n) → Bool,
        ((badSwaps v).card : ℝ) ≤
          (2 : ℝ) ^ n * Real.exp (-((1 - η) ^ 2 * ((d : ℝ) + 2) * L)) := by
      intro v
      by_cases hkv : ksum v = 0
      · have hemp : badSwaps v = ∅ := by
          ext σ; simp [badSwaps, hkv]
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hkv_pos : (0 : ℝ) < (ksum v : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hkv)
        have hsum_sq_le : ∑ i : Fin n, coeff v i ^ 2 ≤ 4 * (ksum v : ℝ) := by
          simp only [ksum, Nat.cast_sum, Nat.cast_add, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [coeff]
          cases v ⟨i.val, by omega⟩ <;> cases v ⟨n + i.val, by omega⟩ <;> norm_num
        by_cases hsq0 : ∑ i : Fin n, coeff v i ^ 2 = 0
        · -- Every `coeff v i = 0`, while `thr v > 0`, so `badSwaps v = ∅`.
          have hall0 : ∀ i : Fin n, coeff v i = 0 := by
            intro i
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (coeff v j)).1 hsq0 i
              (Finset.mem_univ i)
            exact sq_eq_zero_iff.1 h0
          have hthr_pos : 0 < thr v := by
            apply Real.sqrt_pos.2
            have : 0 < (1 - η) ^ 2 := sq_pos_of_pos (sub_pos.2 hη_lt1)
            positivity
          have hemp : badSwaps v = ∅ := by
            ext σ
            simp only [badSwaps, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and, not_le]
            intro _
            have h0 : ∑ i : Fin n, coeff v i * (((σ i).toNat : ℝ) - 1 / 2) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by rw [hall0 i, zero_mul]
            linarith
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
        · have hsq_pos : 0 < ∑ i : Fin n, coeff v i ^ 2 :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsq0)
          have hsub_hoeff : badSwaps v ⊆ Finset.univ.filter fun σ : Fin n → Bool ↦
              thr v ≤ ∑ i : Fin n, coeff v i * (((σ i).toNat : ℝ) - 1 / 2) :=
            fun σ hσ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hσ).2.2⟩
          have hhoeff := Cslib.BitString.card_filter_le_sum_mul_sub_half_le (coeff v)
            (t := thr v) (Real.sqrt_nonneg _)
          rw [Fintype.card_fin] at hhoeff
          have hexp_ge : (1 - η) ^ 2 * ((d : ℝ) + 2) * L ≤
              2 * thr v ^ 2 / ∑ i : Fin n, coeff v i ^ 2 := by
            have hthr_sq : thr v ^ 2 = ((1 - η) ^ 2 / 2) * ((n : ℝ) * α ^ 2) * (ksum v : ℝ) :=
              Real.sq_sqrt (by positivity)
            have hnα2 : (n : ℝ) * α ^ 2 = 4 * ((d : ℝ) + 2) * L := by
              rw [hα_sq]; field_simp [hn_pos.ne']
            rw [hthr_sq, hnα2, le_div_iff₀ hsq_pos]
            have hfac : 0 ≤ (1 - η) ^ 2 * ((d : ℝ) + 2) * L := by positivity
            nlinarith
          calc ((badSwaps v).card : ℝ)
              ≤ ((Finset.univ.filter fun σ : Fin n → Bool ↦
                  thr v ≤ ∑ i : Fin n, coeff v i * (((σ i).toNat : ℝ) - 1 / 2)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub_hoeff
            _ ≤ (2 : ℝ) ^ n * Real.exp (-(2 * thr v ^ 2 / ∑ i : Fin n, coeff v i ^ 2)) := hhoeff
            _ ≤ (2 : ℝ) ^ n * Real.exp (-((1 - η) ^ 2 * ((d : ℝ) + 2) * L)) := by
                gcongr
    -- Sum over `v ∈ Rfin` and cast to `ℝ≥0∞`.
    have hcard_real :
        ((Finset.univ.filter fun σ : Fin n → Bool ↦ swapSamples σ z ∈ J).card : ℝ) ≤
          (2 : ℝ) ^ n * Kreal := by
      calc ((Finset.univ.filter fun σ : Fin n → Bool ↦ swapSamples σ z ∈ J).card : ℝ)
          ≤ ((Rfin.biUnion badSwaps).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
        _ ≤ (∑ v ∈ Rfin, (badSwaps v).card : ℕ) := by exact_mod_cast Finset.card_biUnion_le
        _ = ∑ v ∈ Rfin, ((badSwaps v).card : ℝ) := by push_cast; rfl
        _ ≤ ∑ _v ∈ Rfin, (2 : ℝ) ^ n * Real.exp (-((1 - η) ^ 2 * ((d : ℝ) + 2) * L)) :=
            Finset.sum_le_sum fun v _ ↦ hbad_v v
        _ = (Rfin.card : ℝ) * ((2 : ℝ) ^ n * Real.exp (-((1 - η) ^ 2 * ((d : ℝ) + 2) * L))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.exp 1 * (2 * (n : ℝ)) / ((d : ℝ) + 1)) ^ (d + 1) *
              ((2 : ℝ) ^ n * Real.exp (-((1 - η) ^ 2 * ((d : ℝ) + 2) * L))) :=
            mul_le_mul_of_nonneg_right hRfin_card (by positivity)
        _ = (2 : ℝ) ^ n * Kreal := by simp only [Kreal]; ring
    calc ((Finset.univ.filter fun σ : Fin n → Bool ↦ swapSamples σ z ∈ J).card : ℝ≥0∞)
        = ENNReal.ofReal
            ((Finset.univ.filter fun σ : Fin n → Bool ↦ swapSamples σ z ∈ J).card : ℝ) := by
          rw [ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * Kreal) := ENNReal.ofReal_le_ofReal hcard_real
      _ = (2 ^ n : ℝ≥0∞) * ENNReal.ofReal Kreal := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat]
  -- Step C: Apply `measure_prod_le_of_card_filter_swapSamples_mem_le` + `vc_final_exp_bound`.
  have hprod_le : μn.prod μn J ≤ ENNReal.ofReal Kreal :=
    measure_prod_le_of_card_filter_swapSamples_mem_le μ hmeas_J (ENNReal.ofReal Kreal) hswap_bound
  have hE_le : μn E ≤ ENNReal.ofReal δ := by
    calc μn E ≤ 2 * μn.prod μn J := hsymm_step1
      _ ≤ 2 * ENNReal.ofReal Kreal := by gcongr
      _ = ENNReal.ofReal (2 * Kreal) := by
          rw [ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal δ := by
          apply ENNReal.ofReal_le_ofReal
          have hfin := vc_final_exp_bound hd hn hδ0 hδ1
          simpa only [Kreal, L, η, mul_assoc] using hfin
  -- Convert `μn E ≤ δ` into `1 - δ ≤ μn good`.
  have hcompl : μn E = 1 - μn good := prob_compl_eq_one_sub hmeas_good
  rw [hcompl] at hE_le
  have hsum1 : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hδ0.le]
    simp
  have h1 : (1 : ℝ≥0∞) ≤ μn good + ENNReal.ofReal δ := tsub_le_iff_left.1 hE_le
  have h2 : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ ≤ μn good + ENNReal.ofReal δ :=
    hsum1.symm ▸ h1
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2

/-- **Lemma `lem_VC` (closed balls)** (`main.tex:684-688`):
for any dimension `d`, sample size `n ≥ 1`, confidence `0 < δ < 1`, and probability distribution
`μ` over `EuclideanSpace ℝ (Fin d)`, with probability at least `1 - δ` over an i.i.d. sample
`S ~ μ^n`, EVERY closed ball `B = Metric.closedBall a r` satisfies
`|S ∩ B| / n ≤ μ(B) + α_n^2 + α_n * √(μ(B))`, where `α_n = vcAlpha d n δ`. -/
theorem vc_closedBall_relative_deviation {d n : ℕ} {δ : ℝ} (hn : 1 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (1 - δ) ≤
      Measure.pi (fun _ : Fin n ↦ μ)
        {S | ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ),
          (empiricalBallCount S (Metric.closedBall a r) : ℝ) / (n : ℝ) ≤
            μ.real (Metric.closedBall a r) + vcAlpha d n δ ^ 2 +
              vcAlpha d n δ * Real.sqrt (μ.real (Metric.closedBall a r))} := by
  refine (vc_openBall_relative_deviation hn hδ0 hδ1 μ).trans (measure_mono ?_)
  intro S hS a r
  -- Approximate `Metric.closedBall a r` from outside by `Metric.ball a (r + 1 / (m + 1))`.
  let Bm : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦
    Metric.ball a (r + 1 / ((m : ℝ) + 1))
  have hsub : ∀ m : ℕ, Metric.closedBall a r ⊆ Bm m := fun m x hx ↦ by
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hinter : ⋂ m : ℕ, Bm m = Metric.closedBall a r := by
    ext x
    simp only [Set.mem_iInter, Bm, Metric.mem_ball, Metric.mem_closedBall]
    constructor
    · intro hx
      by_contra hgt
      push Not at hgt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hgt)
      linarith [hx m]
    · intro hx m
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hanti : Antitone Bm := by
    intro m₁ m₂ hm x hx
    rw [Metric.mem_ball] at hx ⊢
    have hle : (1 : ℝ) / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    linarith
  have htend_enn : Filter.Tendsto (fun m ↦ μ (Bm m)) Filter.atTop
      (nhds (μ (Metric.closedBall a r))) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun m ↦ Metric.isOpen_ball.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have htend_real : Filter.Tendsto (fun m ↦ μ.real (Bm m)) Filter.atTop
      (nhds (μ.real (Metric.closedBall a r))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend_enn
  have htend_rhs : Filter.Tendsto
      (fun m ↦ μ.real (Bm m) + vcAlpha d n δ ^ 2 +
        vcAlpha d n δ * Real.sqrt (μ.real (Bm m))) Filter.atTop
      (nhds (μ.real (Metric.closedBall a r) + vcAlpha d n δ ^ 2 +
        vcAlpha d n δ * Real.sqrt (μ.real (Metric.closedBall a r)))) := by
    refine (htend_real.add tendsto_const_nhds).add ?_
    exact tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp htend_real)
  have hbound_m : ∀ m : ℕ,
      (empiricalBallCount S (Metric.closedBall a r) : ℝ) / (n : ℝ) ≤
        μ.real (Bm m) + vcAlpha d n δ ^ 2 + vcAlpha d n δ * Real.sqrt (μ.real (Bm m)) := by
    intro m
    have hcnt : (empiricalBallCount S (Metric.closedBall a r) : ℝ) / (n : ℝ) ≤
        (empiricalBallCount S (Bm m) : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast empiricalBallCount_mono S (hsub m))
        (Nat.cast_nonneg n)
    exact hcnt.trans (hS a (r + 1 / ((m : ℝ) + 1)))
  exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hbound_m)

end Papers.arxiv_2012_14512
