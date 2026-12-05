module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zuzana Došlá, Serena Matucci, and Pavel Řehák, "Decaying positive global solutions of second order
difference equations with mean curvature operator", arXiv:2011.12048 (v1),
https://arxiv.org/abs/2011.12048, DOI 10.14232/ejqtde.2020.1.72. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Core Definitions for Mean Curvature Difference Equations

This module defines the basic operators, admissibility hypotheses, boundary value problems, linear
self-adjoint difference equations, Casoratians, generalized zeros, oscillation predicates,
recessive solutions, and Sturm majorants for the discrete Euclidean mean curvature problem on
half-lines $\mathbb{Z}_m = \{k \in \mathbb{N} : k \ge m\}$.

## Main declarations

* `Papers.arxiv_2011_12048.fwdDiff`: the forward difference operator $\Delta x_k = x_{k+1} - x_k$.
* `Papers.arxiv_2011_12048.meanCurvOp`, `Papers.arxiv_2011_12048.meanCurvWeight`: the Euclidean mean
  curvature operator $\Phi(v) = v / \sqrt{1 + v^2}$ and its weight $J(v) = 1 / \sqrt{1 + v^2}$.
* `Papers.arxiv_2011_12048.tailInvSum`, `Papers.arxiv_2011_12048.IsAdmissibleA`,
  `Papers.arxiv_2011_12048.IsAdmissibleB`, `Papers.arxiv_2011_12048.IsAdmissibleF`,
  `Papers.arxiv_2011_12048.tildeF`, `Papers.arxiv_2011_12048.supRatio`: the tail sum
  $\sum_{i=k}^{\infty} a_i^{-1}$, standing hypotheses (H₁)–(H₃), the continuous ratio extension
  $\tilde F$, and $L_c = \sup_{u \in (0, c]} F(u) / u$.
* `Papers.arxiv_2011_12048.IsMeanCurvEqSol`, `Papers.arxiv_2011_12048.IsMeanCurvBVP`: the
  second-order difference equation with Euclidean mean curvature operator and its decaying positive
  BVP.
* `Papers.arxiv_2011_12048.IsLinearDiffSol`, `Papers.arxiv_2011_12048.casoratian`: linear
  self-adjoint second-order difference equations, initial value existence and uniqueness, and
  Casoratian invariance.
* `Papers.arxiv_2011_12048.HasGenZeroAt`, `Papers.arxiv_2011_12048.IsNontrivialOn`,
  `Papers.arxiv_2011_12048.IsNonoscillatorySol`, `Papers.arxiv_2011_12048.IsNonoscillatoryEq`,
  `Papers.arxiv_2011_12048.IsLinIndepOn`, `Papers.arxiv_2011_12048.IsRecessiveSol`,
  `Papers.arxiv_2011_12048.IsSturmMajorant`: generalized zeros, nonoscillation, linear
  independence, recessive solutions, and Sturm majorants.

## Source correspondence

Corresponds to the notation and standing definitions in Sections 1, 3, and 4 of
`main.tex` (`arXiv:2011.12048v1`, Eq. (1), Eq. (2), Eq. (3), Eq. (7), Eq. (9), Eq. (13), and
Eq. (17)).
-/

public section

open Filter Topology

namespace Papers.arxiv_2011_12048

/-! ### Forward difference operator -/

/-- Forward difference operator on real sequences, `(fwdDiff x) k = x (k + 1) - x k`. -/
def fwdDiff (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  x (k + 1) - x k

/-- Definitional unfolding of `fwdDiff`. -/
theorem fwdDiff_def (x : ℕ → ℝ) (k : ℕ) : fwdDiff x k = x (k + 1) - x k := by
  rfl

/-- Evaluation formula for the forward difference operator. -/
@[simp, grind =]
theorem fwdDiff_apply (x : ℕ → ℝ) (k : ℕ) : fwdDiff x k = x (k + 1) - x k := by
  rfl

/-- Additivity of the forward difference operator. -/
theorem fwdDiff_add (x y : ℕ → ℝ) (k : ℕ) :
    fwdDiff (fun j ↦ x j + y j) k = fwdDiff x k + fwdDiff y k := by
  simp only [fwdDiff_apply]
  ring

/-- Subtractivity of the forward difference operator. -/
theorem fwdDiff_sub (x y : ℕ → ℝ) (k : ℕ) :
    fwdDiff (fun j ↦ x j - y j) k = fwdDiff x k - fwdDiff y k := by
  simp only [fwdDiff_apply]
  ring

/-- Negation under the forward difference operator. -/
theorem fwdDiff_neg (x : ℕ → ℝ) (k : ℕ) :
    fwdDiff (fun j ↦ -x j) k = -fwdDiff x k := by
  simp only [fwdDiff_apply]
  ring

/-- Scaling by a constant under the forward difference operator. -/
theorem fwdDiff_const_mul (c : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    fwdDiff (fun j ↦ c * x j) k = c * fwdDiff x k := by
  simp only [fwdDiff_apply]
  ring

/-- Forward difference of the zero sequence. -/
theorem fwdDiff_zero (k : ℕ) : fwdDiff (fun _ ↦ 0) k = 0 := by
  simp only [fwdDiff_apply, sub_self]

/-- Forward difference of a constant sequence. -/
theorem fwdDiff_const (c : ℝ) (k : ℕ) : fwdDiff (fun _ ↦ c) k = 0 := by
  simp only [fwdDiff_apply, sub_self]

/-- Nonpositivity of `fwdDiff x k` is equivalent to `x (k + 1) ≤ x k`. -/
theorem fwdDiff_le_zero_iff (x : ℕ → ℝ) (k : ℕ) : fwdDiff x k ≤ 0 ↔ x (k + 1) ≤ x k := by
  simp only [fwdDiff_apply, sub_nonpos]

/-- Negativity of `fwdDiff x k` is equivalent to `x (k + 1) < x k`. -/
theorem fwdDiff_lt_zero_iff (x : ℕ → ℝ) (k : ℕ) : fwdDiff x k < 0 ↔ x (k + 1) < x k := by
  simp only [fwdDiff_apply, sub_neg]

/-- A sequence has nonpositive forward differences from `m` onward iff it is antitone on
`[m, ∞)`. -/
theorem antitoneOn_Ici_iff_fwdDiff_le_zero (x : ℕ → ℝ) (m : ℕ) :
    (∀ k ≥ m, fwdDiff x k ≤ 0) ↔ ∀ k j, m ≤ k → k ≤ j → x j ≤ x k := by
  constructor
  · intro h k j hmk hkj
    induction j with
    | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkj
      subst hk0
      exact le_rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact le_rfl
      · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
        have hstep : x (n + 1) ≤ x n := (fwdDiff_le_zero_iff x n).mp (h n (hmk.trans hkn))
        exact hstep.trans (ih hkn)
  · intro h k hmk
    exact (fwdDiff_le_zero_iff x k).mpr (h k (k + 1) hmk (Nat.le_succ k))

/-- A sequence has strictly negative forward differences from `m` onward iff it is strictly
antitone on `[m, ∞)`. -/
theorem strictAntiOn_Ici_iff_fwdDiff_lt_zero (x : ℕ → ℝ) (m : ℕ) :
    (∀ k ≥ m, fwdDiff x k < 0) ↔ ∀ k j, m ≤ k → k < j → x j < x k := by
  constructor
  · intro h k j hmk hkj
    induction j with
    | zero => exact absurd hkj (Nat.not_lt_zero k)
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkj) with rfl | hlt
      · exact (fwdDiff_lt_zero_iff x k).mp (h k hmk)
      · have hstep : x (n + 1) < x n :=
          (fwdDiff_lt_zero_iff x n).mp (h n (hmk.trans (le_of_lt hlt)))
        exact hstep.trans (ih hlt)
  · intro h k hmk
    exact (fwdDiff_lt_zero_iff x k).mpr (h k (k + 1) hmk (Nat.lt_succ_self k))

/-- Telescoping sum of forward differences over `Finset.Ico m k`. -/
theorem sum_fwdDiff_Ico (x : ℕ → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    ∑ j ∈ Finset.Ico m k, fwdDiff x j = x k - x m := by
  induction k with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmk
    subst hm0
    simp
  | succ n ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · simp
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hmn, ih hmn, fwdDiff_apply]
      ring

/-- Discrete product rule with the first factor shifted to `k + 1`. -/
theorem fwdDiff_mul_right (u v : ℕ → ℝ) (k : ℕ) :
    fwdDiff (fun j ↦ u j * v j) k = u (k + 1) * fwdDiff v k + fwdDiff u k * v k := by
  simp only [fwdDiff_apply]
  ring

/-- Discrete product rule with the second factor shifted to `k + 1`. -/
theorem fwdDiff_mul_left (u v : ℕ → ℝ) (k : ℕ) :
    fwdDiff (fun j ↦ u j * v j) k = u k * fwdDiff v k + fwdDiff u k * v (k + 1) := by
  simp only [fwdDiff_apply]
  ring

/-! ### Euclidean mean curvature operator -/

/-- The Euclidean mean curvature operator `Φ(v) = v / √(1 + v²)`. -/
noncomputable def meanCurvOp (v : ℝ) : ℝ :=
  v / Real.sqrt (1 + v ^ 2)

/-- The weight function `J(v) = 1 / √(1 + v²)` factoring `meanCurvOp v = v * meanCurvWeight v`. -/
noncomputable def meanCurvWeight (v : ℝ) : ℝ :=
  1 / Real.sqrt (1 + v ^ 2)

/-- Definitional unfolding of `meanCurvOp`. -/
theorem meanCurvOp_def (v : ℝ) : meanCurvOp v = v / Real.sqrt (1 + v ^ 2) := by
  rfl

/-- Definitional unfolding of `meanCurvWeight`. -/
theorem meanCurvWeight_def (v : ℝ) : meanCurvWeight v = 1 / Real.sqrt (1 + v ^ 2) := by
  rfl

/-- Factorization `meanCurvOp v = v * meanCurvWeight v`. -/
theorem meanCurvOp_eq_mul_meanCurvWeight (v : ℝ) :
    meanCurvOp v = v * meanCurvWeight v := by
  rw [meanCurvOp_def, meanCurvWeight_def, mul_one_div]

/-- Positivity of the mean curvature weight `meanCurvWeight v`. -/
theorem meanCurvWeight_pos (v : ℝ) : 0 < meanCurvWeight v := by
  rw [meanCurvWeight_def]
  have hpos : 0 < 1 + v ^ 2 := by positivity
  exact div_pos one_pos (Real.sqrt_pos.mpr hpos)

/-- Upper bound `meanCurvWeight v ≤ 1`. -/
theorem meanCurvWeight_le_one (v : ℝ) : meanCurvWeight v ≤ 1 := by
  rw [meanCurvWeight_def, div_le_one (Real.sqrt_pos.mpr (by positivity))]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg v])

/-- Lower bound on `meanCurvWeight v` when `v ^ 2 ≤ c ^ 2`. -/
theorem meanCurvWeight_ge_of_sq_le {v c : ℝ} (hvc : v ^ 2 ≤ c ^ 2) :
    1 / Real.sqrt (1 + c ^ 2) ≤ meanCurvWeight v := by
  rw [meanCurvWeight_def]
  have h1 : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : Real.sqrt (1 + v ^ 2) ≤ Real.sqrt (1 + c ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact one_div_le_one_div_of_le h1 h2

/-- Continuity of the mean curvature weight `meanCurvWeight`. -/
theorem continuous_meanCurvWeight : Continuous meanCurvWeight := by
  have hne : ∀ v : ℝ, Real.sqrt (1 + v ^ 2) ≠ 0 :=
    fun v ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hden : Continuous (fun v : ℝ ↦ Real.sqrt (1 + v ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
  have heq : meanCurvWeight = fun v ↦ 1 / Real.sqrt (1 + v ^ 2) :=
    funext meanCurvWeight_def
  rw [heq]
  exact continuous_const.div hden hne

/-- Continuity of the Euclidean mean curvature operator `meanCurvOp`. -/
theorem continuous_meanCurvOp : Continuous meanCurvOp := by
  have heq : meanCurvOp = fun v ↦ v * meanCurvWeight v :=
    funext meanCurvOp_eq_mul_meanCurvWeight
  rw [heq]
  exact continuous_id.mul continuous_meanCurvWeight

/-- The mean curvature weight tends to `1` as `v → 0`. -/
theorem tendsto_meanCurvWeight_zero : Tendsto meanCurvWeight (𝓝 0) (𝓝 1) := by
  have hval : meanCurvWeight 0 = 1 := by
    rw [meanCurvWeight_def]
    norm_num
  simpa only [hval] using continuous_meanCurvWeight.tendsto 0

/-! ### Tail inverse sum and standing hypotheses (H₁)–(H₃) -/

/-- Tail inverse sum `∑' i, (a (k + i))⁻¹` for a sequence `a : ℕ → ℝ`. -/
noncomputable def tailInvSum (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' i : ℕ, (a (k + i))⁻¹

/-- Definitional unfolding of `tailInvSum`. -/
theorem tailInvSum_def (a : ℕ → ℝ) (k : ℕ) :
    tailInvSum a k = ∑' i : ℕ, (a (k + i))⁻¹ := by
  rfl

/-- Standing hypothesis (H₁) on the diffusion coefficient sequence `a`: positivity on `[m, ∞)` and
summability of `a_j⁻¹` over `j ≥ m`. -/
def IsAdmissibleA (m : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ k ≥ m, 0 < a k) ∧ Summable (fun j : ℕ ↦ (a (j + m))⁻¹)

/-- Definitional unfolding of `IsAdmissibleA`. -/
theorem isAdmissibleA_def (m : ℕ) (a : ℕ → ℝ) :
    IsAdmissibleA m a ↔ (∀ k ≥ m, 0 < a k) ∧ Summable (fun j : ℕ ↦ (a (j + m))⁻¹) :=
  Iff.rfl

/-- Characterization of `IsAdmissibleA`. -/
@[simp, grind =]
theorem isAdmissibleA_iff (m : ℕ) (a : ℕ → ℝ) :
    IsAdmissibleA m a ↔ (∀ k ≥ m, 0 < a k) ∧ Summable (fun j : ℕ ↦ (a (j + m))⁻¹) :=
  Iff.rfl

/-- Standing hypothesis (H₂) on the weight sequence `b`: nonnegativity on `[m, ∞)` and summability
of `b_j * ∑_{i=j}^∞ a_i⁻¹` over `j ≥ m`. -/
def IsAdmissibleB (m : ℕ) (a b : ℕ → ℝ) : Prop :=
  (∀ k ≥ m, 0 ≤ b k) ∧ Summable (fun j : ℕ ↦ b (j + m) * tailInvSum a (j + m))

/-- Definitional unfolding of `IsAdmissibleB`. -/
theorem isAdmissibleB_def (m : ℕ) (a b : ℕ → ℝ) :
    IsAdmissibleB m a b ↔
      (∀ k ≥ m, 0 ≤ b k) ∧ Summable (fun j : ℕ ↦ b (j + m) * tailInvSum a (j + m)) :=
  Iff.rfl

/-- Characterization of `IsAdmissibleB`. -/
@[simp, grind =]
theorem isAdmissibleB_iff (m : ℕ) (a b : ℕ → ℝ) :
    IsAdmissibleB m a b ↔
      (∀ k ≥ m, 0 ≤ b k) ∧ Summable (fun j : ℕ ↦ b (j + m) * tailInvSum a (j + m)) :=
  Iff.rfl

/-- Standing hypothesis (H₃) on the nonlinearity `F`: continuity on `ℝ`, sign condition
`F(u) u > 0` for `u ≠ 0`, and existence of a finite right-hand limit `lim_{u → 0+} F(u) / u`. -/
def IsAdmissibleF (F : ℝ → ℝ) : Prop :=
  Continuous F ∧ (∀ u : ℝ, u ≠ 0 → 0 < F u * u) ∧
    ∃ L : ℝ, Tendsto (fun u ↦ F u / u) (𝓝[>] 0) (𝓝 L)

/-- Definitional unfolding of `IsAdmissibleF`. -/
theorem isAdmissibleF_def (F : ℝ → ℝ) :
    IsAdmissibleF F ↔
      Continuous F ∧ (∀ u : ℝ, u ≠ 0 → 0 < F u * u) ∧
        ∃ L : ℝ, Tendsto (fun u ↦ F u / u) (𝓝[>] 0) (𝓝 L) :=
  Iff.rfl

/-- Characterization of `IsAdmissibleF`. -/
@[simp, grind =]
theorem isAdmissibleF_iff (F : ℝ → ℝ) :
    IsAdmissibleF F ↔
      Continuous F ∧ (∀ u : ℝ, u ≠ 0 → 0 < F u * u) ∧
        ∃ L : ℝ, Tendsto (fun u ↦ F u / u) (𝓝[>] 0) (𝓝 L) :=
  Iff.rfl

/-- Summability of the shifted reciprocal series `i ↦ (a (k + i))⁻¹` for any `k ≥ m`. -/
theorem summable_inv_shift {m k : ℕ} {a : ℕ → ℝ} (ha : IsAdmissibleA m a) (hmk : m ≤ k) :
    Summable (fun i : ℕ ↦ (a (k + i))⁻¹) := by
  have hshift : Summable (fun i : ℕ ↦ (a ((i + (k - m)) + m))⁻¹) :=
    (summable_nat_add_iff (k - m)).mpr ha.2
  refine hshift.congr fun i ↦ ?_
  have heq : i + (k - m) + m = k + i := by omega
  rw [heq]

/-- Positivity of the tail inverse sum `tailInvSum a k` for `k ≥ m`. -/
theorem tailInvSum_pos {m k : ℕ} {a : ℕ → ℝ} (ha : IsAdmissibleA m a) (hmk : m ≤ k) :
    0 < tailInvSum a k := by
  rw [tailInvSum_def]
  have hsum : Summable (fun i : ℕ ↦ (a (k + i))⁻¹) := summable_inv_shift ha hmk
  have h0 : 0 < (a (k + 0))⁻¹ := inv_pos.mpr (ha.1 k hmk)
  have hle : (a (k + 0))⁻¹ ≤ ∑' i : ℕ, (a (k + i))⁻¹ :=
    hsum.le_tsum 0 (fun i _ ↦ inv_nonneg.mpr (le_of_lt (ha.1 (k + i) (by omega))))
  exact h0.trans_le hle

/-- One-step peeling identity for `tailInvSum`:
`tailInvSum a k = (a k)⁻¹ + tailInvSum a (k + 1)`. -/
theorem tailInvSum_eq_add_succ {m k : ℕ} {a : ℕ → ℝ} (ha : IsAdmissibleA m a) (hmk : m ≤ k) :
    tailInvSum a k = (a k)⁻¹ + tailInvSum a (k + 1) := by
  rw [tailInvSum_def, tailInvSum_def]
  have hsum : Summable (fun i : ℕ ↦ (a (k + i))⁻¹) := summable_inv_shift ha hmk
  rw [hsum.tsum_eq_zero_add, Nat.add_zero]
  congr 1
  refine tsum_congr fun i ↦ ?_
  have heq : k + (i + 1) = k + 1 + i := by omega
  rw [heq]

/-- Forward difference of `tailInvSum a` is `-(a k)⁻¹` for `k ≥ m`. -/
theorem fwdDiff_tailInvSum {m k : ℕ} {a : ℕ → ℝ} (ha : IsAdmissibleA m a) (hmk : m ≤ k) :
    fwdDiff (tailInvSum a) k = -(a k)⁻¹ := by
  rw [fwdDiff_apply, tailInvSum_eq_add_succ ha hmk]
  ring

/-- Forward difference of `(tailInvSum a)⁻¹` for `k ≥ m`. -/
theorem fwdDiff_inv_tailInvSum {m k : ℕ} {a : ℕ → ℝ} (ha : IsAdmissibleA m a) (hmk : m ≤ k) :
    fwdDiff (fun j ↦ (tailInvSum a j)⁻¹) k =
      (a k * tailInvSum a k * tailInvSum a (k + 1))⁻¹ := by
  rw [fwdDiff_apply]
  have ha_ne : a k ≠ 0 := ne_of_gt (ha.1 k hmk)
  have htk_ne : tailInvSum a k ≠ 0 := ne_of_gt (tailInvSum_pos ha hmk)
  have htk1_ne : tailInvSum a (k + 1) ≠ 0 :=
    ne_of_gt (tailInvSum_pos ha (hmk.trans (Nat.le_succ k)))
  have hpeel : tailInvSum a k = (a k)⁻¹ + tailInvSum a (k + 1) :=
    tailInvSum_eq_add_succ ha hmk
  field_simp [ha_ne, htk_ne, htk1_ne]
  have hpeel' : a k * tailInvSum a k = 1 + a k * tailInvSum a (k + 1) := by
    rw [hpeel, mul_add, mul_inv_cancel₀ ha_ne]
  linarith

/-- The tail inverse sum `tailInvSum a k` converges to `0` as `k → ∞` (with `0` for non-summable
tails by `tsum` convention; in particular whenever `a` is admissible). -/
theorem tendsto_tailInvSum_zero (a : ℕ → ℝ) :
    Tendsto (tailInvSum a) atTop (𝓝 0) := by
  have h0 : Tendsto (fun j : ℕ ↦ ∑' i : ℕ, (a (i + j))⁻¹) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n : ℕ ↦ (a n)⁻¹)
  refine h0.congr fun k ↦ ?_
  rw [tailInvSum_def]
  exact tsum_congr fun i ↦ by rw [Nat.add_comm]

/-- The reciprocal `(tailInvSum a k)⁻¹` tends to `+∞` as `k → ∞`. -/
theorem tendsto_inv_tailInvSum_atTop {m : ℕ} {a : ℕ → ℝ} (ha : IsAdmissibleA m a) :
    Tendsto (fun k ↦ (tailInvSum a k)⁻¹) atTop atTop := by
  have hgt : Tendsto (tailInvSum a) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_tailInvSum_zero a, ?_⟩
    filter_upwards [eventually_ge_atTop m] with k hmk
    exact tailInvSum_pos ha hmk
  exact hgt.inv_tendsto_nhdsGT_zero

/-- Strict monotonicity of `tailInvSum a` on `[m, ∞)`: `tailInvSum a (k + 1) < tailInvSum a k`. -/
theorem tailInvSum_strictAnti {m k : ℕ} {a : ℕ → ℝ} (ha : IsAdmissibleA m a) (hmk : m ≤ k) :
    tailInvSum a (k + 1) < tailInvSum a k := by
  rw [tailInvSum_eq_add_succ ha hmk]
  have hpos : 0 < (a k)⁻¹ := inv_pos.mpr (ha.1 k hmk)
  linarith

/-- Under (H₁) and (H₂), `j ↦ b (j + m) * tailInvSum a (j + m + 1)` is summable. -/
theorem summable_mul_tailInvSum_succ {m : ℕ} {a b : ℕ → ℝ}
    (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b) :
    Summable (fun j : ℕ ↦ b (j + m) * tailInvSum a (j + m + 1)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hb.2
  · exact mul_nonneg (hb.1 (j + m) (Nat.le_add_left m j))
      (le_of_lt (tailInvSum_pos ha (by omega)))
  · exact mul_le_mul_of_nonneg_left
      (le_of_lt (tailInvSum_strictAnti ha (Nat.le_add_left m j)))
      (hb.1 (j + m) (Nat.le_add_left m j))

/-! ### Properties of admissible nonlinearities `F`, `tildeF`, and `supRatio` -/

/-- An admissible nonlinearity vanishes at `0`. -/
theorem IsAdmissibleF.map_zero {F : ℝ → ℝ} (hF : IsAdmissibleF F) : F 0 = 0 := by
  rcases hF with ⟨hcont, hsign, _⟩
  have hpos : ∀ u : ℝ, 0 < u → 0 < F u := fun u hu ↦ by
    have hmul : 0 < F u * u := hsign u (ne_of_gt hu)
    nlinarith
  have hneg : ∀ u : ℝ, u < 0 → F u < 0 := fun u hu ↦ by
    have hmul : 0 < F u * u := hsign u (ne_of_lt hu)
    nlinarith
  have hge : 0 ≤ F 0 := by
    have ht : Tendsto (fun n : ℕ ↦ F (1 / ((n : ℝ) + 1))) atTop (𝓝 (F 0)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact (hcont.tendsto 0).comp h0
    exact ge_of_tendsto' ht fun n ↦ le_of_lt (hpos _ (by positivity))
  have hle : F 0 ≤ 0 := by
    have ht : Tendsto (fun n : ℕ ↦ F (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (F 0)) := by
      have h0 : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [neg_zero] using h1.neg
      exact (hcont.tendsto 0).comp h0
    exact le_of_tendsto' ht fun n ↦ le_of_lt (hneg _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith))
  linarith

/-- Positivity of `F u` for `u > 0` under `IsAdmissibleF`. -/
theorem IsAdmissibleF.pos_of_pos {F : ℝ → ℝ} (hF : IsAdmissibleF F) {u : ℝ} (hu : 0 < u) :
    0 < F u := by
  have hmul : 0 < F u * u := hF.2.1 u (ne_of_gt hu)
  nlinarith

/-- Negativity of `F u` for `u < 0` under `IsAdmissibleF`. -/
theorem IsAdmissibleF.neg_of_neg {F : ℝ → ℝ} (hF : IsAdmissibleF F) {u : ℝ} (hu : u < 0) :
    F u < 0 := by
  have hmul : 0 < F u * u := hF.2.1 u (ne_of_lt hu)
  nlinarith

/-- Continuous extension `tildeF F` of `v ↦ F v / v` from `(0, ∞)` to `ℝ`, taking the right-hand
limit `lim_{u → 0+} F u / u` on `(-∞, 0]`. -/
noncomputable def tildeF (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  if 0 < v then F v / v else limUnder (𝓝[>] 0) (fun u ↦ F u / u)

/-- Definitional unfolding of `tildeF`. -/
theorem tildeF_def (F : ℝ → ℝ) (v : ℝ) :
    tildeF F v = if 0 < v then F v / v else limUnder (𝓝[>] 0) (fun u ↦ F u / u) := by
  rfl

/-- Evaluation of `tildeF F v` for `v > 0`. -/
theorem tildeF_of_pos (F : ℝ → ℝ) {v : ℝ} (hv : 0 < v) : tildeF F v = F v / v := by
  rw [tildeF_def]
  split_ifs
  rfl

/-- Evaluation of `tildeF F v` for `v ≤ 0`. -/
theorem tildeF_of_nonpos (F : ℝ → ℝ) {v : ℝ} (hv : v ≤ 0) :
    tildeF F v = limUnder (𝓝[>] 0) (fun u ↦ F u / u) := by
  rw [tildeF_def]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr hv)
  · rfl

/-- Right-hand convergence of `u ↦ F u / u` to `tildeF F 0` as `u → 0+`. -/
theorem IsAdmissibleF.tendsto_div_tildeF_zero {F : ℝ → ℝ} (hF : IsAdmissibleF F) :
    Tendsto (fun u ↦ F u / u) (𝓝[>] 0) (𝓝 (tildeF F 0)) := by
  rw [tildeF_of_nonpos F le_rfl]
  exact tendsto_nhds_limUnder hF.2.2

/-- Continuity of `tildeF F` on `ℝ` under `IsAdmissibleF`. -/
theorem IsAdmissibleF.continuous_tildeF {F : ℝ → ℝ} (hF : IsAdmissibleF F) :
    Continuous (tildeF F) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hev : tildeF F =ᶠ[𝓝 v] fun _ ↦ tildeF F 0 := by
      filter_upwards [gt_mem_nhds hv] with x hx
      rw [tildeF_of_nonpos F (le_of_lt hx), tildeF_of_nonpos F le_rfl]
    exact continuousAt_const.congr hev.symm
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hev : tildeF F =ᶠ[𝓝[<] 0] fun _ ↦ tildeF F 0 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [tildeF_of_nonpos F (le_of_lt hx), tildeF_of_nonpos F le_rfl]
      exact (tendsto_const_nhds.congr' hev.symm)
    · have hev : (fun u ↦ F u / u) =ᶠ[𝓝[>] 0] tildeF F := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (tildeF_of_pos F hx).symm
      exact hF.tendsto_div_tildeF_zero.congr' hev
  · have hev : (fun u ↦ F u / u) =ᶠ[𝓝 v] tildeF F := by
      filter_upwards [lt_mem_nhds hv] with x hx
      exact (tildeF_of_pos F hx).symm
    have hc : ContinuousAt (fun u ↦ F u / u) v :=
      (hF.1.continuousAt).div continuousAt_id (ne_of_gt hv)
    exact hc.congr hev

/-- Nonnegativity of `tildeF F v` for all `v : ℝ`. -/
theorem IsAdmissibleF.tildeF_nonneg {F : ℝ → ℝ} (hF : IsAdmissibleF F) (v : ℝ) :
    0 ≤ tildeF F v := by
  by_cases hv : 0 < v
  · rw [tildeF_of_pos F hv]
    exact div_nonneg (le_of_lt (hF.pos_of_pos hv)) (le_of_lt hv)
  · rw [tildeF_of_nonpos F (not_lt.mp hv)]
    have ht : Tendsto (fun u ↦ F u / u) (𝓝[>] 0) (𝓝 (tildeF F 0)) := hF.tendsto_div_tildeF_zero
    rw [tildeF_of_nonpos F le_rfl] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact div_nonneg (le_of_lt (hF.pos_of_pos hu)) (le_of_lt hu)

/-- Strict positivity of `tildeF F v` for `v > 0`. -/
theorem IsAdmissibleF.tildeF_pos_of_pos {F : ℝ → ℝ} (hF : IsAdmissibleF F) {v : ℝ} (hv : 0 < v) :
    0 < tildeF F v := by
  rw [tildeF_of_pos F hv]
  exact div_pos (hF.pos_of_pos hv) hv

/-- Linearization identity `tildeF F v * v = F v` for `v ≥ 0`. -/
theorem IsAdmissibleF.tildeF_mul_eq {F : ℝ → ℝ} (hF : IsAdmissibleF F) {v : ℝ} (hv : 0 ≤ v) :
    tildeF F v * v = F v := by
  rcases eq_or_lt_of_le hv with rfl | hpos
  · rw [mul_zero, hF.map_zero]
  · rw [tildeF_of_pos F hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]

/-- The supremum `L_c = sup_{u ∈ (0, c]} F(u) / u`. -/
noncomputable def supRatio (F : ℝ → ℝ) (c : ℝ) : ℝ :=
  sSup ((fun u ↦ F u / u) '' Set.Ioc 0 c)

/-- Definitional unfolding of `supRatio`. -/
theorem supRatio_def (F : ℝ → ℝ) (c : ℝ) :
    supRatio F c = sSup ((fun u ↦ F u / u) '' Set.Ioc 0 c) := by
  rfl

/-- Boundedness above of `(fun u ↦ F u / u) '' Set.Ioc 0 c` for any `c : ℝ`. -/
theorem IsAdmissibleF.bddAbove_ratio_Ioc {F : ℝ → ℝ} (hF : IsAdmissibleF F) (c : ℝ) :
    BddAbove ((fun u ↦ F u / u) '' Set.Ioc 0 c) := by
  have hbd : BddAbove (tildeF F '' Set.Icc 0 c) :=
    isCompact_Icc.bddAbove_image hF.continuous_tildeF.continuousOn
  refine hbd.mono ?_
  rintro y ⟨u, hu, rfl⟩
  exact ⟨u, ⟨le_of_lt hu.1, hu.2⟩, tildeF_of_pos F hu.1⟩

/-- Positivity of `supRatio F c` for `c > 0`. -/
theorem IsAdmissibleF.supRatio_pos {F : ℝ → ℝ} (hF : IsAdmissibleF F) {c : ℝ} (hc : 0 < c) :
    0 < supRatio F c := by
  rw [supRatio_def]
  have hmem : F c / c ∈ (fun u ↦ F u / u) '' Set.Ioc 0 c := ⟨c, ⟨hc, le_rfl⟩, rfl⟩
  have hpos : 0 < F c / c := div_pos (hF.pos_of_pos hc) hc
  exact hpos.trans_le (le_csSup (hF.bddAbove_ratio_Ioc c) hmem)

/-- Pointwise upper bound `F u / u ≤ supRatio F c` for `u ∈ (0, c]`. -/
theorem IsAdmissibleF.div_le_supRatio {F : ℝ → ℝ} (hF : IsAdmissibleF F) {u c : ℝ}
    (hu : 0 < u) (huc : u ≤ c) : F u / u ≤ supRatio F c := by
  rw [supRatio_def]
  exact le_csSup (hF.bddAbove_ratio_Ioc c) ⟨u, ⟨hu, huc⟩, rfl⟩

/-- Pointwise upper bound `tildeF F v ≤ supRatio F c` for `v ∈ [0, c]` with `c > 0`. -/
theorem IsAdmissibleF.tildeF_le_supRatio {F : ℝ → ℝ} (hF : IsAdmissibleF F) {v c : ℝ}
    (hc : 0 < c) (hv0 : 0 ≤ v) (hvc : v ≤ c) : tildeF F v ≤ supRatio F c := by
  rcases eq_or_lt_of_le hv0 with rfl | hpos
  · refine le_of_tendsto hF.tendsto_div_tildeF_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with u hu
    exact hF.div_le_supRatio hu.1 (le_of_lt hu.2)
  · rw [tildeF_of_pos F hpos]
    exact hF.div_le_supRatio hpos hvc

/-- Monotonicity of `supRatio F c` in `c > 0`. -/
theorem IsAdmissibleF.supRatio_mono {F : ℝ → ℝ} (hF : IsAdmissibleF F) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (h12 : c₁ ≤ c₂) : supRatio F c₁ ≤ supRatio F c₂ := by
  rw [supRatio_def, supRatio_def]
  refine csSup_le_csSup (hF.bddAbove_ratio_Ioc c₂) ?_ ?_
  · exact ⟨F c₁ / c₁, c₁, ⟨hc₁, le_rfl⟩, rfl⟩
  · exact Set.image_mono (Set.Ioc_subset_Ioc_right h12)

/-! ### Mean curvature difference equation and boundary value problem -/

/-- Solution predicate for the second-order difference equation with Euclidean mean curvature
operator: `Δ (a_k Φ(Δ x_k)) + b_k F(x_{k+1}) = 0` for all `k ≥ m`. -/
def IsMeanCurvEqSol (m : ℕ) (a b : ℕ → ℝ) (F : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ k ≥ m, fwdDiff (fun j ↦ a j * meanCurvOp (fwdDiff x j)) k + b k * F (x (k + 1)) = 0

/-- Definitional unfolding of `IsMeanCurvEqSol`. -/
theorem isMeanCurvEqSol_def (m : ℕ) (a b : ℕ → ℝ) (F : ℝ → ℝ) (x : ℕ → ℝ) :
    IsMeanCurvEqSol m a b F x ↔
      ∀ k ≥ m, fwdDiff (fun j ↦ a j * meanCurvOp (fwdDiff x j)) k + b k * F (x (k + 1)) = 0 :=
  Iff.rfl

/-- Characterization of `IsMeanCurvEqSol`. -/
@[simp, grind =]
theorem isMeanCurvEqSol_iff (m : ℕ) (a b : ℕ → ℝ) (F : ℝ → ℝ) (x : ℕ → ℝ) :
    IsMeanCurvEqSol m a b F x ↔
      ∀ k ≥ m, fwdDiff (fun j ↦ a j * meanCurvOp (fwdDiff x j)) k + b k * F (x (k + 1)) = 0 :=
  Iff.rfl

/-- Decaying positive global boundary value problem on `[m, ∞)` for the mean curvature difference
equation: solution of the equation with `x m = c`, `x k > 0`, `Δ x_k ≤ 0` for `k ≥ m`, and
`x k → 0` as `k → ∞`. -/
def IsMeanCurvBVP (m : ℕ) (c : ℝ) (a b : ℕ → ℝ) (F : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  IsMeanCurvEqSol m a b F x ∧ x m = c ∧ (∀ k ≥ m, 0 < x k) ∧
    (∀ k ≥ m, fwdDiff x k ≤ 0) ∧ Tendsto x atTop (𝓝 0)

/-- Definitional unfolding of `IsMeanCurvBVP`. -/
theorem isMeanCurvBVP_def (m : ℕ) (c : ℝ) (a b : ℕ → ℝ) (F : ℝ → ℝ) (x : ℕ → ℝ) :
    IsMeanCurvBVP m c a b F x ↔
      IsMeanCurvEqSol m a b F x ∧ x m = c ∧ (∀ k ≥ m, 0 < x k) ∧
        (∀ k ≥ m, fwdDiff x k ≤ 0) ∧ Tendsto x atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of `IsMeanCurvBVP`. -/
@[simp, grind =]
theorem isMeanCurvBVP_iff (m : ℕ) (c : ℝ) (a b : ℕ → ℝ) (F : ℝ → ℝ) (x : ℕ → ℝ) :
    IsMeanCurvBVP m c a b F x ↔
      IsMeanCurvEqSol m a b F x ∧ x m = c ∧ (∀ k ≥ m, 0 < x k) ∧
        (∀ k ≥ m, fwdDiff x k ≤ 0) ∧ Tendsto x atTop (𝓝 0) :=
  Iff.rfl

/-! ### Linear second-order self-adjoint difference equations, IVP, and Casoratian -/

/-- Solution predicate for the linear self-adjoint second-order difference equation
`Δ (r_k Δ y_k) + p_k y_{k+1} = 0` on `[m, ∞)`. -/
def IsLinearDiffSol (m : ℕ) (r p y : ℕ → ℝ) : Prop :=
  ∀ k ≥ m, fwdDiff (fun j ↦ r j * fwdDiff y j) k + p k * y (k + 1) = 0

/-- Definitional unfolding of `IsLinearDiffSol`. -/
theorem isLinearDiffSol_def (m : ℕ) (r p y : ℕ → ℝ) :
    IsLinearDiffSol m r p y ↔
      ∀ k ≥ m, fwdDiff (fun j ↦ r j * fwdDiff y j) k + p k * y (k + 1) = 0 :=
  Iff.rfl

/-- Characterization of `IsLinearDiffSol`. -/
@[simp, grind =]
theorem isLinearDiffSol_iff (m : ℕ) (r p y : ℕ → ℝ) :
    IsLinearDiffSol m r p y ↔
      ∀ k ≥ m, fwdDiff (fun j ↦ r j * fwdDiff y j) k + p k * y (k + 1) = 0 :=
  Iff.rfl

/-- The zero sequence solves every linear self-adjoint difference equation. -/
theorem isLinearDiffSol_zero (m : ℕ) (r p : ℕ → ℝ) : IsLinearDiffSol m r p (fun _ ↦ 0) := by
  intro k _
  simp only [fwdDiff_apply, sub_self, mul_zero, add_zero]

/-- Sum of two solutions of a linear self-adjoint difference equation is a solution. -/
theorem IsLinearDiffSol.add {m : ℕ} {r p y₁ y₂ : ℕ → ℝ}
    (h₁ : IsLinearDiffSol m r p y₁) (h₂ : IsLinearDiffSol m r p y₂) :
    IsLinearDiffSol m r p (fun k ↦ y₁ k + y₂ k) := by
  intro k hk
  have eq1 := h₁ k hk
  have eq2 := h₂ k hk
  simp only [fwdDiff_apply] at eq1 eq2 ⊢
  linarith

/-- Difference of two solutions of a linear self-adjoint difference equation is a solution. -/
theorem IsLinearDiffSol.sub {m : ℕ} {r p y₁ y₂ : ℕ → ℝ}
    (h₁ : IsLinearDiffSol m r p y₁) (h₂ : IsLinearDiffSol m r p y₂) :
    IsLinearDiffSol m r p (fun k ↦ y₁ k - y₂ k) := by
  intro k hk
  have eq1 := h₁ k hk
  have eq2 := h₂ k hk
  simp only [fwdDiff_apply] at eq1 eq2 ⊢
  linarith

/-- Negation of a solution of a linear self-adjoint difference equation is a solution. -/
theorem IsLinearDiffSol.neg {m : ℕ} {r p y : ℕ → ℝ} (hy : IsLinearDiffSol m r p y) :
    IsLinearDiffSol m r p (fun k ↦ -y k) := by
  intro k hk
  have eq := hy k hk
  simp only [fwdDiff_apply] at eq ⊢
  linarith

/-- Constant scalar multiple of a solution of a linear self-adjoint difference equation is a
solution. -/
theorem IsLinearDiffSol.const_mul {m : ℕ} {r p y : ℕ → ℝ} (c : ℝ)
    (hy : IsLinearDiffSol m r p y) : IsLinearDiffSol m r p (fun k ↦ c * y k) := by
  intro k hk
  have eq := hy k hk
  simp only [fwdDiff_apply] at eq ⊢
  linear_combination c * eq

/-- Restriction of a linear difference solution from `[m₁, ∞)` to `[m₂, ∞)` for `m₁ ≤ m₂`. -/
theorem IsLinearDiffSol.mono {m₁ m₂ : ℕ} {r p y : ℕ → ℝ}
    (hy : IsLinearDiffSol m₁ r p y) (hm : m₁ ≤ m₂) : IsLinearDiffSol m₂ r p y :=
  fun k hk ↦ hy k (hm.trans hk)

/-- Multiplying both coefficients `r` and `p` by a scalar preserves solutions. -/
theorem IsLinearDiffSol.scale_coeffs {m : ℕ} {r p y : ℕ → ℝ} (c : ℝ)
    (hy : IsLinearDiffSol m r p y) :
    IsLinearDiffSol m (fun k ↦ c * r k) (fun k ↦ c * p k) y := by
  intro k hk
  have eq := hy k hk
  simp only [fwdDiff_apply] at eq ⊢
  linear_combination c * eq

/-- Congruence of `IsLinearDiffSol` under pointwise equality on `[m, ∞)`. -/
theorem IsLinearDiffSol.congr_on_Ici {m : ℕ} {r p y₁ y₂ : ℕ → ℝ}
    (hy : IsLinearDiffSol m r p y₁) (heq : ∀ k ≥ m, y₁ k = y₂ k) :
    IsLinearDiffSol m r p y₂ := by
  intro k hk
  have eq := hy k hk
  simp only [fwdDiff_apply] at eq ⊢
  rw [← heq k hk, ← heq (k + 1) (by omega), ← heq (k + 2) (by omega)]
  exact eq

/-- Forward recurrence step expressing `y (k + 2)` in terms of `y (k + 1)` and `y k`. -/
theorem IsLinearDiffSol.recurrence_succ {m k : ℕ} {r p y : ℕ → ℝ}
    (hy : IsLinearDiffSol m r p y) (hk : m ≤ k) (hr1 : r (k + 1) ≠ 0) :
    y (k + 2) = ((r (k + 1) + r k - p k) * y (k + 1) - r k * y k) / r (k + 1) := by
  have eq := hy k hk
  simp only [fwdDiff_apply] at eq
  field_simp [hr1]
  linarith

/-- Backward recurrence step expressing `y k` in terms of `y (k + 1)` and `y (k + 2)`. -/
theorem IsLinearDiffSol.recurrence_pred {m k : ℕ} {r p y : ℕ → ℝ}
    (hy : IsLinearDiffSol m r p y) (hk : m ≤ k) (hr : r k ≠ 0) :
    y k = ((r (k + 1) + r k - p k) * y (k + 1) - r (k + 1) * y (k + 2)) / r k := by
  have eq := hy k hk
  simp only [fwdDiff_apply] at eq
  field_simp [hr]
  linarith

/-- Forward recursion helper constructing the solution from index `N` upward. -/
private noncomputable def forwardRec (r p : ℕ → ℝ) (N : ℕ) (yN yN1 : ℝ) : ℕ → ℝ
  | 0 => yN
  | 1 => yN1
  | d + 2 =>
    ((r (N + d + 1) + r (N + d) - p (N + d)) * forwardRec r p N yN yN1 (d + 1) -
      r (N + d) * forwardRec r p N yN yN1 d) / r (N + d + 1)

/-- Backward recursion helper constructing the solution from index `N` downward. -/
private noncomputable def backwardRec (r p : ℕ → ℝ) (N : ℕ) (yN yN1 : ℝ) : ℕ → ℝ
  | 0 => yN1
  | 1 => yN
  | d + 2 =>
    let k := N - (d + 1)
    ((r (k + 1) + r k - p k) * backwardRec r p N yN yN1 (d + 1) -
      r (k + 1) * backwardRec r p N yN yN1 d) / r k

/-- Existence of a solution to the linear difference equation with prescribed values at `N` and
`N + 1`, assuming `r k ≠ 0` on `[m, ∞)`. -/
theorem exists_isLinearDiffSol_at {m N : ℕ} {r p : ℕ → ℝ}
    (hr : ∀ k ≥ m, r k ≠ 0) (yN yN1 : ℝ) :
    ∃ y : ℕ → ℝ, IsLinearDiffSol m r p y ∧ y N = yN ∧ y (N + 1) = yN1 := by
  let y : ℕ → ℝ := fun k ↦
    if N ≤ k then forwardRec r p N yN yN1 (k - N)
    else backwardRec r p N yN yN1 (N + 1 - k)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro k hmk
    by_cases hNk : N ≤ k
    · have hk1 : N ≤ k + 1 := by omega
      have hk2 : N ≤ k + 2 := by omega
      have hsub1 : k + 1 - N = (k - N) + 1 := by omega
      have hsub2 : k + 2 - N = (k - N) + 2 := by omega
      have hNd : N + (k - N) = k := by omega
      have hr1 : r (k + 1) ≠ 0 := hr (k + 1) (by omega)
      have hy0 : y k = forwardRec r p N yN yN1 (k - N) := by simp [y, hNk]
      have hy1 : y (k + 1) = forwardRec r p N yN yN1 ((k - N) + 1) := by
        simp [y, hk1, hsub1]
      have hy2 : y (k + 2) = forwardRec r p N yN yN1 ((k - N) + 2) := by
        simp [y, hk2, hsub2]
      simp only [fwdDiff_apply, hy0, hy1, hy2, forwardRec, hNd]
      field_simp [hr1]
      ring
    · have hklt : k < N := Nat.lt_of_not_ge hNk
      have hrk : r k ≠ 0 := hr k hmk
      set d := N - k - 1 with hd_def
      have hd2 : N + 1 - k = d + 2 := by omega
      have hd1 : N + 1 - (k + 1) = d + 1 := by omega
      have hNd1 : N - (d + 1) = k := by omega
      have hyk : y k =
          ((r (k + 1) + r k - p k) * backwardRec r p N yN yN1 (d + 1) -
            r (k + 1) * backwardRec r p N yN yN1 d) / r k := by
        simp [y, hNk, hd2, backwardRec, hNd1]
      have hyk1 : y (k + 1) = backwardRec r p N yN yN1 (d + 1) := by
        by_cases h1 : N ≤ k + 1
        · have heq : k + 1 = N := by omega
          have hd0 : d = 0 := by omega
          simp [y, heq, forwardRec, hd0, backwardRec]
        · simp [y, h1, hd1]
      have hyk2 : y (k + 2) = backwardRec r p N yN yN1 d := by
        by_cases h2 : N ≤ k + 2
        · rcases Nat.eq_or_lt_of_le h2 with h2eq | h2lt
          · have hd1' : d = 1 := by omega
            simp [y, ← h2eq, forwardRec, hd1', backwardRec]
          · have h2eq : k + 2 = N + 1 := by omega
            have hd0 : d = 0 := by omega
            simp [y, h2eq, forwardRec, hd0, backwardRec]
        · have hd0' : N + 1 - (k + 2) = d := by omega
          simp [y, h2, hd0']
      simp only [fwdDiff_apply, hyk, hyk1, hyk2]
      field_simp [hrk]
      ring
  · simp [y, forwardRec]
  · simp [y, forwardRec]

/-- Uniqueness of solutions to the linear difference equation on `[m, ∞)` given agreement at
`N` and `N + 1` (for `N ≥ m`), assuming `r k ≠ 0` on `[m, ∞)`. -/
theorem eq_on_Ici_of_isLinearDiffSol_eq_at {m N : ℕ} {r p y₁ y₂ : ℕ → ℝ} (hmN : m ≤ N)
    (hr : ∀ k ≥ m, r k ≠ 0) (h₁ : IsLinearDiffSol m r p y₁) (h₂ : IsLinearDiffSol m r p y₂)
    (hN : y₁ N = y₂ N) (hN1 : y₁ (N + 1) = y₂ (N + 1)) : ∀ k ≥ m, y₁ k = y₂ k := by
  have hup : ∀ d : ℕ, y₁ (N + d) = y₂ (N + d) ∧ y₁ (N + d + 1) = y₂ (N + d + 1) := by
    intro d
    induction d with
    | zero => exact ⟨by simpa using hN, by simpa using hN1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hle : m ≤ N + n := by omega
      have hr1 : r (N + n + 1) ≠ 0 := hr (N + n + 1) (by omega)
      have e1 := h₁.recurrence_succ hle hr1
      have e2 := h₂.recurrence_succ hle hr1
      have hidx : N + (n + 1) + 1 = N + n + 2 := by omega
      rw [hidx, e1, e2, ih.1, ih.2]
  have hdown : ∀ d : ℕ, d ≤ N - m →
      y₁ (N - d) = y₂ (N - d) ∧ y₁ (N - d + 1) = y₂ (N - d + 1) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨by simpa using hN, by simpa using hN1⟩
    | succ n ih =>
      intro hd
      have hn : n ≤ N - m := by omega
      obtain ⟨ih1, ih2⟩ := ih hn
      have hk : m ≤ N - (n + 1) := by omega
      have hrk : r (N - (n + 1)) ≠ 0 := hr _ hk
      have h1 : N - (n + 1) + 1 = N - n := by omega
      have h2 : N - (n + 1) + 2 = N - n + 1 := by omega
      have e1 := h₁.recurrence_pred hk hrk
      have e2 := h₂.recurrence_pred hk hrk
      rw [h1, h2] at e1 e2
      refine ⟨?_, ?_⟩
      · rw [e1, e2, ih1, ih2]
      · rw [h1]; exact ih1
  intro k hmk
  by_cases hNk : N ≤ k
  · have heq : N + (k - N) = k := by omega
    rw [← heq]
    exact (hup (k - N)).1
  · have hle : N - k ≤ N - m := by omega
    have heq : N - (N - k) = k := by omega
    rw [← heq]
    exact (hdown (N - k) hle).1

/-- A linear difference solution vanishing at `N` and `N + 1` (for `N ≥ m`) vanishes identically
on `[m, ∞)`. -/
theorem eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_at {m N : ℕ} {r p y : ℕ → ℝ} (hmN : m ≤ N)
    (hr : ∀ k ≥ m, r k ≠ 0) (hy : IsLinearDiffSol m r p y) (hN : y N = 0)
    (hN1 : y (N + 1) = 0) : ∀ k ≥ m, y k = 0 :=
  eq_on_Ici_of_isLinearDiffSol_eq_at hmN hr hy (isLinearDiffSol_zero m r p) hN hN1

/-- A linear difference solution satisfying `y N = 0` and `fwdDiff y N = 0` (for `N ≥ m`) vanishes
identically on `[m, ∞)`. -/
theorem eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_fwdDiff {m N : ℕ} {r p y : ℕ → ℝ}
    (hmN : m ≤ N) (hr : ∀ k ≥ m, r k ≠ 0) (hy : IsLinearDiffSol m r p y) (hN : y N = 0)
    (hdN : fwdDiff y N = 0) : ∀ k ≥ m, y k = 0 := by
  have hN1 : y (N + 1) = 0 := by
    rw [fwdDiff_apply, hN, sub_zero] at hdN
    exact hdN
  exact eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_at hmN hr hy hN hN1

/-- The weighted Casoratian `r_k (u_k Δ v_k - Δ u_k v_k)` of two sequences `u, v`. -/
def casoratian (r u v : ℕ → ℝ) (k : ℕ) : ℝ :=
  r k * (u k * fwdDiff v k - fwdDiff u k * v k)

/-- Definitional unfolding of `casoratian`. -/
theorem casoratian_def (r u v : ℕ → ℝ) (k : ℕ) :
    casoratian r u v k = r k * (u k * fwdDiff v k - fwdDiff u k * v k) := by
  rfl

/-- Determinant form of the Casoratian: `r_k (u_k v_{k+1} - u_{k+1} v_k)`. -/
theorem casoratian_eq (r u v : ℕ → ℝ) (k : ℕ) :
    casoratian r u v k = r k * (u k * v (k + 1) - u (k + 1) * v k) := by
  simp only [casoratian_def, fwdDiff_apply]
  ring

/-- Skew-symmetry of the Casoratian in `(u, v)`. -/
theorem casoratian_swap (r u v : ℕ → ℝ) (k : ℕ) :
    casoratian r u v k = -casoratian r v u k := by
  simp only [casoratian_eq]
  ring

/-- The Casoratian of a sequence with itself vanishes. -/
@[simp]
theorem casoratian_self (r u : ℕ → ℝ) (k : ℕ) : casoratian r u u k = 0 := by
  simp only [casoratian_eq, mul_comm (u k), sub_self, mul_zero]

/-- Left homogeneity of the Casoratian under constant scaling. -/
theorem casoratian_const_mul_left (c : ℝ) (r u v : ℕ → ℝ) (k : ℕ) :
    casoratian r (fun j ↦ c * u j) v k = c * casoratian r u v k := by
  simp only [casoratian_eq]
  ring

/-- Right homogeneity of the Casoratian under constant scaling. -/
theorem casoratian_const_mul_right (c : ℝ) (r u v : ℕ → ℝ) (k : ℕ) :
    casoratian r u (fun j ↦ c * v j) k = c * casoratian r u v k := by
  simp only [casoratian_eq]
  ring

/-- Abel's discrete identity: the Casoratian of any two solutions of the same linear self-adjoint
difference equation is constant on `[m, ∞)`. -/
theorem casoratian_eq_of_isLinearDiffSol {m : ℕ} {r p u v : ℕ → ℝ}
    (hu : IsLinearDiffSol m r p u) (hv : IsLinearDiffSol m r p v) :
    ∀ k ≥ m, casoratian r u v k = casoratian r u v m := by
  have hstep : ∀ k ≥ m, casoratian r u v (k + 1) = casoratian r u v k := by
    intro k hk
    have eu := hu k hk
    have ev := hv k hk
    simp only [fwdDiff_apply] at eu ev
    simp only [casoratian_eq]
    linear_combination u (k + 1) * ev - v (k + 1) * eu
  intro k hmk
  induction k with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmk
    subst hm0
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · rfl
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [hstep n hmn, ih hmn]

/-- Quotient difference formula relating `Δ (v_k / u_k)` to the Casoratian. -/
theorem fwdDiff_div_eq_casoratian_div {r u v : ℕ → ℝ} {k : ℕ}
    (hr : r k ≠ 0) (hu0 : u k ≠ 0) (hu1 : u (k + 1) ≠ 0) :
    fwdDiff (fun j ↦ v j / u j) k = casoratian r u v k / (r k * u k * u (k + 1)) := by
  rw [fwdDiff_apply, casoratian_eq]
  field_simp [hr, hu0, hu1]

/-- Telescoping Casoratian identity: for two solutions `u, v` on `[m, ∞)` and `m ≤ N ≤ n` with
nonvanishing `u` and `r` on `[N, n)`, `v n / u n - v N / u N` equals `casoratian r u v m` times
`∑ j ∈ Ico N n, (r j * u j * u (j + 1))⁻¹`. -/
theorem sum_inv_mul_eq_div_sub {m N n : ℕ} {r p u v : ℕ → ℝ}
    (hu : IsLinearDiffSol m r p u) (hv : IsLinearDiffSol m r p v)
    (hmN : m ≤ N) (hNn : N ≤ n)
    (hpos : ∀ j ∈ Finset.Ico N n, u j ≠ 0 ∧ u (j + 1) ≠ 0 ∧ r j ≠ 0) :
    v n / u n - v N / u N =
      casoratian r u v m * ∑ j ∈ Finset.Ico N n, (r j * u j * u (j + 1))⁻¹ := by
  rw [← sum_fwdDiff_Ico (fun j ↦ v j / u j) hNn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hu0, hu1, hrj⟩ := hpos j hj
  have hmj : m ≤ j := hmN.trans (Finset.mem_Ico.mp hj).1
  rw [fwdDiff_div_eq_casoratian_div hrj hu0 hu1, casoratian_eq_of_isLinearDiffSol hu hv j hmj,
    div_eq_mul_inv]

/-! ### Generalized zeros, oscillation, linear independence, recessive solutions, and majorants -/

/-- A sequence `y` has a generalized zero at `n ≥ m` if either `y n = 0` or `m < n` and
`y (n - 1) * y n < 0`. -/
def HasGenZeroAt (m : ℕ) (y : ℕ → ℝ) (n : ℕ) : Prop :=
  m ≤ n ∧ (y n = 0 ∨ (m < n ∧ y (n - 1) * y n < 0))

/-- Definitional unfolding of `HasGenZeroAt`. -/
theorem hasGenZeroAt_def (m : ℕ) (y : ℕ → ℝ) (n : ℕ) :
    HasGenZeroAt m y n ↔ m ≤ n ∧ (y n = 0 ∨ (m < n ∧ y (n - 1) * y n < 0)) :=
  Iff.rfl

/-- Characterization of `HasGenZeroAt`. -/
@[simp, grind =]
theorem hasGenZeroAt_iff (m : ℕ) (y : ℕ → ℝ) (n : ℕ) :
    HasGenZeroAt m y n ↔ m ≤ n ∧ (y n = 0 ∨ (m < n ∧ y (n - 1) * y n < 0)) :=
  Iff.rfl

/-- A sequence `y` is nontrivial on `[m, ∞)` if it is nonzero at some `k ≥ m`. -/
def IsNontrivialOn (m : ℕ) (y : ℕ → ℝ) : Prop :=
  ∃ k ≥ m, y k ≠ 0

/-- Definitional unfolding of `IsNontrivialOn`. -/
theorem isNontrivialOn_def (m : ℕ) (y : ℕ → ℝ) :
    IsNontrivialOn m y ↔ ∃ k ≥ m, y k ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsNontrivialOn`. -/
@[simp, grind =]
theorem isNontrivialOn_iff (m : ℕ) (y : ℕ → ℝ) :
    IsNontrivialOn m y ↔ ∃ k ≥ m, y k ≠ 0 :=
  Iff.rfl

/-- A sequence `y` is nonoscillatory on `[m, ∞)` if `y k * y (k + 1) > 0` for all sufficiently
large `k ≥ m`. -/
def IsNonoscillatorySol (m : ℕ) (y : ℕ → ℝ) : Prop :=
  ∃ N ≥ m, ∀ k ≥ N, 0 < y k * y (k + 1)

/-- Definitional unfolding of `IsNonoscillatorySol`. -/
theorem isNonoscillatorySol_def (m : ℕ) (y : ℕ → ℝ) :
    IsNonoscillatorySol m y ↔ ∃ N ≥ m, ∀ k ≥ N, 0 < y k * y (k + 1) :=
  Iff.rfl

/-- Characterization of `IsNonoscillatorySol`. -/
@[simp, grind =]
theorem isNonoscillatorySol_iff (m : ℕ) (y : ℕ → ℝ) :
    IsNonoscillatorySol m y ↔ ∃ N ≥ m, ∀ k ≥ N, 0 < y k * y (k + 1) :=
  Iff.rfl

/-- A linear self-adjoint difference equation on `[m, ∞)` is nonoscillatory if every nontrivial
solution on `[m, ∞)` is nonoscillatory. -/
def IsNonoscillatoryEq (m : ℕ) (r p : ℕ → ℝ) : Prop :=
  ∀ y, IsLinearDiffSol m r p y → IsNontrivialOn m y → IsNonoscillatorySol m y

/-- Definitional unfolding of `IsNonoscillatoryEq`. -/
theorem isNonoscillatoryEq_def (m : ℕ) (r p : ℕ → ℝ) :
    IsNonoscillatoryEq m r p ↔
      ∀ y, IsLinearDiffSol m r p y → IsNontrivialOn m y → IsNonoscillatorySol m y :=
  Iff.rfl

/-- Characterization of `IsNonoscillatoryEq`. -/
@[simp, grind =]
theorem isNonoscillatoryEq_iff (m : ℕ) (r p : ℕ → ℝ) :
    IsNonoscillatoryEq m r p ↔
      ∀ y, IsLinearDiffSol m r p y → IsNontrivialOn m y → IsNonoscillatorySol m y :=
  Iff.rfl

/-- Two sequences `u, v` are linearly independent on `[m, ∞)` if any linear combination vanishing
on `[m, ∞)` has both coefficients zero. -/
def IsLinIndepOn (m : ℕ) (u v : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, (∀ k ≥ m, a * u k + b * v k = 0) → a = 0 ∧ b = 0

/-- Definitional unfolding of `IsLinIndepOn`. -/
theorem isLinIndepOn_def (m : ℕ) (u v : ℕ → ℝ) :
    IsLinIndepOn m u v ↔ ∀ a b : ℝ, (∀ k ≥ m, a * u k + b * v k = 0) → a = 0 ∧ b = 0 :=
  Iff.rfl

/-- Characterization of `IsLinIndepOn`. -/
@[simp, grind =]
theorem isLinIndepOn_iff (m : ℕ) (u v : ℕ → ℝ) :
    IsLinIndepOn m u v ↔ ∀ a b : ℝ, (∀ k ≥ m, a * u k + b * v k = 0) → a = 0 ∧ b = 0 :=
  Iff.rfl

/-- A nontrivial solution `u` of the linear self-adjoint difference equation on `[m, ∞)` is
recessive if `u k / y k → 0` as `k → ∞` for every linearly independent solution `y`. -/
def IsRecessiveSol (m : ℕ) (r p u : ℕ → ℝ) : Prop :=
  IsLinearDiffSol m r p u ∧ IsNontrivialOn m u ∧
    ∀ y, IsLinearDiffSol m r p y → IsLinIndepOn m u y →
      Tendsto (fun k ↦ u k / y k) atTop (𝓝 0)

/-- Definitional unfolding of `IsRecessiveSol`. -/
theorem isRecessiveSol_def (m : ℕ) (r p u : ℕ → ℝ) :
    IsRecessiveSol m r p u ↔
      IsLinearDiffSol m r p u ∧ IsNontrivialOn m u ∧
        ∀ y, IsLinearDiffSol m r p y → IsLinIndepOn m u y →
          Tendsto (fun k ↦ u k / y k) atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of `IsRecessiveSol`. -/
@[simp, grind =]
theorem isRecessiveSol_iff (m : ℕ) (r p u : ℕ → ℝ) :
    IsRecessiveSol m r p u ↔
      IsLinearDiffSol m r p u ∧ IsNontrivialOn m u ∧
        ∀ y, IsLinearDiffSol m r p y → IsLinIndepOn m u y →
          Tendsto (fun k ↦ u k / y k) atTop (𝓝 0) :=
  Iff.rfl

/-- The linear equation with coefficients `(R, P)` is a Sturm majorant of `(r, p)` on `[m, ∞)` if
`0 < R k ≤ r k` and `0 ≤ p k ≤ P k` for all `k ≥ m`. -/
def IsSturmMajorant (m : ℕ) (r p R P : ℕ → ℝ) : Prop :=
  ∀ k ≥ m, 0 < R k ∧ R k ≤ r k ∧ 0 ≤ p k ∧ p k ≤ P k

/-- Definitional unfolding of `IsSturmMajorant`. -/
theorem isSturmMajorant_def (m : ℕ) (r p R P : ℕ → ℝ) :
    IsSturmMajorant m r p R P ↔ ∀ k ≥ m, 0 < R k ∧ R k ≤ r k ∧ 0 ≤ p k ∧ p k ≤ P k :=
  Iff.rfl

/-- Characterization of `IsSturmMajorant`. -/
@[simp, grind =]
theorem isSturmMajorant_iff (m : ℕ) (r p R P : ℕ → ℝ) :
    IsSturmMajorant m r p R P ↔ ∀ k ≥ m, 0 < R k ∧ R k ≤ r k ∧ 0 ≤ p k ∧ p k ≤ P k :=
  Iff.rfl

/-- Every nonoscillatory sequence on `[m, ∞)` is nontrivial on `[m, ∞)`. -/
theorem IsNonoscillatorySol.isNontrivialOn {m : ℕ} {y : ℕ → ℝ} (hy : IsNonoscillatorySol m y) :
    IsNontrivialOn m y := by
  rcases hy with ⟨N, hNm, hpos⟩
  have h0 : 0 < y N * y (N + 1) := hpos N le_rfl
  exact ⟨N, hNm, left_ne_zero_of_mul (ne_of_gt h0)⟩

/-- A nonoscillatory sequence on `[m, ∞)` is eventually strictly positive or eventually strictly
negative. -/
theorem IsNonoscillatorySol.eventually_pos_or_neg {m : ℕ} {y : ℕ → ℝ}
    (hy : IsNonoscillatorySol m y) :
    ∃ N ≥ m, (∀ k ≥ N, 0 < y k) ∨ (∀ k ≥ N, y k < 0) := by
  rcases hy with ⟨N, hNm, hpos⟩
  have hN0 : y N ≠ 0 := left_ne_zero_of_mul (ne_of_gt (hpos N le_rfl))
  refine ⟨N, hNm, ?_⟩
  rcases lt_or_gt_of_ne hN0 with hneg | hgt
  · right
    intro k hk
    induction k with
    | zero =>
      have hNzero : N = 0 := Nat.eq_zero_of_le_zero hk
      subst hNzero
      exact hneg
    | succ n ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact hneg
      · have hn : N ≤ n := Nat.lt_succ_iff.mp hlt
        have hprev : y n < 0 := ih hn
        have hmul : 0 < y n * y (n + 1) := hpos n hn
        nlinarith
  · left
    intro k hk
    induction k with
    | zero =>
      have hNzero : N = 0 := Nat.eq_zero_of_le_zero hk
      subst hNzero
      exact hgt
    | succ n ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact hgt
      · have hn : N ≤ n := Nat.lt_succ_iff.mp hlt
        have hprev : 0 < y n := ih hn
        have hmul : 0 < y n * y (n + 1) := hpos n hn
        nlinarith

/-- For `n > m`, having a generalized zero at `n` is equivalent to `y (n - 1) * y n ≤ 0` when
`y (n - 1) ≠ 0`, and in general `HasGenZeroAt m y n` holds iff `y n = 0 ∨ y (n - 1) * y n < 0`. -/
theorem hasGenZeroAt_iff_not_same_sign {m n : ℕ} {y : ℕ → ℝ} (hmn : m < n)
    (hprev : y (n - 1) ≠ 0) :
    HasGenZeroAt m y n ↔ ¬ (0 < y (n - 1) * y n) := by
  rw [hasGenZeroAt_iff]
  constructor
  · rintro ⟨_, hy0 | ⟨_, hlt⟩⟩
    · rw [hy0, mul_zero]; exact lt_irrefl 0
    · exact not_lt.mpr (le_of_lt hlt)
  · intro hnot
    refine ⟨le_of_lt hmn, ?_⟩
    rcases eq_or_ne (y n) 0 with hy0 | hyn
    · exact Or.inl hy0
    · right
      refine ⟨hmn, ?_⟩
      have hne : y (n - 1) * y n ≠ 0 := mul_ne_zero hprev hyn
      exact lt_of_le_of_ne (not_lt.mp hnot) hne

/-- A sequence has no generalized zero on `[m, ∞)` iff it is strictly positive on `[m, ∞)` or
strictly negative on `[m, ∞)`. -/
theorem no_hasGenZeroAt_iff_all_pos_or_all_neg (m : ℕ) (y : ℕ → ℝ) :
    (∀ k ≥ m, ¬ HasGenZeroAt m y k) ↔ (∀ k ≥ m, 0 < y k) ∨ (∀ k ≥ m, y k < 0) := by
  constructor
  · intro hno
    have hne : ∀ k ≥ m, y k ≠ 0 := fun k hk hy0 ↦ hno k hk ⟨hk, Or.inl hy0⟩
    have hmul : ∀ k ≥ m, 0 < y k * y (k + 1) := by
      intro k hk
      have hnot : ¬ HasGenZeroAt m y (k + 1) := hno (k + 1) (by omega)
      have hiff := hasGenZeroAt_iff_not_same_sign (m := m) (n := k + 1) (y := y) (by omega)
        (by simpa using hne k hk)
      simp only [Nat.add_sub_cancel] at hiff
      exact not_not.mp (hiff.not.mp hnot)
    have hm0 : y m ≠ 0 := hne m le_rfl
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · right
      intro k hk
      induction k with
      | zero =>
        have hmzero : m = 0 := Nat.eq_zero_of_le_zero hk
        subst hmzero
        exact hneg
      | succ n ih =>
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact hneg
        · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
          have hprev : y n < 0 := ih hmn
          have hp : 0 < y n * y (n + 1) := hmul n hmn
          nlinarith
    · left
      intro k hk
      induction k with
      | zero =>
        have hmzero : m = 0 := Nat.eq_zero_of_le_zero hk
        subst hmzero
        exact hpos
      | succ n ih =>
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact hpos
        · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
          have hprev : 0 < y n := ih hmn
          have hp : 0 < y n * y (n + 1) := hmul n hmn
          nlinarith
  · rintro (hpos | hneg) k hk hgz
    · rcases hgz with ⟨_, hy0 | ⟨hmk, hlt⟩⟩
      · exact ne_of_gt (hpos k hk) hy0
      · have h1 : 0 < y (k - 1) := hpos (k - 1) (by omega)
        have h2 : 0 < y k := hpos k hk
        nlinarith
    · rcases hgz with ⟨_, hy0 | ⟨hmk, hlt⟩⟩
      · exact ne_of_lt (hneg k hk) hy0
      · have h1 : y (k - 1) < 0 := hneg (k - 1) (by omega)
        have h2 : y k < 0 := hneg k hk
        nlinarith

/-- Two solutions of a linear self-adjoint difference equation (with `r k ≠ 0` on `[m, ∞)`) are
linearly independent on `[m, ∞)` iff their Casoratian at `m` is nonzero. -/
theorem isLinIndepOn_iff_casoratian_ne_zero {m : ℕ} {r p u v : ℕ → ℝ}
    (hr : ∀ k ≥ m, r k ≠ 0) (hu : IsLinearDiffSol m r p u) (hv : IsLinearDiffSol m r p v) :
    IsLinIndepOn m u v ↔ casoratian r u v m ≠ 0 := by
  constructor
  · intro hind hcas
    rw [casoratian_eq] at hcas
    have hdet : u m * v (m + 1) - u (m + 1) * v m = 0 :=
      (mul_eq_zero.mp hcas).resolve_left (hr m le_rfl)
    by_cases hum : u m = 0
    · by_cases hum1 : u (m + 1) = 0
      · have hu0 : ∀ k ≥ m, u k = 0 :=
          eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_at le_rfl hr hu hum hum1
        have h10 : (1 : ℝ) = 0 ∧ (0 : ℝ) = 0 :=
          hind 1 0 (fun k hk ↦ by simp [hu0 k hk])
        exact one_ne_zero h10.1
      · have hvm : v m = 0 := by
          rw [hum, zero_mul, zero_sub, neg_eq_zero] at hdet
          exact (mul_eq_zero.mp hdet).resolve_left hum1
        have hw : IsLinearDiffSol m r p (fun k ↦ v (m + 1) * u k + (-u (m + 1)) * v k) :=
          (hu.const_mul _).add (hv.const_mul _)
        have hw0 : ∀ k ≥ m, v (m + 1) * u k + (-u (m + 1)) * v k = 0 := by
          refine eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_at le_rfl hr hw ?_ ?_
          · simp [hum, hvm]
          · ring
        have hab := hind (v (m + 1)) (-u (m + 1)) hw0
        exact hum1 (neg_eq_zero.mp hab.2)
    · have hw : IsLinearDiffSol m r p (fun k ↦ v m * u k + (-u m) * v k) :=
        (hu.const_mul _).add (hv.const_mul _)
      have hw0 : ∀ k ≥ m, v m * u k + (-u m) * v k = 0 := by
        refine eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_at le_rfl hr hw ?_ ?_
        · ring
        · linarith
      have hab := hind (v m) (-u m) hw0
      exact hum (neg_eq_zero.mp hab.2)
  · intro hcas a b hcomb
    rw [casoratian_eq] at hcas
    have hdet : u m * v (m + 1) - u (m + 1) * v m ≠ 0 := right_ne_zero_of_mul hcas
    have e0 : a * u m + b * v m = 0 := hcomb m le_rfl
    have e1 : a * u (m + 1) + b * v (m + 1) = 0 := hcomb (m + 1) (Nat.le_succ m)
    have ha : a * (u m * v (m + 1) - u (m + 1) * v m) = 0 := by
      linear_combination v (m + 1) * e0 - v m * e1
    have hb : b * (u m * v (m + 1) - u (m + 1) * v m) = 0 := by
      linear_combination u m * e1 - u (m + 1) * e0
    exact ⟨(mul_eq_zero.mp ha).resolve_right hdet, (mul_eq_zero.mp hb).resolve_right hdet⟩

/-- Two-dimensional basis representation: if two solutions `u, v` have nonzero Casoratian at `m`,
every solution `w` is a linear combination `c₁ * u k + c₂ * v k` on `[m, ∞)`. -/
theorem exists_linear_comb_of_casoratian_ne_zero {m : ℕ} {r p u v w : ℕ → ℝ}
    (hr : ∀ k ≥ m, r k ≠ 0) (hu : IsLinearDiffSol m r p u) (hv : IsLinearDiffSol m r p v)
    (hw : IsLinearDiffSol m r p w) (hcas : casoratian r u v m ≠ 0) :
    ∃ c₁ c₂ : ℝ, ∀ k ≥ m, w k = c₁ * u k + c₂ * v k := by
  rw [casoratian_eq] at hcas
  set D := u m * v (m + 1) - u (m + 1) * v m with hD_def
  have hD : D ≠ 0 := right_ne_zero_of_mul hcas
  let c₁ : ℝ := (w m * v (m + 1) - w (m + 1) * v m) / D
  let c₂ : ℝ := (u m * w (m + 1) - u (m + 1) * w m) / D
  refine ⟨c₁, c₂, ?_⟩
  have hcomb : IsLinearDiffSol m r p (fun k ↦ c₁ * u k + c₂ * v k) :=
    (hu.const_mul c₁).add (hv.const_mul c₂)
  refine eq_on_Ici_of_isLinearDiffSol_eq_at le_rfl hr hw hcomb ?_ ?_
  · dsimp only [c₁, c₂]
    field_simp [hD]
    rw [hD_def]
    ring
  · dsimp only [c₁, c₂]
    field_simp [hD]
    rw [hD_def]
    ring

/-- Scaling a recessive solution by a nonzero constant yields a recessive solution. -/
theorem IsRecessiveSol.const_mul {m : ℕ} {r p u : ℕ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hu : IsRecessiveSol m r p u) :
    IsRecessiveSol m r p (fun k ↦ c * u k) := by
  refine ⟨hu.1.const_mul c, ?_, ?_⟩
  · rcases hu.2.1 with ⟨k, hk, huk⟩
    exact ⟨k, hk, mul_ne_zero hc huk⟩
  · intro y hy hind
    have hind' : IsLinIndepOn m u y := by
      intro a b hcomb
      have hcomb' : ∀ k ≥ m, (a / c) * (c * u k) + b * y k = 0 := fun k hk ↦ by
        have hcancel : a / c * (c * u k) = a * u k := by field_simp [hc]
        rw [hcancel]
        exact hcomb k hk
      obtain ⟨hac, hb⟩ := hind (a / c) b hcomb'
      exact ⟨(div_eq_zero_iff.mp hac).resolve_right hc, hb⟩
    have ht := hu.2.2 y hy hind'
    have hmul : Tendsto (fun k ↦ c * (u k / y k)) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul ht
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    ring

/-- Uniqueness of recessive solutions up to a nonzero scalar multiple on `[m, ∞)`. -/
theorem IsRecessiveSol.eq_const_mul_of_isRecessiveSol {m : ℕ} {r p u₁ u₂ : ℕ → ℝ}
    (hr : ∀ k ≥ m, r k ≠ 0)
    (h₁ : IsRecessiveSol m r p u₁) (h₂ : IsRecessiveSol m r p u₂) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ k ≥ m, u₂ k = c * u₁ k := by
  by_cases hcas : casoratian r u₁ u₂ m = 0
  · have hdep : ¬ IsLinIndepOn m u₁ u₂ := by
      rw [isLinIndepOn_iff_casoratian_ne_zero hr h₁.1 h₂.1]
      exact not_not.mpr hcas
    rw [isLinIndepOn_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨a, b, hcomb, hne⟩
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by
        intro ha0
        exact hne ha0 hb
      rcases h₁.2.1 with ⟨k, hk, huk⟩
      have h0 := hcomb k hk
      rw [hb, zero_mul, add_zero] at h0
      exact absurd h0 (mul_ne_zero ha huk)
    · have ha : a ≠ 0 := by
        intro ha0
        rcases h₂.2.1 with ⟨k, hk, huk⟩
        have h0 := hcomb k hk
        rw [ha0, zero_mul, zero_add] at h0
        exact absurd h0 (mul_ne_zero hb huk)
      refine ⟨-(a / b), neg_ne_zero.mpr (div_ne_zero ha hb), fun k hk ↦ ?_⟩
      have h0 := hcomb k hk
      field_simp [hb]
      linarith
  · exfalso
    have hind12 : IsLinIndepOn m u₁ u₂ :=
      (isLinIndepOn_iff_casoratian_ne_zero hr h₁.1 h₂.1).mpr hcas
    let y₁ : ℕ → ℝ := fun k ↦ u₁ k + u₂ k
    let y₂ : ℕ → ℝ := fun k ↦ u₁ k - u₂ k
    have hy₁ : IsLinearDiffSol m r p y₁ := h₁.1.add h₂.1
    have hy₂ : IsLinearDiffSol m r p y₂ := h₁.1.sub h₂.1
    have hi11 : IsLinIndepOn m u₁ y₁ := by
      intro a b hcomb
      have h' : ∀ k ≥ m, (a + b) * u₁ k + b * u₂ k = 0 := fun k hk ↦ by
        have hk0 := hcomb k hk
        dsimp only [y₁] at hk0
        linarith
      obtain ⟨hab, hb⟩ := hind12 (a + b) b h'
      exact ⟨by linarith, hb⟩
    have hi21 : IsLinIndepOn m u₂ y₁ := by
      intro a b hcomb
      have h' : ∀ k ≥ m, b * u₁ k + (a + b) * u₂ k = 0 := fun k hk ↦ by
        have hk0 := hcomb k hk
        dsimp only [y₁] at hk0
        linarith
      obtain ⟨hb, hab⟩ := hind12 b (a + b) h'
      exact ⟨by linarith, hb⟩
    have hi12 : IsLinIndepOn m u₁ y₂ := by
      intro a b hcomb
      have h' : ∀ k ≥ m, (a + b) * u₁ k + (-b) * u₂ k = 0 := fun k hk ↦ by
        have hk0 := hcomb k hk
        dsimp only [y₂] at hk0
        linarith
      obtain ⟨hab, hb⟩ := hind12 (a + b) (-b) h'
      exact ⟨by linarith, by linarith⟩
    have hi22 : IsLinIndepOn m u₂ y₂ := by
      intro a b hcomb
      have h' : ∀ k ≥ m, b * u₁ k + (a - b) * u₂ k = 0 := fun k hk ↦ by
        have hk0 := hcomb k hk
        dsimp only [y₂] at hk0
        linarith
      obtain ⟨hb, hab⟩ := hind12 b (a - b) h'
      exact ⟨by linarith, hb⟩
    have ht11 : Tendsto (fun k ↦ u₁ k / y₁ k) atTop (𝓝 0) := h₁.2.2 y₁ hy₁ hi11
    have ht21 : Tendsto (fun k ↦ u₂ k / y₁ k) atTop (𝓝 0) := h₂.2.2 y₁ hy₁ hi21
    have ht12 : Tendsto (fun k ↦ u₁ k / y₂ k) atTop (𝓝 0) := h₁.2.2 y₂ hy₂ hi12
    have ht22 : Tendsto (fun k ↦ u₂ k / y₂ k) atTop (𝓝 0) := h₂.2.2 y₂ hy₂ hi22
    have hsum : Tendsto
        (fun k ↦ (u₁ k / y₁ k + u₂ k / y₁ k) + (u₁ k / y₂ k - u₂ k / y₂ k)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) + 0 + (0 - 0) = 0 := by norm_num
      simpa only [h0] using (ht11.add ht21).add (ht12.sub ht22)
    have hge : (1 : ℝ) ≤ 0 := by
      refine ge_of_tendsto hsum ?_
      filter_upwards [eventually_ge_atTop m] with k hk
      have hne : u₁ k ≠ 0 ∨ u₂ k ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hcas_k : casoratian r u₁ u₂ k = 0 := by
          rw [casoratian_eq, hboth.1, hboth.2]
          ring
        rw [casoratian_eq_of_isLinearDiffSol h₁.1 h₂.1 k hk] at hcas_k
        exact hcas hcas_k
      by_cases hy1z : y₁ k = 0 <;> by_cases hy2z : y₂ k = 0
      · exfalso
        dsimp only [y₁, y₂] at hy1z hy2z
        rcases hne with h1ne | h2ne
        · exact h1ne (by linarith)
        · exact h2ne (by linarith)
      · have h1v : u₁ k / y₁ k + u₂ k / y₁ k = 0 := by simp [hy1z]
        have h2v : u₁ k / y₂ k - u₂ k / y₂ k = 1 := by
          rw [← sub_div]
          exact div_self hy2z
        rw [h1v, h2v]
        norm_num
      · have h1v : u₁ k / y₁ k + u₂ k / y₁ k = 1 := by
          rw [← add_div]
          exact div_self hy1z
        have h2v : u₁ k / y₂ k - u₂ k / y₂ k = 0 := by simp [hy2z]
        rw [h1v, h2v]
        norm_num
      · have h1v : u₁ k / y₁ k + u₂ k / y₁ k = 1 := by
          rw [← add_div]
          exact div_self hy1z
        have h2v : u₁ k / y₂ k - u₂ k / y₂ k = 1 := by
          rw [← sub_div]
          exact div_self hy2z
        rw [h1v, h2v]
        norm_num
    linarith

/-- Recessive solutions remain recessive when restricting from `[m₁, ∞)` to `[m₂, ∞)` (assuming
`r k ≠ 0` on `[m₁, ∞)`). -/
theorem IsRecessiveSol.mono_eq {m₁ m₂ : ℕ} {r p u : ℕ → ℝ} (hm : m₁ ≤ m₂)
    (hr : ∀ k ≥ m₁, r k ≠ 0) (hu : IsRecessiveSol m₁ r p u) :
    IsRecessiveSol m₂ r p u := by
  refine ⟨hu.1.mono hm, ?_, ?_⟩
  · by_contra htriv
    rw [isNontrivialOn_iff] at htriv
    push Not at htriv
    have hzero : ∀ k ≥ m₁, u k = 0 :=
      eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_at hm hr hu.1
        (htriv m₂ le_rfl) (htriv (m₂ + 1) (Nat.le_succ m₂))
    rcases hu.2.1 with ⟨k, hk, huk⟩
    exact huk (hzero k hk)
  · intro y hy hind
    obtain ⟨y', hy', hy'0, hy'1⟩ :=
      exists_isLinearDiffSol_at (p := p) (N := m₂) hr (y m₂) (y (m₂ + 1))
    have hagree : ∀ k ≥ m₂, y' k = y k :=
      eq_on_Ici_of_isLinearDiffSol_eq_at le_rfl (fun k hk ↦ hr k (hm.trans hk))
        (hy'.mono hm) hy hy'0 hy'1
    have hind' : IsLinIndepOn m₁ u y' := by
      intro a b hcomb
      refine hind a b fun k hk ↦ ?_
      rw [← hagree k hk]
      exact hcomb k (hm.trans hk)
    have ht := hu.2.2 y' hy' hind'
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop m₂] with k hk
    rw [hagree k hk]

/-- Reflexivity of `IsSturmMajorant` whenever `0 < r k` and `0 ≤ p k` on `[m, ∞)`. -/
theorem IsSturmMajorant.refl {m : ℕ} {r p : ℕ → ℝ} (hr : ∀ k ≥ m, 0 < r k)
    (hp : ∀ k ≥ m, 0 ≤ p k) : IsSturmMajorant m r p r p :=
  fun k hk ↦ ⟨hr k hk, le_rfl, hp k hk, le_rfl⟩

/-- Transitivity of `IsSturmMajorant`. -/
theorem IsSturmMajorant.trans {m : ℕ} {r₁ p₁ r₂ p₂ r₃ p₃ : ℕ → ℝ}
    (h12 : IsSturmMajorant m r₁ p₁ r₂ p₂) (h23 : IsSturmMajorant m r₂ p₂ r₃ p₃) :
    IsSturmMajorant m r₁ p₁ r₃ p₃ := by
  intro k hk
  obtain ⟨_, h21, hp1, hp12⟩ := h12 k hk
  obtain ⟨hR3, h32, _, hp23⟩ := h23 k hk
  exact ⟨hR3, h32.trans h21, hp1, hp12.trans hp23⟩

/-- Positivity of the minorant diffusion coefficient `r k` from `IsSturmMajorant`. -/
theorem IsSturmMajorant.pos_r {m : ℕ} {r p R P : ℕ → ℝ}
    (h : IsSturmMajorant m r p R P) {k : ℕ} (hk : m ≤ k) : 0 < r k := by
  obtain ⟨hR, hRr, _, _⟩ := h k hk
  exact hR.trans_le hRr

end Papers.arxiv_2011_12048

end
