module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, "One-Bit Compressed Sensing via
   One-Shot Hard Thresholding", arXiv:2007.03641 (v1), https://arxiv.org/abs/2007.03641v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HardThresholding.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Definitions and Observation Models for One-Bit Compressed Sensing

This module defines the vector norms, support sets, top-$k$ hard thresholding operator,
non-convex 1-bit compressed sensing optimization program, one-shot hard thresholding estimator,
correlation parameters, and statistical observation models from Sections 2–4 of Jie Shen,
*One-Bit Compressed Sensing via One-Shot Hard Thresholding* (`arXiv:2007.03641v1`).

All vector operations are formulated on the canonical Euclidean carrier
`EuclideanSpace ℝ (Fin d)`, reusing `Matrix.sparseSupport`, `Matrix.vecL1Norm`,
`Matrix.topMagSupport`, and `Matrix.vecHardThreshold` from `PaperLib`, and Gaussian
distributions, conditional independence, and conditional expectations from `Mathlib`.
-/

public section

namespace Papers.arxiv_2007_03641

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix

/-! ### 1. Binary Sign, Norms, Support, and Hard Thresholding -/

/-- Binary sign function taking values in $\{-1, 1\}$ (`1` for $t \ge 0$, `-1` for $t < 0$). -/
noncomputable def signOne (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

lemma signOne_def (t : ℝ) : signOne t = if 0 ≤ t then 1 else -1 := by rfl

@[simp] lemma signOne_of_nonneg {t : ℝ} (ht : 0 ≤ t) : signOne t = 1 := by
  simp [signOne_def, ht]

@[simp] lemma signOne_of_neg {t : ℝ} (ht : t < 0) : signOne t = -1 := by
  simp [signOne_def, not_le.mpr ht]

lemma signOne_mem_sign (t : ℝ) : signOne t = 1 ∨ signOne t = -1 := by
  by_cases ht : 0 ≤ t <;> simp [signOne_def, ht]

@[simp] lemma abs_signOne (t : ℝ) : |signOne t| = 1 := by
  rcases signOne_mem_sign t with h | h <;> simp [h]

@[simp] lemma signOne_sq (t : ℝ) : (signOne t) ^ 2 = 1 := by
  rcases signOne_mem_sign t with h | h <;> simp [h]

@[simp] lemma mul_signOne (t : ℝ) : t * signOne t = |t| := by
  by_cases ht : 0 ≤ t
  · simp [signOne_of_nonneg ht, abs_of_nonneg ht]
  · have hlt : t < 0 := not_le.mp ht
    simp [signOne_of_neg hlt, abs_of_neg hlt]

lemma signOne_mul_pos {c t : ℝ} (hc : 0 < c) : signOne (c * t) = signOne t := by
  by_cases ht : 0 ≤ t
  · rw [signOne_of_nonneg (mul_nonneg hc.le ht), signOne_of_nonneg ht]
  · have hlt : t < 0 := not_le.mp ht
    rw [signOne_of_neg (mul_neg_of_pos_of_neg hc hlt), signOne_of_neg hlt]

lemma measurable_signOne : Measurable signOne :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma signOne_mem_Icc (t : ℝ) : signOne t ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases signOne_mem_sign t with h | h <;> simp [h]

/-- Support set $\mathrm{supp}(x) = \{j \in \mathrm{Fin}\, d : x_j \ne 0\}$ of a vector in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def supp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  Matrix.sparseSupport (WithLp.ofLp x)

lemma supp_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    supp x = Matrix.sparseSupport (WithLp.ofLp x) := by rfl

@[simp] lemma mem_supp_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {j : Fin d} :
    j ∈ supp x ↔ x j ≠ 0 := by
  simp [supp_def]

@[simp] lemma supp_zero {d : ℕ} : supp (0 : EuclideanSpace ℝ (Fin d)) = ∅ := by
  ext j; simp

@[simp] lemma supp_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    supp (c • x) = supp x := by
  ext j; simp [hc]

lemma supp_eq_empty_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} : supp x = ∅ ↔ x = 0 := by
  constructor
  · intro h
    ext j
    by_contra hj
    have hmem : j ∈ supp x := mem_supp_iff.mpr hj
    rw [h] at hmem
    exact Finset.notMem_empty j hmem
  · rintro rfl; exact supp_zero

/-- The $\ell_0$-"norm" $\|x\|_0 = |\mathrm{supp}(x)|$ counting nonzero coordinates. -/
noncomputable def l0Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℕ := (supp x).card

lemma l0Norm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : l0Norm x = (supp x).card := by rfl

@[simp] lemma l0Norm_zero {d : ℕ} : l0Norm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [l0Norm_def]

@[simp] lemma l0Norm_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    l0Norm (c • x) = l0Norm x := by
  simp [l0Norm_def, supp_smul hc]

lemma l0Norm_eq_zero_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} : l0Norm x = 0 ↔ x = 0 := by
  rw [l0Norm_def, Finset.card_eq_zero, supp_eq_empty_iff]

lemma l0Norm_sub_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    l0Norm (x - y) ≤ l0Norm x + l0Norm y := by
  have hsub : supp (x - y) ⊆ supp x ∪ supp y := by
    intro j hj
    simp only [mem_supp_iff, PiLp.sub_apply, Finset.mem_union] at hj ⊢
    by_contra h
    push Not at h
    exact hj (by simp [h.1, h.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The $\ell_1$-norm $\|x\|_1 = \sum_{j=1}^d |x_j|$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def l1Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  PaperLib.Matrix.vecL1Norm (WithLp.ofLp x)

lemma l1Norm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm x = PaperLib.Matrix.vecL1Norm (WithLp.ofLp x) := by rfl

lemma l1Norm_eq_sum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : l1Norm x = ∑ j : Fin d, |x j| := by
  simp [l1Norm_def, PaperLib.Matrix.vecL1Norm_def]

lemma l1Norm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1Norm x := by
  rw [l1Norm_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Cauchy–Schwarz sparsity bound $\|x\|_1 \le \sqrt{\|x\|_0} \|x\|_2$. -/
lemma l1Norm_le_sqrt_l0Norm_mul_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm x ≤ Real.sqrt (l0Norm x : ℝ) * ‖x‖ := by
  rw [l1Norm_eq_sum, l0Norm_def]
  have hsum : ∑ j : Fin d, |x j| = ∑ j ∈ supp x, 1 * |x j| := by
    refine (Finset.sum_subset (Finset.subset_univ (supp x)) fun j _ hj ↦ ?_).symm.trans ?_
    · simp only [mem_supp_iff, not_not] at hj; simp [hj]
    · simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (supp x) (fun _ : Fin d ↦ (1 : ℝ)) (fun j ↦ |x j|)
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hle_norm : ∑ j ∈ supp x, x j ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hsq : (∑ j : Fin d, |x j|) ^ 2 ≤ (Real.sqrt ((supp x).card : ℝ) * ‖x‖) ^ 2 := by
    rw [hsum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hle_norm (Nat.cast_nonneg _))
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- The $\ell_\infty$-norm $\|x\|_\infty = \max_{1 \le j \le d} |x_j|$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def lInfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖WithLp.ofLp x‖

lemma lInfNorm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : lInfNorm x = ‖WithLp.ofLp x‖ := by rfl

lemma lInfNorm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ lInfNorm x :=
  norm_nonneg _

lemma abs_apply_le_lInfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |x j| ≤ lInfNorm x := by
  simpa [lInfNorm_def, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) j

lemma lInfNorm_le_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    lInfNorm x ≤ r ↔ ∀ j : Fin d, |x j| ≤ r := by
  rw [lInfNorm_def, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

lemma lInfNorm_sub_le {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    lInfNorm (x - z) ≤ lInfNorm (x - y) + lInfNorm (y - z) := by
  rw [lInfNorm_le_iff (add_nonneg (lInfNorm_nonneg _) (lInfNorm_nonneg _))]
  intro j
  have h1 := abs_apply_le_lInfNorm (x - y) j
  have h2 := abs_apply_le_lInfNorm (y - z) j
  have htri : |x j - z j| ≤ |x j - y j| + |y j - z j| := abs_sub_le (x j) (y j) (z j)
  simpa only [PiLp.sub_apply] using htri.trans (add_le_add h1 h2)

lemma lInfNorm_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lInfNorm (c • x) = |c| * lInfNorm x := by
  simp [lInfNorm_def, norm_smul, Real.norm_eq_abs]

lemma lInfNorm_sub_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    lInfNorm (x - y) = lInfNorm (y - x) := by
  simpa [lInfNorm_def] using norm_sub_rev (WithLp.ofLp x) (WithLp.ofLp y)

/-- Hölder's inequality $|\langle u, v \rangle| \le \|u\|_\infty \|v\|_1$. -/
lemma abs_inner_le_lInfNorm_mul_l1Norm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    |⟪u, v⟫| ≤ lInfNorm u * l1Norm v := by
  rw [PiLp.inner_apply, l1Norm_eq_sum, Finset.mul_sum]
  calc |∑ j : Fin d, ⟪u j, v j⟫|
      ≤ ∑ j : Fin d, |⟪u j, v j⟫| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |u j| * |v j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [RCLike.inner_apply, abs_mul, mul_comm]
    _ ≤ ∑ j : Fin d, lInfNorm u * |v j| := by
        refine Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (abs_apply_le_lInfNorm u j) (abs_nonneg _)

lemma inner_le_lInfNorm_mul_l1Norm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫ ≤ lInfNorm u * l1Norm v :=
  (le_abs_self _).trans (abs_inner_le_lInfNorm_mul_l1Norm u v)

/-- Index set $\mathrm{supp}(x, k)$ of the top $k$ coordinates in magnitude with lexicographic
tie-breaking (`Matrix.topMagSupport`). -/
noncomputable def topMagSupp {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  Matrix.topMagSupport k (WithLp.ofLp x)

lemma topMagSupp_def {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    topMagSupp k x = Matrix.topMagSupport k (WithLp.ofLp x) := by rfl

lemma card_topMagSupp {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (topMagSupp k x).card = min k d := by
  simp [topMagSupp_def, Matrix.card_topMagSupport]

lemma card_topMagSupp_le {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (topMagSupp k x).card ≤ k :=
  Matrix.card_topMagSupport_le k (WithLp.ofLp x)

/-- Hard thresholding operator $\mathcal{H}_k(x)$ retaining the top $k$ entries in magnitude
(with lexicographic tie-breaking). -/
noncomputable def hardThreshold {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Matrix.vecHardThreshold k (WithLp.ofLp x))

lemma hardThreshold_def {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    hardThreshold k x = WithLp.toLp 2 (Matrix.vecHardThreshold k (WithLp.ofLp x)) := by rfl

@[simp] lemma hardThreshold_apply {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    hardThreshold k x j = if j ∈ topMagSupp k x then x j else 0 := by
  simp [hardThreshold_def, topMagSupp_def, Matrix.vecHardThreshold_apply]

lemma l0Norm_hardThreshold_le {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    l0Norm (hardThreshold k x) ≤ k := by
  have hsub : supp (hardThreshold k x) ⊆ topMagSupp k x := by
    simpa [supp_def, hardThreshold_def, topMagSupp_def] using
      Matrix.sparseSupport_vecHardThreshold_subset k (WithLp.ofLp x)
  exact (Finset.card_le_card hsub).trans (card_topMagSupp_le k x)

lemma hardThreshold_eq_self_of_l0Norm_le {d : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : l0Norm x ≤ k) : hardThreshold k x = x := by
  ext j
  have hsp : Matrix.IsSparseVec k (WithLp.ofLp x) :=
    ⟨supp x, hx, fun i hi ↦ not_not.mp (mt mem_supp_iff.mpr hi)⟩
  have h := Matrix.vecHardThreshold_eq_self_iff.mpr hsp
  exact congrFun h j

lemma hardThreshold_ne_zero_of_ne_zero {d : ℕ} {k : ℕ} (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : hardThreshold k x ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, x j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx (by ext j; exact h j)
  have hd : 1 ≤ d := Fin.pos j₀
  have hcard : 0 < (topMagSupp k x).card := by
    rw [card_topMagSupp]; exact lt_min (by omega) (by omega)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
  intro hzero
  have hi_zero : x i = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hzero
    simpa [hardThreshold_apply, hi] using this
  by_cases hj₀_mem : j₀ ∈ topMagSupp k x
  · have hzero' : x j₀ = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j₀) hzero
      simpa [hardThreshold_apply, hj₀_mem] using this
    exact hj₀ hzero'
  · have hle : |x j₀| ≤ |x i| := Matrix.abs_le_of_mem_topMagSupport hi hj₀_mem
    rw [hi_zero, abs_zero] at hle
    exact hj₀ (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

lemma norm_hardThreshold_pos_of_ne_zero {d : ℕ} {k : ℕ} (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : 0 < ‖hardThreshold k x‖ :=
  norm_pos_iff.mpr (hardThreshold_ne_zero_of_ne_zero hk hx)

/-- Normalized hard thresholding $z = \mathcal{H}_k(x) / \|\mathcal{H}_k(x)\|_2$. -/
noncomputable def normalizedHardThreshold {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (‖hardThreshold k x‖)⁻¹ • hardThreshold k x

lemma normalizedHardThreshold_def {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    normalizedHardThreshold k x = (‖hardThreshold k x‖)⁻¹ • hardThreshold k x := by rfl

lemma norm_normalizedHardThreshold {d : ℕ} {k : ℕ} (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖normalizedHardThreshold k x‖ = 1 := by
  have hpos := norm_hardThreshold_pos_of_ne_zero hk hx
  rw [normalizedHardThreshold_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

lemma l0Norm_normalizedHardThreshold_le {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    l0Norm (normalizedHardThreshold k x) ≤ k := by
  by_cases h : ‖hardThreshold k x‖ = 0
  · simp [normalizedHardThreshold_def, h]
  · rw [normalizedHardThreshold_def, l0Norm_smul (inv_ne_zero h)]
    exact l0Norm_hardThreshold_le k x

lemma normalizedHardThreshold_eq_self {d : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx_norm : ‖x‖ = 1) (hx_sparse : l0Norm x ≤ k) :
    normalizedHardThreshold k x = x := by
  rw [normalizedHardThreshold_def, hardThreshold_eq_self_of_l0Norm_le hx_sparse, hx_norm,
    inv_one, one_smul]

/-- Minimum nonzero coordinate magnitude $\bar{x}_{\min} = \min_{i \in \mathrm{supp}(\bar{x})}
|\bar{x}_i|$ (Equation (4.1)), defined as `0` when `x = 0`. -/
noncomputable def minSupportAbs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (supp x).Nonempty then (supp x).inf' h fun j ↦ |x j| else 0

lemma minSupportAbs_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    minSupportAbs x = if h : (supp x).Nonempty then (supp x).inf' h fun j ↦ |x j| else 0 := by rfl

lemma minSupportAbs_le_abs {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {j : Fin d}
    (hj : j ∈ supp x) : minSupportAbs x ≤ |x j| := by
  have hne : (supp x).Nonempty := ⟨j, hj⟩
  simp only [minSupportAbs_def, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun i ↦ |x i|) hj

lemma minSupportAbs_pos_of_ne_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < minSupportAbs x := by
  have hne : (supp x).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt supp_eq_empty_iff.mp hx)
  simp only [minSupportAbs_def, hne, ↓reduceDIte, Finset.lt_inf'_iff]
  intro j hj
  exact abs_pos.mpr (mem_supp_iff.mp hj)

/-! ### 2. Sensing Matrix, Program (2.2), and One-Shot Estimator -/

/-- Sensing matrix $A = (a_1, \dots, a_n)^\top \in \mathbb{R}^{n \times d}$ formed from rows
`a : Fin n → EuclideanSpace ℝ (Fin d)`. -/
def sensingMatrix {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ a i j

@[simp] lemma sensingMatrix_apply {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin d) : sensingMatrix a i j = a i j := by rfl

/-- Correlation vector $v = A^\top y = \sum_{i=1}^n y_i a_i \in \mathbb{R}^d$. -/
def correlationVec {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin n, y i • a i

lemma correlationVec_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    correlationVec a y = ∑ i : Fin n, y i • a i := by rfl

@[simp] lemma correlationVec_apply {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (j : Fin d) :
    correlationVec a y j = ∑ i : Fin n, y i * a i j := by
  simp [correlationVec_def, smul_eq_mul]

lemma correlationVec_eq_mulVec {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) :
    WithLp.ofLp (correlationVec a y) = (sensingMatrix a)ᵀ *ᵥ y := by
  ext j
  simp [Matrix.mulVec, dotProduct, mul_comm]

lemma inner_correlationVec_eq_dotProduct {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪correlationVec a y, x⟫ = y ⬝ᵥ (sensingMatrix a *ᵥ WithLp.ofLp x) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, correlationVec_apply, Matrix.mulVec, dotProduct,
    sensingMatrix_apply]
  calc ∑ j : Fin d, x j * ∑ i : Fin n, y i * a i j
      = ∑ j : Fin d, ∑ i : Fin n, y i * (a i j * x j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, ∑ j : Fin d, y i * (a i j * x j) := Finset.sum_comm
    _ = ∑ i : Fin n, y i * ∑ j : Fin d, a i j * x j := by
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Feasible set $\{x \in \mathbb{R}^d : \|x\|_0 \le k,\ \|x\|_2 = 1\}$ of program (2.2). -/
def IsFeasible {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  l0Norm x ≤ k ∧ ‖x‖ = 1

lemma isFeasible_iff {d : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsFeasible k x ↔ l0Norm x ≤ k ∧ ‖x‖ = 1 := by rfl

/-- `xhat` is a global optimum of the non-convex program (2.2):
$\max_{x \in \mathbb{R}^d} y^\top A x$ subject to $\|x\|_0 \le k$ and $\|x\|_2 = 1$. -/
def IsGlobalOpt {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (k : ℕ)
    (xhat : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsFeasible k xhat ∧ ∀ x : EuclideanSpace ℝ (Fin d), IsFeasible k x →
    ⟪correlationVec a y, x⟫ ≤ ⟪correlationVec a y, xhat⟫

lemma isGlobalOpt_iff {n d : ℕ} {a : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {k : ℕ} {xhat : EuclideanSpace ℝ (Fin d)} :
    IsGlobalOpt a y k xhat ↔
      IsFeasible k xhat ∧ ∀ x, IsFeasible k x →
        ⟪correlationVec a y, x⟫ ≤ ⟪correlationVec a y, xhat⟫ := by rfl

/-- One-shot hard thresholding estimator
$\hat{x} = \mathcal{H}_k(A^\top y) / \|\mathcal{H}_k(A^\top y)\|_2$ from Proposition 2.1. -/
noncomputable def oneShotEstimator {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  normalizedHardThreshold k (correlationVec a y)

lemma oneShotEstimator_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (k : ℕ) :
    oneShotEstimator a y k = normalizedHardThreshold k (correlationVec a y) := by rfl

lemma l0Norm_oneShotEstimator_le {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (k : ℕ) : l0Norm (oneShotEstimator a y k) ≤ k :=
  l0Norm_normalizedHardThreshold_le k (correlationVec a y)

lemma norm_oneShotEstimator {n d : ℕ} {a : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hv : correlationVec a y ≠ 0) :
    ‖oneShotEstimator a y k‖ = 1 :=
  norm_normalizedHardThreshold hk hv

/-! ### 3. Correlation Parameters and Statistical Observation Model -/

/-- Individual correlation parameter $\lambda_i = \mathbb{E}_{g \sim N(0, 1)}[g \cdot \theta_i(g)]$
(Equation (3.1)). -/
noncomputable def corrParam (θ : ℝ → ℝ) : ℝ :=
  ∫ g : ℝ, g * θ g ∂(gaussianReal 0 1)

lemma corrParam_def (θ : ℝ → ℝ) :
    corrParam θ = ∫ g : ℝ, g * θ g ∂(gaussianReal 0 1) := by rfl

/-- Average correlation parameter $\lambda = \frac{1}{n} \sum_{i=1}^n \lambda_i$
(Assumption (A3)). -/
noncomputable def avgCorrParam {n : ℕ} (θ : Fin n → ℝ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, corrParam (θ i)

lemma avgCorrParam_def {n : ℕ} (θ : Fin n → ℝ → ℝ) :
    avgCorrParam θ = (n : ℝ)⁻¹ * ∑ i : Fin n, corrParam (θ i) := by rfl

/-- General 1-bit observation model (Equation (2.1)) together with standing assumptions
(A1) conditional independence given $\langle a_i, \bar{x} \rangle$,
(A2) independent standard Gaussian sensing vectors $a_i \sim N(0, I_d)$ with independent samples
$(a_i, y_i)$, and (A3) positive average correlation $\lambda > 0$. -/
structure GeneralOneBitModel {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {n d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (y : Fin n → Ω → ℝ)
    (θ : Fin n → ℝ → ℝ) (xbar : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Measurability of sensing vectors. -/
  a_measurable : ∀ i, Measurable (a i)
  /-- Measurability of binary observations. -/
  y_measurable : ∀ i, Measurable (y i)
  /-- Measurability of link functions $\theta_i$. -/
  theta_measurable : ∀ i, Measurable (θ i)
  /-- Binary measurements $y_i \in \{-1, 1\}$. -/
  y_mem_sign : ∀ i ω, y i ω = 1 ∨ y i ω = -1
  /-- Link functions map into $[-1, 1]$. -/
  theta_mem_Icc : ∀ i t, θ i t ∈ Set.Icc (-1 : ℝ) 1
  /-- General observation model (2.1):
  $\mathbb{E}[y_i \mid a_i] = \theta_i(\langle a_i, \bar{x}\rangle)$. -/
  condExp_eq : ∀ i,
    μ[y i | MeasurableSpace.comap (a i) inferInstance] =ᵐ[μ] fun ω ↦ θ i ⟪a i ω, xbar⟫
  /-- Assumption (A1): given $\langle a_i, \bar{x} \rangle$, $y_i$ and $a_i$ are conditionally
  independent. -/
  condIndep : ∀ i,
    CondIndepFun
      (MeasurableSpace.comap (fun ω ↦ ⟪a i ω, xbar⟫) inferInstance)
      (Measurable.comap_le (continuous_inner.measurable.comp
        ((a_measurable i).prodMk measurable_const)))
      (y i) (a i) μ
  /-- Assumption (A2a): each sensing vector $a_i \sim N(0, I_d)$. -/
  a_hasLaw : ∀ i, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ
  /-- Assumption (A2b): the sample pairs $(a_i, y_i)$ are mutually independent across
  $i = 1, \dots, n$. -/
  indep_samples : iIndepFun (fun i ω ↦ (a i ω, y i ω)) μ
  /-- Assumption (A3): the average correlation $\lambda = \frac{1}{n}\sum_{i=1}^n \lambda_i > 0$. -/
  avgCorr_pos : 0 < avgCorrParam θ

/-- Augmented vector $(x; t) \in \mathbb{R}^{d+1}$ used in norm estimation (Section 4.2),
placing `x : EuclideanSpace ℝ (Fin d)` in the first `d` coordinates and `t : ℝ` in the last
coordinate `Fin.last d`. -/
noncomputable def appendCoord {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) t)

lemma appendCoord_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    appendCoord x t = WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) t) := by rfl

@[simp] lemma appendCoord_castSucc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (j : Fin d) :
    appendCoord x t j.castSucc = x j := by
  simp [appendCoord_def, Fin.snoc_castSucc]

@[simp] lemma appendCoord_last {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    appendCoord x t (Fin.last d) = t := by
  simp [appendCoord_def, Fin.snoc_last]

lemma norm_sq_appendCoord {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖appendCoord x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp

lemma norm_appendCoord {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖appendCoord x t‖ = Real.sqrt (‖x‖ ^ 2 + t ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (appendCoord x t)), norm_sq_appendCoord]

lemma inner_appendCoord {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (t₁ t₂ : ℝ) :
    ⟪appendCoord x₁ t₁, appendCoord x₂ t₂⟫ = ⟪x₁, x₂⟫ + t₁ * t₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [RCLike.inner_apply, mul_comm]

/-- First $d$ coordinates of a vector in $\mathbb{R}^{d+1}$. -/
noncomputable def initCoords {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ v j.castSucc)

lemma initCoords_def {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    initCoords v = WithLp.toLp 2 (fun j : Fin d ↦ v j.castSucc) := by rfl

@[simp] lemma initCoords_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d) :
    initCoords v j = v j.castSucc := by rfl

lemma appendCoord_initCoords_last {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    appendCoord (initCoords v) (v (Fin.last d)) = v := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i; simp

lemma l0Norm_appendCoord_of_ne_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ≠ 0) :
    l0Norm (appendCoord x t) = l0Norm x + 1 := by
  have heq : supp (appendCoord x t) =
      insert (Fin.last d) ((supp x).map Fin.castSuccEmb) := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [ht]
    · intro i
      simp
  rw [l0Norm_def, heq, Finset.card_insert_of_notMem, Finset.card_map, l0Norm_def]
  simp

/-- Augmented unit signal $\bar{x}' = (\bar{x}; R) / \sqrt{\|\bar{x}\|_2^2 + R^2} \in
\mathbb{R}^{d+1}$ from Section 4.2. -/
noncomputable def augmentedSignal {d : ℕ} (xbar : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (Real.sqrt (‖xbar‖ ^ 2 + R ^ 2))⁻¹ • appendCoord xbar R

lemma augmentedSignal_def {d : ℕ} (xbar : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    augmentedSignal xbar R = (Real.sqrt (‖xbar‖ ^ 2 + R ^ 2))⁻¹ • appendCoord xbar R := by rfl

lemma norm_augmentedSignal {d : ℕ} (xbar : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ‖augmentedSignal xbar R‖ = 1 := by
  have hpos : 0 < Real.sqrt (‖xbar‖ ^ 2 + R ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [augmentedSignal_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    norm_appendCoord, inv_mul_cancel₀ hpos.ne']

lemma l0Norm_augmentedSignal {d : ℕ} (xbar : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    l0Norm (augmentedSignal xbar R) = l0Norm xbar + 1 := by
  have hpos : 0 < Real.sqrt (‖xbar‖ ^ 2 + R ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [augmentedSignal_def, l0Norm_smul (inv_ne_zero hpos.ne'),
    l0Norm_appendCoord_of_ne_zero xbar hR.ne']

end Papers.arxiv_2007_03641
