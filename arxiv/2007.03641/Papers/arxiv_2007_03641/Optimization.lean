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

public import Papers.arxiv_2007_03641.Defs

/-!
# Deterministic Optimization, Error Decomposition, and Norm Estimation Lemmas

This module proves the deterministic optimization and algebraic ingredients of Jie Shen,
*One-Bit Compressed Sensing via One-Shot Hard Thresholding* (`arXiv:2007.03641v1`):

- Hard thresholding argmin and inner-product bounds, and Proposition 2.1 (closed-form global
  optimum of the non-convex 1-bit compressed sensing program).
- The modular error decomposition for well-specified, misspecified, and generic constraint sets
  (Section 3.3, Remark 3.7, and Appendix A.4), together with closed-form global optima for
  nonnegative $k$-sparse unit vectors and $k$-sparse ternary vectors.
- Deterministic support recovery (Lemma 4.1) and the misspecification $\ell_\infty$-norm identity
  (Equation (4.5)).
- Deterministic norm estimation bounds for both $t_0 = 0$ and $t_0 \neq 0$ (Section 4.2 and
  Appendix A.6).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2007_03641

open scoped RealInnerProductSpace Matrix

/-! ### 1. Hard Thresholding Argmin and Inner-Product Bounds -/

/-- Hard thresholding $\mathcal{H}_k(z)$ minimizes $\|u - z\|_2$ over all $k$-sparse vectors
$u \in \mathbb{R}^d$. -/
theorem norm_sub_hardThreshold_le {d k : ℕ} (z u : EuclideanSpace ℝ (Fin d))
    (hu : l0Norm u ≤ k) :
    ‖hardThreshold k z - z‖ ≤ ‖u - z‖ := by
  have hsp : Matrix.IsSparseVec k (WithLp.ofLp u) :=
    ⟨supp u, l0Norm_def u ▸ hu, fun i hi ↦ not_not.mp (mt mem_supp_iff.mpr hi)⟩
  have h := Matrix.vecL2Norm_sub_vecHardThreshold_le (WithLp.ofLp z) hsp
  have h1 : Matrix.vecL2Norm (WithLp.ofLp z - Matrix.vecHardThreshold k (WithLp.ofLp z)) =
      ‖hardThreshold k z - z‖ := by
    rw [Matrix.vecL2Norm_eq_norm_toLp, norm_sub_rev]; congr 1; ext j; simp [hardThreshold_def]
  have h2 : Matrix.vecL2Norm (WithLp.ofLp z - WithLp.ofLp u) = ‖u - z‖ := by
    rw [Matrix.vecL2Norm_eq_norm_toLp, norm_sub_rev]; congr 1
  simpa only [h1, h2] using h

private lemma norm_sq_sub_restrict_eq {d : ℕ} (S : Finset (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ if j ∈ S then v j else 0)
    ‖w - v‖ ^ 2 + ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
  intro w
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S <;> simp [w, hj]

/-- For any $k$-sparse unit vector $x \in \mathbb{R}^d$,
$\langle v, x \rangle \le \|\mathcal{H}_k(v)\|_2$. -/
theorem inner_le_norm_hardThreshold {d k : ℕ} (v x : EuclideanSpace ℝ (Fin d))
    (hx_sparse : l0Norm x ≤ k) (hx_norm : ‖x‖ = 1) :
    ⟪v, x⟫ ≤ ‖hardThreshold k v‖ := by
  let S := supp x
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ if j ∈ S then v j else 0)
  have hinner : ⟪v, x⟫ = ⟪w, x⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp [w, hj]
    · simp [w, hj, not_not.mp (mt mem_supp_iff.mpr hj)]
  have hcs : ⟪w, x⟫ ≤ ‖w‖ := by simpa [hx_norm] using real_inner_le_norm w x
  have hw_sparse : l0Norm w ≤ k := by
    rw [l0Norm_def] at hx_sparse ⊢
    refine (Finset.card_le_card fun j hj ↦ ?_).trans hx_sparse
    rw [mem_supp_iff] at hj; by_contra hnot; exact hj (by simp [w, S, hnot])
  have hht_eq : hardThreshold k v =
      WithLp.toLp 2 (fun j ↦ if j ∈ topMagSupp k v then v j else 0) := by
    ext j; simp [hardThreshold_apply]
  have hpyth_w := norm_sq_sub_restrict_eq S v
  have hpyth_ht : ‖hardThreshold k v - v‖ ^ 2 + ‖hardThreshold k v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [hht_eq]; exact norm_sq_sub_restrict_eq (topMagSupp k v) v
  have hmin : ‖hardThreshold k v - v‖ ≤ ‖w - v‖ := norm_sub_hardThreshold_le v w hw_sparse
  have hmin_sq : ‖hardThreshold k v - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (hardThreshold k v - v), norm_nonneg (w - v)]) hmin
  have hw_le : ‖w‖ ≤ ‖hardThreshold k v‖ := by
    nlinarith [norm_nonneg w, norm_nonneg (hardThreshold k v)]
  exact hinner.le.trans (hcs.trans hw_le)

/-- For $k \ge 1$ and $v \neq 0$, the normalized hard-thresholded vector attains the upper bound
$\langle v, \mathcal{H}_k(v) / \|\mathcal{H}_k(v)\|_2 \rangle = \|\mathcal{H}_k(v)\|_2$. -/
theorem inner_hardThreshold_normalized {d k : ℕ} (hk : 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ⟪v, normalizedHardThreshold k v⟫ = ‖hardThreshold k v‖ := by
  have hpos : 0 < ‖hardThreshold k v‖ := norm_hardThreshold_pos_of_ne_zero hk hv
  have hinner_ht : ⟪v, hardThreshold k v⟫ = ‖hardThreshold k v‖ ^ 2 := by
    rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ topMagSupp k v
    · simp [hardThreshold_apply, hj, sq]
    · simp [hardThreshold_apply, hj]
  rw [normalizedHardThreshold_def, inner_smul_right, hinner_ht]
  field_simp [hpos.ne']

/-! ### 2. Proposition 2.1: Closed-Form Global Optimum -/

/-- Closed-form global optimum of the non-convex 1-bit compressed sensing program:
for $k \ge 1$ and $A^\top y \neq 0$, the one-shot hard thresholding estimator
$\hat{x} = \mathcal{H}_k(A^\top y) / \|\mathcal{H}_k(A^\top y)\|_2$ is a global maximizer. -/
theorem isGlobalOpt_oneShotEstimator {n d k : ℕ} (hk : 1 ≤ k)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (hv : correlationVec a y ≠ 0) :
    IsGlobalOpt a y k (oneShotEstimator a y k) := by
  rw [isGlobalOpt_iff]
  refine ⟨isFeasible_iff.mpr ⟨l0Norm_oneShotEstimator_le a y k, norm_oneShotEstimator hk hv⟩,
    fun x hx ↦ ?_⟩
  rw [isFeasible_iff] at hx
  rw [oneShotEstimator_def, inner_hardThreshold_normalized hk hv]
  exact inner_le_norm_hardThreshold (correlationVec a y) x hx.1 hx.2

/-! ### 3. Deterministic Error Decomposition -/

private lemma norm_sub_le_of_inner_ge {n d : ℕ} (hn : 1 ≤ n)
    {a : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 ≤ ρ)
    {z xhat : EuclideanSpace ℝ (Fin d)}
    (hz_norm : ‖z‖ = 1) (hxhat_norm : ‖xhat‖ = 1)
    (hopt : ⟪correlationVec a y, z⟫ ≤ ⟪correlationVec a y, xhat⟫)
    (hrho : l1Norm (xhat - z) ≤ ρ * ‖xhat - z‖) :
    ‖xhat - z‖ ≤ (2 * ρ / lam) * lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • z) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hopt_scaled : 0 ≤ ⟪(n : ℝ)⁻¹ • correlationVec a y, xhat - z⟫ := by
    rw [inner_smul_left, inner_sub_right]; simp only [conj_trivial]
    nlinarith [inv_pos.mpr hn_pos, sub_nonneg.mpr hopt]
  have hnorm_sq : ‖xhat - z‖ ^ 2 = 2 * ⟪-z, xhat - z⟫ := by
    rw [norm_sub_sq_real, hxhat_norm, hz_norm, inner_neg_left, inner_sub_right,
      real_inner_self_eq_norm_sq, hz_norm, real_inner_comm z xhat]; ring
  have hlhs : (lam / 2) * ‖xhat - z‖ ^ 2 = -⟪lam • z, xhat - z⟫ := by
    rw [hnorm_sq, inner_neg_left, inner_smul_left]; simp only [conj_trivial]; ring
  have hstep1 :
      (lam / 2) * ‖xhat - z‖ ^ 2 ≤ ⟪(n : ℝ)⁻¹ • correlationVec a y - lam • z, xhat - z⟫ := by
    rw [inner_sub_left]; linarith
  have hstep2 :
      (lam / 2) * ‖xhat - z‖ ^ 2 ≤
        lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • z) * (ρ * ‖xhat - z‖) :=
    hstep1.trans ((inner_le_lInfNorm_mul_l1Norm _ _).trans
      (mul_le_mul_of_nonneg_left hrho (lInfNorm_nonneg _)))
  by_cases hzero : ‖xhat - z‖ = 0
  · rw [hzero]; exact mul_nonneg (div_nonneg (by linarith) hlam.le) (lInfNorm_nonneg _)
  · have hpos : 0 < ‖xhat - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hmul :
        lam * ‖xhat - z‖ ≤ 2 * ρ * lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • z) := by
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith

/-- Generic constraint-set error decomposition with restricted induced norm bound $\rho$:
if $\mathcal{K} \subseteq S^{d-1}$, $\bar{x}, \hat{x} \in \mathcal{K}$, $\hat{x}$ maximizes
$\langle A^\top y, x \rangle$ over $\mathcal{K}$, and $\|u - v\|_1 \le \rho \|u - v\|_2$ on
$\mathcal{K} - \mathcal{K}$, then
$\|\hat{x} - \bar{x}\|_2 \le (2\rho / \lambda) \|\frac{1}{n} A^\top y - \lambda \bar{x}\|_\infty$.
-/
theorem norm_sub_le_of_generic_constraint {n d : ℕ} (hn : 1 ≤ n)
    {a : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 ≤ ρ)
    {K : Set (EuclideanSpace ℝ (Fin d))} {xbar xhat : EuclideanSpace ℝ (Fin d)}
    (hxbar : xbar ∈ K) (hxhat : xhat ∈ K)
    (hunit : ∀ x ∈ K, ‖x‖ = 1)
    (hopt : ∀ x ∈ K, ⟪correlationVec a y, x⟫ ≤ ⟪correlationVec a y, xhat⟫)
    (hrho : ∀ u ∈ K, ∀ v ∈ K, l1Norm (u - v) ≤ ρ * ‖u - v‖) :
    ‖xhat - xbar‖ ≤
      (2 * ρ / lam) * lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • xbar) :=
  norm_sub_le_of_inner_ge hn hlam hρ (hunit xbar hxbar) (hunit xhat hxhat)
    (hopt xbar hxbar) (hrho xhat hxhat xbar hxbar)

/-- Deterministic error decomposition under model misspecification: for any global optimum
$\hat{x}$ of the $k$-sparse unit-sphere program and any nonzero signal $\bar{x}$, writing
$z = \mathcal{H}_k(\bar{x}) / \|\mathcal{H}_k(\bar{x})\|_2$,
$$\|\hat{x} - z\|_2 \le \frac{2\sqrt{2k}}{\lambda}
  \left\|\frac{1}{n} A^\top y - \lambda \bar{x}\right\|_\infty
  + 2\sqrt{2k}\,\|z - \bar{x}\|_\infty.$$ -/
theorem norm_sub_le_of_isGlobalOpt_misspec {n d k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {a : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    {xbar xhat : EuclideanSpace ℝ (Fin d)} (hxbar : xbar ≠ 0)
    (hopt : IsGlobalOpt a y k xhat) :
    ‖xhat - normalizedHardThreshold k xbar‖ ≤
      (2 * Real.sqrt (2 * k) / lam) *
        lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • xbar) +
      2 * Real.sqrt (2 * k) * lInfNorm (normalizedHardThreshold k xbar - xbar) := by
  let z := normalizedHardThreshold k xbar
  have hz_l0 : l0Norm z ≤ k := l0Norm_normalizedHardThreshold_le k xbar
  have hz_norm : ‖z‖ = 1 := norm_normalizedHardThreshold hk hxbar
  rw [isGlobalOpt_iff] at hopt
  have hxhat_feas := isFeasible_iff.mp hopt.1
  have hl0_diff : l0Norm (xhat - z) ≤ 2 * k := by
    calc l0Norm (xhat - z) ≤ l0Norm xhat + l0Norm z := l0Norm_sub_le xhat z
      _ ≤ k + k := add_le_add hxhat_feas.1 hz_l0
      _ = 2 * k := by ring
  have hl1 : l1Norm (xhat - z) ≤ Real.sqrt (2 * k) * ‖xhat - z‖ :=
    (l1Norm_le_sqrt_l0Norm_mul_norm (xhat - z)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hl0_diff)) (norm_nonneg _))
  have hbase := norm_sub_le_of_inner_ge hn hlam (Real.sqrt_nonneg _) hz_norm hxhat_feas.2
    (hopt.2 z (isFeasible_iff.mpr ⟨hz_l0, hz_norm⟩)) hl1
  have htri :
      lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • z) ≤
        lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • xbar) + lam * lInfNorm (z - xbar) := by
    have h1 := lInfNorm_sub_le ((n : ℝ)⁻¹ • correlationVec a y) (lam • xbar) (lam • z)
    have h2 : lInfNorm (lam • xbar - lam • z) = lam * lInfNorm (z - xbar) := by
      rw [← smul_sub, lInfNorm_smul, abs_of_pos hlam, lInfNorm_sub_comm]
    linarith
  have hcoef : 0 ≤ 2 * Real.sqrt (2 * k) / lam := div_nonneg (by positivity) hlam.le
  calc ‖xhat - z‖
      ≤ (2 * Real.sqrt (2 * k) / lam) *
          lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • z) := hbase
    _ ≤ (2 * Real.sqrt (2 * k) / lam) *
          (lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • xbar) +
            lam * lInfNorm (z - xbar)) := mul_le_mul_of_nonneg_left htri hcoef
    _ = (2 * Real.sqrt (2 * k) / lam) *
          lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • xbar) +
        2 * Real.sqrt (2 * k) * lInfNorm (z - xbar) := by field_simp [hlam.ne']

/-- Deterministic error decomposition in the well-specified regime ($\|\bar{x}\|_2 = 1$,
$\|\bar{x}\|_0 \le k$):
$$\|\hat{x} - \bar{x}\|_2 \le \frac{2\sqrt{2k}}{\lambda}
  \left\|\frac{1}{n} A^\top y - \lambda \bar{x}\right\|_\infty.$$ -/
theorem norm_sub_le_of_isGlobalOpt {n d k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {a : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    {xbar xhat : EuclideanSpace ℝ (Fin d)}
    (hxbar_norm : ‖xbar‖ = 1) (hxbar_sparse : l0Norm xbar ≤ k)
    (hopt : IsGlobalOpt a y k xhat) :
    ‖xhat - xbar‖ ≤
      (2 * Real.sqrt (2 * k) / lam) *
        lInfNorm ((n : ℝ)⁻¹ • correlationVec a y - lam • xbar) := by
  have hxbar_ne : xbar ≠ 0 := by
    intro h; rw [h, norm_zero] at hxbar_norm; norm_num at hxbar_norm
  have hmiss := norm_sub_le_of_isGlobalOpt_misspec hn hk hlam hxbar_ne hopt
  rw [normalizedHardThreshold_eq_self hxbar_norm hxbar_sparse, sub_self] at hmiss
  simpa [lInfNorm_def] using hmiss

/-! ### 4. Closed-Form Solutions for Structured Constraint Sets -/

/-- Nonnegative $k$-sparse unit constraint set
$\mathcal{K}_+ = \{x \in \mathbb{R}^d : \|x\|_0 \le k,\ \|x\|_2 = 1,\ x \ge 0\}$. -/
def IsNonnegSparseUnit {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  l0Norm x ≤ k ∧ ‖x‖ = 1 ∧ ∀ j : Fin d, 0 ≤ x j

@[simp] lemma isNonnegSparseUnit_iff {d : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsNonnegSparseUnit k x ↔ l0Norm x ≤ k ∧ ‖x‖ = 1 ∧ ∀ j : Fin d, 0 ≤ x j := by rfl

/-- Coordinatewise positive part $(v_+)_j = \max(v_j, 0)$. -/
noncomputable def posPartVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ max (v j) 0)

lemma posPartVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    posPartVec v = WithLp.toLp 2 (fun j : Fin d ↦ max (v j) 0) := by rfl

@[simp] lemma posPartVec_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    posPartVec v j = max (v j) 0 := by rfl

/-- Closed-form maximizer over $\mathcal{K}_+$: when $v$ has at least one positive coordinate,
it applies normalized $k$-sparse hard thresholding to $v_+$; when all coordinates of $v$ are
nonpositive (and $d \ge 1$), it selects the standard basis vector at a maximum coordinate of $v$. -/
noncomputable def nonnegSparseEstimator {d : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ∃ j : Fin d, 0 < v j then
    normalizedHardThreshold k (posPartVec v)
  else if hd : 0 < d then
    let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    let jstar := Classical.choose (Finset.exists_max_image Finset.univ (fun j : Fin d ↦ v j) hne)
    WithLp.toLp 2 (Pi.single jstar (1 : ℝ))
  else 0

lemma nonnegSparseEstimator_of_exists_pos {d : ℕ} {k : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hpos : ∃ j : Fin d, 0 < v j) :
    nonnegSparseEstimator k v = normalizedHardThreshold k (posPartVec v) := by
  simp [nonnegSparseEstimator, hpos]

/-- Closed-form global optimality of `nonnegSparseEstimator` over $\mathcal{K}_+$. -/
theorem isGlobalOpt_nonnegSparseEstimator {n d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    IsNonnegSparseUnit k (nonnegSparseEstimator k (correlationVec a y)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), IsNonnegSparseUnit k x →
        ⟪correlationVec a y, x⟫ ≤
          ⟪correlationVec a y, nonnegSparseEstimator k (correlationVec a y)⟫ := by
  set v := correlationVec a y
  by_cases hpos : ∃ j : Fin d, 0 < v j
  · have hest := nonnegSparseEstimator_of_exists_pos (k := k) hpos
    have hvp_ne : posPartVec v ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ := hpos; intro h0
      have := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u j₀) h0
      simp only [posPartVec_apply, PiLp.zero_apply] at this
      linarith [le_max_left (v j₀) 0]
    have hfeas : IsNonnegSparseUnit k (nonnegSparseEstimator k v) := by
      rw [hest, isNonnegSparseUnit_iff]
      refine ⟨l0Norm_normalizedHardThreshold_le k (posPartVec v),
        norm_normalizedHardThreshold hk hvp_ne, fun j ↦ ?_⟩
      rw [normalizedHardThreshold_def, PiLp.smul_apply, smul_eq_mul, hardThreshold_apply]
      split_ifs
      · exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (le_max_right _ _)
      · simp
    refine ⟨hfeas, fun x hx ↦ ?_⟩
    rw [isNonnegSparseUnit_iff] at hx
    have hle_pos : ⟪v, x⟫ ≤ ⟪posPartVec v, x⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, posPartVec_apply]
      exact mul_le_mul_of_nonneg_left (le_max_left (v j) 0) (hx.2.2 j)
    have heq_opt : ⟪v, normalizedHardThreshold k (posPartVec v)⟫ =
        ⟪posPartVec v, normalizedHardThreshold k (posPartVec v)⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, normalizedHardThreshold_def, PiLp.smul_apply,
        smul_eq_mul, hardThreshold_apply, posPartVec_apply]
      by_cases hjm : j ∈ topMagSupp k (posPartVec v)
      · simp only [hjm, ↓reduceIte]
        by_cases hvj : 0 ≤ v j
        · rw [max_eq_left hvj]
        · rw [max_eq_right (le_of_not_ge hvj)]; ring
      · simp [hjm]
    rw [hest, heq_opt, inner_hardThreshold_normalized hk hvp_ne]
    exact hle_pos.trans (inner_le_norm_hardThreshold (posPartVec v) x hx.1 hx.2.1)
  · have hd_pos : 0 < d := by omega
    have hnonpos : ∀ j : Fin d, v j ≤ 0 := fun j ↦ by
      by_contra h; exact hpos ⟨j, lt_of_not_ge h⟩
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    let hex := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ v j) hne
    let jstar := Classical.choose hex
    have hjstar_max : ∀ j : Fin d, v j ≤ v jstar :=
      fun j ↦ (Classical.choose_spec hex).2 j (Finset.mem_univ j)
    let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single jstar (1 : ℝ))
    have hest : nonnegSparseEstimator k v = e := by
      simp [nonnegSparseEstimator, hpos, hd_pos, e, jstar]
    have hfeas : IsNonnegSparseUnit k (nonnegSparseEstimator k v) := by
      rw [hest, isNonnegSparseUnit_iff]
      refine ⟨?_, ?_, fun j ↦ by simp only [e, Pi.single_apply]; split_ifs <;> norm_num⟩
      · rw [l0Norm_def]
        have hsub : supp e ⊆ {jstar} := fun j hj ↦ by
          rw [mem_supp_iff] at hj; simp only [Finset.mem_singleton]
          by_contra hne'; exact hj (by simp [e, Pi.single_eq_of_ne hne'])
        exact ((Finset.card_le_card hsub).trans (by simp)).trans hk
      · have hsq : ‖e‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]; simp [e, Pi.single_apply]
        nlinarith [norm_nonneg e]
    refine ⟨hfeas, fun x hx ↦ ?_⟩
    rw [isNonnegSparseUnit_iff] at hx
    have hsum_ge_one : 1 ≤ ∑ j : Fin d, x j := by
      have hsq : ∑ j : Fin d, (x j) ^ 2 = 1 := by
        have := EuclideanSpace.real_norm_sq_eq x; rw [hx.2.1, one_pow] at this; exact this.symm
      rw [← hsq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have habs : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      rw [hx.2.1, abs_of_nonneg (hx.2.2 j)] at habs
      nlinarith [hx.2.2 j]
    have hopt_val : ⟪v, e⟫ = v jstar := by rw [PiLp.inner_apply]; simp [e, Pi.single_apply]
    rw [hest, hopt_val, PiLp.inner_apply]
    calc ∑ j : Fin d, ⟪v j, x j⟫
        = ∑ j : Fin d, x j * v j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]
      _ ≤ ∑ j : Fin d, x j * v jstar :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hjstar_max j) (hx.2.2 j)
      _ = (∑ j : Fin d, x j) * v jstar := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * v jstar := mul_le_mul_of_nonpos_right hsum_ge_one (hnonpos jstar)
      _ = v jstar := one_mul _

/-- $k$-sparse ternary constraint set
$\mathcal{K}_{\pm 1} = \{x \in \mathbb{R}^d : \|x\|_0 \le k,\ x \in \{-1, 0, 1\}^d\}$. -/
def IsTernarySparse {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  l0Norm x ≤ k ∧ ∀ j : Fin d, x j = -1 ∨ x j = 0 ∨ x j = 1

@[simp] lemma isTernarySparse_iff {d : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsTernarySparse k x ↔ l0Norm x ≤ k ∧ ∀ j : Fin d, x j = -1 ∨ x j = 0 ∨ x j = 1 := by rfl

/-- Closed-form maximizer over $\mathcal{K}_{\pm 1}$: retains the signs of the top-$k$
magnitude coordinates of $v$ and sets all other entries to zero. -/
noncomputable def ternarySparseEstimator {d : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if j ∈ topMagSupp k v then signOne (v j) else 0)

lemma ternarySparseEstimator_def {d : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    ternarySparseEstimator k v =
      WithLp.toLp 2 (fun j : Fin d ↦ if j ∈ topMagSupp k v then signOne (v j) else 0) := by rfl

@[simp] lemma ternarySparseEstimator_apply {d : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    ternarySparseEstimator k v j = if j ∈ topMagSupp k v then signOne (v j) else 0 := by rfl

private lemma sum_abs_le_sum_topMagSupp {d k : ℕ} (v : EuclideanSpace ℝ (Fin d))
    {T : Finset (Fin d)} (hT : T.card ≤ k) :
    ∑ j ∈ T, |v j| ≤ ∑ j ∈ topMagSupp k v, |v j| := by
  let S := topMagSupp k v
  have hcard_le : T.card ≤ S.card := by
    rw [card_topMagSupp]; exact le_min hT (by simpa using Finset.card_le_univ T)
  have hdecomp_T : ∑ j ∈ T, |v j| = (∑ j ∈ T \ S, |v j|) + ∑ j ∈ T ∩ S, |v j| := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hdecomp_S : ∑ j ∈ S, |v j| = (∑ j ∈ S \ T, |v j|) + ∑ j ∈ T ∩ S, |v j| := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S T),
      Finset.sdiff_union_inter]
  rw [hdecomp_T, hdecomp_S]
  have hdiff : ∑ j ∈ T \ S, |v j| ≤ ∑ j ∈ S \ T, |v j| := by
    by_cases hA : (T \ S).Nonempty
    · obtain ⟨a₀, ha₀, ha₀_max⟩ := Finset.exists_max_image (T \ S) (fun j ↦ |v j|) hA
      have hcard_diff : (T \ S).card ≤ (S \ T).card := by
        have h1 := Finset.card_inter_add_card_sdiff T S
        have h2 := Finset.card_inter_add_card_sdiff S T
        rw [Finset.inter_comm] at h2; omega
      have ha₀_not : a₀ ∉ Matrix.topMagSupport k (WithLp.ofLp v) := by
        rw [← topMagSupp_def]; exact (Finset.mem_sdiff.mp ha₀).2
      have hle_B : ∀ b ∈ S \ T, |v a₀| ≤ |v b| := fun b hb ↦ by
        have hb_mem : b ∈ Matrix.topMagSupport k (WithLp.ofLp v) := by
          rw [← topMagSupp_def]; exact (Finset.mem_sdiff.mp hb).1
        exact Matrix.abs_le_of_mem_topMagSupport hb_mem ha₀_not
      calc ∑ a ∈ T \ S, |v a|
          ≤ ∑ _a ∈ T \ S, |v a₀| := Finset.sum_le_sum fun a ha ↦ ha₀_max a ha
        _ = ((T \ S).card : ℝ) * |v a₀| := by simp
        _ ≤ ((S \ T).card : ℝ) * |v a₀| :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) (abs_nonneg _)
        _ = ∑ _b ∈ S \ T, |v a₀| := by simp
        _ ≤ ∑ b ∈ S \ T, |v b| := Finset.sum_le_sum hle_B
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

/-- Closed-form global optimality of `ternarySparseEstimator` over $\mathcal{K}_{\pm 1}$. -/
theorem isGlobalOpt_ternarySparseEstimator {n d k : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    IsTernarySparse k (ternarySparseEstimator k (correlationVec a y)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), IsTernarySparse k x →
        ⟪correlationVec a y, x⟫ ≤
          ⟪correlationVec a y, ternarySparseEstimator k (correlationVec a y)⟫ := by
  set v := correlationVec a y
  have hfeas : IsTernarySparse k (ternarySparseEstimator k v) := by
    rw [isTernarySparse_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [l0Norm_def]
      refine (Finset.card_le_card fun j hj ↦ ?_).trans (card_topMagSupp_le k v)
      rw [mem_supp_iff, ternarySparseEstimator_apply] at hj
      by_contra hnot; exact hj (by simp [hnot])
    · rw [ternarySparseEstimator_apply]; split_ifs
      · rcases signOne_mem_sign (v j) with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
  refine ⟨hfeas, fun x hx ↦ ?_⟩
  rw [isTernarySparse_iff] at hx
  have hopt_val : ⟪v, ternarySparseEstimator k v⟫ = ∑ j ∈ topMagSupp k v, |v j| := by
    rw [PiLp.inner_apply]
    calc ∑ j : Fin d, ⟪v j, ternarySparseEstimator k v j⟫
        = ∑ j : Fin d, if j ∈ topMagSupp k v then |v j| else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial, ternarySparseEstimator_apply]
            split_ifs
            · rw [mul_comm, mul_signOne]
            · simp
      _ = ∑ j ∈ topMagSupp k v, |v j| := by simp
  rw [hopt_val, PiLp.inner_apply]
  have hle_supp : ∑ j : Fin d, ⟪v j, x j⟫ ≤ ∑ j ∈ supp x, |v j| := by
    calc ∑ j : Fin d, ⟪v j, x j⟫
        = ∑ j ∈ supp x, x j * v j := by
          rw [← Finset.sum_subset (Finset.subset_univ (supp x))]
          · exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]
          · intro j _ hj; simp [RCLike.inner_apply, not_not.mp (mt mem_supp_iff.mpr hj)]
      _ ≤ ∑ j ∈ supp x, |v j| := Finset.sum_le_sum fun j _ ↦ by
          rcases hx.2 j with h | h | h
          · rw [h]; linarith [neg_le_abs (v j)]
          · rw [h, zero_mul]; exact abs_nonneg _
          · rw [h, one_mul]; exact le_abs_self _
  exact hle_supp.trans (sum_abs_le_sum_topMagSupp v (l0Norm_def x ▸ hx.1))

/-! ### 5. Support Recovery (Lemma 4.1) -/

/-- If $\|x - \bar{x}\|_2 < \bar{x}_{\min}$, then $\mathrm{supp}(\bar{x}) \subseteq
\mathrm{supp}(x)$. -/
theorem supp_subset_of_norm_sub_lt_minSupportAbs {d : ℕ}
    {x xbar : EuclideanSpace ℝ (Fin d)}
    (h : ‖x - xbar‖ < minSupportAbs xbar) :
    supp xbar ⊆ supp x := by
  intro j hj; by_contra hnot
  have hxj : x j = 0 := not_not.mp (mt mem_supp_iff.mpr hnot)
  have hmin : minSupportAbs xbar ≤ |xbar j| := minSupportAbs_le_abs hj
  have hcoord : |xbar j| ≤ ‖x - xbar‖ := by
    have h1 : |(x - xbar) j| ≤ ‖x - xbar‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - xbar) j
    simpa [hxj] using h1
  linarith

/-- If $\|x - \bar{x}\|_2 < \bar{x}_{\min}$ and $\|x\|_0 \le \|\bar{x}\|_0$, then
$\mathrm{supp}(x) = \mathrm{supp}(\bar{x})$. -/
theorem supp_eq_of_norm_sub_lt_minSupportAbs_of_l0Norm_le {d : ℕ}
    {x xbar : EuclideanSpace ℝ (Fin d)}
    (h : ‖x - xbar‖ < minSupportAbs xbar)
    (hl0 : l0Norm x ≤ l0Norm xbar) :
    supp x = supp xbar := by
  rw [l0Norm_def, l0Norm_def] at hl0
  exact (Finset.eq_of_subset_of_card_le (supp_subset_of_norm_sub_lt_minSupportAbs h) hl0).symm

/-! ### 6. Misspecification Infinity-Norm Formula (Equation (4.5)) -/

private lemma topMagSupp_eq_lt_of_antitone {d k : ℕ} (hkd : k ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hmono : Antitone (fun j : Fin d ↦ |x j|)) :
    topMagSupp k x = Finset.univ.filter (fun j : Fin d ↦ j.val < k) := by
  have hS_card : (topMagSupp k x).card = k := by rw [card_topMagSupp]; omega
  have hT_card : (Finset.univ.filter (fun j : Fin d ↦ j.val < k)).card = k := by
    have heq : Finset.univ.filter (fun j : Fin d ↦ j.val < k) =
        Finset.univ.image (Fin.castLE hkd) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
        Fin.val_castLE]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
    rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hkd)]; simp
  have hsub : topMagSupp k x ⊆ Finset.univ.filter (fun j : Fin d ↦ j.val < k) := by
    intro i hi
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hge; push Not at hge
    let U := Finset.univ.filter (fun j : Fin d ↦ j.val ≤ i.val)
    have hU_sub : U ⊆ topMagSupp k x := fun j hj ↦ by
      have hjle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
      by_cases hji : j = i
      · rwa [hji]
      · have hlt : j < i := lt_of_le_of_ne hjle hji
        by_contra hj_not
        rcases Matrix.abs_lt_or_eq_and_lt_of_mem_topMagSupport
            (topMagSupp_def k x ▸ hi) (topMagSupp_def k x ▸ hj_not) with h1 | ⟨_, h2⟩
        · exact not_le.mpr h1 (hmono hlt.le)
        · exact not_lt.mpr hlt.le h2
    have hU_card : i.val + 1 ≤ U.card := by
      have hf_mem : Finset.univ.image (Fin.castLE (Nat.succ_le_of_lt i.isLt)) ⊆ U := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨m, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ m.isLt⟩
      calc i.val + 1 = (Finset.univ : Finset (Fin (i.val + 1))).card := by simp
        _ = (Finset.univ.image (Fin.castLE (Nat.succ_le_of_lt i.isLt))).card :=
            (Finset.card_image_of_injective _ (Fin.castLE_injective _)).symm
        _ ≤ U.card := Finset.card_le_card hf_mem
    have hcard_le : U.card ≤ (topMagSupp k x).card := Finset.card_le_card hU_sub
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, hT_card])

/-- Exact misspecification $\ell_\infty$-norm formula for a unit vector sorted in descending
order of coordinate magnitudes: with $\alpha = \|\mathcal{H}_k(\bar{x})\|_2$ and
$z = \mathcal{H}_k(\bar{x}) / \alpha$,
$$\|z - \bar{x}\|_\infty = \max\left\{\left(\frac{1}{\alpha} - 1\right)|\bar{x}_0|,\;
  |\bar{x}_k|\right\}.$$ -/
theorem lInfNorm_normalizedHardThreshold_sub_eq_max {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {xbar : EuclideanSpace ℝ (Fin d)} (hxbar_norm : ‖xbar‖ = 1)
    (hmono : Antitone (fun j : Fin d ↦ |xbar j|)) :
    lInfNorm (normalizedHardThreshold k xbar - xbar) =
      max ((1 / ‖hardThreshold k xbar‖ - 1) * |xbar ⟨0, by omega⟩|) |xbar ⟨k, hkd⟩| := by
  have hxbar_ne : xbar ≠ 0 := by
    intro h; rw [h, norm_zero] at hxbar_norm; norm_num at hxbar_norm
  set α := ‖hardThreshold k xbar‖
  have hα_pos : 0 < α := norm_hardThreshold_pos_of_ne_zero hk hxbar_ne
  have hα_le_one : α ≤ 1 := by
    have hsq : α ^ 2 ≤ ‖xbar‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hardThreshold_apply]; split_ifs
      · exact le_rfl
      · simpa using sq_nonneg (xbar j)
    rw [hxbar_norm, one_pow] at hsq; nlinarith
  have hinv_ge : 0 ≤ 1 / α - 1 := by linarith [(one_le_div hα_pos).mpr hα_le_one]
  have hsupp := topMagSupp_eq_lt_of_antitone hkd.le hmono
  have hcoord : ∀ j : Fin d,
      |(normalizedHardThreshold k xbar - xbar) j| =
        if j.val < k then (1 / α - 1) * |xbar j| else |xbar j| := by
    intro j
    simp only [PiLp.sub_apply, normalizedHardThreshold_def, PiLp.smul_apply, smul_eq_mul,
      hardThreshold_apply, hsupp, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hj
    · rw [show α⁻¹ * xbar j - xbar j = (1 / α - 1) * xbar j by rw [one_div]; ring,
        abs_mul, abs_of_nonneg hinv_ge]
    · simp
  apply le_antisymm
  · rw [lInfNorm_le_iff (le_max_of_le_right (abs_nonneg _))]
    intro j; rw [hcoord j]; split_ifs with hj
    · exact le_max_of_le_left
        (mul_le_mul_of_nonneg_left (hmono (Fin.mk_le_mk.mpr (Nat.zero_le j.val))) hinv_ge)
    · exact le_max_of_le_right (hmono (Fin.mk_le_mk.mpr (le_of_not_gt hj)))
  · refine max_le ?_ ?_
    · have h0 := abs_apply_le_lInfNorm (normalizedHardThreshold k xbar - xbar) ⟨0, by omega⟩
      rw [hcoord ⟨0, by omega⟩] at h0
      have hk0 : (0 : ℕ) < k := by omega
      simpa [hk0] using h0
    · have hk_le := abs_apply_le_lInfNorm (normalizedHardThreshold k xbar - xbar) ⟨k, hkd⟩
      rw [hcoord ⟨k, hkd⟩] at hk_le; simpa using hk_le

/-! ### 7. Deterministic Norm Estimation Lemmas -/

/-- Deterministic norm estimation bound in the case $t_0 = 0$: if $\|\bar{x}\|_2 \le R$ ($R > 0$),
$x_0 \neq 0$, and the normalized augmented estimate $(x_0 / \|x_0\|_2; 0)$ lies within $\delta$
of $\bar{x}' = (\bar{x}; R) / \sqrt{\|\bar{x}\|_2^2 + R^2}$, then
$\|(R / \|x_0\|_2) x_0 - \bar{x}\|_2 \le 2 R \delta$. -/
theorem norm_est_deterministic_t0_eq_zero {d : ℕ} {xbar x0 : EuclideanSpace ℝ (Fin d)}
    {R δ : ℝ} (hR : 0 < R) (hxbar : ‖xbar‖ ≤ R) (hx0 : x0 ≠ 0)
    (hδ : ‖augmentedSignal xbar R - appendCoord (‖x0‖⁻¹ • x0) 0‖ ≤ δ) :
    ‖(R / ‖x0‖) • x0 - xbar‖ ≤ 2 * R * δ := by
  let x1 : EuclideanSpace ℝ (Fin d) := R⁻¹ • xbar
  let x2 : EuclideanSpace ℝ (Fin d) := ‖x0‖⁻¹ • x0
  let s : ℝ := Real.sqrt (‖x1‖ ^ 2 + 1)
  have hx1_le : ‖x1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_iff₀ hR).mpr (by simpa using hxbar)
  have hx2_norm : ‖x2‖ = 1 := by
    have hpos : 0 < ‖x0‖ := norm_pos_iff.mpr hx0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hs_ge_one : 1 ≤ s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x1])
  have hs_pos : 0 < s := by linarith
  have hs_le_sqrt2 : s ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x1])
  have hsqrt_eq : Real.sqrt (‖xbar‖ ^ 2 + R ^ 2) = R * s := by
    have h1 : ‖x1‖ ^ 2 = ‖xbar‖ ^ 2 / R ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_pow, inv_pow,
        div_eq_inv_mul]
    have h2 : ‖xbar‖ ^ 2 + R ^ 2 = R ^ 2 * (‖x1‖ ^ 2 + 1) := by rw [h1]; field_simp [hR.ne']
    rw [h2, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have haug_diff :
      augmentedSignal xbar R - appendCoord x2 0 = appendCoord (s⁻¹ • x1 - x2) s⁻¹ := by
    ext j; refine Fin.lastCases ?_ ?_ j
    · simp only [PiLp.sub_apply, augmentedSignal_def, PiLp.smul_apply, smul_eq_mul,
        appendCoord_last, sub_zero, hsqrt_eq]; field_simp [hR.ne', hs_pos.ne']
    · intro i
      simp only [PiLp.sub_apply, augmentedSignal_def, PiLp.smul_apply, smul_eq_mul,
        appendCoord_castSucc, hsqrt_eq, x1]; field_simp [hR.ne', hs_pos.ne']
  have hδ_eq :
      Real.sqrt (‖s⁻¹ • x1 - x2‖ ^ 2 + (s⁻¹) ^ 2) =
        ‖augmentedSignal xbar R - appendCoord x2 0‖ := by rw [haug_diff, norm_appendCoord]
  have hzeta4 : |1 - s⁻¹| ≤ s⁻¹ := by
    have hs_inv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge_one
    have hs_inv_ge : (Real.sqrt 2)⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos hs_le_sqrt2
    rw [abs_of_nonneg (sub_nonneg.mpr hs_inv_le)]
    have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : 1 ≤ 2 * (Real.sqrt 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hzeta5 :
      ‖s⁻¹ • x1 - x2‖ + s⁻¹ ≤
        Real.sqrt 2 * Real.sqrt (‖s⁻¹ • x1 - x2‖ ^ 2 + (s⁻¹) ^ 2) := by
    have hsq : (‖s⁻¹ • x1 - x2‖ + s⁻¹) ^ 2 ≤
        (Real.sqrt 2 * Real.sqrt (‖s⁻¹ • x1 - x2‖ ^ 2 + (s⁻¹) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖s⁻¹ • x1 - x2‖ - s⁻¹)]
    have ha : 0 ≤ ‖s⁻¹ • x1 - x2‖ + s⁻¹ := add_nonneg (norm_nonneg _) (inv_nonneg.mpr hs_pos.le)
    have hb : 0 ≤ Real.sqrt 2 * Real.sqrt (‖s⁻¹ • x1 - x2‖ ^ 2 + (s⁻¹) ^ 2) := by positivity
    nlinarith
  have hx1_x2 : ‖x1 - x2‖ ≤ 2 * δ := by
    calc ‖x1 - x2‖
        = s * ‖s⁻¹ • x1 - s⁻¹ • x2‖ := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
            ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      _ ≤ Real.sqrt 2 * ‖s⁻¹ • x1 - s⁻¹ • x2‖ :=
          mul_le_mul_of_nonneg_right hs_le_sqrt2 (norm_nonneg _)
      _ ≤ Real.sqrt 2 * (‖s⁻¹ • x1 - x2‖ + ‖x2 - s⁻¹ • x2‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
          simpa using norm_sub_le_norm_sub_add_norm_sub (s⁻¹ • x1) x2 (s⁻¹ • x2)
      _ = Real.sqrt 2 * (‖s⁻¹ • x1 - x2‖ + |1 - s⁻¹|) := by
          congr 2
          rw [show x2 - s⁻¹ • x2 = (1 - s⁻¹) • x2 by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, hx2_norm, mul_one]
      _ ≤ Real.sqrt 2 * (‖s⁻¹ • x1 - x2‖ + s⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (‖s⁻¹ • x1 - x2‖ ^ 2 + (s⁻¹) ^ 2)) :=
          mul_le_mul_of_nonneg_left hzeta5 (Real.sqrt_nonneg 2)
      _ = 2 * ‖augmentedSignal xbar R - appendCoord x2 0‖ := by
          rw [← mul_assoc, Real.mul_self_sqrt (by norm_num), hδ_eq]
      _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hδ (by norm_num)
  have hscale : (R / ‖x0‖) • x0 - xbar = R • (x2 - x1) := by
    ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, x1, x2]; field_simp [hR.ne']
  rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_sub_rev]; nlinarith

/-- Deterministic norm estimation bound in the unit-norm case: if $\|\bar{x}\|_2 \le R$ ($R > 0$),
$\|(x_0; t_0)\|_2 = 1$, $\delta \le \frac{1}{2\sqrt{2}}$, and
$\|\bar{x}' - (x_0; t_0)\|_2 \le \delta$, then $t_0 \ge \frac{1}{2\sqrt{2}}$ and
$\|(R / t_0) x_0 - \bar{x}\|_2 \le 4 R \delta$. -/
theorem norm_est_deterministic_t0_ne_zero {d : ℕ} {xbar x0 : EuclideanSpace ℝ (Fin d)}
    {t0 R δ : ℝ} (hR : 0 < R) (hxbar : ‖xbar‖ ≤ R)
    (hunit : ‖appendCoord x0 t0‖ = 1)
    (hδ_small : δ ≤ 1 / (2 * Real.sqrt 2))
    (hδ : ‖augmentedSignal xbar R - appendCoord x0 t0‖ ≤ δ) :
    1 / (2 * Real.sqrt 2) ≤ t0 ∧ ‖(R / t0) • x0 - xbar‖ ≤ 4 * R * δ := by
  set r : ℝ := Real.sqrt (‖xbar‖ ^ 2 + R ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_le : r ≤ Real.sqrt 2 * R := by
    calc r ≤ Real.sqrt (2 * R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg xbar])
      _ = Real.sqrt 2 * R := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hR.le]
  set u1 : EuclideanSpace ℝ (Fin d) := r⁻¹ • xbar
  set t1 : ℝ := r⁻¹ * R
  have haug_eq : augmentedSignal xbar R = appendCoord u1 t1 := by
    ext j; refine Fin.lastCases ?_ ?_ j
    · simp [augmentedSignal_def, t1, r]
    · intro i; simp [augmentedSignal_def, u1, r]
  have ht1_ge : 1 / Real.sqrt 2 ≤ t1 := by
    have : 1 / Real.sqrt 2 ≤ R / r := by rw [div_le_div_iff₀ (by positivity) hr_pos]; nlinarith
    simpa [t1, div_eq_inv_mul] using this
  have hdiff_eq :
      augmentedSignal xbar R - appendCoord x0 t0 = appendCoord (u1 - x0) (t1 - t0) := by
    rw [haug_eq]; ext j; refine Fin.lastCases ?_ ?_ j <;> simp
  have ht_diff : |t1 - t0| ≤ δ := by
    have h1 : |(appendCoord (u1 - x0) (t1 - t0)) (Fin.last d)| ≤
        ‖appendCoord (u1 - x0) (t1 - t0)‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (appendCoord (u1 - x0) (t1 - t0)) (Fin.last d)
    rw [appendCoord_last, ← hdiff_eq] at h1; exact h1.trans hδ
  have ht0_ge : 1 / (2 * Real.sqrt 2) ≤ t0 := by
    have hsub : t1 - t0 ≤ δ := (le_abs_self _).trans ht_diff
    have hhalf : 1 / Real.sqrt 2 - 1 / (2 * Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; ring
    linarith
  have ht0_pos : 0 < t0 := lt_of_lt_of_le (by positivity) ht0_ge
  have ht1_pos : 0 < t1 := by positivity
  refine ⟨ht0_ge, ?_⟩
  have hu1_sq : ‖u1‖ ^ 2 + t1 ^ 2 = 1 := by
    have := norm_sq_appendCoord u1 t1
    rw [← haug_eq, norm_augmentedSignal xbar hR, one_pow] at this; exact this.symm
  have hx0_sq : ‖x0‖ ^ 2 + t0 ^ 2 = 1 := by
    have := norm_sq_appendCoord x0 t0; rw [hunit, one_pow] at this; exact this.symm
  set c : ℝ := ⟪u1, x0⟫ + t1 * t0
  have hc_le_one : c ≤ 1 := by
    have hcs := real_inner_le_norm (appendCoord u1 t1) (appendCoord x0 t0)
    rw [inner_appendCoord, ← haug_eq, norm_augmentedSignal xbar hR, hunit, mul_one] at hcs
    exact hcs
  have hnorm_diff_sq : 2 * (1 - c) = ‖augmentedSignal xbar R - appendCoord x0 t0‖ ^ 2 := by
    rw [haug_eq, norm_sub_sq_real, ← haug_eq, norm_augmentedSignal xbar hR, hunit, haug_eq,
      inner_appendCoord]; dsimp only [c]; ring
  have hcs_sq : ⟪u1, x0⟫ ^ 2 ≤ (1 - t1 ^ 2) * (1 - t0 ^ 2) := by
    have h2 : ⟪u1, x0⟫ ^ 2 ≤ (‖u1‖ * ‖x0‖) ^ 2 := by
      simpa [sq_abs] using sq_le_sq'
        (by linarith [abs_nonneg ⟪u1, x0⟫, mul_nonneg (norm_nonneg u1) (norm_nonneg x0)])
        (abs_real_inner_le_norm u1 x0)
    rw [mul_pow, show ‖u1‖ ^ 2 = 1 - t1 ^ 2 by linarith,
      show ‖x0‖ ^ 2 = 1 - t0 ^ 2 by linarith] at h2; exact h2
  have hcross_sq : ‖t0 • u1 - t1 • x0‖ ^ 2 ≤ δ ^ 2 := by
    have hexp : ‖t0 • u1 - t1 • x0‖ ^ 2 = t0 ^ 2 + t1 ^ 2 - 2 * t0 * t1 * c := by
      have h1 : ‖t0 • u1‖ ^ 2 = t0 ^ 2 * ‖u1‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h2 : ‖t1 • x0‖ ^ 2 = t1 ^ 2 * ‖x0‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [norm_sub_sq_real, h1, h2, inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      rw [show ‖u1‖ ^ 2 = 1 - t1 ^ 2 by linarith, show ‖x0‖ ^ 2 = 1 - t0 ^ 2 by linarith]
      dsimp only [c]; ring
    have hle1 : t0 ^ 2 + t1 ^ 2 - 2 * t0 * t1 * c ≤ 1 - c ^ 2 := by
      have : (c - t1 * t0) ^ 2 ≤ (1 - t1 ^ 2) * (1 - t0 ^ 2) := by
        rwa [show c - t1 * t0 = ⟪u1, x0⟫ by dsimp only [c]; ring]
      nlinarith
    have hle3 : ‖augmentedSignal xbar R - appendCoord x0 t0‖ ^ 2 ≤ δ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (augmentedSignal xbar R - appendCoord x0 t0)]) hδ
    nlinarith
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hcross : ‖t0 • u1 - t1 • x0‖ ≤ δ := by nlinarith [norm_nonneg (t0 • u1 - t1 • x0)]
  have hprod_ge : (1 : ℝ) / 4 ≤ t1 * t0 := by
    have hmul := mul_le_mul ht1_ge ht0_ge (by positivity) ht1_pos.le
    have hsimp : (1 / Real.sqrt 2) * (1 / (2 * Real.sqrt 2)) = 1 / 4 := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; nlinarith
    linarith
  have hscale : (R / t0) • x0 - xbar = -(R / (t1 * t0)) • (t0 • u1 - t1 • x0) := by
    ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u1, t1]
    field_simp [ht0_pos.ne', hr_pos.ne', hR.ne']; ring
  rw [hscale, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (div_pos hR (mul_pos ht1_pos ht0_pos))]
  calc R / (t1 * t0) * ‖t0 • u1 - t1 • x0‖
      ≤ R / (t1 * t0) * δ :=
        mul_le_mul_of_nonneg_left hcross (div_nonneg hR.le (mul_pos ht1_pos ht0_pos).le)
    _ ≤ R / (1 / 4) * δ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hR.le (by norm_num) hprod_ge)
          hδ_nonneg
    _ = 4 * R * δ := by ring

/-- Scale-invariant deterministic norm estimation bound for an unnormalized pair $(x_0, t_0)$
with $\|x_0\|_2^2 + t_0^2 > 0$: if $\delta \le \frac{1}{2\sqrt{2}}$ and
$\|\bar{x}' - (x_0; t_0) / \|(x_0; t_0)\|_2\|_2 \le \delta$, then $t_0 > 0$ and
$\|(R / t_0) x_0 - \bar{x}\|_2 \le 4 R \delta$. -/
theorem norm_est_deterministic_unnormalized_t0_ne_zero {d : ℕ}
    {xbar x0 : EuclideanSpace ℝ (Fin d)} {t0 R δ : ℝ}
    (hR : 0 < R) (hxbar : ‖xbar‖ ≤ R)
    (hpos : 0 < ‖x0‖ ^ 2 + t0 ^ 2)
    (hδ_small : δ ≤ 1 / (2 * Real.sqrt 2))
    (hδ : ‖augmentedSignal xbar R -
      (‖appendCoord x0 t0‖)⁻¹ • appendCoord x0 t0‖ ≤ δ) :
    0 < t0 ∧ ‖(R / t0) • x0 - xbar‖ ≤ 4 * R * δ := by
  let s : ℝ := ‖appendCoord x0 t0‖
  have hs_pos : 0 < s := by
    rw [show s = Real.sqrt (‖x0‖ ^ 2 + t0 ^ 2) from norm_appendCoord x0 t0]
    exact Real.sqrt_pos.mpr hpos
  let x0' : EuclideanSpace ℝ (Fin d) := s⁻¹ • x0
  let t0' : ℝ := s⁻¹ * t0
  have happ : appendCoord x0' t0' = s⁻¹ • appendCoord x0 t0 := by
    ext j; refine Fin.lastCases ?_ ?_ j <;> simp [x0', t0']
  have hunit : ‖appendCoord x0' t0'‖ = 1 := by
    rw [happ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
      inv_mul_cancel₀ hs_pos.ne']
  rw [← happ] at hδ
  obtain ⟨ht0'_ge, hbound⟩ := norm_est_deterministic_t0_ne_zero hR hxbar hunit hδ_small hδ
  have ht0'_pos : 0 < t0' := lt_of_lt_of_le (by positivity) ht0'_ge
  have ht0_pos : 0 < t0 := by
    rw [show t0 = s * t0' by dsimp only [t0']; field_simp [hs_pos.ne']]
    exact mul_pos hs_pos ht0'_pos
  have heq : (R / t0') • x0' = (R / t0) • x0 := by
    ext j; simp only [PiLp.smul_apply, smul_eq_mul, x0', t0']
    field_simp [hs_pos.ne', ht0_pos.ne']
  rw [heq] at hbound
  exact ⟨ht0_pos, hbound⟩

end Papers.arxiv_2007_03641
