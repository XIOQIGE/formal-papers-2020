module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Shary, "A variability measure for
   estimates of parameters in interval data fitting", arXiv:2003.05126v1,
   https://arxiv.org/abs/2003.05126. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2003_05126.Defs

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Perturbation Bounds and Variability Measure Justification

Formalizes the mathematical derivations justifying the interval variability measures $\mathrm{IVE}$
and $\mathrm{RVE}$ (`arXiv:2003.05126v1`, Section 3):
1. Singular value operator norm bounds and unit-vector attainability for $\sigma_{\min}(A)$ and
   $\sigma_{\max}(A)$.
2. Relative perturbation inequality $\|\Delta x\|_2 / \|x\|_2 \le \mathrm{cond}_2(A) \cdot
   \|\Delta b\|_2 / \|b\|_2$ for full-column-rank rectangular linear systems ($m \ge n$) and its
   sharpness along extreme right singular vectors (even for $n \ge 1$).
3. Point-matrix intermediate bound $\|x' - \hat{x}\|_2 \le \mathrm{cond}_2(A) \cdot \|\hat{x}\|_2
   \cdot \|b' - \hat{b}\|_2 / \|\hat{b}\|_2$.
4. Uniform right-hand side expansion and contraction laws for the recognizing functional
   $\mathrm{Tol}$, its maximizer $\hat{x}$, membership in the contracted tolerable solution set,
   and emptiness of the interior at the zero maximum level.
5. Equivalence between the Chebyshev ($\ell_\infty$) and Euclidean ($\ell_2$) norms, the
   point-matrix $\mathrm{IVE}$ enclosure bound under uniform right-hand side radius, and
   sign/vanishing properties of $\mathrm{IVE}$, $\mathrm{RVE}$, `iveExt`, and `rveExt`.

## Main declarations

- `Papers.arxiv_2003_05126.sigmaMin_mul_norm_le_norm_mulVec`,
  `Papers.arxiv_2003_05126.norm_mulVec_le_sigmaMax_mul_norm`,
  `Papers.arxiv_2003_05126.exists_unit_norm_apply_eq_sigmaMax`,
  `Papers.arxiv_2003_05126.exists_unit_norm_apply_eq_sigmaMin`.
- `Papers.arxiv_2003_05126.rect_perturbation_rel_bound`,
  `Papers.arxiv_2003_05126.rect_perturbation_rel_bound_sharp`,
  `Papers.arxiv_2003_05126.point_matrix_intermediate_bound`.
- `Papers.arxiv_2003_05126.expandRhs`, `Papers.arxiv_2003_05126.tol_expandRhs`,
  `Papers.arxiv_2003_05126.isMaxTolPoint_expandRhs_iff`,
  `Papers.arxiv_2003_05126.maxTol_expandRhs`, `Papers.arxiv_2003_05126.tol_le_rad_rhs`,
  `Papers.arxiv_2003_05126.contractRhs`, `Papers.arxiv_2003_05126.contractRhs_fst_eq`,
  `Papers.arxiv_2003_05126.contractRhs_snd_eq`,
  `Papers.arxiv_2003_05126.maxTol_contractRhs_eq_zero`,
  `Papers.arxiv_2003_05126.mem_tolerableSolutionSet_contractRhs`,
  `Papers.arxiv_2003_05126.interior_tolerableSolutionSet_contractRhs_eq_empty`.
- `Papers.arxiv_2003_05126.norm_inf_le_euclideanNorm`,
  `Papers.arxiv_2003_05126.euclideanNorm_le_sqrt_mul_norm_inf`,
  `Papers.arxiv_2003_05126.minSpectralCond2_singletonMatrix`,
  `Papers.arxiv_2003_05126.point_matrix_rect_enclosure_bound_of_eq_rad`,
  `Papers.arxiv_2003_05126.point_matrix_ive_bound_of_eq_rad`,
  `Papers.arxiv_2003_05126.ive_eq_zero_of_tol_eq_zero`,
  `Papers.arxiv_2003_05126.ive_nonneg_of_tol_nonneg`,
  `Papers.arxiv_2003_05126.ive_neg_of_tol_neg`,
  `Papers.arxiv_2003_05126.rve_eq_zero_of_tol_eq_zero`,
  `Papers.arxiv_2003_05126.rve_nonneg_of_tol_nonneg`,
  `Papers.arxiv_2003_05126.rve_neg_of_tol_neg`,
  `Papers.arxiv_2003_05126.iveExt_eq_zero_of_tol_eq_zero`,
  `Papers.arxiv_2003_05126.iveExt_nonneg_of_tol_nonneg`,
  `Papers.arxiv_2003_05126.iveExt_neg_of_tol_neg`,
  `Papers.arxiv_2003_05126.rveExt_eq_zero_of_tol_eq_zero`,
  `Papers.arxiv_2003_05126.rveExt_nonneg_of_tol_nonneg`,
  `Papers.arxiv_2003_05126.rveExt_neg_of_tol_neg`.

## Source correspondence

From `SShary-VariabilityMeasure.tex` (`arXiv:2003.05126v1`):
- Section 3.1 (Eq. (9)): `sigmaMin_mul_norm_le_norm_mulVec`, `norm_mulVec_le_sigmaMax_mul_norm`,
  `exists_unit_norm_apply_eq_sigmaMax`, `exists_unit_norm_apply_eq_sigmaMin`,
  `rect_perturbation_rel_bound`, `rect_perturbation_rel_bound_sharp`.
- Section 3.2 (Eqs. (11), (14)–(18)): `point_matrix_intermediate_bound`, `expandRhs`,
  `tol_expandRhs`, `isMaxTolPoint_expandRhs_iff`, `maxTol_expandRhs`, `tol_le_rad_rhs`,
  `contractRhs`, `contractRhs_fst_eq`, `contractRhs_snd_eq`, `maxTol_contractRhs_eq_zero`,
  `mem_tolerableSolutionSet_contractRhs`, `interior_tolerableSolutionSet_contractRhs_eq_empty`,
  `norm_inf_le_euclideanNorm`, `euclideanNorm_le_sqrt_mul_norm_inf`,
  `point_matrix_rect_enclosure_bound_of_eq_rad`, `point_matrix_ive_bound_of_eq_rad`.
- Section 3.3: `minSpectralCond2_singletonMatrix`, `ive_eq_zero_of_tol_eq_zero`,
  `ive_nonneg_of_tol_nonneg`, `ive_neg_of_tol_neg`, `rve_eq_zero_of_tol_eq_zero`,
  `rve_nonneg_of_tol_nonneg`, `rve_neg_of_tol_neg`, and their `iveExt` / `rveExt` counterparts.
-/

public section

namespace Papers.arxiv_2003_05126

noncomputable section

/-! ### Singular value operator norm bounds and attainability -/

section SingularValueBounds

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Lower singular value bound $\sigma_{\min}(A) \|x\|_2 \le \|Ax\|_2$ in the tall/square
regime $n \le m$. -/
theorem sigmaMin_mul_norm_le_norm_mulVec (A : Matrix m n ℝ)
    (hcard : Fintype.card n ≤ Fintype.card m) (x : EuclideanSpace ℝ n) :
    sigmaMin A * ‖x‖ ≤ ‖Matrix.toEuclideanLin A x‖ := by
  rw [sigmaMin_eq_of_le A hcard]
  split_ifs with hn
  · let L := Matrix.toEuclideanLin A
    have hx : x ∈ L.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ Fintype.card n - 1} := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      intro i hi
      simp only [Set.mem_ofPred_eq, not_le] at hi
      have hfr : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
      have hilt := i.isLt
      omega
    exact L.singularValues_mul_norm_le_norm_apply hx
  · rw [zero_mul]
    exact norm_nonneg _

/-- Upper singular value bound $\|Ax\|_2 \le \sigma_{\max}(A) \|x\|_2$. -/
theorem norm_mulVec_le_sigmaMax_mul_norm (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin A x‖ ≤ sigmaMax A * ‖x‖ := by
  rw [sigmaMax_def]
  let L := Matrix.toEuclideanLin A
  have hx : x ∈ L.rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} := by
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi
    exact absurd (Nat.zero_le (i : ℕ)) hi
  exact L.norm_apply_le_singularValues_mul_norm hx

/-- Unit-vector attainability of the largest singular value $\sigma_{\max}(A)$. -/
theorem exists_unit_norm_apply_eq_sigmaMax (A : Matrix m n ℝ) (hn : 0 < Fintype.card n) :
    ∃ x : EuclideanSpace ℝ n, ‖x‖ = 1 ∧ ‖Matrix.toEuclideanLin A x‖ = sigmaMax A := by
  let L := Matrix.toEuclideanLin A
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ n) := by
    simpa only [finrank_euclideanSpace] using hn
  refine ⟨L.rightSingularBasis ⟨0, hdim⟩, L.rightSingularBasis.norm_eq_one ⟨0, hdim⟩, ?_⟩
  rw [sigmaMax_def]
  exact L.norm_apply_rightSingularBasis ⟨0, hdim⟩

/-- Unit-vector attainability of the smallest rectangular singular value $\sigma_{\min}(A)$ for
any nonempty matrix ($m, n \ge 1$). -/
theorem exists_unit_norm_apply_eq_sigmaMin (A : Matrix m n ℝ)
    (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n) :
    ∃ x : EuclideanSpace ℝ n, ‖x‖ = 1 ∧ ‖Matrix.toEuclideanLin A x‖ = sigmaMin A := by
  let L := Matrix.toEuclideanLin A
  have hmn : 0 < min (Fintype.card m) (Fintype.card n) := lt_min hm hn
  have hdim : min (Fintype.card m) (Fintype.card n) - 1 <
      Module.finrank ℝ (EuclideanSpace ℝ n) := by
    rw [finrank_euclideanSpace]
    have hlt : min (Fintype.card m) (Fintype.card n) - 1 <
        min (Fintype.card m) (Fintype.card n) := Nat.sub_lt hmn Nat.one_pos
    exact lt_of_lt_of_le hlt (min_le_right _ _)
  refine ⟨L.rightSingularBasis ⟨min (Fintype.card m) (Fintype.card n) - 1, hdim⟩,
    L.rightSingularBasis.norm_eq_one _, ?_⟩
  rw [sigmaMin_def, ite_eq_left_iff.mpr fun h ↦ absurd hmn h]
  exact L.norm_apply_rightSingularBasis ⟨min (Fintype.card m) (Fintype.card n) - 1, hdim⟩

end SingularValueBounds

/-! ### Rectangular linear system perturbation inequality -/

section PerturbationInequality

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Relative perturbation bound for full-column-rank rectangular linear systems ($n \le m$,
Section 3.1, Eq. (9)):
$\|\Delta x\|_2 / \|x\|_2 \le \mathrm{cond}_2(A) \cdot \|\Delta b\|_2 / \|b\|_2$. -/
theorem rect_perturbation_rel_bound {A : Matrix m n ℝ} {x dx : EuclideanSpace ℝ n}
    {b db : EuclideanSpace ℝ m} (hmin : 0 < sigmaMin A)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hAx : Matrix.toEuclideanLin A x = b) (hAxdx : Matrix.toEuclideanLin A (x + dx) = b + db)
    (hx : x ≠ 0) :
    ‖dx‖ / ‖x‖ ≤ spectralCond2 A * (‖db‖ / ‖b‖) := by
  have hAdx : Matrix.toEuclideanLin A dx = db := by
    have hlin : Matrix.toEuclideanLin A (x + dx) = b + Matrix.toEuclideanLin A dx := by
      rw [map_add, hAx]
    exact add_left_cancel (hlin.symm.trans hAxdx)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb_pos : 0 < ‖b‖ := by
    have hlow : sigmaMin A * ‖x‖ ≤ ‖b‖ := hAx ▸ sigmaMin_mul_norm_le_norm_mulVec A hcard x
    exact lt_of_lt_of_le (mul_pos hmin hx_pos) hlow
  have h1 : sigmaMin A * ‖dx‖ ≤ ‖db‖ := hAdx ▸ sigmaMin_mul_norm_le_norm_mulVec A hcard dx
  have h2 : ‖b‖ ≤ sigmaMax A * ‖x‖ := hAx ▸ norm_mulVec_le_sigmaMax_mul_norm A x
  rw [spectralCond2_def, div_mul_div_comm, div_le_div_iff₀ hx_pos (mul_pos hmin hb_pos)]
  calc
    ‖dx‖ * (sigmaMin A * ‖b‖) = (sigmaMin A * ‖dx‖) * ‖b‖ := by ring
    _ ≤ ‖db‖ * (sigmaMax A * ‖x‖) := mul_le_mul h1 h2 (norm_nonneg b) (norm_nonneg db)
    _ = sigmaMax A * ‖db‖ * ‖x‖ := by ring

/-- Sharpness of the rectangular perturbation inequality whenever $\sigma_{\min}(A) > 0$,
attained along extreme right singular vectors (even for $n = 1$). -/
theorem rect_perturbation_rel_bound_sharp {A : Matrix m n ℝ} (hmin : 0 < sigmaMin A) :
    ∃ x dx : EuclideanSpace ℝ n,
      x ≠ 0 ∧ dx ≠ 0 ∧ Matrix.toEuclideanLin A x ≠ 0 ∧ Matrix.toEuclideanLin A dx ≠ 0 ∧
      ‖dx‖ / ‖x‖ =
        spectralCond2 A * (‖Matrix.toEuclideanLin A dx‖ / ‖Matrix.toEuclideanLin A x‖) := by
  obtain ⟨hm_pos, hn_pos⟩ := card_pos_of_sigmaMin_pos hmin
  obtain ⟨x, hx_norm, hAx_norm⟩ := exists_unit_norm_apply_eq_sigmaMax A hn_pos
  obtain ⟨dx, hdx_norm, hAdx_norm⟩ := exists_unit_norm_apply_eq_sigmaMin A hm_pos hn_pos
  have hmax_pos : 0 < sigmaMax A := by
    have h1 : 1 ≤ spectralCond2 A := one_le_spectralCond2 hmin
    rw [spectralCond2_def, one_le_div hmin] at h1
    exact lt_of_lt_of_le hmin h1
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
  have hdx_ne : dx ≠ 0 := norm_ne_zero_iff.mp (by rw [hdx_norm]; exact one_ne_zero)
  have hAx_ne : Matrix.toEuclideanLin A x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hAx_norm]; exact hmax_pos.ne')
  have hAdx_ne : Matrix.toEuclideanLin A dx ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hAdx_norm]; exact hmin.ne')
  refine ⟨x, dx, hx_ne, hdx_ne, hAx_ne, hAdx_ne, ?_⟩
  rw [hx_norm, hdx_norm, hAx_norm, hAdx_norm, spectralCond2_def]
  field_simp [hmin.ne', hmax_pos.ne']

/-- Point-matrix intermediate bound (Section 3.2, Eq. (11)): for $n \le m$ and
$\sigma_{\min}(A) > 0$,
$\|x' - \hat{x}\|_2 \le \mathrm{cond}_2(A) \cdot \|\hat{x}\|_2 \cdot \|b' - \hat{b}\|_2 /
\|\hat{b}\|_2$. -/
theorem point_matrix_intermediate_bound {A : Matrix m n ℝ}
    {x_hat x' : n → ℝ} (hmin : 0 < sigmaMin A)
    (hcard : Fintype.card n ≤ Fintype.card m) (hx_hat_ne : x_hat ≠ 0) :
    let b_hat := Matrix.toEuclideanLin A (WithLp.toLp 2 x_hat)
    let b' := Matrix.toEuclideanLin A (WithLp.toLp 2 x')
    euclideanNorm (x' - x_hat) ≤
      spectralCond2 A * euclideanNorm x_hat * (‖b' - b_hat‖ / ‖b_hat‖) := by
  intro b_hat b'
  let x_e : EuclideanSpace ℝ n := WithLp.toLp 2 x_hat
  let dx_e : EuclideanSpace ℝ n := WithLp.toLp 2 (x' - x_hat)
  have hx_e_ne : x_e ≠ 0 := fun h ↦ hx_hat_ne (congrArg WithLp.ofLp h)
  have hsum : x_e + dx_e = WithLp.toLp 2 x' := by
    ext j
    simp [x_e, dx_e]
  have hrel := rect_perturbation_rel_bound hmin hcard rfl
    (by rw [hsum, add_sub_cancel]) hx_e_ne
  have hx_pos : 0 < ‖x_e‖ := norm_pos_iff.mpr hx_e_ne
  rw [div_le_iff₀ hx_pos] at hrel
  rw [euclideanNorm_def, euclideanNorm_def]
  calc
    ‖dx_e‖ ≤ spectralCond2 A * (‖b' - b_hat‖ / ‖b_hat‖) * ‖x_e‖ := hrel
    _ = spectralCond2 A * ‖x_e‖ * (‖b' - b_hat‖ / ‖b_hat‖) := by ring

end PerturbationInequality

/-! ### Uniform right-hand side expansion and contraction -/

section RhsEvolution

/-- Uniform expansion of each component of an interval vector `b_I` by radius increment `C`. -/
@[expose] def expandRhs {m : Type*} (b_I : m → NonemptyInterval ℝ) (C : ℝ)
    (hC : ∀ i, 0 ≤ intervalRad (b_I i) + C) : m → NonemptyInterval ℝ :=
  fun i ↦ ofMidRad (intervalMid (b_I i)) (intervalRad (b_I i) + C) (hC i)

/-- Componentwise evaluation of `expandRhs`. -/
@[simp, grind =]
lemma expandRhs_apply {m : Type*} (b_I : m → NonemptyInterval ℝ) (C : ℝ)
    (hC : ∀ i, 0 ≤ intervalRad (b_I i) + C) (i : m) :
    expandRhs b_I C hC i = ofMidRad (intervalMid (b_I i)) (intervalRad (b_I i) + C) (hC i) :=
  rfl

/-- Midpoint of `expandRhs` is unchanged. -/
lemma expandRhs_mid {m : Type*} (b_I : m → NonemptyInterval ℝ) (C : ℝ)
    (hC : ∀ i, 0 ≤ intervalRad (b_I i) + C) (i : m) :
    intervalMid (expandRhs b_I C hC i) = intervalMid (b_I i) :=
  intervalMid_ofMidRad _ _ _

/-- Radius of `expandRhs` shifts by `C`. -/
lemma expandRhs_rad {m : Type*} (b_I : m → NonemptyInterval ℝ) (C : ℝ)
    (hC : ∀ i, 0 ≤ intervalRad (b_I i) + C) (i : m) :
    intervalRad (expandRhs b_I C hC i) = intervalRad (b_I i) + C :=
  intervalRad_ofMidRad _ _ _

private lemma finite_ciInf_add {m : Type*} [Finite m] [Nonempty m] (f : m → ℝ) (C : ℝ) :
    (⨅ i : m, (f i + C)) = (⨅ i : m, f i) + C := by
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun i ↦ ?_
    rw [sub_le_iff_le_add]
    exact ciInf_le (Set.finite_range _).bddBelow i
  · refine le_ciInf fun i ↦ ?_
    linarith [ciInf_le (Set.finite_range f).bddBelow i]

/-- Uniform expansion of the right-hand side shifts $\mathrm{Tol}$ by `C` (Section 3.2,
Eq. (14)): $\mathrm{Tol}(x, \mathbf{A}, \mathbf{b} + C\mathbf{e}) =
\mathrm{Tol}(x, \mathbf{A}, \mathbf{b}) + C$. -/
theorem tol_expandRhs {m n : Type*} [Finite m] [Nonempty m] [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (C : ℝ)
    (hC : ∀ i, 0 ≤ intervalRad (b_I i) + C) (x : n → ℝ) :
    tol A_I (expandRhs b_I C hC) x = tol A_I b_I x + C := by
  rw [tol_apply_eq, tol_apply_eq, ← finite_ciInf_add]
  refine iInf_congr fun i ↦ ?_
  rw [expandRhs_rad, expandRhs_mid]
  ring

/-- Global maximizers of $\mathrm{Tol}$ are invariant under uniform right-hand side expansion. -/
theorem isMaxTolPoint_expandRhs_iff {m n : Type*} [Finite m] [Nonempty m] [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (C : ℝ)
    (hC : ∀ i, 0 ≤ intervalRad (b_I i) + C) (x : n → ℝ) :
    IsMaxTolPoint A_I (expandRhs b_I C hC) x ↔ IsMaxTolPoint A_I b_I x := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h y
    rwa [tol_expandRhs, tol_expandRhs, add_le_add_iff_right] at hy
  · rw [tol_expandRhs, tol_expandRhs, add_le_add_iff_right]
    exact h y

/-- Every value of $\mathrm{Tol}$ is bounded above by every right-hand side radius
$\mathrm{rad}\,\mathbf{b}_i$. -/
theorem tol_le_rad_rhs {m n : Type*} [Finite m] [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x : n → ℝ) (i : m) :
    tol A_I b_I x ≤ intervalRad (b_I i) := by
  rw [tol_apply_eq]
  refine le_trans (ciInf_le (Set.finite_range _).bddBelow i) ?_
  have habs : 0 ≤ |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| := abs_nonneg _
  have hsum : 0 ≤ ∑ j : n, intervalRad (A_I i j) * |x j| :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (intervalRad_nonneg (A_I i j)) (abs_nonneg _)
  linarith

/-- Uniform expansion of the right-hand side shifts $\max_{x \in \mathbb{R}^n}
\mathrm{Tol}$ by `C` (Section 3.2, Eq. (15)). -/
theorem maxTol_expandRhs {m n : Type*} [Finite m] [Nonempty m] [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (C : ℝ)
    (hC : ∀ i, 0 ≤ intervalRad (b_I i) + C) :
    maxTol A_I (expandRhs b_I C hC) = maxTol A_I b_I + C := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hne1 : (Set.range (tol A_I b_I)).Nonempty := ⟨tol A_I b_I 0, 0, rfl⟩
  have hbdd1 : BddAbove (Set.range (tol A_I b_I)) :=
    ⟨intervalRad (b_I i₀), by rintro _ ⟨x, rfl⟩; exact tol_le_rad_rhs A_I b_I x i₀⟩
  have hne2 : (Set.range (tol A_I (expandRhs b_I C hC))).Nonempty :=
    ⟨tol A_I (expandRhs b_I C hC) 0, 0, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne2 ?_
    rintro _ ⟨x, rfl⟩
    rw [tol_expandRhs, maxTol_def]
    linarith [le_csSup hbdd1 ⟨x, rfl⟩]
  · rw [maxTol_def, ← le_sub_iff_add_le]
    refine csSup_le hne1 ?_
    rintro _ ⟨x, rfl⟩
    rw [le_sub_iff_add_le, ← tol_expandRhs A_I b_I C hC x]
    have hbdd2 : BddAbove (Set.range (tol A_I (expandRhs b_I C hC))) :=
      ⟨intervalRad (expandRhs b_I C hC i₀),
        by rintro _ ⟨y, rfl⟩; exact tol_le_rad_rhs A_I (expandRhs b_I C hC) y i₀⟩
    exact le_csSup hbdd2 ⟨x, rfl⟩

/-- Uniform contraction of each component of `b_I` by radius decrement `M`. -/
@[expose] def contractRhs {m : Type*} (b_I : m → NonemptyInterval ℝ) (M : ℝ)
    (hM : ∀ i, M ≤ intervalRad (b_I i)) : m → NonemptyInterval ℝ :=
  expandRhs b_I (-M) (fun i ↦ by linarith [hM i])

/-- Lower endpoint of `contractRhs` equals $\underline{\mathbf{b}}_i + M$. -/
theorem contractRhs_fst_eq {m : Type*} (b_I : m → NonemptyInterval ℝ) (M : ℝ)
    (hM : ∀ i, M ≤ intervalRad (b_I i)) (i : m) :
    (contractRhs b_I M hM i).fst = (b_I i).fst + M := by
  rw [contractRhs, expandRhs_apply, ofMidRad_fst, ← intervalMid_sub_intervalRad]
  ring

/-- Upper endpoint of `contractRhs` equals $\overline{\mathbf{b}}_i - M$. -/
theorem contractRhs_snd_eq {m : Type*} (b_I : m → NonemptyInterval ℝ) (M : ℝ)
    (hM : ∀ i, M ≤ intervalRad (b_I i)) (i : m) :
    (contractRhs b_I M hM i).snd = (b_I i).snd - M := by
  rw [contractRhs, expandRhs_apply, ofMidRad_snd, ← intervalMid_add_intervalRad]
  ring

/-- Contracting `b_I` by the maximum tolerance $M = \mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b})$
reduces the tolerance at $\hat{x}$ to zero while preserving $\hat{x}$ as a global maximizer. -/
theorem maxTol_contractRhs_eq_zero {m n : Type*} [Finite m] [Nonempty m] [Fintype n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (hx : IsMaxTolPoint A_I b_I x_hat) :
    let hM : ∀ i, tol A_I b_I x_hat ≤ intervalRad (b_I i) :=
      fun i ↦ tol_le_rad_rhs A_I b_I x_hat i
    tol A_I (contractRhs b_I (tol A_I b_I x_hat) hM) x_hat = 0 ∧
      IsMaxTolPoint A_I (contractRhs b_I (tol A_I b_I x_hat) hM) x_hat := by
  intro hM
  refine ⟨?_, ?_⟩
  · rw [contractRhs, tol_expandRhs, add_neg_cancel]
  · rw [contractRhs, isMaxTolPoint_expandRhs_iff]
    exact hx

/-- Characterization of tolerable solution set membership via nonnegativity of $\mathrm{Tol}$. -/
theorem mem_tolerableSolutionSet_iff_nonneg_tol {m n : Type*} [Finite m] [Nonempty m] [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x : n → ℝ) :
    x ∈ tolerableSolutionSet A_I b_I ↔ 0 ≤ tol A_I b_I x := by
  rw [mem_tolerableSolutionSet_iff, tol_apply_eq, le_ciInf_iff (Finite.bddBelow_range _)]
  refine ⟨fun h i ↦ ?_, fun h A hA i ↦ ?_⟩
  · have hfst_att := exists_matrixMem_mulVec_eq_fst A_I i x
    have hsnd_att := exists_matrixMem_mulVec_eq_snd A_I i x
    obtain ⟨Afst, hAfst, hfst_eq⟩ := hfst_att
    obtain ⟨Asnd, hAsnd, hsnd_eq⟩ := hsnd_att
    have hfst_mem := (h Afst hAfst i).1
    have hsnd_mem := (h Asnd hAsnd i).2
    rw [hfst_eq, ← intervalMid_sub_intervalRad, ← intervalMid_sub_intervalRad,
      intervalRowDot_mid, intervalRowDot_rad] at hfst_mem
    rw [hsnd_eq, ← intervalMid_add_intervalRad, ← intervalMid_add_intervalRad,
      intervalRowDot_mid, intervalRowDot_rad] at hsnd_mem
    have habs : |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| ≤
        intervalRad (b_I i) - ∑ j : n, intervalRad (A_I i j) * |x j| :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have hrow := mem_intervalRowDot_of_matrixMem hA i x
    rw [NonemptyInterval.mem_def, ← intervalMid_sub_intervalRad,
      ← intervalMid_add_intervalRad, intervalRowDot_mid, intervalRowDot_rad] at hrow
    have hi := h i
    have habs := abs_le.mp (show |intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| ≤
      intervalRad (b_I i) - ∑ j : n, intervalRad (A_I i j) * |x j| by linarith)
    rw [NonemptyInterval.mem_def, ← intervalMid_sub_intervalRad, ← intervalMid_add_intervalRad]
    exact ⟨by linarith [hrow.1, habs.2], by linarith [hrow.2, habs.1]⟩

/-- Any vector `x_hat` with `M ≤ tol A_I b_I x_hat` belongs to the tolerable solution set of
the contracted right-hand side `contractRhs b_I M hM`. -/
theorem mem_tolerableSolutionSet_contractRhs {m n : Type*} [Finite m] [Nonempty m] [Fintype n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ} {M : ℝ}
    (hM_le : M ≤ tol A_I b_I x_hat) :
    x_hat ∈ tolerableSolutionSet A_I
      (contractRhs b_I M (fun i ↦ le_trans hM_le (tol_le_rad_rhs A_I b_I x_hat i))) := by
  rw [mem_tolerableSolutionSet_iff_nonneg_tol, contractRhs, tol_expandRhs]
  linarith

/-- For a point matrix `A` with no zero rows (`hrow`), contracting the right-hand side to zero
maximum tolerance produces a tolerable solution set with empty interior. -/
theorem interior_tolerableSolutionSet_contractRhs_eq_empty {m n : Type*}
    [Finite m] [Nonempty m] [Fintype n]
    {A : Matrix m n ℝ} {b_I : m → NonemptyInterval ℝ} {M : ℝ}
    (hM : ∀ i, M ≤ intervalRad (b_I i))
    (hrow : ∀ i : m, ∃ j : n, A i j ≠ 0)
    (hmax : ∀ x : n → ℝ, tol (singletonMatrix A) (contractRhs b_I M hM) x ≤ 0) :
    interior (tolerableSolutionSet (singletonMatrix A) (contractRhs b_I M hM)) = ∅ := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  ext x₀
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx₀
  let b'_I := contractRhs b_I M hM
  have hx₀_mem : x₀ ∈ tolerableSolutionSet (singletonMatrix A) b'_I := interior_subset hx₀
  have htol0 : tol (singletonMatrix A) b'_I x₀ = 0 :=
    le_antisymm (hmax x₀) ((mem_tolerableSolutionSet_iff_nonneg_tol _ _ _).mp hx₀_mem)
  have hex_i : ∃ i : m,
      intervalRad (b'_I i) -
        (|intervalMid (b'_I i) - ∑ j : n, intervalMid (singletonMatrix A i j) * x₀ j| +
          ∑ j : n, intervalRad (singletonMatrix A i j) * |x₀ j|) = 0 := by
    by_contra hall
    push Not at hall
    have hpos : ∀ i : m,
        0 < intervalRad (b'_I i) -
          (|intervalMid (b'_I i) - ∑ j : n, intervalMid (singletonMatrix A i j) * x₀ j| +
            ∑ j : n, intervalRad (singletonMatrix A i j) * |x₀ j|) := by
      intro i
      have hge : tol (singletonMatrix A) b'_I x₀ ≤
          intervalRad (b'_I i) -
            (|intervalMid (b'_I i) - ∑ j : n, intervalMid (singletonMatrix A i j) * x₀ j| +
              ∑ j : n, intervalRad (singletonMatrix A i j) * |x₀ j|) := by
        rw [tol_apply_eq]
        exact ciInf_le (Finite.bddBelow_range _) i
      exact lt_of_le_of_ne (htol0 ▸ hge) (Ne.symm (hall i))
    obtain ⟨i₀⟩ := ‹Nonempty m›
    have hinf_pos : 0 < tol (singletonMatrix A) b'_I x₀ := by
      rw [tol_apply_eq]
      obtain ⟨imin, _, hmin_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : m ↦ intervalRad (b'_I i) -
          (|intervalMid (b'_I i) - ∑ j : n, intervalMid (singletonMatrix A i j) * x₀ j| +
            ∑ j : n, intervalRad (singletonMatrix A i j) * |x₀ j|))
      have hci : (⨅ i : m, (intervalRad (b'_I i) -
          (|intervalMid (b'_I i) - ∑ j : n, intervalMid (singletonMatrix A i j) * x₀ j| +
            ∑ j : n, intervalRad (singletonMatrix A i j) * |x₀ j|))) =
          intervalRad (b'_I imin) -
            (|intervalMid (b'_I imin) - ∑ j : n, intervalMid (singletonMatrix A imin j) * x₀ j| +
              ∑ j : n, intervalRad (singletonMatrix A imin j) * |x₀ j|) := by
        refine le_antisymm (ciInf_le (Finite.bddBelow_range _) imin) (le_ciInf fun i ↦ ?_)
        rw [← hmin_eq]
        exact Finset.inf'_le _ (Finset.mem_univ i)
      rw [hci]
      exact hpos imin
    linarith
  obtain ⟨i, hi⟩ := hex_i
  simp only [singletonMatrix_apply, intervalMid_pure, intervalRad_pure,
    zero_mul, Finset.sum_const_zero, add_zero] at hi
  obtain ⟨j, hj⟩ := hrow i
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let v : n → ℝ := Pi.single j 1
  have hdist_add : dist (x₀ + δ • v) x₀ < r := by
    rw [dist_pi_lt_iff hr_pos]
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dist_self_add_left, Real.norm_eq_abs,
      abs_mul, abs_of_pos hδ_pos]
    rcases eq_or_ne k j with rfl | hkj
    · simp [v, δ]; linarith
    · simp [v, hkj, hr_pos]
  have hdist_sub : dist (x₀ - δ • v) x₀ < r := by
    rw [dist_pi_lt_iff hr_pos]
    intro k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dist_self_sub_left, Real.norm_eq_abs,
      abs_mul, abs_of_pos hδ_pos]
    rcases eq_or_ne k j with rfl | hkj
    · simp [v, δ]; linarith
    · simp [v, hkj, hr_pos]
  have hmem_add : A.mulVec (x₀ + δ • v) i ∈ b'_I i :=
    interior_subset (hr_sub hdist_add) A ((matrixMem_singletonMatrix A A).mpr rfl) i
  have hmem_sub : A.mulVec (x₀ - δ • v) i ∈ b'_I i :=
    interior_subset (hr_sub hdist_sub) A ((matrixMem_singletonMatrix A A).mpr rfl) i
  have hAv_sum : ∑ k : n, A i k * v k = A i j := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [v, hkj]) (by simp)]
    simp [v]
  set c : ℝ := intervalMid (b'_I i) - ∑ k : n, A i k * x₀ k
  set d : ℝ := δ * A i j
  have hc_abs : |c| = intervalRad (b'_I i) := by linarith
  have h1 : |c - d| ≤ |c| := by
    rw [hc_abs, mem_iff_abs_sub_intervalMid_le_intervalRad] at *
    have hsum_eq : ∑ k : n, A i k * (x₀ k + δ * v k) =
        (∑ k : n, A i k * x₀ k) + δ * (∑ k : n, A i k * v k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have heq : A.mulVec (x₀ + δ • v) i - intervalMid (b'_I i) = -(c - d) := by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum_eq, hAv_sum]
      dsimp [c, d]
      ring
    rwa [heq, abs_neg] at hmem_add
  have h2 : |c + d| ≤ |c| := by
    rw [hc_abs, mem_iff_abs_sub_intervalMid_le_intervalRad] at *
    have hsum_eq : ∑ k : n, A i k * (x₀ k - δ * v k) =
        (∑ k : n, A i k * x₀ k) - δ * (∑ k : n, A i k * v k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have heq : A.mulVec (x₀ - δ • v) i - intervalMid (b'_I i) = -(c + d) := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum_eq, hAv_sum]
      dsimp [c, d]
      ring
    rwa [heq, abs_neg] at hmem_sub
  have hsq1 : (c - d) ^ 2 ≤ c ^ 2 := sq_le_sq.mpr h1
  have hsq2 : (c + d) ^ 2 ≤ c ^ 2 := sq_le_sq.mpr h2
  have hd_zero : d = 0 := by nlinarith
  exact hj ((mul_eq_zero.mp hd_zero).resolve_left hδ_pos.ne')

end RhsEvolution

/-! ### Norm equivalence and IVE / RVE properties -/

section NormEquivAndVariability

/-- Chebyshev ($\ell_\infty$) norm is bounded above by the Euclidean ($\ell_2$) norm:
$\|y\|_\infty \le \|y\|_2$ (Section 3.2, Eq. (17)). -/
theorem norm_inf_le_euclideanNorm {n : Type*} [Fintype n] (y : n → ℝ) :
    ‖y‖ ≤ euclideanNorm y := by
  rw [pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg y)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 y) i

/-- Euclidean ($\ell_2$) norm is bounded above by $\sqrt{n}\,\|y\|_\infty$
(Section 3.2, Eq. (17)). -/
theorem euclideanNorm_le_sqrt_mul_norm_inf {n : Type*} [Fintype n] (y : n → ℝ) :
    euclideanNorm y ≤ Real.sqrt (Fintype.card n) * ‖y‖ := by
  have hsq : euclideanNorm y ^ 2 ≤ (Real.sqrt (Fintype.card n) * ‖y‖) ^ 2 := by
    rw [euclideanNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i : n, y i ^ 2 ≤ ∑ _i : n, ‖y‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs]
        refine sq_le_sq.mpr ?_
        rw [abs_abs, abs_of_nonneg (norm_nonneg y)]
        exact norm_le_pi_norm y i
      _ = (Fintype.card n : ℝ) * ‖y‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
  exact (sq_le_sq₀ (euclideanNorm_nonneg y) (by positivity)).mp hsq

/-- For a singleton interval matrix, $\min_{B \in [A, A]} \mathrm{cond}_2(B) =
\mathrm{cond}_2(A)$. -/
theorem minSpectralCond2_singletonMatrix {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hmin : 0 < sigmaMin A) :
    minSpectralCond2 (singletonMatrix A) = spectralCond2 A := by
  have hset :
      {c : ℝ | ∃ B : Matrix m n ℝ, MatrixMem (singletonMatrix A) B ∧ 0 < sigmaMin B ∧
        c = spectralCond2 B} = {spectralCond2 A} := by
    ext c
    simp only [Set.mem_ofPred_eq, matrixMem_singletonMatrix, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨B, rfl, _, rfl⟩; rfl, fun hc ↦ ⟨A, rfl, hmin, hc⟩⟩
  rw [minSpectralCond2_def, hset, csInf_singleton]

/-- Rectangular point-matrix enclosure bound: for any full-column-rank $m \times n$ point
matrix $A$ ($n \le m$, $\sigma_{\min}(A) > 0$), when all components of $\mathbf{b}$ have equal
radius $M$, $A \hat{x} = \mathrm{mid}\,\mathbf{b}$, and $\|\hat{\mathbf{b}}\|_2 \le \|A\hat{x}\|_2$,
every $x' \in \varXi_{\mathrm{tol}}(A, \mathbf{b})$ satisfies
$\|x' - \hat{x}\|_2 \le \sqrt{m} \cdot \mathrm{Tol}(\hat{x}, A, \mathbf{b}) \cdot
\left(\min_{B \in [A, A]} \mathrm{cond}_2\,B\right) \cdot
\frac{\|\hat{x}\|_2}{\|\hat{\mathbf{b}}\|_2}$. -/
theorem point_matrix_rect_enclosure_bound_of_eq_rad {m n : Type*}
    [Fintype m] [Nonempty m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b_I : m → NonemptyInterval ℝ} {x_hat x' : n → ℝ} {M : ℝ}
    (hmin : 0 < sigmaMin A) (hcard : Fintype.card n ≤ Fintype.card m)
    (hrad : ∀ i, intervalRad (b_I i) = M) (hmid : A.mulVec x_hat = midVec b_I)
    (hx' : x' ∈ tolerableSolutionSet (singletonMatrix A) b_I)
    (hx_hat_ne : x_hat ≠ 0)
    (hrep_pos : 0 < euclideanNorm (representativeRhs b_I))
    (hrep_le : euclideanNorm (representativeRhs b_I) ≤
      ‖Matrix.toEuclideanLin A (WithLp.toLp 2 x_hat)‖) :
    euclideanNorm (x' - x_hat) ≤
      Real.sqrt (Fintype.card m) * tol (singletonMatrix A) b_I x_hat *
        minSpectralCond2 (singletonMatrix A) *
        (euclideanNorm x_hat / euclideanNorm (representativeRhs b_I)) := by
  have htol_eq : tol (singletonMatrix A) b_I x_hat = M := by
    rw [tol_apply_eq]
    refine le_antisymm ?_ (le_ciInf fun i ↦ ?_)
    · obtain ⟨i₀⟩ := ‹Nonempty m›
      refine le_trans (ciInf_le (Finite.bddBelow_range _) i₀) ?_
      simp only [singletonMatrix_apply, intervalMid_pure, intervalRad_pure,
        zero_mul, Finset.sum_const_zero, add_zero, hrad]
      have hrow0 : intervalMid (b_I i₀) - ∑ j : n, A i₀ j * x_hat j = 0 := by
        have hi := congrFun hmid i₀
        rw [Matrix.mulVec, dotProduct, midVec_apply] at hi
        linarith
      rw [hrow0, abs_zero, sub_zero]
    · simp only [singletonMatrix_apply, intervalMid_pure, intervalRad_pure,
        zero_mul, Finset.sum_const_zero, add_zero, hrad]
      have hrowi : intervalMid (b_I i) - ∑ j : n, A i j * x_hat j = 0 := by
        have hi := congrFun hmid i
        rw [Matrix.mulVec, dotProduct, midVec_apply] at hi
        linarith
      rw [hrowi, abs_zero, sub_zero]
  let b_hat := Matrix.toEuclideanLin A (WithLp.toLp 2 x_hat)
  let b' := Matrix.toEuclideanLin A (WithLp.toLp 2 x')
  have hinterm := point_matrix_intermediate_bound (x' := x') hmin hcard hx_hat_ne
  have hdb_le : ‖b' - b_hat‖ ≤ Real.sqrt (Fintype.card m) * M := by
    let db_vec : m → ℝ := fun i ↦ (b' - b_hat) i
    have hnorm_eq : ‖b' - b_hat‖ = euclideanNorm db_vec := rfl
    have hinf_le : ‖db_vec‖ ≤ M := by
      rw [pi_norm_le_iff_of_nonneg (by
        obtain ⟨i₀⟩ := ‹Nonempty m›
        rw [← hrad i₀]
        exact intervalRad_nonneg (b_I i₀))]
      intro i
      have hmem_i := hx' A ((matrixMem_singletonMatrix A A).mpr rfl) i
      rw [mem_iff_abs_sub_intervalMid_le_intervalRad, hrad i] at hmem_i
      have hcoord : db_vec i = A.mulVec x' i - intervalMid (b_I i) := by
        have h1 : (b' i : ℝ) = A.mulVec x' i := rfl
        have h2 : (b_hat i : ℝ) = intervalMid (b_I i) := by
          change A.mulVec x_hat i = intervalMid (b_I i)
          exact congrFun hmid i
        change (b' i : ℝ) - (b_hat i : ℝ) = A.mulVec x' i - intervalMid (b_I i)
        rw [h1, h2]
      rw [Real.norm_eq_abs, hcoord]
      exact hmem_i
    rw [hnorm_eq]
    exact le_trans (euclideanNorm_le_sqrt_mul_norm_inf db_vec)
      (mul_le_mul_of_nonneg_left hinf_le (Real.sqrt_nonneg _))
  have hquot : ‖b' - b_hat‖ / ‖b_hat‖ ≤
      (Real.sqrt (Fintype.card m) * tol (singletonMatrix A) b_I x_hat) /
        euclideanNorm (representativeRhs b_I) := by
    have htol_nonneg : 0 ≤ tol (singletonMatrix A) b_I x_hat := by
      obtain ⟨i₀⟩ := ‹Nonempty m›
      rw [htol_eq, ← hrad i₀]
      exact intervalRad_nonneg (b_I i₀)
    have hnum : ‖b' - b_hat‖ ≤ Real.sqrt (Fintype.card m) * tol (singletonMatrix A) b_I x_hat := by
      rwa [htol_eq]
    exact div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) htol_nonneg) hnum hrep_pos hrep_le
  rw [minSpectralCond2_singletonMatrix hmin]
  refine le_trans hinterm ?_
  have hc_nonneg : 0 ≤ spectralCond2 A * euclideanNorm x_hat :=
    mul_nonneg (spectralCond2_nonneg A) (euclideanNorm_nonneg x_hat)
  calc
    spectralCond2 A * euclideanNorm x_hat * (‖b' - b_hat‖ / ‖b_hat‖)
      ≤ spectralCond2 A * euclideanNorm x_hat *
          ((Real.sqrt (Fintype.card m) * tol (singletonMatrix A) b_I x_hat) /
            euclideanNorm (representativeRhs b_I)) :=
        mul_le_mul_of_nonneg_left hquot hc_nonneg
    _ = Real.sqrt (Fintype.card m) * tol (singletonMatrix A) b_I x_hat * spectralCond2 A *
          (euclideanNorm x_hat / euclideanNorm (representativeRhs b_I)) := by ring

/-- Square-case corollary of `point_matrix_rect_enclosure_bound_of_eq_rad` (Section 3.2,
Eq. (18)): when `Fintype.card m = Fintype.card n` and $\sigma_{\min}(A) > 0$, replacing
$\sqrt{m}$ by $\sqrt{n}$ yields $\|x' - \hat{x}\|_2 \le \mathrm{IVE}(A, \mathbf{b})$. -/
theorem point_matrix_ive_bound_of_eq_rad {m n : Type*}
    [Fintype m] [Nonempty m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b_I : m → NonemptyInterval ℝ} {x_hat x' : n → ℝ} {M : ℝ}
    (hmin : 0 < sigmaMin A) (hcard : Fintype.card m = Fintype.card n)
    (hrad : ∀ i, intervalRad (b_I i) = M) (hmid : A.mulVec x_hat = midVec b_I)
    (hx' : x' ∈ tolerableSolutionSet (singletonMatrix A) b_I)
    (hx_hat_ne : x_hat ≠ 0)
    (hrep_pos : 0 < euclideanNorm (representativeRhs b_I))
    (hrep_le : euclideanNorm (representativeRhs b_I) ≤
      ‖Matrix.toEuclideanLin A (WithLp.toLp 2 x_hat)‖) :
    euclideanNorm (x' - x_hat) ≤ ive (singletonMatrix A) b_I x_hat := by
  have hrect := point_matrix_rect_enclosure_bound_of_eq_rad hmin hcard.ge hrad hmid hx' hx_hat_ne
    hrep_pos hrep_le
  rw [ive_def, ← hcard]
  exact hrect

/-- When $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) = 0$, the finite carrier `ive` vanishes. -/
theorem ive_eq_zero_of_tol_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (htol : tol A_I b_I x_hat = 0) :
    ive A_I b_I x_hat = 0 := by
  rw [ive_def, htol]
  ring

/-- When $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) \ge 0$, `ive` is nonnegative. -/
theorem ive_nonneg_of_tol_nonneg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (htol : 0 ≤ tol A_I b_I x_hat) :
    0 ≤ ive A_I b_I x_hat := by
  rw [ive_def]
  have hcond : 0 ≤ minSpectralCond2 A_I := minSpectralCond2_nonneg A_I
  have h1 : 0 ≤ Real.sqrt (Fintype.card n) := Real.sqrt_nonneg _
  have h2 : 0 ≤ euclideanNorm x_hat / euclideanNorm (representativeRhs b_I) :=
    div_nonneg (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)
  positivity

/-- When `A_I` contains a full-rank matrix ($\min_{A \in \mathbf{A}} \mathrm{cond}_2\,A \ge 1$),
$\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) < 0$, $\hat{x} \ne 0$, and $\hat{\mathbf{b}} \ne 0$,
$\mathrm{IVE}$ is strictly negative. -/
theorem ive_neg_of_tol_neg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (hfr : HasFullRankMember A_I) (htol : tol A_I b_I x_hat < 0)
    (hx : x_hat ≠ 0) (hb : representativeRhs b_I ≠ 0) :
    ive A_I b_I x_hat < 0 := by
  have hcond : 0 < minSpectralCond2 A_I := lt_of_lt_of_le zero_lt_one (one_le_minSpectralCond2 hfr)
  have hx_e_ne : (WithLp.toLp 2 x_hat : EuclideanSpace ℝ n) ≠ 0 :=
    fun h ↦ hx (congrArg WithLp.ofLp h)
  have hb_e_ne : (WithLp.toLp 2 (representativeRhs b_I) : EuclideanSpace ℝ m) ≠ 0 :=
    fun h ↦ hb (congrArg WithLp.ofLp h)
  have hx_pos : 0 < euclideanNorm x_hat := norm_pos_iff.mpr hx_e_ne
  have hb_pos : 0 < euclideanNorm (representativeRhs b_I) := norm_pos_iff.mpr hb_e_ne
  have hn_pos : 0 < Fintype.card n := by
    obtain ⟨j, _⟩ := Function.ne_iff.mp hx
    exact Fintype.card_pos_iff.mpr ⟨j⟩
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card n) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  rw [ive_def]
  have h1 : Real.sqrt (Fintype.card n) * tol A_I b_I x_hat < 0 :=
    mul_neg_of_pos_of_neg hsqrt_pos htol
  have h2 : Real.sqrt (Fintype.card n) * tol A_I b_I x_hat * minSpectralCond2 A_I < 0 :=
    mul_neg_of_neg_of_pos h1 hcond
  exact mul_neg_of_neg_of_pos h2 (div_pos hx_pos hb_pos)

/-- When $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) = 0$, the finite carrier `rve` vanishes. -/
theorem rve_eq_zero_of_tol_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (htol : tol A_I b_I x_hat = 0) :
    rve A_I b_I x_hat = 0 := by
  rw [rve_def, htol]
  ring

/-- When $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) \ge 0$, `rve` is nonnegative. -/
theorem rve_nonneg_of_tol_nonneg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (htol : 0 ≤ tol A_I b_I x_hat) :
    0 ≤ rve A_I b_I x_hat := by
  rw [rve_def]
  have hcond : 0 ≤ minSpectralCond2 A_I := minSpectralCond2_nonneg A_I
  have h1 : 0 ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ tol A_I b_I x_hat / euclideanNorm (representativeRhs b_I) :=
    div_nonneg htol (euclideanNorm_nonneg _)
  positivity

/-- When `A_I` contains a full-rank matrix, $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) < 0$,
$n \ge 1$, and $\hat{\mathbf{b}} \ne 0$, $\mathrm{RVE}$ is strictly negative. -/
theorem rve_neg_of_tol_neg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (hn : 0 < Fintype.card n) (hfr : HasFullRankMember A_I)
    (htol : tol A_I b_I x_hat < 0) (hb : representativeRhs b_I ≠ 0) :
    rve A_I b_I x_hat < 0 := by
  have hcond : 0 < minSpectralCond2 A_I := lt_of_lt_of_le zero_lt_one (one_le_minSpectralCond2 hfr)
  have hb_e_ne : (WithLp.toLp 2 (representativeRhs b_I) : EuclideanSpace ℝ m) ≠ 0 :=
    fun h ↦ hb (congrArg WithLp.ofLp h)
  have hb_pos : 0 < euclideanNorm (representativeRhs b_I) := norm_pos_iff.mpr hb_e_ne
  rw [rve_def]
  have h1 : 0 < (Fintype.card n : ℝ) * minSpectralCond2 A_I :=
    mul_pos (Nat.cast_pos.mpr hn) hcond
  have h2 : tol A_I b_I x_hat / euclideanNorm (representativeRhs b_I) < 0 :=
    div_neg_of_neg_of_pos htol hb_pos
  exact mul_neg_of_pos_of_neg h1 h2

/-- When `A_I` contains a full-rank matrix and $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) = 0$,
`iveExt` vanishes (`(0 : ℝ)` in `WithTop ℝ`). -/
theorem iveExt_eq_zero_of_tol_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (hfr : HasFullRankMember A_I) (htol : tol A_I b_I x_hat = 0) :
    iveExt A_I b_I x_hat = (0 : ℝ) := by
  rw [iveExt_eq_coe _ _ hfr, ive_eq_zero_of_tol_eq_zero htol]

/-- When $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) \ge 0$, `iveExt` is nonnegative in
`WithTop ℝ` (whether finite or $+\infty$). -/
theorem iveExt_nonneg_of_tol_nonneg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (htol : 0 ≤ tol A_I b_I x_hat) :
    (0 : WithTop ℝ) ≤ iveExt A_I b_I x_hat := by
  by_cases hfr : HasFullRankMember A_I
  · rw [iveExt_eq_coe _ _ hfr]
    exact WithTop.coe_le_coe.mpr (ive_nonneg_of_tol_nonneg htol)
  · have hall : ∀ A : Matrix m n ℝ, MatrixMem A_I A → sigmaMin A = 0 := by
      intro A hA
      by_contra hne
      exact hfr ⟨A, hA, lt_of_le_of_ne (sigmaMin_nonneg A) (Ne.symm hne)⟩
    rw [(iveExt_eq_top_iff A_I b_I x_hat).mpr hall]
    exact le_top

/-- When `A_I` contains a full-rank matrix, $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) < 0$,
$\hat{x} \ne 0$, and $\hat{\mathbf{b}} \ne 0$, `iveExt` is strictly negative. -/
theorem iveExt_neg_of_tol_neg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (hfr : HasFullRankMember A_I) (htol : tol A_I b_I x_hat < 0)
    (hx : x_hat ≠ 0) (hb : representativeRhs b_I ≠ 0) :
    iveExt A_I b_I x_hat < (0 : ℝ) := by
  rw [iveExt_eq_coe _ _ hfr]
  exact WithTop.coe_lt_coe.mpr (ive_neg_of_tol_neg hfr htol hx hb)

/-- When `A_I` contains a full-rank matrix and $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) = 0$,
`rveExt` vanishes (`(0 : ℝ)` in `WithTop ℝ`). -/
theorem rveExt_eq_zero_of_tol_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (hfr : HasFullRankMember A_I) (htol : tol A_I b_I x_hat = 0) :
    rveExt A_I b_I x_hat = (0 : ℝ) := by
  rw [rveExt_eq_coe _ _ hfr, rve_eq_zero_of_tol_eq_zero htol]

/-- When $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) \ge 0$, `rveExt` is nonnegative in
`WithTop ℝ` (whether finite or $+\infty$). -/
theorem rveExt_nonneg_of_tol_nonneg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (htol : 0 ≤ tol A_I b_I x_hat) :
    (0 : WithTop ℝ) ≤ rveExt A_I b_I x_hat := by
  by_cases hfr : HasFullRankMember A_I
  · rw [rveExt_eq_coe _ _ hfr]
    exact WithTop.coe_le_coe.mpr (rve_nonneg_of_tol_nonneg htol)
  · have hall : ∀ A : Matrix m n ℝ, MatrixMem A_I A → sigmaMin A = 0 := by
      intro A hA
      by_contra hne
      exact hfr ⟨A, hA, lt_of_le_of_ne (sigmaMin_nonneg A) (Ne.symm hne)⟩
    rw [(rveExt_eq_top_iff A_I b_I x_hat).mpr hall]
    exact le_top

/-- When `A_I` contains a full-rank matrix, $\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b}) < 0$,
$n \ge 1$, and $\hat{\mathbf{b}} \ne 0$, `rveExt` is strictly negative. -/
theorem rveExt_neg_of_tol_neg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (hn : 0 < Fintype.card n) (hfr : HasFullRankMember A_I)
    (htol : tol A_I b_I x_hat < 0) (hb : representativeRhs b_I ≠ 0) :
    rveExt A_I b_I x_hat < (0 : ℝ) := by
  rw [rveExt_eq_coe _ _ hfr]
  exact WithTop.coe_lt_coe.mpr (rve_neg_of_tol_neg hn hfr htol hb)

end NormEquivAndVariability

end

end Papers.arxiv_2003_05126
