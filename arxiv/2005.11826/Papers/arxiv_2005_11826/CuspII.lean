module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Xin Dong, "Boundary asymptotics of
   the relative Bergman kernel metric for curves", arXiv:2005.11826v3,
   https://arxiv.org/abs/2005.11826, DOI: https://doi.org/10.1007/s00526-022-02347-9. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperellipticPeriod.RiemannBilinear
public import Papers.arxiv_2005_11826.AsymptoticEngine
public import Papers.arxiv_2005_11826.Basic
public import Papers.arxiv_2005_11826.CuspIIPeriodA
public import Papers.arxiv_2005_11826.CuspIIPeriodB

/-!
# Cusp II Period-Matrix, Jacobian, and Bergman Kernel Asymptotics (Sections 7 & 8)

This module completes the Cusp II degeneration analysis (`y² = x(x - λ)(x - λ²) P(x)` as `λ → 0`)
for Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*
(`arXiv:2005.11826v3`), assembling the period asymptotics from `CuspIIPeriodA` and `CuspIIPeriodB`
with the block-matrix and bordered Siegel engine from `AsymptoticEngine`.

## Main declarations

- **Inverse $A$-period block asymptotics**: `cuspII_invPeriodA_zero_zero_sub_isBigO`,
  `cuspII_invPeriodA_zero_zero_isBigO`, `cuspII_invPeriodA_zero_succ_isBigO`,
  `cuspII_invPeriodA_succ_zero_isBigO`, `cuspII_invPeriodA_succ_succ_sub_isBigO`.
- **Normalized period matrix `Z_λ` asymptotics**: `cuspII_periodMatrix_zero_zero_isBigO`,
  `cuspII_periodMatrix_zero_zero_im_sub_isBigO`, `cuspII_periodMatrix_succ_zero_isBigO`,
  `cuspII_periodMatrix_zero_succ_isBigO`, `cuspII_periodMatrix_succ_succ_sub_isBigO`.
- **Determinant and Cusp II Jacobian branch (Theorem 1.5)**:
  `cuspII_det_im_periodMatrix_sub_isBigO`, `cuspII_log_inv_det_im_periodMatrix_isBigO`.
- **General-genus Cusp II Bergman kernel asymptotics (Theorem 1.3)**:
  - Genuine Bergman kernel (`Hyperelliptic.bergmanKernelZ`):
    `cuspII_log_bergmanKernelZ_isBigO`, `cuspII_bergmanKernelZ_tendsto`,
    `cuspII_neg_log_mul_log_bergmanKernelZ_tendsto_zero`.
  - Paper's unnormalized period-matrix kernel (`paperBergmanKernelZ`):
    `cuspII_paperBergmanKernelZ_tendsto`, `cuspII_log_paperBergmanKernelZ_asymp`.
- **Genus-two specializations (Theorem 7.1, Lemmas 7.2 & 7.3)**:
  `cuspII_genusTwo_periodA_zero_zero_norm_tendsto`,
  `cuspII_genusTwo_periodA_one_zero_norm_tendsto`,
  `cuspII_genusTwo_periodB_div_periodA_zero_zero_isBigO`,
  `cuspII_genusTwo_periodB_one_zero_norm_tendsto`,
  `cuspII_genusTwo_bergmanKernelZ_tendsto`,
  `cuspII_genusTwo_neg_log_mul_log_bergmanKernelZ_tendsto_zero`,
  `cuspII_genusTwo_paperBergmanKernelZ_tendsto`,
  `cuspII_genusTwo_log_paperBergmanKernelZ_asymp`,
  `cuspII_genusTwo_log_inv_det_im_periodMatrix_isBigO`.

## Source correspondence

Corresponds to Sections 7 & 8 (Theorems 1.3 & 7.1, Lemmas 7.2, 7.3, 8.1, 8.2) and the Cusp II
branch of Theorem 1.5 of `main.tex` (`arXiv:2005.11826v3`).

## Mathematical notes

- For the genuine Bergman kernel `Hyperelliptic.bergmanKernelZ`, the vanishing-cycle component of
  `A_λ⁻¹ *ᵥ m(z²)` decays at `O(‖λ‖^(1/2))`, so `log k_λ(z) - log k_0(z) = O(‖λ‖)` and
  `(-log ‖λ‖) * (log k_λ(z) - log k_0(z)) → 0`.
- For the paper's unnormalized period-matrix kernel `paperBergmanKernelZ`, the first coordinate of
  `m(z²)` is `1`, yielding the exact `(-log ‖λ‖)⁻¹` coefficient in Theorems 1.3 and 7.1.
- In Lemmas 7.3 and 8.2, the leading magnitude of `B_{i.succ, 0}(λ)` carries the Beta-function
  constant `2 * cuspIIBeta i.val` (`4` in genus two, where `cuspIIBeta 0 = 2`).
-/

@[expose] public section

open Complex Filter Matrix Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2005_11826

noncomputable section

/-! ### 1. Local asymptotic utilities -/

section PrivateHelpers

private lemma isBigO_fun_sum_local {α κ E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset κ) {f : κ → α → E} {g : α → ℝ} (h : ∀ k ∈ s, f k =O[l] g) :
    (fun x ↦ ∑ k ∈ s, f k x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma tendsto_norm_zero_nhdsWithin :
    Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds

private lemma tendsto_neg_log_norm_atTop_local :
    Tendsto (fun lam : ℂ ↦ -Real.log ‖lam‖) (𝓝[≠] (0 : ℂ)) atTop := by
  have h0 : Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_norm_zero_nhdsWithin
      (eventually_nhdsWithin_of_forall fun _ hlam ↦ norm_pos_iff.mpr hlam)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h0)

private lemma isBigO_rpow_le_rpow {p q : ℝ} (hpq : q ≤ p) :
    (fun lam : ℂ ↦ ‖lam‖ ^ p) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ q := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with lam hlam_ne hball
  rw [mem_ball_zero_iff] at hball
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hpos hball.le hpq

private lemma isBigO_norm_mul_neg_log {α : ℝ} (hα : 0 < α) :
    (fun lam : ℂ ↦ ‖lam‖ ^ α * (-Real.log ‖lam‖)) =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
  have h0 : Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ α * (-Real.log ‖lam‖)) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    ((isLittleO_rpow_inv_log hα).tendsto_div_nhds_zero).congr fun _ ↦ div_inv_eq_mul _ _
  exact h0.isBigO_one ℝ

private lemma sum_fin_split {g : ℕ} (hg : 1 ≤ g) {M : Type*} [AddCommMonoid M] (f : Fin g → M) :
    ∑ r : Fin g, f r = f ⟨0, hg⟩ + ∑ k : Fin (g - 1), f ⟨k.val + 1, by omega⟩ := by
  rw [← (finSplitEquiv hg).symm.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one]
  rfl

private lemma isBigO_im_of_complex {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x).im) =O[l] g := by
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans h
  rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_im_le_norm (f x)

private lemma isBigO_re_of_complex {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x).re) =O[l] g := by
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans h
  rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_re_le_norm (f x)

private lemma isBigO_pi_norm_of_coord {α ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {l : Filter α} {v : α → (ι → E)} {g : α → ℝ} (h : ∀ i : ι, (fun x ↦ v x i) =O[l] g) :
    (fun x ↦ ‖v x‖) =O[l] g := by
  classical
  have hsum : (fun x ↦ ∑ i : ι, ‖v x i‖) =O[l] g :=
    isBigO_fun_sum_local Finset.univ fun i _ ↦ (h i).norm_left
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans hsum
  rw [one_mul, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun i ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (v x j)) (Finset.mem_univ i)

private lemma isBigO_log_one_add_local {α : Type*} {l : Filter α} {r g : α → ℝ}
    (hr_lim : Tendsto r l (𝓝 0)) (hrO : r =O[l] g) :
    (fun x ↦ Real.log (1 + r x)) =O[l] g := by
  have hev : ∀ᶠ x in l, |r x| ≤ 1 / 2 :=
    (hr_lim.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hx ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  exact (Asymptotics.IsBigO.of_bound 2 (hev.mono fun _ hx ↦ by
    simpa [Real.norm_eq_abs] using abs_log_one_add_le hx)).trans hrO

private lemma cuspII_periodB_zero_zero_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (-(1 / 2 : ℝ)) * (-Real.log ‖lam‖) := by
  have hB := cuspII_periodB_zero_zero_mul_const_isBigO hg ha
  have hC_inv : (fun lam : ℂ ↦ (cuspIILeadingConst hg a lam)⁻¹) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ ‖lam‖ ^ (-(1 / 2 : ℝ)) := by
    set P0 := Real.sqrt ‖outerPoly a 0‖
    have hP0 : 0 < P0 := Real.sqrt_pos.mpr (norm_pos_iff.mpr (outerPoly_zero_ne_zero ha))
    refine Asymptotics.IsBigO.of_bound P0⁻¹ ?_
    filter_upwards [eventually_cuspII_ordered hg ha] with lam ⟨hlam0, hlam14, hlama, _⟩
    rw [norm_inv, norm_cuspIILeadingConst hg ha hlam0 (by linarith) (by linarith),
      Real.sqrt_mul hlam0.le, mul_inv,
      Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _), Real.rpow_neg hlam0.le,
      ← Real.sqrt_eq_rpow]
    exact le_of_eq (mul_comm _ _)
  have hmain : (fun lam : ℂ ↦
      Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ -Real.log ‖lam‖ := by
    have hlogO : (fun lam : ℂ ↦ (2 : ℂ) * (Real.log ‖lam‖ : ℂ)) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ -Real.log ‖lam‖ := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [tendsto_neg_log_norm_atTop_local.eventually_gt_atTop 0] with lam hpos
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hpos.le, abs_of_neg (by linarith : Real.log ‖lam‖ < 0)]
    have h1O : (fun _ : ℂ ↦ (1 : ℝ)) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ -Real.log ‖lam‖ := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [tendsto_neg_log_norm_atTop_local.eventually_ge_atTop 1] with lam hge
      rw [one_mul, norm_one, Real.norm_of_nonneg (by linarith)]; exact hge
    exact ((hB.trans h1O).add hlogO).congr'
      (Eventually.of_forall fun _ ↦ by push_cast; ring) EventuallyEq.rfl
  refine (hC_inv.mul hmain).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_cuspII_ordered hg ha] with lam ⟨hlam0, hlam14, hlama, _⟩
  have hCne := cuspIILeadingConst_ne_zero hg ha hlam0 (by linarith) (by linarith)
  field_simp [hCne]

end PrivateHelpers

/-! ### 2. Inverse $A$-period block asymptotics (`A_λ⁻¹`) -/

section InvPeriodA

private lemma cuspII_periodA_block_setup {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) :
    let a₁₁ : ℂ → ℂ := fun lam ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩
    let a₁₂ : ℂ → Fin (g - 1) → ℂ := fun lam j ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩
    let a₂₁ : ℂ → Fin (g - 1) → ℂ := fun lam i ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩
    let a₂₂ : ℂ → Matrix (Fin (g - 1)) (Fin (g - 1)) ℂ := fun lam ↦
      Matrix.of fun i j ↦
        Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
    Tendsto a₂₂ (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.periodA 1 (cuspNormRoots a))) ∧
    IsUnit (Hyperelliptic.periodA 1 (cuspNormRoots a)).det ∧
    (∀ᶠ lam in 𝓝[≠] (0 : ℂ), a₁₁ lam ≠ 0) ∧
    ((fun lam ↦ ‖a₁₁ lam‖⁻¹) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ ^ (1 / 2 : ℝ)) ∧
    ((fun lam ↦ ‖a₁₂ lam‖) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ)) ∧
    ((fun lam ↦ ‖a₂₁ lam‖) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ ^ (3 / 2 : ℝ)) ∧
    ((fun lam ↦ ‖a₁₁ lam‖⁻¹ * ‖a₁₂ lam‖ * ‖a₂₁ lam‖) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ ^ 2) ∧
    Tendsto (fun lam ↦ ‖a₁₁ lam‖⁻¹ * ‖a₁₂ lam‖ * ‖a₂₁ lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  intro a₁₁ a₁₂ a₂₁ a₂₂
  have ha₂₂ : Tendsto a₂₂ (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.periodA 1 (cuspNormRoots a))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simpa [a₂₂] using ((cuspII_periodA_succ_succ_isBigO hg ha i j).trans_tendsto
      tendsto_norm_zero_nhdsWithin).add_const (Hyperelliptic.periodA 1 (cuspNormRoots a) i j)
  have hA₀ : IsUnit (Hyperelliptic.periodA 1 (cuspNormRoots a)).det :=
    Hyperelliptic.isUnit_det_periodA one_ne_zero (isOrderedModuli_cuspNormRoots ha)
  have ha₁₁_ne := cuspII_periodA_zero_zero_eventually_ne_zero hg ha
  have ha₁₁_inv : (fun lam ↦ ‖a₁₁ lam‖⁻¹) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    simpa only [norm_inv] using (cuspII_periodA_zero_zero_inv_isBigO hg ha).norm_left
  have ha₁₂_O : (fun lam ↦ ‖a₁₂ lam‖) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    refine isBigO_pi_norm_of_coord fun j ↦ ?_
    have hlim : Tendsto (fun lam ↦ a₁₂ lam j) (𝓝[≠] (0 : ℂ)) (𝓝 (cuspIIA0Col a j)) := by
      simpa [a₁₂] using ((cuspII_periodA_zero_succ_isBigO hg ha j).trans_tendsto
        tendsto_norm_zero_nhdsWithin).add_const (cuspIIA0Col a j)
    exact hlim.isBigO_one ℝ
  have ha₂₁_O : (fun lam ↦ ‖a₂₁ lam‖) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ ^ (3 / 2 : ℝ) :=
    isBigO_pi_norm_of_coord fun i ↦ cuspII_periodA_succ_zero_isBigO_three_halves hg ha i
  have hsmall_O : (fun lam ↦ ‖a₁₁ lam‖⁻¹ * ‖a₁₂ lam‖ * ‖a₂₁ lam‖) =O[𝓝[≠] (0 : ℂ)]
      fun lam ↦ ‖lam‖ ^ 2 := by
    refine ((ha₁₁_inv.mul ha₁₂_O).mul ha₂₁_O).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
    have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
    rw [mul_one, ← Real.rpow_add hpos, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hsmall_lim : Tendsto (fun lam ↦ ‖a₁₁ lam‖⁻¹ * ‖a₁₂ lam‖ * ‖a₂₁ lam‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    hsmall_O.trans_tendsto (by simpa using tendsto_norm_zero_nhdsWithin.pow 2)
  exact ⟨ha₂₂, hA₀, ha₁₁_ne, ha₁₁_inv, ha₁₂_O, ha₂₁_O, hsmall_O, hsmall_lim⟩

private lemma inv_periodA_reindex_apply {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (lam : ℂ) (p q : Fin 1 ⊕ Fin (g - 1)) :
    (borderedMat
      (Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩)
      (fun j : Fin (g - 1) ↦
        Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)
      (fun i : Fin (g - 1) ↦
        Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      (Matrix.of fun i j : Fin (g - 1) ↦
        Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩))⁻¹
      p q =
    (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹
      ((finSplitEquiv (by omega : 1 ≤ g)).symm p)
      ((finSplitEquiv (by omega : 1 ≤ g)).symm q) := by
  rw [← borderedMat_eq_reindex (by omega : 1 ≤ g), inv_reindex_finSplitEquiv]
  rfl

/-- Top-left inverse $A$-period error bound:
`(A_λ⁻¹)_{0, 0} - (A_λ 0 0)⁻¹ = O(‖λ‖^(5/2))`. -/
theorem cuspII_invPeriodA_zero_zero_sub_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ -
        (Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (5 / 2 : ℝ) := by
  obtain ⟨ha₂₂, hA₀, ha₁₁_ne, ha₁₁_inv, _, _, hsmall_O, hsmall_lim⟩ :=
    cuspII_periodA_block_setup hg ha
  have h11 := isBigO_inv_borderedMat₁₁_sub ha₂₂ hA₀ ha₁₁_ne hsmall_lim
  have hrhs : (fun lam : ℂ ↦
      ‖Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩‖⁻¹ ^ 2 *
        ‖fun j : Fin (g - 1) ↦
          Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩‖ *
        ‖fun i : Fin (g - 1) ↦
          Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩‖)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (5 / 2 : ℝ) := by
    refine (ha₁₁_inv.mul hsmall_O).congr' (Eventually.of_forall fun _ ↦ by ring) ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
    have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
    rw [← Real.rpow_natCast ‖lam‖ 2, ← Real.rpow_add hpos]
    congr 1; norm_num
  refine (h11.trans hrhs).congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [inv_periodA_reindex_apply hg a lam (Sum.inl 0) (Sum.inl 0)]; rfl

/-- Top-left inverse $A$-period bound: `(A_λ⁻¹)_{0, 0} = O(‖λ‖^(1/2))`. -/
theorem cuspII_invPeriodA_zero_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have hsub := (cuspII_invPeriodA_zero_zero_sub_isBigO hg ha).trans
    (isBigO_rpow_le_rpow (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2))
  exact (hsub.add (cuspII_periodA_zero_zero_inv_isBigO hg ha)).congr'
    (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

/-- Top-right inverse $A$-period block bound: `(A_λ⁻¹)_{0, j.succ} = O(‖λ‖^(1/2))`. -/
theorem cuspII_invPeriodA_zero_succ_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (j : Fin (g - 1)) :
    (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  let A : ℂ → Matrix (Fin g) (Fin g) ℂ := fun lam ↦ Hyperelliptic.periodA 1 (cuspIIRoots a lam)
  obtain ⟨ha₂₂, hA₀, ha₁₁_ne, ha₁₁_inv, ha₁₂_O, _, hsmall_O, hsmall_lim⟩ :=
    cuspII_periodA_block_setup hg ha
  have h12 := isBigO_inv_borderedMat₁₂_sub ha₂₂ hA₀ ha₁₁_ne hsmall_lim j
  have hrem : (fun lam : ℂ ↦
      ‖A lam ⟨0, by omega⟩ ⟨0, by omega⟩‖⁻¹ ^ 2 *
        ‖fun k : Fin (g - 1) ↦ A lam ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩‖ ^ 2 *
        ‖fun i : Fin (g - 1) ↦ A lam ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩‖)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    have hmul := (ha₁₁_inv.mul ha₁₂_O).mul hsmall_O
    have hpow : (fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) * 1 * ‖lam‖ ^ 2) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
      refine (isBigO_rpow_le_rpow (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
      have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
      rw [mul_one, ← Real.rpow_natCast ‖lam‖ 2, ← Real.rpow_add hpos]; congr 1; norm_num
    exact (hmul.trans hpow).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hmain : (fun lam : ℂ ↦
      (A lam ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹ *
        ((fun k : Fin (g - 1) ↦ A lam ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩) ᵥ*
          (Matrix.of fun r s : Fin (g - 1) ↦
            A lam ⟨r.val + 1, by omega⟩ ⟨s.val + 1, by omega⟩)⁻¹) j)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    have hinv_lim := tendsto_inv_of_tendsto ha₂₂ hA₀
    have hvec_O : (fun lam : ℂ ↦
        ((fun k : Fin (g - 1) ↦ A lam ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩) ᵥ*
          (Matrix.of fun r s : Fin (g - 1) ↦
            A lam ⟨r.val + 1, by omega⟩ ⟨s.val + 1, by omega⟩)⁻¹) j)
        =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
      change (fun lam : ℂ ↦ ∑ k : Fin (g - 1),
        A lam ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ *
          (Matrix.of fun r s : Fin (g - 1) ↦
            A lam ⟨r.val + 1, by omega⟩ ⟨s.val + 1, by omega⟩)⁻¹ k j)
        =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ)
      refine isBigO_fun_sum_local Finset.univ fun k _ ↦ ?_
      have hk_lim : Tendsto (fun lam : ℂ ↦ A lam ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩)
          (𝓝[≠] (0 : ℂ)) (𝓝 (cuspIIA0Col a k)) := by
        simpa only [A, sub_add_cancel, zero_add] using
          ((cuspII_periodA_zero_succ_isBigO hg ha k).trans_tendsto
            tendsto_norm_zero_nhdsWithin).add_const (cuspIIA0Col a k)
      have hinv_kj := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv_lim k) j).isBigO_one ℝ
      simpa only [A, mul_one] using (hk_lim.isBigO_one ℝ).mul hinv_kj
    simpa only [A, mul_one] using (cuspII_periodA_zero_zero_inv_isBigO hg ha).mul hvec_O
  refine ((h12.trans hrem).sub hmain).congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
  dsimp only [A]
  rw [inv_periodA_reindex_apply hg a lam (Sum.inl 0) (Sum.inr j)]
  exact add_sub_cancel_right _ _

/-- Lower-left inverse $A$-period block bound: `(A_λ⁻¹)_{i.succ, 0} = O(‖λ‖²)`. -/
theorem cuspII_invPeriodA_succ_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i : Fin (g - 1)) :
    (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ 2 := by
  let A : ℂ → Matrix (Fin g) (Fin g) ℂ := fun lam ↦ Hyperelliptic.periodA 1 (cuspIIRoots a lam)
  obtain ⟨ha₂₂, hA₀, ha₁₁_ne, ha₁₁_inv, _, ha₂₁_O, hsmall_O, hsmall_lim⟩ :=
    cuspII_periodA_block_setup hg ha
  have h21 := isBigO_inv_borderedMat₂₁_sub ha₂₂ hA₀ ha₁₁_ne hsmall_lim i
  have hrem : (fun lam : ℂ ↦
      ‖A lam ⟨0, by omega⟩ ⟨0, by omega⟩‖⁻¹ ^ 2 *
        ‖fun k : Fin (g - 1) ↦ A lam ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩‖ *
        ‖fun r : Fin (g - 1) ↦ A lam ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩‖ ^ 2)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ 2 := by
    have hmul := (ha₁₁_inv.mul ha₂₁_O).mul hsmall_O
    have hpow : (fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) * ‖lam‖ ^ (3 / 2 : ℝ) * ‖lam‖ ^ 2)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ 2 := by
      refine (isBigO_rpow_le_rpow (by norm_num : (2 : ℝ) ≤ 4)).congr' ?_
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.rpow_two])
      filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
      have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
      rw [← Real.rpow_add hpos, ← Real.rpow_natCast ‖lam‖ 2, ← Real.rpow_add hpos]
      congr 1; norm_num
    exact (hmul.trans hpow).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hmain : (fun lam : ℂ ↦
      (A lam ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹ *
        ((Matrix.of fun r s : Fin (g - 1) ↦
            A lam ⟨r.val + 1, by omega⟩ ⟨s.val + 1, by omega⟩)⁻¹ *ᵥ
          fun r : Fin (g - 1) ↦ A lam ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩) i)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ 2 := by
    have hinv_lim := tendsto_inv_of_tendsto ha₂₂ hA₀
    have hvec_O : (fun lam : ℂ ↦
        ((Matrix.of fun r s : Fin (g - 1) ↦
            A lam ⟨r.val + 1, by omega⟩ ⟨s.val + 1, by omega⟩)⁻¹ *ᵥ
          fun r : Fin (g - 1) ↦ A lam ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩) i)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (3 / 2 : ℝ) := by
      change (fun lam : ℂ ↦ ∑ k : Fin (g - 1),
        (Matrix.of fun r s : Fin (g - 1) ↦
          A lam ⟨r.val + 1, by omega⟩ ⟨s.val + 1, by omega⟩)⁻¹ i k *
          A lam ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (3 / 2 : ℝ)
      refine isBigO_fun_sum_local Finset.univ fun k _ ↦ ?_
      have hinv_ik := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv_lim i) k).isBigO_one ℝ
      simpa only [A, one_mul] using
        hinv_ik.mul (cuspII_periodA_succ_zero_isBigO_three_halves hg ha k)
    refine ((cuspII_periodA_zero_zero_inv_isBigO hg ha).mul hvec_O).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
    have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
    rw [← Real.rpow_add hpos, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  refine ((h21.trans hrem).sub hmain).congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
  dsimp only [A]
  rw [inv_periodA_reindex_apply hg a lam (Sum.inr i) (Sum.inl 0)]
  exact add_sub_cancel_right _ _

/-- Lower-right inverse $A$-period block convergence:
`(A_λ⁻¹)_{i.succ, j.succ} - (A_0⁻¹)_{i, j} = O(‖λ‖)`. -/
theorem cuspII_invPeriodA_succ_succ_sub_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i j : Fin (g - 1)) :
    (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ -
        (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i j)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  obtain ⟨ha₂₂, hA₀, ha₁₁_ne, _, _, _, hsmall_O, hsmall_lim⟩ :=
    cuspII_periodA_block_setup hg ha
  have h22 := (isBigO_inv_borderedMat₂₂_sub ha₂₂ hA₀ ha₁₁_ne hsmall_lim i j).trans hsmall_O
  have hsq_le : (fun lam : ℂ ↦ ‖lam‖ ^ 2) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    simpa [Real.rpow_one, Real.rpow_two] using
      isBigO_rpow_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
  have hinv_sub := isBigO_inv_sub_of_entrywise ha₂₂ hA₀
    (fun r s ↦ cuspII_periodA_succ_succ_isBigO hg ha r s) i j
  refine ((h22.trans hsq_le).add hinv_sub).congr' (Eventually.of_forall fun lam ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  rw [inv_periodA_reindex_apply hg a lam (Sum.inr i) (Sum.inr j)]
  simp only [finSplitEquiv_symm_inr]; ring

end InvPeriodA

/-! ### 3. Normalized period matrix `Z_λ` entrywise asymptotics -/

section NormalizedPeriodMatrix

/-- Leading logarithmic asymptotic of `Z_λ 0 0`:
`Z_λ 0 0 - (-I / π) * log ‖λ‖ = O(1)` as `λ → 0` (`λ ≠ 0`). -/
theorem cuspII_periodMatrix_zero_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ -
        (-(Complex.I / (Real.pi : ℂ)) * (Real.log ‖lam‖ : ℂ)))
      =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
  have hB00 := cuspII_periodB_zero_zero_isBigO hg ha
  have hterm1 : (fun lam : ℂ ↦
      ((Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ -
        (Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹) *
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
    have hmul := (cuspII_invPeriodA_zero_zero_sub_isBigO hg ha).mul hB00
    refine hmul.trans ((isBigO_norm_mul_neg_log (by norm_num : (0 : ℝ) < 2)).congr' ?_
      EventuallyEq.rfl)
    filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
    have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
    rw [← mul_assoc, ← Real.rpow_add hpos]; congr 2; norm_num
  have hterm2 : (fun lam : ℂ ↦
      ∑ k : Fin (g - 1),
        (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ *
          Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
    refine isBigO_fun_sum_local Finset.univ fun k _ ↦ ?_
    have hmul := (cuspII_invPeriodA_zero_succ_isBigO hg ha k).mul
      (cuspII_periodB_succ_zero_isBigO_half hg ha k)
    refine hmul.trans ?_
    have h1 : (fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) * ‖lam‖ ^ (1 / 2 : ℝ)) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ (0 : ℝ) := by
      refine (isBigO_rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
      have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
      rw [← Real.rpow_add hpos]; congr 1; norm_num
    simpa [Real.rpow_zero] using h1
  refine ((hterm1.add (cuspII_periodB_div_periodA_zero_zero_isBigO hg ha)).add hterm2).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [cuspII_periodA_zero_zero_eventually_ne_zero hg ha] with lam hA00
  rw [Hyperelliptic.normalizedPeriodMatrix_def, Matrix.mul_apply,
    sum_fin_split (by omega : 1 ≤ g)]
  rw [div_eq_inv_mul]; ring

/-- Imaginary-part blowup of `Z_λ 0 0`:
`(Z_λ 0 0).im - (-Real.log ‖λ‖) / π = O(1)`. -/
theorem cuspII_periodMatrix_zero_zero_im_sub_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩).im -
        (-Real.log ‖lam‖) / Real.pi)
      =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
  refine (isBigO_im_of_complex (cuspII_periodMatrix_zero_zero_isBigO hg ha)).congr'
    (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
  simp only [Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero]
  have him : (Complex.I / (Real.pi : ℂ)).im = Real.pi⁻¹ := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [him]; ring

/-- Sub-diagonal column bound: `Z_λ i.succ 0 = O(‖λ‖^(1/2))`. -/
theorem cuspII_periodMatrix_succ_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i : Fin (g - 1)) :
    (fun lam : ℂ ↦
      Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
        ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have hterm1 : (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    have hmul := (cuspII_invPeriodA_succ_zero_isBigO hg ha i).mul
      (cuspII_periodB_zero_zero_isBigO hg ha)
    have haux := (Asymptotics.isBigO_refl (fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ)) (𝓝[≠] 0)).mul
      (isBigO_norm_mul_neg_log one_pos)
    refine hmul.trans (haux.congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _))
    filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
    have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_natCast ‖lam‖ 2, ← Real.rpow_add hpos,
      ← Real.rpow_add hpos]
    congr 2; norm_num
  have hterm2 : (fun lam : ℂ ↦
      ∑ k : Fin (g - 1),
        (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹
          ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ *
          Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    refine isBigO_fun_sum_local Finset.univ fun k _ ↦ ?_
    have hA_lim : Tendsto (fun lam : ℂ ↦
        (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹
          ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩)
        (𝓝[≠] (0 : ℂ)) (𝓝 ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k)) := by
      simpa using ((cuspII_invPeriodA_succ_succ_sub_isBigO hg ha i k).trans_tendsto
        tendsto_norm_zero_nhdsWithin).add_const
        ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k)
    simpa using (hA_lim.isBigO_one ℝ).mul (cuspII_periodB_succ_zero_isBigO_half hg ha k)
  refine (hterm1.add hterm2).congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Hyperelliptic.normalizedPeriodMatrix_def, Matrix.mul_apply,
    sum_fin_split (by omega : 1 ≤ g)]

/-- First-row off-diagonal bound: `Z_λ 0 j.succ = O(‖λ‖^(1/2))` (by Riemann symmetry of `Z_λ`). -/
theorem cuspII_periodMatrix_zero_succ_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (j : Fin (g - 1)) :
    (fun lam : ℂ ↦
      Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
        ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  refine (cuspII_periodMatrix_succ_zero_isBigO hg ha j).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_cuspII_ordered hg ha] with lam ⟨_, _, _, hord⟩
  have hsym := Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero hord
  exact (congrFun (congrFun hsym.eq ⟨j.val + 1, by omega⟩) ⟨0, by omega⟩).symm

/-- Lower-right block convergence: `Z_λ i.succ m.succ - Z_0 i m = O(‖λ‖)`. -/
theorem cuspII_periodMatrix_succ_succ_sub_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i m : Fin (g - 1)) :
    (fun lam : ℂ ↦
      Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
          ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a) i m)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  have hsq_le : (fun lam : ℂ ↦ ‖lam‖ ^ 2) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    simpa [Real.rpow_one, Real.rpow_two] using
      isBigO_rpow_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
  have hB0m_lim : Tendsto (fun lam : ℂ ↦
      Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩)
      (𝓝[≠] (0 : ℂ)) (𝓝 (cuspIIB0Col a m)) := by
    simpa using ((cuspII_periodB_zero_succ_isBigO hg ha m).trans_tendsto
      tendsto_norm_zero_nhdsWithin).add_const (cuspIIB0Col a m)
  have hterm1 : (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    simpa using ((cuspII_invPeriodA_succ_zero_isBigO hg ha i).trans hsq_le).mul
      (hB0m_lim.isBigO_one ℝ)
  have hterm2 : (fun lam : ℂ ↦
      ∑ k : Fin (g - 1),
        ((Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹
            ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ *
          Hyperelliptic.periodB 1 (cuspIIRoots a lam)
            ⟨k.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k *
          Hyperelliptic.periodB 1 (cuspNormRoots a) k m))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    refine isBigO_fun_sum_local Finset.univ fun k _ ↦ ?_
    have hBkm_lim : Tendsto (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (cuspIIRoots a lam)
          ⟨k.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩)
        (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.periodB 1 (cuspNormRoots a) k m)) := by
      simpa using ((cuspII_periodB_succ_succ_isBigO hg ha k m).trans_tendsto
        tendsto_norm_zero_nhdsWithin).add_const
        (Hyperelliptic.periodB 1 (cuspNormRoots a) k m)
    have hp1 : (fun lam : ℂ ↦
        ((Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹
            ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ -
          (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k) *
          Hyperelliptic.periodB 1 (cuspIIRoots a lam)
            ⟨k.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
      simpa using (cuspII_invPeriodA_succ_succ_sub_isBigO hg ha i k).mul (hBkm_lim.isBigO_one ℝ)
    have hp2 : (fun lam : ℂ ↦
        (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k *
          (Hyperelliptic.periodB 1 (cuspIIRoots a lam)
              ⟨k.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
            Hyperelliptic.periodB 1 (cuspNormRoots a) k m))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ :=
      (cuspII_periodB_succ_succ_isBigO hg ha k m).const_mul_left _
    exact (hp1.add hp2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  refine (hterm1.add hterm2).congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Hyperelliptic.normalizedPeriodMatrix_def, Hyperelliptic.normalizedPeriodMatrix_def,
    Matrix.mul_apply, Matrix.mul_apply, sum_fin_split (by omega : 1 ≤ g),
    Finset.sum_sub_distrib]; ring

end NormalizedPeriodMatrix

/-! ### 4. Determinant and Cusp II Jacobian branch (Theorem 1.5) -/

section JacobianDeterminant

private lemma cuspII_im_periodMatrix_bordered_setup {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    let L : ℂ → ℝ := fun lam ↦
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩).im
    let u : ℂ → Fin (g - 1) → ℝ := fun lam j ↦
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
        ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩).im
    let V : ℂ → Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ := fun lam ↦
      Matrix.of fun i j ↦
        (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
          ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩).im
    let V₀ : Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ :=
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im
    V₀.PosDef ∧
    (∀ᶠ lam in 𝓝[≠] (0 : ℂ), (V lam).IsSymm) ∧
    (∀ᶠ lam in 𝓝[≠] (0 : ℂ),
      ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)).map Complex.im).reindex
        (finSplitEquiv (by omega : 1 ≤ g)) (finSplitEquiv (by omega : 1 ≤ g)) =
        Matrix.borderedSymm (L lam) (u lam) (V lam)) ∧
    (∀ i j : Fin (g - 1), (fun lam ↦ V lam i j - V₀ i j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖) ∧
    Tendsto V (𝓝[≠] (0 : ℂ)) (𝓝 V₀) ∧
    (∀ j : Fin (g - 1), (fun lam ↦ u lam j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ ^ (1 / 2 : ℝ)) ∧
    Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 0) ∧
    ((fun lam ↦ L lam - (-Real.log ‖lam‖) / Real.pi) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ)) := by
  intro L u V V₀
  have hV₀ : V₀.PosDef :=
    Hyperelliptic.posDef_im_normalizedPeriodMatrix one_ne_zero (isOrderedModuli_cuspNormRoots ha)
  have hsymm_all : ∀ᶠ lam in 𝓝[≠] (0 : ℂ),
      ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)).map Complex.im).IsSymm := by
    filter_upwards [eventually_cuspII_ordered hg ha] with lam ⟨_, _, _, hord⟩
    exact (Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero hord).map Complex.im
  have hV_symm : ∀ᶠ lam in 𝓝[≠] (0 : ℂ), (V lam).IsSymm := by
    filter_upwards [hsymm_all] with lam hsym
    ext i j; exact congrFun (congrFun hsym.eq ⟨i.val + 1, by omega⟩) ⟨j.val + 1, by omega⟩
  have hreidx : ∀ᶠ lam in 𝓝[≠] (0 : ℂ),
      ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)).map Complex.im).reindex
        (finSplitEquiv (by omega : 1 ≤ g)) (finSplitEquiv (by omega : 1 ≤ g)) =
        Matrix.borderedSymm (L lam) (u lam) (V lam) := by
    filter_upwards [hsymm_all] with lam hsym
    exact borderedSymm_eq_reindex (by omega : 1 ≤ g) hsym
  have hVO : ∀ i j : Fin (g - 1), (fun lam ↦ V lam i j - V₀ i j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
    fun i j ↦ by
      simpa only [V, V₀, Matrix.of_apply, Matrix.map_apply, Complex.sub_im] using
        isBigO_im_of_complex (cuspII_periodMatrix_succ_succ_sub_isBigO hg ha i j)
  have hV_lim : Tendsto V (𝓝[≠] (0 : ℂ)) (𝓝 V₀) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa using ((hVO i j).trans_tendsto tendsto_norm_zero_nhdsWithin).add_const (V₀ i j)
  have huO : ∀ j : Fin (g - 1),
      (fun lam ↦ u lam j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
    fun j ↦ isBigO_im_of_complex (cuspII_periodMatrix_zero_succ_isBigO hg ha j)
  have hu_lim : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j ↦ (huO j).trans_tendsto (by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp
          tendsto_norm_zero_nhdsWithin)
  exact ⟨hV₀, hV_symm, hreidx, hVO, hV_lim, huO, hu_lim,
    cuspII_periodMatrix_zero_zero_im_sub_isBigO hg ha⟩

/-- Determinant asymptotic for `Im Z_λ` under Cusp II degeneration:
`det (Im Z_λ) - (-Real.log ‖λ‖ / π) * det (Im Z_0) = O(1)`. -/
theorem cuspII_det_im_periodMatrix_sub_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)).map Complex.im).det -
        ((-Real.log ‖lam‖) / Real.pi) *
          ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im).det)
      =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
  obtain ⟨hV₀, _, hreidx, hVO, hV_lim, _, hu_lim, hL⟩ :=
    cuspII_im_periodMatrix_bordered_setup hg ha
  have hL_top : Tendsto (fun lam : ℂ ↦
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩).im)
      (𝓝[≠] (0 : ℂ)) atTop := by
    obtain ⟨C, hC⟩ := hL.bound
    refine tendsto_atTop_mono' _ (hC.mono fun _ hlam ↦ ?_)
      ((tendsto_neg_log_norm_atTop_local.atTop_div_const Real.pi_pos).atTop_add
        (tendsto_const_nhds (x := -C)))
    simp only [Real.norm_eq_abs, norm_one, mul_one] at hlam; linarith [(abs_le.mp hlam).1]
  have hVO_L : ∀ i j : Fin (g - 1),
      (fun lam : ℂ ↦
        (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
            ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩).im -
          ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im) i j)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦
        ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
          ⟨0, by omega⟩ ⟨0, by omega⟩).im)⁻¹ := by
    intro i j
    have h1 : (fun lam : ℂ ↦ ‖lam‖) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
      simpa only [Real.rpow_one] using (isLittleO_rpow_inv_log one_pos).isBigO
    have h2 : (fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
          ⟨0, by omega⟩ ⟨0, by omega⟩).im)⁻¹ := by
      obtain ⟨C, hC⟩ := hL.bound
      refine Asymptotics.IsBigO.of_bound (2 / Real.pi) ?_
      filter_upwards [hC,
        tendsto_neg_log_norm_atTop_local.eventually_gt_atTop (max 1 (Real.pi * C)),
        hL_top.eventually_gt_atTop 0] with lam hlam hbig hLpos
      have hpos : 0 < -Real.log ‖lam‖ := by linarith [le_max_left 1 (Real.pi * C)]
      have hC_lt : C < (-Real.log ‖lam‖) / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]; linarith [lt_of_le_of_lt (le_max_right _ _) hbig]
      simp only [Real.norm_eq_abs, norm_one, mul_one] at hlam
      have hLle : (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
          ⟨0, by omega⟩ ⟨0, by omega⟩).im ≤ 2 * ((-Real.log ‖lam‖) / Real.pi) := by
        linarith [(abs_le.mp hlam).2]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le),
        show (-Real.log ‖lam‖)⁻¹ = (2 / Real.pi) * (2 * ((-Real.log ‖lam‖) / Real.pi))⁻¹ by
          field_simp [Real.pi_pos.ne', hpos.ne']]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hLpos hLle) (by positivity)
    exact ((hVO i j).trans h1).trans h2
  have hdet := isBigO_det_borderedSymm_sub_of_log_blowup hV₀ hV_lim hVO_L hu_lim hL_top
  refine (hdet.add (hL.const_mul_left
    ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im).det)).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [hreidx] with lam hlam
  rw [← det_reindex_finSplitEquiv (by omega : 1 ≤ g), hlam]; ring

/-- **Theorem 1.5 (Cusp II branch)**:
`log (det (Im Z_λ))⁻¹ = -log (-log ‖λ‖) + log (π / det (Im Z_0)) + O((log ‖λ‖)⁻¹)`. -/
theorem cuspII_log_inv_det_im_periodMatrix_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      Real.log (((Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)).map
          Complex.im).det)⁻¹ -
        (-Real.log (-Real.log ‖lam‖) +
          Real.log (Real.pi /
            ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im).det)))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹ := by
  obtain ⟨hV₀, _, hreidx, hVO, hV_lim, _, hu_lim, hL⟩ :=
    cuspII_im_periodMatrix_bordered_setup hg ha
  have hVO_log : ∀ i j : Fin (g - 1),
      (fun lam : ℂ ↦
        (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
            ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩).im -
          ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im) i j)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := fun i j ↦
    (hVO i j).trans (by simpa [Real.rpow_one] using (isLittleO_rpow_inv_log one_pos).isBigO)
  have hlog := isBigO_log_inv_det_borderedSymm_log_blowup hV₀ hV_lim hVO_log hu_lim hL
  refine hlog.congr' ?_ EventuallyEq.rfl
  filter_upwards [hreidx] with lam hlam
  rw [← det_reindex_finSplitEquiv (by omega : 1 ≤ g), hlam]

end JacobianDeterminant

/-! ### 5. Main Cusp II Bergman kernel asymptotics (Theorem 1.3) -/

section MainTheoremCuspII

private lemma cuspII_evalPoly_ratio_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
      Real.log ‖Hyperelliptic.evalPoly 1 (cuspIIRoots a lam) (z ^ 2)‖ -
        Real.log (‖z‖ ^ 4 * ‖Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2)‖))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have h0_ne : Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) ≠ 0 := by
    rw [evalPoly_cuspNormRoots]
    exact mul_ne_zero hz2_ne ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)
  let r : ℂ → ℝ := fun lam ↦ ‖(1 - lam / z ^ 2) * (1 - lam ^ 2 / z ^ 2)‖ - 1
  have hrO : r =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    have hpowO : ∀ n : ℕ, 1 ≤ n → (fun lam : ℂ ↦ lam ^ n) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
      intro n hn; refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with lam hball
      rw [mem_ball_zero_iff] at hball
      rw [one_mul, norm_pow, Real.norm_of_nonneg (norm_nonneg lam)]
      exact pow_le_of_le_one (norm_nonneg lam) hball.le (by omega)
    have hdiff : (fun lam : ℂ ↦ (1 - lam / z ^ 2) * (1 - lam ^ 2 / z ^ 2) - 1) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ := by
      have h1 := (hpowO 1 le_rfl).const_mul_left (-(z ^ 2)⁻¹)
      have h2 := (hpowO 2 (by omega)).const_mul_left (-(z ^ 2)⁻¹)
      have h3 := (hpowO 3 (by omega)).const_mul_left ((z ^ 2)⁻¹ * (z ^ 2)⁻¹)
      exact ((h1.add h2).add h3).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
        EventuallyEq.rfl
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ ?_)).trans hdiff
    rw [one_mul, Real.norm_eq_abs]
    have hle := abs_norm_sub_norm_le ((1 - lam / z ^ 2) * (1 - lam ^ 2 / z ^ 2)) 1
    rw [norm_one] at hle; exact hle
  have hr_lim : Tendsto r (𝓝[≠] (0 : ℂ)) (𝓝 0) := hrO.trans_tendsto tendsto_norm_zero_nhdsWithin
  refine (isBigO_log_one_add_local hr_lim hrO).congr' ?_ EventuallyEq.rfl
  filter_upwards [hr_lim.eventually (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2))] with lam hlam
  have h1r : 0 < 1 + r lam := by linarith [hlam.1]
  have hfac : ‖Hyperelliptic.evalPoly 1 (cuspIIRoots a lam) (z ^ 2)‖ =
      (‖z‖ ^ 4 * ‖Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2)‖) * (1 + r lam) := by
    have heq : Hyperelliptic.evalPoly 1 (cuspIIRoots a lam) (z ^ 2) =
        z ^ 4 * Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) *
          ((1 - lam / z ^ 2) * (1 - lam ^ 2 / z ^ 2)) := by
      rw [evalPoly_cuspIIRoots (by omega), evalPoly_cuspNormRoots]; field_simp [hz2_ne]
    rw [heq, norm_mul, norm_mul, norm_pow]; dsimp only [r]; ring
  have hbase_pos : 0 < ‖z‖ ^ 4 * ‖Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2)‖ :=
    mul_pos (pow_pos (norm_pos_iff.mpr hz) 4) (norm_pos_iff.mpr h0_ne)
  rw [hfac, Real.log_mul hbase_pos.ne' h1r.ne']; ring

private lemma cuspII_evalPoly_eventually_ne_zero {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), Hyperelliptic.evalPoly 1 (cuspIIRoots a lam) (z ^ 2) ≠ 0 := by
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hP_ne : outerPoly a (z ^ 2) ≠ 0 := (outerPoly_ne_zero_iff a (z ^ 2)).mpr hza
  filter_upwards [eventually_cuspII_ordered hg ha,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (pow_pos (norm_pos_iff.mpr hz) 2))] with
      lam ⟨_, hlam14, _, _⟩ hball
  rw [mem_ball_zero_iff] at hball; rw [evalPoly_cuspIIRoots (by omega)]
  have h1 : z ^ 2 - lam ≠ 0 := fun h0 ↦ by
    have := congrArg norm (sub_eq_zero.mp h0); rw [norm_pow] at this; linarith
  have h2 : z ^ 2 - lam ^ 2 ≠ 0 := fun h0 ↦ by
    have := congrArg norm (sub_eq_zero.mp h0); rw [norm_pow, norm_pow] at this
    nlinarith [norm_nonneg lam]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz2_ne h1) h2) hP_ne

private lemma bergmanKernelZ_pos_of_ordered {g : ℕ} (hg : 1 ≤ g) {r : Fin (2 * g + 1) → ℂ}
    (hr : Hyperelliptic.IsOrderedModuli r) {z : ℂ} (hz : z ≠ 0)
    (hf : Hyperelliptic.evalPoly 1 r (z ^ 2) ≠ 0) :
    0 < Hyperelliptic.bergmanKernelZ 1 r z := by
  rw [Hyperelliptic.bergmanKernelZ_eq_siegelQuadForm one_ne_zero hr z]
  have hA_unit := Hyperelliptic.isUnit_det_periodA one_ne_zero hr
  have hv_ne : (Hyperelliptic.periodA 1 r)⁻¹ *ᵥ Hyperelliptic.monomialVec g (z ^ 2) ≠ 0 :=
    fun h0 ↦ by
      have hm := congrArg (Hyperelliptic.periodA 1 r *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hm
      exact Hyperelliptic.monomialVec_ne_zero hg (z ^ 2) hm
  exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hz)))
    (Matrix.siegelQuadForm_pos
      (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hr) hv_ne))
    (norm_pos_iff.mpr hf)

/-- **Repaired Theorem 1.3(ii) for the genuine Bergman kernel**:
`log k_λ(z) - log k_0(z) = O(‖λ‖)`. Because the vanishing-cycle component of `A_λ⁻¹ *ᵥ m(z²)`
decays at `O(‖λ‖^(1/2))`, the `(-Real.log ‖λ‖)⁻¹` mode is suppressed to `O(‖λ‖ / (-log ‖λ‖))`. -/
theorem cuspII_log_bergmanKernelZ_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) {z : ℂ} (hz : z ≠ 0)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
      Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z) -
        Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have h0_ne : Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) ≠ 0 := by
    rw [evalPoly_cuspNormRoots]
    exact mul_ne_zero (pow_ne_zero 2 hz) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)
  obtain ⟨hV₀, hV_symm, hreidx, hVO, hV_lim, huO, hu_lim, hL⟩ :=
    cuspII_im_periodMatrix_bordered_setup hg ha
  let L : ℂ → ℝ := fun lam ↦
    (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩).im
  let u : ℂ → Fin (g - 1) → ℝ := fun lam j ↦
    (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
      ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩).im
  let V : ℂ → Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ := fun lam ↦
    Matrix.of fun i j ↦
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)
        ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩).im
  let V₀ : Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ :=
    (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im
  let w₀ : ℂ → ℂ := fun lam ↦
    ((Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ *ᵥ
      Hyperelliptic.monomialVec g (z ^ 2)) ⟨0, by omega⟩
  let w : ℂ → Fin (g - 1) → ℂ := fun lam i ↦
    ((Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ *ᵥ
      Hyperelliptic.monomialVec g (z ^ 2)) ⟨i.val + 1, by omega⟩
  let w_lim : Fin (g - 1) → ℂ :=
    (z ^ 2) • ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
      Hyperelliptic.monomialVec (g - 1) (z ^ 2))
  have hw₀_O : w₀ =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    have hsplit : ∀ lam, w₀ lam =
        (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ +
        ∑ k : Fin (g - 1),
          (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ *
            (z ^ 2) ^ (k.val + 1) := fun lam ↦ by
      dsimp only [w₀]; rw [Matrix.mulVec, dotProduct, sum_fin_split (by omega : 1 ≤ g)]
      simp only [Hyperelliptic.monomialVec_apply, pow_zero, mul_one]
    rw [show w₀ = fun lam ↦ _ from funext hsplit]
    refine (cuspII_invPeriodA_zero_zero_isBigO hg ha).add
      (isBigO_fun_sum_local Finset.univ fun k _ ↦ ?_)
    exact ((cuspII_invPeriodA_zero_succ_isBigO hg ha k).const_mul_left
      ((z ^ 2) ^ (k.val + 1))).congr' (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl
  have hw_sub_O : ∀ i : Fin (g - 1),
      (fun lam : ℂ ↦ w lam i - w_lim i) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    intro i
    have hsq_le : (fun lam : ℂ ↦ ‖lam‖ ^ 2) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
      simpa [Real.rpow_one, Real.rpow_two] using isBigO_rpow_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
    have hsplit : ∀ lam, w lam i - w_lim i =
        (Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ +
        ∑ k : Fin (g - 1),
          ((Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹
              ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ -
            (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k) * (z ^ 2) ^ (k.val + 1) :=
      fun lam ↦ by
        dsimp only [w, w_lim]
        rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          sum_fin_split (by omega : 1 ≤ g), Matrix.mulVec, dotProduct, Finset.mul_sum,
          add_sub_assoc, ← Finset.sum_sub_distrib]
        simp only [Hyperelliptic.monomialVec_apply, pow_zero, mul_one, pow_succ']
        exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
    simp_rw [hsplit]
    refine ((cuspII_invPeriodA_succ_zero_isBigO hg ha i).trans hsq_le).add
      (isBigO_fun_sum_local Finset.univ fun k _ ↦ ?_)
    exact ((cuspII_invPeriodA_succ_succ_sub_isBigO hg ha i k).const_mul_left
      ((z ^ 2) ^ (k.val + 1))).congr' (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl
  have hVunit : IsUnit V₀.det := isUnit_iff_ne_zero.mpr hV₀.det_pos.ne'
  have hVpd := eventually_posDef_of_tendsto hV₀ hV_lim hV_symm
  have hVinv := tendsto_inv_of_tendsto hV_lim hVunit
  have hVinv_O := fun i j ↦ isBigO_inv_sub_of_entrywise hV_lim hVunit hVO i j
  have hw_lim_t : ∀ i : Fin (g - 1), Tendsto (fun lam ↦ w lam i) (𝓝[≠] (0 : ℂ)) (𝓝 (w_lim i)) :=
    fun i ↦ by
      simpa using ((hw_sub_O i).trans_tendsto tendsto_norm_zero_nhdsWithin).add_const (w_lim i)
  have hterm1 : (fun lam : ℂ ↦
      ((star (w lam)) ⬝ᵥ ((V lam)⁻¹.map Complex.ofReal *ᵥ w lam)).re -
        ((star w_lim) ⬝ᵥ (V₀⁻¹.map Complex.ofReal *ᵥ w_lim)).re)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    have hre : ∀ (M : Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ) (v : Fin (g - 1) → ℂ),
        ((star v) ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re =
          ∑ i : Fin (g - 1), ∑ j : Fin (g - 1), M i j * (conj (v i) * v j).re := fun M v ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
        Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show conj (v i) * ((M i j : ℂ) * v j) = (M i j : ℂ) * (conj (v i) * v j) by ring,
        Complex.re_ofReal_mul]
    simp_rw [hre, ← Finset.sum_sub_distrib]
    refine isBigO_fun_sum_local Finset.univ fun i _ ↦
      isBigO_fun_sum_local Finset.univ fun j _ ↦ ?_
    have hconj_O : (fun lam ↦ conj (w lam i) - conj (w_lim i)) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ by
        rw [one_mul, ← map_sub, Complex.norm_conj])).trans (hw_sub_O i)
    have hwi_bdd : (fun lam ↦ conj (w lam i)) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
      (Complex.conjCLE.continuous.tendsto _ |>.comp (hw_lim_t i)).isBigO_one ℝ
    have hcij_O : (fun lam ↦ (conj (w lam i) * w lam j).re - (conj (w_lim i) * w_lim j).re)
        =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := by
      have hmul := ((hwi_bdd.mul (hw_sub_O j)).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ one_mul _)).add (hconj_O.const_mul_left (w_lim j))
      exact (isBigO_re_of_complex (hmul.congr' (Eventually.of_forall fun _ ↦ by ring)
        EventuallyEq.rfl)).congr' (Eventually.of_forall fun _ ↦ Complex.sub_re _ _) EventuallyEq.rfl
    have hp1 : (fun lam ↦ (V lam)⁻¹ i j *
        ((conj (w lam i) * w lam j).re - (conj (w_lim i) * w_lim j).re))
        =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := by
      simpa using ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hVinv i) j).isBigO_one ℝ).mul hcij_O
    exact (hp1.add ((hVinv_O i j).const_mul_left (conj (w_lim i) * w_lim j).re)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  let s : ℂ → ℝ := fun lam ↦ L lam - u lam ⬝ᵥ ((V lam)⁻¹ *ᵥ u lam)
  let αx : ℂ → ℂ := fun lam ↦ ∑ i : Fin (g - 1), ((((V lam)⁻¹ *ᵥ u lam) i : ℝ) : ℂ) * w lam i
  have hL_top : Tendsto L (𝓝[≠] (0 : ℂ)) atTop := by
    obtain ⟨C, hC⟩ := hL.bound
    refine tendsto_atTop_mono' _ (hC.mono fun _ hlam ↦ ?_)
      ((tendsto_neg_log_norm_atTop_local.atTop_div_const Real.pi_pos).atTop_add
        (tendsto_const_nhds (x := -C)))
    simp only [Real.norm_eq_abs, norm_one, mul_one] at hlam; linarith [(abs_le.mp hlam).1]
  have hq_lim : Tendsto (fun lam ↦ u lam ⬝ᵥ ((V lam)⁻¹ *ᵥ u lam)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h0 : (0 : Fin (g - 1) → ℝ) ⬝ᵥ (V₀⁻¹ *ᵥ (0 : Fin (g - 1) → ℝ)) = 0 := by simp
    rw [← h0]; simp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun i _ ↦ (tendsto_pi_nhds.mp hu_lim i).mul
      (tendsto_finsetSum _ fun j _ ↦
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hVinv i) j).mul (tendsto_pi_nhds.mp hu_lim j))
  have hs_top : Tendsto s (𝓝[≠] (0 : ℂ)) atTop := by
    simpa only [s, sub_eq_add_neg] using hL_top.atTop_add hq_lim.neg
  have hα_O : αx =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    refine isBigO_fun_sum_local Finset.univ fun i _ ↦ ?_
    have hVu_i : (fun lam ↦ ((V lam)⁻¹ *ᵥ u lam) i) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
      change (fun lam ↦ ∑ j : Fin (g - 1), (V lam)⁻¹ i j * u lam j) =O[𝓝[≠] (0 : ℂ)] _
      refine isBigO_fun_sum_local Finset.univ fun j _ ↦ ?_
      simpa using ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hVinv i) j).isBigO_one ℝ).mul (huO j)
    have hVu_C : (fun lam ↦ ((((V lam)⁻¹ *ᵥ u lam) i : ℝ) : ℂ)) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ by
        rw [one_mul, Complex.norm_real])).trans hVu_i
    simpa using hVu_C.mul ((hw_lim_t i).isBigO_one ℝ)
  have hterm2 : (fun lam : ℂ ↦ (s lam)⁻¹ * ‖w₀ lam - αx lam‖ ^ 2) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ ‖lam‖ := by
    have hsinv_O : (fun lam ↦ (s lam)⁻¹) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
      (tendsto_inv_atTop_zero.comp hs_top).isBigO_one ℝ
    have hsq_O : (fun lam ↦ ‖w₀ lam - αx lam‖ ^ 2) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
      have hdiff := (hw₀_O.sub hα_O).norm_left
      refine (hdiff.mul hdiff).congr' (Eventually.of_forall fun _ ↦ (sq _).symm) ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam_ne
      have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
      rw [← Real.rpow_add hpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    simpa using hsinv_O.mul hsq_O
  let Q : ℂ → ℝ := fun lam ↦ Matrix.siegelQuadForm
    (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))
    ((Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ *ᵥ Hyperelliptic.monomialVec g (z ^ 2))
  let Q₀ : ℝ := ‖z‖ ^ 4 * Matrix.siegelQuadForm
    (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
    ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ Hyperelliptic.monomialVec (g - 1) (z ^ 2))
  have hQ₀_eq : Q₀ = ((star w_lim) ⬝ᵥ (V₀⁻¹.map Complex.ofReal *ᵥ w_lim)).re := by
    dsimp only [Q₀, w_lim, V₀]
    rw [← Matrix.siegelQuadForm_def, Matrix.siegelQuadForm_smul, norm_pow]; ring
  have hQ₀_pos : 0 < Q₀ := by
    dsimp only [Q₀]
    have hA0_unit := Hyperelliptic.isUnit_det_periodA one_ne_zero hord0
    have hv_ne : (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
        Hyperelliptic.monomialVec (g - 1) (z ^ 2) ≠ 0 := fun h0 ↦ by
      have hm := congrArg (Hyperelliptic.periodA 1 (cuspNormRoots a) *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA0_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hm
      exact Hyperelliptic.monomialVec_ne_zero (by omega : 1 ≤ g - 1) (z ^ 2) hm
    exact mul_pos (pow_pos (norm_pos_iff.mpr hz) 4)
      (Matrix.siegelQuadForm_pos
        (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord0) hv_ne)
  have hQ_sub_O : (fun lam ↦ Q lam - Q₀) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    refine (hterm1.add hterm2).congr' ?_ EventuallyEq.rfl
    filter_upwards [hreidx, hVpd, hs_top.eventually_gt_atTop 0] with lam hlam hpd hxs
    have hW : ((Hyperelliptic.periodA 1 (cuspIIRoots a lam))⁻¹ *ᵥ
        Hyperelliptic.monomialVec g (z ^ 2)) ∘ (finSplitEquiv (by omega : 1 ≤ g)).symm =
        Sum.elim (fun _ : Fin 1 ↦ w₀ lam) (w lam) := by
      ext (j | j)
      · fin_cases j; rfl
      · rfl
    have hQ_eq : Q lam = ((star (Sum.elim (fun _ : Fin 1 ↦ w₀ lam) (w lam))) ⬝ᵥ
        ((Matrix.borderedSymm (L lam) (u lam) (V lam))⁻¹.map Complex.ofReal *ᵥ
          Sum.elim (fun _ : Fin 1 ↦ w₀ lam) (w lam))).re := by
      dsimp only [Q]; rw [siegelQuadForm_reindex_finSplitEquiv (by omega : 1 ≤ g), hlam, hW]
    rw [hQ_eq, Matrix.inv_borderedSymm_quadForm (L lam) (u lam) hpd hxs (w₀ lam) (w lam), hQ₀_eq]
    dsimp only [s, αx]; ring
  have hlogQ_O : (fun lam ↦ Real.log (Q lam) - Real.log Q₀) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := by
    let r : ℂ → ℝ := fun lam ↦ (Q lam - Q₀) / Q₀
    have hrO : r =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := by
      simpa [r, div_eq_inv_mul] using hQ_sub_O.const_mul_left Q₀⁻¹
    have hr_lim : Tendsto r (𝓝[≠] (0 : ℂ)) (𝓝 0) := hrO.trans_tendsto tendsto_norm_zero_nhdsWithin
    refine (isBigO_log_one_add_local hr_lim hrO).congr' ?_ EventuallyEq.rfl
    filter_upwards [hr_lim.eventually (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2))] with lam hlam
    have h1r : 0 < 1 + r lam := by linarith [hlam.1]
    have hQeq : Q lam = Q₀ * (1 + r lam) := by dsimp only [r]; field_simp [hQ₀_pos.ne']; ring
    rw [hQeq, Real.log_mul hQ₀_pos.ne' h1r.ne']; ring
  refine (hlogQ_O.sub (cuspII_evalPoly_ratio_isBigO hg hz hza)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_cuspII_ordered hg ha,
    cuspII_evalPoly_eventually_ne_zero hg ha hz hza,
    (hQ_sub_O.trans_tendsto tendsto_norm_zero_nhdsWithin).eventually
      (Ioi_mem_nhds (neg_lt_zero.mpr hQ₀_pos))] with lam ⟨_, _, _, hord⟩ hlam_poly_ne hQpos_sub
  have hQpos : 0 < Q lam := by linarith
  have h4z_pos : 0 < 4 * ‖z‖ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hz4_pos : 0 < ‖z‖ ^ 4 := pow_pos (norm_pos_iff.mpr hz) 4
  have hQ0base_pos : 0 < Matrix.siegelQuadForm
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
      ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
        Hyperelliptic.monomialVec (g - 1) (z ^ 2)) :=
    pos_of_mul_pos_right hQ₀_pos hz4_pos.le
  rw [Hyperelliptic.bergmanKernelZ_eq_siegelQuadForm one_ne_zero hord z,
    Hyperelliptic.bergmanKernelZ_eq_siegelQuadForm one_ne_zero hord0 z]
  rw [Real.log_div (mul_pos h4z_pos hQpos).ne' (norm_pos_iff.mpr hlam_poly_ne).ne',
    Real.log_mul h4z_pos.ne' hQpos.ne',
    Real.log_div (mul_pos h4z_pos hQ0base_pos).ne' (norm_pos_iff.mpr h0_ne).ne',
    Real.log_mul h4z_pos.ne' hQ0base_pos.ne',
    show Q₀ = ‖z‖ ^ 4 * Matrix.siegelQuadForm
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
      ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
        Hyperelliptic.monomialVec (g - 1) (z ^ 2)) from rfl,
    Real.log_mul hz4_pos.ne' hQ0base_pos.ne',
    Real.log_mul hz4_pos.ne' (norm_pos_iff.mpr h0_ne).ne']
  ring

/-- **Theorem 1.3(i) for the genuine Bergman kernel**:
`bergmanKernelZ 1 (cuspIIRoots a lam) z → bergmanKernelZ 1 (cuspNormRoots a) z` as `λ → 0`. -/
theorem cuspII_bergmanKernelZ_tendsto {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) {z : ℂ} (hz : z ≠ 0)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦ Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z)
      (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have h0_ne : Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) ≠ 0 := by
    rw [evalPoly_cuspNormRoots]
    exact mul_ne_zero (pow_ne_zero 2 hz) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)
  have hk0_pos := bergmanKernelZ_pos_of_ordered (by omega : 1 ≤ g - 1) hord0 hz h0_ne
  have hlog_lim : Tendsto
      (fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))) := by
    simpa using ((cuspII_log_bergmanKernelZ_isBigO hg ha hz hza).trans_tendsto
      tendsto_norm_zero_nhdsWithin).add_const
      (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))
  have hexp_lim : Tendsto
      (fun lam : ℂ ↦ Real.exp (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) := by
    simpa only [Function.comp_def, Real.exp_log hk0_pos] using
      (Real.continuous_exp.tendsto _).comp hlog_lim
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_cuspII_ordered hg ha,
    cuspII_evalPoly_eventually_ne_zero hg ha hz hza] with lam ⟨_, _, _, hord⟩ hlam_poly_ne
  exact Real.exp_log (bergmanKernelZ_pos_of_ordered (by omega : 1 ≤ g) hord hz hlam_poly_ne)

/-- **Repaired Theorem 1.3(ii) vanishing limit for the genuine
Bergman kernel**:
`(-Real.log ‖λ‖) * (Real.log k_λ(z) - Real.log k_0(z)) → 0` as `λ → 0` (`λ ≠ 0`). -/
theorem cuspII_neg_log_mul_log_bergmanKernelZ_tendsto_zero {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) {z : ℂ} (hz : z ≠ 0)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦
        (-Real.log ‖lam‖) *
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z) -
            Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have ho := (cuspII_log_bergmanKernelZ_isBigO hg ha hz hza).trans_isLittleO
    (by simpa only [Real.rpow_one] using isLittleO_rpow_inv_log one_pos)
  exact ho.tendsto_div_nhds_zero.congr fun lam ↦ by rw [div_inv_eq_mul, mul_comm]

/-- **Theorem 1.3(ii) for `paperBergmanKernelZ`**:
`(-log ‖λ‖) * (log paperBergmanKernelZ_λ - log paperBergmanKernelZ_0)` converges to
`4π / (paperBergmanKernelZ_0 * ‖z^4 P(z²)‖)`. -/
theorem cuspII_log_paperBergmanKernelZ_asymp {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) {z : ℂ} (hz : z ≠ 0)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦
        (-Real.log ‖lam‖) *
          (Real.log (paperBergmanKernelZ
              (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))
              (Hyperelliptic.evalPoly 1 (cuspIIRoots a lam)) z) -
            Real.log (paperBergmanKernelZ
              (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
              (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z)))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (4 * Real.pi /
        (paperBergmanKernelZ
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
          (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z *
          ‖z ^ 4 * outerPoly a (z ^ 2)‖))) := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hP_ne : outerPoly a (z ^ 2) ≠ 0 := (outerPoly_ne_zero_iff a (z ^ 2)).mpr hza
  have h0_ne : Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) ≠ 0 := by
    rw [evalPoly_cuspNormRoots]; exact mul_ne_zero hz2_ne hP_ne
  obtain ⟨hV₀, hV_symm, hreidx, hVO, _, _, hu_lim, hL⟩ :=
    cuspII_im_periodMatrix_bordered_setup hg ha
  let w_lim : Fin (g - 1) → ℂ := fun i ↦ (z ^ 2) ^ (i.val + 1)
  have hw_ne : w_lim ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨0, by omega⟩; simp [w_lim, hz2_ne] at this
  have hquad_o := isLittleO_log_inv_borderedSymm_quadForm_complex_log_blowup
    (w := fun _ : ℂ ↦ w_lim) (w_lim := w_lim) (α := 1) one_pos hV₀ hV_symm
    (fun i j ↦ by simpa only [Real.rpow_one] using hVO i j)
    hu_lim hL (tendsto_const_nhds (x := (1 : ℂ)))
    (fun i ↦ by
      simpa only [sub_self] using
        (Asymptotics.isBigO_zero (g := fun lam : ℂ ↦ ‖lam‖ ^ (1 : ℝ)) (𝓝[≠] (0 : ℂ))))
    hw_ne
  set Q₀ : ℝ :=
    ((star w_lim) ⬝ᵥ
      (((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im)⁻¹.map
        Complex.ofReal *ᵥ w_lim)).re
  have hQ₀_eq : Q₀ = ‖z‖ ^ 4 * Matrix.siegelQuadForm
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
      (Hyperelliptic.monomialVec (g - 1) (z ^ 2)) := by
    have hsmul : w_lim = (z ^ 2) • Hyperelliptic.monomialVec (g - 1) (z ^ 2) := by
      ext i; simp [w_lim, Hyperelliptic.monomialVec_apply, pow_succ']
    dsimp only [Q₀]
    rw [← Matrix.siegelQuadForm_def, hsmul, Matrix.siegelQuadForm_smul, norm_pow]; ring
  have hcoeff_eq : Real.pi / Q₀ =
      4 * Real.pi /
        (paperBergmanKernelZ
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
          (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z *
          ‖z ^ 4 * outerPoly a (z ^ 2)‖) := by
    rw [paperBergmanKernelZ_def, evalPoly_cuspNormRoots, norm_mul, norm_mul, norm_pow, norm_pow,
      hQ₀_eq]
    have hq_ne : Matrix.siegelQuadForm
        (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
        (Hyperelliptic.monomialVec (g - 1) (z ^ 2)) ≠ 0 :=
      (Matrix.siegelQuadForm_pos
        (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord0)
        (Hyperelliptic.monomialVec_ne_zero (by omega : 1 ≤ g - 1) (z ^ 2))).ne'
    field_simp [norm_ne_zero_iff.mpr hz, norm_ne_zero_iff.mpr hP_ne, hq_ne]
  have hpoly_o : (fun lam : ℂ ↦
      Real.log ‖Hyperelliptic.evalPoly 1 (cuspIIRoots a lam) (z ^ 2)‖ -
        Real.log (‖z‖ ^ 4 * ‖Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2)‖))
      =o[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ :=
    (cuspII_evalPoly_ratio_isBigO hg hz hza).trans_isLittleO
      (by simpa only [Real.rpow_one] using isLittleO_rpow_inv_log one_pos)
  have hdiff_o : (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))
          (Hyperelliptic.evalPoly 1 (cuspIIRoots a lam)) z) -
        Real.log (paperBergmanKernelZ
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
          (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z) -
        (Real.pi / (-Real.log ‖lam‖)) * (1 / Q₀)) =o[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
    have hquad_simp : (fun lam : ℂ ↦
        Real.log (Matrix.siegelQuadForm
            (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))
            (Hyperelliptic.monomialVec g (z ^ 2))) -
          Real.log Q₀ - (Real.pi / (-Real.log ‖lam‖)) * (1 / Q₀)) =o[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
      refine hquad_o.congr' ?_ EventuallyEq.rfl
      filter_upwards [hreidx] with lam hlam
      dsimp only
      rw [siegelQuadForm_reindex_finSplitEquiv (by omega : 1 ≤ g), hlam,
        monomialVec_comp_finSplitEquiv_symm (by omega : 1 ≤ g)]
      simp only [Matrix.mulVec_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero, sub_zero, norm_one, one_pow, Q₀, w_lim]
    refine (hquad_simp.sub hpoly_o).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_cuspII_ordered hg ha,
      cuspII_evalPoly_eventually_ne_zero hg ha hz hza] with lam ⟨_, _, _, hord⟩ hlam_poly_ne
    have h4z_pos : 0 < 4 * ‖z‖ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hz))
    have hz4_pos : 0 < ‖z‖ ^ 4 := pow_pos (norm_pos_iff.mpr hz) 4
    have hQlam_pos := Matrix.siegelQuadForm_pos
      (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord)
      (Hyperelliptic.monomialVec_ne_zero (by omega : 1 ≤ g) (z ^ 2))
    have hQ0base_pos := Matrix.siegelQuadForm_pos
      (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord0)
      (Hyperelliptic.monomialVec_ne_zero (by omega : 1 ≤ g - 1) (z ^ 2))
    rw [paperBergmanKernelZ_def, paperBergmanKernelZ_def,
      Real.log_div (mul_pos h4z_pos hQlam_pos).ne' (norm_pos_iff.mpr hlam_poly_ne).ne',
      Real.log_mul h4z_pos.ne' hQlam_pos.ne',
      Real.log_div (mul_pos h4z_pos hQ0base_pos).ne' (norm_pos_iff.mpr h0_ne).ne',
      Real.log_mul h4z_pos.ne' hQ0base_pos.ne', hQ₀_eq,
      Real.log_mul hz4_pos.ne' hQ0base_pos.ne',
      Real.log_mul hz4_pos.ne' (norm_pos_iff.mpr h0_ne).ne']
    ring
  have ht0 := hdiff_o.tendsto_div_nhds_zero
  rw [← hcoeff_eq]
  have hadd : Tendsto (fun lam : ℂ ↦
      (Real.log (paperBergmanKernelZ
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))
          (Hyperelliptic.evalPoly 1 (cuspIIRoots a lam)) z) -
        Real.log (paperBergmanKernelZ
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
          (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z) -
        (Real.pi / (-Real.log ‖lam‖)) * (1 / Q₀)) / (-Real.log ‖lam‖)⁻¹ + Real.pi / Q₀)
      (𝓝[≠] (0 : ℂ)) (𝓝 (Real.pi / Q₀)) := by simpa using ht0.add_const (Real.pi / Q₀)
  refine hadd.congr' ?_
  filter_upwards [tendsto_neg_log_norm_atTop_local.eventually_gt_atTop 0] with lam hpos
  have hlog_ne : Real.log ‖lam‖ ≠ 0 := by linarith
  rw [div_inv_eq_mul]; field_simp [hpos.ne', hlog_ne]; ring

/-- **Theorem 1.3(i) for `paperBergmanKernelZ`**:
`paperBergmanKernelZ Z_λ f_λ z → paperBergmanKernelZ Z_0 f_0 z` as `λ → 0`. -/
theorem cuspII_paperBergmanKernelZ_tendsto {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) {z : ℂ} (hz : z ≠ 0)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦
        paperBergmanKernelZ (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))
          (Hyperelliptic.evalPoly 1 (cuspIIRoots a lam)) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (paperBergmanKernelZ (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
        (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z)) := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have h0_ne : Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) ≠ 0 := by
    rw [evalPoly_cuspNormRoots]
    exact mul_ne_zero (pow_ne_zero 2 hz) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)
  set K0 := paperBergmanKernelZ (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
    (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z
  have hk0_pos : 0 < K0 := paperBergmanKernelZ_pos (by omega : 1 ≤ g - 1)
    (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord0) hz h0_ne
  have hinv_zero : Tendsto (fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_neg_log_norm_atTop_local
  have hlog_sub_zero : Tendsto (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))
          (Hyperelliptic.evalPoly 1 (cuspIIRoots a lam)) z) - Real.log K0)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hmul := hinv_zero.mul (cuspII_log_paperBergmanKernelZ_asymp hg ha hz hza)
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [tendsto_neg_log_norm_atTop_local.eventually_gt_atTop 0] with lam hpos
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hlog_lim : Tendsto (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))
        (Hyperelliptic.evalPoly 1 (cuspIIRoots a lam)) z))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log K0)) := by
    simpa using hlog_sub_zero.add_const (Real.log K0)
  have hexp_lim := (Real.continuous_exp.tendsto _).comp hlog_lim
  rw [Real.exp_log hk0_pos] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_cuspII_ordered hg ha,
    cuspII_evalPoly_eventually_ne_zero hg ha hz hza] with lam ⟨_, _, _, hord⟩ hlam_poly_ne
  exact Real.exp_log (paperBergmanKernelZ_pos (by omega : 1 ≤ g)
    (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord) hz hlam_poly_ne)

end MainTheoremCuspII

/-! ### 6. Genus-two specializations (Theorem 7.1, Lemmas 7.2 & 7.3) -/

section GenusTwoSpecialization

/-- **Lemma 7.2, entry `(0, 0)`**:
for genus two (`0 < ‖a‖ < ‖b‖`), `‖A_{0, 0}(λ)‖ * √‖λ‖ → 2π / √‖a * b‖`. -/
theorem cuspII_genusTwo_periodA_zero_zero_norm_tendsto {a b : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    Tendsto (fun lam : ℂ ↦
        ‖Hyperelliptic.periodA 1 (cuspIIRoots (outerRootsTwo a b) lam) 0 0‖ * Real.sqrt ‖lam‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 (2 * Real.pi / Real.sqrt ‖a * b‖)) := by
  have h := cuspII_periodA_zero_zero_norm_tendsto (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab)
  rw [outerPoly_two_zero] at h
  exact h

/-- **Lemma 7.2, entry `(1, 0)`**:
for genus two (`0 < ‖a‖ < ‖b‖`), `‖A_{1, 0}(λ)‖ / ‖λ‖^(3/2) → π / √‖a * b‖`. -/
theorem cuspII_genusTwo_periodA_one_zero_norm_tendsto {a b : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    Tendsto (fun lam : ℂ ↦
        ‖Hyperelliptic.periodA 1 (cuspIIRoots (outerRootsTwo a b) lam) 1 0‖ /
          ‖lam‖ ^ (3 / 2 : ℝ))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Real.pi / Real.sqrt ‖a * b‖)) := by
  have h := cuspII_periodA_one_zero_norm_tendsto (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab)
  rw [outerPoly_two_zero, integral_sqrt_inv_sub_one, mul_div_cancel₀ _ two_ne_zero] at h
  exact h

/-- **Lemma 7.3, entry `(0, 0)` ratio**:
`B_{0, 0}(λ) / A_{0, 0}(λ) = (-I / π) * log ‖λ‖ + O(1)`. -/
theorem cuspII_genusTwo_periodB_div_periodA_zero_zero_isBigO {a b : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    (fun lam : ℂ ↦
      Hyperelliptic.periodB 1 (cuspIIRoots (outerRootsTwo a b) lam) 0 0 /
        Hyperelliptic.periodA 1 (cuspIIRoots (outerRootsTwo a b) lam) 0 0 -
      (-(Complex.I / (Real.pi : ℂ)) * (Real.log ‖lam‖ : ℂ)))
      =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) :=
  cuspII_periodB_div_periodA_zero_zero_isBigO (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab)

/-- **Repaired Lemma 7.3, entry `(1, 0)`**:
for genus two (`0 < ‖a‖ < ‖b‖`), `‖B_{1, 0}(λ)‖ / ‖λ‖^(1/2) → 4 / √‖a * b‖`
(carrying `2 * cuspIIBeta 0 = 4`, repairing the missing factor of `2` in Lemma 7.3). -/
theorem cuspII_genusTwo_periodB_one_zero_norm_tendsto {a b : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    Tendsto (fun lam : ℂ ↦
        ‖Hyperelliptic.periodB 1 (cuspIIRoots (outerRootsTwo a b) lam) 1 0‖ /
          ‖lam‖ ^ (1 / 2 : ℝ))
      (𝓝[≠] (0 : ℂ)) (𝓝 (4 / Real.sqrt ‖a * b‖)) := by
  have h := cuspII_periodB_succ_zero_norm_tendsto (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab) (0 : Fin 1)
  simpa [outerPoly_two_zero, cuspIIBeta_zero, show (2 : ℝ) * 2 = 4 by norm_num] using h

/-- **Theorem 7.1(i) for the genuine Bergman kernel**:
for genus two (`0 < ‖a‖ < ‖b‖`, `z ≠ 0`, `z² ≠ a`, `z² ≠ b`), `bergmanKernelZ` converges
to the cuspidal normalization kernel. -/
theorem cuspII_genusTwo_bergmanKernelZ_tendsto {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    Tendsto (fun lam : ℂ ↦
        Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots (outerRootsTwo a b) lam) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots (outerRootsTwo a b)) z)) :=
  cuspII_bergmanKernelZ_tendsto (g := 2) le_rfl (isCuspOuterRoots_outerRootsTwo ha hab) hz
    (fun k ↦ by fin_cases k; exacts [hza, hzb])

/-- **Repaired Theorem 7.1(ii) for the genuine Bergman kernel**:
`(-Real.log ‖λ‖) * (Real.log k_λ(z) - Real.log k_0(z)) → 0` as `λ → 0` (`λ ≠ 0`). -/
theorem cuspII_genusTwo_neg_log_mul_log_bergmanKernelZ_tendsto_zero {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    Tendsto (fun lam : ℂ ↦
        (-Real.log ‖lam‖) *
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots (outerRootsTwo a b) lam) z) -
            Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots (outerRootsTwo a b)) z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
  cuspII_neg_log_mul_log_bergmanKernelZ_tendsto_zero (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab) hz (fun k ↦ by fin_cases k; exacts [hza, hzb])

/-- **Theorem 7.1(i) for `paperBergmanKernelZ`**:
convergence to the genus-one cuspidal normalization kernel. -/
theorem cuspII_genusTwo_paperBergmanKernelZ_tendsto {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    Tendsto (fun lam : ℂ ↦
        paperBergmanKernelZ
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots (outerRootsTwo a b) lam))
          (Hyperelliptic.evalPoly 1 (cuspIIRoots (outerRootsTwo a b) lam)) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (paperBergmanKernelZ
        (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)))
        (Hyperelliptic.evalPoly 1 (cuspNormRoots (outerRootsTwo a b))) z)) :=
  cuspII_paperBergmanKernelZ_tendsto (g := 2) le_rfl (isCuspOuterRoots_outerRootsTwo ha hab) hz
    (fun k ↦ by fin_cases k; exacts [hza, hzb])

/-- **Theorem 7.1(ii) for `paperBergmanKernelZ`**:
in genus two, the leading `(-Real.log ‖λ‖)⁻¹` coefficient simplifies explicitly to
`Real.pi * (Z_0 0 0).im / ‖z‖ ^ 4`. -/
theorem cuspII_genusTwo_log_paperBergmanKernelZ_asymp {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    Tendsto (fun lam : ℂ ↦
        (-Real.log ‖lam‖) *
          (Real.log (paperBergmanKernelZ
              (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots (outerRootsTwo a b) lam))
              (Hyperelliptic.evalPoly 1 (cuspIIRoots (outerRootsTwo a b) lam)) z) -
            Real.log (paperBergmanKernelZ
              (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)))
              (Hyperelliptic.evalPoly 1 (cuspNormRoots (outerRootsTwo a b))) z)))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (Real.pi *
        (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)) 0 0).im /
          ‖z‖ ^ 4)) := by
  have hc := isCuspOuterRoots_outerRootsTwo ha hab
  have hbase := cuspII_log_paperBergmanKernelZ_asymp (g := 2) le_rfl hc hz
    (fun k ↦ by fin_cases k; exacts [hza, hzb])
  have hord0 := isOrderedModuli_cuspNormRoots hc
  have him_pos : 0 <
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)) 0 0).im := by
    have hpd := Hyperelliptic.posDef_im_normalizedPeriodMatrix one_ne_zero hord0
    have := hpd.dotProduct_mulVec_pos (show (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 by
      intro h0; exact one_ne_zero (congrFun h0 0))
    simpa [dotProduct, Matrix.mulVec] using this
  have hP_ne : outerPoly (outerRootsTwo a b) (z ^ 2) ≠ 0 := by
    rw [outerPoly_two]; exact mul_ne_zero (sub_ne_zero.mpr hza) (sub_ne_zero.mpr hzb)
  have hsimp : 4 * Real.pi /
      (paperBergmanKernelZ
        (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)))
        (Hyperelliptic.evalPoly 1 (cuspNormRoots (outerRootsTwo a b))) z *
        ‖z ^ 4 * outerPoly (outerRootsTwo a b) (z ^ 2)‖) =
      Real.pi *
        (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)) 0 0).im /
          ‖z‖ ^ 4 := by
    rw [paperBergmanKernelZ_genusOne_eq, evalPoly_cuspNormRoots, norm_mul, norm_mul, norm_pow,
      norm_pow]
    field_simp [norm_ne_zero_iff.mpr hz, norm_ne_zero_iff.mpr hP_ne, him_pos.ne']
  rwa [hsimp] at hbase

/-- **Genus-two Cusp II Jacobian branch (Theorem 1.5)**:
`log (det (Im Z_λ))⁻¹ = -log (-log ‖λ‖) + log (π / (Z_0 0 0).im) + O((log ‖λ‖)⁻¹)`. -/
theorem cuspII_genusTwo_log_inv_det_im_periodMatrix_isBigO {a b : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    (fun lam : ℂ ↦
      Real.log (((Hyperelliptic.normalizedPeriodMatrix 1
          (cuspIIRoots (outerRootsTwo a b) lam)).map Complex.im).det)⁻¹ -
        (-Real.log (-Real.log ‖lam‖) +
          Real.log (Real.pi /
            (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)) 0 0).im)))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹ := by
  have h := cuspII_log_inv_det_im_periodMatrix_isBigO (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab)
  have hdet : ((Hyperelliptic.normalizedPeriodMatrix 1
      (cuspNormRoots (outerRootsTwo a b))).map Complex.im).det =
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)) 0 0).im :=
    Matrix.det_fin_one _
  rwa [hdet] at h

end GenusTwoSpecialization

end

end Papers.arxiv_2005_11826
