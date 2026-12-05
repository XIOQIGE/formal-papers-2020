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
public import Papers.arxiv_2005_11826.NodalPeriods
public import Papers.arxiv_2005_11826.NodalPeriodsB

/-!
# Non-Separating Nodal Degeneration: Period Matrix, Bergman Kernels, and Genus-2 Specialization

This module completes the non-separating nodal degeneration analysis in Sections 3 and 4 of
Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*
(`arXiv:2005.11826v3`), deriving the normalized period matrix `Z_λ = A_λ⁻¹ B_λ`, the determinant
`det (Im Z_λ)`, the genuine Bergman kernel `Hyperelliptic.bergmanKernelZ`, the paper's
unnormalized kernel `paperBergmanKernelZ`, and the genus-2 specialization (Theorem 3.1).

## Main declarations

- **Normalized period matrix & Siegel determinant**:
 - `isBigO_nodal_normalizedPeriodMatrix_00_im`:
    `(Z_λ 0 0).im = (-Real.log ‖λ‖) / π + O(1)`
  - `tendsto_nodal_normalizedPeriodMatrix_succ_zero` / `_zero_succ`:
    `Z_λ (i + 1) 0` and `Z_λ 0 (i + 1)` converge to `(A₀⁻¹ *ᵥ nodalBColLimit a) i`
  - `isBigO_nodal_normalizedPeriodMatrix_succ_succ`:
    `Z_λ (i + 1) (m + 1) = Z₀ i m + O(‖λ‖)`
  - `isBigO_nodal_det_im_normalizedPeriodMatrix`:
    `det (Im Z_λ) = (-Real.log ‖λ‖ / π) * det (Im Z₀) + O(1)`
  - `isBigO_nodal_log_inv_det_im_normalizedPeriodMatrix`:
    `log (det (Im Z_λ))⁻¹ = -log (-log ‖λ‖) + log (π / det (Im Z₀)) + O((log ‖λ‖)⁻¹)`
- **Theorem 1.1 — Bergman kernel convergence & sharp `(-log ‖λ‖)⁻¹`
  asymptotic**:
 - `nodalImColVec`, `nodalSchurWeight`, `nodalGenuineAsympCoeff`, `nodalPaperAsympCoeff`
  - `nodal_bergmanKernelZ_tendsto`, `nodal_paperBergmanKernelZ_tendsto`
  - `nodal_log_bergmanKernelZ_asymp`, `nodal_log_paperBergmanKernelZ_asymp`
- **Genus-2 specialization (Theorem 3.1, Lemmas 3.2 & 3.3)**:
 - `nodalGenusTwo_periodA_asymp`, `nodalGenusTwo_periodB_asymp`
  - `nodalGenusTwo_bergmanKernelZ_tendsto`, `nodalGenusTwo_log_bergmanKernelZ_asymp`,
    `nodalGenusTwo_log_paperBergmanKernelZ_asymp`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2005.11826v3`):
- Section 3 (Lemmas 3.2 & 3.3, Theorem 3.1):
  genus-2 nodal period matrices and Theorem 3.1.
- Section 4 (Lemmas 4.1 & 4.2, Theorem 1.1):
  arbitrary-genus (`g ≥ 2`) nodal period matrix, determinant, and Theorem 1.1.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for the exact discrepancies in the
column-0 `$B$`-period
limit (Lemmas 3.3 and 4.2), the missing Schur-complement squared term in Theorems 1.1 and 3.1, and
the distinction between the genuine normalized Bergman kernel and the unnormalized period-matrix
formula.
-/

@[expose] public section

open Complex Filter Matrix Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2005_11826

noncomputable section

/-! ### 1. Private asymptotic algebra helpers -/

section NodalHelpers

private lemma eventually_norm_pos_lt_one :
    ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), 0 < ‖lam‖ ∧ ‖lam‖ < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with lam hne hball
  exact ⟨norm_pos_iff.mpr hne, by simpa [mem_ball_zero_iff] using hball⟩

private lemma tendsto_norm_zero :
    Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds

private lemma tendsto_neg_log_norm_atTop_nodal :
    Tendsto (fun lam : ℂ ↦ -Real.log ‖lam‖) (𝓝[≠] (0 : ℂ)) atTop := by
  have hnorm : Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_norm_zero
      (eventually_nhdsWithin_of_forall fun _ hlam ↦ norm_pos_iff.mpr hlam)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hnorm)

private lemma tendsto_norm_mul_log_norm_zero :
    Tendsto (fun lam : ℂ ↦ ‖lam‖ * (-Real.log ‖lam‖)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have ho : (fun lam : ℂ ↦ ‖lam‖ ^ (1 : ℝ)) =o[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ :=
    isLittleO_rpow_inv_log one_pos
  have hlim := ho.tendsto_div_nhds_zero
  refine hlim.congr' ?_
  filter_upwards [tendsto_neg_log_norm_atTop_nodal.eventually_gt_atTop 0] with lam _
  rw [Real.rpow_one, div_inv_eq_mul]

private lemma isBigO_norm_inv_log :
    (fun lam : ℂ ↦ ‖lam‖) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
  simpa [Real.rpow_one] using (isLittleO_rpow_inv_log one_pos).isBigO

private lemma isBigO_norm_one :
    (fun lam : ℂ ↦ ‖lam‖) =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) :=
  tendsto_norm_zero.isBigO_one ℝ

private lemma isBigO_fun_sum_nodal {κ E : Type*} [NormedAddCommGroup E] (s : Finset κ)
    {f : κ → ℂ → E} {g : ℂ → ℝ} (h : ∀ k ∈ s, f k =O[𝓝[≠] (0 : ℂ)] g) :
    (fun lam : ℂ ↦ ∑ k ∈ s, f k lam) =O[𝓝[≠] (0 : ℂ)] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma isBigO_mul_sub_of_isBigO {f₁ f₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {g : ℂ → ℝ}
    (hg : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 0))
    (h₁ : (fun lam ↦ f₁ lam - c₁) =O[𝓝[≠] (0 : ℂ)] g)
    (h₂ : (fun lam ↦ f₂ lam - c₂) =O[𝓝[≠] (0 : ℂ)] g) :
    (fun lam ↦ f₁ lam * f₂ lam - c₁ * c₂) =O[𝓝[≠] (0 : ℂ)] g := by
  have hf₁ : Tendsto f₁ (𝓝[≠] (0 : ℂ)) (𝓝 c₁) := by
    simpa using (h₁.trans_tendsto hg).add_const c₁
  have hpart1 : (fun lam ↦ f₁ lam * (f₂ lam - c₂)) =O[𝓝[≠] (0 : ℂ)] g := by
    simpa using (hf₁.isBigO_one ℝ).mul h₂
  have hpart2 : (fun lam ↦ (f₁ lam - c₁) * c₂) =O[𝓝[≠] (0 : ℂ)] g := by
    simpa [mul_comm] using h₁.const_mul_left c₂
  exact (hpart1.add hpart2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

private lemma isBigO_im_of_isBigO {f : ℂ → ℂ} {g : ℂ → ℝ}
    (hf : f =O[𝓝[≠] (0 : ℂ)] g) :
    (fun lam : ℂ ↦ (f lam).im) =O[𝓝[≠] (0 : ℂ)] g :=
  (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ by
    rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_im_le_norm (f lam))).trans hf

private lemma isBigO_norm_pi_of_coord {ι : Type*} [Fintype ι] {v : ℂ → (ι → ℂ)} {g : ℂ → ℝ}
    (hv : ∀ i : ι, (fun lam ↦ v lam i) =O[𝓝[≠] (0 : ℂ)] g) :
    (fun lam ↦ ‖v lam‖) =O[𝓝[≠] (0 : ℂ)] g := by
  have hbdd : ∀ i : ι, ∃ C ≥ 0, ∀ᶠ lam in 𝓝[≠] (0 : ℂ), ‖v lam i‖ ≤ C * ‖g lam‖ := fun i ↦ by
    obtain ⟨C, hC⟩ := (hv i).bound
    refine ⟨max C 0, le_max_right _ _, hC.mono fun lam hlam ↦
      hlam.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  choose C hCnn hC using hbdd
  refine Asymptotics.IsBigO.of_bound (∑ i : ι, C i) ?_
  have hall : ∀ᶠ lam in 𝓝[≠] (0 : ℂ), ∀ i : ι, ‖v lam i‖ ≤ C i * ‖g lam‖ :=
    eventually_all.mpr hC
  filter_upwards [hall] with lam hlam
  rw [Real.norm_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg
    (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hCnn i) (norm_nonneg _))]
  intro i
  refine (hlam i).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (fun j _ ↦ hCnn j) (Finset.mem_univ i)

private lemma matrix_mul_apply_split {g : ℕ} (hg : 1 ≤ g)
    (M N : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g) :
    (M * N) p q = M p ⟨0, hg⟩ * N ⟨0, hg⟩ q +
      ∑ k : Fin (g - 1), M p ⟨k.val + 1, by omega⟩ * N ⟨k.val + 1, by omega⟩ q := by
  rw [Matrix.mul_apply, ← (finSplitEquiv hg).symm.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one]
  rfl

private lemma mulVec_apply_split {g : ℕ} (hg : 1 ≤ g)
    (M : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) (p : Fin g) :
    (M *ᵥ v) p = M p ⟨0, hg⟩ * v ⟨0, hg⟩ +
      ∑ k : Fin (g - 1), M p ⟨k.val + 1, by omega⟩ * v ⟨k.val + 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct, ← (finSplitEquiv hg).symm.sum_comp, Fintype.sum_sum_type,
    Fin.sum_univ_one]
  rfl

/-- Block-inverse asymptotics for `A_λ⁻¹ = (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹`. -/
private lemma nodal_periodA_inv_asymp {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) :
    let A_lam : ℂ → Matrix (Fin g) (Fin g) ℂ := fun lam ↦ Hyperelliptic.periodA 1 (nodalRoots a lam)
    let A₀ : Matrix (Fin (g - 1)) (Fin (g - 1)) ℂ := Hyperelliptic.periodA 1 (nodalNormRoots a)
    let a₀₀ : ℂ := 2 * (Real.pi : ℂ) * Complex.I / nodalLeadingConst a
    ((fun lam ↦ (A_lam lam)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ - a₀₀⁻¹) =O[𝓝[≠] (0 : ℂ)]
      fun lam ↦ ‖lam‖) ∧
    (∀ j : Fin (g - 1),
      (fun lam ↦ (A_lam lam)⁻¹ ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ +
        a₀₀⁻¹ * (nodalA0Col a ᵥ* A₀⁻¹) j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖) ∧
    (∀ i : Fin (g - 1),
      (fun lam ↦ (A_lam lam)⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) =O[𝓝[≠] (0 : ℂ)]
        fun lam ↦ ‖lam‖) ∧
    (∀ i j : Fin (g - 1),
      (fun lam ↦ (A_lam lam)⁻¹ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ - A₀⁻¹ i j)
        =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖) := by
  intro A_lam A₀ a₀₀
  have hg1 : 1 ≤ g := by omega
  have hC0_ne : nodalLeadingConst a ≠ 0 := nodalLeadingConst_ne_zero ha
  have ha00_ne : a₀₀ ≠ 0 := by
    dsimp only [a₀₀]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hC0_ne
  let a₁₁ : ℂ → ℂ := fun lam ↦ A_lam lam ⟨0, hg1⟩ ⟨0, hg1⟩
  let a₁₂ : ℂ → (Fin (g - 1) → ℂ) := fun lam j ↦ A_lam lam ⟨0, hg1⟩ ⟨j.val + 1, by omega⟩
  let a₂₁ : ℂ → (Fin (g - 1) → ℂ) := fun lam i ↦ A_lam lam ⟨i.val + 1, by omega⟩ ⟨0, hg1⟩
  let a₂₂ : ℂ → Matrix (Fin (g - 1)) (Fin (g - 1)) ℂ :=
    fun lam ↦ Matrix.of fun i j ↦ A_lam lam ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
  have h11_O : (fun lam ↦ a₁₁ lam - a₀₀) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
    isBigO_nodal_periodA_00 hg ha
  have h11_lim : Tendsto a₁₁ (𝓝[≠] (0 : ℂ)) (𝓝 a₀₀) := by
    simpa using (h11_O.trans_tendsto tendsto_norm_zero).add_const a₀₀
  have h11_ne : ∀ᶠ lam in 𝓝[≠] (0 : ℂ), a₁₁ lam ≠ 0 :=
    h11_lim.eventually (isOpen_ne.mem_nhds ha00_ne)
  have h11_inv_O : (fun lam ↦ (a₁₁ lam)⁻¹ - a₀₀⁻¹) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := by
    have hinv_bdd : (fun lam ↦ (a₁₁ lam)⁻¹) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
      (h11_lim.inv₀ ha00_ne).isBigO_one ℝ
    have hprod : (fun lam ↦ -((a₁₁ lam)⁻¹ * (a₁₁ lam - a₀₀) * a₀₀⁻¹)) =O[𝓝[≠] (0 : ℂ)]
        fun lam ↦ ‖lam‖ := by
      have h1 : (fun lam ↦ (a₁₁ lam)⁻¹ * (a₁₁ lam - a₀₀)) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := by
        simpa using hinv_bdd.mul h11_O
      simpa [mul_comm] using (h1.const_mul_left a₀₀⁻¹).neg_left
    refine hprod.congr' ?_ EventuallyEq.rfl
    filter_upwards [h11_ne] with lam hne
    field_simp [hne, ha00_ne]; ring
  have h12_O : ∀ j : Fin (g - 1),
      (fun lam ↦ a₁₂ lam j - nodalA0Col a j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
    isBigO_nodal_periodA_zero_succ hg ha
  have h12_lim : ∀ j : Fin (g - 1), Tendsto (fun lam ↦ a₁₂ lam j) (𝓝[≠] (0 : ℂ))
      (𝓝 (nodalA0Col a j)) := fun j ↦ by
    simpa using ((h12_O j).trans_tendsto tendsto_norm_zero).add_const (nodalA0Col a j)
  have h12_norm_O : (fun lam ↦ ‖a₁₂ lam‖) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
    isBigO_norm_pi_of_coord fun j ↦ (h12_lim j).isBigO_one ℝ
  have h21_O : ∀ i : Fin (g - 1), (fun lam ↦ a₂₁ lam i) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
    isBigO_nodal_periodA_succ_zero hg ha
  have h21_norm_O : (fun lam ↦ ‖a₂₁ lam‖) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
    isBigO_norm_pi_of_coord h21_O
  have h22_O : ∀ i j : Fin (g - 1),
      (fun lam ↦ a₂₂ lam i j - A₀ i j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
    isBigO_nodal_periodA_succ_succ hg ha
  have h22_lim : Tendsto a₂₂ (𝓝[≠] (0 : ℂ)) (𝓝 A₀) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa using ((h22_O i j).trans_tendsto tendsto_norm_zero).add_const (A₀ i j)
  have hA0_unit : IsUnit A₀.det :=
    Hyperelliptic.isUnit_det_periodA one_ne_zero (isOrderedModuli_nodalNormRoots ha)
  have h22_inv_O : ∀ i j : Fin (g - 1),
      (fun lam ↦ (a₂₂ lam)⁻¹ i j - A₀⁻¹ i j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
    isBigO_inv_sub_of_entrywise h22_lim hA0_unit h22_O
  have h11_norm_inv_O : (fun lam ↦ ‖a₁₁ lam‖⁻¹) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
    ((h11_lim.norm).inv₀ (norm_ne_zero_iff.mpr ha00_ne)).isBigO_one ℝ
  have hsmall_O : (fun lam ↦ ‖a₁₁ lam‖⁻¹ * ‖a₁₂ lam‖ * ‖a₂₁ lam‖) =O[𝓝[≠] (0 : ℂ)]
      fun lam ↦ ‖lam‖ := by
    simpa using (h11_norm_inv_O.mul h12_norm_O).mul h21_norm_O
  have hsmall : Tendsto (fun lam ↦ ‖a₁₁ lam‖⁻¹ * ‖a₁₂ lam‖ * ‖a₂₁ lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    hsmall_O.trans_tendsto tendsto_norm_zero
  have hreidx : ∀ lam : ℂ,
      (A_lam lam)⁻¹.reindex (finSplitEquiv hg1) (finSplitEquiv hg1) =
        (borderedMat (a₁₁ lam) (a₁₂ lam) (a₂₁ lam) (a₂₂ lam))⁻¹ := fun lam ↦ by
    rw [← inv_reindex_finSplitEquiv hg1, borderedMat_eq_reindex hg1]
  have hinv11 : (fun lam ↦ (A_lam lam)⁻¹ ⟨0, hg1⟩ ⟨0, hg1⟩ - a₀₀⁻¹) =O[𝓝[≠] (0 : ℂ)]
      fun lam ↦ ‖lam‖ := by
    have hstep := isBigO_inv_borderedMat₁₁_sub h22_lim hA0_unit h11_ne hsmall
    have hscale : (fun lam ↦ ‖a₁₁ lam‖⁻¹ ^ 2 * ‖a₁₂ lam‖ * ‖a₂₁ lam‖) =O[𝓝[≠] (0 : ℂ)]
        fun lam ↦ ‖lam‖ := by
      simpa [sq, mul_assoc] using
        (h11_norm_inv_O.mul h11_norm_inv_O).mul (h12_norm_O.mul h21_norm_O)
    have hsub := (hstep.trans hscale).add h11_inv_O
    refine hsub.congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
    dsimp only
    have heq : (borderedMat (a₁₁ lam) (a₁₂ lam) (a₂₁ lam) (a₂₂ lam))⁻¹ (Sum.inl 0) (Sum.inl 0) =
        (A_lam lam)⁻¹ ⟨0, hg1⟩ ⟨0, hg1⟩ := by
      rw [← hreidx lam]; simp [Matrix.reindex_apply]
    rw [heq]; ring
  have hinv12 : ∀ j : Fin (g - 1),
      (fun lam ↦ (A_lam lam)⁻¹ ⟨0, hg1⟩ ⟨j.val + 1, by omega⟩ +
        a₀₀⁻¹ * (nodalA0Col a ᵥ* A₀⁻¹) j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := fun j ↦ by
    have hstep := isBigO_inv_borderedMat₁₂_sub h22_lim hA0_unit h11_ne hsmall j
    have hscale : (fun lam ↦ ‖a₁₁ lam‖⁻¹ ^ 2 * ‖a₁₂ lam‖ ^ 2 * ‖a₂₁ lam‖) =O[𝓝[≠] (0 : ℂ)]
        fun lam ↦ ‖lam‖ := by
      simpa [sq, mul_assoc] using
        ((h11_norm_inv_O.mul h11_norm_inv_O).mul (h12_norm_O.mul h12_norm_O)).mul h21_norm_O
    have hvec_O : (fun lam ↦ (a₁₂ lam ᵥ* (a₂₂ lam)⁻¹) j - (nodalA0Col a ᵥ* A₀⁻¹) j)
        =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := by
      have heq : ∀ lam, (a₁₂ lam ᵥ* (a₂₂ lam)⁻¹) j - (nodalA0Col a ᵥ* A₀⁻¹) j =
          ∑ k : Fin (g - 1), (a₁₂ lam k * (a₂₂ lam)⁻¹ k j - nodalA0Col a k * A₀⁻¹ k j) := by
        intro lam; simp [Matrix.vecMul, dotProduct, Finset.sum_sub_distrib]
      simp_rw [heq]
      exact isBigO_fun_sum_nodal Finset.univ fun k _ ↦
        isBigO_mul_sub_of_isBigO tendsto_norm_zero (h12_O k) (h22_inv_O k j)
    have hprod_O := isBigO_mul_sub_of_isBigO tendsto_norm_zero h11_inv_O hvec_O
    refine ((hstep.trans hscale).sub hprod_O).congr' (Eventually.of_forall fun lam ↦ ?_)
      EventuallyEq.rfl
    dsimp only
    have heq : (borderedMat (a₁₁ lam) (a₁₂ lam) (a₂₁ lam) (a₂₂ lam))⁻¹ (Sum.inl 0) (Sum.inr j) =
        (A_lam lam)⁻¹ ⟨0, hg1⟩ ⟨j.val + 1, by omega⟩ := by
      rw [← hreidx lam]; simp [Matrix.reindex_apply]
    rw [heq]; ring
  have hinv21 : ∀ i : Fin (g - 1),
      (fun lam ↦ (A_lam lam)⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, hg1⟩) =O[𝓝[≠] (0 : ℂ)]
        fun lam ↦ ‖lam‖ := fun i ↦ by
    have hstep := isBigO_inv_borderedMat₂₁_sub h22_lim hA0_unit h11_ne hsmall i
    have hscale : (fun lam ↦ ‖a₁₁ lam‖⁻¹ ^ 2 * ‖a₁₂ lam‖ * ‖a₂₁ lam‖ ^ 2) =O[𝓝[≠] (0 : ℂ)]
        fun lam ↦ ‖lam‖ := by
      have hsq : (fun lam ↦ ‖a₂₁ lam‖ ^ 2) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := by
        simpa [sq] using (h21_norm_O.trans isBigO_norm_one).mul h21_norm_O
      simpa [sq, mul_assoc] using (h11_norm_inv_O.mul h11_norm_inv_O).mul (h12_norm_O.mul hsq)
    have hmulVec_O : (fun lam ↦ ((a₂₂ lam)⁻¹ *ᵥ a₂₁ lam) i) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := by
      have h22_inv_lim := tendsto_inv_of_tendsto h22_lim hA0_unit
      change (fun lam ↦ ∑ k : Fin (g - 1), (a₂₂ lam)⁻¹ i k * a₂₁ lam k) =O[𝓝[≠] (0 : ℂ)] _
      exact isBigO_fun_sum_nodal Finset.univ fun k _ ↦ by
        simpa using ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h22_inv_lim i) k).isBigO_one ℝ).mul
          (h21_O k)
    have hlead : (fun lam ↦ (a₁₁ lam)⁻¹ * ((a₂₂ lam)⁻¹ *ᵥ a₂₁ lam) i) =O[𝓝[≠] (0 : ℂ)]
        fun lam ↦ ‖lam‖ := by
      simpa using ((h11_lim.inv₀ ha00_ne).isBigO_one ℝ).mul hmulVec_O
    refine ((hstep.trans hscale).sub hlead).congr' (Eventually.of_forall fun lam ↦ ?_)
      EventuallyEq.rfl
    dsimp only
    have heq : (borderedMat (a₁₁ lam) (a₁₂ lam) (a₂₁ lam) (a₂₂ lam))⁻¹ (Sum.inr i) (Sum.inl 0) =
        (A_lam lam)⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, hg1⟩ := by
      rw [← hreidx lam]; simp [Matrix.reindex_apply]
    rw [heq]; ring
  have hinv22 : ∀ i j : Fin (g - 1),
      (fun lam ↦ (A_lam lam)⁻¹ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ - A₀⁻¹ i j)
        =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := fun i j ↦ by
    have hstep := isBigO_inv_borderedMat₂₂_sub h22_lim hA0_unit h11_ne hsmall i j
    refine ((hstep.trans hsmall_O).add (h22_inv_O i j)).congr'
      (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
    dsimp only
    have heq : (borderedMat (a₁₁ lam) (a₁₂ lam) (a₂₁ lam) (a₂₂ lam))⁻¹ (Sum.inr i) (Sum.inr j) =
        (A_lam lam)⁻¹ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by
      rw [← hreidx lam]; simp [Matrix.reindex_apply]
    rw [heq]; ring
  exact ⟨hinv11, hinv12, hinv21, hinv22⟩

end NodalHelpers

/-! ### 2. Normalized period matrix `Z_λ`, `Im Z_λ`, and `det (Im Z_λ)` -/

section NodalPeriodMatrix

/-- Entry `(0, 0)` of `Im Z_λ` blows up logarithmically:
`(Z_λ 0 0).im = (-Real.log ‖λ‖) / π + O(1)` uniformly as `λ → 0` (`λ ≠ 0`). -/
theorem isBigO_nodal_normalizedPeriodMatrix_00_im {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    (fun lam : ℂ ↦
        (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)
          ⟨0, by omega⟩ ⟨0, by omega⟩).im - (-Real.log ‖lam‖) / Real.pi) =O[𝓝[≠] (0 : ℂ)]
      fun _ : ℂ ↦ (1 : ℝ) := by
  obtain ⟨hinv11, hinv12, _, _⟩ := nodal_periodA_inv_asymp hg ha
  have hg1 : 1 ≤ g := by omega
  have hC0_ne : nodalLeadingConst a ≠ 0 := nodalLeadingConst_ne_zero ha
  let a₀₀ : ℂ := 2 * (Real.pi : ℂ) * Complex.I / nodalLeadingConst a
  have hprod_const : a₀₀⁻¹ * (2 / nodalLeadingConst a) = -(Complex.I / (Real.pi : ℂ)) := by
    dsimp only [a₀₀]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hC0_ne, hpi, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  have hB00 := isBigO_nodal_periodB_00 hg ha
  have hterm0 : (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨0, hg1⟩ *
        Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨0, hg1⟩ -
      (-(Complex.I / (Real.pi : ℂ))) * (Real.log ‖lam‖ : ℂ)) =O[𝓝[≠] (0 : ℂ)]
      fun _ : ℂ ↦ (1 : ℝ) := by
    let δA : ℂ → ℂ := fun lam ↦
      (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨0, hg1⟩ - a₀₀⁻¹
    let δB : ℂ → ℂ := fun lam ↦
      Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨0, hg1⟩ -
        (2 / nodalLeadingConst a) * (Real.log ‖lam‖ : ℂ)
    have h1 : (fun lam ↦ a₀₀⁻¹ * δB lam) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
      hB00.const_mul_left a₀₀⁻¹
    have h2 : (fun lam ↦ δA lam * ((2 / nodalLeadingConst a) * (Real.log ‖lam‖ : ℂ)))
        =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
      have hlog_O : (fun lam : ℂ ↦ (Real.log ‖lam‖ : ℂ)) =O[𝓝[≠] (0 : ℂ)]
          fun lam : ℂ ↦ -Real.log ‖lam‖ :=
        Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ by
          rw [one_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg])
      have hprod := (hinv11.mul (hlog_O.const_mul_left (2 / nodalLeadingConst a)))
      exact hprod.trans (tendsto_norm_mul_log_norm_zero.isBigO_one ℝ)
    have h3 : (fun lam ↦ δA lam * δB lam) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
      simpa only [mul_one] using (hinv11.trans isBigO_norm_one).mul hB00
    refine ((h1.add h2).add h3).congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
    dsimp only [δA, δB]; rw [← hprod_const]; ring
  have hsum_O : (fun lam : ℂ ↦
      ∑ k : Fin (g - 1),
        (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨k.val + 1, by omega⟩ *
          Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨k.val + 1, by omega⟩ ⟨0, hg1⟩)
      =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
    refine isBigO_fun_sum_nodal Finset.univ fun k _ ↦ ?_
    have hA_bdd : (fun lam : ℂ ↦
        (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨k.val + 1, by omega⟩)
        =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
      have hlim : Tendsto (fun lam : ℂ ↦
          (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨k.val + 1, by omega⟩)
          (𝓝[≠] (0 : ℂ)) (𝓝 (-(a₀₀⁻¹ * (nodalA0Col a ᵥ*
            (Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹) k))) := by
        have h0 : Tendsto (fun lam : ℂ ↦
            (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨k.val + 1, by omega⟩ +
              a₀₀⁻¹ * (nodalA0Col a ᵥ* (Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹) k)
            (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
          (hinv12 k).trans_tendsto tendsto_norm_zero
        simpa only [add_sub_cancel_right, zero_sub] using h0.sub_const
          (a₀₀⁻¹ * (nodalA0Col a ᵥ* (Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹) k)
      exact hlim.isBigO_one ℝ
    have hB_bdd := (tendsto_nodal_periodB_succ_zero hg ha k).isBigO_one ℝ
    simpa using hA_bdd.mul hB_bdd
  have hZ00_O : (fun lam : ℂ ↦
      Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨0, hg1⟩ -
        (-(Complex.I / (Real.pi : ℂ))) * (Real.log ‖lam‖ : ℂ)) =O[𝓝[≠] (0 : ℂ)]
      fun _ : ℂ ↦ (1 : ℝ) := by
    refine (hterm0.add hsum_O).congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [Hyperelliptic.normalizedPeriodMatrix_def, matrix_mul_apply_split hg1]; ring
  refine (isBigO_im_of_isBigO hZ00_O).congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Complex.sub_im]
  congr 1
  have him : ((-(Complex.I / (Real.pi : ℂ))) * (Real.log ‖lam‖ : ℂ)).im =
      (-Real.log ‖lam‖) / Real.pi := by
    rw [show -(Complex.I / (Real.pi : ℂ)) * (Real.log ‖lam‖ : ℂ) =
        Complex.I * (((-Real.log ‖lam‖) / Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.I_mul_im, Complex.ofReal_re]
  exact him

/-- Column `0`, rows `i + 1` of `Z_λ` converge to `(A₀⁻¹ *ᵥ nodalBColLimit a) i`. -/
theorem tendsto_nodal_normalizedPeriodMatrix_succ_zero {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) (i : Fin (g - 1)) :
    Tendsto (fun lam : ℂ ↦
        Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)
          ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ *ᵥ nodalBColLimit a) i)) := by
  obtain ⟨_, _, hinv21, hinv22⟩ := nodal_periodA_inv_asymp hg ha
  have hg1 : 1 ≤ g := by omega
  have hB00 := isBigO_nodal_periodB_00 hg ha
  have hterm0 : Tendsto (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, hg1⟩ *
        Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨0, hg1⟩) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hlog_O : (fun lam : ℂ ↦
        (2 / nodalLeadingConst a) * (Real.log ‖lam‖ : ℂ)) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ -Real.log ‖lam‖ :=
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ by
        rw [one_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_neg])).const_mul_left (2 / nodalLeadingConst a)
    have h1 : Tendsto (fun lam : ℂ ↦
        (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, hg1⟩ *
          ((2 / nodalLeadingConst a) * (Real.log ‖lam‖ : ℂ))) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      ((hinv21 i).mul hlog_O).trans_tendsto tendsto_norm_mul_log_norm_zero
    have h2 : Tendsto (fun lam : ℂ ↦
        (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, hg1⟩ *
          (Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨0, hg1⟩ -
            (2 / nodalLeadingConst a) * (Real.log ‖lam‖ : ℂ))) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      ((hinv21 i).mul hB00).trans_tendsto (by simpa using tendsto_norm_zero)
    have h12 : Tendsto (fun lam : ℂ ↦
        (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, hg1⟩ *
          Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨0, hg1⟩)
        (𝓝[≠] (0 : ℂ)) (𝓝 (0 + 0)) :=
      (h1.add h2).congr fun lam ↦ by ring
    rwa [add_zero] at h12
  have hsum : Tendsto (fun lam : ℂ ↦
      ∑ k : Fin (g - 1),
        (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ *
          Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨k.val + 1, by omega⟩ ⟨0, hg1⟩)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ *ᵥ nodalBColLimit a) i)) := by
    change Tendsto _ _ (𝓝 (∑ k : Fin (g - 1),
      (Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ i k * nodalBColLimit a k))
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hA_lim : Tendsto (fun lam : ℂ ↦
        (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩)
        (𝓝[≠] (0 : ℂ)) (𝓝 ((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ i k)) := by
      simpa using ((hinv22 i k).trans_tendsto tendsto_norm_zero).add_const
        ((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ i k)
    exact hA_lim.mul (tendsto_nodal_periodB_succ_zero hg ha k)
  have htot : Tendsto (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, hg1⟩ *
          Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨0, hg1⟩ +
        ∑ k : Fin (g - 1),
          (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩
              ⟨k.val + 1, by omega⟩ *
            Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨k.val + 1, by omega⟩ ⟨0, hg1⟩)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ *ᵥ nodalBColLimit a) i)) := by
    simpa only [zero_add] using hterm0.add hsum
  refine htot.congr fun lam ↦ ?_
  rw [Hyperelliptic.normalizedPeriodMatrix_def, matrix_mul_apply_split hg1]

/-- Row `0`, columns `m + 1` of `Z_λ` converge to `(A₀⁻¹ *ᵥ nodalBColLimit a) m` by symmetry of
`normalizedPeriodMatrix`. -/
theorem tendsto_nodal_normalizedPeriodMatrix_zero_succ {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) (m : Fin (g - 1)) :
    Tendsto (fun lam : ℂ ↦
        Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)
          ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ *ᵥ nodalBColLimit a) m)) := by
  refine (tendsto_nodal_normalizedPeriodMatrix_succ_zero hg ha m).congr' ?_
  filter_upwards [eventually_norm_pos_lt_one] with lam ⟨h0, h1⟩
  have hsym := Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero
    (isOrderedModuli_nodalRoots ha h0 h1)
  exact hsym.apply ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩

/-- Lower-right block of `Z_λ`:
`Z_λ (i + 1) (m + 1) = Z₀ i m + O(‖λ‖)` uniformly as `λ → 0` (`λ ≠ 0`). -/
theorem isBigO_nodal_normalizedPeriodMatrix_succ_succ {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) (i m : Fin (g - 1)) :
    (fun lam : ℂ ↦
        Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)
          ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a) i m) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ ‖lam‖ := by
  obtain ⟨_, _, hinv21, hinv22⟩ := nodal_periodA_inv_asymp hg ha
  have hg1 : 1 ≤ g := by omega
  have hB0m_bdd : (fun lam : ℂ ↦
      Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨m.val + 1, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    have hlim : Tendsto (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨m.val + 1, by omega⟩)
        (𝓝[≠] (0 : ℂ)) (𝓝 (nodalB0Row a m)) := by
      simpa using ((isBigO_nodal_periodB_zero_succ hg ha m).trans_tendsto
        tendsto_norm_zero).add_const (nodalB0Row a m)
    exact hlim.isBigO_one ℝ
  have hterm0 : (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, hg1⟩ *
        Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨m.val + 1, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    simpa using (hinv21 i).mul hB0m_bdd
  have hsum : (fun lam : ℂ ↦
      ∑ k : Fin (g - 1),
        ((Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩
            ⟨k.val + 1, by omega⟩ *
          Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨k.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        (Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ i k *
          Hyperelliptic.periodB 1 (nodalNormRoots a) k m)) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ ‖lam‖ :=
    isBigO_fun_sum_nodal Finset.univ fun k _ ↦
      isBigO_mul_sub_of_isBigO tendsto_norm_zero (hinv22 i k)
        (isBigO_nodal_periodB_succ_succ hg ha k m)
  refine (hterm0.add hsum).congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Hyperelliptic.normalizedPeriodMatrix_def, Hyperelliptic.normalizedPeriodMatrix_def,
    matrix_mul_apply_split hg1, Matrix.mul_apply, Finset.sum_sub_distrib]; ring

/-- Determinant asymptotic for `Im Z_λ`:
`det (Im Z_λ) = (-Real.log ‖λ‖ / π) * det (Im Z₀) + O(1)`. -/
theorem isBigO_nodal_det_im_normalizedPeriodMatrix {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    (fun lam : ℂ ↦
        ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)).map Complex.im).det -
          ((-Real.log ‖lam‖) / Real.pi) *
            ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)).map Complex.im).det)
      =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
  have hg1 : 1 ≤ g := by omega
  let L : ℂ → ℝ := fun lam ↦
    (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨0, hg1⟩).im
  let u : ℂ → (Fin (g - 1) → ℝ) := fun lam j ↦
    (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨j.val + 1, by omega⟩).im
  let V : ℂ → Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ := fun lam ↦
    Matrix.of fun i j ↦
      (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)
        ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩).im
  let u₀ : Fin (g - 1) → ℝ := fun j ↦
    (((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ *ᵥ nodalBColLimit a) j).im
  let V₀ : Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ :=
    (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)).map Complex.im
  have hV₀ : V₀.PosDef :=
    Hyperelliptic.posDef_im_normalizedPeriodMatrix one_ne_zero (isOrderedModuli_nodalNormRoots ha)
  have hVO_norm : ∀ i j : Fin (g - 1),
      (fun lam ↦ V lam i j - V₀ i j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := fun i j ↦ by
    simpa [V, V₀, Complex.sub_im] using
      isBigO_im_of_isBigO (isBigO_nodal_normalizedPeriodMatrix_succ_succ hg ha i j)
  have hV_lim : Tendsto V (𝓝[≠] (0 : ℂ)) (𝓝 V₀) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa using ((hVO_norm i j).trans_tendsto tendsto_norm_zero).add_const (V₀ i j)
  have hu_lim : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 u₀) :=
    tendsto_pi_nhds.mpr fun j ↦
      Complex.continuous_im.continuousAt.tendsto.comp
        (tendsto_nodal_normalizedPeriodMatrix_zero_succ hg ha j)
  have hL_O : (fun lam ↦ L lam - (-Real.log ‖lam‖) / Real.pi) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
    isBigO_nodal_normalizedPeriodMatrix_00_im hg ha
  have hL_top : Tendsto L (𝓝[≠] (0 : ℂ)) atTop := by
    obtain ⟨C, hC⟩ := hL_O.bound
    refine tendsto_atTop_mono' _ (hC.mono fun _ hlam ↦ ?_)
      ((tendsto_neg_log_norm_atTop_nodal.atTop_div_const Real.pi_pos).atTop_add
        (tendsto_const_nhds (x := -C)))
    simp only [Real.norm_eq_abs, norm_one, mul_one] at hlam; linarith [(abs_le.mp hlam).1]
  have hinv_le : (fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ (L lam)⁻¹ := by
    obtain ⟨C, hC⟩ := hL_O.bound
    refine Asymptotics.IsBigO.of_bound (2 / Real.pi) ?_
    have hbig_ev := tendsto_neg_log_norm_atTop_nodal.eventually_gt_atTop (2 * Real.pi * max C 0)
    filter_upwards [hC, hbig_ev] with lam hlam hbig
    simp only [Real.norm_eq_abs, norm_one, mul_one] at hlam
    have hlog_pos : 0 < -Real.log ‖lam‖ := lt_of_le_of_lt (by positivity) hbig
    have hhalf : max C 0 < (-Real.log ‖lam‖) / (2 * Real.pi) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : (-Real.log ‖lam‖) / Real.pi = 2 * ((-Real.log ‖lam‖) / (2 * Real.pi)) := by ring
    have hC_le : C ≤ (-Real.log ‖lam‖) / Real.pi := by linarith [le_max_right C 0]
    have hL_pos : 0 < L lam := by linarith [(abs_le.mp hlam).1, le_max_right C 0]
    have hL_le : L lam ≤ 2 * ((-Real.log ‖lam‖) / Real.pi) := by linarith [(abs_le.mp hlam).2]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hlog_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le),
      show (-Real.log ‖lam‖)⁻¹ = (2 / Real.pi) * (2 * ((-Real.log ‖lam‖) / Real.pi))⁻¹ by
        field_simp [Real.pi_pos.ne', hlog_pos.ne']]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hL_pos hL_le) (by positivity)
  have hdet_O := isBigO_det_borderedSymm_sub_of_log_blowup hV₀ hV_lim
    (fun i j ↦ ((hVO_norm i j).trans isBigO_norm_inv_log).trans hinv_le) hu_lim hL_top
  refine (hdet_O.add (hL_O.const_mul_left V₀.det)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_norm_pos_lt_one] with lam ⟨h0, h1⟩
  have hsym := (Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero
    (isOrderedModuli_nodalRoots ha h0 h1)).map Complex.im
  rw [← det_reindex_finSplitEquiv hg1, borderedSymm_eq_reindex hg1 hsym]
  simp only [L, u, V, V₀, Matrix.map_apply]; ring

/-- **Logarithmic Siegel determinant asymptotic (nodal branch of Theorem 1.5)**:
`log (det (Im Z_λ))⁻¹ = -log (-log ‖λ‖) + log (π / det (Im Z₀)) + O((log ‖λ‖)⁻¹)`. -/
theorem isBigO_nodal_log_inv_det_im_normalizedPeriodMatrix {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    (fun lam : ℂ ↦
        Real.log (((Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)).map
            Complex.im).det)⁻¹ -
          (-Real.log (-Real.log ‖lam‖) +
            Real.log (Real.pi /
              ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)).map
                Complex.im).det))) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹ := by
  have hg1 : 1 ≤ g := by omega
  let L : ℂ → ℝ := fun lam ↦
    (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨0, hg1⟩).im
  let u : ℂ → (Fin (g - 1) → ℝ) := fun lam j ↦
    (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam) ⟨0, hg1⟩ ⟨j.val + 1, by omega⟩).im
  let V : ℂ → Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ := fun lam ↦
    Matrix.of fun i j ↦
      (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)
        ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩).im
  let u₀ : Fin (g - 1) → ℝ := fun j ↦
    (((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ *ᵥ nodalBColLimit a) j).im
  let V₀ : Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ :=
    (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)).map Complex.im
  have hV₀ : V₀.PosDef :=
    Hyperelliptic.posDef_im_normalizedPeriodMatrix one_ne_zero (isOrderedModuli_nodalNormRoots ha)
  have hVO_norm : ∀ i j : Fin (g - 1),
      (fun lam ↦ V lam i j - V₀ i j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ := fun i j ↦ by
    simpa [V, V₀, Complex.sub_im] using
      isBigO_im_of_isBigO (isBigO_nodal_normalizedPeriodMatrix_succ_succ hg ha i j)
  have hV_lim : Tendsto V (𝓝[≠] (0 : ℂ)) (𝓝 V₀) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa using ((hVO_norm i j).trans_tendsto tendsto_norm_zero).add_const (V₀ i j)
  have hu_lim : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 u₀) :=
    tendsto_pi_nhds.mpr fun j ↦
      Complex.continuous_im.continuousAt.tendsto.comp
        (tendsto_nodal_normalizedPeriodMatrix_zero_succ hg ha j)
  have hbase := isBigO_log_inv_det_borderedSymm_log_blowup hV₀ hV_lim
    (fun i j ↦ (hVO_norm i j).trans isBigO_norm_inv_log) hu_lim
    (isBigO_nodal_normalizedPeriodMatrix_00_im hg ha)
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_norm_pos_lt_one] with lam ⟨h0, h1⟩
  have hsym := (Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero
    (isOrderedModuli_nodalRoots ha h0 h1)).map Complex.im
  rw [← det_reindex_finSplitEquiv hg1, borderedSymm_eq_reindex hg1 hsym]
  simp only [u, V, V₀, Matrix.map_apply]

end NodalPeriodMatrix

/-! ### 3. Theorem 1.1: Bergman kernel convergence and asymptotics -/

section NodalBergmanKernel

/-- Limiting imaginary off-diagonal period column vector `u₀ = Im (A₀⁻¹ b_lim)` of the nodal
period matrix `Im Z_λ`. -/
def nodalImColVec {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : Fin (g - 1) → ℝ :=
  fun i ↦ (((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ *ᵥ nodalBColLimit a) i).im

theorem nodalImColVec_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (i : Fin (g - 1)) :
    nodalImColVec a i =
      (((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ *ᵥ nodalBColLimit a) i).im := rfl

/-- Schur-complement weight vector `q = (Im Z₀)⁻¹ *ᵥ u₀` governing the `(-Real.log ‖λ‖)⁻¹`
coefficient in Theorem 1.1. -/
def nodalSchurWeight {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : Fin (g - 1) → ℝ :=
  ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)).map Complex.im)⁻¹ *ᵥ
    nodalImColVec a

theorem nodalSchurWeight_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    nodalSchurWeight a =
      ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)).map Complex.im)⁻¹ *ᵥ
        nodalImColVec a := rfl

/-- Exact `(-Real.log ‖λ‖)⁻¹` asymptotic coefficient of `log B_λ(z) - log B_0(z)` for the
genuine Bergman kernel `Hyperelliptic.bergmanKernelZ` in Theorem 1.1. -/
def nodalGenuineAsympCoeff {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (z : ℂ) : ℝ :=
  let A₀ := Hyperelliptic.periodA 1 (nodalNormRoots a)
  let Z₀ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)
  let w : Fin (g - 1) → ℂ := A₀⁻¹ *ᵥ (fun i : Fin (g - 1) ↦ (z ^ 2) ^ (i.val + 1))
  let w₀ : ℂ := (nodalLeadingConst a / (2 * (Real.pi : ℂ) * Complex.I)) *
    (1 - ∑ m : Fin (g - 1), nodalA0Col a m * w m)
  let q := nodalSchurWeight a
  Real.pi * ‖w₀ - ∑ i : Fin (g - 1), (q i : ℂ) * w i‖ ^ 2 / Matrix.siegelQuadForm Z₀ w

theorem nodalGenuineAsympCoeff_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (z : ℂ) :
    nodalGenuineAsympCoeff a z =
      let A₀ := Hyperelliptic.periodA 1 (nodalNormRoots a)
      let Z₀ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)
      let w : Fin (g - 1) → ℂ := A₀⁻¹ *ᵥ (fun i : Fin (g - 1) ↦ (z ^ 2) ^ (i.val + 1))
      let w₀ : ℂ := (nodalLeadingConst a / (2 * (Real.pi : ℂ) * Complex.I)) *
        (1 - ∑ m : Fin (g - 1), nodalA0Col a m * w m)
      let q := nodalSchurWeight a
      Real.pi * ‖w₀ - ∑ i : Fin (g - 1), (q i : ℂ) * w i‖ ^ 2 / Matrix.siegelQuadForm Z₀ w := rfl

/-- Exact `(-Real.log ‖λ‖)⁻¹` asymptotic coefficient of `log B_λ(z) - log B_0(z)` for the paper's
unnormalized period-matrix kernel `paperBergmanKernelZ`, exposing the exact repaired Schur-squared
numerator `‖1 - ∑ q_i z^{2i+2}‖²` in Theorem 1.1. -/
def nodalPaperAsympCoeff {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (z : ℂ) : ℝ :=
  let Z₀ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)
  let w : Fin (g - 1) → ℂ := fun i : Fin (g - 1) ↦ (z ^ 2) ^ (i.val + 1)
  let q := nodalSchurWeight a
  Real.pi * ‖(1 : ℂ) - ∑ i : Fin (g - 1), (q i : ℂ) * w i‖ ^ 2 / Matrix.siegelQuadForm Z₀ w

theorem nodalPaperAsympCoeff_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (z : ℂ) :
    nodalPaperAsympCoeff a z =
      let Z₀ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)
      let w : Fin (g - 1) → ℂ := fun i : Fin (g - 1) ↦ (z ^ 2) ^ (i.val + 1)
      let q := nodalSchurWeight a
      Real.pi * ‖(1 : ℂ) - ∑ i : Fin (g - 1), (q i : ℂ) * w i‖ ^ 2 /
        Matrix.siegelQuadForm Z₀ w := rfl

private lemma evalPoly_nodalNormRoots_ne_zero {g : ℕ} {a : Fin (2 * g - 2) → ℂ} {z : ℂ}
    (hz1 : z ^ 2 ≠ 1) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Hyperelliptic.evalPoly 1 (nodalNormRoots a) (z ^ 2) ≠ 0 := by
  rw [evalPoly_nodalNormRoots]
  exact mul_ne_zero (sub_ne_zero.mpr hz1) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)

private lemma log_norm_sq_sub_lam_isLittleO {z : ℂ} (hz : z ≠ 0) :
    (fun lam : ℂ ↦ Real.log ‖z ^ 2 - lam‖ - Real.log ‖z ^ 2‖) =o[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hz2_pos : 0 < ‖z ^ 2‖ := norm_pos_iff.mpr hz2
  let r : ℂ → ℝ := fun lam ↦ ‖1 - lam / z ^ 2‖ - 1
  have hr_O : r =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ :=
    Asymptotics.IsBigO.of_bound ‖z ^ 2‖⁻¹ (Eventually.of_forall fun lam ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg lam)]
      have h1 := abs_norm_sub_norm_le (1 - lam / z ^ 2) 1
      rw [norm_one, sub_sub_cancel_left, norm_neg, norm_div] at h1
      simpa [r, div_eq_inv_mul] using h1)
  have hr_lim : Tendsto r (𝓝[≠] (0 : ℂ)) (𝓝 0) := hr_O.trans_tendsto tendsto_norm_zero
  have hlog_O : (fun lam : ℂ ↦ Real.log (1 + r lam)) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    have hev : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), |r lam| ≤ 1 / 2 :=
      (hr_lim.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun _ h ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using h
    exact (Asymptotics.IsBigO.of_bound 2 (hev.mono fun lam h ↦ by
      simpa [Real.norm_eq_abs] using abs_log_one_add_le h)).trans hr_O
  have hcongr : (fun lam : ℂ ↦ Real.log ‖z ^ 2 - lam‖ - Real.log ‖z ^ 2‖) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ Real.log (1 + r lam) := by
    filter_upwards
      [hr_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with lam hball
    have h1r_pos : 0 < 1 + r lam := by
      have habs : |r lam| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hball
      linarith [(abs_lt.mp habs).1]
    have hfac : ‖z ^ 2 - lam‖ = ‖z ^ 2‖ * (1 + r lam) := by
      dsimp only [r]
      rw [add_sub_cancel, ← norm_mul, mul_sub, mul_one, mul_div_cancel₀ _ hz2]
    rw [hfac, Real.log_mul hz2_pos.ne' h1r_pos.ne']; ring
  have hrpow : (fun lam : ℂ ↦ ‖lam‖) =o[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ :=
    (isLittleO_rpow_inv_log one_pos).congr'
      (Eventually.of_forall fun lam ↦ Real.rpow_one ‖lam‖) EventuallyEq.rfl
  exact (hlog_O.congr' hcongr.symm EventuallyEq.rfl).trans_isLittleO hrpow

private lemma nodal_log_bergmanKernelZ_master {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k)
    {v : ℂ → (Fin g → ℂ)} {w₀_lim : ℂ} {w_lim : Fin (g - 1) → ℂ}
    (hv0 : Tendsto (fun lam ↦ v lam ⟨0, by omega⟩) (𝓝[≠] (0 : ℂ)) (𝓝 w₀_lim))
    (hvw : ∀ i : Fin (g - 1),
      (fun lam ↦ v lam ⟨i.val + 1, by omega⟩ - w_lim i) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖)
    (hw_ne : w_lim ≠ 0) :
    let Z_lam := fun lam ↦ Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)
    let Z₀ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)
    let coeff := Real.pi *
      ‖w₀_lim - ∑ i : Fin (g - 1), (nodalSchurWeight a i : ℂ) * w_lim i‖ ^ 2 /
        Matrix.siegelQuadForm Z₀ w_lim
    (fun lam : ℂ ↦
      Real.log (4 * ‖z‖ ^ 2 * Matrix.siegelQuadForm (Z_lam lam) (v lam) /
          ‖Hyperelliptic.evalPoly 1 (nodalRoots a lam) (z ^ 2)‖) -
        Real.log (4 * ‖z‖ ^ 2 * Matrix.siegelQuadForm Z₀ w_lim /
          (‖z‖ ^ 4 * ‖Hyperelliptic.evalPoly 1 (nodalNormRoots a) (z ^ 2)‖)) -
        coeff / (-Real.log ‖lam‖)) =o[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
  intro Z_lam Z₀ coeff
  have hg1 : 1 ≤ g := by omega
  let L : ℂ → ℝ := fun lam ↦ (Z_lam lam ⟨0, hg1⟩ ⟨0, hg1⟩).im
  let u : ℂ → (Fin (g - 1) → ℝ) := fun lam j ↦ (Z_lam lam ⟨0, hg1⟩ ⟨j.val + 1, by omega⟩).im
  let V : ℂ → Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ := fun lam ↦
    Matrix.of fun i j ↦ (Z_lam lam ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩).im
  let V₀ : Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ := Z₀.map Complex.im
  have hV₀ : V₀.PosDef :=
    Hyperelliptic.posDef_im_normalizedPeriodMatrix one_ne_zero (isOrderedModuli_nodalNormRoots ha)
  have hsymm : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), (V lam).IsSymm := by
    filter_upwards [eventually_norm_pos_lt_one] with lam ⟨h0, h1⟩
    have hZsym := Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero
      (isOrderedModuli_nodalRoots ha h0 h1)
    ext i j
    exact congrArg Complex.im (hZsym.apply ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
  have hVO : ∀ i j : Fin (g - 1),
      (fun lam ↦ V lam i j - V₀ i j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ ^ (1 : ℝ) := fun i j ↦ by
    simpa [V, V₀, Complex.sub_im, Real.rpow_one] using
      isBigO_im_of_isBigO (isBigO_nodal_normalizedPeriodMatrix_succ_succ hg ha i j)
  have hu_lim : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 (nodalImColVec a)) :=
    tendsto_pi_nhds.mpr fun j ↦
      Complex.continuous_im.continuousAt.tendsto.comp
        (tendsto_nodal_normalizedPeriodMatrix_zero_succ hg ha j)
  have hquad_o := isLittleO_log_inv_borderedSymm_quadForm_complex_log_blowup
    (L := L) (u := u) (V := V) (u₀ := nodalImColVec a) (V₀ := V₀)
    (w₀ := fun lam ↦ v lam ⟨0, hg1⟩)
    (w := fun lam i ↦ v lam ⟨i.val + 1, by omega⟩)
    (w₀_lim := w₀_lim) (w_lim := w_lim) (α := 1) one_pos hV₀ hsymm hVO hu_lim
    (isBigO_nodal_normalizedPeriodMatrix_00_im hg ha) hv0
    (fun i ↦ by simpa [Real.rpow_one] using hvw i) hw_ne
  have hlog_poly_o := log_norm_sq_sub_lam_isLittleO hz
  have hf0_ne : Hyperelliptic.evalPoly 1 (nodalNormRoots a) (z ^ 2) ≠ 0 :=
    evalPoly_nodalNormRoots_ne_zero hz1 hza
  have hQ0_pos : 0 < Matrix.siegelQuadForm Z₀ w_lim :=
    Matrix.siegelQuadForm_pos
      (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero
        (isOrderedModuli_nodalNormRoots ha)) hw_ne
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hv_ne_ev : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), v lam ≠ 0 := by
    have ⟨i₀, hi₀⟩ : ∃ i : Fin (g - 1), w_lim i ≠ 0 := Function.ne_iff.mp hw_ne
    have hlim_i₀ : Tendsto (fun lam ↦ v lam ⟨i₀.val + 1, by omega⟩) (𝓝[≠] (0 : ℂ))
        (𝓝 (w_lim i₀)) := by
      simpa using ((hvw i₀).trans_tendsto tendsto_norm_zero).add_const (w_lim i₀)
    exact (hlim_i₀.eventually (isOpen_ne.mem_nhds hi₀)).mono fun lam hne hv0' ↦
      hne (by rw [hv0']; rfl)
  have hz2_sub_ne_ev : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), z ^ 2 - lam ≠ 0 := by
    have hlim : Tendsto (fun lam : ℂ ↦ z ^ 2 - lam) (𝓝[≠] (0 : ℂ)) (𝓝 (z ^ 2)) := by
      simpa using tendsto_const_nhds.sub
        (continuous_id.tendsto (0 : ℂ) |>.mono_left nhdsWithin_le_nhds)
    exact hlim.eventually (isOpen_ne.mem_nhds hz2_ne)
  refine (hquad_o.sub hlog_poly_o).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_norm_pos_lt_one, hv_ne_ev, hz2_sub_ne_ev] with lam ⟨h0, h1⟩ hvne hzsub
  dsimp only
  have hZlam_sh := Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero
    (isOrderedModuli_nodalRoots ha h0 h1)
  have hQlam_pos : 0 < Matrix.siegelQuadForm (Z_lam lam) (v lam) :=
    Matrix.siegelQuadForm_pos hZlam_sh hvne
  have hpoly_eq : Hyperelliptic.evalPoly 1 (nodalRoots a lam) (z ^ 2) =
      z ^ 2 * (z ^ 2 - lam) * Hyperelliptic.evalPoly 1 (nodalNormRoots a) (z ^ 2) := by
    rw [evalPoly_nodalRoots hg1, evalPoly_nodalNormRoots]; ring
  have hreidx_Q : Matrix.siegelQuadForm (Z_lam lam) (v lam) =
      ((star (Sum.elim (fun _ : Fin 1 ↦ v lam ⟨0, hg1⟩)
          (fun i : Fin (g - 1) ↦ v lam ⟨i.val + 1, by omega⟩))) ⬝ᵥ
        ((Matrix.borderedSymm (L lam) (u lam) (V lam))⁻¹.map Complex.ofReal *ᵥ
          Sum.elim (fun _ : Fin 1 ↦ v lam ⟨0, hg1⟩)
            (fun i : Fin (g - 1) ↦ v lam ⟨i.val + 1, by omega⟩))).re := by
    rw [siegelQuadForm_reindex_finSplitEquiv hg1]
    have hsym := (Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero
      (isOrderedModuli_nodalRoots ha h0 h1)).map Complex.im
    rw [borderedSymm_eq_reindex hg1 hsym]
    have hv_eq : v lam ∘ (finSplitEquiv hg1).symm =
        Sum.elim (fun _ : Fin 1 ↦ v lam ⟨0, hg1⟩)
          (fun i : Fin (g - 1) ↦ v lam ⟨i.val + 1, by omega⟩) := by
      ext (i | j)
      · fin_cases i; rfl
      · rfl
    rw [hv_eq]
    simp only [L, u, V, Z_lam, Matrix.map_apply]
  have hQ0_re : ((star w_lim) ⬝ᵥ (V₀⁻¹.map Complex.ofReal *ᵥ w_lim)).re =
      Matrix.siegelQuadForm Z₀ w_lim := by rw [Matrix.siegelQuadForm_def]
  have hschur_eq : V₀⁻¹ *ᵥ nodalImColVec a = nodalSchurWeight a := rfl
  have hnum_pos : 0 < 4 * ‖z‖ ^ 2 := by positivity
  have hf0_pos : 0 < ‖Hyperelliptic.evalPoly 1 (nodalNormRoots a) (z ^ 2)‖ :=
    norm_pos_iff.mpr hf0_ne
  have hzsub_pos : 0 < ‖z ^ 2 - lam‖ := norm_pos_iff.mpr hzsub
  have hz2_norm : ‖z ^ 2‖ = ‖z‖ ^ 2 := norm_pow z 2
  have hnorm_poly : ‖Hyperelliptic.evalPoly 1 (nodalRoots a lam) (z ^ 2)‖ =
      ‖z ^ 2‖ * ‖z ^ 2 - lam‖ * ‖Hyperelliptic.evalPoly 1 (nodalNormRoots a) (z ^ 2)‖ := by
    rw [hpoly_eq, norm_mul, norm_mul]
  have hz4_eq : ‖z‖ ^ 4 = ‖z ^ 2‖ * ‖z ^ 2‖ := by rw [hz2_norm]; ring
  rw [← hreidx_Q, hQ0_re, hschur_eq, hnorm_poly, hz4_eq,
    Real.log_div (mul_pos hnum_pos hQlam_pos).ne'
      (mul_pos (mul_pos (norm_pos_iff.mpr hz2_ne) hzsub_pos) hf0_pos).ne',
    Real.log_div (mul_pos hnum_pos hQ0_pos).ne'
      (mul_pos (mul_pos (norm_pos_iff.mpr hz2_ne) (norm_pos_iff.mpr hz2_ne)) hf0_pos).ne',
    Real.log_mul hnum_pos.ne' hQlam_pos.ne',
    Real.log_mul hnum_pos.ne' hQ0_pos.ne',
    Real.log_mul (mul_pos (norm_pos_iff.mpr hz2_ne) hzsub_pos).ne' hf0_pos.ne',
    Real.log_mul (norm_pos_iff.mpr hz2_ne).ne' hzsub_pos.ne',
    Real.log_mul (mul_pos (norm_pos_iff.mpr hz2_ne) (norm_pos_iff.mpr hz2_ne)).ne' hf0_pos.ne',
    Real.log_mul (norm_pos_iff.mpr hz2_ne).ne' (norm_pos_iff.mpr hz2_ne).ne']
  dsimp only [coeff]; ring

private lemma tendsto_mul_neg_log_of_isLittleO {f : ℂ → ℝ} {c : ℝ}
    (h : (fun lam : ℂ ↦ f lam - c / (-Real.log ‖lam‖)) =o[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹) :
    Tendsto (fun lam : ℂ ↦ (-Real.log ‖lam‖) * f lam) (𝓝[≠] (0 : ℂ)) (𝓝 c) := by
  have hzero : Tendsto (fun lam : ℂ ↦ (-Real.log ‖lam‖) * f lam - c) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    refine h.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [tendsto_neg_log_norm_atTop_nodal.eventually_gt_atTop 0] with lam hpos
    have hlog_ne : Real.log ‖lam‖ ≠ 0 := by linarith
    rw [div_inv_eq_mul]; field_simp [hpos.ne', hlog_ne]; ring
  simpa using hzero.add_const c

private lemma tendsto_of_log_isLittleO {K : ℂ → ℝ} {K₀ c : ℝ} (hK₀ : 0 < K₀)
    (hKpos : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), 0 < K lam)
    (h : (fun lam : ℂ ↦ Real.log (K lam) - Real.log K₀ - c / (-Real.log ‖lam‖)) =o[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹) :
    Tendsto K (𝓝[≠] (0 : ℂ)) (𝓝 K₀) := by
  have hinv0 : Tendsto (fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_neg_log_norm_atTop_nodal
  have hdiff0 : Tendsto (fun lam : ℂ ↦ Real.log (K lam) - Real.log K₀) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h1 := h.trans_tendsto hinv0
    have h2 : Tendsto (fun lam : ℂ ↦ c / (-Real.log ‖lam‖)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv0.const_mul c
    simpa using (h1.add h2).congr fun lam ↦ by ring
  have hlog : Tendsto (fun lam : ℂ ↦ Real.log (K lam)) (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log K₀)) := by
    simpa using hdiff0.add_const (Real.log K₀)
  have hexp : Tendsto (fun lam : ℂ ↦ Real.exp (Real.log (K lam))) (𝓝[≠] (0 : ℂ))
      (𝓝 (Real.exp (Real.log K₀))) :=
    (Real.continuous_exp.tendsto _).comp hlog
  rw [Real.exp_log hK₀] at hexp
  exact hexp.congr' (hKpos.mono fun lam hpos ↦ Real.exp_log hpos)

private lemma nodal_log_bergmanKernelZ_isLittleO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
        Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z) -
          Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z) -
          nodalGenuineAsympCoeff a z / (-Real.log ‖lam‖)) =o[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
  obtain ⟨hinv11, hinv12, hinv21, hinv22⟩ := nodal_periodA_inv_asymp hg ha
  have hg1 : 1 ≤ g := by omega
  let A₀ := Hyperelliptic.periodA 1 (nodalNormRoots a)
  let Z₀ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)
  let a₀₀ : ℂ := 2 * (Real.pi : ℂ) * Complex.I / nodalLeadingConst a
  let v : ℂ → (Fin g → ℂ) := fun lam ↦
    (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ *ᵥ Hyperelliptic.monomialVec g (z ^ 2)
  let u_vec : Fin (g - 1) → ℂ := fun i ↦ (z ^ 2) ^ (i.val + 1)
  let w_lim : Fin (g - 1) → ℂ := A₀⁻¹ *ᵥ u_vec
  let w₀_lim : ℂ := (nodalLeadingConst a / (2 * (Real.pi : ℂ) * Complex.I)) *
    (1 - ∑ m : Fin (g - 1), nodalA0Col a m * w_lim m)
  have hinv_a00 : a₀₀⁻¹ = nodalLeadingConst a / (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp only [a₀₀]; rw [inv_div]
  have hv0 : Tendsto (fun lam ↦ v lam ⟨0, hg1⟩) (𝓝[≠] (0 : ℂ)) (𝓝 w₀_lim) := by
    have h0 : Tendsto (fun lam ↦ (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨0, hg1⟩)
        (𝓝[≠] (0 : ℂ)) (𝓝 a₀₀⁻¹) := by
      have h0' : Tendsto (fun lam ↦
          (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨0, hg1⟩ - a₀₀⁻¹)
          (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
        hinv11.trans_tendsto tendsto_norm_zero
      simpa only [sub_add_cancel, zero_add] using h0'.add_const a₀₀⁻¹
    have hsum : Tendsto (fun lam ↦
        ∑ m : Fin (g - 1),
          (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨m.val + 1, by omega⟩ *
            (z ^ 2) ^ (m.val + 1)) (𝓝[≠] (0 : ℂ))
        (𝓝 (∑ m : Fin (g - 1), (-(a₀₀⁻¹ * (nodalA0Col a ᵥ* A₀⁻¹) m)) * (z ^ 2) ^ (m.val + 1))) :=
      tendsto_finsetSum _ fun m _ ↦ by
        have hm : Tendsto (fun lam ↦
            (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨m.val + 1, by omega⟩)
            (𝓝[≠] (0 : ℂ)) (𝓝 (-(a₀₀⁻¹ * (nodalA0Col a ᵥ* A₀⁻¹) m))) := by
          have hm0 : Tendsto (fun lam ↦
              (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨0, hg1⟩ ⟨m.val + 1, by omega⟩ +
                a₀₀⁻¹ * (nodalA0Col a ᵥ* A₀⁻¹) m) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
            (hinv12 m).trans_tendsto tendsto_norm_zero
          simpa only [add_sub_cancel_right, zero_sub] using
            hm0.sub_const (a₀₀⁻¹ * (nodalA0Col a ᵥ* A₀⁻¹) m)
        exact hm.mul tendsto_const_nhds
    have hcomb := h0.add hsum
    have hlim_eq : a₀₀⁻¹ +
        ∑ m : Fin (g - 1), (-(a₀₀⁻¹ * (nodalA0Col a ᵥ* A₀⁻¹) m)) * (z ^ 2) ^ (m.val + 1) =
        w₀_lim := by
      have hdot : ∑ m : Fin (g - 1), (nodalA0Col a ᵥ* A₀⁻¹) m * u_vec m =
          ∑ m : Fin (g - 1), nodalA0Col a m * w_lim m := by
        simpa [dotProduct, w_lim] using (Matrix.dotProduct_mulVec (nodalA0Col a) A₀⁻¹ u_vec).symm
      calc a₀₀⁻¹ + ∑ m : Fin (g - 1), (-(a₀₀⁻¹ * (nodalA0Col a ᵥ* A₀⁻¹) m)) * u_vec m
          = a₀₀⁻¹ * (1 - ∑ m : Fin (g - 1), (nodalA0Col a ᵥ* A₀⁻¹) m * u_vec m) := by
            rw [mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = w₀_lim := by rw [hdot, hinv_a00]
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun lam ↦ ?_
    dsimp only [v]; rw [mulVec_apply_split hg1]
    simp [Hyperelliptic.monomialVec_apply]
  have hvw : ∀ i : Fin (g - 1),
      (fun lam ↦ v lam ⟨i.val + 1, by omega⟩ - w_lim i) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
    fun i ↦ by
      have hsum : (fun lam ↦ ∑ m : Fin (g - 1),
          ((Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ ⟨i.val + 1, by omega⟩
              ⟨m.val + 1, by omega⟩ - A₀⁻¹ i m) * u_vec m) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
        isBigO_fun_sum_nodal Finset.univ fun m _ ↦ by
          simpa [mul_comm] using (hinv22 i m).const_mul_left (u_vec m)
      refine ((hinv21 i).add hsum).congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
      dsimp only [v, w_lim, u_vec]
      rw [mulVec_apply_split hg1, Matrix.mulVec, dotProduct]
      simp only [Hyperelliptic.monomialVec_apply, pow_zero, mul_one,
        sub_mul, Finset.sum_sub_distrib]
      ring
  have hw_smul : w_lim = (z ^ 2) • (A₀⁻¹ *ᵥ Hyperelliptic.monomialVec (g - 1) (z ^ 2)) := by
    have hu_eq : u_vec = (z ^ 2) • Hyperelliptic.monomialVec (g - 1) (z ^ 2) := by
      ext i; simp [u_vec, Hyperelliptic.monomialVec_apply, pow_succ']
    rw [show w_lim = A₀⁻¹ *ᵥ u_vec from rfl, hu_eq, Matrix.mulVec_smul]
  have hw_ne : w_lim ≠ 0 := by
    rw [hw_smul]
    refine smul_ne_zero (pow_ne_zero 2 hz) ?_
    intro h0
    have hA0_unit := Hyperelliptic.isUnit_det_periodA one_ne_zero
      (isOrderedModuli_nodalNormRoots ha)
    have hmul : A₀ *ᵥ (A₀⁻¹ *ᵥ Hyperelliptic.monomialVec (g - 1) (z ^ 2)) = 0 := by
      rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA0_unit, Matrix.one_mulVec] at hmul
    exact Hyperelliptic.monomialVec_ne_zero (by omega : 1 ≤ g - 1) (z ^ 2) hmul
  have hmaster := nodal_log_bergmanKernelZ_master hg ha hz hz1 hza hv0 hvw hw_ne
  have hB0_eq :
      Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z =
        4 * ‖z‖ ^ 2 * Matrix.siegelQuadForm Z₀ w_lim /
          (‖z‖ ^ 4 * ‖Hyperelliptic.evalPoly 1 (nodalNormRoots a) (z ^ 2)‖) := by
    rw [Hyperelliptic.bergmanKernelZ_eq_siegelQuadForm one_ne_zero
      (isOrderedModuli_nodalNormRoots ha),
      hw_smul, Matrix.siegelQuadForm_smul, norm_pow]
    have hzn4 : ‖z‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hz)
    have hsq : (‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 4 := by ring
    rw [hsq]; dsimp only [Z₀, A₀]; field_simp [hzn4]
  refine hmaster.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_norm_pos_lt_one] with lam ⟨h0, h1⟩
  rw [Hyperelliptic.bergmanKernelZ_eq_siegelQuadForm one_ne_zero
    (isOrderedModuli_nodalRoots ha h0 h1), hB0_eq]
  rfl

private lemma nodal_log_paperBergmanKernelZ_isLittleO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
        Real.log (paperBergmanKernelZ
            (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam))
            (Hyperelliptic.evalPoly 1 (nodalRoots a lam)) z) -
          Real.log (paperBergmanKernelZ
            (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a))
            (Hyperelliptic.evalPoly 1 (nodalNormRoots a)) z) -
          nodalPaperAsympCoeff a z / (-Real.log ‖lam‖)) =o[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
  have hg1 : 1 ≤ g := by omega
  let Z₀ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)
  let v : ℂ → (Fin g → ℂ) := fun _ ↦ Hyperelliptic.monomialVec g (z ^ 2)
  let w_lim : Fin (g - 1) → ℂ := fun i ↦ (z ^ 2) ^ (i.val + 1)
  have hv0 : Tendsto (fun lam ↦ v lam ⟨0, hg1⟩) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    simp [v, Hyperelliptic.monomialVec_apply]
  have hvw : ∀ i : Fin (g - 1),
      (fun lam ↦ v lam ⟨i.val + 1, by omega⟩ - w_lim i) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ ‖lam‖ :=
    fun i ↦ by
      simp [v, w_lim, Hyperelliptic.monomialVec_apply, Asymptotics.isBigO_zero]
  have hw_smul : w_lim = (z ^ 2) • Hyperelliptic.monomialVec (g - 1) (z ^ 2) := by
    ext i; simp [w_lim, Hyperelliptic.monomialVec_apply, pow_succ']
  have hw_ne : w_lim ≠ 0 := by
    rw [hw_smul]
    exact smul_ne_zero (pow_ne_zero 2 hz) (Hyperelliptic.monomialVec_ne_zero (by omega) (z ^ 2))
  have hmaster := nodal_log_bergmanKernelZ_master hg ha hz hz1 hza hv0 hvw hw_ne
  have hP0_eq :
      paperBergmanKernelZ Z₀ (Hyperelliptic.evalPoly 1 (nodalNormRoots a)) z =
        4 * ‖z‖ ^ 2 * Matrix.siegelQuadForm Z₀ w_lim /
          (‖z‖ ^ 4 * ‖Hyperelliptic.evalPoly 1 (nodalNormRoots a) (z ^ 2)‖) := by
    rw [paperBergmanKernelZ_def, hw_smul, Matrix.siegelQuadForm_smul, norm_pow]
    have hzn4 : ‖z‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hz)
    have hsq : (‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 4 := by ring
    rw [hsq]; field_simp [hzn4]
  refine hmaster.congr' (Eventually.of_forall fun lam ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hP0_eq, paperBergmanKernelZ_def]; rfl

/-- **Theorem 1.1(i) — Genuine Bergman kernel convergence**:
as `λ → 0` (`λ ≠ 0`),
`bergmanKernelZ 1 (nodalRoots a lam) z → bergmanKernelZ 1 (nodalNormRoots a) z`
away from the branch points `{0, 1, a_k}`. -/
theorem nodal_bergmanKernelZ_tendsto {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦ Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z)
      (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z)) := by
  have hord0 := isOrderedModuli_nodalNormRoots ha
  have hf0_ne := evalPoly_nodalNormRoots_ne_zero hz1 hza
  have hB0_pos : 0 < Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z := by
    rw [Hyperelliptic.bergmanKernelZ_eq_siegelQuadForm one_ne_zero hord0]
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hA0_unit := Hyperelliptic.isUnit_det_periodA one_ne_zero hord0
    have hv_ne : (Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ *ᵥ
        Hyperelliptic.monomialVec (g - 1) (z ^ 2) ≠ 0 := fun h0 ↦ by
      have hmul : Hyperelliptic.periodA 1 (nodalNormRoots a) *ᵥ
          ((Hyperelliptic.periodA 1 (nodalNormRoots a))⁻¹ *ᵥ
            Hyperelliptic.monomialVec (g - 1) (z ^ 2)) = 0 := by
        rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA0_unit, Matrix.one_mulVec] at hmul
      exact Hyperelliptic.monomialVec_ne_zero (by omega) (z ^ 2) hmul
    exact div_pos (mul_pos (by positivity)
      (Matrix.siegelQuadForm_pos
        (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord0) hv_ne))
      (norm_pos_iff.mpr hf0_ne)
  have hBlam_pos : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ),
      0 < Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z := by
    have hz2_sub : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), z ^ 2 - lam ≠ 0 := by
      have hlim : Tendsto (fun lam : ℂ ↦ z ^ 2 - lam) (𝓝[≠] (0 : ℂ)) (𝓝 (z ^ 2)) := by
        simpa using tendsto_const_nhds.sub
          (continuous_id.tendsto (0 : ℂ) |>.mono_left nhdsWithin_le_nhds)
      exact hlim.eventually (isOpen_ne.mem_nhds (pow_ne_zero 2 hz))
    filter_upwards [eventually_norm_pos_lt_one, hz2_sub] with lam ⟨h0, h1⟩ hzsub
    have hord := isOrderedModuli_nodalRoots ha h0 h1
    rw [Hyperelliptic.bergmanKernelZ_eq_siegelQuadForm one_ne_zero hord]
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hA_unit := Hyperelliptic.isUnit_det_periodA one_ne_zero hord
    have hv_ne : (Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ *ᵥ
        Hyperelliptic.monomialVec g (z ^ 2) ≠ 0 := fun h0' ↦ by
      have hmul : Hyperelliptic.periodA 1 (nodalRoots a lam) *ᵥ
          ((Hyperelliptic.periodA 1 (nodalRoots a lam))⁻¹ *ᵥ
            Hyperelliptic.monomialVec g (z ^ 2)) = 0 := by
        rw [h0', Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec] at hmul
      exact Hyperelliptic.monomialVec_ne_zero (by omega) (z ^ 2) hmul
    have hf_ne : Hyperelliptic.evalPoly 1 (nodalRoots a lam) (z ^ 2) ≠ 0 := by
      rw [evalPoly_nodalRoots (by omega : 1 ≤ g)]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz) hzsub)
        (sub_ne_zero.mpr hz1)) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)
    exact div_pos (mul_pos (by positivity)
      (Matrix.siegelQuadForm_pos
        (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord) hv_ne))
      (norm_pos_iff.mpr hf_ne)
  exact tendsto_of_log_isLittleO hB0_pos hBlam_pos
    (nodal_log_bergmanKernelZ_isLittleO hg ha hz hz1 hza)

/-- **Theorem 1.1(i) — Unnormalized paper Bergman kernel convergence**:
as `λ → 0` (`λ ≠ 0`),
`paperBergmanKernelZ Z_λ (evalPoly 1 r_λ) z → paperBergmanKernelZ Z₀ (evalPoly 1 r₀) z`. -/
theorem nodal_paperBergmanKernelZ_tendsto {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦
        paperBergmanKernelZ (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam))
          (Hyperelliptic.evalPoly 1 (nodalRoots a lam)) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (paperBergmanKernelZ (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a))
        (Hyperelliptic.evalPoly 1 (nodalNormRoots a)) z)) := by
  have hord0 := isOrderedModuli_nodalNormRoots ha
  have hf0_ne := evalPoly_nodalNormRoots_ne_zero hz1 hza
  have hP0_pos : 0 < paperBergmanKernelZ
      (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a))
      (Hyperelliptic.evalPoly 1 (nodalNormRoots a)) z :=
    paperBergmanKernelZ_pos (by omega : 1 ≤ g - 1)
      (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord0) hz hf0_ne
  have hPlam_pos : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ),
      0 < paperBergmanKernelZ (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam))
        (Hyperelliptic.evalPoly 1 (nodalRoots a lam)) z := by
    have hz2_sub : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), z ^ 2 - lam ≠ 0 := by
      have hlim : Tendsto (fun lam : ℂ ↦ z ^ 2 - lam) (𝓝[≠] (0 : ℂ)) (𝓝 (z ^ 2)) := by
        simpa using tendsto_const_nhds.sub
          (continuous_id.tendsto (0 : ℂ) |>.mono_left nhdsWithin_le_nhds)
      exact hlim.eventually (isOpen_ne.mem_nhds (pow_ne_zero 2 hz))
    filter_upwards [eventually_norm_pos_lt_one, hz2_sub] with lam ⟨h0, h1⟩ hzsub
    have hf_ne : Hyperelliptic.evalPoly 1 (nodalRoots a lam) (z ^ 2) ≠ 0 := by
      rw [evalPoly_nodalRoots (by omega : 1 ≤ g)]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz) hzsub)
        (sub_ne_zero.mpr hz1)) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)
    exact paperBergmanKernelZ_pos (by omega : 1 ≤ g)
      (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero
        (isOrderedModuli_nodalRoots ha h0 h1)) hz hf_ne
  exact tendsto_of_log_isLittleO hP0_pos hPlam_pos
    (nodal_log_paperBergmanKernelZ_isLittleO hg ha hz hz1 hza)

/-- **Theorem 1.1(ii) — Sharp `(-Real.log ‖λ‖)⁻¹` asymptotic for the
genuine Bergman kernel**:
`(-Real.log ‖λ‖) * (log B_λ(z) - log B_0(z)) → nodalGenuineAsympCoeff a z`. -/
theorem nodal_log_bergmanKernelZ_asymp {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦
        (-Real.log ‖lam‖) *
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z) -
            Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (nodalGenuineAsympCoeff a z)) :=
  tendsto_mul_neg_log_of_isLittleO (nodal_log_bergmanKernelZ_isLittleO hg ha hz hz1 hza)

/-- **Theorem 1.1(ii) — Sharp `(-Real.log ‖λ‖)⁻¹` asymptotic for the
paper's unnormalized Bergman kernel**:
`(-Real.log ‖λ‖) * (log B_λ^{paper}(z) - log B_0^{paper}(z)) → nodalPaperAsympCoeff a z`. -/
theorem nodal_log_paperBergmanKernelZ_asymp {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦
        (-Real.log ‖lam‖) *
          (Real.log (paperBergmanKernelZ
              (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam))
              (Hyperelliptic.evalPoly 1 (nodalRoots a lam)) z) -
            Real.log (paperBergmanKernelZ
              (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a))
              (Hyperelliptic.evalPoly 1 (nodalNormRoots a)) z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (nodalPaperAsympCoeff a z)) :=
  tendsto_mul_neg_log_of_isLittleO (nodal_log_paperBergmanKernelZ_isLittleO hg ha hz hz1 hza)

end NodalBergmanKernel

/-! ### 4. Genus-2 specialization (Theorem 3.1, Lemmas 3.2 and 3.3) -/

section NodalGenusTwo

/-- **Lemma 3.2**: full `2 × 2` `$A$`-period asymptotics for the genus-2
nodal family `y² = x(x - λ)(x - 1)(x - a)(x - b)` with `1 < ‖a‖ < ‖b‖`, including the exact
branch-constant square `C₀² = -(a * b)` and the `O(λ²)` refinement of `A_{1, 0}(λ)`. -/
theorem nodalGenusTwo_periodA_asymp {a b : ℂ} (ha : 1 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    let r_a := outerRootsTwo a b
    let C₀ := nodalLeadingConst r_a
    C₀ ^ 2 = -(a * b) ∧
    ((fun lam : ℂ ↦
        Hyperelliptic.periodA 1 (nodalRoots r_a lam) 0 0 -
          2 * (Real.pi : ℂ) * Complex.I / C₀) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) ∧
    ((fun lam : ℂ ↦
        Hyperelliptic.periodA 1 (nodalRoots r_a lam) 1 0 -
          ((Real.pi : ℂ) * Complex.I / C₀) * lam) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ 2) ∧
    ((fun lam : ℂ ↦
        Hyperelliptic.periodA 1 (nodalRoots r_a lam) 0 1 - nodalA0Col r_a 0) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖) ∧
    ((fun lam : ℂ ↦
        Hyperelliptic.periodA 1 (nodalRoots r_a lam) 1 1 -
          Hyperelliptic.periodA 1 (nodalNormRoots r_a) 0 0) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖) := by
  have hout := isOuterRoots_outerRootsTwo ha hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [nodalLeadingConst_sq hout, outerPoly_two_zero]
  · exact isBigO_nodal_periodA_00 (by omega) hout
  · exact isBigO_nodal_periodA_10 (by omega) hout
  · exact isBigO_nodal_periodA_zero_succ (by omega) hout 0
  · exact isBigO_nodal_periodA_succ_succ (by omega) hout 0 0

/-- **Lemma 3.3 (repaired)**: full `2 × 2` `$B$`-period asymptotics for the
genus-2 nodal family `y² = x(x - λ)(x - 1)(x - a)(x - b)` with `1 < ‖a‖ < ‖b‖`. -/
theorem nodalGenusTwo_periodB_asymp {a b : ℂ} (ha : 1 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    let r_a := outerRootsTwo a b
    let C₀ := nodalLeadingConst r_a
    ((fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (nodalRoots r_a lam) 0 0 -
          (2 / C₀) * (Real.log ‖lam‖ : ℂ)) =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ)) ∧
    Tendsto (fun lam : ℂ ↦ Hyperelliptic.periodB 1 (nodalRoots r_a lam) 1 0)
      (𝓝[≠] (0 : ℂ)) (𝓝 (nodalBColLimit r_a 0)) ∧
    ((fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (nodalRoots r_a lam) 0 1 - nodalB0Row r_a 0) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖) ∧
    ((fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (nodalRoots r_a lam) 1 1 -
          Hyperelliptic.periodB 1 (nodalNormRoots r_a) 0 0) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖) := by
  have hout := isOuterRoots_outerRootsTwo ha hab
  exact ⟨isBigO_nodal_periodB_00 (by omega) hout,
    tendsto_nodal_periodB_succ_zero (by omega) hout 0,
    isBigO_nodal_periodB_zero_succ (by omega) hout 0,
    isBigO_nodal_periodB_succ_succ (by omega) hout 0 0⟩

private lemma forall_outerRootsTwo_ne {a b z : ℂ} (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    ∀ k : Fin (2 * 2 - 2), z ^ 2 ≠ outerRootsTwo a b k := fun k ↦ by
  fin_cases k
  · exact hza
  · exact hzb

/-- **Theorem 3.1(i) — Genus-2 genuine Bergman kernel convergence**:
for `1 < ‖a‖ < ‖b‖` and `z ∉ {0, ±1, ±√a, ±√b}`, the genus-2 Bergman kernel converges to the
elliptic normalization's Bergman kernel. -/
theorem nodalGenusTwo_bergmanKernelZ_tendsto {a b z : ℂ} (ha : 1 < ‖a‖) (hab : ‖a‖ < ‖b‖)
    (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    Tendsto (fun lam : ℂ ↦ Hyperelliptic.bergmanKernelZ 1 (nodalRoots (outerRootsTwo a b) lam) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots (outerRootsTwo a b)) z)) :=
  nodal_bergmanKernelZ_tendsto (by omega) (isOuterRoots_outerRootsTwo ha hab) hz hz1
    (forall_outerRootsTwo_ne hza hzb)

/-- **Theorem 3.1(ii) — Genus-2 genuine Bergman kernel asymptotic**:
`(-Real.log ‖λ‖) * (log B_λ(z) - log B_0(z)) → nodalGenuineAsympCoeff (outerRootsTwo a b) z`. -/
theorem nodalGenusTwo_log_bergmanKernelZ_asymp {a b z : ℂ} (ha : 1 < ‖a‖) (hab : ‖a‖ < ‖b‖)
    (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    Tendsto (fun lam : ℂ ↦
        (-Real.log ‖lam‖) *
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots (outerRootsTwo a b) lam) z) -
            Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots (outerRootsTwo a b)) z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (nodalGenuineAsympCoeff (outerRootsTwo a b) z)) :=
  nodal_log_bergmanKernelZ_asymp (by omega) (isOuterRoots_outerRootsTwo ha hab) hz hz1
    (forall_outerRootsTwo_ne hza hzb)

/-- **Theorem 3.1(ii) — Genus-2 unnormalized paper Bergman kernel
asymptotic**: explicit scalar closed form
`π * (Im τ₀) * ‖1 - q₀ * z²‖² / ‖z‖⁴` exposing the exact repaired Schur-squared numerator. -/
theorem nodalGenusTwo_log_paperBergmanKernelZ_asymp {a b z : ℂ} (ha : 1 < ‖a‖) (hab : ‖a‖ < ‖b‖)
    (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    let r_a := outerRootsTwo a b
    let τ₀ : ℂ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a) 0 0
    let q₀ : ℝ := nodalSchurWeight r_a 0
    Tendsto (fun lam : ℂ ↦
        (-Real.log ‖lam‖) *
          (Real.log (paperBergmanKernelZ
              (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots r_a lam))
              (Hyperelliptic.evalPoly 1 (nodalRoots r_a lam)) z) -
            Real.log (paperBergmanKernelZ
              (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a))
              (Hyperelliptic.evalPoly 1 (nodalNormRoots r_a)) z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Real.pi * τ₀.im * ‖(1 : ℂ) - (q₀ : ℂ) * z ^ 2‖ ^ 2 / ‖z‖ ^ 4)) := by
  intro r_a τ₀ q₀
  have hout := isOuterRoots_outerRootsTwo ha hab
  have hmain := nodal_log_paperBergmanKernelZ_asymp (by omega) hout hz hz1
    (forall_outerRootsTwo_ne hza hzb)
  have hZ0_pd := Hyperelliptic.posDef_im_normalizedPeriodMatrix one_ne_zero
    (isOrderedModuli_nodalNormRoots hout)
  have hτ_pos : 0 < τ₀.im := by
    have h := hZ0_pd.dotProduct_mulVec_pos (x := fun _ : Fin 1 ↦ (1 : ℝ)) (by
      intro h0; have := congrFun h0 0; norm_num at this)
    simpa [τ₀, dotProduct, Matrix.mulVec, Fin.sum_univ_one] using h
  have hcoeff_eq : nodalPaperAsympCoeff r_a z =
      Real.pi * τ₀.im * ‖(1 : ℂ) - (q₀ : ℂ) * z ^ 2‖ ^ 2 / ‖z‖ ^ 4 := by
    rw [nodalPaperAsympCoeff_def]
    dsimp only
    have hinv_eq :
        ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a)).map Complex.im)⁻¹ 0 0 =
          (τ₀.im)⁻¹ := by
      have hmul :
          ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a)).map Complex.im) *
            (Matrix.of fun _ _ : Fin 1 ↦ (τ₀.im)⁻¹) = 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, τ₀, mul_inv_cancel₀ hτ_pos.ne']
      rw [Matrix.inv_eq_right_inv hmul]; rfl
    have hQ : Matrix.siegelQuadForm
        (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a))
        (fun i : Fin (2 - 1) ↦ (z ^ 2) ^ (i.val + 1)) = (τ₀.im)⁻¹ * ‖z‖ ^ 4 := by
      rw [Matrix.siegelQuadForm_eq_sum]
      change ∑ i : Fin 1, ∑ j : Fin 1,
        (((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a)).map Complex.im)⁻¹ i j : ℝ) *
          (conj ((z ^ 2) ^ (i.val + 1)) * (z ^ 2) ^ (j.val + 1)).re = (τ₀.im)⁻¹ * ‖z‖ ^ 4
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, hinv_eq]
      have hre : (conj (z ^ 2) * z ^ 2).re = ‖z‖ ^ 4 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, norm_pow]
        ring
      rw [hre]
    have hsum : (∑ i : Fin (2 - 1), (nodalSchurWeight r_a i : ℂ) * (z ^ 2) ^ (i.val + 1)) =
        (q₀ : ℂ) * z ^ 2 := by
      change ∑ i : Fin 1, (nodalSchurWeight r_a i : ℂ) * (z ^ 2) ^ (i.val + 1) = (q₀ : ℂ) * z ^ 2
      rw [Fin.sum_univ_one]; simp [q₀]
    rw [hsum, hQ]
    have hzn4 : ‖z‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hz)
    field_simp [hτ_pos.ne', hzn4]
  rwa [hcoeff_eq] at hmain

end NodalGenusTwo

end

end Papers.arxiv_2005_11826

end
