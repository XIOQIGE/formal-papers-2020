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
public import Papers.arxiv_2005_11826.CuspIAsymp
public import Papers.arxiv_2005_11826.CuspIOuter
public import Papers.arxiv_2005_11826.CuspIPeriods

/-!
# Cusp I Period-Matrix, Jacobian, and Bergman Kernel Asymptotics (Sections 5 & 6)

This module completes the Cusp I degeneration analysis (`y² = x(x² - λ) P(x)` as `λ → 0` via
`s = cuspISqrt lam`) for Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel
metric for curves* (`arXiv:2005.11826v3`), combining the column-`0` asymptotics from `CuspIAsymp`
and the outer-column asymptotics from `CuspIOuter` with the block-matrix and bordered Siegel engine
from `AsymptoticEngine`.

## Main declarations

- **Inverse $A$-period block asymptotics (`(cuspIA a s)⁻¹`)**:
  `cuspI_invPeriodA_zero_zero_sub_isBigO_s`, `cuspI_invPeriodA_zero_zero_isBigO_s`,
  `cuspI_invPeriodA_zero_succ_isBigO_s`, `cuspI_invPeriodA_succ_zero_sub_isBigO_s`,
  `cuspI_invPeriodA_succ_zero_isBigO_s`, `cuspI_invPeriodA_succ_succ_sub_isBigO_s`,
  `cuspI_invPeriodA_zero_zero_isBigO`, `cuspI_invPeriodA_zero_succ_isBigO`,
  `cuspI_invPeriodA_succ_zero_isBigO`, `cuspI_invPeriodA_succ_succ_sub_isBigO`.
- **Normalized period matrix `Z_λ = cuspIZ a (cuspISqrt lam)` asymptotics**:
  `cuspI_periodMatrix_zero_zero_isBigO`, `cuspI_periodMatrix_zero_zero_im_sub_isBigO`,
  `cuspI_periodMatrix_succ_zero_sub_isBigO`, `cuspI_periodMatrix_succ_zero_isBigO`,
  `cuspI_periodMatrix_zero_succ_isBigO`, `cuspI_periodMatrix_succ_succ_sub_isBigO`.
- **Determinant and Cusp I Jacobian branch (Theorem 1.5)**:
  `cuspI_det_im_periodMatrix_isBigO`, `cuspI_log_inv_det_im_periodMatrix_isBigO`.
- **General-genus Cusp I Bergman kernel asymptotics (Theorem 1.2)**:
  `cuspI_log_bergmanKernelZ_isBigO_half`, `cuspI_log_bergmanKernelZ_isBigO`,
  `cuspI_bergmanKernelZ_tendsto`.

The `paperBergmanKernelZ` asymptotics and explicit genus-two specializations (Theorem 5.1,
Lemmas 5.2 and 5.3) are provided in `Papers.arxiv_2005_11826.CuspIGenusTwo`.

## Source correspondence

Corresponds to Section 6 (Theorem 1.2, Lemmas 6.1, 6.2) and the Cusp I branch of Theorem 1.5
of `main.tex` (`arXiv:2005.11826v3`), under
standard Lean axioms.
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2005_11826

noncomputable section

/-! ### 1. Local asymptotic utilities -/

section PrivateHelpers

private lemma isBigO_fun_sum_cuspI {α κ E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset κ) {f : κ → α → E} {g : α → ℝ} (h : ∀ k ∈ s, f k =O[l] g) :
    (fun x ↦ ∑ k ∈ s, f k x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma tendsto_norm_zero_cuspI :
    Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds

private lemma tendsto_norm_sq_zero_cuspI :
    Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  simpa using tendsto_norm_zero_cuspI.pow 2

private lemma tendsto_rpow_nhdsWithin_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ p) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).tendsto 0).comp tendsto_norm_zero_cuspI

private lemma isBigO_rpow_le_rpow_cuspI {p q : ℝ} (hpq : q ≤ p) :
    (fun lam : ℂ ↦ ‖lam‖ ^ p) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ q := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with lam hlam_ne hball
  rw [mem_ball_zero_iff] at hball
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hpos hball.le hpq

private lemma isBigO_norm_sq_to_norm_cuspI :
    (fun s : ℂ ↦ ‖s‖ ^ 2) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ :=
  (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 : ℝ) ≤ 2)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.rpow_two])
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.rpow_one])

private lemma isBigO_rpow_sq_to_half_cuspI :
    (fun lam : ℂ ↦ (‖lam‖ ^ (1 / 4 : ℝ)) ^ 2) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ)
      := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le,
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, one_mul]

private lemma isBigO_rpow_add_cuspI {p q : ℝ} :
    (fun s : ℂ ↦ ‖s‖ ^ p * ‖s‖ ^ q) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (p + q) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  rw [← Real.rpow_add hpos, one_mul]

private lemma isBigO_rpow_mul_rpow_cuspI {p q r : ℝ} (h : p + q = r) :
    (fun s : ℂ ↦ ‖s‖ ^ p * ‖s‖ ^ q) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ r :=
  h ▸ isBigO_rpow_add_cuspI (p := p) (q := q)

private lemma isBigO_rpow_mul_rpow_one_cuspI {p q : ℝ} (h : p + q = 1) :
    (fun s : ℂ ↦ ‖s‖ ^ p * ‖s‖ ^ q) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ :=
  (isBigO_rpow_mul_rpow_cuspI h).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.rpow_one])

private lemma isBigO_rpow_mul_norm_cuspI {p r : ℝ} (h : p + 1 = r) :
    (fun s : ℂ ↦ ‖s‖ ^ p * ‖s‖) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ r :=
  (isBigO_rpow_mul_rpow_cuspI h).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.rpow_one]) EventuallyEq.rfl

private lemma sum_fin_split_cuspI {g : ℕ} (hg : 1 ≤ g) {M : Type*} [AddCommMonoid M]
    (f : Fin g → M) :
    ∑ r : Fin g, f r = f ⟨0, hg⟩ + ∑ k : Fin (g - 1), f ⟨k.val + 1, by omega⟩ := by
  rw [← (finSplitEquiv hg).symm.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one]
  rfl

private lemma isBigO_im_of_complex_cuspI {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x).im) =O[l] g := by
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans h
  rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_im_le_norm (f x)

private lemma isBigO_re_of_complex_cuspI {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x).re) =O[l] g := by
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans h
  rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_re_le_norm (f x)

private lemma isBigO_pi_norm_of_coord_cuspI {α ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {l : Filter α} {v : α → (ι → E)} {g : α → ℝ} (h : ∀ i : ι, (fun x ↦ v x i) =O[l] g) :
    (fun x ↦ ‖v x‖) =O[l] g := by
  classical
  have hsum : (fun x ↦ ∑ i : ι, ‖v x i‖) =O[l] g :=
    isBigO_fun_sum_cuspI Finset.univ fun i _ ↦ (h i).norm_left
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans hsum
  rw [one_mul, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun i ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (v x j)) (Finset.mem_univ i)

private lemma isBigO_log_one_add_cuspI {α : Type*} {l : Filter α} {r g : α → ℝ}
    (hr_lim : Tendsto r l (𝓝 0)) (hrO : r =O[l] g) :
    (fun x ↦ Real.log (1 + r x)) =O[l] g := by
  have hev : ∀ᶠ x in l, |r x| ≤ 1 / 2 :=
    (hr_lim.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hx ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  exact (Asymptotics.IsBigO.of_bound 2 (hev.mono fun _ hx ↦ by
    simpa [Real.norm_eq_abs] using abs_log_one_add_le hx)).trans hrO

/-- `O(‖s‖^(1/2))` bound on the Cusp I star column `cuspIStarCol hg a s i`. -/
lemma cuspIStarCol_isBigO_s {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (i : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIStarCol hg a s i) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2) := by
  let c : ℂ := cuspILeadingConst hg a * (cuspIMoment (i.val + 1) : ℂ)
  have h1 : (fun s : ℂ ↦ c * (s ^ (i.val + 1) / s ^ ((1 : ℂ) / 2))) =O[𝓝[≠] (0 : ℂ)]
      fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 1 / 2) := by
    refine Asymptotics.IsBigO.of_bound ‖c‖ ?_
    filter_upwards [self_mem_nhdsWithin] with s hs_ne
    have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    have hsh : ‖s ^ ((1 : ℂ) / 2)‖ = ‖s‖ ^ ((1 : ℝ) / 2) := norm_cuspISqrt_eq_rpow s
    rw [norm_mul, norm_div, norm_pow, hsh, ← Real.rpow_natCast, ← Real.rpow_sub hs0,
      Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    exact le_of_eq (by congr 2; push_cast; ring)
  have h2 : (fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 1 / 2)) =O[𝓝[≠] (0 : ℂ)]
      fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2) :=
    isBigO_rpow_le_rpow_cuspI (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
  exact (h1.trans h2).congr' (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl

/-- `O(‖s‖^(1/2))` bound on the Cusp I diamond column `cuspIDiamondCol hg a s i`. -/
lemma cuspIDiamondCol_isBigO_s {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (i : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIDiamondCol hg a s i) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2) := by
  simpa [cuspIDiamondCol_def] using
    (cuspIStarCol_isBigO_s hg (a := a) i).const_mul_left ((-1 : ℂ) ^ (i.val + 1) * Complex.I)

private lemma cuspI_periodA_succ_zero_isBigO_s {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIA a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2) := by
  have hsub := (cuspI_periodA_succ_zero_sub_isBigO hg ha hslit i).trans
    (isBigO_rpow_le_rpow_cuspI (by linarith [Nat.cast_nonneg (α := ℝ) i.val] :
      (1 : ℝ) / 2 ≤ (i.val : ℝ) + 3 / 2))
  exact (hsub.add (cuspIStarCol_isBigO_s hg i)).congr'
    (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

private lemma cuspI_periodB_zero_zero_isBigO_s {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun s : ℂ ↦ cuspIB a s ⟨0, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (-(1 / 2 : ℝ)) := by
  have hsub := cuspI_periodB_col0_sub_mul_periodA_isBigO hg ha hslit ⟨0, by omega⟩
  have h00 : (fun s : ℂ ↦ cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩) =O[𝓝[≠] (0 : ℂ)]
      fun s : ℂ ↦ ‖s‖ ^ (-(1 / 2 : ℝ)) := by
    let c := cuspILeadingConst hg a * (cuspIConstC5 : ℂ)
    have hlead : (fun s : ℂ ↦ c * (s ^ ((1 : ℂ) / 2))⁻¹) =O[𝓝[≠] (0 : ℂ)]
        fun s : ℂ ↦ ‖s‖ ^ (-(1 / 2 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound ‖c‖ ?_
      filter_upwards [self_mem_nhdsWithin] with s hs_ne
      have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
      rw [norm_mul, norm_inv, ← cuspISqrt_def, norm_cuspISqrt_eq_rpow, Real.rpow_neg hs0.le,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hs0.le _))]
    exact ((cuspI_periodA_zero_zero_isBigO hg ha hslit).trans
      (isBigO_rpow_le_rpow_cuspI (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2))).add hlead |>.congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  have hrem : (fun s : ℂ ↦ ‖s‖ ^ ((0 : ℕ) + 1 / 2 : ℝ)) =O[𝓝[≠] (0 : ℂ)]
      fun s : ℂ ↦ ‖s‖ ^ (-(1 / 2 : ℝ)) :=
    isBigO_rpow_le_rpow_cuspI (by norm_num)
  exact ((hsub.trans hrem).add (h00.const_mul_left ((-1 : ℂ) ^ 0 * Complex.I))).congr'
    (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

end PrivateHelpers

/-! ### 2. Inverse $A$-period block asymptotics (`(cuspIA a s)⁻¹`) -/

section InvPeriodA

private lemma cuspIA_block_setup_s {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    let a₁₁ : ℂ → ℂ := fun s ↦ cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩
    let a₁₂ : ℂ → Fin (g - 1) → ℂ := fun s j ↦ cuspIA a s ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩
    let a₂₁ : ℂ → Fin (g - 1) → ℂ := fun s i ↦ cuspIA a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩
    let a₂₂ : ℂ → Matrix (Fin (g - 1)) (Fin (g - 1)) ℂ := fun s ↦
      Matrix.of fun i j ↦ cuspIA a s ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
    Tendsto a₂₂ (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.periodA 1 (cuspNormRoots a))) ∧
    IsUnit (Hyperelliptic.periodA 1 (cuspNormRoots a)).det ∧
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), a₁₁ s ≠ 0) ∧
    ((fun s ↦ ‖a₁₁ s‖⁻¹) =O[𝓝[≠] (0 : ℂ)] fun s ↦ ‖s‖ ^ (1 / 2 : ℝ)) ∧
    ((fun s ↦ ‖a₁₂ s‖) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ)) ∧
    ((fun s ↦ ‖a₂₁ s‖) =O[𝓝[≠] (0 : ℂ)] fun s ↦ ‖s‖ ^ (1 / 2 : ℝ)) ∧
    ((fun s ↦ ‖a₁₁ s‖⁻¹ * ‖a₁₂ s‖ * ‖a₂₁ s‖) =O[𝓝[≠] (0 : ℂ)] fun s ↦ ‖s‖) ∧
    Tendsto (fun s ↦ ‖a₁₁ s‖⁻¹ * ‖a₁₂ s‖ * ‖a₂₁ s‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  intro a₁₁ a₁₂ a₂₁ a₂₂
  have ha₂₂ : Tendsto a₂₂ (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.periodA 1 (cuspNormRoots a))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simpa [a₂₂] using ((cuspI_periodA_succ_succ_isBigO_s hg ha hslit i j).trans_tendsto
      tendsto_norm_sq_zero_cuspI).add_const (Hyperelliptic.periodA 1 (cuspNormRoots a) i j)
  have hA₀ : IsUnit (Hyperelliptic.periodA 1 (cuspNormRoots a)).det :=
    Hyperelliptic.isUnit_det_periodA one_ne_zero (isOrderedModuli_cuspNormRoots ha)
  have ha₁₁_ne := cuspI_periodA_zero_zero_eventually_ne_zero hg ha hslit
  have ha₁₁_inv : (fun s ↦ ‖a₁₁ s‖⁻¹) =O[𝓝[≠] (0 : ℂ)] fun s ↦ ‖s‖ ^ (1 / 2 : ℝ) := by
    simpa only [norm_inv] using (cuspI_periodA_zero_zero_inv_isBigO hg ha hslit).norm_left
  have ha₁₂_O : (fun s ↦ ‖a₁₂ s‖) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    refine isBigO_pi_norm_of_coord_cuspI fun j ↦ ?_
    have hlim : Tendsto (fun s ↦ a₁₂ s j) (𝓝[≠] (0 : ℂ)) (𝓝 (cuspIA0Col a j)) := by
      simpa [a₁₂] using ((cuspI_periodA_zero_succ_isBigO_s hg ha hslit j).trans_tendsto
        tendsto_norm_sq_zero_cuspI).add_const (cuspIA0Col a j)
    exact hlim.isBigO_one ℝ
  have ha₂₁_O : (fun s ↦ ‖a₂₁ s‖) =O[𝓝[≠] (0 : ℂ)] fun s ↦ ‖s‖ ^ (1 / 2 : ℝ) :=
    isBigO_pi_norm_of_coord_cuspI fun i ↦ cuspI_periodA_succ_zero_isBigO_s hg ha hslit i
  have hsmall_O : (fun s ↦ ‖a₁₁ s‖⁻¹ * ‖a₁₂ s‖ * ‖a₂₁ s‖) =O[𝓝[≠] (0 : ℂ)] fun s ↦ ‖s‖ :=
    (((ha₁₁_inv.mul ha₁₂_O).mul ha₂₁_O).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)).trans
      (isBigO_rpow_mul_rpow_one_cuspI (by norm_num))
  have hsmall_lim : Tendsto (fun s ↦ ‖a₁₁ s‖⁻¹ * ‖a₁₂ s‖ * ‖a₂₁ s‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    hsmall_O.trans_tendsto tendsto_norm_zero_cuspI
  exact ⟨ha₂₂, hA₀, ha₁₁_ne, ha₁₁_inv, ha₁₂_O, ha₂₁_O, hsmall_O, hsmall_lim⟩

private lemma inv_cuspIA_reindex_apply {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (s : ℂ) (p q : Fin 1 ⊕ Fin (g - 1)) :
    (borderedMat
      (cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)
      (fun j : Fin (g - 1) ↦ cuspIA a s ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)
      (fun i : Fin (g - 1) ↦ cuspIA a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      (Matrix.of fun i j : Fin (g - 1) ↦
        cuspIA a s ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩))⁻¹ p q =
    (cuspIA a s)⁻¹ ((finSplitEquiv (by omega : 1 ≤ g)).symm p)
      ((finSplitEquiv (by omega : 1 ≤ g)).symm q) := by
  rw [← borderedMat_eq_reindex (by omega : 1 ≤ g), inv_reindex_finSplitEquiv]; rfl

/-- Top-left inverse `cuspIA` error bound in `s`:
`(cuspIA a s)⁻¹ 0 0 - (cuspIA a s 0 0)⁻¹ = O(‖s‖^(3/2))`. -/
theorem cuspI_invPeriodA_zero_zero_sub_isBigO_s {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun s : ℂ ↦
      (cuspIA a s)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ - (cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨ha₂₂, hA₀, ha₁₁_ne, ha₁₁_inv, _, _, hsmall_O, hsmall_lim⟩ :=
    cuspIA_block_setup_s hg ha hslit
  have h11 := isBigO_inv_borderedMat₁₁_sub ha₂₂ hA₀ ha₁₁_ne hsmall_lim
  have hpow : (fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) * ‖s‖) =O[𝓝[≠] (0 : ℂ)]
      fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ) :=
    isBigO_rpow_mul_norm_cuspI (by norm_num)
  have hrhs : (fun s : ℂ ↦
      ‖cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩‖⁻¹ ^ 2 *
        ‖fun j : Fin (g - 1) ↦ cuspIA a s ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩‖ *
        ‖fun i : Fin (g - 1) ↦ cuspIA a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩‖)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ) :=
    ((ha₁₁_inv.mul hsmall_O).trans hpow).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  refine (h11.trans hrhs).congr' (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [inv_cuspIA_reindex_apply hg a s (Sum.inl 0) (Sum.inl 0)]; rfl

/-- Top-left inverse `cuspIA` bound in `s`: `(cuspIA a s)⁻¹ 0 0 = O(‖s‖^(1/2))`. -/
theorem cuspI_invPeriodA_zero_zero_isBigO_s {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun s : ℂ ↦ (cuspIA a s)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) := by
  have hsub := (cuspI_invPeriodA_zero_zero_sub_isBigO_s hg ha hslit).trans
    (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2))
  exact (hsub.add (cuspI_periodA_zero_zero_inv_isBigO hg ha hslit)).congr'
    (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

/-- Top-right inverse `cuspIA` block bound in `s`: `(cuspIA a s)⁻¹ 0 (j + 1) = O(‖s‖^(1/2))`. -/
theorem cuspI_invPeriodA_zero_succ_isBigO_s {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (j : Fin (g - 1)) :
    (fun s : ℂ ↦ (cuspIA a s)⁻¹ ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨ha₂₂, hA₀, ha₁₁_ne, ha₁₁_inv, ha₁₂_O, _, hsmall_O, hsmall_lim⟩ :=
    cuspIA_block_setup_s hg ha hslit
  have h12 := isBigO_inv_borderedMat₁₂_sub ha₂₂ hA₀ ha₁₁_ne hsmall_lim j
  have hrem : (fun s : ℂ ↦
      ‖cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩‖⁻¹ ^ 2 *
        ‖fun k : Fin (g - 1) ↦ cuspIA a s ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩‖ ^ 2 *
        ‖fun i : Fin (g - 1) ↦ cuspIA a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩‖)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) := by
    have hmul := (ha₁₁_inv.mul ha₁₂_O).mul hsmall_O
    have hpow : (fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) * 1 * ‖s‖) =O[𝓝[≠] (0 : ℂ)]
        fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) :=
      ((isBigO_rpow_add_cuspI (p := 1 / 2) (q := 1)).trans
        (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2 + 1))).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [mul_one, Real.rpow_one]) EventuallyEq.rfl
    exact (hmul.trans hpow).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hmain : (fun s : ℂ ↦
      (cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹ *
        ((fun k : Fin (g - 1) ↦ cuspIA a s ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩) ᵥ*
          (Matrix.of fun r c : Fin (g - 1) ↦
            cuspIA a s ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)⁻¹) j)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) := by
    have hinv_lim := tendsto_inv_of_tendsto ha₂₂ hA₀
    have hvec_O : (fun s : ℂ ↦
        ((fun k : Fin (g - 1) ↦ cuspIA a s ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩) ᵥ*
          (Matrix.of fun r c : Fin (g - 1) ↦
            cuspIA a s ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)⁻¹) j)
        =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
      change (fun s : ℂ ↦ ∑ k : Fin (g - 1),
        cuspIA a s ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ *
          (Matrix.of fun r c : Fin (g - 1) ↦
            cuspIA a s ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)⁻¹ k j)
        =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ)
      refine isBigO_fun_sum_cuspI Finset.univ fun k _ ↦ ?_
      have hk_lim : Tendsto (fun s : ℂ ↦ cuspIA a s ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩)
          (𝓝[≠] (0 : ℂ)) (𝓝 (cuspIA0Col a k)) := by
        simpa using ((cuspI_periodA_zero_succ_isBigO_s hg ha hslit k).trans_tendsto
          tendsto_norm_sq_zero_cuspI).add_const (cuspIA0Col a k)
      have hinv_kj := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv_lim k) j).isBigO_one ℝ
      simpa only [mul_one] using (hk_lim.isBigO_one ℝ).mul hinv_kj
    simpa only [mul_one] using (cuspI_periodA_zero_zero_inv_isBigO hg ha hslit).mul hvec_O
  refine ((h12.trans hrem).sub hmain).congr' (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [inv_cuspIA_reindex_apply hg a s (Sum.inl 0) (Sum.inr j)]
  exact add_sub_cancel_right _ _

/-- Lower-left inverse `cuspIA` leading expansion in `s`:
`(cuspIA a s)⁻¹ (i + 1) 0 + (cuspIA a s 0 0)⁻¹ * (A₀⁻¹ *ᵥ cuspIStarCol hg a s) i = O(‖s‖^(3/2))`. -/
theorem cuspI_invPeriodA_succ_zero_sub_isBigO_s {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (i : Fin (g - 1)) :
    (fun s : ℂ ↦
      (cuspIA a s)⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ +
        (cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹ *
          ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ cuspIStarCol hg a s) i)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨ha₂₂, hA₀, ha₁₁_ne, ha₁₁_inv, _, ha₂₁_O, hsmall_O, hsmall_lim⟩ :=
    cuspIA_block_setup_s hg ha hslit
  have h21 := isBigO_inv_borderedMat₂₁_sub ha₂₂ hA₀ ha₁₁_ne hsmall_lim i
  have hrem : (fun s : ℂ ↦
      ‖cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩‖⁻¹ ^ 2 *
        ‖fun k : Fin (g - 1) ↦ cuspIA a s ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩‖ *
        ‖fun r : Fin (g - 1) ↦ cuspIA a s ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩‖ ^ 2)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ) := by
    have hmul := (ha₁₁_inv.mul ha₂₁_O).mul hsmall_O
    have h1 : (fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) * ‖s‖ ^ (1 / 2 : ℝ)) =O[𝓝[≠] (0 : ℂ)]
        fun s : ℂ ↦ ‖s‖ :=
      isBigO_rpow_mul_rpow_one_cuspI (by norm_num)
    have h2 : (fun s : ℂ ↦ ‖s‖ * ‖s‖) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ) := by
      have h := (isBigO_rpow_add_cuspI (p := 1) (q := 1)).trans
        (isBigO_rpow_le_rpow_cuspI (by norm_num : (3 / 2 : ℝ) ≤ 1 + 1))
      simpa [Real.rpow_one] using h
    have hpow : (fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) * ‖s‖ ^ (1 / 2 : ℝ) * ‖s‖)
        =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ) :=
      (h1.mul (Asymptotics.isBigO_refl _ _)).trans h2
    exact (hmul.trans hpow).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hdiff_vec : (fun s : ℂ ↦
      (cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹ *
        (((Matrix.of fun r c : Fin (g - 1) ↦
            cuspIA a s ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)⁻¹ *ᵥ
          fun r : Fin (g - 1) ↦ cuspIA a s ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩) i -
          ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ cuspIStarCol hg a s) i))
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ) := by
    have hinv_O := fun r c ↦ isBigO_inv_sub_of_entrywise ha₂₂ hA₀
      (fun u v ↦ (cuspI_periodA_succ_succ_isBigO_s hg ha hslit u v).trans
        isBigO_norm_sq_to_norm_cuspI) r c
    have hinv_lim := tendsto_inv_of_tendsto ha₂₂ hA₀
    have hv : (fun s : ℂ ↦
        ((Matrix.of fun r c : Fin (g - 1) ↦
            cuspIA a s ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)⁻¹ *ᵥ
          fun r : Fin (g - 1) ↦ cuspIA a s ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩) i -
          ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ cuspIStarCol hg a s) i)
        =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
      rw [show (fun s : ℂ ↦
          ((Matrix.of fun r c : Fin (g - 1) ↦
              cuspIA a s ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)⁻¹ *ᵥ
            fun r : Fin (g - 1) ↦ cuspIA a s ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩) i -
            ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ cuspIStarCol hg a s) i) =
          fun s : ℂ ↦ ∑ k : Fin (g - 1),
            ((Matrix.of fun r c : Fin (g - 1) ↦
                cuspIA a s ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)⁻¹ i k *
              (cuspIA a s ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ - cuspIStarCol hg a s k) +
              ((Matrix.of fun r c : Fin (g - 1) ↦
                cuspIA a s ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)⁻¹ i k -
                (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k) * cuspIStarCol hg a s k) by
        funext s; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine isBigO_fun_sum_cuspI Finset.univ fun k _ ↦ ?_
      have hk1 : (fun s : ℂ ↦
          (Matrix.of fun r c : Fin (g - 1) ↦
              cuspIA a s ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)⁻¹ i k *
            (cuspIA a s ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ - cuspIStarCol hg a s k))
          =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
        have hsubk : (fun s : ℂ ↦ cuspIA a s ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ -
            cuspIStarCol hg a s k) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
          simpa [Real.rpow_one] using (cuspI_periodA_succ_zero_sub_isBigO hg ha hslit k).trans
            (isBigO_rpow_le_rpow_cuspI (by linarith [Nat.cast_nonneg (α := ℝ) k.val] :
              (1 : ℝ) ≤ (k.val : ℝ) + 3 / 2))
        simpa using ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv_lim i) k).isBigO_one ℝ).mul hsubk
      have hk2 : (fun s : ℂ ↦
          ((Matrix.of fun r c : Fin (g - 1) ↦
              cuspIA a s ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)⁻¹ i k -
            (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k) * cuspIStarCol hg a s k)
          =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
        have h1half : (fun s : ℂ ↦ ‖s‖ * ‖s‖ ^ (1 / 2 : ℝ)) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
          have h := (isBigO_rpow_add_cuspI (p := 1) (q := 1 / 2)).trans
            (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 : ℝ) ≤ 1 + 1 / 2))
          simpa [Real.rpow_one] using h
        exact ((hinv_O i k).mul (cuspIStarCol_isBigO_s hg k)).trans h1half
      exact hk1.add hk2
    have hhalf1 : (fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) * ‖s‖) =O[𝓝[≠] (0 : ℂ)]
        fun s : ℂ ↦ ‖s‖ ^ (3 / 2 : ℝ) :=
      isBigO_rpow_mul_norm_cuspI (by norm_num)
    exact ((cuspI_periodA_zero_zero_inv_isBigO hg ha hslit).mul hv).trans hhalf1
  refine ((h21.trans hrem).sub hdiff_vec).congr' (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [inv_cuspIA_reindex_apply hg a s (Sum.inr i) (Sum.inl 0)]
  simp only [finSplitEquiv_symm_inr, finSplitEquiv_symm_inl]
  ring

/-- Lower-left inverse `cuspIA` bound in `s`: `(cuspIA a s)⁻¹ (i + 1) 0 = O(‖s‖)`. -/
theorem cuspI_invPeriodA_succ_zero_isBigO_s {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (i : Fin (g - 1)) :
    (fun s : ℂ ↦ (cuspIA a s)⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
  have hsub : (fun s : ℂ ↦
      (cuspIA a s)⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ +
        (cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹ *
          ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ cuspIStarCol hg a s) i)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
    simpa [Real.rpow_one] using (cuspI_invPeriodA_succ_zero_sub_isBigO_s hg ha hslit i).trans
      (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 : ℝ) ≤ 3 / 2))
  have hvec : (fun s : ℂ ↦
      ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ cuspIStarCol hg a s) i)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) := by
    change (fun s : ℂ ↦ ∑ k : Fin (g - 1),
      (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k * cuspIStarCol hg a s k)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ)
    exact isBigO_fun_sum_cuspI Finset.univ fun k _ ↦
      (cuspIStarCol_isBigO_s hg k).const_mul_left _
  have hlead : (fun s : ℂ ↦
      (cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹ *
        ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ cuspIStarCol hg a s) i)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ :=
    ((cuspI_periodA_zero_zero_inv_isBigO hg ha hslit).mul hvec).trans
      (isBigO_rpow_mul_rpow_one_cuspI (by norm_num))
  exact (hsub.sub hlead).congr'
    (Eventually.of_forall fun _ ↦ add_sub_cancel_right _ _) EventuallyEq.rfl

/-- Lower-right inverse `cuspIA` convergence in `s`:
`(cuspIA a s)⁻¹ (i + 1) (j + 1) - (periodA 1 (cuspNormRoots a))⁻¹ i j = O(‖s‖)`. -/
theorem cuspI_invPeriodA_succ_succ_sub_isBigO_s {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (i j : Fin (g - 1)) :
    (fun s : ℂ ↦
      (cuspIA a s)⁻¹ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ -
        (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i j)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
  obtain ⟨ha₂₂, hA₀, ha₁₁_ne, _, _, _, hsmall_O, hsmall_lim⟩ :=
    cuspIA_block_setup_s hg ha hslit
  have h22 := (isBigO_inv_borderedMat₂₂_sub ha₂₂ hA₀ ha₁₁_ne hsmall_lim i j).trans hsmall_O
  have hinv_sub := isBigO_inv_sub_of_entrywise ha₂₂ hA₀
    (fun r c ↦ (cuspI_periodA_succ_succ_isBigO_s hg ha hslit r c).trans
      isBigO_norm_sq_to_norm_cuspI) i j
  refine (h22.add hinv_sub).congr' (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [inv_cuspIA_reindex_apply hg a s (Sum.inr i) (Sum.inr j)]
  simp only [finSplitEquiv_symm_inr]; ring

/-- Top-left inverse `cuspIA` bound in `λ`: `(cuspIA a (cuspISqrt lam))⁻¹ 0 0 = O(‖λ‖^(1/4))`. -/
theorem cuspI_invPeriodA_zero_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun lam : ℂ ↦ (cuspIA a (cuspISqrt lam))⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
  have h := isBigO_comp_cuspISqrt_rpow (cuspI_invPeriodA_zero_zero_isBigO_s hg ha hslit)
  rwa [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at h

/-- Top-right inverse `cuspIA` block bound in `λ`:
`(cuspIA a (cuspISqrt lam))⁻¹ 0 (j + 1) = O(‖λ‖^(1/4))`. -/
theorem cuspI_invPeriodA_zero_succ_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (j : Fin (g - 1)) :
    (fun lam : ℂ ↦ (cuspIA a (cuspISqrt lam))⁻¹ ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
  have h := isBigO_comp_cuspISqrt_rpow (cuspI_invPeriodA_zero_succ_isBigO_s hg ha hslit j)
  rwa [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at h

/-- Lower-left inverse `cuspIA` block bound in `λ`:
`(cuspIA a (cuspISqrt lam))⁻¹ (i + 1) 0 = O(‖λ‖^(1/2))`. -/
theorem cuspI_invPeriodA_succ_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (i : Fin (g - 1)) :
    (fun lam : ℂ ↦ (cuspIA a (cuspISqrt lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
  isBigO_comp_cuspISqrt_norm (cuspI_invPeriodA_succ_zero_isBigO_s hg ha hslit i)

/-- Lower-right inverse `cuspIA` convergence in `λ`:
`(cuspIA a (cuspISqrt lam))⁻¹ (i + 1) (j + 1) - (periodA 1 (cuspNormRoots a))⁻¹ i j =
  O(‖λ‖^(1/2))`. -/
theorem cuspI_invPeriodA_succ_succ_sub_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (i j : Fin (g - 1)) :
    (fun lam : ℂ ↦
      (cuspIA a (cuspISqrt lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ -
        (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i j)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
  isBigO_comp_cuspISqrt_norm (cuspI_invPeriodA_succ_succ_sub_isBigO_s hg ha hslit i j)

end InvPeriodA

/-! ### 3. Normalized period matrix `Z_λ = cuspIZ a (cuspISqrt lam)` asymptotics -/

section NormalizedPeriodMatrix

/-- Top-left entry of `Z_λ = cuspIZ a (cuspISqrt lam)`:
`Z_λ 0 0 - Complex.I = O(‖λ‖^(1/2))`. -/
theorem cuspI_periodMatrix_zero_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun lam : ℂ ↦ cuspIZ a (cuspISqrt lam) ⟨0, by omega⟩ ⟨0, by omega⟩ - Complex.I)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have hterm1 : (fun s : ℂ ↦
      ((cuspIA a s)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ -
        (cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹) *
        cuspIB a s ⟨0, by omega⟩ ⟨0, by omega⟩) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ :=
    ((cuspI_invPeriodA_zero_zero_sub_isBigO_s hg ha hslit).mul
      (cuspI_periodB_zero_zero_isBigO_s hg ha hslit)).trans
      (isBigO_rpow_mul_rpow_one_cuspI (by norm_num))
  have hterm2 : (fun s : ℂ ↦
      ∑ k : Fin (g - 1),
        (cuspIA a s)⁻¹ ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ *
          cuspIB a s ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ :=
    isBigO_fun_sum_cuspI Finset.univ fun k _ ↦
      ((cuspI_invPeriodA_zero_succ_isBigO_s hg ha hslit k).mul
        (cuspI_periodB_succ_zero_isBigO_half hg ha hslit k)).trans
        (isBigO_rpow_mul_rpow_one_cuspI (by norm_num))
  have h_s : (fun s : ℂ ↦ cuspIZ a s ⟨0, by omega⟩ ⟨0, by omega⟩ - Complex.I)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
    refine ((hterm1.add (cuspI_periodB_div_periodA_zero_zero_isBigO_s hg ha hslit)).add
      hterm2).congr' ?_ EventuallyEq.rfl
    filter_upwards [cuspI_periodA_zero_zero_eventually_ne_zero hg ha hslit] with s hA00
    rw [← cuspIZ_eq_inv_mul, Matrix.mul_apply, sum_fin_split_cuspI (by omega : 1 ≤ g),
      div_eq_inv_mul]
    ring
  exact isBigO_comp_cuspISqrt_norm h_s

/-- Imaginary part of `Z_λ 0 0`: `(Z_λ 0 0).im - 1 = O(‖λ‖^(1/2))`. -/
theorem cuspI_periodMatrix_zero_zero_im_sub_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun lam : ℂ ↦ (cuspIZ a (cuspISqrt lam) ⟨0, by omega⟩ ⟨0, by omega⟩).im - 1)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  simpa using isBigO_im_of_complex_cuspI (cuspI_periodMatrix_zero_zero_isBigO hg ha hslit)

/-- Sub-diagonal leading expansion of `Z_λ` (`main.tex:1140`):
`Z_λ (i + 1) 0 - (A₀⁻¹ *ᵥ (cuspIDiamondCol hg a s - Complex.I • cuspIStarCol hg a s)) i =
  O(‖λ‖^(1/2))`. -/
theorem cuspI_periodMatrix_succ_zero_sub_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (i : Fin (g - 1)) :
    (fun lam : ℂ ↦
      cuspIZ a (cuspISqrt lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ -
        ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
          (cuspIDiamondCol hg a (cuspISqrt lam) - Complex.I • cuspIStarCol hg a (cuspISqrt lam))) i)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have hvec_O : (fun s : ℂ ↦
      ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ cuspIStarCol hg a s) i)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) := by
    change (fun s : ℂ ↦ ∑ k : Fin (g - 1),
      (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k * cuspIStarCol hg a s k)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ)
    exact isBigO_fun_sum_cuspI Finset.univ fun k _ ↦
      (cuspIStarCol_isBigO_s hg k).const_mul_left _
  have h1a : (fun s : ℂ ↦
      ((cuspIA a s)⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ +
        (cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹ *
          ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ cuspIStarCol hg a s) i) *
        cuspIB a s ⟨0, by omega⟩ ⟨0, by omega⟩) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ :=
    ((cuspI_invPeriodA_succ_zero_sub_isBigO_s hg ha hslit i).mul
      (cuspI_periodB_zero_zero_isBigO_s hg ha hslit)).trans
      (isBigO_rpow_mul_rpow_one_cuspI (by norm_num))
  have h1half_O : (fun s : ℂ ↦ ‖s‖ * ‖s‖ ^ (1 / 2 : ℝ)) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
    have h := (isBigO_rpow_add_cuspI (p := 1) (q := 1 / 2)).trans
      (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 : ℝ) ≤ 1 + 1 / 2))
    simpa [Real.rpow_one] using h
  have h1b : (fun s : ℂ ↦
      (cuspIB a s ⟨0, by omega⟩ ⟨0, by omega⟩ / cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩ -
        Complex.I) * ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ cuspIStarCol hg a s) i)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ :=
    ((cuspI_periodB_div_periodA_zero_zero_isBigO_s hg ha hslit).mul hvec_O).trans h1half_O
  have hterm2 : (fun s : ℂ ↦
      ∑ k : Fin (g - 1),
        ((cuspIA a s)⁻¹ ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ *
            cuspIB a s ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ -
          (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k * cuspIDiamondCol hg a s k))
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
    refine isBigO_fun_sum_cuspI Finset.univ fun k _ ↦ ?_
    have hp1 : (fun s : ℂ ↦
        ((cuspIA a s)⁻¹ ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ -
          (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k) *
          cuspIB a s ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ :=
      ((cuspI_invPeriodA_succ_succ_sub_isBigO_s hg ha hslit i k).mul
        (cuspI_periodB_succ_zero_isBigO_half hg ha hslit k)).trans h1half_O
    have hp2 : (fun s : ℂ ↦
        (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k *
          (cuspIB a s ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ - cuspIDiamondCol hg a s k))
        =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
      have hsub : (fun s : ℂ ↦ cuspIB a s ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ -
          cuspIDiamondCol hg a s k) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
        simpa [Real.rpow_one] using (cuspI_periodB_succ_zero_sub_isBigO hg ha hslit k).trans
          (isBigO_rpow_le_rpow_cuspI (by linarith [Nat.cast_nonneg (α := ℝ) k.val] :
            (1 : ℝ) ≤ (k.val : ℝ) + 3 / 2))
      exact hsub.const_mul_left _
    exact (hp1.add hp2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have h_s : (fun s : ℂ ↦
      cuspIZ a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ -
        ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
          (cuspIDiamondCol hg a s - Complex.I • cuspIStarCol hg a s)) i)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
    refine ((h1a.sub h1b).add hterm2).congr' ?_ EventuallyEq.rfl
    filter_upwards [cuspI_periodA_zero_zero_eventually_ne_zero hg ha hslit] with s hA00
    rw [← cuspIZ_eq_inv_mul, Matrix.mul_apply, sum_fin_split_cuspI (by omega : 1 ≤ g),
      Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_sub_distrib, div_eq_inv_mul]
    ring
  exact isBigO_comp_cuspISqrt_norm h_s

/-- Sub-diagonal column bound: `Z_λ (i + 1) 0 = O(‖λ‖^(1/4))`. -/
theorem cuspI_periodMatrix_succ_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (i : Fin (g - 1)) :
    (fun lam : ℂ ↦ cuspIZ a (cuspISqrt lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
  have hsub := (cuspI_periodMatrix_succ_zero_sub_isBigO hg ha hslit i).trans
    (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
  have hlead_s : (fun s : ℂ ↦
      ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
        (cuspIDiamondCol hg a s - Complex.I • cuspIStarCol hg a s)) i)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) := by
    change (fun s : ℂ ↦ ∑ k : Fin (g - 1),
      (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k *
        (cuspIDiamondCol hg a s k - Complex.I * cuspIStarCol hg a s k))
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ)
    refine isBigO_fun_sum_cuspI Finset.univ fun k _ ↦ ?_
    exact ((cuspIDiamondCol_isBigO_s hg k).sub
      ((cuspIStarCol_isBigO_s hg k).const_mul_left Complex.I)).const_mul_left _
  have hlead : (fun lam : ℂ ↦
      ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
        (cuspIDiamondCol hg a (cuspISqrt lam) - Complex.I • cuspIStarCol hg a (cuspISqrt lam))) i)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
    have h := isBigO_comp_cuspISqrt_rpow hlead_s
    rwa [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at h
  exact (hsub.add hlead).congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

/-- First-row off-diagonal bound: `Z_λ 0 (j + 1) = O(‖λ‖^(1/4))` (by Riemann symmetry of `Z_λ`). -/
theorem cuspI_periodMatrix_zero_succ_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (j : Fin (g - 1)) :
    (fun lam : ℂ ↦ cuspIZ a (cuspISqrt lam) ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
  obtain ⟨δ, hδ, hord⟩ := exists_cuspIShiftedRoots_ordered ha
  refine (cuspI_periodMatrix_succ_zero_isBigO hg ha hslit j).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (sq_pos_of_pos hδ))] with lam hlam_ne hball
  rw [mem_ball_zero_iff] at hball
  have hs0 : 0 < ‖cuspISqrt lam‖ := norm_pos_iff.mpr (cuspISqrt_ne_zero hlam_ne)
  have hs_lt : ‖cuspISqrt lam‖ < δ := by
    rw [norm_cuspISqrt]; exact (Real.sqrt_lt' hδ).mpr hball
  have hsym := Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero (hord _ hs0 hs_lt)
  exact (congrFun (congrFun hsym.eq ⟨j.val + 1, by omega⟩) ⟨0, by omega⟩).symm

/-- Lower-right block convergence: `Z_λ (i + 1) (m + 1) - Z_0 i m = O(‖λ‖^(1/2))`. -/
theorem cuspI_periodMatrix_succ_succ_sub_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (i m : Fin (g - 1)) :
    (fun lam : ℂ ↦
      cuspIZ a (cuspISqrt lam) ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a) i m)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have hB0m_lim : Tendsto (fun s : ℂ ↦ cuspIB a s ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩)
      (𝓝[≠] (0 : ℂ)) (𝓝 (cuspIB0Col a m)) := by
    simpa using ((cuspI_periodB_zero_succ_isBigO_s hg ha hslit m).trans_tendsto
      tendsto_norm_sq_zero_cuspI).add_const (cuspIB0Col a m)
  have hterm1 : (fun s : ℂ ↦
      (cuspIA a s)⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
        cuspIB a s ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
    simpa using (cuspI_invPeriodA_succ_zero_isBigO_s hg ha hslit i).mul (hB0m_lim.isBigO_one ℝ)
  have hterm2 : (fun s : ℂ ↦
      ∑ k : Fin (g - 1),
        ((cuspIA a s)⁻¹ ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ *
            cuspIB a s ⟨k.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
          (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k *
            Hyperelliptic.periodB 1 (cuspNormRoots a) k m))
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
    refine isBigO_fun_sum_cuspI Finset.univ fun k _ ↦ ?_
    have hBkm_lim : Tendsto (fun s : ℂ ↦
        cuspIB a s ⟨k.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩)
        (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.periodB 1 (cuspNormRoots a) k m)) := by
      simpa using ((cuspI_periodB_succ_succ_isBigO_s hg ha hslit k m).trans_tendsto
        tendsto_norm_sq_zero_cuspI).add_const
        (Hyperelliptic.periodB 1 (cuspNormRoots a) k m)
    have hp1 : (fun s : ℂ ↦
        ((cuspIA a s)⁻¹ ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ -
          (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k) *
          cuspIB a s ⟨k.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩)
        =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
      simpa using (cuspI_invPeriodA_succ_succ_sub_isBigO_s hg ha hslit i k).mul
        (hBkm_lim.isBigO_one ℝ)
    have hp2 : (fun s : ℂ ↦
        (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k *
          (cuspIB a s ⟨k.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
            Hyperelliptic.periodB 1 (cuspNormRoots a) k m))
        =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ :=
      ((cuspI_periodB_succ_succ_isBigO_s hg ha hslit k m).trans
        isBigO_norm_sq_to_norm_cuspI).const_mul_left _
    exact (hp1.add hp2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have h_s : (fun s : ℂ ↦
      cuspIZ a s ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a) i m)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
    refine (hterm1.add hterm2).congr' (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [← cuspIZ_eq_inv_mul, Hyperelliptic.normalizedPeriodMatrix_def,
      Matrix.mul_apply, Matrix.mul_apply, sum_fin_split_cuspI (by omega : 1 ≤ g),
      Finset.sum_sub_distrib]
    ring
  exact isBigO_comp_cuspISqrt_norm h_s

end NormalizedPeriodMatrix

/-! ### 4. Determinant and Cusp I Jacobian branch (Theorem 1.5) -/

section JacobianDeterminant

/-- Top-left `(0, 0)` imaginary part of `cuspIZ a (cuspISqrt lam)`. -/
def cuspIImL {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) : ℝ :=
  (cuspIZ a (cuspISqrt lam) ⟨0, by omega⟩ ⟨0, by omega⟩).im

/-- Top-right row-`0` imaginary part of `cuspIZ a (cuspISqrt lam)`. -/
def cuspIImU {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ)
    (j : Fin (g - 1)) : ℝ :=
  (cuspIZ a (cuspISqrt lam) ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩).im

/-- Definitional unfolding of `cuspIImU`. -/
theorem cuspIImU_def {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ)
    (j : Fin (g - 1)) :
    cuspIImU hg a lam j = (cuspIZ a (cuspISqrt lam) ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩).im := rfl

/-- Lower-right `(g - 1) × (g - 1)` imaginary block of `cuspIZ a (cuspISqrt lam)`. -/
def cuspIImV {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) :
    Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ :=
  Matrix.of fun i j ↦ (cuspIZ a (cuspISqrt lam) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩).im

/-- Limiting `(g - 1) × (g - 1)` imaginary period matrix of the normalization `cuspNormRoots a`. -/
def cuspIImV₀ {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ :=
  (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im

/-- Definitional unfolding of `cuspIImV₀`. -/
theorem cuspIImV₀_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    cuspIImV₀ a = (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im := rfl

/-- Bordered-block asymptotic setup for `Im (cuspIZ a (cuspISqrt lam))` near `lam = 0`. -/
lemma cuspI_im_periodMatrix_bordered_setup {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    let ε : ℂ → ℝ := fun lam ↦ ‖lam‖ ^ (1 / 4 : ℝ)
    (cuspIImV₀ a).PosDef ∧
    (∀ᶠ lam in 𝓝[≠] (0 : ℂ), (cuspIImV hg a lam).IsSymm) ∧
    Tendsto ε (𝓝[≠] (0 : ℂ)) (𝓝 0) ∧
    (∀ᶠ lam in 𝓝[≠] (0 : ℂ),
      ((cuspIZ a (cuspISqrt lam)).map Complex.im).reindex
        (finSplitEquiv (by omega : 1 ≤ g)) (finSplitEquiv (by omega : 1 ≤ g)) =
        Matrix.borderedSymm (cuspIImL hg a lam) (cuspIImU hg a lam) (cuspIImV hg a lam)) ∧
    ((fun lam ↦ cuspIImL hg a lam - 1) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ (ε lam) ^ 2) ∧
    (∀ i : Fin (g - 1), (fun lam ↦ cuspIImU hg a lam i) =O[𝓝[≠] (0 : ℂ)] ε) ∧
    (∀ i j : Fin (g - 1),
      (fun lam ↦ cuspIImV hg a lam i j - cuspIImV₀ a i j) =O[𝓝[≠] (0 : ℂ)]
        fun lam ↦ (ε lam) ^ 2) := by
  intro ε
  have hV₀ : (cuspIImV₀ a).PosDef :=
    Hyperelliptic.posDef_im_normalizedPeriodMatrix one_ne_zero (isOrderedModuli_cuspNormRoots ha)
  obtain ⟨δ, hδ, hord⟩ := exists_cuspIShiftedRoots_ordered ha
  have hev_ord : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ),
      Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a (cuspISqrt lam)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (sq_pos_of_pos hδ))] with lam hlam_ne hball
    rw [mem_ball_zero_iff] at hball
    have hs0 : 0 < ‖cuspISqrt lam‖ := norm_pos_iff.mpr (cuspISqrt_ne_zero hlam_ne)
    have hs_lt : ‖cuspISqrt lam‖ < δ := by
      rw [norm_cuspISqrt]; exact (Real.sqrt_lt' hδ).mpr hball
    exact hord _ hs0 hs_lt
  have hsymm_all : ∀ᶠ lam in 𝓝[≠] (0 : ℂ),
      ((cuspIZ a (cuspISqrt lam)).map Complex.im).IsSymm :=
    hev_ord.mono fun _ h ↦
      (Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero h).map Complex.im
  have hV_symm : ∀ᶠ lam in 𝓝[≠] (0 : ℂ), (cuspIImV hg a lam).IsSymm := by
    filter_upwards [hsymm_all] with lam hsym
    ext i j; exact congrFun (congrFun hsym.eq ⟨i.val + 1, by omega⟩) ⟨j.val + 1, by omega⟩
  have hε : Tendsto ε (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_rpow_nhdsWithin_zero (by norm_num)
  have hreidx : ∀ᶠ lam in 𝓝[≠] (0 : ℂ),
      ((cuspIZ a (cuspISqrt lam)).map Complex.im).reindex
        (finSplitEquiv (by omega : 1 ≤ g)) (finSplitEquiv (by omega : 1 ≤ g)) =
        Matrix.borderedSymm (cuspIImL hg a lam) (cuspIImU hg a lam) (cuspIImV hg a lam) :=
    hsymm_all.mono fun _ hsym ↦ borderedSymm_eq_reindex (by omega : 1 ≤ g) hsym
  have hε2 : ∀ lam : ℂ, lam ≠ 0 → (ε lam) ^ 2 = ‖lam‖ ^ (1 / 2 : ℝ) := fun lam hlam ↦ by
    have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    dsimp only [ε]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; norm_num
  have hLO : (fun lam ↦ cuspIImL hg a lam - 1) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ (ε lam) ^ 2 := by
    refine (cuspI_periodMatrix_zero_zero_im_sub_isBigO hg ha hslit).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (hε2 lam hlam).symm
  have huO : ∀ i : Fin (g - 1), (fun lam ↦ cuspIImU hg a lam i) =O[𝓝[≠] (0 : ℂ)] ε := fun i ↦
    isBigO_im_of_complex_cuspI (cuspI_periodMatrix_zero_succ_isBigO hg ha hslit i)
  have hVO : ∀ i j : Fin (g - 1),
      (fun lam ↦ cuspIImV hg a lam i j - cuspIImV₀ a i j) =O[𝓝[≠] (0 : ℂ)]
        fun lam ↦ (ε lam) ^ 2 := fun i j ↦ by
    refine (isBigO_im_of_complex_cuspI
      (cuspI_periodMatrix_succ_succ_sub_isBigO hg ha hslit i j)).congr'
      (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (hε2 lam hlam).symm
  exact ⟨hV₀, hV_symm, hε, hreidx, hLO, huO, hVO⟩

private lemma cuspI_im_borderedSymm_tendsto_inv {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    Tendsto
      (fun lam ↦ (Matrix.borderedSymm (cuspIImL hg a lam) (cuspIImU hg a lam)
        (cuspIImV hg a lam))⁻¹)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (Matrix.borderedSymm (1 : ℝ) (0 : Fin (g - 1) → ℝ) (cuspIImV₀ a))⁻¹) := by
  obtain ⟨hV₀, _, _, _, hLO, huO, hVO⟩ := cuspI_im_periodMatrix_bordered_setup hg ha hslit
  have hε2_lim : Tendsto (fun lam : ℂ ↦ (‖lam‖ ^ (1 / 4 : ℝ)) ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (tendsto_rpow_nhdsWithin_zero (p := 1 / 4) (by norm_num)).pow 2
  have hM_lim : Tendsto
      (fun lam ↦ Matrix.borderedSymm (cuspIImL hg a lam) (cuspIImU hg a lam)
        (cuspIImV hg a lam))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (Matrix.borderedSymm (1 : ℝ) (0 : Fin (g - 1) → ℝ) (cuspIImV₀ a))) := by
    refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
    rcases p with p | p <;> rcases q with q | q
    · fin_cases p; fin_cases q
      simpa [Matrix.borderedSymm_apply₁₁] using (hLO.trans_tendsto hε2_lim).add_const (1 : ℝ)
    · fin_cases p
      simpa [Matrix.borderedSymm_apply₁₂] using
        (huO q).trans_tendsto (tendsto_rpow_nhdsWithin_zero (by norm_num))
    · fin_cases q
      simpa [Matrix.borderedSymm_apply₂₁] using
        (huO p).trans_tendsto (tendsto_rpow_nhdsWithin_zero (by norm_num))
    · simpa [Matrix.borderedSymm_apply₂₂] using
        ((hVO p q).trans_tendsto hε2_lim).add_const (cuspIImV₀ a p q)
  have hM0_pd : (Matrix.borderedSymm (1 : ℝ) (0 : Fin (g - 1) → ℝ) (cuspIImV₀ a)).PosDef :=
    (Matrix.posDef_borderedSymm_iff 1 (0 : Fin (g - 1) → ℝ)
      (Matrix.isHermitian_iff_isSymm.mp hV₀.isHermitian)).mpr ⟨hV₀, by simp⟩
  exact tendsto_inv_of_tendsto hM_lim (isUnit_iff_ne_zero.mpr hM0_pd.det_pos.ne')

/-- Determinant asymptotic for `Im Z_λ` under Cusp I degeneration (eq. `(1433)`):
`det (Im Z_λ) - det (Im Z_0) = O(‖λ‖^(1/2))`. -/
theorem cuspI_det_im_periodMatrix_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun lam : ℂ ↦
      ((cuspIZ a (cuspISqrt lam)).map Complex.im).det -
        ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im).det)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨hV₀, hV_symm, hε, hreidx, hLO, huO, hVO⟩ :=
    cuspI_im_periodMatrix_bordered_setup hg ha hslit
  refine ((isBigO_det_borderedSymm_nondeg hV₀ hV_symm hε hLO huO hVO).trans
    isBigO_rpow_sq_to_half_cuspI).congr' ?_ EventuallyEq.rfl
  filter_upwards [hreidx] with lam hlam
  rw [← det_reindex_finSplitEquiv (by omega : 1 ≤ g), hlam]; rfl

/-- **Theorem 1.5 (Cusp I branch)**:
`log (det (Im Z_λ))⁻¹ = -log (det (Im Z_0)) + O(‖λ‖^(1/2))`. -/
theorem cuspI_log_inv_det_im_periodMatrix_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun lam : ℂ ↦
      Real.log (((cuspIZ a (cuspISqrt lam)).map Complex.im).det)⁻¹ -
        (-Real.log ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map
          Complex.im).det))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨hV₀, hV_symm, hε, hreidx, hLO, huO, hVO⟩ :=
    cuspI_im_periodMatrix_bordered_setup hg ha hslit
  refine ((isBigO_log_inv_det_borderedSymm_nondeg hV₀ hV_symm hε hLO huO hVO).trans
    isBigO_rpow_sq_to_half_cuspI).congr' ?_ EventuallyEq.rfl
  filter_upwards [hreidx] with lam hlam
  rw [← det_reindex_finSplitEquiv (by omega : 1 ≤ g), hlam]; rfl

end JacobianDeterminant

/-! ### 5. Main Cusp I Bergman kernel asymptotics (Theorem 1.2) -/

section MainTheoremCuspI

private lemma cuspI_evalPoly_ratio_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
      Real.log ‖Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam)) (z ^ 2)‖ -
        Real.log ‖z ^ 6 * outerPoly a (z ^ 2)‖)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  have hz4_ne : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
  have hz6_ne : z ^ 6 ≠ 0 := pow_ne_zero 6 hz
  have hP_ne : outerPoly a (z ^ 2) ≠ 0 := (outerPoly_ne_zero_iff a (z ^ 2)).mpr hza
  have hbase_pos : 0 < ‖z ^ 6 * outerPoly a (z ^ 2)‖ :=
    norm_pos_iff.mpr (mul_ne_zero hz6_ne hP_ne)
  let r : ℂ → ℝ := fun lam ↦ ‖1 - lam / z ^ 4‖ - 1
  have hrO : r =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
    refine Asymptotics.IsBigO.of_bound (‖z ^ 4‖⁻¹) ?_
    filter_upwards [self_mem_nhdsWithin] with lam _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg lam)]
    have hle : |‖1 - lam / z ^ 4‖ - 1| ≤ ‖(1 - lam / z ^ 4) - 1‖ := by
      rw [← norm_one (α := ℂ)]; exact abs_norm_sub_norm_le (1 - lam / z ^ 4) 1
    rw [sub_sub_cancel_left, norm_neg, norm_div] at hle
    linarith [show ‖lam‖ / ‖z ^ 4‖ = ‖z ^ 4‖⁻¹ * ‖lam‖ by ring]
  have hr_lim : Tendsto r (𝓝[≠] (0 : ℂ)) (𝓝 0) := hrO.trans_tendsto tendsto_norm_zero_cuspI
  refine (isBigO_log_one_add_cuspI hr_lim hrO).congr' ?_ EventuallyEq.rfl
  filter_upwards [hr_lim.eventually (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2))] with lam hlam
  have h1r : 0 < 1 + r lam := by linarith [hlam.1]
  have hfac : ‖Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam)) (z ^ 2)‖ =
      ‖z ^ 6 * outerPoly a (z ^ 2)‖ * (1 + r lam) := by
    have heq : Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam)) (z ^ 2) =
        z ^ 6 * outerPoly a (z ^ 2) * (1 - lam / z ^ 4) := by
      rw [evalPoly_cuspIRoots (by omega : 1 ≤ g), cuspISqrt_sq]
      field_simp [hz4_ne]
    rw [heq, norm_mul]; dsimp only [r]; ring
  rw [hfac, Real.log_mul hbase_pos.ne' h1r.ne']; ring

/-- Eventually nonvanishing of `evalPoly 1 (cuspIRoots a (cuspISqrt lam)) (z ^ 2)` near `0`. -/
lemma cuspI_evalPoly_eventually_ne_zero {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ),
      Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam)) (z ^ 2) ≠ 0 := by
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hP_ne : outerPoly a (z ^ 2) ≠ 0 := (outerPoly_ne_zero_iff a (z ^ 2)).mpr hza
  filter_upwards [nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (0 : ℂ) (pow_pos (norm_pos_iff.mpr hz) 4))] with lam hball
  rw [mem_ball_zero_iff] at hball
  rw [evalPoly_cuspIRoots (by omega : 1 ≤ g), cuspISqrt_sq]
  have h1 : (z ^ 2) ^ 2 - lam ≠ 0 := fun h0 ↦ by
    have := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_pow, norm_pow, ← pow_mul] at this
    linarith [show ‖z‖ ^ (2 * 2) = ‖z‖ ^ 4 by norm_num]
  exact mul_ne_zero (mul_ne_zero hz2_ne h1) hP_ne

/-- Eventually ordered moduli of `cuspIShiftedRoots a (cuspISqrt lam)` near `lam = 0`. -/
lemma eventually_cuspIShifted_ordered_lam {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) :
    ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ),
      Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a (cuspISqrt lam)) := by
  obtain ⟨δ, hδ, hord⟩ := exists_cuspIShiftedRoots_ordered ha
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (sq_pos_of_pos hδ))] with lam hlam_ne hball
  rw [mem_ball_zero_iff] at hball
  have hs0 : 0 < ‖cuspISqrt lam‖ := norm_pos_iff.mpr (cuspISqrt_ne_zero hlam_ne)
  have hs_lt : ‖cuspISqrt lam‖ < δ := by rw [norm_cuspISqrt]; exact (Real.sqrt_lt' hδ).mpr hball
  exact hord _ hs0 hs_lt

private lemma bergmanKernelZ_pos_cuspI {g : ℕ} (hg : 1 ≤ g) {r : Fin (2 * g + 1) → ℂ}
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

/-- `O(‖λ‖^(1/2))` log-modulus ratio bound for `evalPoly 1 (cuspIRoots a (cuspISqrt lam))`. -/
lemma cuspI_evalPoly_ratio_half_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
      Real.log ‖Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam)) (z ^ 2)‖ -
        Real.log ‖z ^ 6 * outerPoly a (z ^ 2)‖)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
  (cuspI_evalPoly_ratio_isBigO hg hz hza).trans
    ((isBigO_rpow_le_rpow_cuspI (by norm_num : (1 / 2 : ℝ) ≤ 1)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.rpow_one]) EventuallyEq.rfl)

/-- **Theorem 1.2 for the genuine Bergman kernel (`O(‖λ‖^(1/2))`)**:
`log k_λ(z) - log k_0(z) = O(‖λ‖^(1/2))`. -/
theorem cuspI_log_bergmanKernelZ_isBigO_half {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
      Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z) -
        Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hP_ne : outerPoly a (z ^ 2) ≠ 0 := (outerPoly_ne_zero_iff a (z ^ 2)).mpr hza
  have h0_ne : Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) ≠ 0 := by
    rw [evalPoly_cuspNormRoots]; exact mul_ne_zero hz2_ne hP_ne
  obtain ⟨hV₀, hV_symm, hε, hreidx, hLO, huO, hVO⟩ :=
    cuspI_im_periodMatrix_bordered_setup hg ha hslit
  let w₀ : ℂ → ℂ := fun lam ↦
    ((cuspIA a (cuspISqrt lam))⁻¹ *ᵥ Hyperelliptic.monomialVec g (z ^ 2)) ⟨0, by omega⟩
  let w : ℂ → Fin (g - 1) → ℂ := fun lam i ↦
    ((cuspIA a (cuspISqrt lam))⁻¹ *ᵥ Hyperelliptic.monomialVec g (z ^ 2)) ⟨i.val + 1, by omega⟩
  let w_lim : Fin (g - 1) → ℂ :=
    (z ^ 2) • ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
      Hyperelliptic.monomialVec (g - 1) (z ^ 2))
  have hw₀_O : w₀ =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
    have hsplit : ∀ lam, w₀ lam =
        (cuspIA a (cuspISqrt lam))⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ +
        ∑ k : Fin (g - 1),
          (cuspIA a (cuspISqrt lam))⁻¹ ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ *
            (z ^ 2) ^ (k.val + 1) := fun lam ↦ by
      dsimp only [w₀]; rw [Matrix.mulVec, dotProduct, sum_fin_split_cuspI (by omega : 1 ≤ g)]
      simp only [Hyperelliptic.monomialVec_apply, pow_zero, mul_one]
    rw [show w₀ = fun lam ↦ _ from funext hsplit]
    refine (cuspI_invPeriodA_zero_zero_isBigO hg ha hslit).add
      (isBigO_fun_sum_cuspI Finset.univ fun k _ ↦ ?_)
    exact ((cuspI_invPeriodA_zero_succ_isBigO hg ha hslit k).const_mul_left
      ((z ^ 2) ^ (k.val + 1))).congr' (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl
  have hw_sub_O : ∀ i : Fin (g - 1),
      (fun lam : ℂ ↦ w lam i - w_lim i) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    intro i
    have hsplit : ∀ lam, w lam i - w_lim i =
        (cuspIA a (cuspISqrt lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ +
        ∑ k : Fin (g - 1),
          ((cuspIA a (cuspISqrt lam))⁻¹ ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ -
            (Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ i k) * (z ^ 2) ^ (k.val + 1) :=
      fun lam ↦ by
        dsimp only [w, w_lim]
        rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          sum_fin_split_cuspI (by omega : 1 ≤ g), Matrix.mulVec, dotProduct, Finset.mul_sum,
          add_sub_assoc, ← Finset.sum_sub_distrib]
        simp only [Hyperelliptic.monomialVec_apply, pow_zero, mul_one, pow_succ']
        exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
    simp_rw [hsplit]
    refine (cuspI_invPeriodA_succ_zero_isBigO hg ha hslit i).add
      (isBigO_fun_sum_cuspI Finset.univ fun k _ ↦ ?_)
    exact ((cuspI_invPeriodA_succ_succ_sub_isBigO hg ha hslit i k).const_mul_left
      ((z ^ 2) ^ (k.val + 1))).congr' (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl
  have hM_nondeg := isBigO_inv_borderedSymm_quadForm_nondeg hV₀ hV_symm hε hLO huO hVO 0 w_lim
  have hM_inv := cuspI_im_borderedSymm_tendsto_inv hg ha hslit
  let W : ℂ → Fin 1 ⊕ Fin (g - 1) → ℂ := fun lam ↦ Sum.elim (fun _ : Fin 1 ↦ w₀ lam) (w lam)
  let W₀ : Fin 1 ⊕ Fin (g - 1) → ℂ := Sum.elim (fun _ : Fin 1 ↦ (0 : ℂ)) w_lim
  have hW_sub : ∀ p : Fin 1 ⊕ Fin (g - 1),
      (fun lam ↦ W lam p - W₀ p) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
    rintro (p | p)
    · fin_cases p; simpa [W, W₀] using hw₀_O
    · exact (hw_sub_O p).trans (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
  have hquad_pert : (fun lam : ℂ ↦
      ((star (W lam)) ⬝ᵥ
          ((Matrix.borderedSymm (cuspIImL hg a lam) (cuspIImU hg a lam)
            (cuspIImV hg a lam))⁻¹.map Complex.ofReal *ᵥ W lam)).re -
        ((star W₀) ⬝ᵥ
          ((Matrix.borderedSymm (cuspIImL hg a lam) (cuspIImU hg a lam)
            (cuspIImV hg a lam))⁻¹.map Complex.ofReal *ᵥ W₀)).re)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    let M : ℂ → Matrix (Fin 1 ⊕ Fin (g - 1)) (Fin 1 ⊕ Fin (g - 1)) ℝ := fun lam ↦
      Matrix.borderedSymm (cuspIImL hg a lam) (cuspIImU hg a lam) (cuspIImV hg a lam)
    have hdiff_eq : ∀ lam,
        ((star (W lam)) ⬝ᵥ ((M lam)⁻¹.map Complex.ofReal *ᵥ W lam)).re -
          ((star W₀) ⬝ᵥ ((M lam)⁻¹.map Complex.ofReal *ᵥ W₀)).re =
        ∑ p : Fin 1 ⊕ Fin (g - 1), ∑ q : Fin 1 ⊕ Fin (g - 1),
          (M lam)⁻¹ p q *
            ((conj (W lam p - W₀ p) * (W lam q - W₀ q)).re +
              (conj (W lam p - W₀ p) * W₀ q).re +
              (conj (W₀ p) * (W lam q - W₀ q)).re) := fun lam ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
        Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [show conj (W lam p) * ((M lam)⁻¹ p q * W lam q) =
          ((M lam)⁻¹ p q : ℂ) * (conj (W lam p) * W lam q) by ring,
        show conj (W₀ p) * ((M lam)⁻¹ p q * W₀ q) =
          ((M lam)⁻¹ p q : ℂ) * (conj (W₀ p) * W₀ q) by ring,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_sub]
      congr 1
      have hring : conj (W lam p) * W lam q - conj (W₀ p) * W₀ q =
          conj (W lam p - W₀ p) * (W lam q - W₀ q) + conj (W lam p - W₀ p) * W₀ q +
            conj (W₀ p) * (W lam q - W₀ q) := by
        rw [map_sub]; ring
      rw [← Complex.sub_re, hring, Complex.add_re, Complex.add_re]
    let M₀ : Matrix (Fin 1 ⊕ Fin (g - 1)) (Fin 1 ⊕ Fin (g - 1)) ℝ :=
      Matrix.borderedSymm (1 : ℝ) (0 : Fin (g - 1) → ℝ) (cuspIImV₀ a)
    have hM₀_pd : M₀.PosDef :=
      (Matrix.posDef_borderedSymm_iff 1 (0 : Fin (g - 1) → ℝ)
        (Matrix.isHermitian_iff_isSymm.mp hV₀.isHermitian)).mpr ⟨hV₀, by simp⟩
    have hM₀_inv_eq : M₀⁻¹ =
        Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (cuspIImV₀ a)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      have hM0_blk : M₀ = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (cuspIImV₀ a) := by
        ext (p | p) (q | q)
        · fin_cases p; fin_cases q; simp [M₀, Matrix.borderedSymm_apply₁₁]
        · fin_cases p; simp [M₀, Matrix.borderedSymm_apply₁₂]
        · fin_cases q; simp [M₀, Matrix.borderedSymm_apply₂₁]
        · simp [M₀, Matrix.borderedSymm_apply₂₂]
      rw [hM0_blk, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV₀.det_pos.ne')]
    have hM_entry_O : ∀ p q, (fun lam ↦ M lam p q - M₀ p q) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := fun p q ↦ by
      rcases p with p | p <;> rcases q with q | q
      · fin_cases p; fin_cases q
        simpa [M, M₀, Matrix.borderedSymm_apply₁₁] using
          (hLO.trans isBigO_rpow_sq_to_half_cuspI).trans
            (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
      · fin_cases p; simpa [M, M₀, Matrix.borderedSymm_apply₁₂] using huO q
      · fin_cases q; simpa [M, M₀, Matrix.borderedSymm_apply₂₁] using huO p
      · simpa [M, M₀, Matrix.borderedSymm_apply₂₂] using
          ((hVO p q).trans isBigO_rpow_sq_to_half_cuspI).trans
            (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
    have hM_lim : Tendsto M (𝓝[≠] (0 : ℂ)) (𝓝 M₀) := by
      refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
      simpa using ((hM_entry_O p q).trans_tendsto
        (tendsto_rpow_nhdsWithin_zero (by norm_num))).add_const (M₀ p q)
    have hM_inv_sub : ∀ p q, (fun lam ↦ (M lam)⁻¹ p q - M₀⁻¹ p q) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) :=
      isBigO_inv_sub_of_entrywise hM_lim (isUnit_iff_ne_zero.mpr hM₀_pd.det_pos.ne') hM_entry_O
    change (fun lam : ℂ ↦
      ((star (W lam)) ⬝ᵥ ((M lam)⁻¹.map Complex.ofReal *ᵥ W lam)).re -
        ((star W₀) ⬝ᵥ ((M lam)⁻¹.map Complex.ofReal *ᵥ W₀)).re) =O[𝓝[≠] (0 : ℂ)] _
    simp_rw [hdiff_eq]
    refine isBigO_fun_sum_cuspI Finset.univ fun p _ ↦ isBigO_fun_sum_cuspI Finset.univ fun q _ ↦ ?_
    have hM_pq_O1 : (fun lam ↦ (M lam)⁻¹ p q) =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM_inv p) q).isBigO_one ℝ
    have hconj_sub : (fun lam ↦ conj (W lam p - W₀ p)) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) :=
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ by
        rw [one_mul, Complex.norm_conj])).trans (hW_sub p)
    have hquarter_mul : (fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) * ‖lam‖ ^ (1 / 4 : ℝ))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
      isBigO_rpow_mul_rpow_cuspI (by norm_num)
    have ht1 : (fun lam ↦ (M lam)⁻¹ p q * (conj (W lam p - W₀ p) * (W lam q - W₀ q)).re)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
      simpa using hM_pq_O1.mul (isBigO_re_of_complex_cuspI ((hconj_sub.mul (hW_sub q)).trans
        hquarter_mul))
    have ht2 : (fun lam ↦ (M lam)⁻¹ p q * (conj (W lam p - W₀ p) * W₀ q).re)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
      rcases p with p | p
      · rcases q with q | q
        · fin_cases q; simp only [W₀, Sum.elim_inl, mul_zero, Complex.zero_re]
          exact Asymptotics.isBigO_zero _ _
        · have hM_off : (fun lam ↦ (M lam)⁻¹ (Sum.inl p) (Sum.inr q)) =O[𝓝[≠] (0 : ℂ)]
              fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
            simpa [hM₀_inv_eq] using hM_inv_sub (Sum.inl p) (Sum.inr q)
          have hfac : (fun lam ↦ (conj (W lam (Sum.inl p) - W₀ (Sum.inl p)) *
              W₀ (Sum.inr q)).re) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) :=
            isBigO_re_of_complex_cuspI ((hconj_sub.const_mul_left (W₀ (Sum.inr q))).congr'
              (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl)
          exact (hM_off.mul hfac).trans hquarter_mul
      · have hcp : (fun lam ↦ conj (W lam (Sum.inr p) - W₀ (Sum.inr p))) =O[𝓝[≠] (0 : ℂ)]
            fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
          (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ by
            rw [one_mul, Complex.norm_conj]; rfl)).trans (hw_sub_O p)
        have hfac : (fun lam ↦ (conj (W lam (Sum.inr p) - W₀ (Sum.inr p)) * W₀ q).re)
            =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
          isBigO_re_of_complex_cuspI ((hcp.const_mul_left (W₀ q)).congr'
            (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl)
        simpa using hM_pq_O1.mul hfac
    have ht3 : (fun lam ↦ (M lam)⁻¹ p q * (conj (W₀ p) * (W lam q - W₀ q)).re)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
      rcases q with q | q
      · rcases p with p | p
        · fin_cases p; simp only [W₀, Sum.elim_inl, map_zero, zero_mul, Complex.zero_re, mul_zero]
          exact Asymptotics.isBigO_zero _ _
        · have hM_off : (fun lam ↦ (M lam)⁻¹ (Sum.inr p) (Sum.inl q)) =O[𝓝[≠] (0 : ℂ)]
              fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
            simpa [hM₀_inv_eq] using hM_inv_sub (Sum.inr p) (Sum.inl q)
          have hfac : (fun lam ↦ (conj (W₀ (Sum.inr p)) *
              (W lam (Sum.inl q) - W₀ (Sum.inl q))).re) =O[𝓝[≠] (0 : ℂ)]
              fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) :=
            isBigO_re_of_complex_cuspI ((hW_sub (Sum.inl q)).const_mul_left (conj (W₀ (Sum.inr p))))
          exact (hM_off.mul hfac).trans hquarter_mul
      · have hfac : (fun lam ↦ (conj (W₀ p) * (W lam (Sum.inr q) - W₀ (Sum.inr q))).re)
            =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
          isBigO_re_of_complex_cuspI ((hw_sub_O q).const_mul_left (conj (W₀ p)))
        simpa using hM_pq_O1.mul hfac
    exact ((ht1.add ht2).add ht3).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  let Q : ℂ → ℝ := fun lam ↦ Matrix.siegelQuadForm (cuspIZ a (cuspISqrt lam))
    ((cuspIA a (cuspISqrt lam))⁻¹ *ᵥ Hyperelliptic.monomialVec g (z ^ 2))
  let Q₀ : ℝ := ‖z‖ ^ 4 * Matrix.siegelQuadForm
    (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
    ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ Hyperelliptic.monomialVec (g - 1) (z ^ 2))
  have hQ₀_eq : Q₀ = ((star w_lim) ⬝ᵥ ((cuspIImV₀ a)⁻¹.map Complex.ofReal *ᵥ w_lim)).re := by
    dsimp only [Q₀, w_lim, cuspIImV₀]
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
  have hQ_sub_O : (fun lam ↦ Q lam - Q₀) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    have hM_nondeg' : (fun lam : ℂ ↦
        ((star W₀) ⬝ᵥ
            ((Matrix.borderedSymm (cuspIImL hg a lam) (cuspIImU hg a lam)
              (cuspIImV hg a lam))⁻¹.map Complex.ofReal *ᵥ W₀)).re - Q₀)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
      (hM_nondeg.trans isBigO_rpow_sq_to_half_cuspI).congr' (Eventually.of_forall fun _ ↦ by
        simp only [W₀, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, map_zero, zero_mul, Complex.zero_re, mul_zero, add_zero,
            hQ₀_eq]) EventuallyEq.rfl
    refine (hquad_pert.add hM_nondeg').congr' ?_ EventuallyEq.rfl
    filter_upwards [hreidx] with lam hlam
    have hW_eq : ((cuspIA a (cuspISqrt lam))⁻¹ *ᵥ Hyperelliptic.monomialVec g (z ^ 2)) ∘
        (finSplitEquiv (by omega : 1 ≤ g)).symm = W lam := by
      ext (j | j)
      · fin_cases j; rfl
      · rfl
    have hQ_eq : Q lam = ((star (W lam)) ⬝ᵥ
        ((Matrix.borderedSymm (cuspIImL hg a lam) (cuspIImU hg a lam)
          (cuspIImV hg a lam))⁻¹.map Complex.ofReal *ᵥ W lam)).re := by
      dsimp only [Q]; rw [siegelQuadForm_reindex_finSplitEquiv (by omega : 1 ≤ g), hlam, hW_eq]
    rw [hQ_eq]; ring
  have hlogQ_O : (fun lam ↦ Real.log (Q lam) - Real.log Q₀)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    let r : ℂ → ℝ := fun lam ↦ (Q lam - Q₀) / Q₀
    have hrO : r =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
      simpa [r, div_eq_inv_mul] using hQ_sub_O.const_mul_left Q₀⁻¹
    have hr_lim : Tendsto r (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      hrO.trans_tendsto (tendsto_rpow_nhdsWithin_zero (by norm_num))
    refine (isBigO_log_one_add_cuspI hr_lim hrO).congr' ?_ EventuallyEq.rfl
    filter_upwards [hr_lim.eventually (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2))] with lam hlam
    have h1r : 0 < 1 + r lam := by linarith [hlam.1]
    have hQeq : Q lam = Q₀ * (1 + r lam) := by dsimp only [r]; field_simp [hQ₀_pos.ne']; ring
    rw [hQeq, Real.log_mul hQ₀_pos.ne' h1r.ne']; ring
  refine (hlogQ_O.sub (cuspI_evalPoly_ratio_half_isBigO hg hz hza)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_cuspIShifted_ordered_lam ha,
    cuspI_evalPoly_eventually_ne_zero hg hz hza,
    (hQ_sub_O.trans_tendsto (tendsto_rpow_nhdsWithin_zero (by norm_num))).eventually
      (Ioi_mem_nhds (neg_lt_zero.mpr hQ₀_pos))] with lam hord hlam_poly_ne hQpos_sub
  have hQpos : 0 < Q lam := by linarith
  have h4z_pos : 0 < 4 * ‖z‖ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hz4_pos : 0 < ‖z‖ ^ 4 := pow_pos (norm_pos_iff.mpr hz) 4
  have hQ0base_pos : 0 < Matrix.siegelQuadForm
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
      ((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
        Hyperelliptic.monomialVec (g - 1) (z ^ 2)) :=
    pos_of_mul_pos_right hQ₀_pos hz4_pos.le
  rw [bergmanKernelZ_cuspIRoots_eq_siegelQuadForm (by omega : 1 ≤ g) hord z,
    Hyperelliptic.bergmanKernelZ_eq_siegelQuadForm one_ne_zero hord0 z]
  have hnorm_fac : ‖z ^ 2 * (z ^ 4 - (cuspISqrt lam) ^ 2) * outerPoly a (z ^ 2)‖ =
      ‖Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam)) (z ^ 2)‖ := by
    rw [evalPoly_cuspIRoots (by omega : 1 ≤ g)]; ring_nf
  have hz6_norm : ‖z ^ 6 * outerPoly a (z ^ 2)‖ =
      ‖z‖ ^ 4 * ‖Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2)‖ := by
    rw [evalPoly_cuspNormRoots, norm_mul, norm_mul, norm_pow, norm_pow]; ring
  rw [hnorm_fac, hz6_norm,
    Real.log_div (mul_pos h4z_pos hQpos).ne' (norm_pos_iff.mpr hlam_poly_ne).ne',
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

/-- **Theorem 1.2 for the genuine Bergman kernel (`O(‖λ‖^(1/4))`)**:
`log k_λ(z) - log k_0(z) = O(‖λ‖^(1/4))`. -/
theorem cuspI_log_bergmanKernelZ_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
      Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z) -
        Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) :=
  (cuspI_log_bergmanKernelZ_isBigO_half hg ha hslit hz hza).trans
    (isBigO_rpow_le_rpow_cuspI (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))

/-- **Theorem 1.2(i) for the genuine Bergman kernel**:
`bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z → bergmanKernelZ 1 (cuspNormRoots a) z`
as `λ → 0` (`λ ≠ 0`). -/
theorem cuspI_bergmanKernelZ_tendsto {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦ Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)
      (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have h0_ne : Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) ≠ 0 := by
    rw [evalPoly_cuspNormRoots]
    exact mul_ne_zero (pow_ne_zero 2 hz) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)
  have hk0_pos := bergmanKernelZ_pos_cuspI (by omega : 1 ≤ g - 1) hord0 hz h0_ne
  have hlog_lim : Tendsto
      (fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))) := by
    simpa using ((cuspI_log_bergmanKernelZ_isBigO_half hg ha hslit hz hza).trans_tendsto
      (tendsto_rpow_nhdsWithin_zero (by norm_num))).add_const
      (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))
  have hexp_lim : Tendsto
      (fun lam : ℂ ↦
        Real.exp (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) := by
    simpa only [Function.comp_def, Real.exp_log hk0_pos] using
      (Real.continuous_exp.tendsto _).comp hlog_lim
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_cuspIShifted_ordered_lam ha,
    cuspI_evalPoly_eventually_ne_zero hg hz hza] with lam hord hlam_poly_ne
  rw [bergmanKernelZ_cuspIRoots_eq_siegelQuadForm (by omega : 1 ≤ g) hord z]
  have hA_unit := Hyperelliptic.isUnit_det_periodA one_ne_zero hord
  have hshift_unit : IsUnit (Hyperelliptic.shiftMatrix g (cuspISqrt lam)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Hyperelliptic.isUnit_shiftMatrix g (cuspISqrt lam))
  have hcuspA_unit : IsUnit (cuspIA a (cuspISqrt lam)).det := by
    rw [cuspIA_def, Matrix.det_mul]; exact hshift_unit.mul hA_unit
  have hv_ne : (cuspIA a (cuspISqrt lam))⁻¹ *ᵥ Hyperelliptic.monomialVec g (z ^ 2) ≠ 0 :=
    fun h0 ↦ by
      have hm := congrArg (cuspIA a (cuspISqrt lam) *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hcuspA_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hm
      exact Hyperelliptic.monomialVec_ne_zero (by omega : 1 ≤ g) (z ^ 2) hm
  have hden_ne : z ^ 2 * (z ^ 4 - (cuspISqrt lam) ^ 2) * outerPoly a (z ^ 2) ≠ 0 := by
    rwa [show z ^ 2 * (z ^ 4 - (cuspISqrt lam) ^ 2) * outerPoly a (z ^ 2) =
      Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam)) (z ^ 2) by
      rw [evalPoly_cuspIRoots (by omega : 1 ≤ g)]; ring]
  exact Real.exp_log (div_pos
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hz)))
      (Matrix.siegelQuadForm_pos
        (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord) hv_ne))
    (norm_pos_iff.mpr hden_ne))

end MainTheoremCuspI

end

end Papers.arxiv_2005_11826
