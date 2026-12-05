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

public import Papers.arxiv_2005_11826.CuspI

/-!
# Cusp I Unnormalized Kernel Asymptotics and Genus-Two Specializations (Section 5)

This module completes the Cusp I degeneration package for Robert Xin Dong, *Boundary asymptotics
of the relative Bergman kernel metric for curves* (`arXiv:2005.11826v3`), proving:

- **General-genus `paperBergmanKernelZ` asymptotics (Theorem 1.2)**:
  `cuspI_log_paperBergmanKernelZ_asymp` and `cuspI_paperBergmanKernelZ_tendsto`.
- **Genus-two period-matrix asymptotics (Lemmas 5.2 & 5.3)**:
  `cuspI_genusTwo_periodA_asymp` and `cuspI_genusTwo_periodB_asymp`.
- **Genus-two Bergman kernel and Jacobian asymptotics (Theorem 5.1 & Theorem 1.5)**:
  `cuspI_genusTwo_bergmanKernelZ_tendsto`, `cuspI_genusTwo_log_bergmanKernelZ_isBigO`,
  `cuspI_genusTwo_paperBergmanKernelZ_tendsto`, `cuspI_genusTwo_log_paperBergmanKernelZ_asymp`,
  and `cuspI_genusTwo_log_inv_det_im_periodMatrix_isBigO`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2005_11826

noncomputable section

section LocalHelpers

private lemma isBigO_fun_sum_g2 {α κ E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset κ) {f : κ → α → E} {g : α → ℝ} (h : ∀ k ∈ s, f k =O[l] g) :
    (fun x ↦ ∑ k ∈ s, f k x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma tendsto_rpow_nhdsWithin_zero_g2 {p : ℝ} (hp : 0 < p) :
    Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ p) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hnorm : Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).tendsto 0).comp hnorm

private lemma isBigO_rpow_le_rpow_g2 {p q : ℝ} (hpq : q ≤ p) :
    (fun lam : ℂ ↦ ‖lam‖ ^ p) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ q := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with lam hlam_ne hball
  rw [mem_ball_zero_iff] at hball
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hpos hball.le hpq

private lemma isBigO_rpow_sq_to_half_g2 :
    (fun lam : ℂ ↦ (‖lam‖ ^ (1 / 4 : ℝ)) ^ 2) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ)
      := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le,
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, one_mul]

private lemma isBigO_im_of_complex_g2 {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x).im) =O[l] g := by
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans h
  rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_im_le_norm (f x)

private lemma isBigO_re_of_complex_g2 {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x).re) =O[l] g := by
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans h
  rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_re_le_norm (f x)

end LocalHelpers

/-! ### 1. General-genus `paperBergmanKernelZ` asymptotics (Theorem 1.2) -/

section PaperKernelAsymp

/-- **Theorem 1.2(ii) for `paperBergmanKernelZ`**:
quantitative `O(‖λ‖^(1/2))` asymptotic expansion of `log paperBergmanKernelZ` around
`log (paperBergmanKernelZ_0 + 4 / ‖z^4 P(z²)‖)` with explicit `O(‖λ‖^(1/4))` harmonic variation. -/
theorem cuspI_log_paperBergmanKernelZ_asymp {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ (cuspIZ a (cuspISqrt lam))
          (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z) -
        Real.log (paperBergmanKernelZ
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
          (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z +
          4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖) -
        (-2 * (∑ i : Fin (g - 1),
          ((((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im)⁻¹ *ᵥ
            fun r : Fin (g - 1) ↦
              (((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
                (cuspIDiamondCol hg a (cuspISqrt lam) -
                  Complex.I • cuspIStarCol hg a (cuspISqrt lam))) r).im) i : ℂ) *
            (z ^ 2) ^ (i.val + 1)).re) /
          (1 + Matrix.siegelQuadForm
            (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
            (fun i : Fin (g - 1) ↦ (z ^ 2) ^ (i.val + 1))))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have hz4_ne : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
  have hz6_ne : z ^ 6 ≠ 0 := pow_ne_zero 6 hz
  have hP_ne : outerPoly a (z ^ 2) ≠ 0 := (outerPoly_ne_zero_iff a (z ^ 2)).mpr hza
  obtain ⟨hV₀, hV_symm, hε, hreidx, hLO, huO, hVO⟩ :=
    cuspI_im_periodMatrix_bordered_setup hg ha hslit
  let w : Fin (g - 1) → ℂ := fun i ↦ (z ^ 2) ^ (i.val + 1)
  have hquad := isBigO_log_inv_borderedSymm_quadForm_nondeg hV₀ hV_symm hε hLO huO hVO
    one_ne_zero w
  set Q₀ : ℝ := 1 + Matrix.siegelQuadForm
    (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)) w
  have hQ₀_eq : ‖(1 : ℂ)‖ ^ 2 +
      ((star w) ⬝ᵥ ((cuspIImV₀ a)⁻¹.map Complex.ofReal *ᵥ w)).re = Q₀ := by
    simp only [norm_one, one_pow, Matrix.siegelQuadForm_def, cuspIImV₀_def, Q₀]
  have hQ₀_pos : 0 < Q₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Matrix.siegelQuadForm_nonneg
      (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord0) w)
  let u_lead : ℂ → Fin (g - 1) → ℝ := fun lam r ↦
    (((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
      (cuspIDiamondCol hg a (cuspISqrt lam) -
        Complex.I • cuspIStarCol hg a (cuspISqrt lam))) r).im
  have hu_diff_O : ∀ r : Fin (g - 1),
      (fun lam ↦ cuspIImU hg a lam r - u_lead lam r) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    intro r
    refine (isBigO_im_of_complex_g2
      (cuspI_periodMatrix_succ_zero_sub_isBigO hg ha hslit r)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_cuspIShifted_ordered_lam ha] with lam hord
    have hsym := Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero hord
    have hij : Hyperelliptic.normalizedPeriodMatrix 1 (cuspIShiftedRoots a (cuspISqrt lam))
        ⟨0, by omega⟩ ⟨r.val + 1, by omega⟩ =
        Hyperelliptic.normalizedPeriodMatrix 1 (cuspIShiftedRoots a (cuspISqrt lam))
          ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩ :=
      congrFun (congrFun hsym.eq ⟨r.val + 1, by omega⟩) ⟨0, by omega⟩
    dsimp only [u_lead]
    rw [cuspIImU_def, Complex.sub_im, cuspIZ_def, hij]
  have hlin_replace : (fun lam : ℂ ↦
      2 * ((1 : ℂ) * ∑ i : Fin (g - 1), (((cuspIImV₀ a)⁻¹ *ᵥ cuspIImU hg a lam) i : ℂ) *
          w i).re / Q₀ -
        2 * (∑ i : Fin (g - 1), (((cuspIImV₀ a)⁻¹ *ᵥ u_lead lam) i : ℂ) * w i).re / Q₀)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    have hsum_O : (fun lam : ℂ ↦
        (∑ i : Fin (g - 1), (((cuspIImV₀ a)⁻¹ *ᵥ cuspIImU hg a lam) i : ℂ) * w i).re -
          (∑ i : Fin (g - 1), (((cuspIImV₀ a)⁻¹ *ᵥ u_lead lam) i : ℂ) * w i).re)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
      have heq : ∀ lam,
          (∑ i : Fin (g - 1), (((cuspIImV₀ a)⁻¹ *ᵥ cuspIImU hg a lam) i : ℂ) * w i).re -
            (∑ i : Fin (g - 1), (((cuspIImV₀ a)⁻¹ *ᵥ u_lead lam) i : ℂ) * w i).re =
          ∑ i : Fin (g - 1), ∑ j : Fin (g - 1),
            (cuspIImV₀ a)⁻¹ i j * (w i).re * (cuspIImU hg a lam j - u_lead lam j) := fun lam ↦ by
        simp only [Complex.re_sum, ← Finset.sum_sub_distrib, Matrix.mulVec, dotProduct,
          Complex.ofReal_sum, Finset.sum_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [heq]
      exact isBigO_fun_sum_g2 Finset.univ fun i _ ↦ isBigO_fun_sum_g2 Finset.univ fun j _ ↦
        (hu_diff_O j).const_mul_left _
    refine (hsum_O.const_mul_left (2 / Q₀)).congr'
      (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
    simp only [one_mul]; ring
  have hlim_val : paperBergmanKernelZ
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
      (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z +
      4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖ =
      4 * ‖z‖ ^ 2 * Q₀ / ‖z ^ 6 * outerPoly a (z ^ 2)‖ := by
    rw [paperBergmanKernelZ_eq_shifted _ _ hz, evalPoly_cuspNormRoots]
    have hzn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have hz4n : ‖z ^ 4 * outerPoly a (z ^ 2)‖ ≠ 0 := norm_ne_zero_iff.mpr (mul_ne_zero hz4_ne hP_ne)
    have hmul_z4 : ‖z‖ ^ 2 * ‖z ^ 2 * outerPoly a (z ^ 2)‖ = ‖z ^ 4 * outerPoly a (z ^ 2)‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]; ring
    have hmul_z6 : ‖z ^ 6 * outerPoly a (z ^ 2)‖ = ‖z‖ ^ 2 * ‖z ^ 4 * outerPoly a (z ^ 2)‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]; ring
    rw [hmul_z4, hmul_z6]; dsimp only [Q₀, w]
    field_simp [hzn, hz4n]; ring
  have hquad' : (fun lam : ℂ ↦
      Real.log (Matrix.siegelQuadForm (cuspIZ a (cuspISqrt lam))
          (Hyperelliptic.monomialVec g (z ^ 2))) -
        Real.log Q₀ +
        2 * (∑ i : Fin (g - 1), (((cuspIImV₀ a)⁻¹ *ᵥ u_lead lam) i : ℂ) * w i).re / Q₀)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    have hq_rpow : (fun lam : ℂ ↦
        Real.log ((star (Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) w)) ⬝ᵥ
            ((Matrix.borderedSymm (cuspIImL hg a lam) (cuspIImU hg a lam)
              (cuspIImV hg a lam))⁻¹.map Complex.ofReal *ᵥ
              Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) w)).re -
          Real.log Q₀ +
          2 * (conj (1 : ℂ) * ∑ i : Fin (g - 1),
            (((cuspIImV₀ a)⁻¹ *ᵥ cuspIImU hg a lam) i : ℂ) * w i).re / Q₀)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
      (hquad.trans isBigO_rpow_sq_to_half_g2).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [hQ₀_eq]) EventuallyEq.rfl
    refine (hq_rpow.sub hlin_replace).congr' ?_ EventuallyEq.rfl
    filter_upwards [hreidx] with lam hlam
    rw [siegelQuadForm_reindex_finSplitEquiv (by omega : 1 ≤ g), hlam,
      monomialVec_comp_finSplitEquiv_symm (by omega : 1 ≤ g), map_one]
    dsimp only [w]; ring
  refine (hquad'.sub (cuspI_evalPoly_ratio_half_isBigO hg hz hza)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_cuspIShifted_ordered_lam ha,
    cuspI_evalPoly_eventually_ne_zero hg hz hza] with lam hord hlam_poly_ne
  have h4z_pos : 0 < 4 * ‖z‖ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hQlam_pos : 0 < Matrix.siegelQuadForm (cuspIZ a (cuspISqrt lam))
      (Hyperelliptic.monomialVec g (z ^ 2)) := by
    rw [cuspIZ_def]
    exact Matrix.siegelQuadForm_pos
      (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord)
      (Hyperelliptic.monomialVec_ne_zero (by omega : 1 ≤ g) (z ^ 2))
  have hbase_pos : 0 < ‖z ^ 6 * outerPoly a (z ^ 2)‖ :=
    norm_pos_iff.mpr (mul_ne_zero hz6_ne hP_ne)
  rw [hlim_val, paperBergmanKernelZ_def,
    Real.log_div (mul_pos h4z_pos hQlam_pos).ne' (norm_pos_iff.mpr hlam_poly_ne).ne',
    Real.log_mul h4z_pos.ne' hQlam_pos.ne',
    Real.log_div (mul_pos h4z_pos hQ₀_pos).ne' hbase_pos.ne',
    Real.log_mul h4z_pos.ne' hQ₀_pos.ne', cuspIImV₀_def]
  dsimp only [u_lead, w]
  ring

/-- **Theorem 1.2(i) for `paperBergmanKernelZ`**:
`paperBergmanKernelZ (cuspIZ a (cuspISqrt lam)) ... z →
  paperBergmanKernelZ Z_0 ... z + 4 / ‖z^4 P(z²)‖`. -/
theorem cuspI_paperBergmanKernelZ_tendsto {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦
        paperBergmanKernelZ (cuspIZ a (cuspISqrt lam))
          (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (paperBergmanKernelZ
        (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
        (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z +
        4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖)) := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hz4_ne : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
  have hP_ne : outerPoly a (z ^ 2) ≠ 0 := (outerPoly_ne_zero_iff a (z ^ 2)).mpr hza
  have h0_ne : Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) ≠ 0 := by
    rw [evalPoly_cuspNormRoots]; exact mul_ne_zero hz2_ne hP_ne
  set K_lim : ℝ := paperBergmanKernelZ
    (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
    (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z + 4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖
  have hKlim_pos : 0 < K_lim := add_pos
    (paperBergmanKernelZ_pos (by omega : 1 ≤ g - 1)
      (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord0) hz h0_ne)
    (div_pos (by norm_num) (norm_pos_iff.mpr (mul_ne_zero hz4_ne hP_ne)))
  have hlin_O : (fun lam : ℂ ↦
      (-2 * (∑ i : Fin (g - 1),
        ((((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im)⁻¹ *ᵥ
          fun r : Fin (g - 1) ↦
            (((Hyperelliptic.periodA 1 (cuspNormRoots a))⁻¹ *ᵥ
              (cuspIDiamondCol hg a (cuspISqrt lam) -
                Complex.I • cuspIStarCol hg a (cuspISqrt lam))) r).im) i : ℂ) *
          (z ^ 2) ^ (i.val + 1)).re) /
        (1 + Matrix.siegelQuadForm
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
          (fun i : Fin (g - 1) ↦ (z ^ 2) ^ (i.val + 1))))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
    let V₀ := (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im
    let A₀ := Hyperelliptic.periodA 1 (cuspNormRoots a)
    have hcol_O : ∀ r : Fin (g - 1),
        (fun lam : ℂ ↦ ((A₀⁻¹ *ᵥ (cuspIDiamondCol hg a (cuspISqrt lam) -
          Complex.I • cuspIStarCol hg a (cuspISqrt lam))) r).im)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := fun r ↦ by
      have hs_O : (fun s : ℂ ↦ (A₀⁻¹ *ᵥ (cuspIDiamondCol hg a s -
          Complex.I • cuspIStarCol hg a s)) r) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) := by
        change (fun s : ℂ ↦ ∑ k : Fin (g - 1),
          A₀⁻¹ r k * (cuspIDiamondCol hg a s k - Complex.I * cuspIStarCol hg a s k))
          =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ)
        exact isBigO_fun_sum_g2 Finset.univ fun k _ ↦
          ((cuspIDiamondCol_isBigO_s hg k).sub
            ((cuspIStarCol_isBigO_s hg k).const_mul_left Complex.I)).const_mul_left _
      have hlam_O := isBigO_comp_cuspISqrt_rpow hs_O
      rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hlam_O
      exact isBigO_im_of_complex_g2 hlam_O
    have hnum_O : (fun lam : ℂ ↦
        (∑ i : Fin (g - 1),
          (((V₀⁻¹ *ᵥ fun r ↦ ((A₀⁻¹ *ᵥ (cuspIDiamondCol hg a (cuspISqrt lam) -
            Complex.I • cuspIStarCol hg a (cuspISqrt lam))) r).im) i : ℂ) *
            (z ^ 2) ^ (i.val + 1))).re)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
      refine isBigO_re_of_complex_g2 (isBigO_fun_sum_g2 Finset.univ fun i _ ↦ ?_)
      have hVi : (fun lam : ℂ ↦
          ((V₀⁻¹ *ᵥ fun r ↦ ((A₀⁻¹ *ᵥ (cuspIDiamondCol hg a (cuspISqrt lam) -
            Complex.I • cuspIStarCol hg a (cuspISqrt lam))) r).im) i : ℂ))
          =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
        have hreal : (fun lam : ℂ ↦
            (V₀⁻¹ *ᵥ fun r ↦ ((A₀⁻¹ *ᵥ (cuspIDiamondCol hg a (cuspISqrt lam) -
              Complex.I • cuspIStarCol hg a (cuspISqrt lam))) r).im) i)
            =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
          change (fun lam : ℂ ↦ ∑ r : Fin (g - 1), V₀⁻¹ i r * _) =O[𝓝[≠] (0 : ℂ)] _
          exact isBigO_fun_sum_g2 Finset.univ fun r _ ↦ (hcol_O r).const_mul_left _
        exact (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ by
          rw [one_mul, Complex.norm_real])).trans hreal
      exact (hVi.const_mul_left ((z ^ 2) ^ (i.val + 1))).congr'
        (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl
    simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
      (hnum_O.const_mul_left (-2)).const_mul_left
        (1 + Matrix.siegelQuadForm
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
          (fun i : Fin (g - 1) ↦ (z ^ 2) ^ (i.val + 1)))⁻¹
  have hlog_sub_O : (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ (cuspIZ a (cuspISqrt lam))
        (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z) - Real.log K_lim)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
    have h1 := (cuspI_log_paperBergmanKernelZ_asymp hg ha hslit hz hza).trans
      (isBigO_rpow_le_rpow_g2 (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
    exact (h1.add hlin_O).congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  have hlog_lim : Tendsto (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ (cuspIZ a (cuspISqrt lam))
        (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log K_lim)) := by
    simpa using (hlog_sub_O.trans_tendsto
      (tendsto_rpow_nhdsWithin_zero_g2 (by norm_num))).add_const (Real.log K_lim)
  have hexp_lim := (Real.continuous_exp.tendsto _).comp hlog_lim
  rw [Real.exp_log hKlim_pos] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_cuspIShifted_ordered_lam ha,
    cuspI_evalPoly_eventually_ne_zero hg hz hza] with lam hord hlam_poly_ne
  exact Real.exp_log (paperBergmanKernelZ_pos (by omega : 1 ≤ g)
    (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord) hz hlam_poly_ne)

end PaperKernelAsymp

/-! ### 2. Genus-two specializations (Theorem 5.1, Lemmas 5.2 & 5.3) -/

section GenusTwoSpecialization

/-- **Lemma 5.2**:
complete entrywise asymptotic expansion of the genus-two Cusp I $A$-period matrix
`cuspIA (outerRootsTwo a b)` for `0 < ‖a‖ < ‖b‖` with `a, b ∈ Complex.slitPlane`. -/
theorem cuspI_genusTwo_periodA_asymp {a b : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (haslit : a ∈ Complex.slitPlane)
    (hbslit : b ∈ Complex.slitPlane) :
    ((fun s : ℂ ↦ cuspIA (outerRootsTwo a b) s 0 0 -
        cuspILeadingConst (g := 2) le_rfl (outerRootsTwo a b) *
          (cuspIConstC5 : ℂ) * (s ^ ((1 : ℂ) / 2))⁻¹)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2)) ∧
    ((fun s : ℂ ↦ cuspIA (outerRootsTwo a b) s 1 0 -
        cuspIStarCol (g := 2) le_rfl (outerRootsTwo a b) s 0)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((3 : ℝ) / 2)) ∧
    ((fun lam : ℂ ↦ cuspIA (outerRootsTwo a b) (cuspISqrt lam) 0 1 -
        cuspIA0Col (outerRootsTwo a b) 0)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) ∧
    ((fun lam : ℂ ↦ cuspIA (outerRootsTwo a b) (cuspISqrt lam) 1 1 -
        Hyperelliptic.periodA 1 (cuspNormRoots (outerRootsTwo a b)) 0 0)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) := by
  have houter := isCuspOuterRoots_outerRootsTwo ha hab
  have hslit : ∀ k : Fin (2 * 2 - 2), outerRootsTwo a b k ∈ Complex.slitPlane := fun k ↦ by
    fin_cases k; exacts [haslit, hbslit]
  refine ⟨cuspI_periodA_zero_zero_isBigO (g := 2) le_rfl houter hslit, ?_,
    cuspI_periodA_zero_succ_isBigO (g := 2) le_rfl houter hslit 0,
    cuspI_periodA_succ_succ_isBigO (g := 2) le_rfl houter hslit 0 0⟩
  simpa using cuspI_periodA_succ_zero_sub_isBigO (g := 2) le_rfl houter hslit 0

/-- **Lemma 5.3**:
complete entrywise asymptotic expansion of the genus-two Cusp I $B$-period matrix
`cuspIB (outerRootsTwo a b)` for `0 < ‖a‖ < ‖b‖` with `a, b ∈ Complex.slitPlane`. -/
theorem cuspI_genusTwo_periodB_asymp {a b : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (haslit : a ∈ Complex.slitPlane)
    (hbslit : b ∈ Complex.slitPlane) :
    ((fun lam : ℂ ↦
        cuspIB (outerRootsTwo a b) (cuspISqrt lam) 0 0 /
          cuspIA (outerRootsTwo a b) (cuspISqrt lam) 0 0 - Complex.I)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ ((1 : ℝ) / 2)) ∧
    ((fun s : ℂ ↦ cuspIB (outerRootsTwo a b) s 1 0 -
        cuspIDiamondCol (g := 2) le_rfl (outerRootsTwo a b) s 0)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((3 : ℝ) / 2)) ∧
    ((fun lam : ℂ ↦ cuspIB (outerRootsTwo a b) (cuspISqrt lam) 0 1 -
        cuspIB0Col (outerRootsTwo a b) 0)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) ∧
    ((fun lam : ℂ ↦ cuspIB (outerRootsTwo a b) (cuspISqrt lam) 1 1 -
        Hyperelliptic.periodB 1 (cuspNormRoots (outerRootsTwo a b)) 0 0)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) := by
  have houter := isCuspOuterRoots_outerRootsTwo ha hab
  have hslit : ∀ k : Fin (2 * 2 - 2), outerRootsTwo a b k ∈ Complex.slitPlane := fun k ↦ by
    fin_cases k; exacts [haslit, hbslit]
  refine ⟨cuspI_periodB_div_periodA_zero_zero_isBigO (g := 2) le_rfl houter hslit, ?_,
    cuspI_periodB_zero_succ_isBigO (g := 2) le_rfl houter hslit 0,
    cuspI_periodB_succ_succ_isBigO (g := 2) le_rfl houter hslit 0 0⟩
  simpa using cuspI_periodB_succ_zero_sub_isBigO (g := 2) le_rfl houter hslit 0

/-- **Theorem 5.1 for the genuine Bergman kernel**:
convergence `bergmanKernelZ 1 (cuspIRoots (outerRootsTwo a b) (cuspISqrt lam)) z →
  bergmanKernelZ 1 (cuspNormRoots (outerRootsTwo a b)) z` as `λ → 0`. -/
theorem cuspI_genusTwo_bergmanKernelZ_tendsto {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (haslit : a ∈ Complex.slitPlane)
    (hbslit : b ∈ Complex.slitPlane) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    Tendsto (fun lam : ℂ ↦
        Hyperelliptic.bergmanKernelZ 1 (cuspIRoots (outerRootsTwo a b) (cuspISqrt lam)) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots (outerRootsTwo a b)) z)) :=
  cuspI_bergmanKernelZ_tendsto (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab)
    (fun k ↦ by fin_cases k; exacts [haslit, hbslit]) hz
    (fun k ↦ by fin_cases k; exacts [hza, hzb])

/-- **Theorem 5.1 for `log` of the genuine Bergman kernel**:
`log k_λ(z) - log k_0(z) = O(‖λ‖^(1/4))` for genus two (`0 < ‖a‖ < ‖b‖`, `a, b ∈ slitPlane`). -/
theorem cuspI_genusTwo_log_bergmanKernelZ_isBigO {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (haslit : a ∈ Complex.slitPlane)
    (hbslit : b ∈ Complex.slitPlane) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    (fun lam : ℂ ↦
      Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots (outerRootsTwo a b) (cuspISqrt lam)) z) -
        Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots (outerRootsTwo a b)) z))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) :=
  cuspI_log_bergmanKernelZ_isBigO (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab)
    (fun k ↦ by fin_cases k; exacts [haslit, hbslit]) hz
    (fun k ↦ by fin_cases k; exacts [hza, hzb])

/-- **Theorem 5.1(i)**:
for genus two (`0 < ‖a‖ < ‖b‖`, `a, b ∈ slitPlane`), `paperBergmanKernelZ` converges to
`paperBergmanKernelZ Z_0 ... z + 4 / ‖z^4 (z² - a)(z² - b)‖`. -/
theorem cuspI_genusTwo_paperBergmanKernelZ_tendsto {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (haslit : a ∈ Complex.slitPlane)
    (hbslit : b ∈ Complex.slitPlane) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    Tendsto (fun lam : ℂ ↦
        paperBergmanKernelZ (cuspIZ (outerRootsTwo a b) (cuspISqrt lam))
          (Hyperelliptic.evalPoly 1 (cuspIRoots (outerRootsTwo a b) (cuspISqrt lam))) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (paperBergmanKernelZ
        (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)))
        (Hyperelliptic.evalPoly 1 (cuspNormRoots (outerRootsTwo a b))) z +
        4 / ‖z ^ 4 * ((z ^ 2 - a) * (z ^ 2 - b))‖)) := by
  have h := cuspI_paperBergmanKernelZ_tendsto (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab)
    (fun k ↦ by fin_cases k; exacts [haslit, hbslit]) hz
    (fun k ↦ by fin_cases k; exacts [hza, hzb])
  rwa [outerPoly_two] at h

/-- **Theorem 5.1(ii)**:
genus-two `O(‖λ‖^(1/2))` asymptotic expansion of `log paperBergmanKernelZ`. -/
theorem cuspI_genusTwo_log_paperBergmanKernelZ_asymp {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (haslit : a ∈ Complex.slitPlane)
    (hbslit : b ∈ Complex.slitPlane) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ (cuspIZ (outerRootsTwo a b) (cuspISqrt lam))
          (Hyperelliptic.evalPoly 1 (cuspIRoots (outerRootsTwo a b) (cuspISqrt lam))) z) -
        Real.log (paperBergmanKernelZ
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)))
          (Hyperelliptic.evalPoly 1 (cuspNormRoots (outerRootsTwo a b))) z +
          4 / ‖z ^ 4 * ((z ^ 2 - a) * (z ^ 2 - b))‖) -
        (-2 * (∑ i : Fin 1,
          ((((Hyperelliptic.normalizedPeriodMatrix 1
                (cuspNormRoots (outerRootsTwo a b))).map Complex.im)⁻¹ *ᵥ
            fun r : Fin 1 ↦
              (((Hyperelliptic.periodA 1 (cuspNormRoots (outerRootsTwo a b)))⁻¹ *ᵥ
                (cuspIDiamondCol (g := 2) le_rfl (outerRootsTwo a b) (cuspISqrt lam) -
                  Complex.I •
                    cuspIStarCol (g := 2) le_rfl (outerRootsTwo a b) (cuspISqrt lam))) r).im)
            i : ℂ) *
            (z ^ 2) ^ (i.val + 1)).re) /
          (1 + Matrix.siegelQuadForm
            (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)))
            (fun i : Fin 1 ↦ (z ^ 2) ^ (i.val + 1))))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have h := cuspI_log_paperBergmanKernelZ_asymp (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab)
    (fun k ↦ by fin_cases k; exacts [haslit, hbslit]) hz
    (fun k ↦ by fin_cases k; exacts [hza, hzb])
  rwa [outerPoly_two] at h

/-- **Genus-two Cusp I Jacobian branch (Theorem 1.5)**:
`log (det (Im Z_λ))⁻¹ = -log (Im Z_0 0 0) + O(‖λ‖^(1/2))`. -/
theorem cuspI_genusTwo_log_inv_det_im_periodMatrix_isBigO {a b : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (haslit : a ∈ Complex.slitPlane)
    (hbslit : b ∈ Complex.slitPlane) :
    (fun lam : ℂ ↦
      Real.log (((cuspIZ (outerRootsTwo a b) (cuspISqrt lam)).map Complex.im).det)⁻¹ -
        (-Real.log
          (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)) 0 0).im))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have h := cuspI_log_inv_det_im_periodMatrix_isBigO (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab)
    (fun k ↦ by fin_cases k; exacts [haslit, hbslit])
  have hdet : ((Hyperelliptic.normalizedPeriodMatrix 1
      (cuspNormRoots (outerRootsTwo a b))).map Complex.im).det =
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (outerRootsTwo a b)) 0 0).im :=
    Matrix.det_fin_one _
  rwa [hdet] at h

end GenusTwoSpecialization

end

end Papers.arxiv_2005_11826
