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

public import Papers.arxiv_2005_11826.Basic
public import Papers.arxiv_2005_11826.CuspI
public import Papers.arxiv_2005_11826.CuspIGenusTwo
public import Papers.arxiv_2005_11826.CuspII
public import Papers.arxiv_2005_11826.Nodal

/-!
# Formalization Discrepancy Witnesses and Exact Repairs for `arXiv:2005.11826v3`

Explicit counterexamples and algebraic/analytic repairs on canonical hyperelliptic curves
(including the genus-2 family `outerRootsTwo 2 3` and the genus-3 family `![2, 3, 4, 5]`) for
both the substantive Bergman-kernel / period discrepancies and typographical slips in Robert
Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*
(`arXiv:2005.11826v3`, updated `2022-10-02`), under standard Lean axioms:

1. **Unnormalized vs. genuine Bergman kernel and omitted Schur-complement quadratic terms**
   (`main.tex:175–178, 207–215, 241, 345–355, 488–490, 855–861, 1198`): exact identity
   `‖1 - S‖² - (1 - 2 Re S) = ‖S‖²`, unconditional nonvanishing `q₀ ≠ 0` and genus-2
   specialization on `outerRootsTwo 2 3` at `z = 1 / 2`, exact comparison between
   `nodalGenuineAsympCoeff` and `nodalPaperAsympCoeff`, and explicit Cusp I and Cusp II
   genuine-vs-paper divergence theorems.
2. **Nodal and Cusp II column-0 period asymptotics** (`main.tex:553, 679, 705, 737, 1258, 1407`):
   strict inequality `‖2 / nodalLeadingConst r_a‖ < ‖nodalBColLimit r_a 0‖` on
   `outerRootsTwo 2 3`, eventual nonvanishing of `A_{2, 0}(λ)` on the genus-3 family
   `![2, 3, 4, 5]`, and the exact Cusp II Beta-integral factor `2 * cuspIIBeta i` (`4` in genus 2).
3. **Sign/branch discrepancy in elementary integrals eqs. `(3.3)`, `(3.4)`, and `(3.5)`**
   (`main.tex:561, 563–565, 568–570, 752`): under the branch `√(s - t) = -I √(t - s)` required
   by eq. `(3.3)` (`~ I (log t)/√t`), `√t ∫_1^t ds / (s^(α+1) √(s-t)) → +I / α ≠ -I / α` for
   `α ≥ 1`, whereas the principal branch gives `-I / α` in eq. `(3.5)` but `-I` in eq. `(3.3)`.
4. **Homology cycle `δ_j` branch-point list typo in Lemma 4.1** (`main.tex:717`):
   for `g ≥ 3`, `IsOuterRoots a`, and `0 < ‖λ‖ < 1`, `λ²` is never a branch point of
   `nodalRoots a λ`, whereas `1 = nodalRoots a λ 2` is a branch point (`1 ≠ λ²`).
5. **Stray factor `x` in `A_{22}` integrand (`main.tex:1248`) and eq. `(1.2)` `B_{i,j}`
   definition (`main.tex:145`)**: on `outerRootsTwo 2 3`, `1 / (x √(x(x-2)(x-3)))` and
   `1 / √(x(x-2)(x-3))` differ on `(0, 2) \ {1}`, and
   `Hyperelliptic.periodB 1 (nodalRoots (outerRootsTwo 2 3) λ) ≠ 1` eventually as `λ → 0`.
-/

public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Interval Real

namespace Papers.arxiv_2005_11826

noncomputable section

/-! ### 1. Omitted Schur-complement quadratic terms and unnormalized vs. genuine kernel -/

section SchurAndKernelComparison

/-- **General Schur-complement quadratic identity**: for any `S : ℂ`,
`‖1 - S‖² - (1 - 2 Re S) = ‖S‖²`, so `‖1 - S‖² = 1 - 2 Re S` if and only if `S = 0`. -/
theorem errata_schur_numerator_diff_general (S : ℂ) :
    ‖(1 : ℂ) - S‖ ^ 2 - (1 - 2 * S.re) = ‖S‖ ^ 2 ∧
      (‖(1 : ℂ) - S‖ ^ 2 ≠ 1 - 2 * S.re ↔ S ≠ 0) := by
  have hnorm : ‖(1 : ℂ) - S‖ ^ 2 = (1 - S.re) ^ 2 + (-S.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hS : ‖S‖ ^ 2 = S.re ^ 2 + S.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hdiff : ‖(1 : ℂ) - S‖ ^ 2 - (1 - 2 * S.re) = ‖S‖ ^ 2 := by rw [hnorm, hS]; ring
  refine ⟨hdiff, ?_⟩
  rw [ne_eq, ← sub_eq_zero, hdiff, sq_eq_zero_iff, norm_eq_zero]

/-- **Multi-variable Schur-complement identity** (`main.tex:175–178`): letting
`S = ∑ i, q_i z^{2(i+1)}`, `‖1 - S‖²` exceeds `1 - 2 ∑ i, q_i Re(z^{2(i+1)})` by `‖S‖²`. -/
theorem errata_nodal_schur_numerator_sum_eq {g : ℕ} (q : Fin (g - 1) → ℝ) (z : ℂ) :
    let S : ℂ := ∑ i : Fin (g - 1), (q i : ℂ) * (z ^ 2) ^ (i.val + 1)
    ‖(1 : ℂ) - S‖ ^ 2 -
        (1 - 2 * ∑ i : Fin (g - 1), q i * ((z ^ 2) ^ (i.val + 1)).re) =
      ‖S‖ ^ 2 := by
  intro S
  have hre : S.re = ∑ i : Fin (g - 1), q i * ((z ^ 2) ^ (i.val + 1)).re := by
    simp [S, Complex.re_sum]
  rw [← hre]; exact (errata_schur_numerator_diff_general S).1

/-- Concrete non-vacuous genus-2 outer-root witness `(a, b) = (2, 3)`. -/
theorem errata_genusTwo_two_three_isOuterRoots : IsOuterRoots (outerRootsTwo 2 3) :=
  isOuterRoots_outerRootsTwo (by norm_num) (by norm_num)

private lemma ofReal_cpow_half_eq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt x : ℂ) := by
  rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]

private lemma nodalBColLimit_two_three_eq_mul_real_integral :
    let r_a := outerRootsTwo 2 3
    let I_real : ℝ := ∫ t in (0 : ℝ)..1,
      (Real.sqrt (1 - t) * Real.sqrt (1 - t / 2) * Real.sqrt (1 - t / 3))⁻¹
    nodalBColLimit r_a 0 = -(2 / nodalLeadingConst r_a) * (I_real : ℂ) ∧ 2 ≤ I_real := by
  intro r_a I_real
  have hout := errata_genusTwo_two_three_isOuterRoots
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt (1 - t) * Real.sqrt (1 - t / 2) * Real.sqrt (1 - t / 3))⁻¹
  have hg_cont : ContinuousOn (fun t : ℝ ↦ (Real.sqrt (1 - t / 2) * Real.sqrt (1 - t / 3))⁻¹)
      (uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.inv₀
      ((Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.sub (continuousOn_id.div_const 2))).mul
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.sub (continuousOn_id.div_const 3)))) fun t ht ↦ ?_
    exact mul_ne_zero (Real.sqrt_pos.mpr (by linarith [ht.1, ht.2])).ne'
      (Real.sqrt_pos.mpr (by linarith [ht.1, ht.2])).ne'
  have hf_int : IntervalIntegrable f volume 0 1 := by
    refine ((intervalIntegrable_cuspIIBeta 0).continuousOn_mul hg_cont).congr fun t _ ↦ ?_
    dsimp only [f]
    rw [pow_zero, one_div, ← mul_inv]; congr 1; ring
  have hI_ge : 2 ≤ I_real := by
    rw [← cuspIIBeta_zero, cuspIIBeta_def]
    refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_cuspIIBeta 0) hf_int
      fun t ht ↦ ?_
    simp only [pow_zero, one_div]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp
    · have hs1 : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
      have hs2 : 0 < Real.sqrt (1 - t / 2) := Real.sqrt_pos.mpr (by linarith [ht.1, ht.2])
      have hs3 : 0 < Real.sqrt (1 - t / 3) := Real.sqrt_pos.mpr (by linarith [ht.1, ht.2])
      have hs2_le : Real.sqrt (1 - t / 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.1])
      have hs3_le : Real.sqrt (1 - t / 3) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.1])
      have h23 : Real.sqrt (1 - t / 2) * Real.sqrt (1 - t / 3) ≤ 1 := by nlinarith
      exact inv_anti₀ (mul_pos (mul_pos hs1 hs2) hs3) (by nlinarith)
  have hcongr : (∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (0 : Fin 1).val / Hyperelliptic.spiralSqrt 1 (nodalNormRoots r_a) (t : ℂ)) =
      (nodalLeadingConst r_a)⁻¹ * (I_real : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    have ht_norm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
    have hsp : Hyperelliptic.spiralSqrt 1 (nodalNormRoots r_a) (t : ℂ) =
        nodalLeadingConst r_a *
          ((Real.sqrt (1 - t) * Real.sqrt (1 - t / 2) * Real.sqrt (1 - t / 3) : ℝ) : ℂ) := by
      rw [spiralSqrt_nodalNormRoots_eq_inner hout ht_norm, Fin.prod_univ_two]
      simp only [r_a, outerRootsTwo_zero, outerRootsTwo_one]
      have h1 : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
      have h2 : (1 : ℂ) - (t : ℂ) / 2 = ((1 - t / 2 : ℝ) : ℂ) := by push_cast; rfl
      have h3 : (1 : ℂ) - (t : ℂ) / 3 = ((1 - t / 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2, h3, ofReal_cpow_half_eq_sqrt (by linarith [ht.2]),
        ofReal_cpow_half_eq_sqrt (by linarith [ht.2]),
        ofReal_cpow_half_eq_sqrt (by linarith [ht.2])]
      push_cast; ring
    rw [hsp, Fin.val_zero, pow_zero, one_div, mul_inv, Complex.ofReal_inv]
  refine ⟨?_, hI_ge⟩
  rw [nodalBColLimit_def, hcongr, div_eq_mul_inv]; ring

/-- **Nodal `B_{i+1, 0}` limit repair counterexample on `outerRootsTwo 2 3`** (Lemmas 3.3 and
4.2): the true column-`0` `B`-period limit `nodalBColLimit (outerRootsTwo 2 3) 0` has strictly
larger modulus than `2 / nodalLeadingConst (outerRootsTwo 2 3)` and therefore differs from both
`2 / nodalLeadingConst r_a` and `-(2 / nodalLeadingConst r_a)`. -/
theorem errata_nodal_periodB_col_limit_ne_paper :
    let r_a := outerRootsTwo 2 3
    ‖(2 : ℂ) / nodalLeadingConst r_a‖ < ‖nodalBColLimit r_a 0‖ ∧
      nodalBColLimit r_a 0 ≠ 2 / nodalLeadingConst r_a ∧
      nodalBColLimit r_a 0 ≠ -(2 / nodalLeadingConst r_a) := by
  intro r_a
  obtain ⟨hlim, hI_ge⟩ := nodalBColLimit_two_three_eq_mul_real_integral
  set I_real : ℝ := ∫ t in (0 : ℝ)..1,
    (Real.sqrt (1 - t) * Real.sqrt (1 - t / 2) * Real.sqrt (1 - t / 3))⁻¹
  have hI_gt1 : 1 < I_real := by linarith
  have hC0_ne : nodalLeadingConst r_a ≠ 0 :=
    nodalLeadingConst_ne_zero errata_genusTwo_two_three_isOuterRoots
  have h2C_pos : 0 < ‖(2 : ℂ) / nodalLeadingConst r_a‖ :=
    norm_pos_iff.mpr (div_ne_zero two_ne_zero hC0_ne)
  have hlt : ‖(2 : ℂ) / nodalLeadingConst r_a‖ < ‖nodalBColLimit r_a 0‖ := by
    rw [hlim, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  refine ⟨hlt, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hlt; exact lt_irrefl _ hlt
  · rw [h, norm_neg] at hlt; exact lt_irrefl _ hlt

private lemma nodalNormRoots_two_three_periodA_im_eq_zero :
    (Hyperelliptic.periodA 1 (nodalNormRoots (outerRootsTwo 2 3)) 0 0).im = 0 := by
  let r_a := outerRootsTwo 2 3
  let r_0 := nodalNormRoots r_a
  have hord0 : Hyperelliptic.IsOrderedModuli r_0 :=
    isOrderedModuli_nodalNormRoots errata_genusTwo_two_three_isOuterRoots
  have hr0 : r_0 0 = 1 := nodalNormRoots_zero r_a
  have hr1 : r_0 1 = 2 := nodalNormRoots_succ r_a 0
  have hr2 : r_0 2 = 3 := nodalNormRoots_succ r_a 1
  have harg : ∀ k : Fin 3, Hyperelliptic.spiralArg r_0 k = 0 := fun k ↦ by
    rw [Hyperelliptic.spiralArg_def]
    have hne : ¬(k.val = 0 ∧ r_0 0 = 0) := fun h ↦ one_ne_zero (hr0 ▸ h.2)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    fin_cases k <;> dsimp
    · change (r_0 0).arg = 0; rw [hr0, Complex.arg_one]
    · change (r_0 1).arg = 0
      rw [hr1, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg (by norm_num)]
    · change (r_0 2).arg = 0
      rw [hr2, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg (by norm_num)]
  have hangle : ∀ ρ : ℝ, Hyperelliptic.spiralAngle r_0 ρ = 0 := fun ρ ↦ by
    rw [Hyperelliptic.spiralAngle_def]
    simp only [harg, sub_self, zero_mul, Finset.sum_const_zero, add_zero]
  have hpolar0 : ∀ ρ : ℝ, Hyperelliptic.spiralPolar r_0 ρ 0 = (ρ : ℂ) := fun ρ ↦ by
    rw [Hyperelliptic.spiralPolar_def, hangle ρ, add_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
  have hseg : ∀ t : ℝ, Hyperelliptic.spiralSeg r_0 0 t = ((1 + t : ℝ) : ℂ) := fun t ↦ by
    rw [Hyperelliptic.spiralSeg_def]
    have hc : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    have hs : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    rw [hc, hs, hr0, hr1, harg 0, harg 1]
    simp only [mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      norm_one, Complex.norm_ofNat]
    push_cast; ring
  have hsegD : ∀ t : ℝ, Hyperelliptic.spiralSegDeriv r_0 0 t = 1 := fun t ↦ by
    rw [Hyperelliptic.spiralSegDeriv_def]
    have hc : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    have hs : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    rw [hc, hs, hr0, hr1, harg 0, harg 1]
    simp only [sub_self, mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      norm_one, Complex.norm_ofNat]
    norm_num
  have hsp_im : ∀ ρ ∈ Ioo (1 : ℝ) 2, (Hyperelliptic.spiralSqrtPlus 1 r_0 ρ).im = 0 := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := zero_lt_one.trans hρ.1
    have hav : ∀ k : Fin 3, ‖r_0 k‖ ≠ ρ := fun k ↦ by
      fin_cases k <;> dsimp
      · change ‖r_0 0‖ ≠ ρ; rw [hr0, norm_one]; linarith [hρ.1]
      · change ‖r_0 1‖ ≠ ρ; rw [hr1, Complex.norm_ofNat]; linarith [hρ.2]
      · change ‖r_0 2‖ ≠ ρ; rw [hr2, Complex.norm_ofNat]; linarith [hρ.2]
    have ht1 : Tendsto (fun ε : ℝ ↦
        (Hyperelliptic.spiralSqrt 1 r_0 (Hyperelliptic.spiralPolar r_0 ρ ε)) ^ 2)
        (𝓝[>] 0) (𝓝 ((Hyperelliptic.spiralSqrtPlus 1 r_0 ρ) ^ 2)) :=
      (Hyperelliptic.tendsto_spiralSqrt_spiralSqrtPlus one_ne_zero hord0 hρ_pos hav).pow 2
    have hcont_p : Continuous (fun ε : ℝ ↦ Hyperelliptic.spiralPolar r_0 ρ ε) :=
      (Hyperelliptic.continuous_spiralPolar r_0).comp (continuous_const.prodMk continuous_id)
    have hpoly_lim : Tendsto (fun ε : ℝ ↦
        (1 : ℂ) * ∏ k : Fin 3, (Hyperelliptic.spiralPolar r_0 ρ ε - r_0 k))
        (𝓝[>] 0) (𝓝 ((1 : ℂ) * ∏ k : Fin 3, ((ρ : ℂ) - r_0 k))) := by
      have hcont : Continuous (fun ε : ℝ ↦
          (1 : ℂ) * ∏ k : Fin 3, (Hyperelliptic.spiralPolar r_0 ρ ε - r_0 k)) :=
        continuous_const.mul (continuous_finsetProd _ fun k _ ↦ hcont_p.sub continuous_const)
      simpa [hpolar0 ρ] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun ε : ℝ ↦
        (Hyperelliptic.spiralSqrt 1 r_0 (Hyperelliptic.spiralPolar r_0 ρ ε)) ^ 2)
        (𝓝[>] 0) (𝓝 ((1 : ℂ) * ∏ k : Fin 3, ((ρ : ℂ) - r_0 k))) := by
      refine hpoly_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
      have hnot : Hyperelliptic.spiralPolar r_0 ρ ε ∉ Hyperelliptic.spiralBranchCuts r_0 :=
        fun hmem ↦
          ((Hyperelliptic.bijOn_spiralPolar r_0).mapsTo (x := (ρ, ε)) ⟨hρ_pos, hε⟩).2
            (Hyperelliptic.spiralBranchCuts_subset_spiralSlit hord0 hmem)
      exact (Hyperelliptic.spiralSqrt_sq 1 hord0 hnot).symm
    have hsq : (Hyperelliptic.spiralSqrtPlus 1 r_0 ρ) ^ 2 =
        (((ρ - 1) * (ρ - 2) * (ρ - 3) : ℝ) : ℂ) := by
      have heq := tendsto_nhds_unique ht1 ht2
      rw [heq, one_mul, Fin.prod_univ_three, hr0, hr1, hr2]
      push_cast; ring
    have hpos : 0 < (ρ - 1) * (ρ - 2) * (ρ - 3) := by
      have h23 : 0 < (2 - ρ) * (3 - ρ) := mul_pos (by linarith [hρ.2]) (by linarith [hρ.2])
      nlinarith [hρ.1]
    set w := Hyperelliptic.spiralSqrtPlus 1 r_0 ρ
    have hre : w.re ^ 2 - w.im ^ 2 = (ρ - 1) * (ρ - 2) * (ρ - 3) := by
      have h := congrArg Complex.re hsq
      simp only [sq, Complex.mul_re, Complex.ofReal_re] at h; rw [sq, sq]; exact h
    have him : 2 * w.re * w.im = 0 := by
      have h := congrArg Complex.im hsq
      simp only [sq, Complex.mul_im, Complex.ofReal_im] at h; linarith
    by_contra hne
    have hwre : w.re = 0 := by
      rcases mul_eq_zero.mp him with h2re | him0
      · exact (mul_eq_zero.mp h2re).resolve_left two_ne_zero
      · exact absurd him0 hne
    rw [hwre, zero_pow two_ne_zero, zero_sub] at hre
    linarith [sq_nonneg w.im]
  have hA := Hyperelliptic.periodA_eq_neg_sum_evenCutPeriod one_ne_zero hord0 (0 : Fin 1)
    (0 : Fin 1)
  have hfilt : (Finset.univ.filter fun j : Fin 1 ↦ j ≤ (0 : Fin 1)) = Finset.univ := by
    ext j; fin_cases j; simp
  rw [hfilt, Fin.sum_univ_one, Hyperelliptic.evenCutPeriod_apply] at hA
  have hint := Hyperelliptic.intervalIntegrable_evenCutPeriod one_ne_zero hord0 (0 : Fin 1)
    (0 : Fin 1)
  have hidx0 : (⟨2 * (0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
  simp only [hidx0] at hA hint
  have him_int : (∫ t in (0 : ℝ)..1,
      (Hyperelliptic.spiralSeg r_0 0 t) ^ (0 : Fin 1).val /
        Hyperelliptic.spiralSqrtPlus 1 r_0 ‖Hyperelliptic.spiralSeg r_0 0 t‖ *
        Hyperelliptic.spiralSegDeriv r_0 0 t).im = 0 := by
    rw [show (∫ t in (0 : ℝ)..1,
        (Hyperelliptic.spiralSeg r_0 0 t) ^ (0 : Fin 1).val /
          Hyperelliptic.spiralSqrtPlus 1 r_0 ‖Hyperelliptic.spiralSeg r_0 0 t‖ *
          Hyperelliptic.spiralSegDeriv r_0 0 t).im =
        Complex.imCLM (∫ t in (0 : ℝ)..1,
          (Hyperelliptic.spiralSeg r_0 0 t) ^ (0 : Fin 1).val /
            Hyperelliptic.spiralSqrtPlus 1 r_0 ‖Hyperelliptic.spiralSeg r_0 0 t‖ *
            Hyperelliptic.spiralSegDeriv r_0 0 t) from rfl,
      ← Complex.imCLM.intervalIntegral_comp_comm hint]
    have hzero : (∫ t in (0 : ℝ)..1,
        Complex.imCLM ((Hyperelliptic.spiralSeg r_0 0 t) ^ (0 : Fin 1).val /
          Hyperelliptic.spiralSqrtPlus 1 r_0 ‖Hyperelliptic.spiralSeg r_0 0 t‖ *
          Hyperelliptic.spiralSegDeriv r_0 0 t)) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
      have hnorm_seg : ‖Hyperelliptic.spiralSeg r_0 0 t‖ = 1 + t := by
        rw [hseg t, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      simp only [Fin.val_zero, pow_zero, one_div, hsegD t, mul_one, hnorm_seg, Complex.imCLM_apply,
        Complex.inv_im, hsp_im (1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩, neg_zero, zero_div]
    rw [hzero, intervalIntegral.integral_zero]
  rw [hA, Complex.neg_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, him_int]
  ring

/-- **Unconditional nonvanishing of the genus-2 Schur weight `q₀`** on `(a, b) = (2, 3)`:
`A₀ 0 0` is real and nonzero while `nodalBColLimit (outerRootsTwo 2 3) 0` is purely imaginary
and nonzero, so `nodalSchurWeight (outerRootsTwo 2 3) 0 ≠ 0`. -/
theorem errata_genusTwo_two_three_schurWeight_ne_zero :
    nodalSchurWeight (outerRootsTwo 2 3) 0 ≠ 0 := by
  let r_a := outerRootsTwo 2 3
  let A₀ := Hyperelliptic.periodA 1 (nodalNormRoots r_a)
  let Z₀ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a)
  have hout := errata_genusTwo_two_three_isOuterRoots
  have hord0 := isOrderedModuli_nodalNormRoots hout
  have hA0_unit : IsUnit A₀.det := Hyperelliptic.isUnit_det_periodA one_ne_zero hord0
  have hA0_ne : A₀ 0 0 ≠ 0 := by rw [Matrix.det_fin_one] at hA0_unit; exact hA0_unit.ne_zero
  have hA0_im : (A₀ 0 0).im = 0 := nodalNormRoots_two_three_periodA_im_eq_zero
  have hA0_re_ne : (A₀ 0 0).re ≠ 0 := fun hre ↦ hA0_ne (Complex.ext hre hA0_im)
  have hA0_inv_00 : A₀⁻¹ 0 0 = (A₀ 0 0)⁻¹ := by
    have hmul : A₀ * Matrix.of (fun _ _ : Fin 1 ↦ (A₀ 0 0)⁻¹) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hA0_ne]
    rw [Matrix.inv_eq_right_inv hmul]; rfl
  have hZ0_pd := Hyperelliptic.posDef_im_normalizedPeriodMatrix one_ne_zero hord0
  have hτ_pos : 0 < (Z₀ 0 0).im := by
    have h := hZ0_pd.dotProduct_mulVec_pos (x := fun _ : Fin 1 ↦ (1 : ℝ)) (by
      intro h0; exact one_ne_zero (congrFun h0 0))
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using h
  have hZ_inv_00 : (Z₀.map Complex.im)⁻¹ 0 0 = ((Z₀ 0 0).im)⁻¹ := by
    have hmul : (Z₀.map Complex.im) * Matrix.of (fun _ _ : Fin 1 ↦ ((Z₀ 0 0).im)⁻¹) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hτ_pos.ne']
    rw [Matrix.inv_eq_right_inv hmul]; rfl
  obtain ⟨hlim, hI_ge⟩ := nodalBColLimit_two_three_eq_mul_real_integral
  set I_real : ℝ := ∫ t in (0 : ℝ)..1,
    (Real.sqrt (1 - t) * Real.sqrt (1 - t / 2) * Real.sqrt (1 - t / 3))⁻¹
  set w := nodalLeadingConst r_a
  have hw_sq : w ^ 2 = (-6 : ℂ) := by
    rw [nodalLeadingConst_sq hout, outerPoly_two_zero]; norm_num
  have hw_re : w.re = 0 := by
    have hre : w.re ^ 2 - w.im ^ 2 = -6 := by
      have h := congrArg Complex.re hw_sq
      simp only [sq, Complex.mul_re, Complex.neg_re, Complex.re_ofNat] at h; rw [sq, sq]; exact h
    have him : 2 * w.re * w.im = 0 := by
      have h := congrArg Complex.im hw_sq
      simp only [sq, Complex.mul_im, Complex.neg_im, Complex.im_ofNat] at h; linarith
    by_contra hne
    have hwim : w.im = 0 := by
      rcases mul_eq_zero.mp him with h2re | him0
      · exact absurd ((mul_eq_zero.mp h2re).resolve_left two_ne_zero) hne
      · exact him0
    rw [hwim, zero_pow two_ne_zero, sub_zero] at hre
    linarith [sq_nonneg w.re]
  set y : ℝ := w.im
  have hy_ne : y ≠ 0 := fun him ↦ nodalLeadingConst_ne_zero hout (Complex.ext hw_re him)
  have hw_eq : w = (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hw_re, y]
  have hB_eq : nodalBColLimit r_a 0 = (((2 * y⁻¹ * I_real : ℝ) : ℂ) * Complex.I) := by
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_ne
    calc nodalBColLimit r_a 0 = -(2 / w) * (I_real : ℂ) := hlim
      _ = -(2 / ((y : ℂ) * Complex.I)) * (I_real : ℂ) := by rw [hw_eq]
      _ = (((2 * y⁻¹ * I_real : ℝ) : ℂ) * Complex.I) := by
          push_cast; field_simp [hyc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hA0_eq : A₀ 0 0 = ((A₀ 0 0).re : ℂ) := by
    apply Complex.ext <;> simp [hA0_im]
  have hB_im_ne : (((A₀⁻¹ *ᵥ nodalBColLimit r_a) 0).im) ≠ 0 := by
    change ((∑ j : Fin 1, A₀⁻¹ 0 j * nodalBColLimit r_a j).im) ≠ 0
    rw [Fin.sum_univ_one, hA0_inv_00, hA0_eq, hB_eq, ← Complex.ofReal_inv, ← mul_assoc,
      ← Complex.ofReal_mul]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    exact mul_ne_zero (inv_ne_zero hA0_re_ne)
      (mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero hy_ne)) (by linarith))
  change (∑ j : Fin 1, (Z₀.map Complex.im)⁻¹ 0 j * nodalImColVec r_a j) ≠ 0
  rw [Fin.sum_univ_one, hZ_inv_00, nodalImColVec_def]
  exact mul_ne_zero (inv_ne_zero hτ_pos.ne') hB_im_ne

/-- **Genus-2 Schur-complement counterexample on `(a, b) = (2, 3)` at `z = 1 / 2`**
(`main.tex:489`): for `q₀ = nodalSchurWeight (outerRootsTwo 2 3) 0`, `q₀ ≠ 0` unconditionally
and `‖1 - q₀ z²‖² = (1 - q₀ / 4)²` strictly exceeds `1 - 2 q₀ Re(z²) = 1 - 2 (q₀ / 4)` by
`(q₀ / 4)²`. -/
theorem errata_genusTwo_two_three_schur_numerator_at_half :
    let r_a := outerRootsTwo 2 3
    let z : ℂ := 1 / 2
    let q₀ : ℝ := nodalSchurWeight r_a 0
    IsOuterRoots r_a ∧
      (z ^ 2).re = 1 / 4 ∧
      ‖(1 : ℂ) - (q₀ : ℂ) * z ^ 2‖ ^ 2 = (1 - q₀ / 4) ^ 2 ∧
      1 - 2 * q₀ * (z ^ 2).re = 1 - 2 * (q₀ / 4) ∧
      ‖(1 : ℂ) - (q₀ : ℂ) * z ^ 2‖ ^ 2 - (1 - 2 * q₀ * (z ^ 2).re) = (q₀ / 4) ^ 2 ∧
      q₀ ≠ 0 ∧
      1 - 2 * q₀ * (z ^ 2).re < ‖(1 : ℂ) - (q₀ : ℂ) * z ^ 2‖ ^ 2 := by
  intro r_a z q₀
  have hz2 : z ^ 2 = ((1 / 4 : ℝ) : ℂ) := by norm_num [z]
  have hz2_re : (z ^ 2).re = 1 / 4 := by rw [hz2, Complex.ofReal_re]
  have hreal_in : (1 : ℂ) - (q₀ : ℂ) * z ^ 2 = (((1 - q₀ / 4 : ℝ)) : ℂ) := by
    rw [hz2]; push_cast; ring
  have hnorm_sq : ‖(1 : ℂ) - (q₀ : ℂ) * z ^ 2‖ ^ 2 = (1 - q₀ / 4) ^ 2 := by
    rw [hreal_in, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hlin : 1 - 2 * q₀ * (z ^ 2).re = 1 - 2 * (q₀ / 4) := by rw [hz2_re]; ring
  have hdiff : ‖(1 : ℂ) - (q₀ : ℂ) * z ^ 2‖ ^ 2 - (1 - 2 * q₀ * (z ^ 2).re) = (q₀ / 4) ^ 2 := by
    rw [hnorm_sq, hlin]; ring
  have hq0 : q₀ ≠ 0 := errata_genusTwo_two_three_schurWeight_ne_zero
  refine ⟨errata_genusTwo_two_three_isOuterRoots, hz2_re, hnorm_sq, hlin, hdiff, hq0, ?_⟩
  rw [← sub_pos, hdiff]; exact sq_pos_of_ne_zero (div_ne_zero hq0 (by norm_num))

/-- **Exact comparison between `nodalGenuineAsympCoeff` and `nodalPaperAsympCoeff` in general
genus**: `nodalGenuineAsympCoeff` evaluates the Schur quadratic form on the `A_λ⁻¹`-normalized
vector `(w₀, w)` (`w = A₀⁻¹ *ᵥ u`, `w₀ = a₀₀⁻¹ (1 - nodalA0Col a ⬝ᵥ w)` with
`‖a₀₀⁻¹‖² = ‖P(0)‖ / (4π²)`), whereas `nodalPaperAsympCoeff` omits `A_λ⁻¹`. -/
theorem errata_nodal_genuine_vs_paper_asympCoeff_general {g : ℕ}
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) (z : ℂ) :
    let A₀ := Hyperelliptic.periodA 1 (nodalNormRoots a)
    let Z₀ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)
    let u : Fin (g - 1) → ℂ := fun i ↦ (z ^ 2) ^ (i.val + 1)
    let w : Fin (g - 1) → ℂ := A₀⁻¹ *ᵥ u
    let a₀₀_inv : ℂ := nodalLeadingConst a / (2 * (Real.pi : ℂ) * Complex.I)
    let w₀ : ℂ := a₀₀_inv * (1 - ∑ m : Fin (g - 1), nodalA0Col a m * w m)
    let q := nodalSchurWeight a
    ‖a₀₀_inv‖ ^ 2 = ‖outerPoly a 0‖ / (4 * Real.pi ^ 2) ∧
      nodalGenuineAsympCoeff a z =
        Real.pi * ‖w₀ - ∑ i : Fin (g - 1), (q i : ℂ) * w i‖ ^ 2 / Matrix.siegelQuadForm Z₀ w ∧
      nodalPaperAsympCoeff a z =
        Real.pi * ‖(1 : ℂ) - ∑ i : Fin (g -
          1), (q i : ℂ) * u i‖ ^ 2 / Matrix.siegelQuadForm Z₀ u := by
  intro A₀ Z₀ u w a₀₀_inv w₀ q
  have hnorm_a00 : ‖a₀₀_inv‖ ^ 2 = ‖outerPoly a 0‖ / (4 * Real.pi ^ 2) := by
    dsimp only [a₀₀_inv]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, div_pow, mul_pow]
    have hsq : ‖nodalLeadingConst a‖ ^ 2 = ‖outerPoly a 0‖ := by
      rw [← norm_pow, nodalLeadingConst_sq ha, norm_neg]
    rw [hsq]; ring
  exact ⟨hnorm_a00, rfl, rfl⟩

private lemma siegelQuadForm_finOne_eq (Z₀ : Matrix (Fin 1) (Fin 1) ℂ) (hτ : 0 < (Z₀ 0 0).im)
    (v : Fin 1 → ℂ) :
    Matrix.siegelQuadForm Z₀ v = ((Z₀ 0 0).im)⁻¹ * ‖v 0‖ ^ 2 := by
  have hinv : (Z₀.map Complex.im)⁻¹ 0 0 = ((Z₀ 0 0).im)⁻¹ := by
    have hmul : (Z₀.map Complex.im) * Matrix.of (fun _ _ : Fin 1 ↦ ((Z₀ 0 0).im)⁻¹) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hτ.ne']
    rw [Matrix.inv_eq_right_inv hmul]; rfl
  rw [Matrix.siegelQuadForm_eq_sum]
  simp only [Fin.sum_univ_one, hinv]
  have hre : (conj (v 0) * v 0).re = ‖v 0‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hre]

/-- **Genus-2 comparison between `nodalGenuineAsympCoeff` and `nodalPaperAsympCoeff` on
`(a, b) = (2, 3)` at `z = 1 / 2`**: exhibits both scalar closed forms, highlighting the
`(A_λ⁻¹)₀₀` factor `c₀` (`‖c₀‖² = 3 / (2π²)`) and `α₀ = (A₀ 0 0)⁻¹`. -/
theorem errata_genusTwo_two_three_genuine_vs_paper_asympCoeff :
    let r_a := outerRootsTwo 2 3
    let z : ℂ := 1 / 2
    let A₀ := Hyperelliptic.periodA 1 (nodalNormRoots r_a)
    let Z₀ := Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a)
    let τ₀ : ℂ := Z₀ 0 0
    let q₀ : ℝ := nodalSchurWeight r_a 0
    let c₀ : ℂ := nodalLeadingConst r_a / (2 * (Real.pi : ℂ) * Complex.I)
    let α₀ : ℂ := (A₀ 0 0)⁻¹
    ‖c₀‖ ^ 2 = 3 / (2 * Real.pi ^ 2) ∧
      c₀ ≠ 0 ∧
      α₀ ≠ 0 ∧
      nodalGenuineAsympCoeff r_a z =
        Real.pi * τ₀.im *
          ‖c₀ * (1 - nodalA0Col r_a 0 * α₀ * z ^ 2) - (q₀ : ℂ) * α₀ * z ^ 2‖ ^ 2 /
          (‖α₀‖ ^ 2 * ‖z‖ ^ 4) ∧
      nodalPaperAsympCoeff r_a z = 16 * Real.pi * τ₀.im * (1 - q₀ / 4) ^ 2 := by
  intro r_a z A₀ Z₀ τ₀ q₀ c₀ α₀
  have hout := errata_genusTwo_two_three_isOuterRoots
  have hord0 := isOrderedModuli_nodalNormRoots hout
  have hA0_unit : IsUnit A₀.det := Hyperelliptic.isUnit_det_periodA one_ne_zero hord0
  have hA0_00_ne : A₀ 0 0 ≠ 0 := by rw [Matrix.det_fin_one] at hA0_unit; exact hA0_unit.ne_zero
  have hα0_ne : α₀ ≠ 0 := inv_ne_zero hA0_00_ne
  have hP0 : ‖outerPoly r_a 0‖ = 6 := by rw [outerPoly_two_zero]; norm_num
  have hc0_sq : ‖c₀‖ ^ 2 = 3 / (2 * Real.pi ^ 2) := by
    have hgen := (errata_nodal_genuine_vs_paper_asympCoeff_general hout z).1
    dsimp only [c₀]; rw [hgen, hP0]; ring
  have hc0_ne : c₀ ≠ 0 := by
    have hpos : 0 < ‖c₀‖ ^ 2 := by rw [hc0_sq]; positivity
    intro h0; simp [h0] at hpos
  have hZ0_pd := Hyperelliptic.posDef_im_normalizedPeriodMatrix one_ne_zero hord0
  have hτ_pos : 0 < τ₀.im := by
    have h := hZ0_pd.dotProduct_mulVec_pos (x := fun _ : Fin 1 ↦ (1 : ℝ)) (by
      intro h0; exact one_ne_zero (congrFun h0 0))
    simpa [τ₀, dotProduct, Matrix.mulVec, Fin.sum_univ_one] using h
  have hA0_inv_00 : A₀⁻¹ 0 0 = α₀ := by
    have hmul : A₀ * Matrix.of (fun _ _ : Fin 1 ↦ α₀) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, α₀, mul_inv_cancel₀ hA0_00_ne]
    rw [Matrix.inv_eq_right_inv hmul]; rfl
  have hzn4 : ‖z‖ ^ 4 = 1 / 16 := by norm_num [z]
  have hnum_paper := (errata_genusTwo_two_three_schur_numerator_at_half).2.2.1
  have hgen_eq : nodalGenuineAsympCoeff r_a z =
      Real.pi * τ₀.im *
        ‖c₀ * (1 - nodalA0Col r_a 0 * α₀ * z ^ 2) - (q₀ : ℂ) * α₀ * z ^ 2‖ ^ 2 /
        (‖α₀‖ ^ 2 * ‖z‖ ^ 4) := by
    rw [nodalGenuineAsympCoeff_def]; dsimp only
    have hw_eval : (A₀⁻¹ *ᵥ fun i : Fin (2 - 1) ↦ (z ^ 2) ^ (i.val + 1)) 0 = α₀ * z ^ 2 := by
      change (A₀⁻¹ *ᵥ fun i : Fin 1 ↦ (z ^ 2) ^ (i.val + 1)) 0 = α₀ * z ^ 2
      simp [Matrix.mulVec, dotProduct, hA0_inv_00]
    have hsum1 : (∑ m : Fin (2 - 1),
        nodalA0Col r_a m * (A₀⁻¹ *ᵥ fun i : Fin (2 - 1) ↦ (z ^ 2) ^ (i.val + 1)) m) =
        nodalA0Col r_a 0 * α₀ * z ^ 2 := by
      change ∑ m : Fin 1,
        nodalA0Col r_a m * (A₀⁻¹ *ᵥ fun i : Fin (2 - 1) ↦ (z ^ 2) ^ (i.val + 1)) m =
        nodalA0Col r_a 0 * α₀ * z ^ 2
      rw [Fin.sum_univ_one, hw_eval]; ring
    have hsum2 : (∑ i : Fin (2 - 1),
        (nodalSchurWeight r_a i : ℂ) *
          (A₀⁻¹ *ᵥ fun j : Fin (2 - 1) ↦ (z ^ 2) ^ (j.val + 1)) i) =
        (q₀ : ℂ) * α₀ * z ^ 2 := by
      change ∑ i : Fin 1,
        (nodalSchurWeight r_a i : ℂ) *
          (A₀⁻¹ *ᵥ fun j : Fin (2 - 1) ↦ (z ^ 2) ^ (j.val + 1)) i =
        (q₀ : ℂ) * α₀ * z ^ 2
      rw [Fin.sum_univ_one, hw_eval]; simp [q₀, mul_assoc]
    have hQ : Matrix.siegelQuadForm Z₀
        (A₀⁻¹ *ᵥ fun i : Fin (2 - 1) ↦ (z ^ 2) ^ (i.val + 1)) =
        (τ₀.im)⁻¹ * (‖α₀‖ ^ 2 * ‖z‖ ^ 4) := by
      rw [siegelQuadForm_finOne_eq Z₀ hτ_pos, hw_eval, norm_mul, norm_pow]; ring
    rw [hsum1, hsum2, hQ]
    have hden : ‖α₀‖ ^ 2 * ‖z‖ ^ 4 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα0_ne)) (by rw [hzn4]; norm_num)
    change Real.pi *
      ‖c₀ * (1 - nodalA0Col r_a 0 * α₀ * z ^ 2) - (q₀ : ℂ) * α₀ * z ^ 2‖ ^ 2 /
      ((τ₀.im)⁻¹ * (‖α₀‖ ^ 2 * ‖z‖ ^ 4)) = _
    field_simp [hτ_pos.ne', hden]
  have hpaper_eq : nodalPaperAsympCoeff r_a z = 16 * Real.pi * τ₀.im * (1 - q₀ / 4) ^ 2 := by
    rw [nodalPaperAsympCoeff_def]; dsimp only
    have hsum : (∑ i : Fin (2 - 1), (nodalSchurWeight r_a i : ℂ) * (z ^ 2) ^ (i.val + 1)) =
        (q₀ : ℂ) * z ^ 2 := by
      change ∑ i : Fin 1, (nodalSchurWeight r_a i : ℂ) * (z ^ 2) ^ (i.val + 1) = (q₀ : ℂ) * z ^ 2
      rw [Fin.sum_univ_one]; simp [q₀]
    have hQ : Matrix.siegelQuadForm Z₀ (fun i : Fin (2 - 1) ↦ (z ^ 2) ^ (i.val + 1)) =
        (τ₀.im)⁻¹ * ‖z‖ ^ 4 := by
      rw [siegelQuadForm_finOne_eq Z₀ hτ_pos]; simp [norm_pow]; ring
    rw [hsum, hQ, hnum_paper, hzn4]; field_simp [hτ_pos.ne']; ring
  exact ⟨hc0_sq, hc0_ne, hα0_ne, hgen_eq, hpaper_eq⟩

/-- **Cusp II comparison between `Hyperelliptic.bergmanKernelZ` and `paperBergmanKernelZ`**
(`main.tex:241, 267, 1198`): under `(-Real.log ‖λ‖)` scaling, the genuine normalized kernel's
logarithmic variation converges to `0` (`O(‖λ‖)` decay via `cuspII_log_bergmanKernelZ_isBigO`),
whereas `paperBergmanKernelZ` converges to `4π / (paperBergmanKernelZ_0 · ‖z⁴ P(z²)‖) > 0`. -/
theorem errata_cuspII_genuine_vs_paper_asymp {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) {z : ℂ} (hz : z ≠ 0)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    let K₀ := paperBergmanKernelZ
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
      (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z
    let c_paper := 4 * Real.pi / (K₀ * ‖z ^ 4 * outerPoly a (z ^ 2)‖)
    Tendsto (fun lam : ℂ ↦
        (-Real.log ‖lam‖) *
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z) -
            Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) ∧
    Tendsto (fun lam : ℂ ↦
        (-Real.log ‖lam‖) *
          (Real.log (paperBergmanKernelZ
              (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))
              (Hyperelliptic.evalPoly 1 (cuspIIRoots a lam)) z) -
            Real.log K₀))
      (𝓝[≠] (0 : ℂ)) (𝓝 c_paper) ∧
    0 < c_paper := by
  intro K₀ c_paper
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have h0_ne : Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) ≠ 0 := by
    rw [evalPoly_cuspNormRoots]
    exact mul_ne_zero (pow_ne_zero 2 hz) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)
  have hK0_pos : 0 < K₀ := paperBergmanKernelZ_pos (by omega : 1 ≤ g - 1)
    (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord0) hz h0_ne
  have hpoly_pos : 0 < ‖z ^ 4 * outerPoly a (z ^ 2)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero 4 hz) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza))
  exact ⟨cuspII_neg_log_mul_log_bergmanKernelZ_tendsto_zero hg ha hz hza,
    cuspII_log_paperBergmanKernelZ_asymp hg ha hz hza,
    div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos hK0_pos hpoly_pos)⟩

/-- **Cusp I comparison between `Hyperelliptic.bergmanKernelZ` and `paperBergmanKernelZ`**:
the genuine Bergman kernel converges directly to the cuspidal normalization kernel `k₀_gen`,
whereas `paperBergmanKernelZ` converges to `k₀_paper + 4 / ‖z⁴ P(z²)‖`, differing from
`k₀_paper` by the strictly positive shift `4 / ‖z⁴ P(z²)‖`. -/
theorem errata_cuspI_genuine_vs_paper_limit {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    let k₀_gen := Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z
    let k₀_paper := paperBergmanKernelZ
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
      (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z
    Tendsto (fun lam : ℂ ↦
        Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)
      (𝓝[≠] (0 : ℂ)) (𝓝 k₀_gen) ∧
    Tendsto (fun lam : ℂ ↦
        paperBergmanKernelZ (cuspIZ a (cuspISqrt lam))
          (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z)
      (𝓝[≠] (0 : ℂ)) (𝓝 (k₀_paper + 4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖)) ∧
    0 < 4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖ ∧
    k₀_paper + 4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖ ≠ k₀_paper := by
  intro k₀_gen k₀_paper
  have hshift_pos : 0 < 4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖ :=
    div_pos (by norm_num) (norm_pos_iff.mpr
      (mul_ne_zero (pow_ne_zero 4 hz) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)))
  exact ⟨cuspI_bergmanKernelZ_tendsto hg ha hslit hz hza,
    cuspI_paperBergmanKernelZ_tendsto hg ha hslit hz hza,
    hshift_pos, ne_of_gt (lt_add_of_pos_right k₀_paper hshift_pos)⟩

/-- **Concrete genus-2 Cusp I divergence witness on `(a, b) = (2, 3)` at `z = 1 / 2`**:
the genuine kernel converges to `k₀_gen`, while `paperBergmanKernelZ` converges to
`k₀_paper + 1024 / 77 ≠ k₀_paper`. -/
theorem errata_cuspI_genusTwo_two_three_divergence :
    let r_a := outerRootsTwo 2 3
    let z : ℂ := 1 / 2
    let k₀_gen := Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots r_a) z
    let k₀_paper := paperBergmanKernelZ
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots r_a))
      (Hyperelliptic.evalPoly 1 (cuspNormRoots r_a)) z
    IsCuspOuterRoots r_a ∧
      (∀ k : Fin (2 * 2 - 2), r_a k ∈ Complex.slitPlane) ∧
      Tendsto (fun lam : ℂ ↦
          Hyperelliptic.bergmanKernelZ 1 (cuspIRoots r_a (cuspISqrt lam)) z)
        (𝓝[≠] (0 : ℂ)) (𝓝 k₀_gen) ∧
      Tendsto (fun lam : ℂ ↦
          paperBergmanKernelZ (cuspIZ r_a (cuspISqrt lam))
            (Hyperelliptic.evalPoly 1 (cuspIRoots r_a (cuspISqrt lam))) z)
        (𝓝[≠] (0 : ℂ)) (𝓝 (k₀_paper + 1024 / 77)) ∧
      k₀_paper + 1024 / 77 ≠ k₀_paper := by
  intro r_a z k₀_gen k₀_paper
  have hc : IsCuspOuterRoots r_a := errata_genusTwo_two_three_isOuterRoots.toCuspOuterRoots
  have hslit : ∀ k : Fin (2 * 2 - 2), r_a k ∈ Complex.slitPlane := fun k ↦ by
    fin_cases k
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num [r_a]))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num [r_a]))
  have hz : z ≠ 0 := by norm_num [z]
  have hza : ∀ k : Fin (2 * 2 - 2), z ^ 2 ≠ r_a k := fun k ↦ by
    fin_cases k <;> norm_num [r_a, z]
  obtain ⟨hgen, hpaper, _, _⟩ := errata_cuspI_genuine_vs_paper_limit (g := 2) le_rfl hc hslit hz hza
  have hshift : 4 / ‖z ^ 4 * outerPoly r_a (z ^ 2)‖ = (1024 / 77 : ℝ) := by
    rw [outerPoly_two]
    have hval : z ^ 4 * ((z ^ 2 - 2) * (z ^ 2 - 3)) = ((77 / 256 : ℝ) : ℂ) := by norm_num [z]
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  rw [hshift] at hpaper
  exact ⟨hc, hslit, hgen, hpaper, by linarith⟩

end SchurAndKernelComparison

/-! ### 2. Cusp II `B_{i+1, 0}` Beta factor and Nodal `A_{i+1, 0}` (`i ≥ 2`) nonvanishing -/

section PeriodEntryCounterexamples

/-- **Cusp II `B_{i+1, 0}` Beta-factor counterexample** (Lemmas 7.3 and 8.2):
`cuspIIBeta 0 = 2`, so the leading constant carries `2 * cuspIIBeta 0 = 4 ≠ 2` (and for `i = 1`,
`cuspIIBeta 1 = 4 / 3`, `2 * cuspIIBeta 1 ≠ 2`), and on `outerRootsTwo 2 3` the normalized
modulus `‖B_{1, 0}(λ)‖ / ‖λ‖^(1/2)` converges to `4 / √‖2 * 3‖ ≠ 2 / √‖2 * 3‖`. -/
theorem errata_cuspII_periodB_beta_factor :
    cuspIIBeta 0 = 2 ∧
      2 * cuspIIBeta 0 = 4 ∧
      2 * cuspIIBeta 0 ≠ 2 ∧
      cuspIIBeta 1 = 4 / 3 ∧
      2 * cuspIIBeta 1 ≠ 2 ∧
      Tendsto (fun lam : ℂ ↦
          ‖Hyperelliptic.periodB 1 (cuspIIRoots (outerRootsTwo 2 3) lam) 1 0‖ /
            ‖lam‖ ^ (1 / 2 : ℝ))
        (𝓝[≠] (0 : ℂ)) (𝓝 (4 / Real.sqrt ‖(2 : ℂ) * 3‖)) ∧
      4 / Real.sqrt ‖(2 : ℂ) * 3‖ ≠ 2 / Real.sqrt ‖(2 : ℂ) * 3‖ := by
  have hb0 : cuspIIBeta 0 = 2 := cuspIIBeta_zero
  have hb1 : cuspIIBeta 1 = 4 / 3 := cuspIIBeta_one
  have hlim := cuspII_genusTwo_periodB_one_zero_norm_tendsto (a := 2) (b := 3)
    (by norm_num) (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt ‖(2 : ℂ) * 3‖ :=
    Real.sqrt_pos.mpr (norm_pos_iff.mpr (by norm_num))
  have hne : 4 / Real.sqrt ‖(2 : ℂ) * 3‖ ≠ 2 / Real.sqrt ‖(2 : ℂ) * 3‖ := fun h ↦ by
    have hmul := congrArg (· * Real.sqrt ‖(2 : ℂ) * 3‖) h
    rw [div_mul_cancel₀ _ hsqrt_pos.ne', div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    norm_num at hmul
  exact ⟨hb0, by linarith, by linarith, hb1, by linarith, hlim, hne⟩

/-- **Nodal `A_{2, 0}(λ)` nonvanishing counterexample in genus 3** (Lemma 4.1):
on `a = ![2, 3, 4, 5]`, `IsOuterRoots a` holds and `Hyperelliptic.periodA 1 (nodalRoots a lam) 2 0`
is eventually nonzero as `λ → 0` (`λ ≠ 0`), refuting `A_{i, 1} = 0` for `i ≥ 3` (1-indexed). -/
theorem errata_nodal_periodA_row2_eventually_ne_zero :
    let a : Fin (2 * 3 - 2) → ℂ := ![2, 3, 4, 5]
    IsOuterRoots a ∧
      ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ),
        Hyperelliptic.periodA 1 (nodalRoots a lam) ⟨2, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
  intro a
  have ha : IsOuterRoots a := by
    refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases k <;> norm_num [a]
    · fin_cases i <;> fin_cases j <;> simp_all [a] <;> norm_num
  have hO := isBigO_nodal_periodA_col0_sub (g := 3) (by omega) ha ⟨2, by omega⟩
  set c : ℂ := (2 * Real.pi * Complex.I / nodalLeadingConst a) *
    ((Nat.centralBinom 2 : ℂ) / 4 ^ 2)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcb : (Nat.centralBinom 2 : ℂ) ≠ 0 := by
      have : Nat.centralBinom 2 = 6 := by decide
      rw [this]; norm_num
    exact mul_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
        (nodalLeadingConst_ne_zero ha))
      (div_ne_zero hcb (by norm_num))
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  obtain ⟨C, hC⟩ := hO.bound
  set M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right C 0]
  have hball : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), ‖lam‖ < ‖c‖ / M := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (div_pos hc_pos hM_pos))]
      with lam hlam
    simpa [mem_ball_zero_iff] using hlam
  refine ⟨ha, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC, hball] with lam hlam_ne hbd hlt hA0
  rw [hA0, zero_sub, norm_neg, norm_mul, norm_pow,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg lam) 3)] at hbd
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hC_le : C ≤ M := by dsimp only [M]; linarith [le_max_left C 0]
  have hM_lt : M * ‖lam‖ < ‖c‖ := (lt_div_iff₀' hM_pos).mp hlt
  have hlam2_pos : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos hlam_pos
  have h1 : ‖c‖ * ‖lam‖ ^ 2 ≤ M * ‖lam‖ ^ 3 :=
    hbd.trans (mul_le_mul_of_nonneg_right hC_le (pow_nonneg hlam_pos.le 3))
  have h2 : M * ‖lam‖ ^ 3 = (M * ‖lam‖) * ‖lam‖ ^ 2 := by ring
  nlinarith

end PeriodEntryCounterexamples

/-! ### 3. Sign/branch discrepancy in elementary integrals eqs. `(3.4)` and `(3.5)` -/

section ElementaryIntegralSign

private lemma integral_complex_neg_I_mul_sqrt_inv (f : ℝ → ℝ) (t : ℝ) :
    (∫ s in (1 : ℝ)..t, ((f s : ℂ) * (-Complex.I * Real.sqrt (t - s)))⁻¹) =
      Complex.I * ((∫ s in (1 : ℝ)..t, 1 / (f s * Real.sqrt (t - s))) : ℝ) := by
  have hI_inv : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, inv_I, neg_neg]
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  push_cast; rw [mul_inv, mul_inv, hI_inv]; ring

private lemma tendsto_complex_mul_integral_of_real {g_scale : ℝ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun t : ℝ ↦ g_scale t * ∫ s in (1 : ℝ)..t, 1 / (f s * Real.sqrt (t - s)))
      atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦
        (g_scale t : ℂ) * ∫ s in (1 : ℝ)..t, ((f s : ℂ) * (-Complex.I * Real.sqrt (t - s)))⁻¹)
      atTop (𝓝 (Complex.I * (L : ℂ))) := by
  have hbase := ((Complex.continuous_ofReal.tendsto L).comp h).const_mul Complex.I
  refine hbase.congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  rw [integral_complex_neg_I_mul_sqrt_inv, Complex.ofReal_mul]; ring

/-- **Sign/branch discrepancy in eqs. `(3.3)`, `(3.4)`, and `(3.5)`**
(`main.tex:561–570, 752`): under the branch `√(s - t) = -I √(t - s)` (`1 ≤ s < t`) required
for eq. `(3.3)` to converge to `+I`, eqs. `(3.4)` and `(3.5)` converge after multiplication by
`√t` to `+I` and `+I / α`, distinct from `-I` and `-I / α`. -/
theorem errata_integral_branch_I_ii_alpha {α : ℝ} (hα : 1 ≤ α) :
    Tendsto (fun t : ℝ ↦
        ((Real.sqrt t / Real.log t : ℝ) : ℂ) *
          ∫ s in (1 : ℝ)..t, ((s : ℂ) * (-Complex.I * Real.sqrt (t - s)))⁻¹)
      atTop (𝓝 Complex.I) ∧
    Tendsto (fun t : ℝ ↦
        (Real.sqrt t : ℂ) *
          ∫ s in (1 : ℝ)..t, ((s : ℂ) ^ 2 * (-Complex.I * Real.sqrt (t - s)))⁻¹)
      atTop (𝓝 Complex.I) ∧
    Tendsto (fun t : ℝ ↦
        (Real.sqrt t : ℂ) *
          ∫ s in (1 : ℝ)..t, ((s : ℂ) ^ ((α : ℂ) + 1) * (-Complex.I * Real.sqrt (t - s)))⁻¹)
      atTop (𝓝 (Complex.I / (α : ℂ))) ∧
    Complex.I / (α : ℂ) ≠ -(Complex.I / (α : ℂ)) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hI_lim : Tendsto (fun t : ℝ ↦
      ((Real.sqrt t / Real.log t : ℝ) : ℂ) *
        ∫ s in (1 : ℝ)..t, ((s : ℂ) * (-Complex.I * Real.sqrt (t - s)))⁻¹)
      atTop (𝓝 Complex.I) := by
    simpa using tendsto_complex_mul_integral_of_real
      tendsto_sqrt_div_log_mul_integral_inv_mul_sqrt_sub
  have hII_lim : Tendsto (fun t : ℝ ↦
      (Real.sqrt t : ℂ) *
        ∫ s in (1 : ℝ)..t, ((s : ℂ) ^ 2 * (-Complex.I * Real.sqrt (t - s)))⁻¹)
      atTop (𝓝 Complex.I) := by
    have h := tendsto_complex_mul_integral_of_real tendsto_sqrt_mul_integral_inv_sq_mul_sqrt_sub
    simpa [Complex.ofReal_pow] using h
  have halpha_lim : Tendsto (fun t : ℝ ↦
      (Real.sqrt t : ℂ) *
        ∫ s in (1 : ℝ)..t, ((s : ℂ) ^ ((α : ℂ) + 1) * (-Complex.I * Real.sqrt (t - s)))⁻¹)
      atTop (𝓝 (Complex.I / (α : ℂ))) := by
    have h := tendsto_complex_mul_integral_of_real
      (tendsto_sqrt_mul_integral_inv_rpow_add_one_mul_sqrt_sub hα)
    have hconst : Complex.I * ((1 / α : ℝ) : ℂ) = Complex.I / (α : ℂ) := by push_cast; ring
    rw [hconst] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.le] at hs
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow (zero_le_one.trans hs.1) (α + 1)]
  have hne : Complex.I / (α : ℂ) ≠ -(Complex.I / (α : ℂ)) := by
    intro h0
    have h2 : (2 : ℂ) * (Complex.I / (α : ℂ)) = 0 := by
      calc (2 : ℂ) * (Complex.I / (α : ℂ)) =
          Complex.I / (α : ℂ) + Complex.I / (α : ℂ) := by ring
        _ = Complex.I / (α : ℂ) + -(Complex.I / (α : ℂ)) := by rw [← h0]
        _ = 0 := add_neg_cancel _
    exact div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα0.ne')
      ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  exact ⟨hI_lim, hII_lim, halpha_lim, hne⟩

/-- **Principal branch of `√(s - t)` for `s < t`**: `((s - t : ℂ) ^ (1 / 2 : ℂ)) = I √(t - s)`,
which yields `-I / α` in eq. `(3.5)` but `-I` (not `+I`) in eq. `(3.3)`. -/
theorem errata_principal_cpow_sqrt_sub_neg {s t : ℝ} (hst : s < t) :
    ((s - t : ℂ) ^ ((1 : ℂ) / 2)) = Complex.I * Real.sqrt (t - s) := by
  have hneg : s - t < 0 := sub_neg.mpr hst
  have heq : (s - t : ℂ) = (((s - t : ℝ)) : ℂ) := by push_cast; rfl
  have hlog : Complex.log (((s - t : ℝ)) : ℂ) =
      (Real.log (-(s - t)) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg]
    · rw [Complex.log_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
        add_zero, Complex.arg_ofReal_of_neg hneg]
  rw [heq, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hneg.ne), hlog, add_mul,
    Complex.exp_add]
  have h1 : Complex.exp ((Real.log (-(s - t)) : ℂ) * ((1 : ℂ) / 2)) = Real.sqrt (t - s) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (neg_pos.mpr hneg), ← Real.sqrt_eq_rpow,
      neg_sub]
  have h2 : Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2)) = Complex.I := by
    have harg : (Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [h1, h2, mul_comm]

/-- **Branch inconsistency across eqs. `(3.3)` and `(3.5)`**: no sign `ε ∈ ({1, -1} : Set ℂ)`
for `ε * Complex.I * Real.sqrt (t - s)` simultaneously produces `+I` in eq. `(3.3)` and
`-I / α` in eq. `(3.5)`. -/
theorem errata_no_consistent_branch_for_I_and_alpha {α : ℝ} (hα : 1 ≤ α) :
    ¬∃ ε ∈ ({(1 : ℂ), -1} : Set ℂ),
      Tendsto (fun t : ℝ ↦
          ((Real.sqrt t / Real.log t : ℝ) : ℂ) *
            ∫ s in (1 : ℝ)..t, ((s : ℂ) * (ε * Complex.I * Real.sqrt (t - s)))⁻¹)
        atTop (𝓝 Complex.I) ∧
      Tendsto (fun t : ℝ ↦
          (Real.sqrt t : ℂ) *
            ∫ s in (1 : ℝ)..t,
              ((s : ℂ) ^ ((α : ℂ) + 1) * (ε * Complex.I * Real.sqrt (t - s)))⁻¹)
        atTop (𝓝 (-(Complex.I / (α : ℂ)))) := by
  rintro ⟨ε, hε, hI, halpha⟩
  rcases mem_insert_iff.mp hε with rfl | hεm
  · have hI' : Tendsto (fun t : ℝ ↦
        ((Real.sqrt t / Real.log t : ℝ) : ℂ) *
          ∫ s in (1 : ℝ)..t, ((s : ℂ) * (-Complex.I * Real.sqrt (t - s)))⁻¹)
        atTop (𝓝 (-Complex.I)) := by
      refine (hI.neg).congr fun t ↦ ?_
      have hcongr : (∫ s in (1 : ℝ)..t, ((s : ℂ) * (-Complex.I * Real.sqrt (t - s)))⁻¹) =
          -(∫ s in (1 : ℝ)..t, ((s : ℂ) * (1 * Complex.I * Real.sqrt (t - s)))⁻¹) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring_nf
      rw [hcongr]; ring
    have heq := tendsto_nhds_unique (errata_integral_branch_I_ii_alpha hα).1 hI'
    have h2I : (2 : ℂ) * Complex.I = 0 := by
      calc (2 : ℂ) * Complex.I = Complex.I + Complex.I := by ring
        _ = Complex.I + -Complex.I := by rw [← heq]
        _ = 0 := add_neg_cancel _
    exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)
  · rw [mem_singleton_iff] at hεm; subst hεm
    have halpha' : Tendsto (fun t : ℝ ↦
        (Real.sqrt t : ℂ) *
          ∫ s in (1 : ℝ)..t,
            ((s : ℂ) ^ ((α : ℂ) + 1) * (-Complex.I * Real.sqrt (t - s)))⁻¹)
        atTop (𝓝 (-(Complex.I / (α : ℂ)))) := by
      refine halpha.congr fun t ↦ ?_
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ by ring_nf
    exact (errata_integral_branch_I_ii_alpha hα).2.2.2
      (tendsto_nhds_unique (errata_integral_branch_I_ii_alpha hα).2.2.1 halpha')

end ElementaryIntegralSign

/-! ### 4. Homology cycle `δ_j` branch-point list typo in Lemma 4.1 -/

section NodalDeltaThreeBranchPoints

/-- **Branch-point counterexample for `δ_j` in Lemma 4.1** (`main.tex:717`):
for `g ≥ 3`, `IsOuterRoots a`, and `0 < ‖lam‖ < 1`, `lam ^ 2` is never a branch point of
`nodalRoots a lam` (`evalPoly 1 (nodalRoots a lam) (lam ^ 2) ≠ 0`), whereas `1 = nodalRoots a lam 2`
is a branch point and `1 ≠ lam ^ 2`. -/
theorem errata_nodalRoots_sq_ne_branchPoint {g : ℕ} (hg : 3 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) {lam : ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    (∀ k : Fin (2 * g + 1), nodalRoots a lam k ≠ lam ^ 2) ∧
      Hyperelliptic.evalPoly 1 (nodalRoots a lam) (lam ^ 2) ≠ 0 ∧
      nodalRoots a lam ⟨2, by omega⟩ = 1 ∧
      (1 : ℂ) ≠ lam ^ 2 := by
  have hsq_pos : 0 < ‖lam ^ 2‖ := by rw [norm_pow]; exact sq_pos_of_pos hlam0
  have hsq_lt_lam : ‖lam ^ 2‖ < ‖lam‖ := by rw [norm_pow]; nlinarith
  have hsq_lt_one : ‖lam ^ 2‖ < 1 := hsq_lt_lam.trans hlam1
  have hne_all : ∀ k : Fin (2 * g + 1), nodalRoots a lam k ≠ lam ^ 2 := by
    intro k hk
    rcases eq_or_ne k.val 0 with h0 | h0
    · have hk0 : k = 0 := Fin.ext h0
      rw [hk0, nodalRoots_zero] at hk; rw [← hk, norm_zero] at hsq_pos; exact lt_irrefl 0 hsq_pos
    · rcases eq_or_ne k.val 1 with h1 | h1
      · have hk1 : k = ⟨1, by omega⟩ := Fin.ext h1
        rw [hk1, nodalRoots_one (by omega)] at hk; rw [← hk] at hsq_lt_lam
        exact lt_irrefl _ hsq_lt_lam
      · rcases eq_or_ne k.val 2 with h2 | h2
        · have hk2 : k = ⟨2, by omega⟩ := Fin.ext h2
          rw [hk2, nodalRoots_two (by omega)] at hk; rw [← hk, norm_one] at hsq_lt_one
          exact lt_irrefl 1 hsq_lt_one
        · let j : Fin (2 * g - 2) := ⟨k.val - 3, by omega⟩
          have hkj : k = ⟨j.val + 3, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hkj, nodalRoots_add_three] at hk
          have haj := ha.1 j; rw [hk] at haj; linarith
  have heval_ne : Hyperelliptic.evalPoly 1 (nodalRoots a lam) (lam ^ 2) ≠ 0 := by
    rw [Hyperelliptic.evalPoly_def, one_mul, Finset.prod_ne_zero_iff]
    exact fun k _ ↦ sub_ne_zero.mpr (hne_all k).symm
  have h1_ne : (1 : ℂ) ≠ lam ^ 2 := fun h ↦ by
    rw [← h, norm_one] at hsq_lt_one; exact lt_irrefl 1 hsq_lt_one
  exact ⟨hne_all, heval_ne, nodalRoots_two (by omega) a lam, h1_ne⟩

/-- Explicit genus-3 witness (`a = ![2, 3, 4, 5]`, `lam = 1 / 2`) for
`errata_nodalRoots_sq_ne_branchPoint`. -/
theorem errata_nodalRoots_genusThree_branchPoint_witness :
    let a : Fin (2 * 3 - 2) → ℂ := ![2, 3, 4, 5]
    let lam : ℂ := 1 / 2
    IsOuterRoots a ∧
      (∀ k : Fin (2 * 3 + 1), nodalRoots a lam k ≠ lam ^ 2) ∧
      nodalRoots a lam ⟨2, by omega⟩ = 1 := by
  intro a lam
  have ha : IsOuterRoots a := by
    refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases k <;> norm_num [a]
    · fin_cases i <;> fin_cases j <;> simp_all [a] <;> norm_num
  obtain ⟨hne, _, h2, _⟩ := errata_nodalRoots_sq_ne_branchPoint (by omega : 3 ≤ 3) ha
    (lam := lam) (by norm_num [lam]) (by norm_num [lam])
  exact ⟨ha, hne, h2⟩

end NodalDeltaThreeBranchPoints

/-! ### 5. Stray factor `x` in `A_{22}` integrand and `B_{i,j}` definition -/

section StrayFactorAndPeriodB

/-- **Stray factor `x` in `A_{22}` integrand (`main.tex:1248`)**: on `outerRootsTwo 2 3`,
`1 / (x √(x(x - 2)(x - 3)))` and `1 / √(x(x - 2)(x - 3))` differ at every `x ∈ (0, 2) \ {1}`,
in particular at `x = 1 / 2`. -/
theorem errata_cuspII_A22_integrand_distinct_on_Ioo :
    IsCuspOuterRoots (outerRootsTwo 2 3) ∧
      (∀ x : ℝ, Hyperelliptic.evalPoly 1 (cuspNormRoots (outerRootsTwo 2 3)) (x : ℂ) =
        ((x * (x - 2) * (x - 3) : ℝ) : ℂ)) ∧
      (∀ x ∈ Ioo (0 : ℝ) 2, x ≠ 1 →
        1 / (x * Real.sqrt (x * (x - 2) * (x - 3))) ≠
          1 / Real.sqrt (x * (x - 2) * (x - 3))) ∧
      1 / ((1 / 2 : ℝ) * Real.sqrt ((1 / 2) * (1 / 2 - 2) * (1 / 2 - 3))) ≠
        1 / Real.sqrt ((1 / 2) * (1 / 2 - 2) * (1 / 2 - 3)) := by
  have hc : IsCuspOuterRoots (outerRootsTwo 2 3) :=
    errata_genusTwo_two_three_isOuterRoots.toCuspOuterRoots
  have heval : ∀ x : ℝ,
      Hyperelliptic.evalPoly 1 (cuspNormRoots (outerRootsTwo 2 3)) (x : ℂ) =
        ((x * (x - 2) * (x - 3) : ℝ) : ℂ) := fun x ↦ by
    rw [evalPoly_cuspNormRoots, outerPoly_two]; push_cast; ring
  have hne_all : ∀ x ∈ Ioo (0 : ℝ) 2, x ≠ 1 →
      1 / (x * Real.sqrt (x * (x - 2) * (x - 3))) ≠
        1 / Real.sqrt (x * (x - 2) * (x - 3)) := by
    intro x hx hx1 heq
    have hpoly_pos : 0 < x * (x - 2) * (x - 3) := by
      have h1 : 0 < (2 - x) * (3 - x) := mul_pos (by linarith [hx.2]) (by linarith [hx.2])
      nlinarith [hx.1]
    have hsqrt_ne : Real.sqrt (x * (x - 2) * (x - 3)) ≠ 0 :=
      (Real.sqrt_pos.mpr hpoly_pos).ne'
    have hinv := congrArg Inv.inv heq
    simp only [one_div, inv_inv] at hinv
    have hmul : x * Real.sqrt (x * (x - 2) * (x - 3)) =
        1 * Real.sqrt (x * (x - 2) * (x - 3)) := by rwa [one_mul]
    exact hx1 (mul_right_cancel₀ hsqrt_ne hmul)
  exact ⟨hc, heval, hne_all,
    hne_all (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

/-- **Eq. `(1.2)` `B_{i,j}` definition typo (`main.tex:145`)**: on `outerRootsTwo 2 3`, the true
`B`-period matrix `Hyperelliptic.periodB 1 (nodalRoots (outerRootsTwo 2 3) lam)` is eventually
not equal to `1` as `λ → 0` (`λ ≠ 0`), because its `(0, 0)` entry grows like `log ‖λ‖`. -/
theorem errata_periodB_ne_one_two_three :
    ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ),
      Hyperelliptic.periodB 1 (nodalRoots (outerRootsTwo 2 3) lam) ≠ 1 := by
  have hout := errata_genusTwo_two_three_isOuterRoots
  have hB00 := isBigO_nodal_periodB_00 (g := 2) le_rfl hout
  have hC0_ne : nodalLeadingConst (outerRootsTwo 2 3) ≠ 0 := nodalLeadingConst_ne_zero hout
  have hneg_log : Tendsto (fun lam : ℂ ↦ -Real.log ‖lam‖) (𝓝[≠] (0 : ℂ)) atTop := by
    have hnorm : Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hlam ↦ norm_pos_iff.mpr hlam)
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hnorm)
  obtain ⟨C, hC⟩ := hB00.bound
  let M : ℝ := (|C + 1| + 1) * ‖nodalLeadingConst (outerRootsTwo 2 3)‖ / 2
  filter_upwards [hC, hneg_log.eventually_gt_atTop M] with lam hlam hbig hBeq1
  simp only [norm_one, mul_one] at hlam
  have hB00_one : Hyperelliptic.periodB 1 (nodalRoots (outerRootsTwo 2 3) lam)
      ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by rw [hBeq1]; rfl
  rw [hB00_one] at hlam
  set w : ℂ := (2 / nodalLeadingConst (outerRootsTwo 2 3)) * (Real.log ‖lam‖ : ℂ)
  have htri : ‖w‖ - 1 ≤ C := by
    have h1 := norm_sub_norm_le w 1
    rw [norm_one, norm_sub_rev] at h1
    exact h1.trans hlam
  have hlog_pos : 0 < -Real.log ‖lam‖ := by
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    linarith
  have hw_norm : ‖w‖ = (2 / ‖nodalLeadingConst (outerRootsTwo 2 3)‖) * (-Real.log ‖lam‖) := by
    dsimp only [w]
    rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith : Real.log ‖lam‖ < 0)]
  have hC0_pos : 0 < ‖nodalLeadingConst (outerRootsTwo 2 3)‖ := norm_pos_iff.mpr hC0_ne
  have hcontra : |C + 1| + 1 < ‖w‖ := by
    have hmul := mul_lt_mul_of_pos_left hbig
      (by positivity : 0 < 2 / ‖nodalLeadingConst (outerRootsTwo 2 3)‖)
    have hM_eq : (2 / ‖nodalLeadingConst (outerRootsTwo 2 3)‖) * M = |C + 1| + 1 := by
      dsimp only [M]; field_simp [hC0_pos.ne']
    linarith
  linarith [le_abs_self (C + 1)]

end StrayFactorAndPeriodB

end

end Papers.arxiv_2005_11826

end
