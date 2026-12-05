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

public import Papers.arxiv_2007_03641.MainResults
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Model Misspecification Extension (Section 4.3, Theorem 4.7)

This module formalizes Section 4.3 of Jie Shen,
*One-Bit Compressed Sensing via One-Shot Hard Thresholding* (`arXiv:2007.03641v1`):

1. **Repaired Theorem 4.7 (`sparse_approx_misspec_repaired`)**: high-probability sparse
   approximation bound under model misspecification ($1 \le k < s$) with the sharp factor
   $2\sqrt{2k}\,\|z - \bar{x}\|_\infty$.
2. **Top-$k$ support recovery under misspecification (`support_recovery_misspec`,
   `support_recovery_misspec_sorted`)**: high-probability recovery of
   $\mathrm{supp}(\mathcal{H}_k(\bar{x}))$ when the repaired error bound is strictly below the
   smallest nonzero magnitude of $z = \mathcal{H}_k(\bar{x}) / \|\mathcal{H}_k(\bar{x})\|_2$.
3. **Counterexample to the literal statement (`counterexample_theorem_misspec_literal`)**:
   explicit proof that omitting the factor of $2$ on $\sqrt{2k}\,\|z - \bar{x}\|_\infty$ (caused by
   dropping a factor of $2$ when dividing $\frac{\lambda}{2}\|\hat{x}-z\|_2^2$ by $\lambda$ in
   Appendix A.4) fails for every constant $C \in \mathbb{R}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2007_03641

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

/-! ### 1. Absolute Constant and Repaired Theorem 4.7 -/

/-- Absolute constant in the misspecified sparse approximation bound. -/
noncomputable def cMisspec : ℝ := 2 * Real.sqrt 2 * cInfNorm

lemma cMisspec_def : cMisspec = 2 * Real.sqrt 2 * cInfNorm := by rfl

lemma cMisspec_pos : 0 < cMisspec := by
  rw [cMisspec_def]
  exact mul_pos (by positivity) cInfNorm_pos

private lemma measureReal_le_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E G : Set Ω} {P : Ω → Prop}
    (hP : ∀ᵐ ω ∂μ, P ω) (hsub : ∀ ω, ω ∈ E → P ω → ω ∈ G) :
    μ.real E ≤ μ.real G := by
  have hle_ae : E ≤ᵐ[μ] G := by
    filter_upwards [hP] with ω hωP hωE
    exact hsub ω hωE hωP
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle_ae)

/-- Repaired sparse approximation guarantee under model misspecification: for a unit signal
$\bar{x}$ with $\|\bar{x}\|_0 = s$ and target sparsity $1 \le k < s$, writing
$z = \mathcal{H}_k(\bar{x}) / \|\mathcal{H}_k(\bar{x})\|_2$,
$$\|\hat{x} - z\|_2 \le \frac{c_{\mathrm{mis}}}{\lambda}\sqrt{\frac{k \log d}{n}}
  + 2\sqrt{2k}\,\|z - \bar{x}\|_\infty$$
holds with probability at least $1 - d^{-10}$. -/
theorem sparse_approx_misspec_repaired {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)}
    (hmodel : GeneralOneBitModel μ a y θ xbar) (hxbar_norm : ‖xbar‖ = 1)
    (hxbar_sparse : l0Norm xbar = s) (hk : 1 ≤ k) (hks : k < s) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k -
        normalizedHardThreshold k xbar‖ ≤
        (cMisspec / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n) +
          2 * Real.sqrt (2 * (k : ℝ)) * lInfNorm (normalizedHardThreshold k xbar - xbar)} := by
  have hxbar_ne : xbar ≠ 0 := by
    intro h
    rw [h, l0Norm_zero] at hxbar_sparse
    omega
  have hA_ind : iIndepFun a μ :=
    hmodel.indep_samples.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hae : ∀ᵐ ω ∂μ, correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) ≠ 0 :=
    ae_correlationVec_ne_zero hn hd hmodel.a_hasLaw hA_ind hmodel.y_mem_sign
  have hprob := prob_lInfNorm_avg_sub_le hmodel hxbar_norm hn hd
  refine hprob.trans (measureReal_le_of_ae_imp hae fun ω hE hN ↦ ?_)
  have hopt := isGlobalOpt_oneShotEstimator (a := fun i ↦ a i ω) (y := fun i ↦ y i ω) hk hN
  have hdet := norm_sub_le_of_isGlobalOpt_misspec hn hk hmodel.avgCorr_pos hxbar_ne hopt
  have hcoef : 0 ≤ 2 * Real.sqrt (2 * (k : ℝ)) / avgCorrParam θ :=
    div_nonneg (by positivity) hmodel.avgCorr_pos.le
  have hsqrt_eq :
      2 * Real.sqrt (2 * (k : ℝ)) / avgCorrParam θ * (cInfNorm * Real.sqrt (Real.log d / n)) =
        (cMisspec / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n) := by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlog_nn : 0 ≤ Real.log d / n :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (Nat.cast_nonneg n)
    rw [cMisspec_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc (k : ℝ),
      Real.sqrt_mul hk_nn]
    ring
  calc ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k - normalizedHardThreshold k xbar‖
      ≤ 2 * Real.sqrt (2 * (k : ℝ)) / avgCorrParam θ *
          lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) -
            avgCorrParam θ • xbar) +
          2 * Real.sqrt (2 * (k : ℝ)) * lInfNorm (normalizedHardThreshold k xbar - xbar) := hdet
    _ ≤ 2 * Real.sqrt (2 * (k : ℝ)) / avgCorrParam θ *
          (cInfNorm * Real.sqrt (Real.log d / n)) +
          2 * Real.sqrt (2 * (k : ℝ)) * lInfNorm (normalizedHardThreshold k xbar - xbar) :=
        add_le_add (mul_le_mul_of_nonneg_left hE hcoef) le_rfl
    _ = (cMisspec / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n) +
          2 * Real.sqrt (2 * (k : ℝ)) * lInfNorm (normalizedHardThreshold k xbar - xbar) := by
        rw [hsqrt_eq]

/-- High-probability top-$k$ support recovery under model misspecification: when the repaired error
bound is strictly smaller than the minimum nonzero magnitude of
$z = \mathcal{H}_k(\bar{x}) / \|\mathcal{H}_k(\bar{x})\|_2$,
$\mathrm{supp}(\mathcal{H}_k(\bar{x})) \subseteq \mathrm{supp}(\hat{x})$ holds with probability
at least $1 - d^{-10}$. -/
theorem support_recovery_misspec {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)}
    (hmodel : GeneralOneBitModel μ a y θ xbar) (hxbar_norm : ‖xbar‖ = 1)
    (hxbar_sparse : l0Norm xbar = s) (hk : 1 ≤ k) (hks : k < s) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hmin : (cMisspec / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n) +
      2 * Real.sqrt (2 * (k : ℝ)) * lInfNorm (normalizedHardThreshold k xbar - xbar) <
        minSupportAbs (normalizedHardThreshold k xbar)) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | supp (hardThreshold k xbar) ⊆
        supp (oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k)} := by
  have hxbar_ne : xbar ≠ 0 := by
    intro h
    rw [h, l0Norm_zero] at hxbar_sparse
    omega
  have hnorm_pos : 0 < ‖hardThreshold k xbar‖ := norm_hardThreshold_pos_of_ne_zero hk hxbar_ne
  have hsupp_eq : supp (normalizedHardThreshold k xbar) = supp (hardThreshold k xbar) := by
    rw [normalizedHardThreshold_def, supp_smul (inv_ne_zero hnorm_pos.ne')]
  have hrec := sparse_approx_misspec_repaired hmodel hxbar_norm hxbar_sparse hk hks hn hd
  refine hrec.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  rw [← hsupp_eq]
  exact supp_subset_of_norm_sub_lt_minSupportAbs (lt_of_le_of_lt hω hmin)

/-- Sufficient condition for top-$k$ support recovery of a descending-magnitude-ordered unit signal
under model misspecification (`content.tex:369-372`, with the repaired factor of $2$): when
$|\bar{x}_k| \le (1/\alpha - 1)|\bar{x}_0|$ (0-indexed) and the statistical plus misspecification
error stays below $|\bar{x}_{k-1}|$, $\mathrm{supp}(\mathcal{H}_k(\bar{x})) \subseteq
\mathrm{supp}(\hat{x})$ holds with probability at least $1 - d^{-10}$. -/
theorem support_recovery_misspec_sorted {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)}
    (hmodel : GeneralOneBitModel μ a y θ xbar) (hxbar_norm : ‖xbar‖ = 1)
    (hxbar_sparse : l0Norm xbar = s) (hk : 1 ≤ k) (hks : k < s) (hkd : k < d) (hn : 1 ≤ n)
    (hmono : Antitone (fun j : Fin d ↦ |xbar j|))
    (hdom : |xbar ⟨k, hkd⟩| ≤ (1 / ‖hardThreshold k xbar‖ - 1) * |xbar ⟨0, by omega⟩|)
    (hmin : (cMisspec / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n) +
      2 * Real.sqrt (2 * (k : ℝ)) *
        ((1 / ‖hardThreshold k xbar‖ - 1) * |xbar ⟨0, by omega⟩|) <
          |xbar ⟨k - 1, by omega⟩|) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | supp (hardThreshold k xbar) ⊆
        supp (oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k)} := by
  have hd : 1 ≤ d := by omega
  have hxbar_ne : xbar ≠ 0 := by
    intro h
    rw [h, l0Norm_zero] at hxbar_sparse
    omega
  have hα_pos : 0 < ‖hardThreshold k xbar‖ := norm_hardThreshold_pos_of_ne_zero hk hxbar_ne
  have hα_le_one : ‖hardThreshold k xbar‖ ≤ 1 := by
    have hsq : ‖hardThreshold k xbar‖ ^ 2 ≤ ‖xbar‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hardThreshold_apply]
      split_ifs
      · exact le_rfl
      · simpa using sq_nonneg (xbar j)
    rw [hxbar_norm, one_pow] at hsq
    nlinarith [norm_nonneg (hardThreshold k xbar)]
  have hinf_eq : lInfNorm (normalizedHardThreshold k xbar - xbar) =
      (1 / ‖hardThreshold k xbar‖ - 1) * |xbar ⟨0, by omega⟩| := by
    rw [lInfNorm_normalizedHardThreshold_sub_eq_max hk hkd hxbar_norm hmono, max_eq_left hdom]
  have hz_ne : normalizedHardThreshold k xbar ≠ 0 := by
    intro h
    have h1 := norm_normalizedHardThreshold hk hxbar_ne
    rw [h, norm_zero] at h1
    norm_num at h1
  have hsupp_ne : (supp (normalizedHardThreshold k xbar)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt supp_eq_empty_iff.mp hz_ne)
  have hmin_ge : |xbar ⟨k - 1, by omega⟩| ≤ minSupportAbs (normalizedHardThreshold k xbar) := by
    rw [minSupportAbs_def, dite_eq_left hsupp_ne, Finset.le_inf'_iff]
    intro j hj
    have hj_top : j ∈ topMagSupp k xbar := by
      by_contra hnot
      rw [mem_supp_iff, normalizedHardThreshold_def, PiLp.smul_apply, smul_eq_mul,
        hardThreshold_apply, ite_eq_right hnot, mul_zero] at hj
      exact hj rfl
    have hcoord_ge : |xbar ⟨k - 1, by omega⟩| ≤ |xbar j| := by
      by_contra hlt
      push Not at hlt
      have hj_ge : k ≤ j.val := by
        by_contra hj_lt
        have hle_fin : j ≤ ⟨k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        exact not_le.mpr hlt (hmono hle_fin)
      have hT_sub : Finset.univ.filter (fun i : Fin d ↦ i.val < k) ⊆ topMagSupp k xbar := by
        intro i hi
        have hi_lt : i.val < k := (Finset.mem_filter.mp hi).2
        have hi_le : i ≤ ⟨k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        have hj_lt_i : |xbar j| < |xbar i| := lt_of_lt_of_le hlt (hmono hi_le)
        by_contra hi_not
        have hle := Matrix.abs_le_of_mem_topMagSupport
          (topMagSupp_def k xbar ▸ hj_top) (topMagSupp_def k xbar ▸ hi_not)
        exact not_lt.mpr hle hj_lt_i
      have hj_not_T : j ∉ Finset.univ.filter (fun i : Fin d ↦ i.val < k) := by
        simp [not_lt.mpr hj_ge]
      have hins : insert j (Finset.univ.filter (fun i : Fin d ↦ i.val < k)) ⊆ topMagSupp k xbar :=
        Finset.insert_subset hj_top hT_sub
      have hT_card : (Finset.univ.filter (fun i : Fin d ↦ i.val < k)).card = k := by
        have heq : Finset.univ.filter (fun i : Fin d ↦ i.val < k) =
            Finset.univ.image (Fin.castLE hkd.le) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
            Fin.val_castLE]
          exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
        rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hkd.le)]
        simp
      have hcard_le := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hj_not_T, hT_card, card_topMagSupp] at hcard_le
      omega
    have hinv_ge_one : 1 ≤ (‖hardThreshold k xbar‖)⁻¹ :=
      one_le_inv₀ hα_pos |>.mpr hα_le_one
    rw [normalizedHardThreshold_def, PiLp.smul_apply, smul_eq_mul, hardThreshold_apply,
      ite_eq_left hj_top, abs_mul, abs_of_pos (inv_pos.mpr hα_pos)]
    calc |xbar ⟨k - 1, by omega⟩| ≤ |xbar j| := hcoord_ge
      _ = 1 * |xbar j| := (one_mul _).symm
      _ ≤ (‖hardThreshold k xbar‖)⁻¹ * |xbar j| :=
          mul_le_mul_of_nonneg_right hinv_ge_one (abs_nonneg _)
  exact support_recovery_misspec hmodel hxbar_norm hxbar_sparse hk hks hn hd
    (by rw [hinf_eq]; exact lt_of_lt_of_le hmin hmin_ge)

/-! ### 2. Counterexample to the Literal Statement of Theorem 4.7 -/

private noncomputable def swapFin2 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

private lemma swapFin2_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    swapFin2 v 0 = v 1 := by
  simp [swapFin2, LinearIsometryEquiv.piLpCongrLeft]

private lemma swapFin2_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    swapFin2 v 1 = v 0 := by
  simp [swapFin2, LinearIsometryEquiv.piLpCongrLeft]

private lemma topMagSupp_one_fin2_eq_zero_of_eq {x : EuclideanSpace ℝ (Fin 2)}
    (heq : |x 0| = |x 1|) :
    topMagSupp 1 x = {0} := by
  have hcard : (topMagSupp 1 x).card = 1 := by rw [card_topMagSupp]; decide
  have h0 : (0 : Fin 2) ∈ topMagSupp 1 x := by
    by_contra h0_not
    have h1 : (1 : Fin 2) ∈ topMagSupp 1 x := by
      rcases Finset.card_eq_one.mp hcard with ⟨j, hj⟩
      fin_cases j
      · exact absurd (hj ▸ Finset.mem_singleton_self (0 : Fin 2)) h0_not
      · exact hj ▸ Finset.mem_singleton_self (1 : Fin 2)
    rcases Matrix.abs_lt_or_eq_and_lt_of_mem_topMagSupport
        (topMagSupp_def 1 x ▸ h1) (topMagSupp_def 1 x ▸ h0_not) with hlt | ⟨_, hlt⟩
    · exact lt_irrefl _ (heq ▸ hlt)
    · exact absurd hlt (by decide)
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0) (by simp [hcard])).symm

private lemma topMagSupp_one_fin2_eq_one_of_lt {x : EuclideanSpace ℝ (Fin 2)}
    (hlt : |x 0| < |x 1|) :
    topMagSupp 1 x = {1} := by
  have hcard : (topMagSupp 1 x).card = 1 := by rw [card_topMagSupp]; decide
  have h1 : (1 : Fin 2) ∈ topMagSupp 1 x := by
    by_contra h1_not
    have h0 : (0 : Fin 2) ∈ topMagSupp 1 x := by
      rcases Finset.card_eq_one.mp hcard with ⟨j, hj⟩
      fin_cases j
      · exact hj ▸ Finset.mem_singleton_self (0 : Fin 2)
      · exact absurd (hj ▸ Finset.mem_singleton_self (1 : Fin 2)) h1_not
    have hle := Matrix.abs_le_of_mem_topMagSupport
      (topMagSupp_def 1 x ▸ h0) (topMagSupp_def 1 x ▸ h1_not)
    exact not_lt.mpr hle hlt
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h1) (by simp [hcard])).symm

/-- Counterexample showing that the literal misspecification bound omitting the factor of $2$ on
$\sqrt{2k}\,\|z - \bar{x}\|_\infty$ fails for every constant $C \in \mathbb{R}$: for
$\bar{x} = (1/\sqrt{2}, 1/\sqrt{2}) \in \mathbb{R}^2$ and $k = 1$, coordinate symmetry makes the
estimator select $e_1$ with probability approaching $1/2$, while $\|e_1 - e_0\|_2 = \sqrt{2} > 1 =
\sqrt{2k}\,\|z - \bar{x}\|_\infty$. -/
theorem counterexample_theorem_misspec_literal (C : ℝ) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (xbar : EuclideanSpace ℝ (Fin 2)),
      ‖xbar‖ = 1 ∧ l0Norm xbar = 2 ∧
      let Ω := Fin n → EuclideanSpace ℝ (Fin 2)
      let μ : Measure Ω := Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin 2)))
      let a : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
      let y : Fin n → Ω → ℝ := fun i ω ↦ signOne ⟪ω i, xbar⟫
      let θ : Fin n → ℝ → ℝ := fun _ ↦ signOne
      GeneralOneBitModel μ a y θ xbar ∧
      μ.real {ω | ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) 1 -
        normalizedHardThreshold 1 xbar‖ ≤
        (C / avgCorrParam θ) * Real.sqrt ((1 : ℝ) * Real.log (2 : ℕ) / n) +
          Real.sqrt (2 * (1 : ℝ)) * lInfNorm (normalizedHardThreshold 1 xbar - xbar)} <
        1 - (2 : ℝ) ^ (-10 : ℤ) := by
  classical
  let s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt_one : 1 < s2 := by nlinarith
  have hs2_lt_two : s2 < 2 := by nlinarith
  let lam : ℝ := Real.sqrt (2 / Real.pi)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  let M1 : ℝ := cInfNorm * Real.sqrt (Real.log 2) / (lam / s2)
  let M2 : ℝ := (max C 0 / lam) * Real.sqrt (Real.log 2) / (s2 - 1)
  obtain ⟨n0, hn0⟩ := exists_nat_gt ((max M1 M2) ^ 2 + 1)
  let n : ℕ := max n0 1
  have hn1 : 1 ≤ n := le_max_right n0 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_gt : (max M1 M2) ^ 2 < (n : ℝ) := by
    have hle : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n0 1
    linarith
  have hsqrt_n_gt : max M1 M2 < Real.sqrt n := by
    have hnn : 0 ≤ max M1 M2 :=
      le_trans (div_nonneg (mul_nonneg cInfNorm_pos.le (Real.sqrt_nonneg _))
        (div_nonneg hlam_pos.le hs2_pos.le)) (le_max_left M1 M2)
    have hsq := Real.sq_sqrt hn_pos.le
    nlinarith [Real.sqrt_nonneg n]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbound1 : cInfNorm * Real.sqrt (Real.log 2 / n) < lam / s2 := by
    have h1 : M1 < Real.sqrt n := lt_of_le_of_lt (le_max_left M1 M2) hsqrt_n_gt
    have h2 : cInfNorm * Real.sqrt (Real.log 2) < Real.sqrt n * (lam / s2) :=
      (div_lt_iff₀ (div_pos hlam_pos hs2_pos)).mp h1
    rw [Real.sqrt_div hlog2_nn, mul_div_assoc', div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    linarith
  have hbound2 : (max C 0 / lam) * Real.sqrt (Real.log 2 / n) < s2 - 1 := by
    have h1 : M2 < Real.sqrt n := lt_of_le_of_lt (le_max_right M1 M2) hsqrt_n_gt
    have h2 : (max C 0 / lam) * Real.sqrt (Real.log 2) < Real.sqrt n * (s2 - 1) :=
      (div_lt_iff₀ (by linarith)).mp h1
    rw [Real.sqrt_div hlog2_nn, mul_div_assoc', div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    linarith
  let xbar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ s2⁻¹)
  have hxbar_apply : ∀ j : Fin 2, xbar j = s2⁻¹ := fun _ ↦ rfl
  have hxbar_norm : ‖xbar‖ = 1 := by
    have hsq : ‖xbar‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [hxbar_apply, inv_pow, hs2_sq]
      norm_num
    nlinarith [norm_nonneg xbar]
  have hxbar_l0 : l0Norm xbar = 2 := by
    have hsupp : supp xbar = Finset.univ := by
      ext j
      simp [hxbar_apply, hs2_pos.ne']
    rw [l0Norm_def, hsupp]
    decide
  have htop_xbar : topMagSupp 1 xbar = {0} :=
    topMagSupp_one_fin2_eq_zero_of_eq (by simp [hxbar_apply])
  have hht_xbar : hardThreshold 1 xbar = EuclideanSpace.single (0 : Fin 2) s2⁻¹ := by
    ext j
    rw [hardThreshold_apply, htop_xbar]
    fin_cases j <;> simp [hxbar_apply, EuclideanSpace.single]
  have hz_eq : normalizedHardThreshold 1 xbar = EuclideanSpace.single (0 : Fin 2) 1 := by
    have hnorm_ht : ‖hardThreshold 1 xbar‖ = s2⁻¹ := by
      rw [hht_xbar]
      simp [EuclideanSpace.single, hs2_pos.le]
    rw [normalizedHardThreshold_def, hnorm_ht, hht_xbar, inv_inv]
    ext j
    fin_cases j <;> simp [EuclideanSpace.single, hs2_pos.ne']
  have hlInf_z_sub : lInfNorm (normalizedHardThreshold 1 xbar - xbar) = s2⁻¹ := by
    rw [hz_eq]
    have h0_le : |(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - xbar) 0| ≤ s2⁻¹ := by
      have hcoord0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - xbar) 0 = 1 - s2⁻¹ := by
        simp [EuclideanSpace.single, hxbar_apply]
      rw [hcoord0]
      have hinv_lt : s2⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs2_gt_one
      rw [abs_of_nonneg (by linarith)]
      have h2inv : 1 ≤ 2 * s2⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hs2_pos]
        linarith
      linarith
    have h1_eq : |(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - xbar) 1| = s2⁻¹ := by
      have hcoord1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - xbar) 1 = -s2⁻¹ := by
        simp [EuclideanSpace.single, hxbar_apply]
      rw [hcoord1, abs_neg, abs_of_pos (inv_pos.mpr hs2_pos)]
    apply le_antisymm
    · rw [lInfNorm_le_iff (inv_nonneg.mpr hs2_pos.le)]
      intro j
      fin_cases j
      · exact h0_le
      · exact h1_eq.le
    · rw [← h1_eq]
      exact abs_apply_le_lInfNorm _ 1
  refine ⟨n, hn1, xbar, hxbar_norm, hxbar_l0, ?_⟩
  let Ω := Fin n → EuclideanSpace ℝ (Fin 2)
  let μ : Measure Ω := Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin 2)))
  let a : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
  let y : Fin n → Ω → ℝ := fun i ω ↦ signOne ⟪ω i, xbar⟫
  let θ : Fin n → ℝ → ℝ := fun _ ↦ signOne
  have ha_law : ∀ i, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin 2))) μ :=
    fun i ↦ (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) i).hasLaw
  have ha_ind : iIndepFun a μ := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hmodel : GeneralOneBitModel μ a y θ xbar :=
    generalOneBitModel_pi_stdGaussian hn1 xbar
  refine ⟨hmodel, ?_⟩
  let v : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω)
  let swapAll : Ω → Ω := fun ω i ↦ swapFin2 (ω i)
  have hmp_swap : MeasurePreserving swapFin2 (stdGaussian (EuclideanSpace ℝ (Fin 2)))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    ⟨swapFin2.continuous.measurable, stdGaussian_map swapFin2⟩
  have hmp_all : MeasurePreserving swapAll μ μ :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hmp_swap
  have hswap_xbar : swapFin2 xbar = xbar := by
    ext j
    fin_cases j
    · change (swapFin2 xbar) 0 = xbar 0
      rw [swapFin2_apply_zero, hxbar_apply]
    · change (swapFin2 xbar) 1 = xbar 1
      rw [swapFin2_apply_one, hxbar_apply]
  have hy_swap : ∀ i ω, y i (swapAll ω) = y i ω := fun i ω ↦ by
    change signOne ⟪swapFin2 (ω i), xbar⟫ = signOne ⟪ω i, xbar⟫
    conv_lhs => rw [← hswap_xbar]
    rw [LinearIsometryEquiv.inner_map_map]
  have hv_swap : ∀ ω, v (swapAll ω) = swapFin2 (v ω) := fun ω ↦ by
    ext j
    fin_cases j
    · change v (swapAll ω) 0 = (swapFin2 (v ω)) 0
      rw [swapFin2_apply_zero]
      simp only [v, correlationVec_apply, hy_swap, a, swapAll, swapFin2_apply_zero]
    · change v (swapAll ω) 1 = (swapFin2 (v ω)) 1
      rw [swapFin2_apply_one]
      simp only [v, correlationVec_apply, hy_swap, a, swapAll, swapFin2_apply_one]
  let A : Set Ω := {ω | 0 < v ω 0 ∧ v ω 0 < v ω 1}
  let B : Set Ω := {ω | 0 < v ω 1 ∧ v ω 1 < v ω 0}
  have hv_meas : Measurable v := by
    simp only [v, correlationVec_def]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (hmodel.y_measurable i).smul (hmodel.a_measurable i)
  have hv0_meas : Measurable (fun ω ↦ v ω 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp hv_meas
  have hv1_meas : Measurable (fun ω ↦ v ω 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp hv_meas
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const hv0_meas).inter (measurableSet_lt hv0_meas hv1_meas)
  have hpre_A : swapAll ⁻¹' A = B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, B, hv_swap, swapFin2_apply_zero,
      swapFin2_apply_one]
  have hμA_eq_μB : μ.real A = μ.real B := by
    rw [← hpre_A]
    have hmeq := hmp_all.measure_preimage hA_meas.nullMeasurableSet
    simp only [Measure.real, hmeq]
  have hnull_eq : μ {ω | v ω 0 = v ω 1} = 0 := by
    let u : EuclideanSpace ℝ (Fin 2) :=
      s2⁻¹ • (EuclideanSpace.single (0 : Fin 2) 1 - EuclideanSpace.single (1 : Fin 2) 1)
    have hu_norm : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [u, EuclideanSpace.single, inv_pow, hs2_sq]
        norm_num
      nlinarith [norm_nonneg u]
    have hinner_u : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪w, u⟫ = s2⁻¹ * (w 0 - w 1) := fun w ↦ by
      rw [inner_smul_right, inner_sub_right, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_right]
      simp
    have hsub_union :
        {ω | v ω 0 = v ω 1} ⊆
          ⋃ σ : Fin n → Bool,
            {ω | ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * ⟪a i ω, u⟫ = 0} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      refine ⟨fun i ↦ decide (y i ω = 1), ?_⟩
      have hdiff : v ω 0 - v ω 1 = 0 := sub_eq_zero.mpr hω
      have hsum_eq :
          ∑ i : Fin n, (if decide (y i ω = 1) then (1 : ℝ) else -1) * ⟪a i ω, u⟫ =
            s2⁻¹ * (v ω 0 - v ω 1) := by
        simp only [v, correlationVec_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hinner_u (a i ω)]
        rcases hmodel.y_mem_sign i ω with h1 | h2
        · simp [h1]
        · rw [h2]; split_ifs with h
          · simp at h; norm_num at h
          · ring
      rw [hsum_eq, hdiff, mul_zero]
    refine measure_mono_null hsub_union (measure_iUnion_null fun σ ↦ ?_)
    let s : Fin n → ℝ := fun i ↦ if σ i then (1 : ℝ) else -1
    let X : Fin n → Ω → ℝ := fun i ω ↦ s i * ⟪a i ω, u⟫
    have hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ := by
      intro i
      have hproj := hasLaw_inner_stdGaussian_of_norm_eq_one (ha_law i) hu_norm
      have hmul := gaussianReal_const_mul hproj (s i)
      convert hmul using 2
      · ring
      · ext
        by_cases hσ : σ i <;> simp [s, hσ]
    have hX_ind : iIndepFun X μ :=
      ha_ind.comp (fun i (w : EuclideanSpace ℝ (Fin 2)) ↦ s i * ⟪w, u⟫)
        (fun i ↦ measurable_const.mul
          (continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)))
    have hsum_law := hasLaw_sum_gaussianReal_zero_one hX_law hX_ind
    have hn_ne : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have : NullSingletonClass (gaussianReal 0 (n : ℝ≥0)) :=
      nullSingletonClass_gaussianReal hn_ne
    have hmeq := hsum_law.measure_eq (measurableSet_singleton (0 : ℝ))
    simpa only [X, Set.ofPred_eq_eq_singleton, measure_singleton] using hmeq
  let E : Set Ω := {ω | lInfNorm ((n : ℝ)⁻¹ • v ω - avgCorrParam θ • xbar) ≤
    cInfNorm * Real.sqrt (Real.log (2 : ℕ) / n)}
  have hE_prob : 1 - (2 : ℝ) ^ (-10 : ℤ) ≤ μ.real E := by
    simpa only [E, v, Nat.cast_ofNat] using
      prob_lInfNorm_avg_sub_le hmodel hxbar_norm hn1 (by omega)
  have hE_sub : E ⊆ A ∪ B ∪ {ω | v ω 0 = v ω 1} := by
    intro ω hω
    have hθ_eq : avgCorrParam θ = lam := avgCorrParam_signOne hn1
    have hpos_coord : ∀ j : Fin 2, 0 < v ω j := fun j ↦ by
      have habs := (abs_apply_le_lInfNorm _ j).trans hω
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hθ_eq, hxbar_apply] at habs
      have h1 : lam * s2⁻¹ - (n : ℝ)⁻¹ * v ω j ≤ cInfNorm * Real.sqrt (Real.log 2 / n) := by
        have := (abs_le.mp habs).1
        norm_num at this ⊢
        linarith
      have h2 : 0 < (n : ℝ)⁻¹ * v ω j := by
        have : cInfNorm * Real.sqrt (Real.log 2 / n) < lam * s2⁻¹ := by
          simpa [div_eq_mul_inv] using hbound1
        linarith
      exact pos_of_mul_pos_right h2 (inv_nonneg.mpr hn_pos.le)
    have h0 := hpos_coord 0
    have h1 := hpos_coord 1
    rcases lt_trichotomy (v ω 0) (v ω 1) with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨h0, hlt⟩)
    · exact Or.inr heq
    · exact Or.inl (Or.inr ⟨h1, hgt⟩)
  have hμA_ge : (1 - (2 : ℝ) ^ (-10 : ℤ)) / 2 ≤ μ.real A := by
    have hle : μ.real E ≤ μ.real A + μ.real B := by
      have h1 : μ E ≤ μ (A ∪ B ∪ {ω | v ω 0 = v ω 1}) := measure_mono hE_sub
      have h2 : μ (A ∪ B ∪ {ω | v ω 0 = v ω 1}) ≤ μ (A ∪ B) := by
        calc μ (A ∪ B ∪ {ω | v ω 0 = v ω 1})
            ≤ μ (A ∪ B) + μ {ω | v ω 0 = v ω 1} := measure_union_le _ _
          _ = μ (A ∪ B) := by rw [hnull_eq, add_zero]
      have h3 : μ.real E ≤ μ.real (A ∪ B) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (h1.trans h2)
      exact h3.trans (measureReal_union_le A B)
    norm_num at hE_prob ⊢
    linarith
  let Good : Set Ω := {ω | ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) 1 -
    normalizedHardThreshold 1 xbar‖ ≤
    (C / avgCorrParam θ) * Real.sqrt ((1 : ℝ) * Real.log (2 : ℕ) / n) +
      Real.sqrt (2 * (1 : ℝ)) * lInfNorm (normalizedHardThreshold 1 xbar - xbar)}
  have hGood_sub : Good ⊆ Aᶜ := by
    intro ω hω hωA
    have hlt_abs : |v ω 0| < |v ω 1| := by
      rw [abs_of_pos hωA.1, abs_of_pos (hωA.1.trans hωA.2)]
      exact hωA.2
    have htop_v : topMagSupp 1 (v ω) = {1} := topMagSupp_one_fin2_eq_one_of_lt hlt_abs
    have hht_v : hardThreshold 1 (v ω) = EuclideanSpace.single (1 : Fin 2) (v ω 1) := by
      ext j
      rw [hardThreshold_apply, htop_v]
      fin_cases j <;> simp [EuclideanSpace.single]
    have hv1_pos : 0 < v ω 1 := hωA.1.trans hωA.2
    have hxhat_eq : oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) 1 =
        EuclideanSpace.single (1 : Fin 2) 1 := by
      rw [oneShotEstimator_def, normalizedHardThreshold_def]
      change ‖hardThreshold 1 (v ω)‖⁻¹ • hardThreshold 1 (v ω) = _
      have hnorm_v : ‖hardThreshold 1 (v ω)‖ = v ω 1 := by
        rw [hht_v]
        simp [EuclideanSpace.single, abs_of_pos hv1_pos]
      rw [hnorm_v, hht_v]
      ext j
      fin_cases j <;> simp [EuclideanSpace.single, hv1_pos.ne']
    have hdist : ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) 1 -
        normalizedHardThreshold 1 xbar‖ = s2 := by
      rw [hxhat_eq, hz_eq]
      have hsq : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [EuclideanSpace.single]
        norm_num
      nlinarith [norm_nonneg (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]
    have hrhs_lt : (C / avgCorrParam θ) * Real.sqrt ((1 : ℝ) * Real.log (2 : ℕ) / n) +
        Real.sqrt (2 * (1 : ℝ)) * lInfNorm (normalizedHardThreshold 1 xbar - xbar) < s2 := by
      rw [avgCorrParam_signOne hn1, hlInf_z_sub, one_mul, mul_one, mul_inv_cancel₀ hs2_pos.ne']
      have hC_le : (C / lam) * Real.sqrt (Real.log (2 : ℕ) / n) ≤
          (max C 0 / lam) * Real.sqrt (Real.log 2 / n) := by
        have h1 : C / lam ≤ max C 0 / lam :=
          div_le_div_of_nonneg_right (le_max_left C 0) hlam_pos.le
        have h2 : (C / lam) * Real.sqrt (Real.log 2 / n) ≤
            (max C 0 / lam) * Real.sqrt (Real.log 2 / n) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        simpa only [Nat.cast_ofNat] using h2
      linarith
    exact not_lt.mpr (hdist ▸ hω) hrhs_lt
  have hGood_le : μ.real Good ≤ 1 - μ.real A := by
    calc μ.real Good ≤ μ.real Aᶜ := measureReal_mono hGood_sub (measure_ne_top _ _)
      _ = 1 - μ.real A := by rw [measureReal_compl hA_meas, probReal_univ]
  change μ.real Good < 1 - (2 : ℝ) ^ (-10 : ℤ)
  norm_num at hμA_ge ⊢
  linarith

end Papers.arxiv_2007_03641
