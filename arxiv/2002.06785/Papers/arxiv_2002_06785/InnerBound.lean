module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amna Ajaib, Amjad Hussain, "Weighted CBMO
   estimates for the commutators of matrix Hausdorff operator on Heisenberg group",
   arXiv:2002.06785v1 (https://arxiv.org/abs/2002.06785v1). Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2002_06785.WeightsAndMinkowski
/-!
# Dyadic Decomposition and Inner $L^{q_2}(E_k; w)$ Commutator Bound (Eqs. (3.1)–(3.9))

This module establishes the dyadic annulus decomposition of weighted $L^{q_1}$ norms on balls,
measurability of the Korányi-adapted matrix norm, $A_1$-weight unweighted-to-weighted ball
comparisons, and the inner $L^{q_2}(E_k; w)$ estimate for the matrix Hausdorff commutator
$T^b_{\Phi, A}$ (Section 3, Eqs. (3.1)–(3.9)) of Amna Ajaib and Amjad Hussain, *Weighted CBMO
estimates for the commutators of matrix Hausdorff operator on Heisenberg group*
(`arXiv:2002.06785v1`, 2020).

## Main declarations

- `Papers.arxiv_2002_06785.weightedLpENNReal_ball_le_tsum_annulus`: Dyadic annulus cover bound.
- `Papers.arxiv_2002_06785.a1_ball_unweighted_Lp_le`: $A_1(\mathbb{H}^n)$ ball $L^p$ comparison.
- `Papers.arxiv_2002_06785.inner_commutator_bound`: Inner $L^{q_2}(E_k; w)$ bound
  (`main.tex:308`–`478`).

## Source correspondence

- `main.tex` (`arXiv:2002.06785v1`), Section 3, Eqs. (3.1)–(3.9) and the inner bound
  (`main.tex:308`–`478`).
-/
@[expose] public section
open Filter Function Matrix MeasureTheory Metric Set Topology HeisenbergGroupN
open scoped ENNReal NNReal
noncomputable section
namespace Papers.arxiv_2002_06785
/-! ### 1. Dyadic Annulus Decomposition and Measurability Helpers -/
section DyadicDecomposition
private lemma continuous_koranyiNorm' (n : ℕ) : Continuous (koranyiNorm (n := n)) :=
  (continuous_id.dist continuous_const).congr fun η ↦ HeisenbergGroupN.dist_one_right η

private lemma ennreal_tsum_rpow_le {ι : Type*} {θ : ℝ} (hθ_pos : 0 < θ) (hθ1 : θ ≤ 1)
    (a : ι → ℝ≥0∞) :
    (∑' i : ι, a i) ^ θ ≤ ∑' i : ι, a i ^ θ := by
  classical
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  have hiSup : (⨆ s : Finset ι, ∑ i ∈ s, a i) ^ θ =
      ⨆ s : Finset ι, (∑ i ∈ s, a i) ^ θ := by
    apply le_antisymm
    · have h1 : (⨆ s : Finset ι, ∑ i ∈ s, a i) ≤
          (⨆ s : Finset ι, (∑ i ∈ s, a i) ^ θ) ^ (1 / θ) := by
        refine iSup_le fun s ↦ ?_
        calc ∑ i ∈ s, a i = ((∑ i ∈ s, a i) ^ θ) ^ (1 / θ) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ_pos.ne', ENNReal.rpow_one]
          _ ≤ (⨆ t : Finset ι, (∑ i ∈ t, a i) ^ θ) ^ (1 / θ) :=
              ENNReal.rpow_le_rpow (le_iSup (fun t : Finset ι ↦ (∑ i ∈ t, a i) ^ θ) s)
                (by positivity)
      calc (⨆ s : Finset ι, ∑ i ∈ s, a i) ^ θ
        _ ≤ ((⨆ s : Finset ι, (∑ i ∈ s, a i) ^ θ) ^ (1 / θ)) ^ θ :=
            ENNReal.rpow_le_rpow h1 hθ_pos.le
        _ = ⨆ s : Finset ι, (∑ i ∈ s, a i) ^ θ := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hθ_pos.ne', ENNReal.rpow_one]
    · exact iSup_le fun s ↦ ENNReal.rpow_le_rpow (le_iSup (fun t : Finset ι ↦ ∑ i ∈ t, a i) s)
        hθ_pos.le
  rw [hiSup]
  refine iSup_le fun s ↦ ?_
  refine le_trans ?_ (le_iSup (fun t : Finset ι ↦ ∑ i ∈ t, a i ^ θ) s)
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hθ_pos]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hθ_pos.le hθ1).trans (add_le_add_right ih _)

/-- Covering a ball $B(1, R)$ ($R \le 2^{k+j}$) by the shifted dyadic annuli $E_{k + j - m}$
($m \in \mathbb{N}$), decomposing $\|f\|_{L^{q_1}(B(1, R); w)}$ into annulus pieces ($q_1 \ge 1$).
-/
theorem weightedLpENNReal_ball_le_tsum_annulus {n : ℕ} {q₁ : ℝ} (hq₁ : 1 ≤ q₁)
    {w : HeisenbergGroupN n → ℝ≥0∞} {f : HeisenbergGroupN n → ℝ}
    {R : ℝ} {k j : ℤ} (hR_le : R ≤ (2 : ℝ) ^ (k + j)) :
    weightedLpENNReal q₁ w (Metric.ball (1 : HeisenbergGroupN n) R) f ≤
      ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hcov : Metric.ball (1 : HeisenbergGroupN n) R ⊆
      ({(1 : HeisenbergGroupN n)} : Set (HeisenbergGroupN n)) ∪
        ⋃ m : ℕ, dyadicAnnulus n (k + j - (m : ℤ)) := by
    intro x hx
    by_cases hx1 : x = 1
    · exact Or.inl (Set.mem_singleton_of_eq hx1)
    · right
      rw [Set.mem_iUnion]
      have hkx_pos : 0 < koranyiNorm x := by
        rw [← HeisenbergGroupN.dist_one_right]
        exact dist_pos.mpr hx1
      have hkx_lt : koranyiNorm x < (2 : ℝ) ^ (k + j) := by
        rw [← HeisenbergGroupN.dist_one_right] at hkx_pos ⊢
        exact lt_of_lt_of_le (Metric.mem_ball.mp hx) hR_le
      let d : ℤ := Int.floor (Real.logb 2 (koranyiNorm x))
      have hlog : (2 : ℝ) ^ Real.logb 2 (koranyiNorm x) = koranyiNorm x :=
        Real.rpow_logb (by norm_num) (by norm_num) hkx_pos
      have hd_le : (2 : ℝ) ^ d ≤ koranyiNorm x := by
        rw [← hlog, ← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
      have hd_lt : koranyiNorm x < (2 : ℝ) ^ (d + 1) := by
        rw [← hlog, ← Real.rpow_intCast, Int.cast_add, Int.cast_one]
        exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one _)
      have hd_lt_kj : d < k + j := by
        by_contra hge
        push Not at hge
        have hpow : (2 : ℝ) ^ (k + j) ≤ (2 : ℝ) ^ d := zpow_le_zpow_right₀ one_le_two hge
        linarith
      refine ⟨(k + j - (d + 1)).toNat, ?_⟩
      have hm_eq : k + j - ((k + j - (d + 1)).toNat : ℤ) = d + 1 := by
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      rw [mem_dyadicAnnulus_iff, hm_eq, add_sub_cancel_right]
      exact ⟨hd_le, hd_lt⟩
  have hset_le : ∫⁻ x in Metric.ball (1 : HeisenbergGroupN n) R, ENNReal.ofReal |f x| ^ q₁ * w x ≤
      ∑' m : ℕ, ∫⁻ x in dyadicAnnulus n (k + j - (m : ℤ)), ENNReal.ofReal |f x| ^ q₁ * w x := by
    calc ∫⁻ x in Metric.ball (1 : HeisenbergGroupN n) R, ENNReal.ofReal |f x| ^ q₁ * w x
      _ ≤ ∫⁻ x in ({(1 : HeisenbergGroupN n)} : Set (HeisenbergGroupN n)) ∪
            ⋃ m : ℕ, dyadicAnnulus n (k + j - (m : ℤ)),
            ENNReal.ofReal |f x| ^ q₁ * w x := lintegral_mono_set hcov
      _ ≤ (∫⁻ x in ({(1 : HeisenbergGroupN n)} : Set (HeisenbergGroupN n)),
            ENNReal.ofReal |f x| ^ q₁ * w x) +
          ∫⁻ x in ⋃ m : ℕ, dyadicAnnulus n (k + j - (m : ℤ)),
            ENNReal.ofReal |f x| ^ q₁ * w x := lintegral_union_le _ _ _
      _ = ∫⁻ x in ⋃ m : ℕ, dyadicAnnulus n (k + j - (m : ℤ)),
            ENNReal.ofReal |f x| ^ q₁ * w x := by
          rw [setLIntegral_measure_zero _ _ (volume_singleton_eq_zero 1), zero_add]
      _ ≤ ∑' m : ℕ, ∫⁻ x in dyadicAnnulus n (k + j - (m : ℤ)),
            ENNReal.ofReal |f x| ^ q₁ * w x := lintegral_iUnion_le _ _
  rw [weightedLpENNReal_def]
  calc (∫⁻ x in Metric.ball (1 : HeisenbergGroupN n) R, ENNReal.ofReal |f x| ^ q₁ * w x) ^ (1 / q₁)
    _ ≤ (∑' m : ℕ, ∫⁻ x in dyadicAnnulus n (k + j - (m : ℤ)),
          ENNReal.ofReal |f x| ^ q₁ * w x) ^ (1 / q₁) :=
        ENNReal.rpow_le_rpow hset_le (by positivity)
    _ ≤ ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f :=
        ennreal_tsum_rpow_le (by positivity) (div_le_one_of_le₀ hq₁ (by positivity)) _

end DyadicDecomposition

/-! ### 2. Inner $L^{q_2}(E_k; w)$ Commutator Estimate (`main.tex:308`–`478`) -/

section InnerCommutatorEstimate

private lemma lintegral_rpow_add3_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : ℝ} (hs : 1 ≤ s) {a b c : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, (a x + b x + c x) ^ s ∂μ) ^ (1 / s) ≤
      ENNReal.ofReal 3 *
        ((∫⁻ x, a x ^ s ∂μ) ^ (1 / s) + (∫⁻ x, b x ^ s ∂μ) ^ (1 / s) +
          (∫⁻ x, c x ^ s ∂μ) ^ (1 / s)) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hs1 : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by positivity)
  have hpt : ∀ x, (a x + b x + c x) ^ s ≤
      ENNReal.ofReal 3 ^ s * (a x ^ s + b x ^ s + c x ^ s) := by
    intro x
    let m : ℝ≥0∞ := max (max (a x) (b x)) (c x)
    have ha_m : a x ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb_m : b x ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hc_m : c x ≤ m := le_max_right _ _
    have hsum : a x + b x + c x ≤ ENNReal.ofReal 3 * m := by
      have h3 : ENNReal.ofReal 3 = (1 : ℝ≥0∞) + 1 + 1 := by norm_num
      rw [h3, add_mul, add_mul, one_mul]
      exact add_le_add (add_le_add ha_m hb_m) hc_m
    have hm_pow : m ^ s ≤ a x ^ s + b x ^ s + c x ^ s := by
      have hmono : Monotone (fun t : ℝ≥0∞ ↦ t ^ s) := fun _ _ h ↦ ENNReal.rpow_le_rpow h hs_pos.le
      dsimp [m]
      rw [hmono.map_max, hmono.map_max]
      exact max_le
        (max_le (le_add_right (le_add_right le_rfl)) (le_add_right (le_add_left le_rfl)))
        (le_add_left le_rfl)
    calc (a x + b x + c x) ^ s
      _ ≤ (ENNReal.ofReal 3 * m) ^ s := ENNReal.rpow_le_rpow hsum hs_pos.le
      _ = ENNReal.ofReal 3 ^ s * m ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le
      _ ≤ ENNReal.ofReal 3 ^ s * (a x ^ s + b x ^ s + c x ^ s) := mul_le_mul_right hm_pow _
  calc (∫⁻ x, (a x + b x + c x) ^ s ∂μ) ^ (1 / s)
    _ ≤ (∫⁻ x, ENNReal.ofReal 3 ^ s * (a x ^ s + b x ^ s + c x ^ s) ∂μ) ^ (1 / s) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = (ENNReal.ofReal 3 ^ s *
          ((∫⁻ x, a x ^ s ∂μ) + (∫⁻ x, b x ^ s ∂μ) + (∫⁻ x, c x ^ s ∂μ))) ^ (1 / s) := by
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hs_pos.le ENNReal.ofReal_ne_top)]
        congr 2
        have hadd1 : (∫⁻ x, a x ^ s + b x ^ s + c x ^ s ∂μ) =
            (∫⁻ x, a x ^ s + b x ^ s ∂μ) + ∫⁻ x, c x ^ s ∂μ :=
          lintegral_add_left' ((ha.pow_const s).add (hb.pow_const s)) _
        rw [hadd1, lintegral_add_left' (ha.pow_const s) _]
    _ = ENNReal.ofReal 3 *
          ((∫⁻ x, a x ^ s ∂μ) + (∫⁻ x, b x ^ s ∂μ) + (∫⁻ x, c x ^ s ∂μ)) ^ (1 / s) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal 3 *
          ((∫⁻ x, a x ^ s ∂μ) ^ (1 / s) + (∫⁻ x, b x ^ s ∂μ) ^ (1 / s) +
            (∫⁻ x, c x ^ s ∂μ) ^ (1 / s)) := by
        have hsub : ((∫⁻ x, a x ^ s ∂μ) + (∫⁻ x, b x ^ s ∂μ) + (∫⁻ x, c x ^ s ∂μ)) ^ (1 / s) ≤
            (∫⁻ x, a x ^ s ∂μ) ^ (1 / s) + (∫⁻ x, b x ^ s ∂μ) ^ (1 / s) +
              (∫⁻ x, c x ^ s ∂μ) ^ (1 / s) := by
          calc ((∫⁻ x, a x ^ s ∂μ) + (∫⁻ x, b x ^ s ∂μ) + (∫⁻ x, c x ^ s ∂μ)) ^ (1 / s)
            _ ≤ ((∫⁻ x, a x ^ s ∂μ) + (∫⁻ x, b x ^ s ∂μ)) ^ (1 / s) +
                  (∫⁻ x, c x ^ s ∂μ) ^ (1 / s) :=
                ENNReal.rpow_add_le_add_rpow _ _ (by positivity) hs1
            _ ≤ (∫⁻ x, a x ^ s ∂μ) ^ (1 / s) + (∫⁻ x, b x ^ s ∂μ) ^ (1 / s) +
                  (∫⁻ x, c x ^ s ∂μ) ^ (1 / s) :=
                add_le_add_left (ENNReal.rpow_add_le_add_rpow _ _ (by positivity) hs1) _
        exact mul_le_mul_right hsub _

private lemma reverseHolder_annulus_le {n : ℕ} {q₂ r s : ℝ} (hq₂ : 1 ≤ q₂) (hr : 1 < r)
    (hs_eq : s = q₂ * (r / (r - 1)))
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    {C_RH : ℝ≥0} (hw_RH : IsReverseHolderWith volume r C_RH w)
    (k : ℤ) {g : HeisenbergGroupN n → ℝ} (hg : Measurable g) :
    weightedLpENNReal q₂ w (dyadicAnnulus n k) g ≤
      ENNReal.ofReal ((max 1 (C_RH : ℝ)) ^ (1 / q₂)) *
        volume (dyadicBall n k) ^ (-(1 / s)) *
        weightedSetMeasure w (dyadicBall n k) ^ (1 / q₂) *
        (∫⁻ x in dyadicBall n k, ENNReal.ofReal |g x| ^ s) ^ (1 / s) := by
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hsq₂_gt : 1 < s / q₂ := by
    rw [hs_eq, mul_div_cancel_left₀ _ hq₂_pos.ne', one_lt_div hr1]
    linarith
  have hs_pos : 0 < s := by
    have := one_lt_div hq₂_pos |>.mp hsq₂_gt
    linarith
  have hconj : (s / q₂).HolderConjugate r := by
    rw [Real.holderConjugate_iff]
    refine ⟨hsq₂_gt, ?_⟩
    rw [hs_eq]
    field_simp [hq₂_pos.ne', hr_pos.ne', hr1.ne']
    ring
  let B := dyadicBall n k
  have hB_pos : 0 < volume B := volume_ball_pos 1 (by positivity)
  have hB_top : volume B ≠ ⊤ := (volume_ball_lt_top 1 _).ne
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) hconj
    ((Measurable.ennreal_ofReal hg.norm).pow_const q₂).aemeasurable
    hw_meas.restrict
  have hpow_g : ∀ x, (ENNReal.ofReal |g x| ^ q₂) ^ (s / q₂) = ENNReal.ofReal |g x| ^ s := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq₂_pos.ne']
  have hrh_ball : (∫⁻ x in B, w x ^ r) ^ (1 / r) ≤
      ENNReal.ofReal (max 1 (C_RH : ℝ)) * volume B ^ (1 / r - 1) * weightedSetMeasure w B := by
    have h1 := hw_RH 1 (r := (2 : ℝ) ^ k) (by positivity)
    change (⨍⁻ y in B, w y ^ r) ^ (1 / r) ≤ (C_RH : ℝ≥0∞) * ⨍⁻ y in B, w y at h1
    rw [setLAverage_eq, setLAverage_eq,
      ENNReal.div_rpow_of_nonneg _ _ (by positivity),
      ENNReal.div_le_iff (ENNReal.rpow_pos hB_pos hB_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB_top)] at h1
    rw [← weightedSetMeasure_def] at h1
    calc (∫⁻ x in B, w x ^ r) ^ (1 / r)
      _ ≤ ((C_RH : ℝ≥0∞) * (weightedSetMeasure w B / volume B)) * volume B ^ (1 / r) := h1
      _ = (C_RH : ℝ≥0∞) * (volume B ^ (1 / r) * (volume B)⁻¹) * weightedSetMeasure w B := by
          rw [ENNReal.div_eq_inv_mul]
          ring
      _ = (C_RH : ℝ≥0∞) * volume B ^ (1 / r - 1) * weightedSetMeasure w B := by
          rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hB_pos.ne' hB_top, ← sub_eq_add_neg]
      _ ≤ ENNReal.ofReal (max 1 (C_RH : ℝ)) * volume B ^ (1 / r - 1) * weightedSetMeasure w B := by
          have hC_le : (C_RH : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 (C_RH : ℝ)) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (le_max_right 1 (C_RH : ℝ))
          exact mul_le_mul_left (mul_le_mul_left hC_le (volume B ^ (1 / r - 1)))
            (weightedSetMeasure w B)
  have hC_nn : 0 ≤ max 1 (C_RH : ℝ) := le_trans zero_le_one (le_max_left _ _)
  calc weightedLpENNReal q₂ w (dyadicAnnulus n k) g
    _ ≤ weightedLpENNReal q₂ w B g := by
        rw [weightedLpENNReal_def, weightedLpENNReal_def]
        exact ENNReal.rpow_le_rpow (lintegral_mono_set (dyadicAnnulus_subset_dyadicBall n k))
          (by positivity)
    _ ≤ ((∫⁻ x in B, (ENNReal.ofReal |g x| ^ q₂) ^ (s / q₂)) ^ (1 / (s / q₂)) *
          (∫⁻ x in B, w x ^ r) ^ (1 / r)) ^ (1 / q₂) :=
        ENNReal.rpow_le_rpow hhold (by positivity)
    _ ≤ ((∫⁻ x in B, ENNReal.ofReal |g x| ^ s) ^ (1 / (s / q₂)) *
          (ENNReal.ofReal (max 1 (C_RH : ℝ)) * volume B ^ (1 / r - 1) *
            weightedSetMeasure w B)) ^ (1 / q₂) := by
        simp_rw [hpow_g]
        exact ENNReal.rpow_le_rpow (mul_le_mul_right hrh_ball _) (by positivity)
    _ = ENNReal.ofReal ((max 1 (C_RH : ℝ)) ^ (1 / q₂)) *
          volume B ^ (-(1 / s)) *
          weightedSetMeasure w B ^ (1 / q₂) *
          (∫⁻ x in B, ENNReal.ofReal |g x| ^ s) ^ (1 / s) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ENNReal.ofReal_rpow_of_nonneg hC_nn (by positivity)]
        have hexp1 : (1 / (s / q₂)) * (1 / q₂) = 1 / s := by
          field_simp [hq₂_pos.ne', hs_pos.ne']
        have hexp2 : (1 / r - 1) * (1 / q₂) = -(1 / s) := by
          rw [hs_eq]
          field_simp [hq₂_pos.ne', hr_pos.ne', hr1.ne']
          ring
        rw [hexp1, hexp2]
        ring

/-- For any $A_1(\mathbb{H}^n)$ weight $w$, unweighted ball $L^p$ norms are bounded by
weighted ball $L^p(w)$ norms up to $|B|^{1/p} w(B)^{-1/p}$. -/
theorem a1_ball_unweighted_Lp_le {n : ℕ} {w : HeisenbergGroupN n → ℝ≥0∞}
    (hw : IsMuckenhouptOne volume w) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {p : ℝ}, 0 < p → ∀ (x₀ : HeisenbergGroupN n) {R : ℝ}, 0 < R →
      ∀ (g : HeisenbergGroupN n → ℝ),
        (∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal |g x| ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (K ^ (1 / p)) * volume (Metric.ball x₀ R) ^ (1 / p) *
            ((weightedSetMeasure w (Metric.ball x₀ R))⁻¹ *
              ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal |g x| ^ p * w x) ^ (1 / p) := by
  obtain ⟨C_A1, hA1⟩ := hw.2.2
  let K : ℝ := max 1 (C_A1 : ℝ)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  refine ⟨K, hK1, ?_⟩
  intro p hp x₀ R hR g
  let B := Metric.ball x₀ R
  have hB_pos : 0 < volume B := volume_ball_pos x₀ hR
  have hB_top : volume B ≠ ⊤ := (volume_ball_lt_top x₀ R).ne
  have hwB_pos : 0 < weightedSetMeasure w B :=
    IsMuckenhouptOne.weightedSetMeasure_ball_pos hw x₀ hR
  have hwB_top : weightedSetMeasure w B < ⊤ :=
    IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw x₀ hR
  have hae : ∀ᵐ x ∂(volume.restrict B),
      ENNReal.ofReal |g x| ^ p ≤
        (ENNReal.ofReal K * volume B * (weightedSetMeasure w B)⁻¹) *
          (ENNReal.ofReal |g x| ^ p * w x) := by
    filter_upwards [ae_restrict_of_ae hA1, ae_restrict_mem measurableSet_ball] with x hx hxB
    have havg : (⨍⁻ z in B, w z) ≤ (C_A1 : ℝ≥0∞) * w x := by
      refine le_trans ?_ hx
      rw [TauCeti.uncenteredMaximalFunction_def]
      exact le_iSup₂_of_le x₀ R (le_iSup (fun _ : x ∈ B ↦ _) hxB)
    rw [setLAverage_eq, ENNReal.div_le_iff hB_pos.ne' hB_top] at havg
    have h1 : 1 ≤ ENNReal.ofReal K * volume B * (weightedSetMeasure w B)⁻¹ * w x := by
      rw [← ENNReal.mul_le_mul_iff_right hwB_pos.ne' hwB_top.ne]
      calc weightedSetMeasure w B * 1
        _ = weightedSetMeasure w B := mul_one _
        _ ≤ (C_A1 : ℝ≥0∞) * w x * volume B := havg
        _ ≤ ENNReal.ofReal K * volume B * w x := by
            rw [mul_right_comm, ← ENNReal.ofReal_coe_nnreal]
            gcongr
            exact le_max_right 1 (C_A1 : ℝ)
        _ = weightedSetMeasure w B *
              (ENNReal.ofReal K * volume B * (weightedSetMeasure w B)⁻¹ * w x) := by
            have hinv : (weightedSetMeasure w B)⁻¹ * weightedSetMeasure w B = 1 :=
              ENNReal.inv_mul_cancel hwB_pos.ne' hwB_top.ne
            calc ENNReal.ofReal K * volume B * w x
              _ = 1 * (ENNReal.ofReal K * volume B * w x) := by ring
              _ = ((weightedSetMeasure w B)⁻¹ * weightedSetMeasure w B) *
                    (ENNReal.ofReal K * volume B * w x) := by rw [hinv]
              _ = _ := by ring
    calc ENNReal.ofReal |g x| ^ p
      _ = ENNReal.ofReal |g x| ^ p * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal |g x| ^ p *
            (ENNReal.ofReal K * volume B * (weightedSetMeasure w B)⁻¹ * w x) :=
          mul_le_mul_right h1 _
      _ = (ENNReal.ofReal K * volume B * (weightedSetMeasure w B)⁻¹) *
            (ENNReal.ofReal |g x| ^ p * w x) := by ring
  have hconst_top : ENNReal.ofReal K * volume B * (weightedSetMeasure w B)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_top)
      (ENNReal.inv_ne_top.mpr hwB_pos.ne')
  calc (∫⁻ x in B, ENNReal.ofReal |g x| ^ p) ^ (1 / p)
    _ ≤ (∫⁻ x in B, (ENNReal.ofReal K * volume B * (weightedSetMeasure w B)⁻¹) *
          (ENNReal.ofReal |g x| ^ p * w x)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono_ae hae) (by positivity)
    _ = ((ENNReal.ofReal K * volume B) *
          ((weightedSetMeasure w B)⁻¹ *
            ∫⁻ x in B, ENNReal.ofReal |g x| ^ p * w x)) ^ (1 / p) := by
        rw [lintegral_const_mul' _ _ hconst_top, mul_assoc]
    _ = ENNReal.ofReal (K ^ (1 / p)) * volume B ^ (1 / p) *
          ((weightedSetMeasure w B)⁻¹ *
            ∫⁻ x in B, ENNReal.ofReal |g x| ^ p * w x) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hK_pos.le (by positivity)]

/-- Auxiliary kernel factor $\tilde{\Psi}(y)$ appearing in the proof of Theorem 3.1
(`main.tex:471`–`473`). -/
def tildePsiT1 {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ : ℝ) (y : HeisenbergGroupN n) : ℝ :=
  if Φ y = 0 then 0 else
    let Q := homDim n
    let nA := matrixKoranyiNorm (A y)
    let detInv := |(A y)⁻¹.det|
    let logFactor := if nA < 1 then Real.log (2 / nA) else Real.log (2 * nA)
    (|Φ y| / koranyiNorm y ^ Q) * detInv ^ (1 / q₁) *
      (1 + detInv ^ (1 / q) * nA ^ (Q / q)) * nA ^ (Q / q₁) * logFactor

/-- Definitional unfolding of `tildePsiT1`. -/
theorem tildePsiT1_def {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ : ℝ) (y : HeisenbergGroupN n) :
    tildePsiT1 Φ A q q₁ y = if Φ y = 0 then 0 else
      let Q := homDim n
      let nA := matrixKoranyiNorm (A y)
      let detInv := |(A y)⁻¹.det|
      let logFactor := if nA < 1 then Real.log (2 / nA) else Real.log (2 * nA)
      (|Φ y| / koranyiNorm y ^ Q) * detInv ^ (1 / q₁) *
        (1 + detInv ^ (1 / q) * nA ^ (Q / q)) * nA ^ (Q / q₁) * logFactor := rfl

/-- Measurability of `tildePsiT1`. -/
theorem measurable_tildePsiT1 {n : ℕ} {Φ : HeisenbergGroupN n → ℝ} (hΦ : Measurable Φ)
    {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hA : ∀ i j, Measurable (fun y ↦ A y i j)) (q q₁ : ℝ) :
    Measurable (tildePsiT1 Φ A q q₁) := by
  have hnorm_meas : Measurable (fun y : HeisenbergGroupN n ↦ koranyiNorm y) :=
    (continuous_koranyiNorm' n).measurable
  have hnA_meas : Measurable (fun y : HeisenbergGroupN n ↦ matrixKoranyiNorm (A y)) :=
    measurable_matrixKoranyiNorm_comp hA
  have hdet_meas : Measurable (fun y : HeisenbergGroupN n ↦ |(A y)⁻¹.det|) :=
    measurable_abs_det_inv_comp hA
  have hlog_meas : Measurable (fun y : HeisenbergGroupN n ↦
      if matrixKoranyiNorm (A y) < 1 then Real.log (2 / matrixKoranyiNorm (A y))
      else Real.log (2 * matrixKoranyiNorm (A y))) := by
    refine Measurable.ite (measurableSet_lt hnA_meas measurable_const) ?_ ?_
    · exact Real.measurable_log.comp (measurable_const.div hnA_meas)
    · exact Real.measurable_log.comp (measurable_const.mul hnA_meas)
  unfold tildePsiT1
  refine Measurable.ite (measurableSet_eq_fun hΦ measurable_const) measurable_const ?_
  exact (((((hΦ.norm.div (hnorm_meas.pow_const _)).mul (hdet_meas.pow_const _)).mul
    (measurable_const.add ((hdet_meas.pow_const _).mul (hnA_meas.pow_const _)))).mul
    (hnA_meas.pow_const _)).mul hlog_meas)
/-- Inner $L^{q_2}(E_k; w)$ commutator estimate (Section 3, `main.tex:308`–`478`). -/
theorem inner_commutator_bound {n : ℕ} {q q₁ q₂ r s : ℝ}
    (hq : 1 < q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₂s : q₂ < s)
    (hs : 1 / s = 1 / q₁ + 1 / q) (hr : 1 < r) (hs_eq : s = q₂ * (r / (r - 1)))
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptOne volume w)
    {C_RH : ℝ≥0} (hw_RH : IsReverseHolderWith volume r C_RH w) :
    ∃ C_in : ℝ, 0 < C_in ∧
      ∀ {Φ : HeisenbergGroupN n → ℝ}
        {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
        {b f : HeisenbergGroupN n → ℝ}
        (_ : Measurable Φ) (_ : ∀ i j, Measurable (fun y ↦ A y i j))
        (_ : ∀ y, Φ y ≠ 0 → (A y).det ≠ 0)
        (_ : ∀ y, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y))
        (_ : Measurable b)
        (_ : ∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R))
        (_ : Measurable f) (k : ℤ),
        weightedLpENNReal q₂ w (dyadicAnnulus n k) (matrixHausdorffCommutator Φ A b f) ≤
          ENNReal.ofReal C_in * weightedCBMOENNReal q w b *
            ∫⁻ y : HeisenbergGroupN n,
              ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) *
                (weightedSetMeasure w (dyadicBall n k) ^ (1 / q₂) /
                  weightedSetMeasure w
                    (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) ^ (1 / q₁)) *
                weightedLpENNReal q₁ w
                  (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) f := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  have hs_gt : 1 < s := lt_of_le_of_lt hq₂ hq₂s
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  have hQ : 0 < homDim n := homDim_pos n
  have hconj : (q / s).HolderConjugate (q₁ / s) := by
    have hs' : q * q₁ = s * (q₁ + q) := by
      field_simp [hs_pos.ne', hq_pos.ne', hq₁_pos.ne'] at hs
      linarith
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hs_pos).mpr (by nlinarith), ?_⟩
    field_simp [hs_pos.ne', hq_pos.ne', hq₁_pos.ne']
    linarith
  obtain ⟨K_A1, hK_A1_ge, hA1_lp⟩ := a1_ball_unweighted_Lp_le hw
  have hK_A1_pos : 0 < K_A1 := zero_lt_one.trans_le hK_A1_ge
  let C_RH' : ℝ := max 1 (C_RH : ℝ)
  have hC_RH' : 0 < C_RH' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C_cbmo1, hC_cbmo1, hcbmo_lt⟩ :=
    cbmo_ballAverage_sub_of_lt_one hq (hw.isMuckenhouptWeight hq)
  obtain ⟨C_cbmo2, hC_cbmo2, hcbmo_ge⟩ :=
    cbmo_ballAverage_sub_of_ge_one hq (hw.isMuckenhouptWeight hq)
  let C_cbmo : ℝ := max C_cbmo1 C_cbmo2
  have hC_cbmo : 0 < C_cbmo := lt_of_lt_of_le hC_cbmo1 (le_max_left _ _)
  let C_in : ℝ :=
    C_RH' ^ (1 / q₂) * 3 * (Real.log 2)⁻¹ *
      (K_A1 ^ (1 / q + 1 / q₁) + K_A1 ^ (1 / s) + C_cbmo * K_A1 ^ (1 / q₁))
  have hC_in : 0 < C_in := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp [C_in]
    positivity
  refine ⟨C_in, hC_in, ?_⟩
  intro Φ A b f hΦ hA hA_det hA_fin hb hb_loc hf k
  let E_k := dyadicAnnulus n k
  let B_k := dyadicBall n k
  have hBk_pos : 0 < volume B_k := volume_ball_pos 1 (by positivity)
  have hBk_top : volume B_k ≠ ⊤ := (volume_ball_lt_top 1 _).ne
  have hwBk_pos : 0 < weightedSetMeasure w B_k :=
    IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity)
  have hwBk_top : weightedSetMeasure w B_k < ⊤ :=
    IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)
  let μ_k : Measure (HeisenbergGroupN n) := (volume.withDensity w).restrict E_k
  have hfin_μk : IsFiniteMeasure μ_k := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, withDensity_apply _ (measurableSet_dyadicAnnulus n k)]
    calc ∫⁻ x in E_k, w x ≤ ∫⁻ x in B_k, w x :=
          lintegral_mono_set (dyadicAnnulus_subset_dyadicBall n k)
      _ = weightedSetMeasure w B_k := rfl
      _ < ⊤ := hwBk_top
  let K_ker : HeisenbergGroupN n → HeisenbergGroupN n → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal |(Φ y / koranyiNorm y ^ homDim n) *
      (b x - b (matrixAct (A y) x)) * f (matrixAct (A y) x)|
  have hK_meas : Measurable (fun p : HeisenbergGroupN n × HeisenbergGroupN n ↦ K_ker p.1 p.2) := by
    have hact_meas : Measurable (fun p : HeisenbergGroupN n × HeisenbergGroupN n ↦
        matrixAct (A p.2) p.1) := by
      simp_rw [matrixAct_def]
      refine HeisenbergGroupN.coords.symm.measurable.comp ?_
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ?_
      · exact (hA i j).comp measurable_snd
      · exact ((continuous_apply j).comp HeisenbergGroupN.coords.continuous).measurable.comp
          measurable_fst
    have hnorm_y : Measurable (fun p : HeisenbergGroupN n × HeisenbergGroupN n ↦ koranyiNorm p.2) :=
      (continuous_koranyiNorm' n).measurable.comp measurable_snd
    refine Measurable.ennreal_ofReal ?_
    have hm : Measurable (fun p : HeisenbergGroupN n × HeisenbergGroupN n ↦
        |(Φ p.2 / koranyiNorm p.2 ^ homDim n) *
          (b p.1 - b (matrixAct (A p.2) p.1)) * f (matrixAct (A p.2) p.1)|) := by
      have hm0 := ((((hΦ.comp measurable_snd).div (hnorm_y.pow_const (homDim n))).mul
        ((hb.comp measurable_fst).sub (hb.comp hact_meas))).mul (hf.comp hact_meas)).norm
      simpa only [Real.norm_eq_abs, Function.comp_apply, Pi.mul_apply, Pi.sub_apply,
        Pi.div_apply] using hm0
    exact hm
  have hmink : weightedLpENNReal q₂ w E_k (matrixHausdorffCommutator Φ A b f) ≤
      ∫⁻ y : HeisenbergGroupN n,
        weightedLpENNReal q₂ w E_k (fun x ↦
          (Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct (A y) x)) *
            f (matrixAct (A y) x)) := by
    rw [weightedLpENNReal_def]
    have hpt_int : ∀ x, ENNReal.ofReal |matrixHausdorffCommutator Φ A b f x| ^ q₂ * w x ≤
        (∫⁻ y, K_ker x y) ^ q₂ * w x := by
      intro x
      refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hq₂_pos.le) _
      rw [matrixHausdorffCommutator_def, ← Real.eNorm_eq_ofReal_abs]
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
        (lintegral_congr fun y ↦ Real.eNorm_eq_ofReal_abs _)
    have hw_fin_Ek : ∀ᵐ x ∂volume.restrict E_k, hw.1.mk w x < ∞ :=
      ae_mono (Measure.restrict_mono (dyadicAnnulus_subset_dyadicBall n k) le_rfl)
        (ae_lt_top' hw.1.measurable_mk.aemeasurable.restrict (by
          rw [← lintegral_congr_ae hw.1.ae_eq_mk.restrict]
          simpa [weightedSetMeasure_def] using hwBk_top.ne))
    have hrew_μk : ∀ (g : HeisenbergGroupN n → ℝ≥0∞),
        ∫⁻ x, g x ∂μ_k = ∫⁻ x in E_k, g x * w x := fun g ↦ by
      dsimp [μ_k]
      rw [restrict_withDensity (measurableSet_dyadicAnnulus n k),
        withDensity_congr_ae hw.1.ae_eq_mk.restrict,
        lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw.1.measurable_mk hw_fin_Ek]
      refine lintegral_congr_ae (hw.1.ae_eq_mk.restrict.mono fun x hx ↦ ?_)
      simp [Pi.mul_apply, hx, mul_comm]
    have : SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
      ⟨⟨⟨fun m : ℕ ↦ Metric.ball (1 : HeisenbergGroupN n) ((m : ℝ) + 1), fun _ ↦ trivial,
        fun _ ↦ volume_ball_lt_top 1 _, Set.iUnion_eq_univ_iff.mpr fun x ↦
          ⟨Nat.floor (koranyiNorm x), by simp [Nat.lt_floor_add_one]⟩⟩⟩⟩
    calc (∫⁻ x in E_k, ENNReal.ofReal |matrixHausdorffCommutator Φ A b f x| ^ q₂ * w x) ^ (1 / q₂)
      _ ≤ (∫⁻ x in E_k, (∫⁻ y, K_ker x y) ^ q₂ * w x) ^ (1 / q₂) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpt_int) (by positivity)
      _ = (∫⁻ x, (∫⁻ y, K_ker x y) ^ q₂ ∂μ_k) ^ (1 / q₂) := by rw [hrew_μk]
      _ ≤ ∫⁻ y, (∫⁻ x, K_ker x y ^ q₂ ∂μ_k) ^ (1 / q₂) := lintegral_lintegral_rpow_le hq₂ hK_meas
      _ = _ := by
          congr 1
          ext y
          rw [weightedLpENNReal_def, hrew_μk]
  have hpt_y : ∀ y : HeisenbergGroupN n,
      weightedLpENNReal q₂ w E_k (fun x ↦ (Φ y / koranyiNorm y ^ homDim n) *
        (b x - b (matrixAct (A y) x)) * f (matrixAct (A y) x)) ≤
      ENNReal.ofReal C_in * weightedCBMOENNReal q w b *
        (ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) *
          (weightedSetMeasure w (dyadicBall n k) ^ (1 / q₂) /
            weightedSetMeasure w
              (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) ^ (1 / q₁)) *
          weightedLpENNReal q₁ w
            (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) f) := by
    intro y
    by_cases hΦy : Φ y = 0
    · rw [weightedLpENNReal_def, hΦy]
      simp [hq₂_pos]
    · have hM_det : (A y).det ≠ 0 := hA_det y hΦy
      have hM_fin : HasFiniteMatrixKoranyiNorm (A y) := hA_fin y hΦy
      have hMinv_det : (A y)⁻¹.det ≠ 0 := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
        exact inv_ne_zero hM_det
      have hnA_pos : 0 < matrixKoranyiNorm (A y) :=
        matrixKoranyiNorm_pos_of_det_ne_zero hM_det hM_fin
      have hdet_pos : 0 < |(A y)⁻¹.det| := abs_pos.mpr hMinv_det
      let M := A y
      let lam : ℝ := matrixKoranyiNorm M
      let R_k : ℝ := (2 : ℝ) ^ k
      have hRk_pos : 0 < R_k := zpow_pos (by norm_num) k
      let lamBk := Metric.ball (1 : HeisenbergGroupN n) (lam * R_k)
      have hlamRk_pos : 0 < lam * R_k := mul_pos hnA_pos hRk_pos
      have hwlamBk_pos : 0 < weightedSetMeasure w lamBk :=
        IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 hlamRk_pos
      have hwlamBk_top : weightedSetMeasure w lamBk < ⊤ :=
        IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 hlamRk_pos
      have hvol_lamBk : volume lamBk = ENNReal.ofReal (lam ^ homDim n) * volume B_k := by
        dsimp [lamBk, B_k]
        rw [dyadicBall_def]
        rw [volume_ball_eq_rpow 1 hlamRk_pos, volume_ball_eq_rpow 1 hRk_pos,
          Real.mul_rpow hnA_pos.le hRk_pos.le, ENNReal.ofReal_mul (by positivity)]
        ring
      have hmap_Bk : ∀ (h : HeisenbergGroupN n → ℝ) (p : ℝ), 0 < p →
          ∫⁻ x in B_k, ENNReal.ofReal |h (matrixAct M x)| ^ p ≤
            ENNReal.ofReal |M⁻¹.det| * ∫⁻ z in lamBk, ENNReal.ofReal |h z| ^ p := by
        intro h p hp_pos
        rw [← lintegral_indicator (measurableSet_dyadicBall n k),
          ← lintegral_indicator measurableSet_ball, ← lintegral_comp_matrixAct hM_det]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ B_k
        · have hMx : matrixAct M x ∈ lamBk := by
            rw [mem_dyadicBall_iff] at hx
            dsimp [lamBk]
            rw [Metric.mem_ball, HeisenbergGroupN.dist_one_right]
            exact (koranyiNorm_matrixAct_le hM_fin x).trans_lt (mul_lt_mul_of_pos_left hx hnA_pos)
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hMx]
        · rw [Set.indicator_of_notMem hx]
          exact bot_le
      let cy : ℝ := |Φ y / koranyiNorm y ^ homDim n|
      have hcy_eq : cy = |Φ y| / koranyiNorm y ^ homDim n := by
        dsimp [cy]
        rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (koranyiNorm_nonneg y) _)]
      let g₁ : HeisenbergGroupN n → ℝ := fun x ↦ (b x - ballAverage b R_k) * f (matrixAct M x)
      let g₂ : HeisenbergGroupN n → ℝ := fun x ↦
        (b (matrixAct M x) - ballAverage b (lam * R_k)) * f (matrixAct M x)
      let g₃ : HeisenbergGroupN n → ℝ := fun x ↦
        (ballAverage b R_k - ballAverage b (lam * R_k)) * f (matrixAct M x)
      have hg₁_meas : Measurable g₁ :=
        (hb.sub measurable_const).mul (hf.comp (continuous_matrixAct M).measurable)
      have hg₂_meas : Measurable g₂ :=
        ((hb.comp (continuous_matrixAct M).measurable).sub measurable_const).mul
          (hf.comp (continuous_matrixAct M).measurable)
      have hg₃_meas : Measurable g₃ :=
        measurable_const.mul (hf.comp (continuous_matrixAct M).measurable)
      have hsplit3 : weightedLpENNReal q₂ w E_k (fun x ↦
          (Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct M x)) * f (matrixAct M x)) ≤
          ENNReal.ofReal 3 * ENNReal.ofReal cy *
            (weightedLpENNReal q₂ w E_k g₁ + weightedLpENNReal q₂ w E_k g₂ +
              weightedLpENNReal q₂ w E_k g₃) := by
        rw [weightedLpENNReal_def]
        have hpt3 : ∀ x, ENNReal.ofReal |(Φ y / koranyiNorm y ^ homDim n) *
            (b x - b (matrixAct M x)) * f (matrixAct M x)| ^ q₂ * w x ≤
            (ENNReal.ofReal cy ^ q₂) *
              ((ENNReal.ofReal |g₁ x| * w x ^ (1 / q₂)) +
               (ENNReal.ofReal |g₂ x| * w x ^ (1 / q₂)) +
               (ENNReal.ofReal |g₃ x| * w x ^ (1 / q₂))) ^ q₂ := by
          intro x
          have habs : |(Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct M x)) *
              f (matrixAct M x)| ≤ cy * (|g₁ x| + |g₂ x| + |g₃ x|) := by
            have htri : |b x - b (matrixAct M x)| ≤
                |b x - ballAverage b R_k| + |b (matrixAct M x) - ballAverage b (lam * R_k)| +
                  |ballAverage b R_k - ballAverage b (lam * R_k)| := by
              have h1 := abs_sub_le (b x) (ballAverage b R_k) (b (matrixAct M x))
              have h2 := abs_sub_le (b (matrixAct M x)) (ballAverage b (lam * R_k))
                (ballAverage b R_k)
              rw [abs_sub_comm (ballAverage b R_k) (b (matrixAct M x))] at h1
              rw [abs_sub_comm (ballAverage b (lam * R_k)) (ballAverage b R_k)] at h2
              linarith
            calc |(Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct M x)) * f (matrixAct M x)|
              _ = cy * (|b x - b (matrixAct M x)| * |f (matrixAct M x)|) := by
                  rw [abs_mul, abs_mul, mul_assoc]
              _ ≤ cy * ((|b x - ballAverage b R_k| +
                    |b (matrixAct M x) - ballAverage b (lam * R_k)| +
                    |ballAverage b R_k - ballAverage b (lam * R_k)|) * |f (matrixAct M x)|) := by
                  gcongr
              _ = cy * (|g₁ x| + |g₂ x| + |g₃ x|) := by
                  dsimp [g₁, g₂, g₃]
                  simp only [abs_mul]
                  ring
          calc ENNReal.ofReal |(Φ y / koranyiNorm y ^ homDim n) *
                (b x - b (matrixAct M x)) * f (matrixAct M x)| ^ q₂ * w x
            _ ≤ (ENNReal.ofReal cy * (ENNReal.ofReal |g₁ x| + ENNReal.ofReal |g₂ x| +
                  ENNReal.ofReal |g₃ x|)) ^ q₂ * w x := by
                refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hq₂_pos.le) _
                calc ENNReal.ofReal |(Φ y / koranyiNorm y ^ homDim n) *
                      (b x - b (matrixAct M x)) * f (matrixAct M x)|
                  _ ≤ ENNReal.ofReal (cy * (|g₁ x| + |g₂ x| + |g₃ x|)) :=
                      ENNReal.ofReal_le_ofReal habs
                  _ = ENNReal.ofReal cy * (ENNReal.ofReal |g₁ x| + ENNReal.ofReal |g₂ x| +
                        ENNReal.ofReal |g₃ x|) := by
                      rw [ENNReal.ofReal_mul (abs_nonneg _),
                        ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _))
                          (abs_nonneg _),
                        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            _ = ENNReal.ofReal cy ^ q₂ *
                  ((ENNReal.ofReal |g₁ x| * w x ^ (1 / q₂)) +
                   (ENNReal.ofReal |g₂ x| * w x ^ (1 / q₂)) +
                   (ENNReal.ofReal |g₃ x| * w x ^ (1 / q₂))) ^ q₂ := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂_pos.le, ← add_mul, ← add_mul,
                  ENNReal.mul_rpow_of_nonneg _ _ hq₂_pos.le,
                  ← ENNReal.rpow_mul, one_div_mul_cancel hq₂_pos.ne', ENNReal.rpow_one]
                ring
        have hrew_gi : ∀ (h : HeisenbergGroupN n → ℝ),
            (∫⁻ x in E_k, (ENNReal.ofReal |h x| * w x ^ (1 / q₂)) ^ q₂) ^ (1 / q₂) =
              weightedLpENNReal q₂ w E_k h := fun h ↦ by
          rw [weightedLpENNReal_def]
          congr 1
          refine lintegral_congr fun x ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq₂_pos.ne', ENNReal.rpow_one]
        calc (∫⁻ x in E_k, ENNReal.ofReal |(Φ y / koranyiNorm y ^ homDim n) *
              (b x - b (matrixAct M x)) * f (matrixAct M x)| ^ q₂ * w x) ^ (1 / q₂)
          _ ≤ (∫⁻ x in E_k, ENNReal.ofReal cy ^ q₂ *
                ((ENNReal.ofReal |g₁ x| * w x ^ (1 / q₂)) +
                 (ENNReal.ofReal |g₂ x| * w x ^ (1 / q₂)) +
                 (ENNReal.ofReal |g₃ x| * w x ^ (1 / q₂))) ^ q₂) ^ (1 / q₂) :=
              ENNReal.rpow_le_rpow (lintegral_mono hpt3) (by positivity)
          _ = ENNReal.ofReal cy *
                (∫⁻ x in E_k, ((ENNReal.ofReal |g₁ x| * w x ^ (1 / q₂)) +
                  (ENNReal.ofReal |g₂ x| * w x ^ (1 / q₂)) +
                  (ENNReal.ofReal |g₃ x| * w x ^ (1 / q₂))) ^ q₂) ^ (1 / q₂) := by
              rw [lintegral_const_mul' _ _
                    (ENNReal.rpow_ne_top_of_nonneg hq₂_pos.le ENNReal.ofReal_ne_top),
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, mul_one_div_cancel hq₂_pos.ne', ENNReal.rpow_one]
          _ ≤ ENNReal.ofReal cy * (ENNReal.ofReal 3 *
                (weightedLpENNReal q₂ w E_k g₁ + weightedLpENNReal q₂ w E_k g₂ +
                  weightedLpENNReal q₂ w E_k g₃)) := by
              refine mul_le_mul_right ?_ _
              refine (lintegral_rpow_add3_le (volume.restrict E_k) hq₂
                ((Measurable.ennreal_ofReal hg₁_meas.norm).aemeasurable.mul
                  (hw.1.pow_const _)).restrict
                ((Measurable.ennreal_ofReal hg₂_meas.norm).aemeasurable.mul
                  (hw.1.pow_const _)).restrict).trans_eq ?_
              simp only [Real.norm_eq_abs, Pi.mul_apply, hrew_gi]
          _ = ENNReal.ofReal 3 * ENNReal.ofReal cy *
                (weightedLpENNReal q₂ w E_k g₁ + weightedLpENNReal q₂ w E_k g₂ +
                  weightedLpENNReal q₂ w E_k g₃) := by ring
      -- Bound for `g₁` (`I₁`)
      have hJ1 : weightedLpENNReal q₂ w E_k g₁ ≤
          ENNReal.ofReal (C_RH' ^ (1 / q₂) * K_A1 ^ (1 / q + 1 / q₁)) *
            weightedCBMOENNReal q w b *
            ENNReal.ofReal (|(A y)⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
            (weightedSetMeasure w B_k ^ (1 / q₂) / weightedSetMeasure w lamBk ^ (1 / q₁)) *
            weightedLpENNReal q₁ w lamBk f := by
        have hrh1 := reverseHolder_annulus_le hq₂ hr hs_eq hw.1 hw_RH k hg₁_meas
        have hhold1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B_k) hconj
          ((Measurable.ennreal_ofReal
            (hb.sub (measurable_const (a := ballAverage b R_k))).norm).pow_const s).aemeasurable
          ((Measurable.ennreal_ofReal
            (hf.comp (continuous_matrixAct M).measurable).norm).pow_const s).aemeasurable
        have hpow_b : ∀ x, (ENNReal.ofReal |b x - ballAverage b R_k| ^ s) ^ (q / s) =
            ENNReal.ofReal |b x - ballAverage b R_k| ^ q := fun x ↦ by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs_pos.ne']
        have hpow_f : ∀ x, (ENNReal.ofReal |f (matrixAct M x)| ^ s) ^ (q₁ / s) =
            ENNReal.ofReal |f (matrixAct M x)| ^ q₁ := fun x ↦ by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs_pos.ne']
        have hs_part : (∫⁻ x in B_k, ENNReal.ofReal |g₁ x| ^ s) ^ (1 / s) ≤
            (∫⁻ x in B_k, ENNReal.ofReal |b x - ballAverage b R_k| ^ q) ^ (1 / q) *
              (∫⁻ x in B_k, ENNReal.ofReal |f (matrixAct M x)| ^ q₁) ^ (1 / q₁) := by
          have hrew_g1 : ∀ x, ENNReal.ofReal |g₁ x| ^ s =
              ENNReal.ofReal |b x - ballAverage b R_k| ^ s *
                ENNReal.ofReal |f (matrixAct M x)| ^ s := fun x ↦ by
            dsimp [g₁]
            rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
              ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le]
          simp_rw [hrew_g1]
          calc (∫⁻ x in B_k, ENNReal.ofReal |b x - ballAverage b R_k| ^ s *
                ENNReal.ofReal |f (matrixAct M x)| ^ s) ^ (1 / s)
            _ ≤ ((∫⁻ x in B_k, (ENNReal.ofReal |b x - ballAverage b R_k| ^ s) ^ (q / s)) ^
                  (1 / (q / s)) *
                (∫⁻ x in B_k, (ENNReal.ofReal |f (matrixAct M x)| ^ s) ^ (q₁ / s)) ^
                  (1 / (q₁ / s))) ^ (1 / s) :=
                ENNReal.rpow_le_rpow hhold1 (by positivity)
            _ = (∫⁻ x in B_k, ENNReal.ofReal |b x - ballAverage b R_k| ^ q) ^ (1 / q) *
                  (∫⁻ x in B_k, ENNReal.ofReal |f (matrixAct M x)| ^ q₁) ^ (1 / q₁) := by
                simp_rw [hpow_b, hpow_f]
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
                have e1 : (1 / (q / s)) * (1 / s) = 1 / q := by
                  field_simp [hq_pos.ne', hs_pos.ne']
                have e2 : (1 / (q₁ / s)) * (1 / s) = 1 / q₁ := by
                  field_simp [hq₁_pos.ne', hs_pos.ne']
                rw [e1, e2]
        have hb_part : (∫⁻ x in B_k, ENNReal.ofReal |b x - ballAverage b R_k| ^ q) ^ (1 / q) ≤
            ENNReal.ofReal (K_A1 ^ (1 / q)) * volume B_k ^ (1 / q) *
              weightedCBMOENNReal q w b := by
          refine (hA1_lp hq_pos 1 hRk_pos (fun x ↦ b x - ballAverage b R_k)).trans ?_
          refine mul_le_mul_right ?_ _
          rw [weightedCBMOENNReal_def]
          exact le_iSup₂_of_le R_k hRk_pos le_rfl
        have hf_part : (∫⁻ x in B_k, ENNReal.ofReal |f (matrixAct M x)| ^ q₁) ^ (1 / q₁) ≤
            ENNReal.ofReal (K_A1 ^ (1 / q₁)) *
              ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
              volume B_k ^ (1 / q₁) *
              weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
              weightedLpENNReal q₁ w lamBk f := by
          calc (∫⁻ x in B_k, ENNReal.ofReal |f (matrixAct M x)| ^ q₁) ^ (1 / q₁)
            _ ≤ (ENNReal.ofReal |M⁻¹.det| *
                  ∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁) ^ (1 / q₁) :=
                ENNReal.rpow_le_rpow (hmap_Bk f q₁ hq₁_pos) (by positivity)
            _ = ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁)) *
                  (∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁) ^ (1 / q₁) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
            _ ≤ ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁)) *
                  (ENNReal.ofReal (K_A1 ^ (1 / q₁)) * volume lamBk ^ (1 / q₁) *
                    ((weightedSetMeasure w lamBk)⁻¹ *
                      ∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁ * w z) ^ (1 / q₁)) :=
                mul_le_mul_right (hA1_lp hq₁_pos 1 hlamRk_pos f) _
            _ = _ := by
                rw [hvol_lamBk, weightedLpENNReal_def,
                  ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.inv_rpow,
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                  ← Real.rpow_mul hnA_pos.le,
                  ENNReal.rpow_neg,
                  ENNReal.ofReal_mul (by positivity)]
                have hQ_div : homDim n * (1 / q₁) = homDim n / q₁ := by ring
                rw [hQ_div]
                ring
        calc weightedLpENNReal q₂ w E_k g₁
          _ ≤ ENNReal.ofReal (C_RH' ^ (1 / q₂)) * volume B_k ^ (-(1 / s)) *
                weightedSetMeasure w B_k ^ (1 / q₂) *
                (∫⁻ x in B_k, ENNReal.ofReal |g₁ x| ^ s) ^ (1 / s) := hrh1
          _ ≤ ENNReal.ofReal (C_RH' ^ (1 / q₂)) * volume B_k ^ (-(1 / s)) *
                weightedSetMeasure w B_k ^ (1 / q₂) *
                ((ENNReal.ofReal (K_A1 ^ (1 / q)) * volume B_k ^ (1 / q) *
                    weightedCBMOENNReal q w b) *
                  (ENNReal.ofReal (K_A1 ^ (1 / q₁)) *
                    ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
                    volume B_k ^ (1 / q₁) *
                    weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
                    weightedLpENNReal q₁ w lamBk f)) :=
              mul_le_mul_right (hs_part.trans (mul_le_mul' hb_part hf_part)) _
          _ = ENNReal.ofReal (C_RH' ^ (1 / q₂) * K_A1 ^ (1 / q + 1 / q₁)) *
                weightedCBMOENNReal q w b *
                ENNReal.ofReal (|(A y)⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
                (weightedSetMeasure w B_k ^ (1 / q₂) / weightedSetMeasure w lamBk ^ (1 / q₁)) *
                weightedLpENNReal q₁ w lamBk f := by
              have hvol_cancel : volume B_k ^ (-(1 / s)) * volume B_k ^ (1 / q) *
                  volume B_k ^ (1 / q₁) = 1 := by
                rw [← ENNReal.rpow_add _ _ hBk_pos.ne' hBk_top,
                  ← ENNReal.rpow_add _ _ hBk_pos.ne' hBk_top]
                have hexp : -(1 / s) + 1 / q + 1 / q₁ = 0 := by linarith
                rw [hexp, ENNReal.rpow_zero]
              have hK_merge : ENNReal.ofReal (K_A1 ^ (1 / q)) * ENNReal.ofReal (K_A1 ^ (1 / q₁)) =
                  ENNReal.ofReal (K_A1 ^ (1 / q + 1 / q₁)) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hK_A1_pos]
              calc ENNReal.ofReal (C_RH' ^ (1 / q₂)) * volume B_k ^ (-(1 / s)) *
                    weightedSetMeasure w B_k ^ (1 / q₂) *
                    (ENNReal.ofReal (K_A1 ^ (1 / q)) * volume B_k ^ (1 / q) *
                      weightedCBMOENNReal q w b *
                      (ENNReal.ofReal (K_A1 ^ (1 / q₁)) *
                        ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
                        volume B_k ^ (1 / q₁) *
                        weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
                        weightedLpENNReal q₁ w lamBk f))
                _ = (volume B_k ^ (-(1 / s)) * volume B_k ^ (1 / q) * volume B_k ^ (1 / q₁)) *
                      (ENNReal.ofReal (C_RH' ^ (1 / q₂)) *
                        (ENNReal.ofReal (K_A1 ^ (1 / q)) * ENNReal.ofReal (K_A1 ^ (1 / q₁))) *
                        weightedCBMOENNReal q w b *
                        ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
                        weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
                        weightedSetMeasure w B_k ^ (1 / q₂) *
                        weightedLpENNReal q₁ w lamBk f) := by ring
                _ = _ := by
                    rw [hvol_cancel, one_mul, hK_merge,
                      ← ENNReal.ofReal_mul (by positivity), ENNReal.rpow_neg,
                      ENNReal.div_eq_inv_mul]
                    dsimp [M]
                    ring
      -- Bound for `g₂` (`I₂`)
      have hJ2 : weightedLpENNReal q₂ w E_k g₂ ≤
          ENNReal.ofReal (C_RH' ^ (1 / q₂) * K_A1 ^ (1 / s)) *
            weightedCBMOENNReal q w b *
            ENNReal.ofReal (|(A y)⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁) *
              (|(A y)⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q))) *
            (weightedSetMeasure w B_k ^ (1 / q₂) / weightedSetMeasure w lamBk ^ (1 / q₁)) *
            weightedLpENNReal q₁ w lamBk f := by
        have hrh2 := reverseHolder_annulus_le hq₂ hr hs_eq hw.1 hw_RH k hg₂_meas
        let μ_lam : Measure (HeisenbergGroupN n) := (volume.withDensity w).restrict lamBk
        have hhold2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ_lam hconj
          ((Measurable.ennreal_ofReal
            (hb.sub (measurable_const (a := ballAverage b (lam * R_k)))).norm).pow_const
            s).aemeasurable
          ((Measurable.ennreal_ofReal hf.norm).pow_const s).aemeasurable
        have hpow_b2 : ∀ z, (ENNReal.ofReal |b z - ballAverage b (lam * R_k)| ^ s) ^ (q / s) =
            ENNReal.ofReal |b z - ballAverage b (lam * R_k)| ^ q := fun z ↦ by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs_pos.ne']
        have hpow_f2 : ∀ z, (ENNReal.ofReal |f z| ^ s) ^ (q₁ / s) =
            ENNReal.ofReal |f z| ^ q₁ := fun z ↦ by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs_pos.ne']
        have hw_hold2 : (∫⁻ z in lamBk,
              ENNReal.ofReal |(b z - ballAverage b (lam * R_k)) * f z| ^ s * w z) ^ (1 / s) ≤
            (∫⁻ z in lamBk, ENNReal.ofReal |b z - ballAverage b (lam * R_k)| ^ q * w z) ^ (1 / q) *
              (∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁ * w z) ^ (1 / q₁) := by
          have hrew_μlam : ∀ {g : HeisenbergGroupN n → ℝ≥0∞}, Measurable g →
              ∫⁻ z, g z ∂μ_lam = ∫⁻ z in lamBk, g z * w z := fun {g} hg ↦ by
            have hae : (fun z ↦ g z * w z) =ᵐ[volume.restrict lamBk]
                (fun z ↦ g z * hw.1.mk w z) :=
              ae_restrict_of_ae (hw.1.ae_eq_mk.mono fun z hz ↦ by simp [hz])
            dsimp [μ_lam]
            rw [withDensity_congr_ae hw.1.ae_eq_mk, restrict_withDensity measurableSet_ball,
              lintegral_withDensity_eq_lintegral_mul _ hw.1.measurable_mk hg,
              lintegral_congr_ae hae]
            exact lintegral_congr fun z ↦ by rw [Pi.mul_apply, mul_comm]
          have hm_b : Measurable (fun z ↦ ENNReal.ofReal |b z - ballAverage b (lam * R_k)|) := by
            simpa only [Real.norm_eq_abs, Pi.sub_apply] using Measurable.ennreal_ofReal
              (hb.sub (measurable_const (a := ballAverage b (lam * R_k)))).norm
          have hm_f : Measurable (fun z ↦ ENNReal.ofReal |f z|) := by
            simpa only [Real.norm_eq_abs] using Measurable.ennreal_ofReal hf.norm
          have hm_prod : Measurable (fun z ↦ ENNReal.ofReal |b z - ballAverage b (lam * R_k)| ^ s *
              ENNReal.ofReal |f z| ^ s) := (hm_b.pow_const s).mul (hm_f.pow_const s)
          have hrew1 : (∫⁻ z in lamBk,
              ENNReal.ofReal |(b z - ballAverage b (lam * R_k)) * f z| ^ s * w z) =
              ∫⁻ z, ENNReal.ofReal |b z - ballAverage b (lam * R_k)| ^ s *
                ENNReal.ofReal |f z| ^ s ∂μ_lam := by
            rw [hrew_μlam hm_prod]
            refine lintegral_congr fun z ↦ ?_
            rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
              ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le]
          rw [hrew1]
          calc (∫⁻ z, ENNReal.ofReal |b z - ballAverage b (lam * R_k)| ^ s *
                ENNReal.ofReal |f z| ^ s ∂μ_lam) ^ (1 / s)
            _ ≤ ((∫⁻ z, (ENNReal.ofReal |b z - ballAverage b (lam * R_k)| ^ s) ^ (q / s) ∂μ_lam) ^
                  (1 / (q / s)) *
                (∫⁻ z, (ENNReal.ofReal |f z| ^ s) ^ (q₁ / s) ∂μ_lam) ^ (1 / (q₁ / s))) ^ (1 / s) :=
                ENNReal.rpow_le_rpow hhold2 (by positivity)
            _ = (∫⁻ z in lamBk,
                  ENNReal.ofReal |b z - ballAverage b (lam * R_k)| ^ q * w z) ^ (1 / q) *
                (∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁ * w z) ^ (1 / q₁) := by
                simp_rw [hpow_b2, hpow_f2]
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  ← ENNReal.rpow_mul, hrew_μlam (hm_b.pow_const q), hrew_μlam (hm_f.pow_const q₁),
                  show (1 / (q / s)) * (1 / s) = 1 / q by field_simp [hq_pos.ne', hs_pos.ne'],
                  show (1 / (q₁ / s)) * (1 / s) = 1 / q₁ by field_simp [hq₁_pos.ne', hs_pos.ne']]
        have hs2_part : (∫⁻ x in B_k, ENNReal.ofReal |g₂ x| ^ s) ^ (1 / s) ≤
            ENNReal.ofReal (K_A1 ^ (1 / s)) *
              ENNReal.ofReal (|M⁻¹.det| ^ (1 / s) * lam ^ (homDim n / s)) *
              volume B_k ^ (1 / s) * weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
              weightedCBMOENNReal q w b * weightedLpENNReal q₁ w lamBk f := by
          have hch := hmap_Bk (fun z ↦ (b z - ballAverage b (lam * R_k)) * f z) s hs_pos
          have ha1_2 := hA1_lp hs_pos 1 hlamRk_pos (fun z ↦ (b z - ballAverage b (lam * R_k)) * f z)
          calc (∫⁻ x in B_k, ENNReal.ofReal |g₂ x| ^ s) ^ (1 / s)
            _ ≤ (ENNReal.ofReal |M⁻¹.det| *
                  ∫⁻ z in lamBk, ENNReal.ofReal |(b z - ballAverage b (lam * R_k)) * f z| ^ s) ^
                    (1 / s) := ENNReal.rpow_le_rpow hch (by positivity)
            _ = ENNReal.ofReal (|M⁻¹.det| ^ (1 / s)) *
                  (∫⁻ z in lamBk, ENNReal.ofReal |(b z - ballAverage b (lam * R_k)) * f z| ^ s) ^
                    (1 / s) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
            _ ≤ ENNReal.ofReal (|M⁻¹.det| ^ (1 / s)) *
                  (ENNReal.ofReal (K_A1 ^ (1 / s)) * volume lamBk ^ (1 / s) *
                    (weightedSetMeasure w lamBk ^ (-(1 / s)) *
                      (∫⁻ z in lamBk,
                        ENNReal.ofReal |(b z - ballAverage b (lam * R_k)) * f z| ^ s * w z) ^
                        (1 / s))) := by
                refine mul_le_mul_right (ha1_2.trans ?_) _
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.rpow_neg, ENNReal.inv_rpow]
            _ ≤ ENNReal.ofReal (|M⁻¹.det| ^ (1 / s)) *
                  (ENNReal.ofReal (K_A1 ^ (1 / s)) * volume lamBk ^ (1 / s) *
                    (weightedSetMeasure w lamBk ^ (-(1 / s)) *
                      ((∫⁻ z in lamBk,
                          ENNReal.ofReal |b z - ballAverage b (lam * R_k)| ^ q * w z) ^ (1 / q) *
                        (∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁ * w z) ^ (1 / q₁)))) :=
                mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hw_hold2 _) _) _
            _ ≤ _ := by
                have hcbmo_lam : (weightedSetMeasure w lamBk)⁻¹ ^ (1 / q) *
                    (∫⁻ z in lamBk,
                      ENNReal.ofReal |b z - ballAverage b (lam * R_k)| ^ q * w z) ^ (1 / q) ≤
                    weightedCBMOENNReal q w b := by
                  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), weightedCBMOENNReal_def]
                  exact le_iSup₂_of_le (lam * R_k) hlamRk_pos le_rfl
                have hw_exp : weightedSetMeasure w lamBk ^ (-(1 / s)) =
                    (weightedSetMeasure w lamBk)⁻¹ ^ (1 / q) *
                      weightedSetMeasure w lamBk ^ (-(1 / q₁)) := by
                  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.inv_rpow,
                    ← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.mpr hwlamBk_top.ne)
                      (ENNReal.inv_ne_top.mpr hwlamBk_pos.ne'),
                    show 1 / q + 1 / q₁ = 1 / s by linarith]
                rw [hvol_lamBk, weightedLpENNReal_def,
                  ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                  ← Real.rpow_mul hnA_pos.le, hw_exp,
                  show homDim n * (1 / s) = homDim n / s by ring]
                calc ENNReal.ofReal (|M⁻¹.det| ^ (1 / s)) *
                      (ENNReal.ofReal (K_A1 ^ (1 / s)) *
                        (ENNReal.ofReal (lam ^ (homDim n / s)) * volume B_k ^ (1 / s)) *
                        ((weightedSetMeasure w lamBk)⁻¹ ^ (1 / q) *
                          weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
                          ((∫⁻ z in lamBk, ENNReal.ofReal
                            |b z - ballAverage b (lam * R_k)| ^ q * w z) ^ (1 / q) *
                            (∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁ * w z) ^ (1 / q₁))))
                  _ = ENNReal.ofReal (K_A1 ^ (1 / s)) *
                        (ENNReal.ofReal (|M⁻¹.det| ^ (1 / s)) *
                          ENNReal.ofReal (lam ^ (homDim n / s))) *
                        volume B_k ^ (1 / s) * weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
                        ((weightedSetMeasure w lamBk)⁻¹ ^ (1 / q) *
                          (∫⁻ z in lamBk, ENNReal.ofReal
                            |b z - ballAverage b (lam * R_k)| ^ q * w z) ^ (1 / q)) *
                        (∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁ * w z) ^ (1 / q₁) := by ring
                  _ ≤ _ := by
                        rw [← ENNReal.ofReal_mul (by positivity)]
                        refine mul_le_mul_left (mul_le_mul_right hcbmo_lam _) _
        have hdet_split : |M⁻¹.det| ^ (1 / s) * lam ^ (homDim n / s) =
            (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
              (|M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q)) := by
          have e1 : 1 / s = 1 / q₁ + 1 / q := hs
          have e2 : homDim n / s = homDim n / q₁ + homDim n / q := by
            calc homDim n / s = homDim n * (1 / s) := by ring
              _ = homDim n * (1 / q₁ + 1 / q) := by rw [e1]
              _ = homDim n / q₁ + homDim n / q := by ring
          rw [e1, e2, Real.rpow_add hdet_pos, Real.rpow_add hnA_pos]
          ring
        calc weightedLpENNReal q₂ w E_k g₂
          _ ≤ ENNReal.ofReal (C_RH' ^ (1 / q₂)) * volume B_k ^ (-(1 / s)) *
                weightedSetMeasure w B_k ^ (1 / q₂) *
                (∫⁻ x in B_k, ENNReal.ofReal |g₂ x| ^ s) ^ (1 / s) := hrh2
          _ ≤ ENNReal.ofReal (C_RH' ^ (1 / q₂)) * volume B_k ^ (-(1 / s)) *
                weightedSetMeasure w B_k ^ (1 / q₂) *
                (ENNReal.ofReal (K_A1 ^ (1 / s)) *
                  ENNReal.ofReal (|M⁻¹.det| ^ (1 / s) * lam ^ (homDim n / s)) *
                  volume B_k ^ (1 / s) *
                  weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
                  weightedCBMOENNReal q w b *
                  weightedLpENNReal q₁ w lamBk f) := mul_le_mul_right hs2_part _
          _ = _ := by
              have hvol_cancel : volume B_k ^ (-(1 / s)) * volume B_k ^ (1 / s) = 1 := by
                rw [← ENNReal.rpow_add _ _ hBk_pos.ne' hBk_top, neg_add_cancel, ENNReal.rpow_zero]
              calc ENNReal.ofReal (C_RH' ^ (1 / q₂)) * volume B_k ^ (-(1 / s)) *
                    weightedSetMeasure w B_k ^ (1 / q₂) *
                    (ENNReal.ofReal (K_A1 ^ (1 / s)) *
                      ENNReal.ofReal (|M⁻¹.det| ^ (1 / s) * lam ^ (homDim n / s)) *
                      volume B_k ^ (1 / s) *
                      weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
                      weightedCBMOENNReal q w b *
                      weightedLpENNReal q₁ w lamBk f)
                _ = (volume B_k ^ (-(1 / s)) * volume B_k ^ (1 / s)) *
                      ((ENNReal.ofReal (C_RH' ^ (1 / q₂)) * ENNReal.ofReal (K_A1 ^ (1 / s))) *
                        weightedCBMOENNReal q w b *
                        ENNReal.ofReal (|M⁻¹.det| ^ (1 / s) * lam ^ (homDim n / s)) *
                        (weightedSetMeasure w B_k ^ (1 / q₂) *
                          weightedSetMeasure w lamBk ^ (-(1 / q₁))) *
                        weightedLpENNReal q₁ w lamBk f) := by ring
                _ = _ := by
                    rw [hvol_cancel, one_mul, hdet_split, ENNReal.ofReal_mul (by positivity),
                      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                      ← ENNReal.ofReal_mul (by positivity), ENNReal.rpow_neg,
                      ENNReal.div_eq_inv_mul]
                    dsimp [M]
                    ring
      -- Bound for `g₃` (`I₃`)
      have hJ3 : weightedLpENNReal q₂ w E_k g₃ ≤
          ENNReal.ofReal (C_RH' ^ (1 / q₂) * C_cbmo * K_A1 ^ (1 / q₁)) *
            weightedCBMOENNReal q w b *
            ENNReal.ofReal (|(A y)⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁) *
              (if lam < 1 then Real.log (2 / lam) else Real.log (2 * lam))) *
            (weightedSetMeasure w B_k ^ (1 / q₂) / weightedSetMeasure w lamBk ^ (1 / q₁)) *
            weightedLpENNReal q₁ w lamBk f := by
        have hhold3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B_k) hconj
          (measurable_const.aemeasurable :
            AEMeasurable (fun _ : HeisenbergGroupN n ↦ (1 : ℝ≥0∞)) _)
          ((Measurable.ennreal_ofReal
            (hf.comp (continuous_matrixAct M).measurable).norm).pow_const s).aemeasurable
        have hpow_f3 : ∀ x, (ENNReal.ofReal |f (matrixAct M x)| ^ s) ^ (q₁ / s) =
            ENNReal.ofReal |f (matrixAct M x)| ^ q₁ := fun x ↦ by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs_pos.ne']
        have hf_s_q1 : (∫⁻ x in B_k, ENNReal.ofReal |f (matrixAct M x)| ^ s) ^ (1 / s) ≤
            volume B_k ^ (1 / q) *
              (∫⁻ x in B_k, ENNReal.ofReal |f (matrixAct M x)| ^ q₁) ^ (1 / q₁) := by
          have h1 : (∫⁻ x in B_k, ENNReal.ofReal |f (matrixAct M x)| ^ s) ^ (1 / s) =
              (∫⁻ x in B_k, 1 * ENNReal.ofReal |f (matrixAct M x)| ^ s) ^ (1 / s) := by
            simp only [one_mul]
          rw [h1]
          calc (∫⁻ x in B_k, 1 * ENNReal.ofReal |f (matrixAct M x)| ^ s) ^ (1 / s)
            _ ≤ ((∫⁻ _ in B_k, (1 : ℝ≥0∞) ^ (q / s)) ^ (1 / (q / s)) *
                (∫⁻ x in B_k, (ENNReal.ofReal |f (matrixAct M x)| ^ s) ^ (q₁ / s)) ^
                  (1 / (q₁ / s))) ^ (1 / s) :=
                ENNReal.rpow_le_rpow hhold3 (by positivity)
            _ = volume B_k ^ (1 / q) *
                  (∫⁻ x in B_k, ENNReal.ofReal |f (matrixAct M x)| ^ q₁) ^ (1 / q₁) := by
                simp only [ENNReal.one_rpow, hpow_f3]
                rw [setLIntegral_const, one_mul,
                  ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
                have e1 : (1 / (q / s)) * (1 / s) = 1 / q := by
                  field_simp [hq_pos.ne', hs_pos.ne']
                have e2 : (1 / (q₁ / s)) * (1 / s) = 1 / q₁ := by
                  field_simp [hq₁_pos.ne', hs_pos.ne']
                rw [e1, e2]
        have hf_part3 : (∫⁻ x in B_k, ENNReal.ofReal |f (matrixAct M x)| ^ q₁) ^ (1 / q₁) ≤
            ENNReal.ofReal (K_A1 ^ (1 / q₁)) *
              ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
              volume B_k ^ (1 / q₁) *
              weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
              weightedLpENNReal q₁ w lamBk f := by
          calc (∫⁻ x in B_k, ENNReal.ofReal |f (matrixAct M x)| ^ q₁) ^ (1 / q₁)
            _ ≤ (ENNReal.ofReal |M⁻¹.det| *
                  ∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁) ^ (1 / q₁) :=
                ENNReal.rpow_le_rpow (hmap_Bk f q₁ hq₁_pos) (by positivity)
            _ = ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁)) *
                  (∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁) ^ (1 / q₁) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
            _ ≤ ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁)) *
                  (ENNReal.ofReal (K_A1 ^ (1 / q₁)) * volume lamBk ^ (1 / q₁) *
                    ((weightedSetMeasure w lamBk)⁻¹ *
                      ∫⁻ z in lamBk, ENNReal.ofReal |f z| ^ q₁ * w z) ^ (1 / q₁)) :=
                mul_le_mul_right (hA1_lp hq₁_pos 1 hlamRk_pos f) _
            _ = _ := by
                rw [hvol_lamBk, weightedLpENNReal_def,
                  ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                  ← Real.rpow_mul hnA_pos.le,
                  ENNReal.rpow_neg, ENNReal.inv_rpow,
                  ENNReal.ofReal_mul (by positivity)]
                have hQ_div : homDim n * (1 / q₁) = homDim n / q₁ := by ring
                rw [hQ_div]
                dsimp [lam, M]
                ring
        have hb_avg_diff : ENNReal.ofReal |ballAverage b R_k - ballAverage b (lam * R_k)| ≤
            ENNReal.ofReal C_cbmo * weightedCBMOENNReal q w b *
              ENNReal.ofReal (if lam < 1 then Real.log (2 / lam) else Real.log (2 * lam)) := by
          split_ifs with hlam1
          · refine (hcbmo_lt hb hb_loc hRk_pos hnA_pos hlam1).trans ?_
            gcongr
            exact le_max_left C_cbmo1 C_cbmo2
          · push Not at hlam1
            refine (hcbmo_ge hb hb_loc hRk_pos hlam1).trans ?_
            gcongr
            exact le_max_right C_cbmo1 C_cbmo2
        have hg₃_pull : weightedLpENNReal q₂ w E_k g₃ =
            ENNReal.ofReal |ballAverage b R_k - ballAverage b (lam * R_k)| *
              weightedLpENNReal q₂ w E_k (fun x ↦ f (matrixAct M x)) := by
          rw [weightedLpENNReal_def, weightedLpENNReal_def]
          have h1 : ∀ x, ENNReal.ofReal |g₃ x| ^ q₂ * w x =
              ENNReal.ofReal |ballAverage b R_k - ballAverage b (lam * R_k)| ^ q₂ *
                (ENNReal.ofReal |f (matrixAct M x)| ^ q₂ * w x) := fun x ↦ by
            dsimp [g₃]
            rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
              ENNReal.mul_rpow_of_nonneg _ _ hq₂_pos.le, mul_assoc]
          simp_rw [h1]
          rw [lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg hq₂_pos.le ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hq₂_pos.ne', ENNReal.rpow_one]
        have hrh3_f := reverseHolder_annulus_le hq₂ hr hs_eq hw.1 hw_RH k
          (hf.comp (continuous_matrixAct M).measurable)
        calc weightedLpENNReal q₂ w E_k g₃
          _ = ENNReal.ofReal |ballAverage b R_k - ballAverage b (lam * R_k)| *
                weightedLpENNReal q₂ w E_k (fun x ↦ f (matrixAct M x)) := hg₃_pull
          _ ≤ (ENNReal.ofReal C_cbmo * weightedCBMOENNReal q w b *
                ENNReal.ofReal (if lam < 1 then Real.log (2 / lam) else Real.log (2 * lam))) *
              (ENNReal.ofReal (C_RH' ^ (1 / q₂)) * volume B_k ^ (-(1 / s)) *
                weightedSetMeasure w B_k ^ (1 / q₂) *
                (volume B_k ^ (1 / q) *
                  (ENNReal.ofReal (K_A1 ^ (1 / q₁)) *
                    ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
                    volume B_k ^ (1 / q₁) *
                    weightedSetMeasure w lamBk ^ (-(1 / q₁)) *
                    weightedLpENNReal q₁ w lamBk f))) :=
              mul_le_mul' hb_avg_diff (hrh3_f.trans (mul_le_mul_right
                (hf_s_q1.trans (mul_le_mul_right hf_part3 _)) _))
          _ = _ := by
              have hvol_cancel : volume B_k ^ (-(1 / s)) * volume B_k ^ (1 / q) *
                  volume B_k ^ (1 / q₁) = 1 := by
                rw [← ENNReal.rpow_add _ _ hBk_pos.ne' hBk_top,
                  ← ENNReal.rpow_add _ _ hBk_pos.ne' hBk_top]
                have hexp : -(1 / s) + 1 / q + 1 / q₁ = 0 := by linarith
                rw [hexp, ENNReal.rpow_zero]
              have hlog_nn : 0 ≤ if lam < 1 then Real.log (2 / lam) else Real.log (2 * lam) := by
                split_ifs with hlt
                · exact Real.log_nonneg ((one_le_div hnA_pos).mpr (by linarith))
                · push Not at hlt
                  exact Real.log_nonneg (by linarith)
              have hC_merge : ENNReal.ofReal C_cbmo * ENNReal.ofReal (C_RH' ^ (1 / q₂)) *
                  ENNReal.ofReal (K_A1 ^ (1 / q₁)) =
                  ENNReal.ofReal (C_RH' ^ (1 / q₂) * C_cbmo * K_A1 ^ (1 / q₁)) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                ring
              dsimp [lam, M]
              have hM_merge : ENNReal.ofReal (|(A y)⁻¹.det| ^ (1 / q₁) *
                    matrixKoranyiNorm (A y) ^ (homDim n / q₁)) *
                  ENNReal.ofReal (if matrixKoranyiNorm (A y) < 1 then
                    Real.log (2 / matrixKoranyiNorm (A y)) else
                    Real.log (2 * matrixKoranyiNorm (A y))) =
                  ENNReal.ofReal (|(A y)⁻¹.det| ^ (1 / q₁) *
                    matrixKoranyiNorm (A y) ^ (homDim n / q₁) *
                    (if matrixKoranyiNorm (A y) < 1 then
                      Real.log (2 / matrixKoranyiNorm (A y)) else
                      Real.log (2 * matrixKoranyiNorm (A y)))) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
              rw [div_eq_mul_inv, ENNReal.rpow_neg (weightedSetMeasure w lamBk)]
              calc (ENNReal.ofReal C_cbmo * weightedCBMOENNReal q w b *
                    ENNReal.ofReal (if matrixKoranyiNorm (A y) < 1 then
                      Real.log (2 / matrixKoranyiNorm (A y)) else
                      Real.log (2 * matrixKoranyiNorm (A y)))) *
                  (ENNReal.ofReal (C_RH' ^ (1 / q₂)) * volume B_k ^ (-(1 / s)) *
                    weightedSetMeasure w B_k ^ (1 / q₂) *
                    (volume B_k ^ (1 / q) *
                      (ENNReal.ofReal (K_A1 ^ (1 / q₁)) *
                        ENNReal.ofReal (|(A y)⁻¹.det| ^ (1 / q₁) *
                          matrixKoranyiNorm (A y) ^ (homDim n / q₁)) *
                        volume B_k ^ (1 / q₁) *
                        (weightedSetMeasure w lamBk ^ (1 / q₁))⁻¹ *
                        weightedLpENNReal q₁ w lamBk f)))
                _ = (volume B_k ^ (-(1 / s)) * volume B_k ^ (1 / q) * volume B_k ^ (1 / q₁)) *
                      ((ENNReal.ofReal C_cbmo * ENNReal.ofReal (C_RH' ^ (1 / q₂)) *
                          ENNReal.ofReal (K_A1 ^ (1 / q₁))) *
                        weightedCBMOENNReal q w b *
                        (ENNReal.ofReal (|(A y)⁻¹.det| ^ (1 / q₁) *
                          matrixKoranyiNorm (A y) ^ (homDim n / q₁)) *
                          ENNReal.ofReal (if matrixKoranyiNorm (A y) < 1 then
                            Real.log (2 / matrixKoranyiNorm (A y)) else
                            Real.log (2 * matrixKoranyiNorm (A y)))) *
                        (weightedSetMeasure w B_k ^ (1 / q₂) *
                          (weightedSetMeasure w lamBk ^ (1 / q₁))⁻¹) *
                        weightedLpENNReal q₁ w lamBk f) := by ring
                _ = _ := by
                    rw [hvol_cancel, one_mul, hC_merge, hM_merge]
                    simp only [div_eq_mul_inv]
      -- Combine `J₁ + J₂ + J₃` into `tildePsiT1`
      let logF : ℝ := if lam < 1 then Real.log (2 / lam) else Real.log (2 * lam)
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog2_le_one : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have hinv_log2_ge : 1 ≤ (Real.log 2)⁻¹ := (one_le_inv₀ hlog2).mpr hlog2_le_one
      have hlogF_ge : Real.log 2 ≤ logF := by
        dsimp [logF]
        split_ifs with hlt
        · exact Real.log_le_log zero_lt_two ((le_div_iff₀ hnA_pos).mpr (by linarith))
        · push Not at hlt
          exact Real.log_le_log zero_lt_two (by linarith)
      have hlog_ge : 1 ≤ (Real.log 2)⁻¹ * logF := by
        calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
          _ ≤ (Real.log 2)⁻¹ * logF := mul_le_mul_of_nonneg_left hlogF_ge (by positivity)
      have hpsi_eq : tildePsiT1 Φ A q q₁ y =
          cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
            (1 + |M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q)) * logF := by
        unfold tildePsiT1
        rw [ite_eq_right]
        · dsimp [M, lam, logF]
          rw [hcy_eq]
          ring
        · intro h
          exact absurd h hΦy
      have hsum_le : ENNReal.ofReal 3 * ENNReal.ofReal cy *
          (weightedLpENNReal q₂ w E_k g₁ + weightedLpENNReal q₂ w E_k g₂ +
            weightedLpENNReal q₂ w E_k g₃) ≤
          ENNReal.ofReal C_in * weightedCBMOENNReal q w b *
            (ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) *
              (weightedSetMeasure w B_k ^ (1 / q₂) / weightedSetMeasure w lamBk ^ (1 / q₁)) *
              weightedLpENNReal q₁ w lamBk f) := by
        have hb1 : cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) ≤
            (Real.log 2)⁻¹ * tildePsiT1 Φ A q q₁ y := by
          rw [hpsi_eq]
          have h1 : 1 ≤ 1 + |M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q) :=
            le_add_of_nonneg_right (by positivity)
          calc cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁))
            _ = cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) * 1 * 1 := by ring
            _ ≤ cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
                  (1 + |M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q)) *
                  ((Real.log 2)⁻¹ * logF) := by gcongr
            _ = _ := by ring
        have hb2 : cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁) *
            (|M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q))) ≤
            (Real.log 2)⁻¹ * tildePsiT1 Φ A q q₁ y := by
          rw [hpsi_eq]
          have h1 : |M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q) ≤
              1 + |M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q) := le_add_of_nonneg_left zero_le_one
          calc cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁) *
                (|M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q)))
            _ = cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
                  (|M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q)) * 1 := by ring
            _ ≤ cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
                  (1 + |M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q)) *
                  ((Real.log 2)⁻¹ * logF) := by gcongr
            _ = _ := by ring
        have hb3 : cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁) * logF) ≤
            (Real.log 2)⁻¹ * tildePsiT1 Φ A q q₁ y := by
          rw [hpsi_eq]
          have h1 : 1 ≤ 1 + |M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q) :=
            le_add_of_nonneg_right (by positivity)
          have hlogF_nn : 0 ≤ logF := le_trans hlog2.le hlogF_ge
          calc cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁) * logF)
            _ = 1 * (cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) * 1 * logF) := by ring
            _ ≤ (Real.log 2)⁻¹ * (cy * (|M⁻¹.det| ^ (1 / q₁) * lam ^ (homDim n / q₁)) *
                  (1 + |M⁻¹.det| ^ (1 / q) * lam ^ (homDim n / q)) * logF) := by gcongr
            _ = _ := by ring
        let Z := weightedCBMOENNReal q w b *
          (ENNReal.ofReal ((Real.log 2)⁻¹ * tildePsiT1 Φ A q q₁ y) *
            (weightedSetMeasure w B_k ^ (1 / q₂) / weightedSetMeasure w lamBk ^ (1 / q₁)) *
            weightedLpENNReal q₁ w lamBk f)
        have hpull_const : ∀ (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ →
            (ENNReal.ofReal 3 * ENNReal.ofReal cy) *
              (ENNReal.ofReal c₁ * weightedCBMOENNReal q w b * ENNReal.ofReal c₂ *
                (weightedSetMeasure w B_k ^ (1 / q₂) / weightedSetMeasure w lamBk ^ (1 / q₁)) *
                weightedLpENNReal q₁ w lamBk f) =
            ENNReal.ofReal (c₁ * 3) *
              (weightedCBMOENNReal q w b *
                (ENNReal.ofReal (cy * c₂) *
                  (weightedSetMeasure w B_k ^ (1 / q₂) / weightedSetMeasure w lamBk ^ (1 / q₁)) *
                  weightedLpENNReal q₁ w lamBk f)) := by
          intro c₁ c₂ hc₁ hc₂
          have hL : ENNReal.ofReal 3 * ENNReal.ofReal cy * ENNReal.ofReal c₁ * ENNReal.ofReal c₂ =
              ENNReal.ofReal (c₁ * 3) * ENNReal.ofReal (cy * c₂) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
          calc (ENNReal.ofReal 3 * ENNReal.ofReal cy) *
                (ENNReal.ofReal c₁ * weightedCBMOENNReal q w b * ENNReal.ofReal c₂ *
                  (weightedSetMeasure w B_k ^ (1 / q₂) / weightedSetMeasure w lamBk ^ (1 / q₁)) *
                  weightedLpENNReal q₁ w lamBk f)
            _ = (ENNReal.ofReal 3 * ENNReal.ofReal cy * ENNReal.ofReal c₁ * ENNReal.ofReal c₂) *
                  (weightedCBMOENNReal q w b *
                    ((weightedSetMeasure w B_k ^ (1 / q₂) /
                      weightedSetMeasure w lamBk ^ (1 / q₁)) *
                      weightedLpENNReal q₁ w lamBk f)) := by ring
            _ = _ := by
                rw [hL]
                ring
        have hJ1' : ENNReal.ofReal 3 * ENNReal.ofReal cy * weightedLpENNReal q₂ w E_k g₁ ≤
            ENNReal.ofReal (C_RH' ^ (1 / q₂) * 3 * K_A1 ^ (1 / q + 1 / q₁)) * Z := by
          have h1 := (mul_le_mul_right hJ1 (ENNReal.ofReal 3 * ENNReal.ofReal cy)).trans_eq
            (hpull_const _ _ (by positivity) (by positivity))
          refine h1.trans ?_
          have hc_eq : C_RH' ^ (1 / q₂) * K_A1 ^ (1 / q + 1 / q₁) * 3 =
              C_RH' ^ (1 / q₂) * 3 * K_A1 ^ (1 / q + 1 / q₁) := by ring
          rw [hc_eq]
          dsimp [Z]
          gcongr
        have hJ2' : ENNReal.ofReal 3 * ENNReal.ofReal cy * weightedLpENNReal q₂ w E_k g₂ ≤
            ENNReal.ofReal (C_RH' ^ (1 / q₂) * 3 * K_A1 ^ (1 / s)) * Z := by
          have h2 := (mul_le_mul_right hJ2 (ENNReal.ofReal 3 * ENNReal.ofReal cy)).trans_eq
            (hpull_const _ _ (by positivity) (by positivity))
          refine h2.trans ?_
          have hc_eq : C_RH' ^ (1 / q₂) * K_A1 ^ (1 / s) * 3 =
              C_RH' ^ (1 / q₂) * 3 * K_A1 ^ (1 / s) := by ring
          rw [hc_eq]
          dsimp [Z]
          gcongr
        have hJ3' : ENNReal.ofReal 3 * ENNReal.ofReal cy * weightedLpENNReal q₂ w E_k g₃ ≤
            ENNReal.ofReal (C_RH' ^ (1 / q₂) * 3 * (C_cbmo * K_A1 ^ (1 / q₁))) * Z := by
          have hlog_nn : 0 ≤ logF := le_trans hlog2.le hlogF_ge
          have h3 := (mul_le_mul_right hJ3 (ENNReal.ofReal 3 * ENNReal.ofReal cy)).trans_eq
            (hpull_const _ _ (by positivity) (by positivity))
          refine h3.trans ?_
          have hc_eq : C_RH' ^ (1 / q₂) * C_cbmo * K_A1 ^ (1 / q₁) * 3 =
              C_RH' ^ (1 / q₂) * 3 * (C_cbmo * K_A1 ^ (1 / q₁)) := by ring
          rw [hc_eq]
          dsimp [Z]
          gcongr
        calc ENNReal.ofReal 3 * ENNReal.ofReal cy *
              (weightedLpENNReal q₂ w E_k g₁ + weightedLpENNReal q₂ w E_k g₂ +
                weightedLpENNReal q₂ w E_k g₃)
          _ = ENNReal.ofReal 3 * ENNReal.ofReal cy * weightedLpENNReal q₂ w E_k g₁ +
                ENNReal.ofReal 3 * ENNReal.ofReal cy * weightedLpENNReal q₂ w E_k g₂ +
                ENNReal.ofReal 3 * ENNReal.ofReal cy * weightedLpENNReal q₂ w E_k g₃ := by ring
          _ ≤ ENNReal.ofReal (C_RH' ^ (1 / q₂) * 3 * K_A1 ^ (1 / q + 1 / q₁)) * Z +
                ENNReal.ofReal (C_RH' ^ (1 / q₂) * 3 * K_A1 ^ (1 / s)) * Z +
                ENNReal.ofReal (C_RH' ^ (1 / q₂) * 3 * (C_cbmo * K_A1 ^ (1 / q₁))) * Z :=
              add_le_add (add_le_add hJ1' hJ2') hJ3'
          _ = ENNReal.ofReal C_in * weightedCBMOENNReal q w b *
                (ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) *
                  (weightedSetMeasure w B_k ^ (1 / q₂) / weightedSetMeasure w lamBk ^ (1 / q₁)) *
                  weightedLpENNReal q₁ w lamBk f) := by
              rw [← add_mul, ← add_mul,
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              dsimp [C_in, Z]
              have hC_eq : ENNReal.ofReal
                  (C_RH' ^ (1 / q₂) * 3 * K_A1 ^ (1 / q + 1 / q₁) +
                    C_RH' ^ (1 / q₂) * 3 * K_A1 ^ (1 / s) +
                    C_RH' ^ (1 / q₂) * 3 * (C_cbmo * K_A1 ^ (1 / q₁))) *
                  ENNReal.ofReal ((Real.log 2)⁻¹ * tildePsiT1 Φ A q q₁ y) =
                  ENNReal.ofReal (C_RH' ^ (1 / q₂) * 3 * (Real.log 2)⁻¹ *
                    (K_A1 ^ (1 / q + 1 / q₁) + K_A1 ^ (1 / s) + C_cbmo * K_A1 ^ (1 / q₁))) *
                  ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                ring
              calc _ = (ENNReal.ofReal (C_RH' ^ (1 / q₂) * 3 * K_A1 ^ (1 / q + 1 / q₁) +
                        C_RH' ^ (1 / q₂) * 3 * K_A1 ^ (1 / s) +
                        C_RH' ^ (1 / q₂) * 3 * (C_cbmo * K_A1 ^ (1 / q₁))) *
                      ENNReal.ofReal ((Real.log 2)⁻¹ * tildePsiT1 Φ A q q₁ y)) *
                      (weightedCBMOENNReal q w b * ((weightedSetMeasure w B_k ^ (1 / q₂) /
                        weightedSetMeasure w lamBk ^ (1 / q₁)) *
                        weightedLpENNReal q₁ w lamBk f)) := by ring
                _ = _ := by
                    rw [hC_eq]
                    ring
      exact hsplit3.trans hsum_le
  refine hmink.trans ((lintegral_mono hpt_y).trans ?_)
  have hr_meas : Measurable (fun y : HeisenbergGroupN n ↦
      matrixKoranyiNorm (A y) * (2 : ℝ) ^ k) :=
    (measurable_matrixKoranyiNorm_comp hA).mul measurable_const
  have hmeas_wball : Measurable (fun R : ℝ ↦
      weightedSetMeasure w (Metric.ball (1 : HeisenbergGroupN n) R)) :=
    Monotone.measurable fun _ _ h ↦ lintegral_mono_set (Metric.ball_subset_ball h)
  have hmeas_lpball : Measurable (fun R : ℝ ↦
      weightedLpENNReal q₁ w (Metric.ball (1 : HeisenbergGroupN n) R) f) :=
    Monotone.measurable fun _ _ h ↦
      ENNReal.rpow_le_rpow (lintegral_mono_set (Metric.ball_subset_ball h)) (by positivity)
  exact (lintegral_const_mul _
    (((Measurable.ennreal_ofReal (measurable_tildePsiT1 hΦ hA q q₁)).mul
      (measurable_const.div ((hmeas_wball.comp hr_meas).pow_const _))).mul
      (hmeas_lpball.comp hr_meas))).le
end InnerCommutatorEstimate
end Papers.arxiv_2002_06785
