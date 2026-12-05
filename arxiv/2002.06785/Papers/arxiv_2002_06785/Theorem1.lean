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

public import Papers.arxiv_2002_06785.InnerBound

/-!
# Weighted Herz Space Estimates for Matrix Hausdorff Commutators (Theorem 3.1)

This module proves Theorem 3.1 of Amna Ajaib and Amjad Hussain, *Weighted CBMO estimates for the
commutators of matrix Hausdorff operator on Heisenberg group* (`arXiv:2002.06785v1`, 2020),
establishing boundedness of the commutator $T^b_{\Phi, A}$ from
$\dot{K}^{\alpha_1, p}_{q_1}(\mathbb{H}^n; w)$ to $\dot{K}^{\alpha_2, p}_{q_2}(\mathbb{H}^n; w)$
for $A_1(\mathbb{H}^n)$ weights $w$ with symbol $b \in C\dot{M}O^q(\mathbb{H}^n; w)$ in both
regimes $1/q_1 + \alpha_1/Q \ge 0$ and $1/q_1 + \alpha_1/Q < 0$.

## Main declarations

- `Papers.arxiv_2002_06785.isReverseHolder_of_lt_criticalIndex`: Any $1 < \delta < r_w$ satisfies
  $w \in RH_\delta(\mathbb{H}^n)$.
- `Papers.arxiv_2002_06785.dyadic_annulus_weightedLp_le_herz`: Single-annulus Herz norm lower
  bound.
- `Papers.arxiv_2002_06785.herz_dyadic_tail_bound`: Geometric tail bound across dyadic annuli
  for $\alpha_1 < 0$.
- `Papers.arxiv_2002_06785.theorem_1_1_part_one`: Theorem 3.1(i) ($1/q_1 + \alpha_1/Q \ge 0$).
- `Papers.arxiv_2002_06785.theorem_1_1_part_two`: Theorem 3.1(ii) ($1/q_1 + \alpha_1/Q < 0$).
- `Papers.arxiv_2002_06785.theorem_1_1`: Combined Theorem 3.1.

## Source correspondence

- `main.tex` (`arXiv:2002.06785v1`), Section 3, Theorem 3.1 (`main.tex:251`–`278`) and Section 3.1,
  Eqs. (3.10)–(3.14) (`main.tex:481`–`514`).
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Metric Set Topology HeisenbergGroupN
open scoped ENNReal NNReal

noncomputable section

namespace Papers.arxiv_2002_06785

/-! ### 1. Reverse Hölder Index and Dyadic Herz Space Bounds -/

section HerzHelpers

/-- Any exponent $1 < \delta < r_w$ (`criticalReverseHolderIndex w`) belongs to the reverse Hölder
class $RH_\delta(\mathbb{H}^n)$ by anti-monotonicity of reverse Hölder exponents. -/
theorem isReverseHolder_of_lt_criticalIndex {n : ℕ}
    {w : HeisenbergGroupN n → ℝ≥0∞} {δ : ℝ}
    (hδ_low : 1 < δ) (hδ_hi : ENNReal.ofReal δ < criticalReverseHolderIndex w) :
    IsReverseHolder (volume : Measure (HeisenbergGroupN n)) δ w := by
  let S : Set ℝ≥0∞ := {u : ℝ≥0∞ | ∃ (r₀ : ℝ), 1 < r₀ ∧ u = ENNReal.ofReal r₀ ∧
    IsReverseHolder (volume : Measure (HeisenbergGroupN n)) r₀ w}
  have hrw_gt : 1 < criticalReverseHolderIndex w := by
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hδ_low)).mpr hδ_low
    exact h1.trans hδ_hi
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : criticalReverseHolderIndex w = 0 := by
      rw [criticalReverseHolderIndex_def]
      change sSup S = 0
      rw [hemp, csSup_empty]
      rfl
    rw [h0] at hrw_gt
    exact not_lt_of_ge zero_le_one hrw_gt
  obtain ⟨u, ⟨r₀, hr₀, rfl, hRH₀⟩, hδ_lt_r₀⟩ := exists_lt_of_lt_csSup hS_ne hδ_hi
  have hδ_le_r₀ : δ ≤ r₀ :=
    (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr₀)).mp hδ_lt_r₀ |>.le
  exact hRH₀.anti_exponent (zero_lt_one.trans hδ_low) hδ_le_r₀

/-- Each dyadic annulus term $w(B_m)^{\alpha/Q} \|f\|_{L^q(E_m; w)}$ is bounded by the
homogeneous weighted Herz norm $\|f\|_{\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)}$ for $p > 0$. -/
theorem dyadic_annulus_weightedLp_le_herz {n : ℕ} {α p q : ℝ} (hp : 0 < p)
    {w : HeisenbergGroupN n → ℝ≥0∞} (f : HeisenbergGroupN n → ℝ) (m : ℤ) :
    weightedSetMeasure w (dyadicBall n m) ^ (α / homDim n) *
        weightedLpENNReal q w (dyadicAnnulus n m) f ≤
      weightedHerzENNReal α p q w f := by
  rw [weightedHerzENNReal_def, ← ENNReal.rpow_le_rpow_iff hp,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hexp : α / homDim n * p = α * p / homDim n := by ring
  rw [hexp]
  exact le_tsum (fun k : ℤ ↦ weightedSetMeasure w (dyadicBall n k) ^ (α * p / homDim n) *
    weightedLpENNReal q w (dyadicAnnulus n k) f ^ p) m

/-- Geometric tail bound across dyadic annuli (Eq. (3.12)): when $\alpha_1 < 0$ and $1 < \delta$,
summing $w(B_{k+j})^{\alpha_1/Q} \|f\|_{L^{q_1}(E_{k+j-m}; w)}$ over $m \in \mathbb{N}$ in
$\ell^p(\mathbb{Z})$ is bounded by $C \|f\|_{\dot{K}^{\alpha_1, p}_{q_1}(\mathbb{H}^n; w)}$. -/
theorem herz_dyadic_tail_bound {n : ℕ} {p q₁ α₁ δ C_P1 : ℝ}
    (hp : 1 ≤ p) (hα₁ : α₁ < 0) (hδ : 1 < δ) (hC_P1 : 0 < C_P1)
    {w : HeisenbergGroupN n → ℝ≥0∞} (f : HeisenbergGroupN n → ℝ) (j : ℤ)
    (hball_ratio : ∀ (k : ℤ) (m : ℕ),
      weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / homDim n) ≤
        ENNReal.ofReal C_P1 * ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (α₁ * (δ - 1) / δ))) *
          weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ / homDim n)) :
    (∑' k : ℤ,
      (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / homDim n) *
        ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (C_P1 * (1 - (2 : ℝ) ^ (α₁ * (δ - 1) / δ))⁻¹) *
        weightedHerzENNReal α₁ p q₁ w f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let q_geo : ℝ := (2 : ℝ) ^ (α₁ * (δ - 1) / δ)
  have hexp_neg : α₁ * (δ - 1) / δ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hα₁ (sub_pos.mpr hδ)) (zero_lt_one.trans hδ)
  have hq_pos : 0 < q_geo := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q_geo < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp_neg
  have hgeom_summable : Summable (fun m : ℕ ↦ q_geo ^ m) :=
    summable_geometric_of_lt_one hq_pos.le hq_lt1
  have hgeom_sum : ∑' m : ℕ, q_geo ^ m = (1 - q_geo)⁻¹ :=
    tsum_geometric_of_lt_one hq_pos.le hq_lt1
  let G : ℤ → ℕ → ℝ≥0∞ := fun k m ↦
    weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / homDim n) *
      weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f
  have hrew_k : ∀ k : ℤ,
      weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / homDim n) *
        ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f =
      ∫⁻ m : ℕ, G k m ∂Measure.count := fun k ↦ by
    rw [lintegral_count, ← ENNReal.tsum_mul_left]
  simp_rw [hrew_k]
  calc (∑' k : ℤ, (∫⁻ m : ℕ, G k m ∂Measure.count) ^ p) ^ (1 / p)
    _ ≤ ∫⁻ m : ℕ, (∑' k : ℤ, G k m ^ p) ^ (1 / p) ∂Measure.count :=
        tsum_lintegral_rpow_le (ν := Measure.count) hp fun _ ↦ measurable_of_countable _
    _ = ∑' m : ℕ, (∑' k : ℤ, G k m ^ p) ^ (1 / p) := lintegral_count _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (C_P1 * q_geo ^ m) * weightedHerzENNReal α₁ p q₁ w f := by
        refine tsum_le_tsum fun m ↦ ?_
        have hq_m_eq : (2 : ℝ) ^ ((m : ℝ) * (α₁ * (δ - 1) / δ)) = q_geo ^ m := by
          dsimp [q_geo]
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
        have hterm_k : ∀ k : ℤ, G k m ^ p ≤
            ENNReal.ofReal (C_P1 * q_geo ^ m) ^ p *
              (weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ * p / homDim n) *
                weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f ^ p) := by
          intro k
          have h1 : G k m ≤ ENNReal.ofReal (C_P1 * q_geo ^ m) *
              (weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ / homDim n) *
                weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by
            dsimp [G]
            calc weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / homDim n) *
                  weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f
              _ ≤ (ENNReal.ofReal C_P1 * ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (α₁ * (δ - 1) / δ))) *
                    weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ / homDim n)) *
                    weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f :=
                  mul_le_mul_left (hball_ratio k m) _
              _ = ENNReal.ofReal (C_P1 * q_geo ^ m) *
                    (weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ / homDim n) *
                      weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by
                  rw [hq_m_eq, ENNReal.ofReal_mul hC_P1.le]
                  ring
          calc G k m ^ p
            _ ≤ (ENNReal.ofReal (C_P1 * q_geo ^ m) *
                  (weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ / homDim n) *
                    weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f)) ^ p :=
                ENNReal.rpow_le_rpow h1 hp_pos.le
            _ = ENNReal.ofReal (C_P1 * q_geo ^ m) ^ p *
                  ((weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ / homDim n)) ^ p *
                    weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f ^ p) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
                  ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
            _ = _ := by
                rw [← ENNReal.rpow_mul]
                have hexp : α₁ / homDim n * p = α₁ * p / homDim n := by ring
                rw [hexp]
        calc (∑' k : ℤ, G k m ^ p) ^ (1 / p)
          _ ≤ (∑' k : ℤ, ENNReal.ofReal (C_P1 * q_geo ^ m) ^ p *
                (weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ * p / homDim n) *
                  weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f ^ p)) ^ (1 / p) :=
              ENNReal.rpow_le_rpow (tsum_le_tsum hterm_k) (by positivity)
          _ = ENNReal.ofReal (C_P1 * q_geo ^ m) *
                (∑' k : ℤ, weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^
                    (α₁ * p / homDim n) *
                  weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f ^ p) ^ (1 / p) := by
              rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
          _ = ENNReal.ofReal (C_P1 * q_geo ^ m) * weightedHerzENNReal α₁ p q₁ w f := by
              congr 1
              rw [weightedHerzENNReal_def]
              congr 1
              simp_rw [add_sub_assoc]
              exact (Equiv.addRight (j - (m : ℤ))).tsum_eq fun i ↦
                weightedSetMeasure w (dyadicBall n i) ^ (α₁ * p / homDim n) *
                  weightedLpENNReal q₁ w (dyadicAnnulus n i) f ^ p
    _ = (∑' m : ℕ, ENNReal.ofReal (C_P1 * q_geo ^ m)) * weightedHerzENNReal α₁ p q₁ w f :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (C_P1 * (1 - q_geo)⁻¹) * weightedHerzENNReal α₁ p q₁ w f := by
        congr 1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
          (hgeom_summable.mul_left C_P1), tsum_mul_left, hgeom_sum]

end HerzHelpers

/-! ### 2. Dyadic Ball Weight Ratios and Main Theorem 3.1 -/

section MainTheorem1

private lemma dyadicBall_weight_ratios {n : ℕ} {δ : ℝ} (hδ : 1 < δ)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptOne volume w)
    {C_RH : ℝ≥0} (hw_RH : IsReverseHolderWith volume δ C_RH w) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (k j : ℤ), j ≤ 0 →
        ENNReal.ofReal C₁ * ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * homDim n)) ≤
          weightedSetMeasure w (dyadicBall n (k + j)) / weightedSetMeasure w (dyadicBall n k) ∧
        weightedSetMeasure w (dyadicBall n (k + j)) / weightedSetMeasure w (dyadicBall n k) ≤
          ENNReal.ofReal C₂ *
            ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * homDim n * ((δ - 1) / δ)))) ∧
      (∀ (k j : ℤ), 0 ≤ j →
        ENNReal.ofReal C₁ * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * homDim n)) ≤
          weightedSetMeasure w (dyadicBall n k) / weightedSetMeasure w (dyadicBall n (k + j)) ∧
        weightedSetMeasure w (dyadicBall n k) / weightedSetMeasure w (dyadicBall n (k + j)) ≤
          ENNReal.ofReal C₂ *
            ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * homDim n * ((δ - 1) / δ)))) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hP1⟩ := proposition_P1_one hδ hw hw_RH
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have hQ_pos : 0 < homDim n := homDim_pos n
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, ?_⟩
  · intro k j hj
    have hsub : dyadicBall n (k + j) ⊆ dyadicBall n k := by
      intro x hx
      rw [mem_dyadicBall_iff] at hx ⊢
      exact hx.trans_le (zpow_le_zpow_right₀ one_le_two (by omega))
    obtain ⟨hlo, hhi⟩ := hP1 1 (zpow_pos (by norm_num) k) (measurableSet_dyadicBall n (k + j)) hsub
    simp only [dyadicBall_def] at hlo hhi ⊢
    have hvol : volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))) /
        volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)) =
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * homDim n)) := by
      have h1 : volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)) /
          volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))) =
          ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * homDim n)) := volume_dyadicBall_div n k j
      rw [ENNReal.div_eq_inv_mul] at h1 ⊢
      rw [mul_comm (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))))⁻¹] at h1
      have hpos1 : 0 < volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)) :=
        volume_ball_pos 1 (by positivity)
      have htop1 : volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)) ≠ ⊤ :=
        (volume_ball_lt_top 1 _).ne
      have hpos2 : 0 < volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))) :=
        volume_ball_pos 1 (by positivity)
      have htop2 : volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))) ≠ ⊤ :=
        (volume_ball_lt_top 1 _).ne
      have hprod : (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))) *
          (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)))⁻¹) *
          (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)) *
          (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))))⁻¹) = 1 := by
        calc (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))) *
              (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)))⁻¹) *
              (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)) *
              (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))))⁻¹)
          _ = (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))) *
                (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))))⁻¹) *
                (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)) *
                (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)))⁻¹) := by ring
          _ = 1 * 1 := by
              rw [ENNReal.mul_inv_cancel hpos2.ne' htop2, ENNReal.mul_inv_cancel hpos1.ne' htop1]
          _ = 1 := mul_one 1
      rw [h1] at hprod
      have hinv_eq : (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * homDim n)))⁻¹ =
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * homDim n)) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
          ← Real.rpow_neg zero_le_two]
        congr 2
        ring
      calc (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)))⁻¹ *
            volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j)))
        _ = (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))) *
              (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)))⁻¹) * 1 := by ring
        _ = (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))) *
              (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)))⁻¹) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * homDim n)) *
                ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * homDim n))) := by
            rw [← hinv_eq, ENNReal.mul_inv_cancel
              (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)).ne'
              ENNReal.ofReal_ne_top]
        _ = ((volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ (k + j))) *
              (volume (Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)))⁻¹) *
              ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * homDim n))) *
              ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * homDim n)) := by ring
        _ = 1 * ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * homDim n)) := by rw [hprod]
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * homDim n)) := one_mul _
    rw [hvol] at hlo hhi
    refine ⟨hlo, ?_⟩
    refine hhi.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_two _) (by positivity),
      ← Real.rpow_mul zero_le_two, mul_assoc]
  · intro k j hj
    have hsub : dyadicBall n k ⊆ dyadicBall n (k + j) := by
      intro x hx
      rw [mem_dyadicBall_iff] at hx ⊢
      exact hx.trans_le (zpow_le_zpow_right₀ one_le_two (by omega))
    obtain ⟨hlo, hhi⟩ := hP1 1 (zpow_pos (by norm_num) (k + j))
      (measurableSet_dyadicBall n k) hsub
    change ENNReal.ofReal C₁ *
        (volume (dyadicBall n k) / volume (dyadicBall n (k + j))) ≤
      weightedSetMeasure w (dyadicBall n k) /
        weightedSetMeasure w (dyadicBall n (k + j)) at hlo
    change weightedSetMeasure w (dyadicBall n k) /
        weightedSetMeasure w (dyadicBall n (k + j)) ≤
      ENNReal.ofReal C₂ *
        (volume (dyadicBall n k) / volume (dyadicBall n (k + j))) ^ ((δ - 1) / δ) at hhi
    rw [volume_dyadicBall_div n k j] at hlo hhi
    refine ⟨hlo, ?_⟩
    refine hhi.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_two _) (by positivity),
      ← Real.rpow_mul zero_le_two, mul_assoc]

private def t1BranchIntegrand {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ α₁ δ : ℝ) (isCase1 : Bool) (y : HeisenbergGroupN n) : ℝ :=
  if isCase1 then kernelT1Case1 Φ A q q₁ α₁ δ y else kernelT1Case2 Φ A q q₁ α₁ δ y

private theorem theorem_1_1_unified {n : ℕ} {p q q₁ q₂ s : ℝ}
    (hp : 1 ≤ p) (hq : 1 < q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₂s : q₂ < s)
    (hs : 1 / s = 1 / q₁ + 1 / q)
    {α₁ α₂ : ℝ} (hα₁_neg : α₁ < 0)
    (hα : α₁ / homDim n + 1 / q₁ = α₂ / homDim n + 1 / q₂)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptOne volume w)
    (hs_gt : ENNReal.ofReal (s / (s - q₂)) < criticalReverseHolderIndex w)
    (isCase1 : Bool)
    (hbranch : if isCase1 then 0 ≤ 1 / q₁ + α₁ / homDim n else 1 / q₁ + α₁ / homDim n < 0)
    {δ : ℝ} (hδ_low : 1 < δ) (hδ_hi : ENNReal.ofReal δ < criticalReverseHolderIndex w) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Φ : HeisenbergGroupN n → ℝ}
        {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
        {b f : HeisenbergGroupN n → ℝ},
        Measurable Φ →
        (∀ i j, Measurable (fun y ↦ A y i j)) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → (A y).det ≠ 0) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)) →
        Measurable b →
        (∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R) volume) →
        Measurable f →
        weightedHerzENNReal α₂ p q₂ w (matrixHausdorffCommutator Φ A b f) ≤
          ENNReal.ofReal C *
            (∫⁻ y : HeisenbergGroupN n,
              ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y)) *
            weightedCBMOENNReal q w b *
            weightedHerzENNReal α₁ p q₁ w f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  have hQ_pos : 0 < homDim n := homDim_pos n
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ_low
  obtain ⟨r, C_RH, hr, _, hs_eq, hw_RH⟩ :=
    exists_reverseHolder_exponent hq₂ hq₂s hs_gt
  obtain ⟨C_in, hC_in, hinner⟩ :=
    inner_commutator_bound hq hq₁ hq₂ hq₂s hs hr hs_eq hw hw_RH
  obtain ⟨_, _, C_RH_δ, hRH_δ⟩ := isReverseHolder_of_lt_criticalIndex hδ_low hδ_hi
  obtain ⟨C₁, C₂, hC₁, hC₂, hrat_le0, hrat_ge0⟩ :=
    dyadicBall_weight_ratios hδ_low hw hRH_δ
  let Q : ℝ := homDim n
  let γ : ℝ := α₁ / Q + 1 / q₁
  have hγ_eq : α₂ / Q + 1 / q₂ = γ := hα.symm
  -- Doubling constant `C_doub` from `B_{k+j-1} ⊆ B_{k+j}`: `w(B_{k+j}) ≤ C_doub * w(B_{k+j-1})`
  let C_doub : ℝ := C₁⁻¹ * (2 : ℝ) ^ Q
  have hC_doub : 0 < C_doub := by
    dsimp [C_doub]
    positivity
  have hdoub_step : ∀ m : ℤ,
      (weightedSetMeasure w (dyadicBall n (m - 1)))⁻¹ ≤
        ENNReal.ofReal C_doub * (weightedSetMeasure w (dyadicBall n m))⁻¹ := by
    intro m
    have h1 := (hrat_le0 m (-1) (by omega)).1
    have hpos_m : 0 < weightedSetMeasure w (dyadicBall n m) :=
      IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity)
    have htop_m : weightedSetMeasure w (dyadicBall n m) < ⊤ :=
      IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)
    have hpos_m1 : 0 < weightedSetMeasure w (dyadicBall n (m - 1)) :=
      IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity)
    have htop_m1 : weightedSetMeasure w (dyadicBall n (m - 1)) < ⊤ :=
      IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)
    have h2 : ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-Q)) * weightedSetMeasure w (dyadicBall n m) ≤
        weightedSetMeasure w (dyadicBall n (m - 1)) := by
      have hm1 : m + (-1 : ℤ) = m - 1 := by ring
      rw [hm1, ENNReal.div_eq_inv_mul] at h1
      have hmul := mul_le_mul_right h1 (weightedSetMeasure w (dyadicBall n m))
      rw [← mul_assoc _ (weightedSetMeasure w (dyadicBall n m))⁻¹,
        ENNReal.mul_inv_cancel hpos_m.ne' htop_m.ne, one_mul] at hmul
      calc ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-Q)) * weightedSetMeasure w (dyadicBall n m)
        _ = weightedSetMeasure w (dyadicBall n m) *
              (ENNReal.ofReal C₁ * ENNReal.ofReal ((2 : ℝ) ^ ((-1 : ℤ) * homDim n))) := by
            rw [mul_comm, ENNReal.ofReal_mul hC₁.le]
            dsimp [Q]
            simp
        _ ≤ weightedSetMeasure w (dyadicBall n (m - 1)) := hmul
    have hC_cancel : ENNReal.ofReal C_doub * ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-Q)) = 1 := by
      rw [← ENNReal.ofReal_mul hC_doub.le, ← ENNReal.ofReal_one]
      congr 1
      dsimp [C_doub]
      rw [Real.rpow_neg zero_le_two]
      field_simp [hC₁.ne']
    calc (weightedSetMeasure w (dyadicBall n (m - 1)))⁻¹
      _ = (weightedSetMeasure w (dyadicBall n (m - 1)))⁻¹ * 1 := (mul_one _).symm
      _ ≤ (weightedSetMeasure w (dyadicBall n (m - 1)))⁻¹ *
            (ENNReal.ofReal C_doub * (weightedSetMeasure w (dyadicBall n m))⁻¹ *
              weightedSetMeasure w (dyadicBall n (m - 1))) := by
          refine mul_le_mul_right ?_ _
          calc (1 : ℝ≥0∞)
            _ = (ENNReal.ofReal C_doub * ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-Q))) *
                  ((weightedSetMeasure w (dyadicBall n m))⁻¹ *
                    weightedSetMeasure w (dyadicBall n m)) := by
                rw [hC_cancel, ENNReal.inv_mul_cancel hpos_m.ne' htop_m.ne, mul_one]
            _ = ENNReal.ofReal C_doub * (weightedSetMeasure w (dyadicBall n m))⁻¹ *
                  (ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-Q)) *
                    weightedSetMeasure w (dyadicBall n m)) := by ring
            _ ≤ ENNReal.ofReal C_doub * (weightedSetMeasure w (dyadicBall n m))⁻¹ *
                  weightedSetMeasure w (dyadicBall n (m - 1)) := mul_le_mul_right h2 _
      _ = ENNReal.ofReal C_doub * (weightedSetMeasure w (dyadicBall n m))⁻¹ *
            ((weightedSetMeasure w (dyadicBall n (m - 1)))⁻¹ *
              weightedSetMeasure w (dyadicBall n (m - 1))) := by ring
      _ = ENNReal.ofReal C_doub * (weightedSetMeasure w (dyadicBall n m))⁻¹ := by
          rw [ENNReal.inv_mul_cancel hpos_m1.ne' htop_m1.ne, mul_one]
  have hrpow_nonpos : ∀ {u v : ℝ≥0∞} {z : ℝ}, z ≤ 0 → u ≤ v → v ^ z ≤ u ^ z := by
    intro u v z hz huv
    have h1 : v ^ (-(-z)) = (v ^ (-z))⁻¹ := ENNReal.rpow_neg v (-z)
    have h2 : u ^ (-(-z)) = (u ^ (-z))⁻¹ := ENNReal.rpow_neg u (-z)
    rw [← neg_neg z, h1, h2]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow huv (neg_nonneg.mpr hz))
  have henn_div_rpow : ∀ {u v : ℝ≥0∞} (z : ℝ), 0 < v → v < ⊤ → (u / v) ^ z = u ^ z / v ^ z := by
    intro u v z hv0 hvt
    rw [div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.inv_rpow]
    by_cases hz : 0 ≤ z
    · exact ENNReal.mul_rpow_of_nonneg u v⁻¹ hz
    · push Not at hz
      have hvinv0 : v⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hvt.ne
      have hvinvt : v⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hv0.ne'
      by_cases hu0 : u = 0
      · have hvr0 : v⁻¹ ^ z ≠ 0 := mt ENNReal.rpow_eq_zero_iff.mp (by simp [hvinv0, hvinvt])
        simp [hu0, hz, hvr0]
      · by_cases hut : u = ⊤
        · simp [hut, hz, hvinv0]
        · rw [← neg_neg z, ENNReal.rpow_neg (u * v⁻¹) (-z), ENNReal.rpow_neg u (-z),
            ENNReal.rpow_neg v⁻¹ (-z),
            ENNReal.mul_rpow_of_nonneg u v⁻¹ (neg_nonneg.mpr hz.le),
            ENNReal.mul_inv (.inl (mt ENNReal.rpow_eq_zero_iff.mp (by simp [hu0, hut])))
              (.inl (mt ENNReal.rpow_eq_top_iff.mp (by simp [hu0, hut])))]
  -- Tail constant `C_P1` from `(w(B_{k+j}) / w(B_{k+j-m})) ^ (α₁ / Q) ≤ C_P1 * 2 ^ (...)`
  let C_P1 : ℝ := C₂⁻¹ ^ (α₁ / Q)
  have hC_P1 : 0 < C_P1 := by
    dsimp [C_P1]
    positivity
  have htail_ratio : ∀ (j k : ℤ) (m : ℕ),
      weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) ≤
        ENNReal.ofReal C_P1 * ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (α₁ * (δ - 1) / δ))) *
          weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ / Q) := by
    intro j k m
    have h1 := (hrat_le0 (k + j) (-(m : ℤ)) (by omega)).2
    have hidx : k + j + -(m : ℤ) = k + j - (m : ℤ) := by ring
    rw [hidx] at h1
    have hpos_a : 0 < weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) :=
      IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity)
    have htop_a : weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) < ⊤ :=
      IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)
    have hpos_b : 0 < weightedSetMeasure w (dyadicBall n (k + j)) :=
      IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity)
    have htop_b : weightedSetMeasure w (dyadicBall n (k + j)) < ⊤ :=
      IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)
    have hhi_inv : ENNReal.ofReal (C₂⁻¹ * (2 : ℝ) ^ ((m : ℝ) * Q * ((δ - 1) / δ))) ≤
        weightedSetMeasure w (dyadicBall n (k + j)) /
          weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) := by
      rw [ENNReal.le_div_iff_mul_le (.inl hpos_a.ne') (.inl htop_a.ne)]
      rw [ENNReal.div_eq_inv_mul] at h1
      have hmul := mul_le_mul_left h1 (weightedSetMeasure w (dyadicBall n (k + j)))
      rw [mul_right_comm, ENNReal.inv_mul_cancel hpos_b.ne' htop_b.ne, one_mul] at hmul
      calc ENNReal.ofReal (C₂⁻¹ * (2 : ℝ) ^ ((m : ℝ) * Q * ((δ - 1) / δ))) *
            weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ)))
        _ ≤ ENNReal.ofReal (C₂⁻¹ * (2 : ℝ) ^ ((m : ℝ) * Q * ((δ - 1) / δ))) *
              (ENNReal.ofReal C₂ *
                ENNReal.ofReal ((2 : ℝ) ^ (((-(m : ℤ) : ℤ) : ℝ) * homDim n * ((δ - 1) / δ))) *
                weightedSetMeasure w (dyadicBall n (k + j))) := mul_le_mul_right hmul _
        _ = (ENNReal.ofReal (C₂⁻¹ * (2 : ℝ) ^ ((m : ℝ) * Q * ((δ - 1) / δ))) *
              ENNReal.ofReal (C₂ *
                (2 : ℝ) ^ (((-(m : ℤ) : ℤ) : ℝ) * Q * ((δ - 1) / δ)))) *
              weightedSetMeasure w (dyadicBall n (k + j)) := by
            rw [ENNReal.ofReal_mul hC₂.le]
            dsimp [Q]
            ring
        _ = 1 * weightedSetMeasure w (dyadicBall n (k + j)) := by
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
            congr 1
            have hexp : (((-(m : ℤ) : ℤ) : ℝ) * Q * ((δ - 1) / δ)) =
                -((m : ℝ) * Q * ((δ - 1) / δ)) := by
                  push_cast
                  ring
            rw [hexp, Real.rpow_neg zero_le_two]
            field_simp [hC₂.ne']
        _ = weightedSetMeasure w (dyadicBall n (k + j)) := one_mul _
    have hpow_neg := hrpow_nonpos
      (div_nonpos_of_nonpos_of_nonneg hα₁_neg.le hQ_pos.le) hhi_inv
    have ha_pow_ne0 : weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ / Q) ≠ 0 := by
      rw [ne_eq, ENNReal.rpow_eq_zero_iff]
      simp [hpos_a.ne', htop_a.ne]
    have ha_pow_net : weightedSetMeasure w (dyadicBall n (k + j - (m : ℤ))) ^ (α₁ / Q) ≠ ⊤ := by
      rw [ne_eq, ENNReal.rpow_eq_top_iff]
      simp [hpos_a.ne', htop_a.ne]
    rw [henn_div_rpow _ hpos_a htop_a,
      ENNReal.div_le_iff_le_mul (.inl ha_pow_ne0) (.inl ha_pow_net)] at hpow_neg
    refine hpow_neg.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity),
      Real.mul_rpow (inv_nonneg.mpr hC₂.le) (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_mul zero_le_two, ENNReal.ofReal_mul (by positivity)]
    have hexp : (m : ℝ) * Q * ((δ - 1) / δ) * (α₁ / Q) =
        (m : ℝ) * (α₁ * (δ - 1) / δ) := by
      dsimp [Q]
      field_simp [hQ_pos.ne']
    rw [hexp]
  -- Unified ball weight ratio `(w(B_k) / w(B_{k+j})) ^ γ` for both branches
  -- (Eqs. (3.13)–(3.14))
  let C_ratio : ℝ := max (max (C₁⁻¹ ^ γ) (C₂ ^ γ)) (max (C₂⁻¹ ^ γ) (C₁ ^ γ))
  have hC_ratio : 0 < C_ratio := by
    have : 0 < C₁⁻¹ ^ γ := by positivity
    exact this.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  let psiExp : ℤ → ℝ := fun j ↦
    if isCase1 then
      if j ≤ 0 then -(j : ℝ) * Q * γ else -(j : ℝ) * Q * γ * ((δ - 1) / δ)
    else
      if j ≤ 0 then -(j : ℝ) * Q * γ * ((δ - 1) / δ) else -(j : ℝ) * Q * γ
  have hinv_div : ∀ {u v : ℝ≥0∞} (c : ℝ), 0 < u → u < ⊤ → 0 < v → v < ⊤ → 0 < c →
      ENNReal.ofReal c ≤ v / u → u / v ≤ ENNReal.ofReal c⁻¹ := by
    intro u v c hu0 hut hv0 hvt hc hle
    rw [ENNReal.div_le_iff_le_mul (.inl hv0.ne') (.inl hvt.ne)]
    rw [ENNReal.le_div_iff_mul_le (.inl hu0.ne') (.inl hut.ne)] at hle
    have hmul := mul_le_mul_right hle (ENNReal.ofReal c⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  have hdiv_inv : ∀ {u v : ℝ≥0∞} (c : ℝ), 0 < u → u < ⊤ → 0 < v → v < ⊤ → 0 < c →
      u / v ≤ ENNReal.ofReal c → ENNReal.ofReal c⁻¹ ≤ v / u := by
    intro u v c hu0 hut hv0 hvt hc hle
    rw [ENNReal.le_div_iff_mul_le (.inl hu0.ne') (.inl hut.ne)]
    rw [ENNReal.div_le_iff_le_mul (.inl hv0.ne') (.inl hvt.ne)] at hle
    have hmul := mul_le_mul_right hle (ENNReal.ofReal c⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  have hz_ratio : ∀ (k j : ℤ),
      (weightedSetMeasure w (dyadicBall n k) /
          weightedSetMeasure w (dyadicBall n (k + j))) ^ γ ≤
        ENNReal.ofReal (C_ratio * (2 : ℝ) ^ psiExp j) := by
    intro k j
    have hpos_k : 0 < weightedSetMeasure w (dyadicBall n k) :=
      IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity)
    have htop_k : weightedSetMeasure w (dyadicBall n k) < ⊤ :=
      IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)
    have hpos_kj : 0 < weightedSetMeasure w (dyadicBall n (k + j)) :=
      IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity)
    have htop_kj : weightedSetMeasure w (dyadicBall n (k + j)) < ⊤ :=
      IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)
    cases isCase1
    · -- `isCase1 = false`: `γ < 0`
      have hγ_neg : γ < 0 := by simpa [γ, Q, add_comm] using hbranch
      by_cases hj : j ≤ 0
      · have hhi := (hrat_le0 k j hj).2
        rw [← ENNReal.ofReal_mul hC₂.le] at hhi
        have hlo_inv : ENNReal.ofReal (C₂⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * Q * ((δ - 1) / δ))) ≤
            weightedSetMeasure w (dyadicBall n k) /
              weightedSetMeasure w (dyadicBall n (k + j)) := by
          have h1 := hdiv_inv _ hpos_kj htop_kj hpos_k htop_k (by positivity) hhi
          have hinv_c : (C₂ * (2 : ℝ) ^ ((j : ℝ) * Q * ((δ - 1) / δ)))⁻¹ =
              C₂⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * Q * ((δ - 1) / δ)) := by
            rw [mul_inv, ← Real.rpow_neg zero_le_two]
            congr 2
            ring
          rwa [hinv_c] at h1
        refine (hrpow_nonpos hγ_neg.le hlo_inv).trans ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          Real.mul_rpow (inv_nonneg.mpr hC₂.le) (Real.rpow_nonneg zero_le_two _),
          ← Real.rpow_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : psiExp j = -(j : ℝ) * Q * ((δ - 1) / δ) * γ := by
          simp [psiExp, hj]
          ring
        rw [hexp]
        exact mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg zero_le_two _)
      · have hlo := (hrat_ge0 k j (by omega)).1
        rw [← ENNReal.ofReal_mul hC₁.le] at hlo
        refine (hrpow_nonpos hγ_neg.le hlo).trans ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          Real.mul_rpow hC₁.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : psiExp j = -(j : ℝ) * Q * γ := by simp [psiExp, hj]
        rw [hexp]
        exact mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg zero_le_two _)
    · -- `isCase1 = true`: `0 ≤ γ`
      have hγ_nonneg : 0 ≤ γ := by simpa [γ, Q, add_comm] using hbranch
      by_cases hj : j ≤ 0
      · have hlo := (hrat_le0 k j hj).1
        rw [← ENNReal.ofReal_mul hC₁.le] at hlo
        have hhi_inv := hinv_div _ hpos_k htop_k hpos_kj htop_kj (by positivity) hlo
        have hinv_c : (C₁ * (2 : ℝ) ^ ((j : ℝ) * Q))⁻¹ =
            C₁⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * Q) := by
          rw [mul_inv, ← Real.rpow_neg zero_le_two]
          congr 2
          ring
        rw [hinv_c] at hhi_inv
        refine (ENNReal.rpow_le_rpow hhi_inv hγ_nonneg).trans ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          Real.mul_rpow (inv_nonneg.mpr hC₁.le) (Real.rpow_nonneg zero_le_two _),
          ← Real.rpow_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : psiExp j = -(j : ℝ) * Q * γ := by simp [psiExp, hj]
        rw [hexp]
        exact mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (Real.rpow_nonneg zero_le_two _)
      · have hhi := (hrat_ge0 k j (by omega)).2
        rw [← ENNReal.ofReal_mul hC₂.le] at hhi
        refine (ENNReal.rpow_le_rpow hhi hγ_nonneg).trans ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          Real.mul_rpow hC₂.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : -(j : ℝ) * Q * ((δ - 1) / δ) * γ = psiExp j := by
          simp [psiExp, hj]
          ring
        rw [hexp]
        exact mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (Real.rpow_nonneg zero_le_two _)
  -- Kernel comparison on `{y : 2 ^ (j - 1) < ‖A y‖ ≤ 2 ^ j}`
  let C_ker : ℝ := 1 + (2 : ℝ) ^ (Q * |γ|) + (2 : ℝ) ^ (Q * |γ| * ((δ - 1) / δ))
  have hC_ker : 0 < C_ker := by
    dsimp [C_ker]
    positivity
  have hker_bound : ∀ (Φ : HeisenbergGroupN n → ℝ)
      (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
      (j : ℤ) (y : HeisenbergGroupN n),
      (2 : ℝ) ^ (j - 1) < matrixKoranyiNorm (A y) →
      matrixKoranyiNorm (A y) ≤ (2 : ℝ) ^ j →
      tildePsiT1 Φ A q q₁ y * (2 : ℝ) ^ psiExp j ≤
        C_ker * t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y := by
    intro Φ A j y hnA_lo hnA_hi
    have hnA_pos : 0 < matrixKoranyiNorm (A y) := lt_trans (zpow_pos zero_lt_two _) hnA_lo
    let nA : ℝ := matrixKoranyiNorm (A y)
    let detInv : ℝ := |(A y)⁻¹.det|
    let logF : ℝ := if nA < 1 then Real.log (2 / nA) else Real.log (2 * nA)
    have hlogF_nonneg : 0 ≤ logF := by
      dsimp [logF]
      split_ifs with hlt
      · exact Real.log_nonneg ((one_le_div hnA_pos).mpr (by linarith))
      · exact Real.log_nonneg (by linarith)
    let pref : ℝ := (|Φ y| / koranyiNorm y ^ Q) *
      (1 + detInv ^ (1 / q) * nA ^ (Q / q)) * detInv ^ (1 / q₁) * logF
    have hpref_nonneg : 0 ≤ pref := by
      dsimp [pref]
      have : 0 ≤ koranyiNorm y ^ Q := Real.rpow_nonneg (koranyiNorm_nonneg y) _
      positivity
    have htilde_eq : tildePsiT1 Φ A q q₁ y = pref * nA ^ (Q / q₁) := by
      rw [tildePsiT1_def]
      by_cases hphi : Φ y = 0
      · dsimp only [pref]
        simp [hphi]
      · dsimp only [pref, nA, detInv, logF, Q]
        simp only [hphi, ↓reduceIte]
        split_ifs
        · ring
        · ring
    -- Reduce to comparing `nA ^ (Q / q₁) * 2 ^ psiExp j` against `C_ker * nA ^ e`
    have hpow_cmp : ∀ (e : ℝ),
        |Q / q₁ - e| ≤ Q * |γ| →
        ((j ≤ -1 ∨ 1 ≤ j) → (Q / q₁ - e) * (j : ℝ) + psiExp j = 0) →
        nA ^ (Q / q₁) * (2 : ℝ) ^ psiExp j ≤ C_ker * nA ^ e := by
      intro e habs_e hcancel_e
      have hfactor : nA ^ (Q / q₁) = nA ^ (Q / q₁ - e) * nA ^ e := by
        rw [← Real.rpow_add hnA_pos]
        congr 1
        ring
      rw [hfactor]
      have hassoc : (nA ^ (Q / q₁ - e) * nA ^ e) * (2 : ℝ) ^ psiExp j =
          (nA ^ (Q / q₁ - e) * (2 : ℝ) ^ psiExp j) * nA ^ e := by ring
      rw [hassoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnA_pos.le _)
      by_cases hj0 : j = 0
      · subst hj0
        have hpsi0 : psiExp 0 = 0 := by simp [psiExp]
        rw [hpsi0, Real.rpow_zero, mul_one]
        by_cases he0 : 0 ≤ Q / q₁ - e
        · calc nA ^ (Q / q₁ - e) ≤ (1 : ℝ) ^ (Q / q₁ - e) :=
                Real.rpow_le_rpow hnA_pos.le (by simpa using hnA_hi) he0
            _ = 1 := Real.one_rpow _
            _ ≤ C_ker := by
              dsimp [C_ker]
              linarith [Real.rpow_pos_of_pos zero_lt_two (Q * |γ|),
                Real.rpow_pos_of_pos zero_lt_two (Q * |γ| * ((δ - 1) / δ))]
        · push Not at he0
          have hnA_half : (2 : ℝ) ^ (-1 : ℤ) ≤ nA := by simpa using hnA_lo.le
          calc nA ^ (Q / q₁ - e) ≤ ((2 : ℝ) ^ (-1 : ℤ)) ^ (Q / q₁ - e) :=
                Real.rpow_le_rpow_of_nonpos (zpow_pos zero_lt_two _) hnA_half he0.le
            _ = (2 : ℝ) ^ (-(Q / q₁ - e)) := by
                rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
                congr 1
                norm_num
            _ ≤ (2 : ℝ) ^ (Q * |γ|) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two
                  ((neg_le_abs _).trans habs_e)
            _ ≤ C_ker := by
                have hpos_r := Real.rpow_pos_of_pos zero_lt_two (Q * |γ| * ((δ - 1) / δ))
                dsimp [C_ker]
                linarith
      · have hj_ne0 : j ≤ -1 ∨ 1 ≤ j := by omega
        by_cases he0 : 0 ≤ Q / q₁ - e
        · calc nA ^ (Q / q₁ - e) * (2 : ℝ) ^ psiExp j
            _ ≤ ((2 : ℝ) ^ j) ^ (Q / q₁ - e) * (2 : ℝ) ^ psiExp j :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnA_pos.le hnA_hi he0)
                  (Real.rpow_nonneg zero_le_two _)
            _ = (2 : ℝ) ^ ((Q / q₁ - e) * (j : ℝ) + psiExp j) := by
                rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two,
                  ← Real.rpow_add zero_lt_two]
                congr 1
                ring
            _ = 1 := by rw [hcancel_e hj_ne0, Real.rpow_zero]
            _ ≤ C_ker := by
              dsimp [C_ker]
              linarith [Real.rpow_pos_of_pos zero_lt_two (Q * |γ|),
                Real.rpow_pos_of_pos zero_lt_two (Q * |γ| * ((δ - 1) / δ))]
        · push Not at he0
          calc nA ^ (Q / q₁ - e) * (2 : ℝ) ^ psiExp j
            _ ≤ ((2 : ℝ) ^ (j - 1)) ^ (Q / q₁ - e) * (2 : ℝ) ^ psiExp j :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos (zpow_pos zero_lt_two _) hnA_lo.le he0.le)
                  (Real.rpow_nonneg zero_le_two _)
            _ = (2 : ℝ) ^ ((Q / q₁ - e) * ((j : ℝ) - 1) + psiExp j) := by
                rw [← Real.rpow_intCast, Int.cast_sub, Int.cast_one,
                  ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
                congr 1
                ring
            _ = (2 : ℝ) ^ (-(Q / q₁ - e)) := by
                congr 1
                linarith [hcancel_e hj_ne0]
            _ ≤ (2 : ℝ) ^ (Q * |γ|) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two ((neg_le_abs _).trans habs_e)
            _ ≤ C_ker := by
                have hpos_r := Real.rpow_pos_of_pos zero_lt_two (Q * |γ| * ((δ - 1) / δ))
                dsimp [C_ker]
                linarith
    have hQγ_eq : Q * γ = Q / q₁ + α₁ := by
      dsimp [γ, Q]
      field_simp [hQ_pos.ne']
      ring
    have hδ_frac : 0 ≤ (δ - 1) / δ ∧ (δ - 1) / δ ≤ 1 := by
      refine ⟨div_nonneg (by linarith) hδ_pos.le, ?_⟩
      rw [div_le_one hδ_pos]
      linarith
    have habs_e1 : |Q / q₁ - (-α₁)| ≤ Q * |γ| := by
      have : Q / q₁ - (-α₁) = Q * γ := by linarith [hQγ_eq]
      rw [this, abs_mul, abs_of_pos hQ_pos]
    have habs_e2 : |Q / q₁ - (Q / q₁ - (α₁ + Q / q₁) * ((δ - 1) / δ))| ≤ Q * |γ| := by
      have : Q / q₁ - (Q / q₁ - (α₁ + Q / q₁) * ((δ - 1) / δ)) =
          (Q * γ) * ((δ - 1) / δ) := by
            rw [hQγ_eq]
            ring
      rw [this, abs_mul, abs_mul, abs_of_pos hQ_pos, abs_of_nonneg hδ_frac.1]
      exact mul_le_of_le_one_right (mul_nonneg hQ_pos.le (abs_nonneg _)) hδ_frac.2
    rw [htilde_eq]
    cases isCase1
    · -- `isCase1 = false`
      have ht2_eq : t1BranchIntegrand Φ A q q₁ α₁ δ false y =
          pref * (if nA < 1 then nA ^ (Q / q₁ - (α₁ + Q / q₁) * ((δ - 1) / δ))
            else nA ^ (-α₁)) := by
        unfold t1BranchIntegrand
        rw [kernelT1Case2_def]
        dsimp [pref, nA, detInv, logF, Q]
        split_ifs with hphi
        · simp only [mul_div_assoc]
          ring
        · ring
      rw [ht2_eq, mul_assoc, mul_left_comm C_ker pref]
      refine mul_le_mul_of_nonneg_left ?_ hpref_nonneg
      split_ifs with hlt
      · refine hpow_cmp _ habs_e2 fun hj_ne0 ↦ ?_
        have hpow1 : (2 : ℝ) ^ (j - 1) < (2 : ℝ) ^ (0 : ℤ) := by
          simpa [nA] using lt_trans hnA_lo hlt
        have hj_sub : j - 1 < 0 := (zpow_lt_zpow_iff_right₀ one_lt_two).mp hpow1
        have hj_le0 : j ≤ 0 := by omega
        have : psiExp j = -(j : ℝ) * Q * γ * ((δ - 1) / δ) := by
          dsimp [psiExp]
          simp [hj_le0]
        rw [this]
        have : Q / q₁ - (Q / q₁ - (α₁ + Q / q₁) * ((δ - 1) / δ)) =
            Q * γ * ((δ - 1) / δ) := by
              rw [hQγ_eq]
              ring
        rw [this]
        ring
      · refine hpow_cmp _ habs_e1 fun hj_ne0 ↦ ?_
        have hpow2 : (2 : ℝ) ^ (0 : ℤ) ≤ (2 : ℝ) ^ j := by
          simpa [nA] using (not_lt.mp hlt).trans hnA_hi
        have hj_nonneg : 0 ≤ j := (zpow_le_zpow_iff_right₀ one_lt_two).mp hpow2
        have hj_gt0 : ¬(j ≤ 0) := by omega
        have : psiExp j = -(j : ℝ) * Q * γ := by
          dsimp [psiExp]
          simp [hj_gt0]
        rw [this]
        have : Q / q₁ - (-α₁) = Q * γ := by linarith [hQγ_eq]
        rw [this]
        ring
    · -- `isCase1 = true`
      have ht1_eq : t1BranchIntegrand Φ A q q₁ α₁ δ true y =
          pref * (if nA < 1 then nA ^ (-α₁)
            else nA ^ (Q / q₁ - (α₁ + Q / q₁) * ((δ - 1) / δ))) := by
        unfold t1BranchIntegrand
        rw [kernelT1Case1_def]
        dsimp [pref, nA, detInv, logF, Q]
        split_ifs with hphi
        · ring
        · simp only [mul_div_assoc]
          ring
      rw [ht1_eq, mul_assoc, mul_left_comm C_ker pref]
      refine mul_le_mul_of_nonneg_left ?_ hpref_nonneg
      split_ifs with hlt
      · refine hpow_cmp _ habs_e1 fun hj_ne0 ↦ ?_
        have hpow1 : (2 : ℝ) ^ (j - 1) < (2 : ℝ) ^ (0 : ℤ) := by
          simpa [nA] using lt_trans hnA_lo hlt
        have hj_sub : j - 1 < 0 := (zpow_lt_zpow_iff_right₀ one_lt_two).mp hpow1
        have hj_le0 : j ≤ 0 := by omega
        have : psiExp j = -(j : ℝ) * Q * γ := by
          dsimp [psiExp]
          simp [hj_le0]
        rw [this]
        have : Q / q₁ - (-α₁) = Q * γ := by linarith [hQγ_eq]
        rw [this]
        ring
      · refine hpow_cmp _ habs_e2 fun hj_ne0 ↦ ?_
        have hpow2 : (2 : ℝ) ^ (0 : ℤ) ≤ (2 : ℝ) ^ j := by
          simpa [nA] using (not_lt.mp hlt).trans hnA_hi
        have hj_nonneg : 0 ≤ j := (zpow_le_zpow_iff_right₀ one_lt_two).mp hpow2
        have hj_gt0 : ¬(j ≤ 0) := by omega
        have : psiExp j = -(j : ℝ) * Q * γ * ((δ - 1) / δ) := by
          dsimp [psiExp]
          simp [hj_gt0]
        rw [this]
        have : Q / q₁ - (Q / q₁ - (α₁ + Q / q₁) * ((δ - 1) / δ)) =
            Q * γ * ((δ - 1) / δ) := by
              rw [hQγ_eq]
              ring
        rw [this]
        ring
  -- Assemble global constant `C` and prove the bound for arbitrary `(Φ, A, b, f)`
  let C_tail : ℝ := C_P1 * (1 - (2 : ℝ) ^ (α₁ * (δ - 1) / δ))⁻¹
  have hC_tail : 0 < C_tail := by
    have hexp_neg : α₁ * (δ - 1) / δ < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hα₁_neg (sub_pos.mpr hδ_low)) hδ_pos
    have hlt1 : (2 : ℝ) ^ (α₁ * (δ - 1) / δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp_neg
    dsimp [C_tail]
    positivity
  refine ⟨C_in * C_ratio * C_doub ^ (1 / q₁) * C_ker * C_tail, by positivity, ?_⟩
  intro Φ A b f hΦ hA hA_det hA_fin hb hb_loc hf
  let S_mat : ℤ → Set (HeisenbergGroupN n) := fun j ↦
    {y | (2 : ℝ) ^ (j - 1) < matrixKoranyiNorm (A y) ∧ matrixKoranyiNorm (A y) ≤ (2 : ℝ) ^ j}
  have hS_meas : ∀ j : ℤ, MeasurableSet (S_mat j) := fun j ↦
    (measurableSet_lt measurable_const (measurable_matrixKoranyiNorm_comp hA)).inter
      (measurableSet_le (measurable_matrixKoranyiNorm_comp hA) measurable_const)
  have hS_disj : Pairwise (Disjoint on S_mat) := by
    intro j₁ j₂ hne
    change Disjoint (S_mat j₁) (S_mat j₂)
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have : (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ (j₂ - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith [hy1.2, hy2.1]
    · exact hne rfl
    · have : (2 : ℝ) ^ j₂ ≤ (2 : ℝ) ^ (j₁ - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith [hy2.2, hy1.1]
  have hS_cover : ∀ y : HeisenbergGroupN n, Φ y ≠ 0 → ∃ j : ℤ, y ∈ S_mat j := by
    intro y hΦy
    have hpos : 0 < matrixKoranyiNorm (A y) :=
      matrixKoranyiNorm_pos_of_det_ne_zero (hA_det y hΦy) (hA_fin y hΦy)
    let j₀ : ℤ := Int.ceil (Real.logb 2 (matrixKoranyiNorm (A y)))
    have hlog : (2 : ℝ) ^ Real.logb 2 (matrixKoranyiNorm (A y)) = matrixKoranyiNorm (A y) :=
      Real.rpow_logb (by norm_num) (by norm_num) hpos
    refine ⟨j₀, ?_, ?_⟩
    · rw [← hlog, ← Real.rpow_intCast, Int.cast_sub, Int.cast_one]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (Real.logb 2 (matrixKoranyiNorm (A y)))))
    · rw [← hlog, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (Int.le_ceil (Real.logb 2 (matrixKoranyiNorm (A y))))
  let K_int : ℝ≥0∞ :=
    ∫⁻ y : HeisenbergGroupN n, ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y)
  have hK_tsum : ∑' j : ℤ, ∫⁻ y in S_mat j,
      ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y) ≤ K_int := by
    rw [← lintegral_iUnion hS_meas hS_disj]
    exact setLIntegral_le_lintegral _ _
  let C_step : ℝ := C_in * C_ratio * C_doub ^ (1 / q₁) * C_ker
  have hC_step : 0 < C_step := by
    dsimp [C_step]
    positivity
  -- Single-annulus estimate for each `k : ℤ`
  have hstep_k : ∀ k : ℤ,
      weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) *
        weightedLpENNReal q₂ w (dyadicAnnulus n k) (matrixHausdorffCommutator Φ A b f) ≤
      ∑' j : ℤ,
        (ENNReal.ofReal C_step * weightedCBMOENNReal q w b *
          ∫⁻ y in S_mat j, ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y)) *
        (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
          ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by
    intro k
    let H_y : HeisenbergGroupN n → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) *
        (weightedSetMeasure w (dyadicBall n k) ^ (1 / q₂) /
          weightedSetMeasure w
            (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) ^ (1 / q₁)) *
        weightedLpENNReal q₁ w
          (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) f
    have h0_y : ∀ y : HeisenbergGroupN n, Φ y = 0 →
        weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) * H_y y = 0 := by
      intro y hΦy
      dsimp only [H_y]
      rw [tildePsiT1_def, hΦy]
      simp
    have hsplit_y : ∫⁻ y : HeisenbergGroupN n,
        weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) * H_y y ≤
        ∑' j : ℤ, ∫⁻ y in S_mat j,
          weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) * H_y y := by
      rw [← lintegral_iUnion hS_meas hS_disj]
      refine (lintegral_mono_ae ?_).trans_eq
        (setLIntegral_eq_of_support_subset ?_).symm
      · exact Filter.Eventually.of_forall fun _ ↦ le_rfl
      · intro y hy
        rw [Function.mem_support] at hy
        have hΦy : Φ y ≠ 0 := fun h0 ↦ hy (h0_y y h0)
        exact Set.mem_iUnion.mpr (hS_cover y hΦy)
    -- Pointwise bound on `y ∈ S_mat j`
    have hSj_le : ∀ (j : ℤ),
        ∫⁻ y in S_mat j, weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) * H_y y ≤
        (ENNReal.ofReal (C_ratio * C_doub ^ (1 / q₁) * C_ker) *
          ∫⁻ y in S_mat j, ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y)) *
        (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
          ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by
      intro j
      have hpos_k : 0 < weightedSetMeasure w (dyadicBall n k) :=
        IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity)
      have htop_k : weightedSetMeasure w (dyadicBall n k) < ⊤ :=
        IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)
      have hpos_kj : 0 < weightedSetMeasure w (dyadicBall n (k + j)) :=
        IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity)
      have htop_kj : weightedSetMeasure w (dyadicBall n (k + j)) < ⊤ :=
        IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)
      have hpos_kj1 : 0 < weightedSetMeasure w (dyadicBall n (k + j - 1)) :=
        IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity)
      have htop_kj1 : weightedSetMeasure w (dyadicBall n (k + j - 1)) < ⊤ :=
        IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)
      have h_on_Sj : ∀ y ∈ S_mat j,
          weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) * H_y y ≤
          ENNReal.ofReal (C_ratio * C_doub ^ (1 / q₁) * C_ker) *
            ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y) *
            (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
              ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by
        intro y hy
        have hR_lo : (2 : ℝ) ^ (k + j - 1) ≤ matrixKoranyiNorm (A y) * (2 : ℝ) ^ k := by
          have : (2 : ℝ) ^ (k + j - 1) = (2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ k := by
            rw [← zpow_add₀ two_ne_zero]
            congr 1
            ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hy.1.le (zpow_nonneg zero_le_two _)
        have hR_hi : matrixKoranyiNorm (A y) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + j) := by
          have : (2 : ℝ) ^ (k + j) = (2 : ℝ) ^ j * (2 : ℝ) ^ k := by
            rw [← zpow_add₀ two_ne_zero]
            congr 1
            ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hy.2 (zpow_nonneg zero_le_two _)
        have hw_ball_le :
            weightedSetMeasure w (dyadicBall n (k + j - 1)) ≤
              weightedSetMeasure w (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) :=
          lintegral_mono_set (Metric.ball_subset_ball hR_lo)
        have hinv_ball :
            (weightedSetMeasure w
              (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)))⁻¹ ≤
            ENNReal.ofReal C_doub * (weightedSetMeasure w (dyadicBall n (k + j)))⁻¹ := by
          refine (ENNReal.inv_le_inv.mpr hw_ball_le).trans (hdoub_step (k + j))
        have hinv_q1 :
            (weightedSetMeasure w
              (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) ^ (1 / q₁))⁻¹ ≤
            ENNReal.ofReal (C_doub ^ (1 / q₁)) *
              (weightedSetMeasure w (dyadicBall n (k + j)) ^ (1 / q₁))⁻¹ := by
          rw [← ENNReal.inv_rpow, ← ENNReal.inv_rpow,
            ← ENNReal.ofReal_rpow_of_nonneg hC_doub.le (by positivity),
            ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq₁_pos.le)]
          exact ENNReal.rpow_le_rpow hinv_ball (one_div_nonneg.mpr hq₁_pos.le)
        have hlp_le := weightedLpENNReal_ball_le_tsum_annulus hq₁ (w := w) (f := f) hR_hi
        have hBk_split :
            weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) *
              weightedSetMeasure w (dyadicBall n k) ^ (1 / q₂) =
            (weightedSetMeasure w (dyadicBall n k) /
              weightedSetMeasure w (dyadicBall n (k + j))) ^ γ *
            (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
              weightedSetMeasure w (dyadicBall n (k + j)) ^ (1 / q₁)) := by
          rw [← ENNReal.rpow_add _ _ hpos_k.ne' htop_k.ne,
            ← ENNReal.rpow_add _ _ hpos_kj.ne' htop_kj.ne, hγ_eq]
          change weightedSetMeasure w (dyadicBall n k) ^ γ =
            (weightedSetMeasure w (dyadicBall n k) /
              weightedSetMeasure w (dyadicBall n (k + j))) ^ γ *
            weightedSetMeasure w (dyadicBall n (k + j)) ^ γ
          have hkj_γ_ne0 : weightedSetMeasure w (dyadicBall n (k + j)) ^ γ ≠ 0 := by
            rw [ne_eq, ENNReal.rpow_eq_zero_iff]
            simp [hpos_kj.ne', htop_kj.ne]
          have hkj_γ_net : weightedSetMeasure w (dyadicBall n (k + j)) ^ γ ≠ ⊤ := by
            rw [ne_eq, ENNReal.rpow_eq_top_iff]
            simp [hpos_kj.ne', htop_kj.ne]
          rw [henn_div_rpow γ hpos_kj htop_kj, ENNReal.div_eq_inv_mul, mul_right_comm,
            ENNReal.inv_mul_cancel hkj_γ_ne0 hkj_γ_net, one_mul]
        have hkb := hker_bound Φ A j y hy.1 hy.2
        have hpsi_nn : 0 ≤ tildePsiT1 Φ A q q₁ y := by
          have h1 : 0 ≤ y.koranyiNorm ^ homDim n := Real.rpow_nonneg (koranyiNorm_nonneg y) _
          have h0_phi : 0 ≤ |Φ y| / y.koranyiNorm ^ homDim n :=
            div_nonneg (abs_nonneg (Φ y)) h1
          have h2 : 0 ≤ |(A y)⁻¹.det| ^ (1 / q₁) := Real.rpow_nonneg (abs_nonneg _) _
          have h3 : 0 ≤ |(A y)⁻¹.det| ^ (1 / q) := Real.rpow_nonneg (abs_nonneg _) _
          have h4 : 0 ≤ matrixKoranyiNorm (A y) ^ (homDim n / q) :=
            Real.rpow_nonneg (matrixKoranyiNorm_nonneg _) _
          have h5 : 0 ≤ matrixKoranyiNorm (A y) ^ (homDim n / q₁) :=
            Real.rpow_nonneg (matrixKoranyiNorm_nonneg _) _
          rw [tildePsiT1_def]
          dsimp only
          split_ifs with h0 hlt
          · exact le_rfl
          · have hnA_pos : 0 < matrixKoranyiNorm (A y) := lt_trans (zpow_pos zero_lt_two _) hy.1
            have hlog : 0 ≤ Real.log (2 / matrixKoranyiNorm (A y)) :=
              Real.log_nonneg ((one_le_div hnA_pos).mpr (by linarith))
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0_phi h2)
              (add_nonneg zero_le_one (mul_nonneg h3 h4))) h5) hlog
          · have hlog : 0 ≤ Real.log (2 * matrixKoranyiNorm (A y)) := Real.log_nonneg (by linarith)
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0_phi h2)
              (add_nonneg zero_le_one (mul_nonneg h3 h4))) h5) hlog
        have hkb_enn : ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) *
            ENNReal.ofReal ((2 : ℝ) ^ psiExp j) ≤
            ENNReal.ofReal C_ker *
              ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y) := by
          rw [← ENNReal.ofReal_mul hpsi_nn, ← ENNReal.ofReal_mul hC_ker.le]
          exact ENNReal.ofReal_le_ofReal hkb
        dsimp [H_y]
        rw [div_eq_mul_inv]
        calc weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) *
              (ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) *
                (weightedSetMeasure w (dyadicBall n k) ^ (1 / q₂) *
                  (weightedSetMeasure w
                    (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) ^ (1 / q₁))⁻¹) *
                weightedLpENNReal q₁ w
                  (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) f)
          _ = ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) *
                (weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) *
                  weightedSetMeasure w (dyadicBall n k) ^ (1 / q₂)) *
                (weightedSetMeasure w
                  (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) ^ (1 / q₁))⁻¹ *
                weightedLpENNReal q₁ w
                  (Metric.ball 1 (matrixKoranyiNorm (A y) * (2 : ℝ) ^ k)) f := by ring
          _ ≤ ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) *
                (ENNReal.ofReal (C_ratio * (2 : ℝ) ^ psiExp j) *
                  (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
                    weightedSetMeasure w (dyadicBall n (k + j)) ^ (1 / q₁))) *
                (ENNReal.ofReal (C_doub ^ (1 / q₁)) *
                  (weightedSetMeasure w (dyadicBall n (k + j)) ^ (1 / q₁))⁻¹) *
                (∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by
              rw [hBk_split]
              refine mul_le_mul' (mul_le_mul' (mul_le_mul_right
                (mul_le_mul_left (hz_ratio k j) _) _) hinv_q1) hlp_le
          _ = (ENNReal.ofReal C_ratio * ENNReal.ofReal (C_doub ^ (1 / q₁))) *
                (ENNReal.ofReal (tildePsiT1 Φ A q q₁ y) * ENNReal.ofReal ((2 : ℝ) ^ psiExp j)) *
                (weightedSetMeasure w (dyadicBall n (k + j)) ^ (1 / q₁) *
                  (weightedSetMeasure w (dyadicBall n (k + j)) ^ (1 / q₁))⁻¹) *
                (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
                  ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by
              rw [ENNReal.ofReal_mul hC_ratio.le]
              ring
          _ ≤ (ENNReal.ofReal C_ratio * ENNReal.ofReal (C_doub ^ (1 / q₁))) *
                (ENNReal.ofReal C_ker *
                  ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y)) * 1 *
                (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
                  ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by
              rw [ENNReal.mul_inv_cancel
                (ENNReal.rpow_pos hpos_kj htop_kj.ne).ne'
                (ENNReal.rpow_ne_top_of_nonneg' hpos_kj htop_kj.ne)]
              gcongr
          _ = ENNReal.ofReal (C_ratio * C_doub ^ (1 / q₁) * C_ker) *
                ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y) *
                (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
                  ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by
              rw [ENNReal.ofReal_mul (mul_nonneg hC_ratio.le (by positivity)),
                ENNReal.ofReal_mul hC_ratio.le]
              ring
      have hbranch_meas : Measurable (fun y : HeisenbergGroupN n ↦
          ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y)) := by
        refine Measurable.ennreal_ofReal ?_
        have hnA := measurable_matrixKoranyiNorm_comp hA
        have hdet := measurable_abs_det_inv_comp hA
        have hkor : Measurable (koranyiNorm : HeisenbergGroupN n → ℝ) := by
          have h1 : Measurable (fun x : HeisenbergGroupN n ↦ dist x 1) :=
            (continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable
          have heq : (fun x : HeisenbergGroupN n ↦ dist x 1) = koranyiNorm :=
            funext fun x ↦ HeisenbergGroupN.dist_one_right x
          rwa [heq] at h1
        have hcomm : Measurable (fun y : HeisenbergGroupN n ↦
            |Φ y| / y.koranyiNorm ^ homDim n *
              (1 + |(A y)⁻¹.det| ^ (1 / q) * matrixKoranyiNorm (A y) ^ (homDim n / q)) *
              |(A y)⁻¹.det| ^ (1 / q₁)) :=
          ((hΦ.norm.div (hkor.pow_const _)).mul
            (measurable_const.add ((hdet.pow_const _).mul (hnA.pow_const _)))).mul
            (hdet.pow_const _)
        have hlt_m := measurableSet_lt hnA (measurable_const (a := (1 : ℝ)))
        have hlog1 := ((measurable_const (a := (2 : ℝ))).div hnA).log
        have hlog2 := ((measurable_const (a := (2 : ℝ))).mul hnA).log
        unfold t1BranchIntegrand
        split_ifs
        · simp_rw [kernelT1Case1_def]
          exact Measurable.ite hlt_m ((hcomm.mul (hnA.pow_const _)).mul hlog1)
            ((hcomm.mul (hnA.pow_const _)).mul hlog2)
        · simp_rw [kernelT1Case2_def]
          exact Measurable.ite hlt_m ((hcomm.mul (hnA.pow_const _)).mul hlog1)
            ((hcomm.mul (hnA.pow_const _)).mul hlog2)
      calc ∫⁻ y in S_mat j, weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) * H_y y
        _ ≤ ∫⁻ y in S_mat j,
              ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y) *
              (ENNReal.ofReal (C_ratio * C_doub ^ (1 / q₁) * C_ker) *
                (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
                  ∑' m : ℕ,
                    weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f)) := by
            refine setLIntegral_mono' (hS_meas j) fun y hy ↦ ?_
            exact (h_on_Sj y hy).trans_eq (by ring)
        _ = (∫⁻ y in S_mat j,
              ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y)) *
              (ENNReal.ofReal (C_ratio * C_doub ^ (1 / q₁) * C_ker) *
                (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
                  ∑' m : ℕ,
                    weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f)) :=
            lintegral_mul_const _ hbranch_meas
        _ = _ := by ring
    calc weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) *
          weightedLpENNReal q₂ w (dyadicAnnulus n k) (matrixHausdorffCommutator Φ A b f)
      _ ≤ weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) *
            (ENNReal.ofReal C_in * weightedCBMOENNReal q w b * ∫⁻ y, H_y y) :=
          mul_le_mul_right (hinner hΦ hA hA_det hA_fin hb hb_loc hf k) _
      _ = (ENNReal.ofReal C_in * weightedCBMOENNReal q w b) *
            ∫⁻ y, weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) * H_y y := by
          rw [lintegral_const_mul' (weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q)) H_y
            (ENNReal.rpow_ne_top_of_nonneg'
              (IsMuckenhouptOne.weightedSetMeasure_ball_pos hw 1 (by positivity))
              (IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw 1 (by positivity)).ne)]
          ring
      _ ≤ (ENNReal.ofReal C_in * weightedCBMOENNReal q w b) *
            ∑' j : ℤ, ∫⁻ y in S_mat j,
              weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) * H_y y :=
          mul_le_mul_right hsplit_y _
      _ = ∑' j : ℤ, (ENNReal.ofReal C_in * weightedCBMOENNReal q w b) *
            ∫⁻ y in S_mat j, weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) * H_y y :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' j : ℤ,
            (ENNReal.ofReal C_step * weightedCBMOENNReal q w b *
              ∫⁻ y in S_mat j, ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y)) *
            (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
              ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by
          refine tsum_le_tsum fun j ↦ ?_
          refine (mul_le_mul_right (hSj_le j) _).trans_eq ?_
          dsimp [C_step]
          have hC_merge : ENNReal.ofReal C_in *
              ENNReal.ofReal (C_ratio * C_doub ^ (1 / q₁) * C_ker) =
              ENNReal.ofReal (C_in * C_ratio * C_doub ^ (1 / q₁) * C_ker) := by
            rw [← ENNReal.ofReal_mul hC_in.le]
            congr 1
            ring
          calc _ = (ENNReal.ofReal C_in *
                  ENNReal.ofReal (C_ratio * C_doub ^ (1 / q₁) * C_ker)) *
                weightedCBMOENNReal q w b *
                (∫⁻ y in S_mat j,
                  ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y)) *
                (weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
                  ∑' m : ℕ,
                    weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f) := by ring
            _ = _ := by rw [hC_merge]
  rw [weightedHerzENNReal_def]
  let a_j : ℤ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal C_step * weightedCBMOENNReal q w b *
      ∫⁻ y in S_mat j, ENNReal.ofReal (t1BranchIntegrand Φ A q q₁ α₁ δ isCase1 y)
  let b_jk : ℤ → ℤ → ℝ≥0∞ := fun k j ↦
    weightedSetMeasure w (dyadicBall n (k + j)) ^ (α₁ / Q) *
      ∑' m : ℕ, weightedLpENNReal q₁ w (dyadicAnnulus n (k + j - (m : ℤ))) f
  have hrew_step : ∀ k : ℤ,
      (∑' j : ℤ, a_j j * b_jk k j) = ∫⁻ j : ℤ, a_j j * b_jk k j ∂Measure.count := fun k ↦
    (lintegral_count _).symm
  have hpow_lhs : ∀ k : ℤ,
      weightedSetMeasure w (dyadicBall n k) ^ (α₂ * p / homDim n) *
        weightedLpENNReal q₂ w (dyadicAnnulus n k) (matrixHausdorffCommutator Φ A b f) ^ p =
      (weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) *
        weightedLpENNReal q₂ w (dyadicAnnulus n k) (matrixHausdorffCommutator Φ A b f)) ^ p :=
    fun k ↦ by
      have hexp_p : α₂ / Q * p = α₂ * p / homDim n := by
        dsimp [Q]
        ring
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, hexp_p]
  simp_rw [hpow_lhs]
  calc (∑' k : ℤ,
        (weightedSetMeasure w (dyadicBall n k) ^ (α₂ / Q) *
          weightedLpENNReal q₂ w (dyadicAnnulus n k) (matrixHausdorffCommutator Φ A b f)) ^ p) ^
        (1 / p)
    _ ≤ (∑' k : ℤ, (∑' j : ℤ, a_j j * b_jk k j) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦
          ENNReal.rpow_le_rpow (hstep_k k) hp_pos.le) (by positivity)
    _ = (∑' k : ℤ, (∫⁻ j : ℤ, a_j j * b_jk k j ∂Measure.count) ^ p) ^ (1 / p) := by
        simp_rw [hrew_step]
    _ ≤ ∫⁻ j : ℤ, (∑' k : ℤ, (a_j j * b_jk k j) ^ p) ^ (1 / p) ∂Measure.count :=
        tsum_lintegral_rpow_le (ν := Measure.count) hp fun _ ↦ measurable_of_countable _
    _ = ∑' j : ℤ, (∑' k : ℤ, (a_j j * b_jk k j) ^ p) ^ (1 / p) := lintegral_count _
    _ = ∑' j : ℤ, a_j j * (∑' k : ℤ, b_jk k j ^ p) ^ (1 / p) := by
        refine tsum_congr fun j ↦ ?_
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ ∑' j : ℤ, a_j j * (ENNReal.ofReal C_tail * weightedHerzENNReal α₁ p q₁ w f) :=
        tsum_le_tsum fun j ↦
          mul_le_mul_right (herz_dyadic_tail_bound hp hα₁_neg hδ_low hC_P1 f j (htail_ratio j)) _
    _ = (∑' j : ℤ, a_j j) * (ENNReal.ofReal C_tail * weightedHerzENNReal α₁ p q₁ w f) :=
        ENNReal.tsum_mul_right
    _ ≤ (ENNReal.ofReal C_step * weightedCBMOENNReal q w b * K_int) *
          (ENNReal.ofReal C_tail * weightedHerzENNReal α₁ p q₁ w f) := by
        refine mul_le_mul_left ?_ _
        dsimp [a_j]
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right hK_tsum _
    _ = ENNReal.ofReal (C_in * C_ratio * C_doub ^ (1 / q₁) * C_ker * C_tail) *
          K_int * weightedCBMOENNReal q w b * weightedHerzENNReal α₁ p q₁ w f := by
        dsimp [C_step]
        have hC_final : ENNReal.ofReal (C_in * C_ratio * C_doub ^ (1 / q₁) * C_ker) *
            ENNReal.ofReal C_tail =
            ENNReal.ofReal (C_in * C_ratio * C_doub ^ (1 / q₁) * C_ker * C_tail) :=
          (ENNReal.ofReal_mul (by positivity)).symm
        calc _ = (ENNReal.ofReal (C_in * C_ratio * C_doub ^ (1 / q₁) * C_ker) *
              ENNReal.ofReal C_tail) *
              K_int * weightedCBMOENNReal q w b * weightedHerzENNReal α₁ p q₁ w f := by ring
          _ = _ := by rw [hC_final]

/-- **Theorem 3.1(i)** (`main.tex:251`–`265`): Boundedness of the matrix Hausdorff commutator
$T^b_{\Phi, A} : \dot{K}^{\alpha_1, p}_{q_1}(\mathbb{H}^n; w) \to
\dot{K}^{\alpha_2, p}_{q_2}(\mathbb{H}^n; w)$ for $A_1(\mathbb{H}^n)$ weights $w$ when
$1/q_1 + \alpha_1/Q \ge 0$ and $1 < \delta < r_w$. -/
theorem theorem_1_1_part_one {n : ℕ} {p q q₁ q₂ s : ℝ}
    (hp : 1 ≤ p) (hq : 1 < q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₂s : q₂ < s)
    (hs : 1 / s = 1 / q₁ + 1 / q)
    {α₁ α₂ : ℝ} (hα₁_neg : α₁ < 0)
    (hα : α₁ / homDim n + 1 / q₁ = α₂ / homDim n + 1 / q₂)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptOne volume w)
    (hs_gt : ENNReal.ofReal (s / (s - q₂)) < criticalReverseHolderIndex w)
    (hbranch : 0 ≤ 1 / q₁ + α₁ / homDim n)
    {δ : ℝ} (hδ_low : 1 < δ) (hδ_hi : ENNReal.ofReal δ < criticalReverseHolderIndex w) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Φ : HeisenbergGroupN n → ℝ}
        {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
        {b f : HeisenbergGroupN n → ℝ},
        Measurable Φ →
        (∀ i j, Measurable (fun y ↦ A y i j)) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → (A y).det ≠ 0) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)) →
        Measurable b →
        (∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R) volume) →
        Measurable f →
        weightedHerzENNReal α₂ p q₂ w (matrixHausdorffCommutator Φ A b f) ≤
          ENNReal.ofReal C *
            (∫⁻ y : HeisenbergGroupN n, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y)) *
            weightedCBMOENNReal q w b *
            weightedHerzENNReal α₁ p q₁ w f :=
  theorem_1_1_unified hp hq hq₁ hq₂ hq₂s hs hα₁_neg hα hw hs_gt true hbranch hδ_low hδ_hi

/-- **Theorem 3.1(ii)** (`main.tex:266`–`278`): Boundedness of the matrix Hausdorff commutator
$T^b_{\Phi, A} : \dot{K}^{\alpha_1, p}_{q_1}(\mathbb{H}^n; w) \to
\dot{K}^{\alpha_2, p}_{q_2}(\mathbb{H}^n; w)$ for $A_1(\mathbb{H}^n)$ weights $w$ when
$\alpha_1/Q + 1/q_1 < 0$ and $1 < \delta < r_w$. -/
theorem theorem_1_1_part_two {n : ℕ} {p q q₁ q₂ s : ℝ}
    (hp : 1 ≤ p) (hq : 1 < q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₂s : q₂ < s)
    (hs : 1 / s = 1 / q₁ + 1 / q)
    {α₁ α₂ : ℝ} (hα₁_neg : α₁ < 0)
    (hα : α₁ / homDim n + 1 / q₁ = α₂ / homDim n + 1 / q₂)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptOne volume w)
    (hs_gt : ENNReal.ofReal (s / (s - q₂)) < criticalReverseHolderIndex w)
    (hbranch : α₁ / homDim n + 1 / q₁ < 0)
    {δ : ℝ} (hδ_low : 1 < δ) (hδ_hi : ENNReal.ofReal δ < criticalReverseHolderIndex w) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Φ : HeisenbergGroupN n → ℝ}
        {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
        {b f : HeisenbergGroupN n → ℝ},
        Measurable Φ →
        (∀ i j, Measurable (fun y ↦ A y i j)) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → (A y).det ≠ 0) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)) →
        Measurable b →
        (∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R) volume) →
        Measurable f →
        weightedHerzENNReal α₂ p q₂ w (matrixHausdorffCommutator Φ A b f) ≤
          ENNReal.ofReal C *
            (∫⁻ y : HeisenbergGroupN n, ENNReal.ofReal (kernelT1Case2 Φ A q q₁ α₁ δ y)) *
            weightedCBMOENNReal q w b *
            weightedHerzENNReal α₁ p q₁ w f := by
  have hbr : (if false then 0 ≤ 1 / q₁ + α₁ / homDim n else 1 / q₁ + α₁ / homDim n < 0) := by
    dsimp
    linarith
  exact theorem_1_1_unified hp hq hq₁ hq₂ hq₂s hs hα₁_neg hα hw hs_gt false hbr hδ_low hδ_hi

/-- **Theorem 3.1** (`main.tex:251`–`278`): Combined weighted Herz space estimates for the
commutator $T^b_{\Phi, A}$ of the matrix Hausdorff operator with $A_1(\mathbb{H}^n)$ weight $w$
and symbol $b \in C\dot{M}O^q(\mathbb{H}^n; w)$ across both regimes $1/q_1 + \alpha_1/Q \ge 0$
and $\alpha_1/Q + 1/q_1 < 0$. -/
theorem theorem_1_1 {n : ℕ} {p q q₁ q₂ s : ℝ}
    (hp : 1 ≤ p) (hq : 1 < q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₂s : q₂ < s)
    (hs : 1 / s = 1 / q₁ + 1 / q)
    {α₁ α₂ : ℝ} (hα₁_neg : α₁ < 0)
    (hα : α₁ / homDim n + 1 / q₁ = α₂ / homDim n + 1 / q₂)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptOne volume w)
    (hs_gt : ENNReal.ofReal (s / (s - q₂)) < criticalReverseHolderIndex w) :
    ((0 ≤ 1 / q₁ + α₁ / homDim n) →
      ∀ {δ : ℝ}, 1 < δ → ENNReal.ofReal δ < criticalReverseHolderIndex w →
        ∃ C : ℝ, 0 < C ∧
          ∀ {Φ : HeisenbergGroupN n → ℝ}
            {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
            {b f : HeisenbergGroupN n → ℝ},
            Measurable Φ →
            (∀ i j, Measurable (fun y ↦ A y i j)) →
            (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → (A y).det ≠ 0) →
            (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)) →
            Measurable b →
            (∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R) volume) →
            Measurable f →
            weightedHerzENNReal α₂ p q₂ w (matrixHausdorffCommutator Φ A b f) ≤
              ENNReal.ofReal C *
                (∫⁻ y : HeisenbergGroupN n, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y)) *
                weightedCBMOENNReal q w b *
                weightedHerzENNReal α₁ p q₁ w f) ∧
    ((α₁ / homDim n + 1 / q₁ < 0) →
      ∀ {δ : ℝ}, 1 < δ → ENNReal.ofReal δ < criticalReverseHolderIndex w →
        ∃ C : ℝ, 0 < C ∧
          ∀ {Φ : HeisenbergGroupN n → ℝ}
            {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
            {b f : HeisenbergGroupN n → ℝ},
            Measurable Φ →
            (∀ i j, Measurable (fun y ↦ A y i j)) →
            (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → (A y).det ≠ 0) →
            (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)) →
            Measurable b →
            (∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R) volume) →
            Measurable f →
            weightedHerzENNReal α₂ p q₂ w (matrixHausdorffCommutator Φ A b f) ≤
              ENNReal.ofReal C *
                (∫⁻ y : HeisenbergGroupN n, ENNReal.ofReal (kernelT1Case2 Φ A q q₁ α₁ δ y)) *
                weightedCBMOENNReal q w b *
                weightedHerzENNReal α₁ p q₁ w f) :=
  ⟨fun hbr {_} hδl hδh ↦ theorem_1_1_part_one hp hq hq₁ hq₂ hq₂s hs hα₁_neg hα hw hs_gt
      hbr hδl hδh,
   fun hbr {_} hδl hδh ↦ theorem_1_1_part_two hp hq hq₁ hq₂ hq₂s hs hα₁_neg hα hw hs_gt
      hbr hδl hδh⟩

end MainTheorem1

end Papers.arxiv_2002_06785
