module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Efficient quantization and weak covering of high dimensional cubes", arXiv:2005.07938,
   https://arxiv.org/abs/2005.07938. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_07938.BallMoments
public import Papers.arxiv_2005_07938.Designs

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Quantitative Berry–Esseen Threshold Limits and Full-Covering Radii

Quantitative Berry–Esseen bound for $C_{d, Z, r}$, high-dimensional phase-transition limit for
$C_{d, Z_{a, b; d}, 2 \alpha \sqrt{d}}$, and exact and asymptotic full-covering radii for
$\mathbb{D}_{n, \delta}$ and $\mathbb{D}_n^{(0)}$, formalizing Appendix C (Lemmas 3 and 5) and
Section 3.5 / Section 4.1 exact full-covering expressions of Jack Noonan and Anatoly Zhigljavsky,
*Efficient quantization and weak covering of high dimensional cubes*, `arXiv:2005.07938`
(`Quant-and-weak-covering-Revision-3.tex`).

## Main declarations

- `Papers.arxiv_2005_07938.abs_ballCubeFraction_sub_ballCubeNormalApprox_le`,
  `Papers.arxiv_2005_07938.integral_abs_sub_sq_sub_mean_pow_three_le`.
- `Papers.arxiv_2005_07938.splitCenter`, `Papers.arxiv_2005_07938.norm_splitCenter_sq`,
  `Papers.arxiv_2005_07938.tendsto_ballCubeFraction_splitCenter`.
- `Papers.arxiv_2005_07938.weakCoverageRadius_zero_halfCubeDesign_half`,
  `Papers.arxiv_2005_07938.normWeakCoverageRadius_zero_halfCubeDesign_half`,
  `Papers.arxiv_2005_07938.weakCoverageRadius_zero_stdFullCubeDesign`,
  `Papers.arxiv_2005_07938.normWeakCoverageRadius_zero_stdFullCubeDesign`,
  `Papers.arxiv_2005_07938.tendsto_weakCoverageRadius_zero_div_sqrt`.

## Source correspondence

- Appendix C:
  `abs_ballCubeFraction_sub_ballCubeNormalApprox_le`, `splitCenter`,
  `tendsto_ballCubeFraction_splitCenter`, `tendsto_weakCoverageRadius_zero_div_sqrt`.
- Section 3.5 & Section 4.1:
  `weakCoverageRadius_zero_halfCubeDesign_half`, `normWeakCoverageRadius_zero_halfCubeDesign_half`,
  `weakCoverageRadius_zero_stdFullCubeDesign`, `normWeakCoverageRadius_zero_stdFullCubeDesign`.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2005_07938

/-! ### 1. Quantitative Berry–Esseen Bound and High-Dimensional Threshold Limit -/

private lemma norm_sub_sq_eq_sum {d : ℕ} (u z : EuclideanSpace ℝ (Fin d)) :
    ‖u - z‖ ^ 2 = ∑ j : Fin d, (u.ofLp j - z.ofLp j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_sum {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ 2 = ∑ j : Fin d, (z.ofLp j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Quantitative Berry–Esseen bound on $|C_{d, z, r} - \Phi(t_{d, z, r})|$ for $d \ge 1$ and
$r \ge 0$. -/
theorem abs_ballCubeFraction_sub_ballCubeNormalApprox_le {d : ℕ} (hd : 1 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    |ballCubeFraction z r - ballCubeNormalApprox z r| ≤
      27 * (ballCubeVar z) ^ (-(3 / 2 : ℝ)) *
        ∑ j : Fin d,
          ∫ u, |(u - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)| ^ 3
            ∂uniformIntervalMeasure := by
  let P := uniformCubeMeasure d
  let X : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun j u ↦
    if hj : j < d then (u.ofLp ⟨j, hj⟩ - z.ofLp ⟨j, hj⟩) ^ 2 - ((z.ofLp ⟨j, hj⟩) ^ 2 + 1 / 3)
    else 0
  have hX_eq : ∀ j (hj : j < d), X j = fun u ↦
      (u.ofLp ⟨j, hj⟩ - z.ofLp ⟨j, hj⟩) ^ 2 - ((z.ofLp ⟨j, hj⟩) ^ 2 + 1 / 3) := fun j hj ↦
    funext fun u ↦ by simp [X, hj]
  have hX_cont : ∀ j < d, Continuous (X j) := fun j hj ↦ by rw [hX_eq j hj]; fun_prop
  have hind : ProbabilityTheory.iIndepFun ((Finset.range d).restrict X) P := by
    let e : (Finset.range d) → Fin d := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have he_inj : Function.Injective e := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg Fin.val h)
    have hcomp := ((iIndepFun_coord_uniformCubeMeasure d).precomp he_inj).comp
      (fun (j : Finset.range d) (t : ℝ) ↦ (t - z.ofLp (e j)) ^ 2 - ((z.ofLp (e j)) ^ 2 + 1 / 3))
      (fun _ ↦ ((continuous_id.sub continuous_const).pow 2 |>.sub continuous_const).measurable)
    rwa [show (Finset.range d).restrict X = fun (j : Finset.range d) u ↦
        (u.ofLp (e j) - z.ofLp (e j)) ^ 2 - ((z.ofLp (e j)) ^ 2 + 1 / 3) from
      funext fun j ↦ funext fun u ↦ by simp [X, e, Finset.mem_range.mp j.2]]
  have hvar_sum : ∑ j ∈ Finset.range d, ∫ u, X j u ^ 2 ∂P = ballCubeVar z := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ∫ u, X j u ^ 2 ∂P)]
    have hterm : ∀ j : Fin d, ∫ u, X j.1 u ^ 2 ∂P = (4 / 3) * ((z.ofLp j) ^ 2 + 1 / 15) :=
      fun j ↦ by
        rw [show (fun u ↦ X j.1 u ^ 2) = fun u ↦
            ((u.ofLp j - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)) ^ 2 from
          funext fun u ↦ by simp [X, j.isLt],
          integral_coord_comp_uniformCubeMeasure j (g := fun t ↦
            ((t - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)) ^ 2) (by fun_prop)]
        exact centralMoment_two_sub_sq_uniformIntervalMeasure (z.ofLp j)
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← norm_sq_eq_sum, ballCubeVar_def]; ring
  have hcube_sum : ∑ j ∈ Finset.range d, ∫ u, |X j u| ^ 3 ∂P = ∑ j : Fin d,
      ∫ u, |(u - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)| ^ 3 ∂uniformIntervalMeasure := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ∫ u, |X j u| ^ 3 ∂P)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (fun u ↦ |X j.1 u| ^ 3) = fun u ↦
        |(u.ofLp j - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)| ^ 3 from
      funext fun u ↦ by simp [X, j.isLt]]
    exact integral_coord_comp_uniformCubeMeasure j (g := fun t ↦
      |(t - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)| ^ 3) (by fun_prop)
  have hbe := ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    (fun j hj ↦ (hX_cont j hj).measurable.aemeasurable) hind
    (fun j hj ↦ integrable_uniformCubeMeasure_of_continuous ((hX_cont j hj).abs.pow 3))
    (fun j hj ↦ by rw [hX_eq j hj]; exact integral_centeredCoordSq z ⟨j, hj⟩)
    (hvar_sum.symm ▸ ballCubeVar_pos hd z) (ballCubeStdScore z r)
  have hset_eq : {u : EuclideanSpace ℝ (Fin d) |
      (√(∑ j ∈ Finset.range d, ∫ u', X j u' ^ 2 ∂P))⁻¹ * ∑ j ∈ Finset.range d, X j u ≤
        ballCubeStdScore z r} =
      {u : EuclideanSpace ℝ (Fin d) | ∑ j : Fin d, (u.ofLp j - z.ofLp j) ^ 2 ≤ r ^ 2} := by
    rw [hvar_sum, ballCubeStdScore_eq_div_sqrt_ballCubeVar hd z r]; ext u
    simp only [Set.mem_ofPred_eq]
    rw [show ∑ j ∈ Finset.range d, X j u =
        ∑ j : Fin d, (u.ofLp j - z.ofLp j) ^ 2 - ballCubeMean z from by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j u)]
      simp_rw [show ∀ j : Fin d, X j.1 u =
          (u.ofLp j - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3) from fun j ↦ by simp [X, j.isLt],
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← norm_sq_eq_sum, ballCubeMean_def]; ring,
      inv_mul_eq_div,
      div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (ballCubeVar_pos hd z)), sub_le_sub_iff_right]
  rwa [hset_eq, ← ballCubeFraction_eq_prob_norm_sq_le z hr, ← ballCubeNormalApprox_def, hvar_sum,
    hcube_sum] at hbe

/-- Elementary polynomial upper bound on the third absolute central moment of $(u - c)^2$ under
`uniformIntervalMeasure`. -/
theorem integral_abs_sub_sq_sub_mean_pow_three_le (c : ℝ) :
    ∫ u, |(u - c) ^ 2 - (c ^ 2 + 1 / 3)| ^ 3 ∂uniformIntervalMeasure ≤
      (2 * |c| + 4 / 3) ^ 3 := by
  have hae : ∀ᵐ u ∂uniformIntervalMeasure, u ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff, uniformIntervalMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' measurableSet_Icc,
      show {u : ℝ | ¬u ∈ Set.Icc (-1 : ℝ) 1} ∩ Set.Icc (-1 : ℝ) 1 = ∅ from
        Set.compl_inter_self _, measure_empty, mul_zero]
  refine (integral_mono_ae (integrable_uniformIntervalMeasure_of_continuous (by fun_prop))
    (integrable_const _) (hae.mono fun u hu ↦ ?_)).trans_eq
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hu_abs : |u| ≤ 1 := abs_le.mpr (Set.mem_Icc.mp hu)
  have hu_sq : u ^ 2 ≤ 1 := by rw [← sq_abs u]; exact pow_le_one₀ (abs_nonneg u) hu_abs
  have htri : |(u - c) ^ 2 - (c ^ 2 + 1 / 3)| ≤ 2 * |c| + 4 / 3 := calc
    |(u - c) ^ 2 - (c ^ 2 + 1 / 3)| = |u ^ 2 - (2 * c * u + 1 / 3)| := by ring_nf
    _ ≤ |u ^ 2| + (|2 * c * u| + |1 / 3|) := (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ = u ^ 2 + (2 * |c| * |u| + 1 / 3) := by
      rw [abs_of_nonneg (sq_nonneg u), abs_mul, abs_mul, abs_two,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    _ ≤ 1 + (2 * |c| * 1 + 1 / 3) := by gcongr
    _ = 2 * |c| + 4 / 3 := by ring
  exact pow_le_pow_left₀ (abs_nonneg _) htri 3

/-- The point $Z_{a, b; d} = (a, b, \dots, b) \in \mathbb{R}^d$. -/
def splitCenter (d : ℕ) (a b : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if i.val = 0 then a else b)
lemma splitCenter_def (d : ℕ) (a b : ℝ) :
    splitCenter d a b = WithLp.toLp 2 (fun i : Fin d ↦ if i.val = 0 then a else b) := by rfl
@[simp, grind =] lemma splitCenter_ofLp (d : ℕ) (a b : ℝ) (i : Fin d) :
    (splitCenter d a b).ofLp i = if i.val = 0 then a else b := by rfl

/-- When $a = b$, `splitCenter d b b` coincides with `constVec d b`. -/
@[simp, grind =] theorem splitCenter_same (d : ℕ) (b : ℝ) :
    splitCenter d b b = constVec d b := by
  ext i; simp [splitCenter_ofLp, constVec_ofLp]

/-- In positive dimension $d \ge 1$, $\lVert Z_{a, b; d} \rVert^2 = a^2 + (d - 1) b^2$. -/
theorem norm_splitCenter_sq {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) :
    ‖splitCenter d a b‖ ^ 2 = a ^ 2 + ((d : ℝ) - 1) * b ^ 2 := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [norm_sq_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    show ∑ i ∈ Finset.univ.erase i₀, ((splitCenter d a b).ofLp i) ^ 2 =
        ((d : ℝ) - 1) * b ^ 2 from by
      have hterm : ∀ i ∈ Finset.univ.erase i₀, ((splitCenter d a b).ofLp i) ^ 2 = b ^ 2 :=
        fun i hi ↦ by
          have hne : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [splitCenter_ofLp, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]]
  simp [i₀]

private lemma tendsto_ballCubeFraction_sub_normalApprox_splitCenter (a b : ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    Filter.Tendsto
      (fun d : ℕ ↦ ballCubeFraction (splitCenter d a b) (2 * (α * √(d : ℝ))) -
        ballCubeNormalApprox (splitCenter d a b) (2 * (α * √(d : ℝ))))
      Filter.atTop (nhds 0) := by
  let M : ℝ := max ((2 * |a| + 4 / 3) ^ 3) ((2 * |b| + 4 / 3) ^ 3)
  let C : ℝ := 27 * (4 / 45 : ℝ) ^ (-(3 / 2 : ℝ)) * M
  have hM_nn : 0 ≤ M := le_max_of_le_left (by positivity)
  have hbound : ∀ᶠ d in Filter.atTop,
      |ballCubeFraction (splitCenter d a b) (2 * (α * √(d : ℝ))) -
        ballCubeNormalApprox (splitCenter d a b) (2 * (α * √(d : ℝ)))| ≤ C / √(d : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hbe := abs_ballCubeFraction_sub_ballCubeNormalApprox_le hd (splitCenter d a b)
      (by positivity : 0 ≤ 2 * (α * √(d : ℝ)))
    have hvar_rpow : (ballCubeVar (splitCenter d a b)) ^ (-(3 / 2 : ℝ)) ≤
        ((4 / 45 : ℝ) * (d : ℝ)) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by rw [ballCubeVar_def]; linarith [sq_nonneg ‖splitCenter d a b‖]) (by norm_num)
    have hsum_le : ∑ j : Fin d,
        ∫ u, |(u - (splitCenter d a b).ofLp j) ^ 2 -
          (((splitCenter d a b).ofLp j) ^ 2 + 1 / 3)| ^ 3 ∂uniformIntervalMeasure ≤
        (d : ℝ) * M := by
      calc ∑ j : Fin d, _ ≤ ∑ _ : Fin d, M := Finset.sum_le_sum fun j _ ↦
          (integral_abs_sub_sq_sub_mean_pow_three_le ((splitCenter d a b).ofLp j)).trans (by
            rw [splitCenter_ofLp]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
        _ = (d : ℝ) * M := by simp
    have hpow_d : (d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) = (√(d : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hd_pos.le]
      conv_lhs => rhs; rw [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hd_pos]; norm_num
    have hbv_nn : 0 ≤ 27 * (ballCubeVar (splitCenter d a b)) ^ (-(3 / 2 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by rw [ballCubeVar_def]; positivity) _)
    calc |ballCubeFraction (splitCenter d a b) (2 * (α * √(d : ℝ))) -
          ballCubeNormalApprox (splitCenter d a b) (2 * (α * √(d : ℝ)))|
          ≤ 27 * (ballCubeVar (splitCenter d a b)) ^ (-(3 / 2 : ℝ)) * ((d : ℝ) * M) :=
        hbe.trans (mul_le_mul_of_nonneg_left hsum_le hbv_nn)
      _ ≤ 27 * ((4 / 45 : ℝ) * (d : ℝ)) ^ (-(3 / 2 : ℝ)) * ((d : ℝ) * M) := by gcongr
      _ = C / √(d : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hd_pos.le,
          show 27 * ((4 / 45 : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ))) * ((d : ℝ) * M) =
            27 * (4 / 45 : ℝ) ^ (-(3 / 2 : ℝ)) * M * ((d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ)) by ring,
          hpow_d, ← div_eq_mul_inv]
  have hC : Filter.Tendsto (fun d : ℕ ↦ C / √(d : ℝ)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hC

private lemma tendsto_const_add_mul_inv_nat (x y : ℝ) :
    Filter.Tendsto (fun d : ℕ ↦ x + y * ((1 : ℝ) / (d : ℝ))) Filter.atTop (nhds x) := by
  have hinv : Filter.Tendsto (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)

private lemma tendsto_ballCubeNormalApprox_splitCenter (a b : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Filter.Tendsto
      (fun d : ℕ ↦ ballCubeNormalApprox (splitCenter d a b) (2 * (α * √(d : ℝ))))
      Filter.atTop
      (nhds (if α < (1 / 2) * √(1 / 3 + b ^ 2) then 0
        else if α = (1 / 2) * √(1 / 3 + b ^ 2) then 1 / 2 else 1)) := by
  let tScore (d : ℕ) : ℝ := ballCubeStdScore (splitCenter d a b) (2 * (α * √(d : ℝ)))
  simp_rw [ballCubeNormalApprox_def]
  let θ : ℝ := (1 / 2) * √(1 / 3 + b ^ 2)
  let c : ℝ := 4 * α ^ 2 - b ^ 2 - 1 / 3
  let v : ℝ := b ^ 2 + 1 / 15
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have hc_eq : c = 4 * (α ^ 2 - θ ^ 2) := by
    dsimp [c, θ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hscore_eq : ∀ᶠ d in Filter.atTop,
      tScore d = √3 * ((d : ℝ) * c + (b ^ 2 - a ^ 2)) /
        (2 * √((d : ℝ) * v + (a ^ 2 - b ^ 2))) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    dsimp only [tScore, c, v]
    rw [ballCubeStdScore_def, norm_splitCenter_sq hd, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le,
      show (2 : ℝ) ^ 2 * (α ^ 2 * (d : ℝ)) - (a ^ 2 + ((d : ℝ) - 1) * b ^ 2) - (d : ℝ) / 3 =
        (d : ℝ) * (4 * α ^ 2 - b ^ 2 - 1 / 3) + (b ^ 2 - a ^ 2) by ring,
      show a ^ 2 + ((d : ℝ) - 1) * b ^ 2 + (d : ℝ) / 15 =
        (d : ℝ) * (b ^ 2 + 1 / 15) + (a ^ 2 - b ^ 2) by ring]
  have hratio : Filter.Tendsto
      (fun d : ℕ ↦ √3 * (c + (b ^ 2 - a ^ 2) * ((1 : ℝ) / (d : ℝ))) /
        (2 * √(v + (a ^ 2 - b ^ 2) * ((1 : ℝ) / (d : ℝ)))))
      Filter.atTop (nhds (√3 * c / (2 * √v))) :=
    (tendsto_const_nhds.mul (tendsto_const_add_mul_inv_nat c (b ^ 2 - a ^ 2))).div
      (tendsto_const_nhds.mul (tendsto_const_add_mul_inv_nat v (a ^ 2 - b ^ 2)).sqrt)
      (by positivity)
  have hscore_div : ∀ᶠ d in Filter.atTop,
      tScore d = √(d : ℝ) * (√3 * (c + (b ^ 2 - a ^ 2) * ((1 : ℝ) / (d : ℝ))) /
        (2 * √(v + (a ^ 2 - b ^ 2) * ((1 : ℝ) / (d : ℝ))))) := by
    refine hscore_eq.mp (Filter.eventually_atTop.mpr ⟨1, fun d hd heq ↦ ?_⟩)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
    rw [heq, show (d : ℝ) * c + (b ^ 2 - a ^ 2) =
        (d : ℝ) * (c + (b ^ 2 - a ^ 2) * ((1 : ℝ) / (d : ℝ))) by field_simp [hd_pos.ne'],
      show √((d : ℝ) * v + (a ^ 2 - b ^ 2)) =
        √(d : ℝ) * √(v + (a ^ 2 - b ^ 2) * ((1 : ℝ) / (d : ℝ))) from by
          rw [← Real.sqrt_mul hd_pos.le]; congr 1; field_simp [hd_pos.ne']]
    nth_rw 1 [← Real.sq_sqrt hd_pos.le]; field_simp [hsqd_pos.ne']
  have hsqrt_atTop : Filter.Tendsto (fun d : ℕ ↦ √(d : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  rcases lt_trichotomy α θ with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hc_neg : c < 0 := by rw [hc_eq]; nlinarith
    exact (ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).comp
      ((hsqrt_atTop.atTop_mul_neg (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (by positivity) hc_neg) (by positivity)) hratio).congr' (hscore_div.mono fun _ h ↦ h.symm))
  · rw [show (if α < (1 / 2) * √(1 / 3 + b ^ 2) then (0 : ℝ)
        else if α = (1 / 2) * √(1 / 3 + b ^ 2) then 1 / 2 else 1) =
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 0 by
      dsimp only [θ] at heq; split_ifs
      · linarith
      · exact (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm]
    have hc_zero : c = 0 := by rw [hc_eq, heq, sub_self, mul_zero]
    exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0
      one_ne_zero 0).continuousAt.tendsto.comp ((tendsto_const_nhds.div_atTop
        ((Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const
          hv_pos).atTop_add tendsto_const_nhds)).const_mul_atTop zero_lt_two)).congr'
        (hscore_eq.mono fun d hd ↦ by simpa [hc_zero] using hd.symm))
  · rw [show (if α < (1 / 2) * √(1 / 3 + b ^ 2) then (0 : ℝ)
        else if α = (1 / 2) * √(1 / 3 + b ^ 2) then 1 / 2 else 1) = 1 by
      dsimp only [θ] at hgt; split_ifs <;> first | rfl | linarith]
    have hc_pos : 0 < c := by rw [hc_eq]; nlinarith
    exact (ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)).comp
      ((hsqrt_atTop.atTop_mul_pos (by positivity) hratio).congr'
        (hscore_div.mono fun _ h ↦ h.symm))

/-- **High-dimensional ball–cube coverage threshold**: as $d \to \infty$,
$C_{d, Z_{a, b; d}, 2 \alpha \sqrt{d}}$ converges to $0$, $1/2$, or $1$ according to whether
$\alpha$ is less than, equal to, or greater than $\frac{1}{2} \sqrt{1/3 + b^2}$. -/
theorem tendsto_ballCubeFraction_splitCenter (a b : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Filter.Tendsto (fun d : ℕ ↦ ballCubeFraction (splitCenter d a b) (2 * (α * √(d : ℝ))))
      Filter.atTop
      (nhds (if α < (1 / 2) * √(1 / 3 + b ^ 2) then 0
        else if α = (1 / 2) * √(1 / 3 + b ^ 2) then 1 / 2 else 1)) := by
  simpa using (tendsto_ballCubeFraction_sub_normalApprox_splitCenter a b hα).add
    (tendsto_ballCubeNormalApprox_splitCenter a b hα)

/-! ### 2. Full-Covering Radii of $\mathbb{D}_{n, \delta}$ and $\mathbb{D}_n^{(0)}$ -/

private lemma parity_adjusted_dist_sq_le {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 ≤ δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ symmCube d) :
    ∃ k : Fin (2 ^ (d - 1)),
      ‖x - halfCubeDesign d δ k‖ ^ 2 ≤
        (1 + δ) ^ 2 + ((d : ℝ) - 1) * (if δ ≤ 1 / 2 then 1 - δ else δ) ^ 2 := by
  classical
  let m : ℝ := if δ ≤ 1 / 2 then 1 - δ else δ
  let s₀ : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ x.ofLp i < 0
  let i₀ : Fin d := ⟨0, hd⟩
  let s : Finset (Fin d) :=
    if Even s₀.card then s₀ else if i₀ ∈ s₀ then s₀.erase i₀ else insert i₀ s₀
  have hs_even : Even s.card := by
    dsimp only [s]; split_ifs with he hi₀
    · exact he
    · rw [Finset.card_erase_of_mem hi₀]
      obtain ⟨k, hk_card⟩ := Nat.not_even_iff_odd.mp he
      have hpos : 0 < s₀.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
      exact ⟨k, by omega⟩
    · rw [Finset.card_insert_of_notMem hi₀]; exact (Nat.not_even_iff_odd.mp he).add_one
  obtain ⟨k, hk⟩ : WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ s then -δ else δ) ∈
      Set.range (halfCubeDesign d δ) := by
    rw [range_halfCubeDesign hd δ]; exact ⟨s, hs_even, rfl⟩
  refine ⟨k, ?_⟩
  have hk_coord : ∀ i : Fin d, (halfCubeDesign d δ k).ofLp i = if i ∈ s then -δ else δ := fun i ↦
    by rw [hk]
  have hcoord_match : ∀ i : Fin d, i ≠ i₀ →
      (x.ofLp i - (halfCubeDesign d δ k).ofLp i) ^ 2 ≤ m ^ 2 := fun i hi ↦ by
    have hmem_iff : i ∈ s ↔ i ∈ s₀ := by
      dsimp only [s]; split_ifs with he hi₀ <;> simp [Finset.mem_erase, Finset.mem_insert, hi]
    have hxi := Set.mem_Icc.mp (mem_symmCube_iff.mp hx i)
    simp only [hk_coord, hmem_iff]
    by_cases hneg : x.ofLp i < 0
    · simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, hneg, ↓reduceIte]
      have hdiff : |x.ofLp i - (-δ)| ≤ m := by
        rw [abs_le]; dsimp [m]; split_ifs <;> constructor <;> linarith [hxi.1]
      rw [← sq_abs (x.ofLp i - (-δ))]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    · simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, hneg, ↓reduceIte]
      have hge : 0 ≤ x.ofLp i := not_lt.mp hneg
      have hdiff : |x.ofLp i - δ| ≤ m := by
        rw [abs_le]; dsimp [m]; split_ifs <;> constructor <;> linarith [hxi.2]
      rw [← sq_abs (x.ofLp i - δ)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hcoord_zero : (x.ofLp i₀ - (halfCubeDesign d δ k).ofLp i₀) ^ 2 ≤ (1 + δ) ^ 2 := by
    have hxi := Set.mem_Icc.mp (mem_symmCube_iff.mp hx i₀)
    have hyi : |(halfCubeDesign d δ k).ofLp i₀| = δ := by
      rw [halfCubeDesign_ofLp]; split_ifs <;> simp [abs_neg, abs_of_nonneg hδ]
    rw [← sq_abs (x.ofLp i₀ - (halfCubeDesign d δ k).ofLp i₀)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (by rw [hyi]; linarith [abs_le.mpr hxi])) 2
  rw [norm_sub_sq_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  exact add_le_add hcoord_zero ((Finset.sum_le_sum fun i hi ↦
    hcoord_match i (Finset.mem_erase.mp hi).1).trans_eq (by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]))

private lemma weakCoverageRadius_zero_halfCubeDesign_le {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    weakCoverageRadius (halfCubeDesign d δ) 0 ≤
      √((1 + δ) ^ 2 + ((d : ℝ) - 1) * (if δ ≤ 1 / 2 then 1 - δ else δ) ^ 2) := by
  have hne : NeZero (2 ^ (d - 1)) := ⟨pow_ne_zero (d - 1) (by norm_num)⟩
  rw [weakCoverageRadius_zero_eq_sSup_designDist]
  refine csSup_le ((nonempty_symmCube d).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := parity_adjusted_dist_sq_le hd δ hδ hx
  rw [designDist_def]
  exact (Finset.inf'_le (fun j ↦ ‖x - halfCubeDesign d δ j‖) (Finset.mem_univ k)).trans
    (by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hk)

private lemma weakCoverageRadius_zero_halfCubeDesign_ge {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (if δ ≤ 1 / 2 then 1 - δ else δ) * √(d : ℝ) ≤
      weakCoverageRadius (halfCubeDesign d δ) 0 := by
  have hne : NeZero (2 ^ (d - 1)) := ⟨pow_ne_zero (d - 1) (by norm_num)⟩
  rw [weakCoverageRadius_zero_eq_sSup_designDist]
  have hbdd : BddAbove (designDist (halfCubeDesign d δ) '' symmCube d) :=
    ((isCompact_symmCube d).image (continuous_designDist (halfCubeDesign d δ))).bddAbove
  let m : ℝ := if δ ≤ 1 / 2 then 1 - δ else δ
  have hm_nn : 0 ≤ m := by dsimp [m]; split_ifs <;> linarith
  by_cases hle : δ ≤ 1 / 2
  · have hm_eq : m = 1 - δ := by dsimp [m]; split_ifs; rfl
    refine le_trans ?_ (le_csSup hbdd ⟨constVec d 1,
      (constVec_mem_symmCube_iff hd).mpr (by simp), rfl⟩)
    rw [designDist_def, Finset.le_inf'_iff]; intro k _
    refine (sq_le_sq₀ (mul_nonneg hm_nn (Real.sqrt_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), norm_sub_sq_eq_sum]
    refine (show m ^ 2 * (d : ℝ) = ∑ _ : Fin d, m ^ 2 from by simp [mul_comm]).trans_le
      (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [constVec_ofLp, halfCubeDesign_ofLp]
    refine (pow_le_pow_left₀ hm_nn ?_ 2).trans_eq (sq_abs _)
    rw [hm_eq]; by_cases hi : i ∈ halfCubeNegSet d k
    · simp only [hi, ↓reduceIte]; exact (by linarith : 1 - δ ≤ 1 - (-δ)).trans (le_abs_self _)
    · simp only [hi, ↓reduceIte]; exact le_abs_self _
  · have hm_eq : m = δ := by dsimp [m]; split_ifs; rfl
    refine le_trans ?_ (le_csSup hbdd ⟨0, zero_mem_symmCube d, rfl⟩)
    rw [designDist_def, Finset.le_inf'_iff]; intro k _
    refine (sq_le_sq₀ (mul_nonneg hm_nn (Real.sqrt_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), norm_sub_sq_eq_sum]
    refine (show m ^ 2 * (d : ℝ) = ∑ _ : Fin d, m ^ 2 from by simp [mul_comm]).trans_le
      (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [WithLp.ofLp_zero, Pi.zero_apply, halfCubeDesign_ofLp, hm_eq, zero_sub, neg_sq]
    by_cases hi : i ∈ halfCubeNegSet d k <;> simp [hi]

/-- Exact full-covering radius $r_1(\mathbb{D}_{n, 1/2}) = \frac{\sqrt{d + 8}}{2}$ for $d \ge 1$.
-/
theorem weakCoverageRadius_zero_halfCubeDesign_half {d : ℕ} (hd : 1 ≤ d) :
    weakCoverageRadius (halfCubeDesign d (1 / 2)) 0 = √((d : ℝ) + 8) / 2 := by
  have hne : NeZero (2 ^ (d - 1)) := ⟨pow_ne_zero (d - 1) (by norm_num)⟩
  refine le_antisymm ?_ ?_
  · refine (weakCoverageRadius_zero_halfCubeDesign_le hd (by norm_num)).trans_eq ?_
    rw [show (1 + (1 / 2 : ℝ)) ^ 2 + ((d : ℝ) - 1) *
        (if (1 / 2 : ℝ) ≤ 1 / 2 then 1 - 1 / 2 else 1 / 2) ^ 2 = ((d : ℝ) + 8) / 4 by
      norm_num; ring, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  · rw [weakCoverageRadius_zero_eq_sSup_designDist]
    have hbdd : BddAbove (designDist (halfCubeDesign d (1 / 2)) '' symmCube d) :=
      ((isCompact_symmCube d).image (continuous_designDist (halfCubeDesign d (1 / 2)))).bddAbove
    let x : EuclideanSpace ℝ (Fin d) := splitCenter d (-1) 1
    have hx : x ∈ symmCube d := by
      rw [mem_symmCube_iff]; intro i; dsimp [x]; rw [splitCenter_ofLp]
      split_ifs <;> exact Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    refine le_trans ?_ (le_csSup hbdd ⟨x, hx, rfl⟩)
    rw [designDist_def, Finset.le_inf'_iff]; intro k _
    let s : Finset (Fin d) := halfCubeNegSet d k
    let i₀ : Fin d := ⟨0, hd⟩
    have hm_exists : ∃ m : Fin d, (x.ofLp m - (halfCubeDesign d (1 / 2) k).ofLp m) ^ 2 = 9 / 4 := by
      by_cases hi₀ : i₀ ∈ s
      · obtain ⟨t, ht⟩ := even_card_halfCubeNegSet hd k
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        have hs_card : s.card = t + t := ht
        obtain ⟨j, hj⟩ := (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₀]; omega) :
          (s.erase i₀).Nonempty)
        obtain ⟨hj_ne, hj_mem⟩ := Finset.mem_erase.mp hj
        have hj_val : j.val ≠ 0 := fun h ↦ hj_ne (Fin.ext h)
        refine ⟨j, ?_⟩
        dsimp [x, s] at hj_mem ⊢
        simp [splitCenter_ofLp, halfCubeDesign_ofLp, hj_val, hj_mem]; norm_num
      · refine ⟨i₀, ?_⟩
        dsimp [x, i₀, s] at hi₀ ⊢
        simp [splitCenter_ofLp, halfCubeDesign_ofLp, hi₀]; norm_num
    obtain ⟨m, hm⟩ := hm_exists
    have hsq : ((d : ℝ) + 8) / 4 ≤ ‖x - halfCubeDesign d (1 / 2) k‖ ^ 2 := by
      rw [norm_sub_sq_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), hm]
      have hrest : ((d : ℝ) - 1) * (1 / 4 : ℝ) ≤
          ∑ i ∈ Finset.univ.erase m, (x.ofLp i - (halfCubeDesign d (1 / 2) k).ofLp i) ^ 2 :=
        (show ((d : ℝ) - 1) * (1 / 4 : ℝ) = ∑ _ ∈ Finset.univ.erase m, (1 / 4 : ℝ) by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]).trans_le
          (Finset.sum_le_sum fun i _ ↦ by
            dsimp [x]; rw [splitCenter_ofLp, halfCubeDesign_ofLp]; split_ifs <;> norm_num)
      linarith
    rw [show √((d : ℝ) + 8) / 2 = √(((d : ℝ) + 8) / 4) by
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by rwa [← sq_abs, abs_of_nonneg (norm_nonneg _)]⟩

/-- Exact renormalized full-covering radius $R_1(\mathbb{D}_{n, 1/2}) =
2^{(d-1)/d} \frac{\sqrt{d + 8}}{4 \sqrt{d}}$ for $d \ge 1$. -/
theorem normWeakCoverageRadius_zero_halfCubeDesign_half {d : ℕ} (hd : 1 ≤ d) :
    normWeakCoverageRadius (halfCubeDesign d (1 / 2)) 0 =
      ((2 ^ (d - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * √((d : ℝ) + 8) / (4 * √(d : ℝ)) := by
  rw [normWeakCoverageRadius_def, normRadius_def, weakCoverageRadius_zero_halfCubeDesign_half hd]
  ring

/-- Exact full-covering radius $r_1(\mathbb{D}_n^{(0)}) = \frac{\sqrt{d}}{2}$ for the $2^d$-point
full cube design $\mathbb{D}_n^{(0)} = \{\pm 1/2\}^d$. -/
theorem weakCoverageRadius_zero_stdFullCubeDesign (d : ℕ) :
    weakCoverageRadius (stdFullCubeDesign d) 0 = √(d : ℝ) / 2 := by
  have hne : NeZero (2 ^ d) := ⟨pow_ne_zero d (by norm_num)⟩
  rw [weakCoverageRadius_zero_eq_sSup_designDist]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_symmCube d).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if x.ofLp i < 0 then (-1 / 2 : ℝ) else 1 / 2)
    obtain ⟨k, hk⟩ : y ∈ Set.range (stdFullCubeDesign d) := by
      rw [stdFullCubeDesign_def, range_fullCubeDesign]
      intro i; dsimp [y]; split_ifs <;> [right; left] <;> ring
    have hsq : ‖x - stdFullCubeDesign d k‖ ^ 2 ≤ (d : ℝ) / 4 := by
      rw [hk, norm_sub_sq_eq_sum]
      calc ∑ i : Fin d, (x.ofLp i - y.ofLp i) ^ 2 ≤ ∑ _ : Fin d, (1 / 4 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hxi := Set.mem_Icc.mp (mem_symmCube_iff.mp hx i)
              dsimp [y]; split_ifs with hn
              · nlinarith [hxi.1]
              · nlinarith [hxi.2]
        _ = (d : ℝ) / 4 := by simp; ring
    rw [designDist_def]
    refine (Finset.inf'_le (fun j ↦ ‖x - stdFullCubeDesign d j‖) (Finset.mem_univ k)).trans ?_
    rw [show √(d : ℝ) / 2 = √((d : ℝ) / 4) by
      rw [Real.sqrt_div (Nat.cast_nonneg d), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two], ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  · have hbdd : BddAbove (designDist (stdFullCubeDesign d) '' symmCube d) :=
      ((isCompact_symmCube d).image (continuous_designDist (stdFullCubeDesign d))).bddAbove
    refine le_trans ?_ (le_csSup hbdd ⟨0, zero_mem_symmCube d, rfl⟩)
    rw [designDist_def, Finset.le_inf'_iff]; intro k _
    have hsq : ‖(0 : EuclideanSpace ℝ (Fin d)) - stdFullCubeDesign d k‖ ^ 2 = (d : ℝ) / 4 := by
      rw [norm_sub_sq_eq_sum, stdFullCubeDesign_def]
      have hterm : ∀ i : Fin d, (0 - (fullCubeDesign d (1 / 2) k).ofLp i) ^ 2 = 1 / 4 := fun i ↦ by
        rw [fullCubeDesign_ofLp]; split_ifs <;> norm_num
      simp_rw [WithLp.ofLp_zero, Pi.zero_apply, hterm]; simp; ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_div (Nat.cast_nonneg d),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- Exact renormalized full-covering radius $R_1(\mathbb{D}_n^{(0)}) = \frac{1}{2}$ for $d \ge 1$.
-/
theorem normWeakCoverageRadius_zero_stdFullCubeDesign {d : ℕ} (hd : 1 ≤ d) :
    normWeakCoverageRadius (stdFullCubeDesign d) 0 = 1 / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrt_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hrpow : ((2 ^ d : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  rw [normWeakCoverageRadius_def, normRadius_def, weakCoverageRadius_zero_stdFullCubeDesign, hrpow]
  field_simp [hsqrt_ne]

/-- **Full-covering radius asymptotics**: for any $\delta \ge 0$,
$\lim_{d \to \infty} r_1(\mathbb{D}_{n, \delta}) / \sqrt{d} = \max(1 - \delta, \delta)$. -/
theorem tendsto_weakCoverageRadius_zero_div_sqrt {δ : ℝ} (hδ : 0 ≤ δ) :
    Filter.Tendsto (fun d : ℕ ↦ weakCoverageRadius (halfCubeDesign d δ) 0 / √(d : ℝ))
      Filter.atTop (nhds (if δ ≤ 1 / 2 then 1 - δ else δ)) := by
  let m : ℝ := if δ ≤ 1 / 2 then 1 - δ else δ
  have hm_nn : 0 ≤ m := by dsimp [m]; split_ifs <;> linarith
  have hlow : ∀ᶠ d in Filter.atTop,
      m ≤ weakCoverageRadius (halfCubeDesign d δ) 0 / √(d : ℝ) :=
    Filter.eventually_atTop.mpr ⟨1, fun d hd ↦
      (le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hd))).mpr
        (weakCoverageRadius_zero_halfCubeDesign_ge hd hδ)⟩
  have hup : ∀ᶠ d in Filter.atTop,
      weakCoverageRadius (halfCubeDesign d δ) 0 / √(d : ℝ) ≤
        √(((1 + δ) ^ 2 - m ^ 2) / (d : ℝ) + m ^ 2) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
    refine (weakCoverageRadius_zero_halfCubeDesign_le hd hδ).trans ?_
    rw [← Real.sqrt_mul (by
      rw [show ((1 + δ) ^ 2 - m ^ 2) / (d : ℝ) + m ^ 2 =
          ((1 + δ) ^ 2 + ((d : ℝ) - 1) * m ^ 2) / (d : ℝ) by field_simp [hd_pos.ne']; ring]
      exact div_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) (sq_nonneg _))) hd_pos.le)]
    exact Real.sqrt_le_sqrt (by
      rw [show (((1 + δ) ^ 2 - m ^ 2) / (d : ℝ) + m ^ 2) * (d : ℝ) =
        (1 + δ) ^ 2 + ((d : ℝ) - 1) * m ^ 2 by field_simp [hd_pos.ne']; ring])
  have hlim_up : Filter.Tendsto
      (fun d : ℕ ↦ √(((1 + δ) ^ 2 - m ^ 2) / (d : ℝ) + m ^ 2)) Filter.atTop (nhds m) := by
    have hrad : Filter.Tendsto (fun d : ℕ ↦ ((1 + δ) ^ 2 - m ^ 2) / (d : ℝ) + m ^ 2)
        Filter.atTop (nhds (0 + m ^ 2)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    simpa [Real.sqrt_sq hm_nn] using hrad.sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up hlow hup

end Papers.arxiv_2005_07938
end
