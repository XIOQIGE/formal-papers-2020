module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James T. Wilson, Viacheslav Borovitskiy,
   Alexander Terenin, Peter Mostowsky, Marc Peter Deisenroth, "Pathwise Conditioning of Gaussian
   Processes", Journal of Machine Learning Research 22(105):1-47 (2021), arXiv:2011.04026v1,
   https://arxiv.org/abs/2011.04026. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04026.RFFBernstein

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Uniform Convergence of Random Fourier Features

This module establishes the uniform `O(ℓ^{-1/2})` error bound on compact subsets of `ℝ^d` for real
random Fourier feature (RFF) approximations to stationary kernels via dyadic chaining and the
Bernstein finite-maximum bound from `Papers.arxiv_2011_04026.RFFBernstein`, while publicly
re-exporting all RFF kernel definitions and unbiasedness results.

## Main declarations

* `Papers.arxiv_2011_04026.exists_rff_uniform_error_bound`: uniform `O(ℓ^{-1/2})` error bound on
  compact `s ⊆ ℝ^d` (re-exporting `rffFeature`, `rffKernel`, `uniformPhase`, `spectralKernel`,
  `rffLaw`, and `integral_rffKernel_eq_stationaryKernel`).

## Source correspondence

* Section 4.2: re-exported `rffFeature`, `rffKernel`, `spectralKernel`,
  `integral_rffKernel_eq_stationaryKernel`.
* Section 6.1: `exists_rff_uniform_error_bound`.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2011_04026

/-! ### Centered RFF Kernel Increment and Lipschitz Regularity -/

noncomputable section

private def rffCenteredTerm {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * Real.cos (2 * Real.pi * ⟪w, x⟫ + t) * Real.cos (2 * Real.pi * ⟪w, x'⟫ + t) -
    spectralKernel ρ (x - x')

end

private lemma two_mul_cos_mul_cos_abs_le_two (a b : ℝ) : |2 * Real.cos a * Real.cos b| ≤ 2 := by
  rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
  have h1 := Real.abs_cos_le_one a; have h2 := Real.abs_cos_le_one b
  nlinarith [abs_nonneg (Real.cos a), abs_nonneg (Real.cos b)]

private lemma rffCenteredTerm_measurable {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) (x x' : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ rffCenteredTerm ρ p.1 p.2 x x') := by
  unfold rffCenteredTerm; fun_prop

private lemma rffCenteredTerm_abs_le_three {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    |rffCenteredTerm ρ w t x x'| ≤ 3 := by
  unfold rffCenteredTerm
  linarith [two_mul_cos_mul_cos_abs_le_two (2 * Real.pi * ⟪w, x⟫ + t) (2 * Real.pi * ⟪w, x'⟫ + t),
    spectralKernel_abs_le_one ρ (x - x'),
    abs_sub (2 * Real.cos (2 * Real.pi * ⟪w, x⟫ + t) * Real.cos (2 * Real.pi * ⟪w, x'⟫ + t))
      (spectralKernel ρ (x - x'))]

private lemma integrable_rffCenteredTerm {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (x x' : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ rffCenteredTerm ρ p.1 p.2 x x')
      (ρ.prod uniformPhase) :=
  Integrable.of_bound (rffCenteredTerm_measurable ρ x x').aestronglyMeasurable 3
    (ae_of_all _ fun p ↦ by
      simpa [Real.norm_eq_abs] using rffCenteredTerm_abs_le_three ρ p.1 p.2 x x')

private lemma integral_rffCenteredTerm_eq_zero {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (x x' : EuclideanSpace ℝ (Fin d)) :
    ∫ p, rffCenteredTerm ρ p.1 p.2 x x' ∂(ρ.prod uniformPhase) = 0 := by
  unfold rffCenteredTerm
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      2 * Real.cos (2 * Real.pi * ⟪p.1, x⟫ + p.2) *
        Real.cos (2 * Real.pi * ⟪p.1, x'⟫ + p.2) := by fun_prop
  have hint : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        2 * Real.cos (2 * Real.pi * ⟪p.1, x⟫ + p.2) *
          Real.cos (2 * Real.pi * ⟪p.1, x'⟫ + p.2))
      (ρ.prod uniformPhase) :=
    Integrable.of_bound hcont.aestronglyMeasurable 2 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact two_mul_cos_mul_cos_abs_le_two _ _)
  rw [integral_sub hint (integrable_const _), integral_single_rffFeature_prod_eq_spectralKernel,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self]

private lemma spectralKernel_continuous {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] :
    Continuous (spectralKernel ρ) :=
  continuous_iff_seqContinuous.2 fun u z hu ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const 1)
      (fun _ ↦ ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      (ae_of_all _ fun w ↦
        ((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
          Real.cos (2 * Real.pi * ⟪w, y⟫)).tendsto z).comp hu)

private lemma rffCenteredTerm_lipschitz {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (hρ_norm : Integrable (fun w ↦ ‖w‖) ρ)
    (w : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (p q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    |rffCenteredTerm ρ w t p.1 p.2 - rffCenteredTerm ρ w t q.1 q.2| ≤
      (8 * Real.pi * ‖w‖ + 4 * Real.pi * (∫ u, ‖u‖ ∂ρ)) * dist p q := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_lip (a b : EuclideanSpace ℝ (Fin d)) :
      |Real.cos (2 * Real.pi * ⟪w, a⟫ + t) - Real.cos (2 * Real.pi * ⟪w, b⟫ + t)| ≤
        2 * Real.pi * ‖w‖ * dist a b := by
    have harg : (2 * Real.pi * ⟪w, a⟫ + t) - (2 * Real.pi * ⟪w, b⟫ + t) =
        2 * Real.pi * ⟪w, a - b⟫ := by rw [inner_sub_right]; ring
    calc
      |Real.cos (2 * Real.pi * ⟪w, a⟫ + t) - Real.cos (2 * Real.pi * ⟪w, b⟫ + t)|
        ≤ |(2 * Real.pi * ⟪w, a⟫ + t) - (2 * Real.pi * ⟪w, b⟫ + t)| := Real.abs_cos_sub_cos_le _ _
      _ = 2 * Real.pi * |⟪w, a - b⟫| := by rw [harg, abs_mul, abs_of_pos (by positivity)]
      _ ≤ 2 * Real.pi * (‖w‖ * ‖a - b‖) := by gcongr; exact abs_real_inner_le_norm w (a - b)
      _ = 2 * Real.pi * ‖w‖ * dist a b := by rw [dist_eq_norm]; ring
  have hprod_lip :
      |2 * Real.cos (2 * Real.pi * ⟪w, p.1⟫ + t) * Real.cos (2 * Real.pi * ⟪w, p.2⟫ + t) -
        2 * Real.cos (2 * Real.pi * ⟪w, q.1⟫ + t) * Real.cos (2 * Real.pi * ⟪w, q.2⟫ + t)| ≤
        8 * Real.pi * ‖w‖ * dist p q := by
    set c1 := Real.cos (2 * Real.pi * ⟪w, p.1⟫ + t)
    set c2 := Real.cos (2 * Real.pi * ⟪w, p.2⟫ + t)
    set d1 := Real.cos (2 * Real.pi * ⟪w, q.1⟫ + t)
    set d2 := Real.cos (2 * Real.pi * ⟪w, q.2⟫ + t)
    have h1 := Real.abs_cos_le_one (2 * Real.pi * ⟪w, p.2⟫ + t)
    have h2 := Real.abs_cos_le_one (2 * Real.pi * ⟪w, q.1⟫ + t)
    have htri : |2 * c1 * c2 - 2 * d1 * d2| ≤ 2 * (|c1 - d1| + |c2 - d2|) := by
      have hid : 2 * c1 * c2 - 2 * d1 * d2 = 2 * ((c1 - d1) * c2 + d1 * (c2 - d2)) := by ring
      rw [hid, abs_mul, abs_of_pos (by positivity)]
      have hsub := (abs_add_le ((c1 - d1) * c2) (d1 * (c2 - d2))).trans (by rw [abs_mul, abs_mul])
      nlinarith [abs_nonneg (c1 - d1), abs_nonneg (c2 - d2)]
    have hd1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have hd2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    calc
      |2 * c1 * c2 - 2 * d1 * d2| ≤ 2 * (|c1 - d1| + |c2 - d2|) := htri
      _ ≤ 2 * (2 * Real.pi * ‖w‖ * dist p.1 q.1 + 2 * Real.pi * ‖w‖ * dist p.2 q.2) := by
          gcongr
          · exact hcos_lip p.1 q.1
          · exact hcos_lip p.2 q.2
      _ ≤ 2 * (2 * Real.pi * ‖w‖ * dist p q + 2 * Real.pi * ‖w‖ * dist p q) := by gcongr
      _ = 8 * Real.pi * ‖w‖ * dist p q := by ring
  have hk_lip : |spectralKernel ρ (p.1 - p.2) - spectralKernel ρ (q.1 - q.2)| ≤
      4 * Real.pi * (∫ u, ‖u‖ ∂ρ) * dist p q := by
    have hcont_cos (z : EuclideanSpace ℝ (Fin d)) :
        Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ Real.cos (2 * Real.pi * ⟪u, z⟫) := by
      fun_prop
    have hint_cos (z : EuclideanSpace ℝ (Fin d)) :
        Integrable (fun u ↦ Real.cos (2 * Real.pi * ⟪u, z⟫)) ρ :=
      Integrable.of_bound (hcont_cos z).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    rw [spectralKernel_def, spectralKernel_def, ← integral_sub (hint_cos _) (hint_cos _)]
    have hdiff_norm : ‖(p.1 - p.2) - (q.1 - q.2)‖ ≤ 2 * dist p q := by
      have heq : (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) := by abel
      have hd1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
      have hd2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
      rw [dist_eq_norm] at hd1 hd2; rw [heq]; linarith [norm_sub_le (p.1 - q.1) (p.2 - q.2)]
    have hnorm_int := norm_integral_le_integral_norm (μ := ρ)
      (fun u ↦ Real.cos (2 * Real.pi * ⟪u, p.1 - p.2⟫) - Real.cos (2 * Real.pi * ⟪u, q.1 - q.2⟫))
    simp only [Real.norm_eq_abs] at hnorm_int
    calc
      |∫ u, (Real.cos (2 * Real.pi * ⟪u, p.1 - p.2⟫) - Real.cos (2 * Real.pi * ⟪u, q.1 - q.2⟫)) ∂ρ|
        ≤ ∫ u, |Real.cos (2 * Real.pi * ⟪u, p.1 - p.2⟫) -
            Real.cos (2 * Real.pi * ⟪u, q.1 - q.2⟫)| ∂ρ := hnorm_int
      _ ≤ ∫ u, (4 * Real.pi * dist p q) * ‖u‖ ∂ρ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hρ_norm.const_mul _) (ae_of_all _ fun u ↦ ?_)
          dsimp only
          have harg : (2 * Real.pi * ⟪u, p.1 - p.2⟫) - (2 * Real.pi * ⟪u, q.1 - q.2⟫) =
              2 * Real.pi * ⟪u, (p.1 - p.2) - (q.1 - q.2)⟫ := by
            rw [inner_sub_right u (p.1 - p.2) (q.1 - q.2)]; ring
          calc
            |Real.cos (2 * Real.pi * ⟪u, p.1 - p.2⟫) - Real.cos (2 * Real.pi * ⟪u, q.1 - q.2⟫)|
              ≤ |(2 * Real.pi * ⟪u, p.1 - p.2⟫) - (2 * Real.pi * ⟪u, q.1 - q.2⟫)| :=
                Real.abs_cos_sub_cos_le _ _
            _ = 2 * Real.pi * |⟪u, (p.1 - p.2) - (q.1 - q.2)⟫| := by
                rw [harg, abs_mul, abs_of_pos (by positivity)]
            _ ≤ 2 * Real.pi * (‖u‖ * ‖(p.1 - p.2) - (q.1 - q.2)‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u _) (by positivity)
            _ ≤ 2 * Real.pi * (‖u‖ * (2 * dist p q)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg u)) (by positivity)
            _ = (4 * Real.pi * dist p q) * ‖u‖ := by ring
      _ = 4 * Real.pi * (∫ u, ‖u‖ ∂ρ) * dist p q := by rw [integral_const_mul]; ring
  unfold rffCenteredTerm
  have hsub := abs_sub
    (2 * Real.cos (2 * Real.pi * ⟪w, p.1⟫ + t) * Real.cos (2 * Real.pi * ⟪w, p.2⟫ + t) -
      2 * Real.cos (2 * Real.pi * ⟪w, q.1⟫ + t) * Real.cos (2 * Real.pi * ⟪w, q.2⟫ + t))
    (spectralKernel ρ (p.1 - p.2) - spectralKernel ρ (q.1 - q.2))
  calc
    |2 * Real.cos (2 * Real.pi * ⟪w, p.1⟫ + t) * Real.cos (2 * Real.pi * ⟪w, p.2⟫ + t) -
          spectralKernel ρ (p.1 - p.2) -
        (2 * Real.cos (2 * Real.pi * ⟪w, q.1⟫ + t) * Real.cos (2 * Real.pi * ⟪w, q.2⟫ + t) -
          spectralKernel ρ (q.1 - q.2))|
      ≤ |2 * Real.cos (2 * Real.pi * ⟪w, p.1⟫ + t) * Real.cos (2 * Real.pi * ⟪w, p.2⟫ + t) -
            2 * Real.cos (2 * Real.pi * ⟪w, q.1⟫ + t) * Real.cos (2 * Real.pi * ⟪w, q.2⟫ + t)| +
          |spectralKernel ρ (p.1 - p.2) - spectralKernel ρ (q.1 - q.2)| := by
        rw [sub_sub_sub_comm]; exact hsub
    _ ≤ 8 * Real.pi * ‖w‖ * dist p q + 4 * Real.pi * (∫ u, ‖u‖ ∂ρ) * dist p q :=
        add_le_add hprod_lip hk_lip
    _ = (8 * Real.pi * ‖w‖ + 4 * Real.pi * (∫ u, ‖u‖ ∂ρ)) * dist p q := by ring

/-! ### Dyadic Covering Nets on Compact Subsets of `ℝ^d × ℝ^d` -/

noncomputable section

private def cellMid (B : ℝ) (m : ℕ) (k : Fin (2 ^ m)) : ℝ :=
  -B + (2 * (k : ℝ) + 1) * (B / (2 : ℝ) ^ m)

private lemma exists_cellMid_abs_sub_le {B u : ℝ} (hB : 0 < B) (hu : |u| ≤ B) (m : ℕ) :
    ∃ k : Fin (2 ^ m), |u - cellMid B m k| ≤ B / (2 : ℝ) ^ m := by
  have hpow_nat : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  set step : ℝ := 2 * B / (2 : ℝ) ^ m
  have hstep : 0 < step := by positivity
  have hiden : (2 : ℝ) ^ m * step = 2 * B := by simp only [step]; field_simp [hpow.ne']
  set q : ℝ := (u + B) / step
  have hu_lo : -B ≤ u := (abs_le.1 hu).1
  have hu_hi : u ≤ B := (abs_le.1 hu).2
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hstep.le
  have hq_top : q ≤ (2 : ℝ) ^ m := by rw [div_le_iff₀ hstep]; linarith
  set idx : ℕ := min (Nat.floor q) (2 ^ m - 1)
  refine ⟨⟨idx, lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hpow_nat zero_lt_one)⟩, ?_⟩
  by_cases hfl : Nat.floor q ≤ 2 ^ m - 1
  · have hidx_eq : idx = Nat.floor q := Nat.min_eq_left hfl
    have h1 : (idx : ℝ) * step ≤ u + B := (le_div_iff₀ hstep).1 (hidx_eq ▸ Nat.floor_le hq0)
    have h2 : u + B ≤ ((idx : ℝ) + 1) * step :=
      ((div_lt_iff₀ hstep).1 (hidx_eq ▸ Nat.lt_floor_add_one q)).le
    have hstep_half : step = 2 * (B / (2 : ℝ) ^ m) := by simp only [step]; ring
    rw [hstep_half] at h1 h2; simp only [cellMid]; rw [abs_le]; constructor <;> linarith
  · have hidx_eq : idx = 2 ^ m - 1 := Nat.min_eq_right (by omega)
    have h2m_le : (2 : ℝ) ^ m ≤ q := by
      have hcast : ((2 ^ m : ℕ) : ℝ) ≤ (Nat.floor q : ℝ) := Nat.cast_le.2 (by omega)
      push_cast at hcast; linarith [Nat.floor_le hq0]
    have hu_eq : u = B := by
      have hmul := (div_eq_iff hstep.ne').1 (le_antisymm hq_top h2m_le); linarith
    have hidx_cast : (idx : ℝ) = (2 : ℝ) ^ m - 1 := by
      rw [hidx_eq, Nat.cast_sub hpow_nat]; norm_cast
    simp only [cellMid, hu_eq, hidx_cast]
    have hdiff : B - (-B + (2 * ((2 : ℝ) ^ m - 1) + 1) * (B / (2 : ℝ) ^ m)) = B / (2 : ℝ) ^ m := by
      have : (2 : ℝ) ^ m * (B / (2 : ℝ) ^ m) = B := by field_simp [hpow.ne']
      linarith
    rw [hdiff, abs_of_pos (by positivity)]

private def gridPt {d : ℕ} (B : ℝ) (m : ℕ) (f : Fin d → Fin (2 ^ m)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ cellMid B m (f i))

private def ambientGrid {d : ℕ} (B : ℝ) (m : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image
    (fun c : (Fin d → Fin (2 ^ m)) × (Fin d → Fin (2 ^ m)) ↦ (gridPt B m c.1, gridPt B m c.2))

private def dyadicNearSet {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d))) (B r : ℝ) (m : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  @Finset.filter _ (fun q ↦ ∃ p : s × s, dist (p.1.1, p.2.1) q ≤ r) (Classical.decPred _)
    (ambientGrid (d := d) B m)

private def dyadicSnap {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d))) (B r : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hq : q ∈ dyadicNearSet s B r m) : s × s :=
  Classical.choose ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hq).2

end

private lemma dyadicSnap_spec {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d))) (B r : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hq : q ∈ dyadicNearSet s B r m) :
    dist ((dyadicSnap s B r m q hq).1.1, (dyadicSnap s B r m q hq).2.1) q ≤ r :=
  Classical.choose_spec ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hq).2

private lemma dyadicNearSet_card_le {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d))) (B r : ℝ) (m : ℕ) :
    (dyadicNearSet s B r m).card ≤ (ambientGrid (d := d) B m).card := by
  unfold dyadicNearSet; exact @Finset.card_filter_le _ _ _ (Classical.decPred _)

private lemma ambientGrid_card_le {d : ℕ} (B : ℝ) (m : ℕ) :
    (ambientGrid (d := d) B m).card ≤ (2 ^ m) ^ (2 * d) :=
  Finset.card_image_le.trans_eq (by simp [Fintype.card_prod, ← pow_add, two_mul])

private lemma exists_gridPt_dist_le {d : ℕ} {B : ℝ} (hB : 0 < B)
    {x : EuclideanSpace ℝ (Fin d)} (hxB : ‖x‖ ≤ B) (m : ℕ) :
    ∃ f : Fin d → Fin (2 ^ m), dist x (gridPt B m f) ≤ Real.sqrt (d : ℝ) * B * (1 / 2 : ℝ) ^ m := by
  classical
  have hcoord (i : Fin d) : ∃ k : Fin (2 ^ m), |x i - cellMid B m k| ≤ B / (2 : ℝ) ^ m := by
    refine exists_cellMid_abs_sub_le hB ?_ m
    have hi := PiLp.norm_apply_le x i; rw [Real.norm_eq_abs] at hi; exact hi.trans hxB
  refine ⟨fun i ↦ Classical.choose (hcoord i), ?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum :
      ∑ i : Fin d, ‖(x - gridPt B m (fun j ↦ Classical.choose (hcoord j))) i‖ ^ 2 ≤
        (d : ℝ) * (B / (2 : ℝ) ^ m) ^ 2 := by
    calc
      ∑ i : Fin d, ‖(x - gridPt B m (fun j ↦ Classical.choose (hcoord j))) i‖ ^ 2
        ≤ ∑ _ : Fin d, (B / (2 : ℝ) ^ m) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hspec := Classical.choose_spec (hcoord i)
          have heq : (x - gridPt B m (fun j ↦ Classical.choose (hcoord j))) i =
              x i - cellMid B m (Classical.choose (hcoord i)) := rfl
          rw [heq, Real.norm_eq_abs, sq_abs]
          exact sq_le_sq.2 (hspec.trans_eq (abs_of_pos (div_pos hB (by positivity))).symm)
      _ = (d : ℝ) * (B / (2 : ℝ) ^ m) ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin d, ‖(x - gridPt B m (fun j ↦ Classical.choose (hcoord j))) i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (B / (2 : ℝ) ^ m) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * (B / (2 : ℝ) ^ m) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
    _ = Real.sqrt (d : ℝ) * B * (1 / 2 : ℝ) ^ m := by
        rw [div_eq_mul_inv, one_div, inv_pow]; ring

private lemma exists_dyadic_nets_on_compact_prod {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsCompact s) (hs_ne : s.Nonempty) :
    ∃ (R : ℝ) (G : ℕ → Finset (s × s)) (proj : ℕ → (s × s) → (s × s)),
      0 < R ∧ (∀ m, (G m).Nonempty) ∧ (∀ m, (G m).card ≤ (2 ^ m) ^ (2 * d)) ∧
      (∀ m (p : s × s), proj m p ∈ G m) ∧
      (∀ m (p : s × s), dist p (proj m p) ≤ R * (1 / 2 : ℝ) ^ m) := by
  classical
  rcases hs.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) with ⟨B₀, hB₀⟩
  generalize hB_def : max B₀ 1 = B
  have hB : 0 < B := hB_def ▸ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hxB : ∀ x ∈ s, ‖x‖ ≤ B := fun x hx ↦ by
    have hx0 : dist x 0 ≤ B₀ := Metric.mem_closedBall.1 (hB₀ hx)
    rw [dist_zero_right] at hx0; exact hx0.trans (hB_def ▸ le_max_left _ _)
  let rHalf : ℕ → ℝ := fun m ↦ Real.sqrt (d : ℝ) * B * (1 / 2 : ℝ) ^ m
  have hambient_cover (m : ℕ) (p : s × s) :
      ∃ q ∈ ambientGrid (d := d) B m, dist (p.1.1, p.2.1) q ≤ rHalf m := by
    rcases exists_gridPt_dist_le hB (hxB p.1.1 p.1.2) m with ⟨f1, hf1⟩
    rcases exists_gridPt_dist_le hB (hxB p.2.1 p.2.2) m with ⟨f2, hf2⟩
    refine ⟨(gridPt B m f1, gridPt B m f2),
      Finset.mem_image_of_mem _ (Finset.mem_univ (f1, f2)), ?_⟩
    rw [Prod.dist_eq]; exact max_le hf1 hf2
  have hmem_near (m : ℕ) (p : s × s) {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
      (hq1 : q ∈ ambientGrid (d := d) B m) (hq2 : dist (p.1.1, p.2.1) q ≤ rHalf m) :
      q ∈ dyadicNearSet s B (rHalf m) m :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hq1, ⟨p, hq2⟩⟩
  let G : ℕ → Finset (s × s) := fun m ↦
    (dyadicNearSet s B (rHalf m) m).attach.image (fun q ↦ dyadicSnap s B (rHalf m) m q.1 q.2)
  let proj : ℕ → (s × s) → (s × s) := fun m p ↦
    let q := Classical.choose (hambient_cover m p)
    have hq_spec := Classical.choose_spec (hambient_cover m p)
    dyadicSnap s B (rHalf m) m q (hmem_near m p hq_spec.1 hq_spec.2)
  have hproj_in_G (m : ℕ) (p : s × s) : proj m p ∈ G m := by
    let q := Classical.choose (hambient_cover m p)
    have hq_spec := Classical.choose_spec (hambient_cover m p)
    exact Finset.mem_image.2
      ⟨⟨q, hmem_near m p hq_spec.1 hq_spec.2⟩, Finset.mem_attach _ _, rfl⟩
  have hR_pos : 0 < 2 * Real.sqrt (d : ℝ) * B + 1 := by
    have : 0 ≤ 2 * Real.sqrt (d : ℝ) * B := by positivity
    linarith
  refine ⟨2 * Real.sqrt (d : ℝ) * B + 1, G, proj, hR_pos, ?_, ?_, hproj_in_G, ?_⟩
  · intro m; exact ⟨proj m (⟨hs_ne.some, hs_ne.some_mem⟩, ⟨hs_ne.some, hs_ne.some_mem⟩),
      hproj_in_G m _⟩
  · intro m
    exact Finset.card_image_le.trans
      (Finset.card_attach.le.trans ((dyadicNearSet_card_le s B (rHalf m) m).trans
        (ambientGrid_card_le (d := d) B m)))
  · intro m p
    set q := Classical.choose (hambient_cover m p)
    have hq_spec := Classical.choose_spec (hambient_cover m p)
    have hq_near := hmem_near m p hq_spec.1 hq_spec.2
    have hsnap_dist := dyadicSnap_spec s B (rHalf m) m q hq_near
    have htri := dist_triangle (p.1.1, p.2.1) q
      ((dyadicSnap s B (rHalf m) m q hq_near).1.1, (dyadicSnap s B (rHalf m) m q hq_near).2.1)
    rw [dist_comm q] at htri
    have hstep1 : dist p (proj m p) ≤ rHalf m + rHalf m := by
      change dist (p.1.1, p.2.1) ((dyadicSnap s B (rHalf m) m q hq_near).1.1,
        (dyadicSnap s B (rHalf m) m q hq_near).2.1) ≤ rHalf m + rHalf m
      linarith [hq_spec.2, hsnap_dist]
    calc
      dist p (proj m p) ≤ rHalf m + rHalf m := hstep1
      _ = (2 * Real.sqrt (d : ℝ) * B) * (1 / 2 : ℝ) ^ m := by simp only [rHalf]; ring
      _ ≤ (2 * Real.sqrt (d : ℝ) * B + 1) * (1 / 2 : ℝ) ^ m := by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
          nlinarith

/-! ### Dyadic Series Estimates and Uniform RFF Convergence -/

private lemma nat_add_one_sq_le_four_mul_two_pow (m : ℕ) :
    ((m + 1 : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : 2 * (n : ℝ) + 3 ≤ 4 * (2 : ℝ) ^ n := by
      rcases n with _ | k
      · norm_num
      · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hpowk : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
          (by norm_num : (2 : ℝ) = (2 : ℝ) ^ 1).trans_le
            (pow_le_pow_right₀ (by norm_num) (by omega))
        have ih' : ((k + 1 + 1 : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ (k + 1) := by
          simpa [Nat.cast_add] using ih
        push_cast; nlinarith
    push_cast
    calc
      ((n : ℝ) + 1 + 1) ^ 2 = ((n : ℝ) + 1) ^ 2 + (2 * (n : ℝ) + 3) := by ring
      _ ≤ 4 * (2 : ℝ) ^ n + 4 * (2 : ℝ) ^ n := add_le_add ih h2
      _ = 4 * (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma geom_half_mul_add_one_sum_le (M : ℕ) :
    ∑ m ∈ Finset.range M, ((m + 1 : ℝ)) * (1 / 2 : ℝ) ^ m ≤ 4 := by
  have hsum : ∀ n : ℕ,
      ∑ m ∈ Finset.range n, ((m + 1 : ℝ)) * (1 / 2 : ℝ) ^ m =
        4 - 2 * ((n + 2 : ℝ)) * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [hsum M]
  have hrem : 0 ≤ 2 * ((M + 2 : ℝ)) * (1 / 2 : ℝ) ^ M := by positivity
  linarith

private lemma rff_dyadic_sum_bound {C_var R : ℝ} {d ℓ M : ℕ}
    (hC_var : 0 ≤ C_var) (hR : 0 < R) (hℓ : 1 ≤ ℓ)
    (hM_two : (2 : ℝ) ^ M ≤ 2 * (1 + R * Real.sqrt (ℓ : ℝ))) :
    ∑ m ∈ Finset.range M,
        (2 * (C_var * (R * (1 / 2 : ℝ) ^ m)) *
            Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ)) / (ℓ : ℝ)) +
          12 * (Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ))) / (ℓ : ℝ)) ≤
      (8 * C_var * R * Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ))) +
        96 * Real.log 2 * (1 + 2 * (d : ℝ)) * (1 + R)) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hℓ)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.2 hℓ
  have hrpow_half : (ℓ : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt (ℓ : ℝ))⁻¹ := by
    rw [neg_div, Real.rpow_neg hℓ_pos.le, Real.sqrt_eq_rpow]
  have hsqrt_div_ℓ : Real.sqrt (ℓ : ℝ) / (ℓ : ℝ) = (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [hrpow_half]; have hsq_l := Real.mul_self_sqrt hℓ_pos.le
    calc
      Real.sqrt (ℓ : ℝ) / (ℓ : ℝ)
        = Real.sqrt (ℓ : ℝ) / (Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by rw [hsq_l]
      _ = (Real.sqrt (ℓ : ℝ))⁻¹ := by field_simp [(Real.sqrt_pos.2 hℓ_pos).ne']
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hconst_pos : 0 ≤ Real.log 2 * (1 + 2 * (d : ℝ)) := by positivity
  rw [Finset.sum_add_distrib, add_mul]
  refine add_le_add ?_ ?_
  · have hterm1 (m : ℕ) :
        2 * (C_var * (R * (1 / 2 : ℝ) ^ m)) *
          Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ)) / (ℓ : ℝ)) ≤
        (2 * C_var * R * Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ))) *
          (ℓ : ℝ) ^ (-(1 : ℝ) / 2)) * (((m + 1 : ℝ)) * (1 / 2 : ℝ) ^ m) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hconst_pos, hrpow_half]
      have hsq_le : Real.sqrt ((m + 1 : ℝ)) ≤ ((m + 1 : ℝ)) := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℝ)) := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        nlinarith [Real.sqrt_nonneg ((m + 1 : ℝ)),
          Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ m + 1)]
      calc
        2 * (C_var * (R * (1 / 2 : ℝ) ^ m)) *
            (Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ))) * Real.sqrt ((m + 1 : ℝ)) /
              Real.sqrt (ℓ : ℝ))
          = (2 * C_var * R * Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ))) *
              (Real.sqrt (ℓ : ℝ))⁻¹) * (Real.sqrt ((m + 1 : ℝ)) * (1 / 2 : ℝ) ^ m) := by ring
        _ ≤ (2 * C_var * R * Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ))) *
              (Real.sqrt (ℓ : ℝ))⁻¹) * (((m + 1 : ℝ)) * (1 / 2 : ℝ) ^ m) := by gcongr
    calc
      ∑ m ∈ Finset.range M,
          2 * (C_var * (R * (1 / 2 : ℝ) ^ m)) *
            Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ)) / (ℓ : ℝ))
        ≤ (2 * C_var * R * Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ))) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2)) *
            ∑ m ∈ Finset.range M, ((m + 1 : ℝ)) * (1 / 2 : ℝ) ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦ hterm1 m
      _ ≤ (2 * C_var * R * Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ))) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2)) *
            4 := by gcongr; exact geom_half_mul_add_one_sum_le M
      _ = (8 * C_var * R * Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ)))) *
            (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by ring
  · have hsum_m : ∑ m ∈ Finset.range M, ((m + 1 : ℝ)) ≤ ((M + 1 : ℝ)) ^ 2 := by
      calc
        ∑ m ∈ Finset.range M, ((m + 1 : ℝ))
          ≤ ∑ _ ∈ Finset.range M, ((M + 1 : ℝ)) := Finset.sum_le_sum fun m hm ↦ by
            have : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 (Finset.mem_range.1 hm).le; linarith
        _ ≤ ((M + 1 : ℝ)) * ((M + 1 : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; gcongr; linarith
        _ = ((M + 1 : ℝ)) ^ 2 := by ring
    have hM_sq : ((M + 1 : ℝ)) ^ 2 ≤ 8 * (1 + R) * Real.sqrt (ℓ : ℝ) := by
      have h1 := nat_add_one_sq_le_four_mul_two_pow M
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) :=
        (by norm_num : (1 : ℝ) = Real.sqrt 1).trans_le (Real.sqrt_le_sqrt hℓ_ge1)
      nlinarith [hM_two]
    calc
      ∑ m ∈ Finset.range M, 12 * (Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ))) / (ℓ : ℝ)
        = (12 * Real.log 2 * (1 + 2 * (d : ℝ)) / (ℓ : ℝ)) *
            ∑ m ∈ Finset.range M, ((m + 1 : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ (12 * Real.log 2 * (1 + 2 * (d : ℝ)) / (ℓ : ℝ)) *
            (8 * (1 + R) * Real.sqrt (ℓ : ℝ)) := by gcongr; exact hsum_m.trans hM_sq
      _ = (96 * Real.log 2 * (1 + 2 * (d : ℝ)) * (1 + R)) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← hsqrt_div_ℓ]; ring

private lemma measurable_finset_sup'_conc {Ω α : Type*} [MeasurableSpace Ω]
    (E : Finset α) (hE : E.Nonempty) (f : α → Ω → ℝ) (hf : ∀ e ∈ E, Measurable (f e)) :
    Measurable (fun ω ↦ E.sup' hE (fun e ↦ f e ω)) := by
  refine measurable_of_Ioi fun c ↦ ?_
  change MeasurableSet {ω | c < E.sup' hE (fun e ↦ f e ω)}
  have hset : {ω | c < E.sup' hE (fun e ↦ f e ω)} = ⋃ e ∈ E, {ω | c < f e ω} := by
    ext ω; simp [Finset.lt_sup'_iff]
  rw [hset]
  exact E.measurableSet_biUnion fun e he ↦ measurableSet_lt measurable_const (hf e he)

private lemma integrable_finset_sup'_abs_bound {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (E : Finset α) (hE : E.Nonempty)
    (f : α → Ω → ℝ) {B : ℝ} (hf_meas : ∀ e ∈ E, Measurable (f e))
    (hf_bdd : ∀ e ∈ E, ∀ ω, |f e ω| ≤ B) :
    Integrable (fun ω ↦ E.sup' hE (fun e ↦ |f e ω|)) μ := by
  refine Integrable.of_bound
    (measurable_finset_sup'_conc E hE _ fun e he ↦
      continuous_abs.measurable.comp (hf_meas e he)).aestronglyMeasurable B
    (ae_of_all _ fun ω ↦ ?_)
  have hE' := hE; rcases hE' with ⟨e₀, he₀⟩
  have hnonneg : 0 ≤ E.sup' hE (fun e ↦ |f e ω|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun e ↦ |f e ω|) he₀)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact Finset.sup'_le hE _ fun e he ↦ hf_bdd e he ω

private lemma coord_measurePreserving {d ℓ : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] (j : Fin ℓ) :
    MeasurePreserving
      (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦ param.1 j)
      (rffLaw ℓ ρ) ρ :=
  (measurePreserving_eval (fun _ : Fin ℓ ↦ ρ) j).comp measurePreserving_fst

/-- Uniform `O(ℓ^{-1/2})` error bound for Random Fourier Features on any compact subset `s` of
`ℝ^d` when the spectral probability measure `ρ` has finite second moment
(Wilson et al., 2021; Sutherland and Schneider, 2015). -/
theorem exists_rff_uniform_error_bound {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (hρ_moment : Integrable (fun w ↦ ‖w‖ ^ 2) ρ)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsCompact s) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∫ param,
          (⨆ p : s × s,
            |rffKernel ℓ param.1 param.2 p.1.1 p.2.1 - spectralKernel ρ (p.1.1 - p.2.1)|)
        ∂(rffLaw ℓ ρ) ≤
        C₃ * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
  classical
  by_cases hs_ne : s.Nonempty
  swap
  · refine ⟨0, le_rfl, fun ℓ _ ↦ ?_⟩
    have hemp : IsEmpty (s × s) := ⟨fun p ↦ hs_ne ⟨p.1.1, p.1.2⟩⟩
    simp
  have hne_prod : Nonempty (s × s) :=
    ⟨(⟨hs_ne.some, hs_ne.some_mem⟩, ⟨hs_ne.some, hs_ne.some_mem⟩)⟩
  have h_add : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖w‖ ^ 2) ρ :=
    (integrable_const (1 : ℝ)).add hρ_moment
  have hρ_norm : Integrable (fun w ↦ ‖w‖) ρ := by
    refine h_add.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]
    nlinarith [sq_nonneg (‖w‖ - 1)]
  set M₁ : ℝ := ∫ w, ‖w‖ ∂ρ
  have hM₁ : 0 ≤ M₁ := integral_nonneg fun w ↦ norm_nonneg w
  set M₂ : ℝ := ∫ w, ‖w‖ ^ 2 ∂ρ
  have hM₂ : 0 ≤ M₂ := integral_nonneg fun w ↦ sq_nonneg ‖w‖
  set C_var : ℝ := Real.sqrt (2 * ((8 * Real.pi) ^ 2 * M₂ + (4 * Real.pi * M₁) ^ 2))
  have hC_var : 0 ≤ C_var := Real.sqrt_nonneg _
  have hC_var_sq : C_var ^ 2 = 2 * ((8 * Real.pi) ^ 2 * M₂ + (4 * Real.pi * M₁) ^ 2) :=
    Real.sq_sqrt (by positivity)
  rcases exists_dyadic_nets_on_compact_prod hs hs_ne with
    ⟨R, G, proj, hR, hG_ne, hG_card, hproj_mem, hproj_dist⟩
  set C_lip : ℝ := 12 * Real.pi * M₁
  set C_init : ℝ := 6 * Real.sqrt (Real.log 2) + 6 * Real.log 2
  set C_chain1 : ℝ := 8 * C_var * R * Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ)))
  set C_chain2 : ℝ := 96 * Real.log 2 * (1 + 2 * (d : ℝ)) * (1 + R)
  refine ⟨C_init + C_chain1 + C_chain2 + C_lip, by positivity, fun ℓ hℓ ↦ ?_⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hℓ)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
  have hrpow_half : (ℓ : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt (ℓ : ℝ))⁻¹ := by
    rw [neg_div, Real.rpow_neg hℓ_pos.le, Real.sqrt_eq_rpow]
  have hinv_ℓ_le : (ℓ : ℝ)⁻¹ ≤ (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [hrpow_half]
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.2 hℓ
    exact inv_anti₀ (Real.sqrt_pos.2 hℓ_pos)
      (by nlinarith [Real.sqrt_pos.2 hℓ_pos, Real.mul_self_sqrt hℓ_pos.le, hℓ_ge1])
  set err : ((Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) → s × s → ℝ :=
    fun param p ↦ rffKernel ℓ param.1 param.2 p.1.1 p.2.1 - spectralKernel ρ (p.1.1 - p.2.1)
  have herr_avg (param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) (p : s × s) :
      err param p =
        (ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, rffCenteredTerm ρ (param.1 j) (param.2 j) p.1.1 p.2.1 := by
    simp only [err, rffKernel_eq_average, rffCenteredTerm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    have hid : (ℓ : ℝ)⁻¹ * ((ℓ : ℝ) * spectralKernel ρ (p.1.1 - p.2.1)) =
        spectralKernel ρ (p.1.1 - p.2.1) := by field_simp [hℓ_ne]
    rw [hid]
  have herr_bdd (param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) (p : s × s) :
      |err param p| ≤ 3 := by
    have h1 := rffKernel_abs_le_two param.1 param.2 p.1.1 p.2.1
    have h2 := spectralKernel_abs_le_one ρ (p.1.1 - p.2.1)
    linarith [abs_sub (rffKernel ℓ param.1 param.2 p.1.1 p.2.1) (spectralKernel ρ (p.1.1 - p.2.1))]
  have herr_cont_p (param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) :
      Continuous (fun p : s × s ↦ |err param p|) := by
    have h1 : Continuous (fun p : s × s ↦ rffKernel ℓ param.1 param.2 p.1.1 p.2.1) := by
      simp only [rffKernel_def, rffFeature_def]; fun_prop
    exact (h1.sub ((spectralKernel_continuous ρ).comp
      (continuous_subtype_val.fst'.sub continuous_subtype_val.snd'))).abs
  have herr_cont_raw (p : s × s) :
      Continuous (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦ err param p) := by
    have h1 : Continuous
        (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
          rffKernel ℓ param.1 param.2 p.1.1 p.2.1) := by
      simp only [rffKernel_def, rffFeature_def]; fun_prop
    exact h1.sub continuous_const
  set supErr : ((Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) → ℝ :=
    fun param ↦ ⨆ p : s × s, |err param p|
  have hsup_meas : Measurable supErr := by
    rcases TopologicalSpace.exists_countable_dense (s × s) with ⟨D, hD_cnt, hD_dense⟩
    have : Countable D := hD_cnt.to_subtype
    have : Nonempty D := Set.nonempty_coe_sort.2 hD_dense.nonempty
    have hsup_eq (param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) :
        supErr param = ⨆ q : D, |err param q.1| := by
      have hbdd : BddAbove (Set.range fun q : D ↦ |err param q.1|) :=
        ⟨3, by rintro _ ⟨q, rfl⟩; exact herr_bdd param q.1⟩
      have hbdd_all : BddAbove (Set.range fun p : s × s ↦ |err param p|) :=
        ⟨3, by rintro _ ⟨p, rfl⟩; exact herr_bdd param p⟩
      refine le_antisymm (ciSup_le (f := fun p : s × s ↦ |err param p|) fun p ↦ ?_)
        (ciSup_le (f := fun q : D ↦ |err param q.1|) fun q ↦ le_ciSup hbdd_all q.1)
      rcases mem_closure_iff_seq_limit.1 (hD_dense p) with ⟨u, hu_mem, hu_tendsto⟩
      exact le_of_tendsto' (((herr_cont_p param).continuousAt.tendsto).comp hu_tendsto) fun n ↦
        le_ciSup hbdd ⟨u n, hu_mem n⟩
    have hsup_fun : supErr = fun param ↦ ⨆ q : D, |err param q.1| := funext hsup_eq
    rw [hsup_fun]
    exact Measurable.iSup fun q ↦ (herr_cont_raw q.1).abs.measurable
  have hint_sup : Integrable supErr (rffLaw ℓ ρ) := by
    refine Integrable.of_bound hsup_meas.aestronglyMeasurable 3 (ae_of_all _ fun param ↦ ?_)
    have hnonneg : 0 ≤ supErr param := (abs_nonneg _).trans
      (le_ciSup (f := fun p : s × s ↦ |err param p|)
        ⟨3, by rintro _ ⟨p, rfl⟩; exact herr_bdd param p⟩ hne_prod.some)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact ciSup_le (f := fun p : s × s ↦ |err param p|) fun p ↦ herr_bdd param p
  have hex_M : ∃ M : ℕ, R * (1 / 2 : ℝ) ^ M ≤ (ℓ : ℝ) ^ (-(1 : ℝ) / 2) ∧
      (2 : ℝ) ^ M ≤ 2 * (1 + R * Real.sqrt (ℓ : ℝ)) := by
    have harch : ∃ n : ℕ, R * Real.sqrt (ℓ : ℝ) < (2 : ℝ) ^ n := by
      rcases exists_nat_gt (R * Real.sqrt (ℓ : ℝ)) with ⟨n, hn⟩
      exact ⟨n, hn.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
    let M : ℕ := Nat.find harch
    have hM_spec : R * Real.sqrt (ℓ : ℝ) < (2 : ℝ) ^ M := Nat.find_spec harch
    refine ⟨M, ?_, ?_⟩
    · rw [hrpow_half, one_div, inv_pow]
      have hmul : R * ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M ≤ (Real.sqrt (ℓ : ℝ))⁻¹ * (2 : ℝ) ^ M := by
        rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, ← div_eq_inv_mul]
        exact (le_div_iff₀ (Real.sqrt_pos.2 hℓ_pos)).2 hM_spec.le
      exact le_of_mul_le_mul_right hmul (by positivity)
    · rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · simp only [hM0, pow_zero]
        have : 0 ≤ R * Real.sqrt (ℓ : ℝ) := by positivity
        linarith
      · have hprev : ¬ R * Real.sqrt (ℓ : ℝ) < (2 : ℝ) ^ (M - 1) :=
          Nat.find_min harch (Nat.sub_lt hMpos zero_lt_one)
        push Not at hprev
        have hpow_succ : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hMpos, pow_succ']
        rw [hpow_succ]; linarith
  rcases hex_M with ⟨M, hM_rem, hM_two⟩
  let edgeSet (m : ℕ) : Finset ((s × s) × (s × s)) := (G (m + 1)).image (fun g ↦ (g, proj m g))
  have hedge_ne (m : ℕ) : (edgeSet m).Nonempty := (hG_ne (m + 1)).image _
  have hedge_card (m : ℕ) : (edgeSet m).card ≤ (2 ^ (m + 1)) ^ (2 * d) :=
    Finset.card_image_le.trans (hG_card (m + 1))
  let lipAvg : ((Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) → ℝ :=
    fun param ↦ (ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, (8 * Real.pi * ‖param.1 j‖ + 4 * Real.pi * M₁)
  have hint_lip_term (j : Fin ℓ) :
      Integrable (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
        8 * Real.pi * ‖param.1 j‖ + 4 * Real.pi * M₁) (rffLaw ℓ ρ) :=
    (((coord_measurePreserving ρ j).integrable_comp_of_integrable hρ_norm).const_mul _).add
      (integrable_const _)
  have hint_lip : Integrable lipAvg (rffLaw ℓ ρ) :=
    Integrable.const_mul (integrable_finsetSum Finset.univ fun j _ ↦ hint_lip_term j) _
  have hint_lip_eq : ∫ param, lipAvg param ∂(rffLaw ℓ ρ) = C_lip := by
    simp only [lipAvg]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_lip_term j]
    have hterm (j : Fin ℓ) :
        ∫ param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ),
            (8 * Real.pi * ‖param.1 j‖ + 4 * Real.pi * M₁) ∂(rffLaw ℓ ρ) = 12 * Real.pi * M₁ := by
      have hint_j := (coord_measurePreserving ρ j).integrable_comp_of_integrable hρ_norm
      have h_j_eq :
          ∫ param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ), ‖param.1 j‖ ∂(rffLaw ℓ ρ) =
            M₁ := by
        have hmap := integral_map (coord_measurePreserving ρ j).measurable.aemeasurable
          (f := fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖)
          ((coord_measurePreserving ρ j).map_eq.symm ▸ hρ_norm.aestronglyMeasurable)
        rw [(coord_measurePreserving ρ j).map_eq] at hmap
        exact hmap.symm
      rw [integral_add
            (f := fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
              8 * Real.pi * ‖param.1 j‖)
            (g := fun _ ↦ 4 * Real.pi * M₁)
            (hint_j.const_mul (8 * Real.pi)) (integrable_const (4 * Real.pi * M₁)),
          integral_const_mul, h_j_eq, integral_const, Measure.real, measure_univ,
          ENNReal.toReal_one, one_smul]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (ℓ : ℝ)⁻¹ * ((ℓ : ℝ) * (12 * Real.pi * M₁)) = 12 * Real.pi * M₁ := by
      field_simp [hℓ_ne]
    simpa only [C_lip] using h1
  let term0 : ((Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) → ℝ :=
    fun param ↦ (G 0).sup' (hG_ne 0) (fun g ↦ |err param g|)
  let termM (m : ℕ) : ((Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) → ℝ :=
    fun param ↦ (edgeSet m).sup' (hedge_ne m) (fun e ↦ |err param e.1 - err param e.2|)
  have hchain_pt (param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) :
      supErr param ≤ term0 param + (∑ m ∈ Finset.range M, termM m param) +
        lipAvg param * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
    refine ciSup_le (f := fun p : s × s ↦ |err param p|) fun p ↦ ?_
    let stepDown : ℕ → s × s := Nat.rec (proj M p) (fun r acc ↦ proj (M - (r + 1)) acc)
    let chain (k : ℕ) : s × s := stepDown (M - k)
    have hchain_M : chain M = proj M p := by simp [chain, stepDown]
    have hchain_step (m : ℕ) (hm : m < M) : chain m = proj m (chain (m + 1)) := by
      have hsub : M - m = (M - (m + 1)) + 1 := by omega
      have hidx : M - ((M - (m + 1)) + 1) = m := by omega
      simp only [chain, hsub, stepDown, hidx]
    have hchain_mem (k : ℕ) (hk : k ≤ M) : chain k ∈ G k := by
      rcases eq_or_lt_of_le hk with hkM | hlt
      · rw [hkM, hchain_M]; exact hproj_mem M p
      · rw [hchain_step k hlt]; exact hproj_mem k _
    have htel : ∀ k : ℕ, |err param (chain k)| ≤
        |err param (chain 0)| +
          ∑ m ∈ Finset.range k, |err param (chain (m + 1)) - err param (chain m)| := by
      intro k; induction k with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have htri :=
          abs_add_le (err param (chain n)) (err param (chain (n + 1)) - err param (chain n))
        rw [add_sub_cancel] at htri; linarith
    have h0_le : |err param (chain 0)| ≤ term0 param :=
      Finset.le_sup' (fun g ↦ |err param g|) (hchain_mem 0 (Nat.zero_le M))
    have hsum_le : ∑ m ∈ Finset.range M, |err param (chain (m + 1)) - err param (chain m)| ≤
        ∑ m ∈ Finset.range M, termM m param := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_lt : m < M := Finset.mem_range.1 hm
      have hedge_mem : (chain (m + 1), chain m) ∈ edgeSet m := by
        rw [hchain_step m hm_lt]
        exact Finset.mem_image_of_mem _ (hchain_mem (m + 1) (by omega))
      exact Finset.le_sup' (fun e : (s × s) × (s × s) ↦ |err param e.1 - err param e.2|) hedge_mem
    have hrem_le :
        |err param p - err param (proj M p)| ≤ lipAvg param * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [herr_avg, herr_avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.2 hℓ_pos.le)]
      have hsum_lip : |∑ j : Fin ℓ,
          (rffCenteredTerm ρ (param.1 j) (param.2 j) p.1.1 p.2.1 -
            rffCenteredTerm ρ (param.1 j) (param.2 j) (proj M p).1.1 (proj M p).2.1)| ≤
          (∑ j : Fin ℓ, (8 * Real.pi * ‖param.1 j‖ + 4 * Real.pi * M₁)) * dist p (proj M p) := by
        rw [Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
          rffCenteredTerm_lipschitz ρ hρ_norm (param.1 j) (param.2 j)
            (p.1.1, p.2.1) ((proj M p).1.1, (proj M p).2.1))
      have hlip_nonneg : 0 ≤ lipAvg param :=
        mul_nonneg (inv_nonneg.2 hℓ_pos.le) (Finset.sum_nonneg fun j _ ↦ by positivity)
      calc
        (ℓ : ℝ)⁻¹ * |∑ j : Fin ℓ,
            (rffCenteredTerm ρ (param.1 j) (param.2 j) p.1.1 p.2.1 -
              rffCenteredTerm ρ (param.1 j) (param.2 j) (proj M p).1.1 (proj M p).2.1)|
          ≤ lipAvg param * dist p (proj M p) := by
              simp only [lipAvg]; rw [mul_assoc]; gcongr
        _ ≤ lipAvg param * (R * (1 / 2 : ℝ) ^ M) :=
            mul_le_mul_of_nonneg_left (hproj_dist M p) hlip_nonneg
        _ ≤ lipAvg param * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hM_rem hlip_nonneg
    have hp_tri := abs_add_le (err param (proj M p)) (err param p - err param (proj M p))
    rw [add_sub_cancel] at hp_tri
    have hM_bound := htel M; rw [hchain_M] at hM_bound; linarith
  have hterm0_exp : ∫ param, term0 param ∂(rffLaw ℓ ρ) ≤ C_init * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hb0 := bernstein_finset_sup_expectation_le hℓ ρ (G 0) (hG_ne 0)
      (fun g p ↦ rffCenteredTerm ρ p.1 p.2 g.1.1 g.2.1)
      (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) ≤ 3)
      (fun g _ ↦ rffCenteredTerm_measurable ρ g.1.1 g.2.1)
      (fun g _ p ↦ rffCenteredTerm_abs_le_three ρ p.1 p.2 g.1.1 g.2.1)
      (fun g _ ↦ integral_rffCenteredTerm_eq_zero ρ g.1.1 g.2.1)
      (fun g _ ↦ by
        have hsq_le : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
            (rffCenteredTerm ρ p.1 p.2 g.1.1 g.2.1) ^ 2 ≤ (3 : ℝ) ^ 2 := fun p ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (rffCenteredTerm_abs_le_three ρ p.1 p.2 g.1.1 g.2.1) 2
        exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (integrable_const ((3 : ℝ) ^ 2)) (ae_of_all _ hsq_le)).trans_eq
          (by simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]))
    have hcard0_pos : (1 : ℝ) ≤ ((G 0).card : ℝ) :=
      Nat.one_le_cast.2 (Finset.card_pos.2 (hG_ne 0))
    have hlog0 : Real.log (2 * ((G 0).card : ℝ)) ≤ Real.log 2 := by
      have hc : ((G 0).card : ℝ) ≤ 1 := by
        have h := hG_card 0; simp only [pow_zero, one_pow] at h; exact_mod_cast h
      exact Real.log_le_log (by linarith) (by linarith)
    have hsqrt0 : Real.sqrt (Real.log (2 * ((G 0).card : ℝ)) / (ℓ : ℝ)) ≤
        Real.sqrt (Real.log 2) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [hrpow_half, Real.sqrt_div (Real.log_nonneg (by linarith)), div_eq_mul_inv]; gcongr
    have heq_t0 : ∫ param, term0 param ∂(rffLaw ℓ ρ) =
        ∫ param, (G 0).sup' (hG_ne 0)
          (fun g ↦
            |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, rffCenteredTerm ρ (param.1 j) (param.2 j) g.1.1 g.2.1|)
        ∂(rffLaw ℓ ρ) :=
      integral_congr_ae (ae_of_all _ fun param ↦ by simp only [term0, herr_avg])
    rw [heq_t0]
    have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      ∫ param, (G 0).sup' (hG_ne 0)
          (fun g ↦
            |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, rffCenteredTerm ρ (param.1 j) (param.2 j) g.1.1 g.2.1|)
        ∂(rffLaw ℓ ρ)
        ≤ 2 * 3 * Real.sqrt (Real.log (2 * ((G 0).card : ℝ)) / (ℓ : ℝ)) +
            2 * 3 * Real.log (2 * ((G 0).card : ℝ)) / (ℓ : ℝ) := hb0
      _ ≤ 6 * (Real.sqrt (Real.log 2) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2)) +
            6 * Real.log 2 * (ℓ : ℝ)⁻¹ := by
          have h23 : (2 : ℝ) * 3 = 6 := by norm_num
          rw [h23, div_eq_mul_inv (6 * _)]; gcongr
      _ ≤ 6 * (Real.sqrt (Real.log 2) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2)) +
            6 * Real.log 2 * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by gcongr
      _ = C_init * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by simp only [C_init]; ring
  have htermM_exp (m : ℕ) :
      ∫ param, termM m param ∂(rffLaw ℓ ρ) ≤
        2 * (C_var * (R * (1 / 2 : ℝ) ^ m)) *
            Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ)) / (ℓ : ℝ)) +
          12 * (Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ))) / (ℓ : ℝ) := by
    let W_e (e : (s × s) × (s × s)) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
      rffCenteredTerm ρ p.1 p.2 e.1.1.1 e.1.2.1 - rffCenteredTerm ρ p.1 p.2 e.2.1.1 e.2.2.1
    have hW_bdd (e : (s × s) × (s × s)) (p : EuclideanSpace ℝ (Fin d) × ℝ) : |W_e e p| ≤ 6 := by
      have := abs_sub (rffCenteredTerm ρ p.1 p.2 e.1.1.1 e.1.2.1)
        (rffCenteredTerm ρ p.1 p.2 e.2.1.1 e.2.2.1)
      linarith [rffCenteredTerm_abs_le_three ρ p.1 p.2 e.1.1.1 e.1.2.1,
        rffCenteredTerm_abs_le_three ρ p.1 p.2 e.2.1.1 e.2.2.1]
    have hW_var (e : (s × s) × (s × s)) (he : e ∈ edgeSet m) :
        ∫ p, (W_e e p) ^ 2 ∂(ρ.prod uniformPhase) ≤ (C_var * (R * (1 / 2 : ℝ) ^ m)) ^ 2 := by
      rcases Finset.mem_image.1 he with ⟨g, _, rfl⟩
      have hpt_sq (p : EuclideanSpace ℝ (Fin d) × ℝ) :
          (W_e (g, proj m g) p) ^ 2 ≤
            (2 * ((8 * Real.pi) ^ 2 * ‖p.1‖ ^ 2 + (4 * Real.pi * M₁) ^ 2)) *
              (R * (1 / 2 : ℝ) ^ m) ^ 2 := by
        have hlip := (rffCenteredTerm_lipschitz ρ hρ_norm p.1 p.2
          (g.1.1, g.2.1) ((proj m g).1.1, (proj m g).2.1)).trans
          (mul_le_mul_of_nonneg_left (hproj_dist m g) (by positivity))
        have hsq1 : (W_e (g, proj m g) p) ^ 2 ≤
            ((8 * Real.pi * ‖p.1‖ + 4 * Real.pi * M₁) * (R * (1 / 2 : ℝ) ^ m)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        have hquad : (8 * Real.pi * ‖p.1‖ + 4 * Real.pi * M₁) ^ 2 ≤
            2 * ((8 * Real.pi) ^ 2 * ‖p.1‖ ^ 2 + (4 * Real.pi * M₁) ^ 2) := by
          nlinarith [sq_nonneg (8 * Real.pi * ‖p.1‖ - 4 * Real.pi * M₁)]
        calc
          (W_e (g, proj m g) p) ^ 2
            ≤ ((8 * Real.pi * ‖p.1‖ + 4 * Real.pi * M₁) * (R * (1 / 2 : ℝ) ^ m)) ^ 2 := hsq1
          _ = (8 * Real.pi * ‖p.1‖ + 4 * Real.pi * M₁) ^ 2 * (R * (1 / 2 : ℝ) ^ m) ^ 2 := by ring
          _ ≤ (2 * ((8 * Real.pi) ^ 2 * ‖p.1‖ ^ 2 + (4 * Real.pi * M₁) ^ 2)) *
                (R * (1 / 2 : ℝ) ^ m) ^ 2 := by gcongr
      have hint_lhs :
          Integrable (fun p ↦ (W_e (g, proj m g) p) ^ 2) (ρ.prod uniformPhase) :=
        Integrable.of_bound
          (((rffCenteredTerm_measurable ρ g.1.1 g.2.1).sub
            (rffCenteredTerm_measurable ρ (proj m g).1.1 (proj m g).2.1)).pow_const
            2).aestronglyMeasurable 36 (ae_of_all _ fun p ↦ by
            have hb := hW_bdd (g, proj m g) p
            dsimp only [W_e] at hb ⊢
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            nlinarith [abs_nonneg (rffCenteredTerm ρ p.1 p.2 g.1.1 g.2.1 -
              rffCenteredTerm ρ p.1 p.2 (proj m g).1.1 (proj m g).2.1)])
      have hfst_mp : MeasurePreserving Prod.fst (ρ.prod uniformPhase) ρ := measurePreserving_fst
      have hint_w2_prod :
          Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.1‖ ^ 2)
            (ρ.prod uniformPhase) :=
        hfst_mp.integrable_comp_of_integrable hρ_moment
      have hfst_sq :
          ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ‖p.1‖ ^ 2 ∂(ρ.prod uniformPhase) = M₂ := by
        have hmap := integral_map hfst_mp.measurable.aemeasurable
          (f := fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2)
          (hfst_mp.map_eq.symm ▸ hρ_moment.aestronglyMeasurable)
        rw [hfst_mp.map_eq] at hmap
        exact hmap.symm
      calc
        ∫ p, (W_e (g, proj m g) p) ^ 2 ∂(ρ.prod uniformPhase)
          ≤ ∫ p, (2 * ((8 * Real.pi) ^ 2 * ‖p.1‖ ^ 2 + (4 * Real.pi * M₁) ^ 2)) *
              (R * (1 / 2 : ℝ) ^ m) ^ 2 ∂(ρ.prod uniformPhase) :=
            integral_mono hint_lhs
              ((((hint_w2_prod.const_mul _).add (integrable_const _)).const_mul _).mul_const _)
              hpt_sq
        _ = (2 * ((8 * Real.pi) ^ 2 * (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ‖p.1‖ ^ 2
              ∂(ρ.prod uniformPhase)) + (4 * Real.pi * M₁) ^ 2)) * (R * (1 / 2 : ℝ) ^ m) ^ 2 := by
            rw [integral_mul_const, integral_const_mul,
              integral_add (hint_w2_prod.const_mul _) (integrable_const _),
              integral_const_mul, integral_const, Measure.real, measure_univ,
              ENNReal.toReal_one, one_smul]
        _ = (C_var * (R * (1 / 2 : ℝ) ^ m)) ^ 2 := by
            rw [hfst_sq, mul_pow C_var, hC_var_sq]
    have hbm := bernstein_finset_sup_expectation_le hℓ ρ (edgeSet m) (hedge_ne m) W_e
      (by norm_num : (0 : ℝ) < 6) (by positivity)
      (fun e _ ↦ (rffCenteredTerm_measurable ρ e.1.1.1 e.1.2.1).sub
        (rffCenteredTerm_measurable ρ e.2.1.1 e.2.2.1))
      (fun e _ p ↦ hW_bdd e p)
      (fun e _ ↦ by
        simp only [W_e]
        rw [integral_sub (integrable_rffCenteredTerm ρ _ _) (integrable_rffCenteredTerm ρ _ _),
          integral_rffCenteredTerm_eq_zero, integral_rffCenteredTerm_eq_zero, sub_self])
      hW_var
    have hlog_m : Real.log (2 * ((edgeSet m).card : ℝ)) ≤
        Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ)) := by
      have hcard_le : 2 * ((edgeSet m).card : ℝ) ≤ (2 : ℝ) ^ (1 + 2 * d * (m + 1)) := by
        have hc : ((edgeSet m).card : ℝ) ≤ (((2 ^ (m + 1)) ^ (2 * d) : ℕ) : ℝ) :=
          Nat.cast_le.2 (hedge_card m)
        have hpow_eq : ((2 : ℝ) ^ (m + 1)) ^ (2 * d) * 2 = (2 : ℝ) ^ (1 + 2 * d * (m + 1)) := by
          rw [← pow_mul, pow_add, pow_one]; ring
        push_cast at hc; linarith
      have hpos_m : 0 < 2 * ((edgeSet m).card : ℝ) := by
        have : 1 ≤ (edgeSet m).card := Finset.card_pos.2 (hedge_ne m); positivity
      calc
        Real.log (2 * ((edgeSet m).card : ℝ))
          ≤ Real.log ((2 : ℝ) ^ (1 + 2 * d * (m + 1))) := Real.log_le_log hpos_m hcard_le
        _ = ((1 + 2 * d * (m + 1) : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
        _ ≤ Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ)) := by
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          push_cast
          nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have heq_tm : ∫ param, termM m param ∂(rffLaw ℓ ρ) =
        ∫ param, (edgeSet m).sup' (hedge_ne m)
          (fun e ↦ |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, W_e e (param.1 j, param.2 j)|) ∂(rffLaw ℓ ρ) :=
      integral_congr_ae (ae_of_all _ fun param ↦ by
        simp only [termM, herr_avg, W_e, Finset.sum_sub_distrib, mul_sub])
    rw [heq_tm]
    have hlog_m_nonneg : 0 ≤ Real.log (2 * ((edgeSet m).card : ℝ)) := Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ ((edgeSet m).card : ℝ) :=
        Nat.one_le_cast.2 (Finset.card_pos.2 (hedge_ne m)); linarith)
    calc
      ∫ param, (edgeSet m).sup' (hedge_ne m)
          (fun e ↦ |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, W_e e (param.1 j, param.2 j)|) ∂(rffLaw ℓ ρ)
        ≤ 2 * (C_var * (R * (1 / 2 : ℝ) ^ m)) *
              Real.sqrt (Real.log (2 * ((edgeSet m).card : ℝ)) / (ℓ : ℝ)) +
            2 * 6 * Real.log (2 * ((edgeSet m).card : ℝ)) / (ℓ : ℝ) := hbm
      _ ≤ 2 * (C_var * (R * (1 / 2 : ℝ) ^ m)) *
              Real.sqrt (Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ)) / (ℓ : ℝ)) +
            12 * (Real.log 2 * (1 + 2 * (d : ℝ)) * ((m + 1 : ℝ))) / (ℓ : ℝ) := by gcongr; norm_num
  have hint_termM (m : ℕ) : Integrable (termM m) (rffLaw ℓ ρ) :=
    integrable_finset_sup'_abs_bound (B := 6) (edgeSet m) (hedge_ne m)
      (fun e param ↦ err param e.1 - err param e.2)
      (fun e _ ↦ ((herr_cont_raw e.1).sub (herr_cont_raw e.2)).measurable)
      (fun e _ param ↦ by
        have h1 := herr_bdd param e.1; have h2 := herr_bdd param e.2
        linarith [abs_sub (err param e.1) (err param e.2)])
  have hint_term0 : Integrable term0 (rffLaw ℓ ρ) :=
    integrable_finset_sup'_abs_bound (B := 3) (G 0) (hG_ne 0) (fun g param ↦ err param g)
      (fun g _ ↦ (herr_cont_raw g).measurable) (fun g _ param ↦ herr_bdd param g)
  have hint_sum_chain := integrable_finsetSum (Finset.range M) fun m _ ↦ hint_termM m
  have hsum_chain_exp :
      ∫ param, (∑ m ∈ Finset.range M, termM m param) ∂(rffLaw ℓ ρ) ≤
        (C_chain1 + C_chain2) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [integral_finsetSum (Finset.range M) fun m _ ↦ hint_termM m]
    exact (Finset.sum_le_sum fun m _ ↦ htermM_exp m).trans
      (rff_dyadic_sum_bound hC_var hR hℓ hM_two)
  calc
    ∫ param, supErr param ∂(rffLaw ℓ ρ)
      ≤ ∫ param, (term0 param + (∑ m ∈ Finset.range M, termM m param) +
          lipAvg param * (ℓ : ℝ) ^ (-(1 : ℝ) / 2)) ∂(rffLaw ℓ ρ) :=
        integral_mono hint_sup
          ((hint_term0.add hint_sum_chain).add (hint_lip.mul_const _)) hchain_pt
    _ = (∫ param, term0 param ∂(rffLaw ℓ ρ)) + (∫ param, (∑ m ∈ Finset.range M, termM m param)
          ∂(rffLaw ℓ ρ)) + (∫ param, lipAvg param ∂(rffLaw ℓ ρ)) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [integral_add (f := fun param ↦ term0 param + ∑ m ∈ Finset.range M, termM m param)
              (g := fun param ↦ lipAvg param * (ℓ : ℝ) ^ (-(1 : ℝ) / 2))
              (hint_term0.add hint_sum_chain) (hint_lip.mul_const _),
          integral_add (f := term0) (g := fun param ↦ ∑ m ∈ Finset.range M, termM m param)
              hint_term0 hint_sum_chain, integral_mul_const]
    _ ≤ C_init * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) + (C_chain1 + C_chain2) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) +
          C_lip * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by rw [hint_lip_eq]; gcongr
    _ = (C_init + C_chain1 + C_chain2 + C_lip) * (ℓ : ℝ) ^ (-(1 : ℝ) / 2) := by ring

end Papers.arxiv_2011_04026
