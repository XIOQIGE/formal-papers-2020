module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amjad Hussain, Naqash Sarfraz, "Boundedness
   of weighted multilinear $p$-adic Hardy operator on Herz type spaces", arXiv:2003.02009 (v1),
   https://arxiv.org/abs/2003.02009. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_02009.TruncatedBoxes

/-!
# Morrey-Herz Truncated Lower Bounds and Full-Weight Operator Comparisons

This module establishes the truncated-weight lower bounds for $H^{p, m}_\psi$ and
$H^{p, m, *}_\psi$ on Morrey-Herz spaces $M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}$, together
with pointwise and a.e. comparisons between truncated and full Hardy operators and local box
finiteness criteria.

## Main declarations

* `Papers.arxiv_2003_02009.padicMorreyHerzENorm_padicMultilinearHardy_trunc_ge`,
  `Papers.arxiv_2003_02009.padicMorreyHerzENorm_padicMultilinearHardyDual_trunc_ge`:
  sharp truncated-weight lower bounds on Morrey-Herz radial test functions.
* `Papers.arxiv_2003_02009.enorm_padicMultilinearHardy_trunc_le_enorm`,
  `Papers.arxiv_2003_02009.enorm_padicMultilinearHardyDual_trunc_le_enorm`,
  `Papers.arxiv_2003_02009.ae_enorm_padicMultilinearHardy_trunc_le_of_ae_lt_top`,
  `Papers.arxiv_2003_02009.ae_enorm_padicMultilinearHardyDual_trunc_le_of_ae_lt_top`:
  full-weight comparisons for extended Lebesgue and Bochner Hardy operators.
* `Papers.arxiv_2003_02009.ae_padicMultilinearHardyENorm_padicPowerTail_lt_top`,
  `Papers.arxiv_2003_02009.ae_padicMultilinearHardyDualENorm_padicPowerHead_lt_top`:
  a.e. finiteness of Hardy integrals on radial test functions from local box finiteness.
* `Papers.arxiv_2003_02009.forall_box_lintegral_lt_top_of_homWeight`,
  `Papers.arxiv_2003_02009.forall_box_lintegral_lt_top_of_dualHomWeight`,
  `Papers.arxiv_2003_02009.forall_box_lintegral_lt_top_of_morreyWeight`,
  `Papers.arxiv_2003_02009.forall_box_lintegral_lt_top_of_dualMorreyWeight`:
  local box finiteness implied by global weight finiteness.

## Source correspondence

* `main.tex`:
  - Section 3 (lines 225–285): Morrey-Herz scaling and truncated box lower bounds
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section MorreyHerzTruncatedLowerBounds

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Truncated-weight lower bound on $M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}$ for $H^{p, m}_\psi$
applied to `padicPowerTail`. -/
theorem padicMorreyHerzENorm_padicMultilinearHardy_trunc_ge [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ : ℝ} (lam₀ : ℝ) (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (l M : ℕ) :
    padicMultilinearHardyMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) (fun _ ↦ lam₀ / m)
          (padicTruncWeight p m ψ l M) *
        (∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
          (padicPowerFn p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) ≤
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M)
          (fun i ↦ padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsub_pos : 0 < 1 - (p : ℝ) ^ (-(n : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hn_pos))
  have hr₀ : ENNReal.ofReal P₀ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hP₀
  have hr_top : ENNReal.ofReal P₀ ≠ ∞ := ENNReal.ofReal_ne_top
  let s : Fin m → ℝ := fun i ↦ α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ := fun i ↦ padicPowerTail p n (s i)
  let I : ℝ := ∫ t, (∏ i : Fin m, ‖t i‖ ^ (-s i)) *
    (padicTruncWeight p m ψ l M t).toReal ∂(padicUnitsPowMeasure p m)
  have hI_int : Integrable (fun t ↦ (∏ i : Fin m, ‖t i‖ ^ (-s i)) *
      (padicTruncWeight p m ψ l M t).toReal) (padicUnitsPowMeasure p m) :=
    integrable_rpow_prod_mul_trunc p m hψ l M (fun i ↦ -s i)
  have hI_nonneg : 0 ≤ I := integral_nonneg fun t ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ENNReal.toReal_nonneg
  have hW_eq_I : padicMultilinearHardyMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
      (fun _ ↦ lam₀ / m) (padicTruncWeight p m ψ l M) = ENNReal.ofReal I := by
    rw [padicMultilinearHardyMorreyWeight_def, ofReal_integral_eq_lintegral_ofReal hI_int
      (ae_of_all _ fun t ↦ mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t _
    by_cases hbox : t ∈ padicUnitsBox p m l
    · have htoReal : ENNReal.ofReal ((padicTruncWeight p m ψ l M t).toReal) =
          padicTruncWeight p m ψ l M t :=
        ENNReal.ofReal_toReal (padicTruncWeight_ne_top p m ψ l M t)
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        htoReal]
      congr 1
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have ht_nz : t i ≠ 0 := ne_zero_of_mem_padicUnitsBox p m hbox i
      have ht_pos : 0 < ‖t i‖ := norm_pos_iff.mpr ht_nz
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_rpow_of_pos ht_pos]
    · have h0 : padicTruncWeight p m ψ l M t = 0 := Set.indicator_of_notMem hbox _
      simp [h0]
  have hsum_s : ∑ i : Fin m, s i = α₀ + (n : ℝ) / Q₀ - lam₀ := by
    simp only [s, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, hα]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp
  have heval_sphere : ∀ {k : ℤ}, (l : ℤ) ≤ k → ∀ {x : Fin n → ℚ_[p]},
      x ∈ padicOriginSphere p n k →
      padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f x =
        (p : ℝ) ^ (-(k : ℝ) * (α₀ + (n : ℝ) / Q₀ - lam₀)) * I := by
    intro k hk x hx
    rw [padicMultilinearHardy_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t _
    by_cases hbox : t ∈ padicUnitsBox p m l
    · have hprod : (∏ i : Fin m, f i (t i • x)) =
          (p : ℝ) ^ (-(k : ℝ) * (α₀ + (n : ℝ) / Q₀ - lam₀)) *
            (∏ i : Fin m, ‖t i‖ ^ (-s i)) := by
        simp_rw [f, padicPowerTail_smul_of_mem_box p n m hbox hk hx]
        rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hp_pos, ← Finset.mul_sum, hsum_s]
      rw [hprod, mul_assoc]
    · have h0 : padicTruncWeight p m ψ l M t = 0 := Set.indicator_of_notMem hbox _
      simp [h0]
  have hmeas_op : AEStronglyMeasurable
      (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardy p n m
      (aemeasurable_padicTruncWeight p m hψ l M)
      (fun i ↦ aestronglyMeasurable_padicPowerTail p n (s i))
  have hpartial : ∀ N : ℕ,
      ENNReal.ofReal I * ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) *
        (∑ r_idx ∈ Finset.range (N + 1),
          (ENNReal.ofReal ((p : ℝ) ^ (-(P₀ * lam₀)))) ^ r_idx) ^ (1 / P₀) ≤
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) := by
    intro N
    set k₀ : ℤ := (l : ℤ) + (N : ℤ)
    refine le_trans ?_ (padicMorreyHerzTruncENorm_le p n α₀ P₀ Q₀ lam₀ k₀ _)
    rw [padicMorreyHerzTruncENorm_def, eFamLpNorm_eq_tsum hr₀ hr_top, ENNReal.toReal_ofReal hP₀.le]
    let g_term : ℤ → ℝ≥0∞ := fun k ↦
      (if k ≤ k₀ then
        ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k))
      else 0) ^ P₀
    have hsum_ge :
        ∑ r_idx ∈ Finset.range (N + 1), g_term (k₀ - (r_idx : ℤ)) ≤ ∑' k : ℤ, g_term k := by
      let φ : ℕ → ℤ := fun r_idx ↦ k₀ - (r_idx : ℤ)
      have hφ_inj : Function.Injective φ :=
        fun _ _ h ↦ Int.natCast_inj.mp (sub_right_injective h)
      calc ∑ r_idx ∈ Finset.range (N + 1), g_term (φ r_idx)
        _ = ∑ k ∈ (Finset.range (N + 1)).image φ, g_term k :=
            (Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h)).symm
        _ ≤ ∑' k : ℤ, g_term k := sum_le_tsum ((Finset.range (N + 1)).image φ)
    have hterm_val : ∀ r_idx ∈ Finset.range (N + 1),
        g_term (k₀ - (r_idx : ℤ)) =
          (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ ((k₀ : ℝ) * lam₀)) *
            ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀))) ^ P₀ *
            (ENNReal.ofReal ((p : ℝ) ^ (-(P₀ * lam₀)))) ^ r_idx := by
      intro r_idx hr_mem
      have hr_le : r_idx ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
      set k : ℤ := k₀ - (r_idx : ℤ)
      have hk_le : k ≤ k₀ := by omega
      have hk_ge_l : (l : ℤ) ≤ k := by omega
      dsimp only [g_term]
      simp only [hk_le, ↓reduceIte]
      rw [eLpNorm_sphere_of_eq_const p n hQ₀ k (mul_nonneg (by positivity) hI_nonneg) hmeas_op
        (fun x hx ↦ heval_sphere hk_ge_l hx),
        ← ENNReal.ofReal_pow (by positivity),
        ← Real.rpow_natCast ((p : ℝ) ^ (-(P₀ * lam₀))),
        ← Real.rpow_mul hp_pos.le (-(P₀ * lam₀)) (r_idx : ℝ)]
      refine ennreal_sphere_rpow_term_eq hp_pos hI_nonneg hP₀ hsub_pos ?_
      have hk_cast : (k : ℝ) = (k₀ : ℝ) - (r_idx : ℝ) := by
        dsimp only [k]
        push_cast
        rfl
      rw [hk_cast]
      ring
    have hfinset :
        ∑ r_idx ∈ Finset.range (N + 1), g_term (k₀ - (r_idx : ℤ)) =
          (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ ((k₀ : ℝ) * lam₀)) *
            ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀))) ^ P₀ *
            ∑ r_idx ∈ Finset.range (N + 1),
              (ENNReal.ofReal ((p : ℝ) ^ (-(P₀ * lam₀)))) ^ r_idx := by
      rw [Finset.sum_congr rfl hterm_val, ← Finset.mul_sum]
    have hcancel : ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam₀)) *
        (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ ((k₀ : ℝ) * lam₀)) *
          ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀))) =
        ENNReal.ofReal I * ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) := by
      calc ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam₀)) *
            (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ ((k₀ : ℝ) * lam₀)) *
              ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)))
        _ = ENNReal.ofReal I *
              (ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam₀)) *
                ENNReal.ofReal ((p : ℝ) ^ ((k₀ : ℝ) * lam₀))) *
              ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) := by ring
        _ = ENNReal.ofReal I * ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hp_pos, neg_mul,
              neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    calc ENNReal.ofReal I * ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) *
          (∑ r_idx ∈ Finset.range (N + 1),
            (ENNReal.ofReal ((p : ℝ) ^ (-(P₀ * lam₀)))) ^ r_idx) ^ (1 / P₀)
      _ = ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam₀)) *
            ((ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ ((k₀ : ℝ) * lam₀)) *
              ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀))) ^ P₀ *
              ∑ r_idx ∈ Finset.range (N + 1),
                (ENNReal.ofReal ((p : ℝ) ^ (-(P₀ * lam₀)))) ^ r_idx) ^ (1 / P₀) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hP₀.ne', ENNReal.rpow_one,
            ← mul_assoc, hcancel]
      _ = ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam₀)) *
            (∑ r_idx ∈ Finset.range (N + 1), g_term (k₀ - (r_idx : ℤ))) ^ (1 / P₀) := by
          rw [hfinset]
      _ ≤ ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam₀)) *
            (∑' k : ℤ, g_term k) ^ (1 / P₀) := by
          gcongr
  rw [hW_eq_I, prod_padicMorreyHerzENorm_padicPowerFn p n m α lam₀ hP₀ hQ₀, ← mul_assoc]
  set r_geom : ℝ≥0∞ := ENNReal.ofReal ((p : ℝ) ^ (-(P₀ * lam₀)))
  have htsum_sup : ∑' r_idx : ℕ, r_geom ^ r_idx =
      ⨆ N : ℕ, ∑ r_idx ∈ Finset.range (N + 1), r_geom ^ r_idx := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine le_antisymm ?_
      (iSup_le fun N ↦ le_iSup (fun n ↦ ∑ i ∈ Finset.range n, r_geom ^ i) (N + 1))
    refine iSup_le fun n ↦ ?_
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact bot_le
    | succ k =>
      exact le_iSup (fun n ↦ ∑ i ∈ Finset.range (n + 1), r_geom ^ i) k
  let φ := (ENNReal.strictMono_rpow_of_pos (one_div_pos.mpr hP₀)).orderIsoOfSurjective _
    (ENNReal.rpow_left_bijective (one_div_pos.mpr hP₀).ne').2
  have hrpow_sup : (∑' r_idx : ℕ, r_geom ^ r_idx) ^ (1 / P₀) =
      ⨆ N : ℕ, (∑ r_idx ∈ Finset.range (N + 1), r_geom ^ r_idx) ^ (1 / P₀) := by
    change φ (∑' r_idx : ℕ, r_geom ^ r_idx) =
      ⨆ N : ℕ, φ (∑ r_idx ∈ Finset.range (N + 1), r_geom ^ r_idx)
    rw [htsum_sup, φ.map_iSup]
  rw [hrpow_sup, ENNReal.mul_iSup]
  exact iSup_le hpartial

/-- Truncated-weight lower bound on $M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}$ for
$H^{p, m, *}_\psi$ applied to `padicPowerHead`. -/
theorem padicMorreyHerzENorm_padicMultilinearHardyDual_trunc_ge [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ : ℝ} (lam₀ : ℝ) (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (l M : ℕ) :
    padicMultilinearHardyDualMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) (fun _ ↦ lam₀ / m)
          (padicTruncWeight p m ψ l M) *
        (∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
          (padicPowerFn p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) ≤
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M)
          (fun i ↦ padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsub_pos : 0 < 1 - (p : ℝ) ^ (-(n : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hn_pos))
  have hr₀ : ENNReal.ofReal P₀ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hP₀
  have hr_top : ENNReal.ofReal P₀ ≠ ∞ := ENNReal.ofReal_ne_top
  let s : Fin m → ℝ := fun i ↦ α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ := fun i ↦ padicPowerHead p n (s i)
  let I : ℝ := ∫ t, (∏ i : Fin m, ‖t i‖ ^ (s i - n)) *
    (padicTruncWeight p m ψ l M t).toReal ∂(padicUnitsPowMeasure p m)
  have hI_int : Integrable (fun t ↦ (∏ i : Fin m, ‖t i‖ ^ (s i - n)) *
      (padicTruncWeight p m ψ l M t).toReal) (padicUnitsPowMeasure p m) :=
    integrable_rpow_prod_mul_trunc p m hψ l M (fun i ↦ s i - n)
  have hI_nonneg : 0 ≤ I := integral_nonneg fun t ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ENNReal.toReal_nonneg
  have hW_eq_I : padicMultilinearHardyDualMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
      (fun _ ↦ lam₀ / m) (padicTruncWeight p m ψ l M) = ENNReal.ofReal I := by
    rw [padicMultilinearHardyDualMorreyWeight_def, ofReal_integral_eq_lintegral_ofReal hI_int
      (ae_of_all _ fun t ↦ mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t _
    by_cases hbox : t ∈ padicUnitsBox p m l
    · have htoReal : ENNReal.ofReal ((padicTruncWeight p m ψ l M t).toReal) =
          padicTruncWeight p m ψ l M t :=
        ENNReal.ofReal_toReal (padicTruncWeight_ne_top p m ψ l M t)
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        htoReal]
      congr 1
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have ht_nz : t i ≠ 0 := ne_zero_of_mem_padicUnitsBox p m hbox i
      have ht_pos : 0 < ‖t i‖ := norm_pos_iff.mpr ht_nz
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_rpow_of_pos ht_pos]
      congr 2
      dsimp only [s]
      ring
    · have h0 : padicTruncWeight p m ψ l M t = 0 := Set.indicator_of_notMem hbox _
      simp [h0]
  have hsum_s : ∑ i : Fin m, s i = α₀ + (n : ℝ) / Q₀ - lam₀ := by
    simp only [s, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, hα]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp
  have heval_sphere : ∀ {k : ℤ}, (l : ℤ) ≤ k → ∀ {x : Fin n → ℚ_[p]},
      x ∈ padicOriginSphere p n (-k) →
      padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f x =
        (p : ℝ) ^ ((k : ℝ) * (α₀ + (n : ℝ) / Q₀ - lam₀)) * I := by
    intro k hk x hx
    rw [padicMultilinearHardyDual_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t _
    by_cases hbox : t ∈ padicUnitsBox p m l
    · have hprod : (∏ i : Fin m, f i ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ))) =
          (p : ℝ) ^ ((k : ℝ) * (α₀ + (n : ℝ) / Q₀ - lam₀)) *
            (∏ i : Fin m, ‖t i‖ ^ (s i - n)) := by
        simp_rw [f, padicPowerHead_inv_smul_of_mem_box p n m hbox hk hx]
        rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hp_pos, ← Finset.mul_sum, hsum_s]
      rw [hprod, mul_assoc]
    · have h0 : padicTruncWeight p m ψ l M t = 0 := Set.indicator_of_notMem hbox _
      simp [h0]
  have hmeas_op : AEStronglyMeasurable
      (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardyDual p n m
      (aemeasurable_padicTruncWeight p m hψ l M)
      (fun i ↦ aestronglyMeasurable_padicPowerHead p n (s i))
  refine le_trans ?_ (padicMorreyHerzTruncENorm_le p n α₀ P₀ Q₀ lam₀ (-(l : ℤ)) _)
  rw [padicMorreyHerzTruncENorm_def, eFamLpNorm_eq_tsum hr₀ hr_top, ENNReal.toReal_ofReal hP₀.le]
  have hge_tail :
      ∑' r_idx : ℕ,
        (ENNReal.ofReal ((p : ℝ) ^ ((-(((l : ℤ) + r_idx : ℤ)) : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
            (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n (-((l : ℤ) + r_idx))))) ^ P₀ ≤
      ∑' k : ℤ,
        (if k ≤ -(l : ℤ) then
          ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
            eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
              (ENNReal.ofReal Q₀)
              ((padicVecHaar p n).restrict (padicOriginSphere p n k))
        else 0) ^ P₀ := by
    let u : ℤ → ℝ≥0∞ := fun k ↦
      (if k ≤ -(l : ℤ) then
        ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
            (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k))
      else 0) ^ P₀
    have hu_eq : ∑' r_idx : ℕ,
        (ENNReal.ofReal ((p : ℝ) ^ ((-(((l : ℤ) + r_idx : ℤ)) : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
            (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n (-((l : ℤ) + r_idx))))) ^ P₀ =
        ∑' k : ℤ, u k := by
      rw [tsum_int_of_le_support (-(l : ℤ)) u (fun k hk ↦ by
        dsimp only [u]
        split_ifs with hle
        · exact False.elim (not_le.mpr hk hle)
        · exact ENNReal.zero_rpow_of_pos hP₀)]
      refine tsum_congr fun r_idx ↦ ?_
      have hsub : -(l : ℤ) - (r_idx : ℤ) = -((l : ℤ) + r_idx) := by omega
      have hle' : -((l : ℤ) + (r_idx : ℤ)) ≤ -(l : ℤ) := by omega
      dsimp only [u]
      rw [hsub]
      simp only [hle', ↓reduceIte, Int.cast_neg]
    exact hu_eq.le
  have hterm_eq : ∀ r_idx : ℕ,
      (ENNReal.ofReal ((p : ℝ) ^ ((-(((l : ℤ) + r_idx : ℤ)) : ℝ) * α₀)) *
        eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
          (ENNReal.ofReal Q₀)
          ((padicVecHaar p n).restrict (padicOriginSphere p n (-((l : ℤ) + r_idx))))) ^ P₀ =
      (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * lam₀)) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀))) ^ P₀ *
        (ENNReal.ofReal ((p : ℝ) ^ (-(P₀ * lam₀)))) ^ r_idx := by
    intro r_idx
    set k : ℤ := (l : ℤ) + r_idx
    have hk : (l : ℤ) ≤ k := by omega
    rw [eLpNorm_sphere_of_eq_const p n hQ₀ (-k) (mul_nonneg (by positivity) hI_nonneg) hmeas_op
      (fun x hx ↦ heval_sphere hk hx),
      ← ENNReal.ofReal_pow (by positivity),
      ← Real.rpow_natCast ((p : ℝ) ^ (-(P₀ * lam₀))),
      ← Real.rpow_mul hp_pos.le (-(P₀ * lam₀)) (r_idx : ℝ)]
    refine ennreal_sphere_rpow_term_eq hp_pos hI_nonneg hP₀ hsub_pos ?_
    have hk_cast : (k : ℝ) = (l : ℝ) + (r_idx : ℝ) := by
      dsimp only [k]
      push_cast
      rfl
    have hneg_k_cast : ((-k : ℤ) : ℝ) = -((l : ℝ) + (r_idx : ℝ)) := by
      rw [Int.cast_neg, hk_cast]
    rw [hneg_k_cast, hk_cast]
    ring
  have hcancel : ENNReal.ofReal ((p : ℝ) ^ (-((-(l : ℤ) : ℤ) : ℝ) * lam₀)) *
      (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * lam₀)) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀))) =
      ENNReal.ofReal I * ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) := by
    have hneg_neg : (-((-(l : ℤ) : ℤ) : ℝ)) = (l : ℝ) := by simp
    rw [hneg_neg]
    calc ENNReal.ofReal ((p : ℝ) ^ ((l : ℝ) * lam₀)) *
          (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * lam₀)) *
            ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)))
      _ = ENNReal.ofReal I *
            (ENNReal.ofReal ((p : ℝ) ^ ((l : ℝ) * lam₀)) *
              ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * lam₀))) *
            ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) := by ring
      _ = ENNReal.ofReal I * ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hp_pos, neg_mul,
            add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  rw [hW_eq_I, prod_padicMorreyHerzENorm_padicPowerFn p n m α lam₀ hP₀ hQ₀, ← mul_assoc]
  calc ENNReal.ofReal I * ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) *
        (∑' r_idx : ℕ, (ENNReal.ofReal ((p : ℝ) ^ (-(P₀ * lam₀)))) ^ r_idx) ^ (1 / P₀)
    _ = ENNReal.ofReal ((p : ℝ) ^ (-((-(l : ℤ) : ℤ) : ℝ) * lam₀)) *
          ((ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * lam₀)) *
            ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀))) ^ P₀ *
            ∑' r_idx : ℕ, (ENNReal.ofReal ((p : ℝ) ^ (-(P₀ * lam₀)))) ^ r_idx) ^ (1 / P₀) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hP₀.ne', ENNReal.rpow_one,
          ← mul_assoc, hcancel]
    _ = ENNReal.ofReal ((p : ℝ) ^ (-((-(l : ℤ) : ℤ) : ℝ) * lam₀)) *
          (∑' r_idx : ℕ,
            (ENNReal.ofReal ((p : ℝ) ^ ((-(((l : ℤ) + r_idx : ℤ)) : ℝ) * α₀)) *
              eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
                (ENNReal.ofReal Q₀)
                ((padicVecHaar p n).restrict (padicOriginSphere p n (-((l : ℤ) + r_idx))))) ^
              P₀) ^ (1 / P₀) := by
        simp_rw [hterm_eq]
        rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal ((p : ℝ) ^ (-((-(l : ℤ) : ℤ) : ℝ) * lam₀)) *
          (∑' k : ℤ,
            (if k ≤ -(l : ℤ) then
              ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
                eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
                  (ENNReal.ofReal Q₀)
                  ((padicVecHaar p n).restrict (padicOriginSphere p n k))
            else 0) ^ P₀) ^ (1 / P₀) := by
        gcongr

end MorreyHerzTruncatedLowerBounds

section FullWeightComparisons

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- For any nonnegative inputs `f i`, the truncated Bochner operator
`padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f` is bounded pointwise in `‖·‖ₑ`
by `padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)`. -/
theorem enorm_padicMultilinearHardy_trunc_le_enorm
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf_nonneg : ∀ i x, 0 ≤ f i x) (l M : ℕ) (x : Fin n → ℚ_[p]) :
    ‖padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f x‖ₑ ≤
      padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x := by
  by_cases hint : Integrable
      (fun t ↦ (∏ i : Fin m, f i (t i • x)) * (padicTruncWeight p m ψ l M t).toReal)
      (padicUnitsPowMeasure p m)
  · have hnonneg : 0 ≤ᵐ[padicUnitsPowMeasure p m]
        fun t ↦ (∏ i : Fin m, f i (t i • x)) * (padicTruncWeight p m ψ l M t).toReal :=
      ae_of_all _ fun t ↦ mul_nonneg
        (Finset.prod_nonneg fun i _ ↦ hf_nonneg i (t i • x)) ENNReal.toReal_nonneg
    have hval_nn : 0 ≤ padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f x :=
      integral_nonneg_of_ae hnonneg
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hval_nn, padicMultilinearHardy_def,
      ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    refine lintegral_mono fun t ↦ ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ hf_nonneg i (t i • x)),
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hf_nonneg i (t i • x)]
    refine mul_le_mul' (Finset.prod_le_prod fun i _ ↦ ?_)
      (ENNReal.ofReal_toReal_le.trans (padicTruncWeight_le p m ψ l M t))
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg i (t i • x))]
  · rw [padicMultilinearHardy_def, integral_undef hint, eNorm_zero]
    exact bot_le

/-- For any nonnegative inputs `f i`, the truncated Bochner dual operator
`padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f` is bounded pointwise in `‖·‖ₑ`
by `padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)`. -/
theorem enorm_padicMultilinearHardyDual_trunc_le_enorm
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf_nonneg : ∀ i x, 0 ≤ f i x) (l M : ℕ) (x : Fin n → ℚ_[p]) :
    ‖padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f x‖ₑ ≤
      padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x := by
  by_cases hint : Integrable
      (fun t ↦ (∏ i : Fin m, f i ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ))) *
        (padicTruncWeight p m ψ l M t).toReal)
      (padicUnitsPowMeasure p m)
  · have hnonneg : 0 ≤ᵐ[padicUnitsPowMeasure p m]
        fun t ↦ (∏ i : Fin m, f i ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ))) *
          (padicTruncWeight p m ψ l M t).toReal :=
      ae_of_all _ fun t ↦ mul_nonneg
        (Finset.prod_nonneg fun i _ ↦
          mul_nonneg (hf_nonneg i ((t i)⁻¹ • x)) (Real.rpow_nonneg (norm_nonneg _) _))
        ENNReal.toReal_nonneg
    have hval_nn : 0 ≤ padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f x :=
      integral_nonneg_of_ae hnonneg
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hval_nn, padicMultilinearHardyDual_def,
      ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    refine lintegral_mono fun t ↦ ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦
        mul_nonneg (hf_nonneg i ((t i)⁻¹ • x)) (Real.rpow_nonneg (norm_nonneg _) _)),
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        mul_nonneg (hf_nonneg i ((t i)⁻¹ • x)) (Real.rpow_nonneg (norm_nonneg _) _)]
    refine mul_le_mul' (Finset.prod_le_prod fun i _ ↦ ?_)
      (ENNReal.ofReal_toReal_le.trans (padicTruncWeight_le p m ψ l M t))
    dsimp only
    rw [ENNReal.ofReal_mul (hf_nonneg i ((t i)⁻¹ • x))]
    gcongr
    · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg i ((t i)⁻¹ • x))]
    · rw [← abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.eNorm_eq_ofReal_abs]
      exact enorm_norm_rpow_neg_le p (t i) n
  · rw [padicMultilinearHardyDual_def, integral_undef hint, eNorm_zero]
    exact bot_le

/-- When `padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞` a.e. and `f i ≥ 0`,
the truncated Bochner operator `padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f`
is bounded a.e. in `‖·‖ₑ` by the full Bochner operator `padicMultilinearHardy p n m ψ f`. -/
theorem ae_enorm_padicMultilinearHardy_trunc_le_of_ae_lt_top
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf_meas : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n))
    (hf_nonneg : ∀ i x, 0 ≤ f i x)
    (hfin : ∀ᵐ x ∂(padicVecHaar p n),
      padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞)
    (l M : ℕ) :
    ∀ᵐ x ∂(padicVecHaar p n),
      ‖padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f x‖ₑ ≤
        ‖padicMultilinearHardy p n m ψ f x‖ₑ := by
  have hprod_full := aestronglyMeasurable_hardyIntegrand_swap_real p n m hψ hf_meas
  have hprod_trunc := aestronglyMeasurable_hardyIntegrand_swap_real p n m
    (aemeasurable_padicTruncWeight p m hψ l M) hf_meas
  have hprod_enorm := aemeasurable_hardyIntegrand_swap p n m hψ (fun i ↦ (hf_meas i).eNorm)
  filter_upwards [hprod_full.prodMk_left, hprod_trunc.prodMk_left,
    hprod_enorm.aestronglyMeasurable.prodMk_left, hfin] with
    x hx_meas_full hx_meas_trunc hx_meas_enorm hx_fin
  have hae_fin_t : ∀ᵐ t ∂(padicUnitsPowMeasure p m),
      (∏ i : Fin m, ‖f i (t i • x)‖ₑ) * ψ t < ∞ :=
    ae_lt_top' hx_meas_enorm.aemeasurable hx_fin.ne
  have hae_le : (fun t ↦ (∏ i : Fin m, f i (t i • x)) * (padicTruncWeight p m ψ l M t).toReal)
      ≤ᵐ[padicUnitsPowMeasure p m]
      fun t ↦ (∏ i : Fin m, f i (t i • x)) * (ψ t).toReal := by
    filter_upwards [hae_fin_t] with t ht
    have hnn : 0 ≤ ∏ i : Fin m, f i (t i • x) :=
      Finset.prod_nonneg fun i _ ↦ hf_nonneg i (t i • x)
    have hprod_enorm_eq : ENNReal.ofReal (∏ i : Fin m, f i (t i • x)) =
        ∏ i : Fin m, ‖f i (t i • x)‖ₑ := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hf_nonneg i (t i • x)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg i (t i • x))]
    rw [← hprod_enorm_eq] at ht
    exact mul_toReal_le_of_mul_ne_top hnn (padicTruncWeight_le p m ψ l M t) ht.ne
  have hint_full : Integrable
      (fun t ↦ (∏ i : Fin m, f i (t i • x)) * (ψ t).toReal) (padicUnitsPowMeasure p m) := by
    refine ⟨hx_meas_full, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hx_fin
    rw [eNorm_mul, enorm_finset_prod_real]
    exact mul_le_mul_right
      (enorm_eq_ofReal_of_nonneg ENNReal.toReal_nonneg ▸ ENNReal.ofReal_toReal_le) _
  have hint_trunc : Integrable
      (fun t ↦ (∏ i : Fin m, f i (t i • x)) * (padicTruncWeight p m ψ l M t).toReal)
      (padicUnitsPowMeasure p m) :=
    hint_full.mono' hx_meas_trunc (by
      filter_upwards [hae_le] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ ↦ hf_nonneg i (t i • x)) ENNReal.toReal_nonneg)]
      exact ht)
  have hval_nn : 0 ≤ padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f x :=
    integral_nonneg fun t ↦ mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ hf_nonneg i (t i • x)) ENNReal.toReal_nonneg
  have hval_le : padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f x ≤
      padicMultilinearHardy p n m ψ f x :=
    integral_mono_ae hint_trunc hint_full hae_le
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hval_nn,
    abs_of_nonneg (hval_nn.trans hval_le)]
  exact ENNReal.ofReal_le_ofReal hval_le

/-- When `padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞` a.e. and
`f i ≥ 0`, the truncated Bochner dual operator
`padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f` is bounded a.e. in `‖·‖ₑ` by
`padicMultilinearHardyDual p n m ψ f`. -/
theorem ae_enorm_padicMultilinearHardyDual_trunc_le_of_ae_lt_top
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf_meas : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n))
    (hf_nonneg : ∀ i x, 0 ≤ f i x)
    (hfin : ∀ᵐ x ∂(padicVecHaar p n),
      padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞)
    (l M : ℕ) :
    ∀ᵐ x ∂(padicVecHaar p n),
      ‖padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f x‖ₑ ≤
        ‖padicMultilinearHardyDual p n m ψ f x‖ₑ := by
  have hprod_full := aestronglyMeasurable_hardyDualIntegrand_swap_real p n m hψ hf_meas
  have hprod_trunc := aestronglyMeasurable_hardyDualIntegrand_swap_real p n m
    (aemeasurable_padicTruncWeight p m hψ l M) hf_meas
  have hprod_enorm := aemeasurable_hardyDualIntegrand_swap p n m hψ (fun i ↦ (hf_meas i).eNorm)
  filter_upwards [hprod_full.prodMk_left, hprod_trunc.prodMk_left,
    hprod_enorm.aestronglyMeasurable.prodMk_left, hfin] with
    x hx_meas_full hx_meas_trunc hx_meas_enorm hx_fin
  have hae_fin_t : ∀ᵐ t ∂(padicUnitsPowMeasure p m),
      (∏ i : Fin m, ‖f i ((t i)⁻¹ • x)‖ₑ * (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * ψ t < ∞ :=
    ae_lt_top' hx_meas_enorm.aemeasurable hx_fin.ne
  have hae_le : (fun t ↦ (∏ i : Fin m, f i ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ))) *
        (padicTruncWeight p m ψ l M t).toReal)
      ≤ᵐ[padicUnitsPowMeasure p m]
      fun t ↦ (∏ i : Fin m, f i ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ))) * (ψ t).toReal := by
    filter_upwards [ae_coord_mem_padicUnitsSet p m, hae_fin_t] with t ht_unit ht
    have hnn : 0 ≤ ∏ i : Fin m, f i ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ)) :=
      Finset.prod_nonneg fun i _ ↦
        mul_nonneg (hf_nonneg i ((t i)⁻¹ • x)) (Real.rpow_nonneg (norm_nonneg _) _)
    have hprod_enorm_eq :
        ENNReal.ofReal (∏ i : Fin m, f i ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ))) =
        ∏ i : Fin m, ‖f i ((t i)⁻¹ • x)‖ₑ * (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        mul_nonneg (hf_nonneg i ((t i)⁻¹ • x)) (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ENNReal.ofReal_mul (hf_nonneg i ((t i)⁻¹ • x)), Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (hf_nonneg i ((t i)⁻¹ • x)),
        ← enorm_norm_rpow_neg_of_ne_zero p (ht_unit i).1 n,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [← hprod_enorm_eq] at ht
    exact mul_toReal_le_of_mul_ne_top hnn (padicTruncWeight_le p m ψ l M t) ht.ne
  have hint_full : Integrable
      (fun t ↦ (∏ i : Fin m, f i ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ))) * (ψ t).toReal)
      (padicUnitsPowMeasure p m) := by
    refine ⟨hx_meas_full, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hx_fin
    rw [eNorm_mul, enorm_finset_prod_real]
    refine mul_le_mul' (Finset.prod_le_prod fun i _ ↦ ?_)
      (enorm_eq_ofReal_of_nonneg ENNReal.toReal_nonneg ▸ ENNReal.ofReal_toReal_le)
    rw [eNorm_mul]
    exact mul_le_mul_right (enorm_norm_rpow_neg_le p (t i) n) _
  have hint_trunc : Integrable
      (fun t ↦ (∏ i : Fin m, f i ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ))) *
        (padicTruncWeight p m ψ l M t).toReal)
      (padicUnitsPowMeasure p m) :=
    hint_full.mono' hx_meas_trunc (by
      filter_upwards [hae_le] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ ↦
          mul_nonneg (hf_nonneg i ((t i)⁻¹ • x)) (Real.rpow_nonneg (norm_nonneg _) _))
        ENNReal.toReal_nonneg)]
      exact ht)
  have hval_nn : 0 ≤ padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f x :=
    integral_nonneg fun t ↦ mul_nonneg
      (Finset.prod_nonneg fun i _ ↦
        mul_nonneg (hf_nonneg i ((t i)⁻¹ • x)) (Real.rpow_nonneg (norm_nonneg _) _))
      ENNReal.toReal_nonneg
  have hval_le : padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f x ≤
      padicMultilinearHardyDual p n m ψ f x :=
    integral_mono_ae hint_trunc hint_full hae_le
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hval_nn,
    abs_of_nonneg (hval_nn.trans hval_le)]
  exact ENNReal.ofReal_le_ofReal hval_le

/-- Local finiteness of `ψ` on every `padicUnitsBox p m k` ensures a.e. finiteness of
`padicMultilinearHardyENorm p n m ψ` on any `padicPowerTail` test tuple. -/
theorem ae_padicMultilinearHardyENorm_padicPowerTail_lt_top [NeZero n] [NeZero m]
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (hψ_box : ∀ k : ℕ, ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞)
    (s : Fin m → ℝ) :
    ∀ᵐ x ∂(padicVecHaar p n),
      padicMultilinearHardyENorm p n m ψ
        (fun i y ↦ ‖padicPowerTail p n (s i) y‖ₑ) x < ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_ae_sphere : ∀ γ : ℤ,
      ∀ᵐ x ∂((padicVecHaar p n).restrict (padicOriginSphere p n γ)),
        padicMultilinearHardyENorm p n m ψ
          (fun i y ↦ ‖padicPowerTail p n (s i) y‖ₑ) x < ∞ := by
    intro γ
    refine ae_restrict_of_forall_mem (measurableSet_padicOriginSphere p n γ) fun x hx ↦ ?_
    rw [mem_padicOriginSphere_iff] at hx
    rcases lt_or_ge γ 0 with hγ | hγ
    · have hzero : padicMultilinearHardyENorm p n m ψ
          (fun i y ↦ ‖padicPowerTail p n (s i) y‖ₑ) x = 0 := by
        rw [padicMultilinearHardyENorm_def, ← lintegral_zero (μ := padicUnitsPowMeasure p m)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
        obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp (NeZero.pos m)
        have hlt1 : ‖t i₀ • x‖ < 1 := by
          rw [norm_smul, hx]
          have h1 : ‖t i₀‖ ≤ 1 := norm_le_one_of_mem_padicUnitsSet p (ht i₀)
          have h2 : (p : ℝ) ^ γ < 1 := zpow_lt_one_of_neg₀ hp1 hγ
          calc ‖t i₀‖ * (p : ℝ) ^ γ
            _ ≤ 1 * (p : ℝ) ^ γ := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ < 1 := by linarith
        have hnot : ¬ (1 ≤ ‖t i₀ • x‖) := not_le.mpr hlt1
        have hf0 : padicPowerTail p n (s i₀) (t i₀ • x) = 0 := by
          rw [padicPowerTail_def]
          simp only [hnot, ↓reduceIte]
        have hprod0 : (∏ i : Fin m, ‖padicPowerTail p n (s i) (t i • x)‖ₑ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hf0])
        simp [hprod0]
      rw [hzero]
      exact ENNReal.zero_lt_top
    · set k : ℕ := γ.toNat
      have hk_eq : (k : ℤ) = γ := Int.toNat_of_nonneg hγ
      have hx' : x ∈ padicOriginSphere p n (k : ℤ) := by rwa [mem_padicOriginSphere_iff, hk_eq]
      let C : Fin m → ℝ≥0 := fun i ↦
        ⟨(p : ℝ) ^ (-(k : ℝ) * s i) * max ((p : ℝ) ^ (-(k : ℤ) * (-s i))) 1, by positivity⟩
      have hbound : (fun t ↦ (∏ i : Fin m, ‖padicPowerTail p n (s i) (t i • x)‖ₑ) * ψ t)
          ≤ᵐ[padicUnitsPowMeasure p m]
          fun t ↦ (∏ i : Fin m, (C i : ℝ≥0∞)) * (padicUnitsBox p m k).indicator ψ t := by
        filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
        by_cases hbox : t ∈ padicUnitsBox p m k
        · rw [Set.indicator_of_mem hbox]
          refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod fun i _ ↦ ?_) bot_le
          rw [padicPowerTail_smul_of_mem_box p n m hbox le_rfl hx' (s i) i,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have ht_ge : (p : ℝ) ^ (-(k : ℤ)) ≤ ‖t i‖ := hbox i
          have ht_le : ‖t i‖ ≤ 1 := norm_le_one_of_mem_padicUnitsSet p (ht i)
          rcases le_total 0 (-s i) with hs | hs
          · exact (Real.rpow_le_one (norm_nonneg _) ht_le hs).trans (le_max_right _ _)
          · have hrp : ‖t i‖ ^ (-s i) ≤ ((p : ℝ) ^ (-(k : ℤ))) ^ (-s i) :=
              Real.rpow_le_rpow_of_nonpos (zpow_pos hp_pos _) ht_ge hs
            rw [← Real.rpow_intCast (p : ℝ) (-(k : ℤ)), Int.cast_neg,
              ← Real.rpow_mul hp_pos.le] at hrp
            exact hrp.trans (le_max_left _ _)
        · simp only [mem_padicUnitsBox_iff, not_forall, not_le] at hbox
          obtain ⟨i₁, hi₁⟩ := hbox
          have hlt1 : ‖t i₁ • x‖ < 1 := by
            rw [norm_smul, hx, ← hk_eq]
            calc ‖t i₁‖ * (p : ℝ) ^ (k : ℤ)
              _ < (p : ℝ) ^ (-(k : ℤ)) * (p : ℝ) ^ (k : ℤ) :=
                  mul_lt_mul_of_pos_right hi₁ (zpow_pos hp_pos _)
              _ = 1 := by rw [← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero]
          have hnot : ¬ (1 ≤ ‖t i₁ • x‖) := not_le.mpr hlt1
          have hf0 : padicPowerTail p n (s i₁) (t i₁ • x) = 0 := by
            rw [padicPowerTail_def]
            simp only [hnot, ↓reduceIte]
          have hprod0 : (∏ i : Fin m, ‖padicPowerTail p n (s i) (t i • x)‖ₑ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp [hf0])
          simp [hprod0]
      calc padicMultilinearHardyENorm p n m ψ
            (fun i y ↦ ‖padicPowerTail p n (s i) y‖ₑ) x
        _ ≤ ∫⁻ t, (∏ i : Fin m, (C i : ℝ≥0∞)) * (padicUnitsBox p m k).indicator ψ t
              ∂(padicUnitsPowMeasure p m) := lintegral_mono_ae hbound
        _ = (∏ i : Fin m, (C i : ℝ≥0∞)) *
              ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) := by
            rw [lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top),
              lintegral_indicator (measurableSet_padicUnitsBox p m k)]
        _ < ∞ := ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.coe_lt_top)
            (hψ_box k)
  have hcompl : padicVecHaar p n =
      (padicVecHaar p n).restrict ({0} : Set (Fin n → ℚ_[p]))ᶜ :=
    (restrict_compl_singleton (0 : Fin n → ℚ_[p])).symm
  rw [hcompl, ← iUnion_padicOriginSphere_eq_compl_zero]
  exact (ae_restrict_iUnion_iff (padicOriginSphere p n) _).mpr h_ae_sphere

/-- Local finiteness of `ψ` on every `padicUnitsBox p m k` ensures a.e. finiteness of
`padicMultilinearHardyDualENorm p n m ψ` on any `padicPowerHead` test tuple. -/
theorem ae_padicMultilinearHardyDualENorm_padicPowerHead_lt_top [NeZero n] [NeZero m]
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (hψ_box : ∀ k : ℕ, ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞)
    (s : Fin m → ℝ) :
    ∀ᵐ x ∂(padicVecHaar p n),
      padicMultilinearHardyDualENorm p n m ψ
        (fun i y ↦ ‖padicPowerHead p n (s i) y‖ₑ) x < ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_ae_sphere : ∀ γ : ℤ,
      ∀ᵐ x ∂((padicVecHaar p n).restrict (padicOriginSphere p n γ)),
        padicMultilinearHardyDualENorm p n m ψ
          (fun i y ↦ ‖padicPowerHead p n (s i) y‖ₑ) x < ∞ := by
    intro γ
    refine ae_restrict_of_forall_mem (measurableSet_padicOriginSphere p n γ) fun x hx ↦ ?_
    rw [mem_padicOriginSphere_iff] at hx
    rcases lt_or_ge 0 γ with hγ | hγ
    · have hzero : padicMultilinearHardyDualENorm p n m ψ
          (fun i y ↦ ‖padicPowerHead p n (s i) y‖ₑ) x = 0 := by
        rw [padicMultilinearHardyDualENorm_def, ← lintegral_zero (μ := padicUnitsPowMeasure p m)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
        obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp (NeZero.pos m)
        have hgt1 : 1 < ‖(t i₀)⁻¹ • x‖ := by
          rw [norm_smul, norm_inv, hx]
          have ht_pos : 0 < ‖t i₀‖ := norm_pos_iff.mpr (ht i₀).1
          have h1 : 1 ≤ ‖t i₀‖⁻¹ := one_le_inv_iff₀.mpr ⟨ht_pos, ht i₀ |>.2⟩
          have h2 : 1 < (p : ℝ) ^ γ := one_lt_zpow₀ hp1 hγ
          calc (1 : ℝ)
            _ < (p : ℝ) ^ γ := h2
            _ = 1 * (p : ℝ) ^ γ := (one_mul _).symm
            _ ≤ ‖t i₀‖⁻¹ * (p : ℝ) ^ γ := mul_le_mul_of_nonneg_right h1 (by positivity)
        have hnot : ¬ (‖(t i₀)⁻¹ • x‖ ≤ 1) := not_le.mpr hgt1
        have hf0 : padicPowerHead p n (s i₀) ((t i₀)⁻¹ • x) = 0 := by
          rw [padicPowerHead_def]
          simp [hnot]
        have hprod0 : (∏ i : Fin m,
            ‖padicPowerHead p n (s i) ((t i)⁻¹ • x)‖ₑ * (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hf0])
        simp [hprod0]
      rw [hzero]
      exact ENNReal.zero_lt_top
    · set k : ℕ := (-γ).toNat
      have hk_eq : -(k : ℤ) = γ := by
        have hnn : 0 ≤ -γ := neg_nonneg.mpr hγ
        rw [Int.toNat_of_nonneg hnn, neg_neg]
      have hx' : x ∈ padicOriginSphere p n (-(k : ℤ)) := by
        rwa [mem_padicOriginSphere_iff, hk_eq]
      let C : Fin m → ℝ≥0 := fun i ↦
        ⟨(p : ℝ) ^ ((k : ℝ) * s i) * max ((p : ℝ) ^ (-(k : ℤ) * (s i - n))) 1, by positivity⟩
      have hbound : (fun t ↦ (∏ i : Fin m,
            ‖padicPowerHead p n (s i) ((t i)⁻¹ • x)‖ₑ * (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * ψ t)
          ≤ᵐ[padicUnitsPowMeasure p m]
          fun t ↦ (∏ i : Fin m, (C i : ℝ≥0∞)) * (padicUnitsBox p m k).indicator ψ t := by
        filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
        by_cases hbox : t ∈ padicUnitsBox p m k
        · rw [Set.indicator_of_mem hbox]
          refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod fun i _ ↦ ?_) bot_le
          have ht_nz : t i ≠ 0 := (ht i).1
          rw [← enorm_norm_rpow_neg_of_ne_zero p ht_nz n, ← eNorm_mul,
            padicPowerHead_inv_smul_of_mem_box p n m hbox le_rfl hx' (s i) i,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have ht_ge : (p : ℝ) ^ (-(k : ℤ)) ≤ ‖t i‖ := hbox i
          have ht_le : ‖t i‖ ≤ 1 := norm_le_one_of_mem_padicUnitsSet p (ht i)
          rcases le_total 0 (s i - n) with hs | hs
          · exact (Real.rpow_le_one (norm_nonneg _) ht_le hs).trans (le_max_right _ _)
          · have hrp : ‖t i‖ ^ (s i - n) ≤ ((p : ℝ) ^ (-(k : ℤ))) ^ (s i - n) :=
              Real.rpow_le_rpow_of_nonpos (zpow_pos hp_pos _) ht_ge hs
            rw [← Real.rpow_intCast (p : ℝ) (-(k : ℤ)), Int.cast_neg,
              ← Real.rpow_mul hp_pos.le] at hrp
            exact hrp.trans (le_max_left _ _)
        · simp only [mem_padicUnitsBox_iff, not_forall, not_le] at hbox
          obtain ⟨i₁, hi₁⟩ := hbox
          have ht_pos : 0 < ‖t i₁‖ := norm_pos_iff.mpr (ht i₁).1
          have hgt1 : 1 < ‖(t i₁)⁻¹ • x‖ := by
            rw [norm_smul, norm_inv, hx, ← hk_eq]
            have hinv : (p : ℝ) ^ (k : ℤ) < ‖t i₁‖⁻¹ := by
              rw [lt_inv_comm₀ (zpow_pos hp_pos _) ht_pos, ← zpow_neg]
              exact hi₁
            calc (1 : ℝ)
              _ = (p : ℝ) ^ (k : ℤ) * (p : ℝ) ^ (-(k : ℤ)) := by
                  rw [← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero]
              _ < ‖t i₁‖⁻¹ * (p : ℝ) ^ (-(k : ℤ)) :=
                  mul_lt_mul_of_pos_right hinv (zpow_pos hp_pos _)
          have hnot : ¬ (‖(t i₁)⁻¹ • x‖ ≤ 1) := not_le.mpr hgt1
          have hf0 : padicPowerHead p n (s i₁) ((t i₁)⁻¹ • x) = 0 := by
            rw [padicPowerHead_def]
            simp [hnot]
          have hprod0 : (∏ i : Fin m,
              ‖padicPowerHead p n (s i) ((t i)⁻¹ • x)‖ₑ * (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp [hf0])
          simp [hprod0]
      calc padicMultilinearHardyDualENorm p n m ψ
            (fun i y ↦ ‖padicPowerHead p n (s i) y‖ₑ) x
        _ ≤ ∫⁻ t, (∏ i : Fin m, (C i : ℝ≥0∞)) * (padicUnitsBox p m k).indicator ψ t
              ∂(padicUnitsPowMeasure p m) := lintegral_mono_ae hbound
        _ = (∏ i : Fin m, (C i : ℝ≥0∞)) *
              ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) := by
            rw [lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top),
              lintegral_indicator (measurableSet_padicUnitsBox p m k)]
        _ < ∞ := ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.coe_lt_top)
            (hψ_box k)
  have hcompl : padicVecHaar p n =
      (padicVecHaar p n).restrict ({0} : Set (Fin n → ℚ_[p]))ᶜ :=
    (restrict_compl_singleton (0 : Fin n → ℚ_[p])).symm
  rw [hcompl, ← iUnion_padicOriginSphere_eq_compl_zero]
  exact (ae_restrict_iUnion_iff (padicOriginSphere p n) _).mpr h_ae_sphere

private lemma forall_box_lintegral_lt_top_of_rpow_prod_lt_top
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (r : Fin m → ℝ)
    (hW : ∫⁻ t : Fin m → ℚ_[p], (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (r i)) * ψ t
      ∂(padicUnitsPowMeasure p m) < ∞) (k : ℕ) :
    ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let c : Fin m → ℝ≥0 := fun i ↦
    ⟨max ((p : ℝ) ^ (-(k : ℤ) * (-r i))) 1, zero_le_one.trans (le_max_right _ _)⟩
  have hle : ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) ≤
      (∏ i : Fin m, (c i : ℝ≥0∞)) *
        ∫⁻ t : Fin m → ℚ_[p], (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (r i)) * ψ t
          ∂(padicUnitsPowMeasure p m) := by
    rw [← lintegral_indicator (measurableSet_padicUnitsBox p m k),
      ← lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
    by_cases hbox : t ∈ padicUnitsBox p m k
    · rw [Set.indicator_of_mem hbox, ← mul_assoc]
      nth_rw 1 [← one_mul (ψ t)]
      refine mul_le_mul_of_nonneg_right ?_ (zero_le : (0 : ℝ≥0∞) ≤ ψ t)
      rw [← Finset.prod_mul_distrib]
      refine Finset.one_le_prod fun i _ ↦ ?_
      have ht_nz : t i ≠ 0 := (ht i).1
      have ht_pos : 0 < ‖t i‖ := norm_pos_iff.mpr ht_nz
      have ht_ge : (p : ℝ) ^ (-(k : ℤ)) ≤ ‖t i‖ := hbox i
      have ht_le : ‖t i‖ ≤ 1 := norm_le_one_of_mem_padicUnitsSet p (ht i)
      have hinv_le : ‖t i‖ ^ (-r i) ≤ (c i : ℝ) := by
        rcases le_total 0 (-r i) with hs | hs
        · exact (Real.rpow_le_one (norm_nonneg _) ht_le hs).trans (le_max_right _ _)
        · have hrp : ‖t i‖ ^ (-r i) ≤ ((p : ℝ) ^ (-(k : ℤ))) ^ (-r i) :=
            Real.rpow_le_rpow_of_nonpos (zpow_pos hp_pos _) ht_ge hs
          rw [← Real.rpow_intCast (p : ℝ) (-(k : ℤ)), Int.cast_neg,
            ← Real.rpow_mul hp_pos.le] at hrp
          exact hrp.trans (le_max_left _ _)
      rw [← ENNReal.ofReal_coe_nnreal (p := ‖t i‖₊), coe_nnNorm, ENNReal.ofReal_rpow_of_pos ht_pos,
        ← ENNReal.ofReal_coe_nnreal (p := c i), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 : ℝ) = ‖t i‖ ^ (-r i) * ‖t i‖ ^ r i := by
            rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ (c i : ℝ) * ‖t i‖ ^ r i :=
            mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg ht_pos.le _)
    · rw [Set.indicator_of_notMem hbox]
      exact bot_le
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.coe_lt_top) hW)

theorem forall_box_lintegral_lt_top_of_homWeight {α Q : Fin m → ℝ}
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (hW : padicMultilinearHardyHomWeight p n m α Q ψ < ∞) (k : ℕ) :
    ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞ :=
  forall_box_lintegral_lt_top_of_rpow_prod_lt_top p m
    (fun i ↦ -(α i + (n : ℝ) / Q i)) hW k

theorem forall_box_lintegral_lt_top_of_dualHomWeight {α Q : Fin m → ℝ}
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (hW : padicMultilinearHardyDualHomWeight p n m α Q ψ < ∞) (k : ℕ) :
    ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞ :=
  forall_box_lintegral_lt_top_of_rpow_prod_lt_top p m
    (fun i ↦ α i - (n : ℝ) * (1 - 1 / Q i)) hW k

theorem forall_box_lintegral_lt_top_of_morreyWeight {α Q lam : Fin m → ℝ}
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (hW : padicMultilinearHardyMorreyWeight p n m α Q lam ψ < ∞) (k : ℕ) :
    ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞ :=
  forall_box_lintegral_lt_top_of_rpow_prod_lt_top p m
    (fun i ↦ -(α i + (n : ℝ) / Q i - lam i)) hW k

theorem forall_box_lintegral_lt_top_of_dualMorreyWeight {α Q lam : Fin m → ℝ}
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (hW : padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ < ∞) (k : ℕ) :
    ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞ :=
  forall_box_lintegral_lt_top_of_rpow_prod_lt_top p m
    (fun i ↦ α i - lam i - (n : ℝ) * (1 - 1 / Q i)) hW k

end FullWeightComparisons

end Papers.arxiv_2003_02009
