module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbub Alam, Anish Ghosh, Shucheng Yu,
   "Quantitative Diophantine approximation with congruence conditions", arXiv:2011.06360v2
   (congruence_dio_v2.tex), https://arxiv.org/abs/2011.06360v2,
   DOI: https://doi.org/10.5802/jtnb.1161. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homogeneous.SLParabolicHaar
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Norm Balls, Explicit Unit Ball Volumes, and Target Region Volumes

This module establishes the Euclidean volume geometry and lattice-counting reformulation used in
quantitative Diophantine approximation with congruence conditions (`arXiv:2011.06360v2`), working
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06360.normBall`, `Papers.arxiv_2011_06360.unitBallVolume`,
  `Papers.arxiv_2011_06360.toReal_volume_normBall_eq`,
  `Papers.arxiv_2011_06360.map_pow_norm_volume`: norm balls, homogeneous volume scaling, and
  radial pushforward of Lebesgue measure under `y ↦ (ν y) ^ ℓ`.
* `Papers.arxiv_2011_06360.supNorm`, `Papers.arxiv_2011_06360.unitBallVolume_supNorm`,
  `Papers.arxiv_2011_06360.lpNorm`, `Papers.arxiv_2011_06360.unitBallVolume_lpNorm`: explicit
  unit ball volumes for the supremum norm (`2 ^ ℓ`) and the `L^p`-norms
  (`2 ^ ℓ * Γ(1 + 1 / p) ^ ℓ / Γ(1 + ℓ / p)` for `1 ≤ p`, `1 ≤ ℓ`).
* `Papers.arxiv_2011_06360.targetSet`, `Papers.arxiv_2011_06360.targetSetVec`,
  `Papers.arxiv_2011_06360.diophantineSolutions`, `Papers.arxiv_2011_06360.diophantineCount`,
  `Papers.arxiv_2011_06360.diophantineCount_eq_encard_inter`: Diophantine target region `E_T`
  and unipotent lattice-counting identity via `Dynamics.blockUpperUnipotent`.
* `Papers.arxiv_2011_06360.volume_targetSetVec_eq`, `Papers.arxiv_2011_06360.partialSumPsi`,
  `Papers.arxiv_2011_06360.mem_Ico_ceil_iff`,
  `Papers.arxiv_2011_06360.abs_integral_sub_partialSumPsi_le`,
  `Papers.arxiv_2011_06360.tendsto_volume_targetSetVec_atTop`: exact volume of `E_T` and
  integral-to-sum comparison with `∑_{1 ≤ t < T} ψ(t)`.

## Source correspondence

* Source: `congruence_dio_v2.tex` (`arXiv:2011.06360v2`)
  - Section 1 (, `(equ:dipe)`): `unitBallVolume_supNorm`,
    `unitBallVolume_lpNorm`, `diophantineSolutions`, `diophantineCount`
  - Section 2.3 (`(equ:relation)`, `(equ:set)`): `targetSet`, `targetSetVec`,
    `diophantineCount_eq_encard_inter` (using `Dynamics.blockUpperUnipotent`)
  - Section 2.4 (, `(equ:ball)`, `(equ:volume)`): `toReal_volume_normBall_eq`,
    `volume_targetSetVec_eq`, `partialSumPsi`, `abs_integral_sub_partialSumPsi_le`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_06360

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal Matrix Pointwise

/-! ### Part 1: Norms on `ℝ^ℓ`, Ball Volume Scaling, and Radial Pushforward -/

/-- The open ball of radius `r` centered at the origin for a seminorm `ν` on `ℝ^ℓ`. -/
def normBall {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) (r : ℝ) : Set (Fin ℓ → ℝ) :=
  {x | ν x < r}

/-- Definitional unfolding of `normBall`. -/
theorem normBall_def {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) (r : ℝ) :
    normBall ν r = {x | ν x < r} := rfl

/-- Membership characterization for `normBall`. -/
@[simp, grind =]
theorem mem_normBall_iff {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) (r : ℝ) (x : Fin ℓ → ℝ) :
    x ∈ normBall ν r ↔ ν x < r := Iff.rfl

/-- `normBall ν r` coincides with `Seminorm.ball ν 0 r`. -/
theorem normBall_eq_seminorm_ball {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) (r : ℝ) :
    normBall ν r = ν.ball 0 r := by
  ext x
  simp

/-- The Lebesgue volume of the open unit ball `{x ∈ ℝ^ℓ | ν x < 1}` for a seminorm `ν`. -/
noncomputable def unitBallVolume {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) : ℝ :=
  (volume (normBall ν 1)).toReal

/-- Definitional unfolding of `unitBallVolume`. -/
theorem unitBallVolume_def {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) :
    unitBallVolume ν = (volume (normBall ν 1)).toReal := rfl

private theorem seminorm_map_sum_le {ℓ : ℕ} {ι : Type*} (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (s : Finset ι) (f : ι → Fin ℓ → ℝ) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)

private theorem seminorm_le_sum_mul_norm {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) (x : Fin ℓ → ℝ) :
    ν x ≤ (∑ i : Fin ℓ, ν (Pi.single i (1 : ℝ))) * ‖x‖ := by
  have hx : x = ∑ i : Fin ℓ, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ν x = ν (∑ i : Fin ℓ, x i • Pi.single i (1 : ℝ)) := by rw [← hx]
    _ ≤ ∑ i : Fin ℓ, ν (x i • Pi.single i (1 : ℝ)) := seminorm_map_sum_le ν _ _
    _ = ∑ i : Fin ℓ, |x i| * ν (Pi.single i (1 : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin ℓ, ‖x‖ * ν (Pi.single i (1 : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) (apply_nonneg ν _)
    _ = (∑ i : Fin ℓ, ν (Pi.single i (1 : ℝ))) * ‖x‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Every real seminorm on `ℝ^ℓ` is continuous. -/
theorem continuous_of_seminorm {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) : Continuous ν := by
  let C : ℝ := ∑ i : Fin ℓ, ν (Pi.single i (1 : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ apply_nonneg ν _
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  have habs : |ν x - ν y| ≤ ν (x - y) := by
    have h1 : ν x ≤ ν (x - y) + ν y := by simpa [sub_add_cancel] using map_add_le_add ν (x - y) y
    have h2 : ν y ≤ ν (y - x) + ν x := by simpa [sub_add_cancel] using map_add_le_add ν (y - x) x
    have hrev : ν (y - x) = ν (x - y) := by rw [← neg_sub x y, map_neg_eq_map]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact habs.trans (seminorm_le_sum_mul_norm ν (x - y))

/-- Every positive-definite seminorm on `ℝ^ℓ` is equivalent to the supremum norm. -/
theorem norm_equiv_piNorm {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (hν : ∀ x, ν x = 0 → x = 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : Fin ℓ → ℝ, c₁ * ‖x‖ ≤ ν x ∧ ν x ≤ c₂ * ‖x‖ := by
  let c₂ : ℝ := 1 + ∑ i : Fin ℓ, ν (Pi.single i (1 : ℝ))
  have hc₂ : 0 < c₂ := by
    have : 0 ≤ ∑ i : Fin ℓ, ν (Pi.single i (1 : ℝ)) :=
      Finset.sum_nonneg fun i _ ↦ apply_nonneg ν _
    linarith
  have hupper : ∀ x : Fin ℓ → ℝ, ν x ≤ c₂ * ‖x‖ := fun x ↦ by
    have h1 := seminorm_le_sum_mul_norm ν x
    have h2 := norm_nonneg x
    nlinarith
  by_cases hℓ : ℓ = 0
  · subst hℓ
    refine ⟨1, c₂, one_pos, hc₂, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, norm_zero, map_zero]
    simp
  · have hpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    let S : Set (Fin ℓ → ℝ) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨Pi.single ⟨0, hpos⟩ (1 : ℝ), by simp [S, Pi.norm_single]⟩
    obtain ⟨x₀, hx₀S, hx₀min⟩ :=
      (isCompact_sphere (0 : Fin ℓ → ℝ) 1).exists_isMinOn hS_ne
        (continuous_of_seminorm ν).continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have h1 : ‖x₀‖ = 1 := by simpa [S] using hx₀S
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hc₁ : 0 < ν x₀ := lt_of_le_of_ne (apply_nonneg ν x₀) (fun h ↦ hx₀_ne (hν x₀ h.symm))
    refine ⟨ν x₀, c₂, hc₁, hc₂, fun x ↦ ⟨?_, hupper x⟩⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hyS : (‖x‖⁻¹ • x) ∈ S := by simp [S, norm_smul, hnx.ne']
      have hmin : ν x₀ ≤ ν (‖x‖⁻¹ • x) := hx₀min hyS
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx)] at hmin
      have := mul_le_mul_of_nonneg_left hmin hnx.le
      rwa [← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul, mul_comm] at this

/-- Every norm ball `normBall ν r` is open. -/
theorem isOpen_normBall {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) (r : ℝ) :
    IsOpen (normBall ν r) :=
  isOpen_lt (continuous_of_seminorm ν) continuous_const

/-- Every norm ball `normBall ν r` is measurable. -/
theorem measurableSet_normBall {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) (r : ℝ) :
    MeasurableSet (normBall ν r) :=
  (isOpen_normBall ν r).measurableSet

/-- Every norm ball `normBall ν r` of a positive-definite seminorm is bounded. -/
theorem isBounded_normBall {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (hν : ∀ x, ν x = 0 → x = 0) (r : ℝ) :
    Bornology.IsBounded (normBall ν r) := by
  obtain ⟨c₁, _, hc₁, _, hle⟩ := norm_equiv_piNorm ν hν
  refine (Metric.isBounded_closedBall (x := (0 : Fin ℓ → ℝ)) (r := max r 0 / c₁)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (le_div_iff₀' hc₁).mpr (((hle x).1.trans (le_of_lt hx)).trans (le_max_left r 0))

/-- The open unit ball of a seminorm has positive Lebesgue measure. -/
theorem volume_normBall_pos {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) :
    0 < volume (normBall ν 1) :=
  (isOpen_normBall ν 1).measure_pos volume ⟨0, by simp⟩

/-- Every norm ball of a positive-definite seminorm has finite Lebesgue measure. -/
theorem volume_normBall_lt_top {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (hν : ∀ x, ν x = 0 → x = 0) (r : ℝ) :
    volume (normBall ν r) < ⊤ :=
  (isBounded_normBall ν hν r).measure_lt_top

/-- The unit ball volume `unitBallVolume ν` is strictly positive for positive-definite `ν`. -/
theorem unitBallVolume_pos {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (hν : ∀ x, ν x = 0 → x = 0) :
    0 < unitBallVolume ν :=
  ENNReal.toReal_pos (volume_normBall_pos ν).ne' (volume_normBall_lt_top ν hν 1).ne

/-- Lifting `unitBallVolume ν` to `ℝ≥0∞` recovers `volume (normBall ν 1)`. -/
theorem ofReal_unitBallVolume {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (hν : ∀ x, ν x = 0 → x = 0) :
    ENNReal.ofReal (unitBallVolume ν) = volume (normBall ν 1) :=
  ENNReal.ofReal_toReal (volume_normBall_lt_top ν hν 1).ne

/-- Positive scalar dilation of the unit norm ball yields the radius-`r` norm ball. -/
theorem smul_normBall_one {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) {r : ℝ} (hr : 0 < r) :
    r • normBall ν 1 = normBall ν r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_normBall_iff, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left hy hr
  · intro hx
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    rw [mem_normBall_iff, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc
      r⁻¹ * ν x < r⁻¹ * r := mul_lt_mul_of_pos_left hx (inv_pos.mpr hr)
      _ = 1 := inv_mul_cancel₀ hr.ne'

/-- Homogeneous volume scaling of norm balls for positive radius `r > 0`. -/
theorem volume_normBall_eq {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ)) {r : ℝ} (hr : 0 < r) :
    volume (normBall ν r) = ENNReal.ofReal (r ^ ℓ) * volume (normBall ν 1) := by
  rw [← smul_normBall_one ν hr, Measure.addHaar_smul_of_nonneg volume hr.le,
    Module.finrank_fin_fun]

/-- Real-valued homogeneous volume scaling of norm balls for positive radius `r > 0`. -/
theorem toReal_volume_normBall_eq {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ))
    {r : ℝ} (hr : 0 < r) :
    (volume (normBall ν r)).toReal = unitBallVolume ν * r ^ ℓ := by
  rw [volume_normBall_eq ν hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le ℓ),
    mul_comm, unitBallVolume_def]

private theorem rpow_nat_lt_iff_lt_rpow_inv {a b : ℝ} {ℓ : ℕ} (ha : 0 ≤ a) (hb : 0 < b)
    (hℓ : 1 ≤ ℓ) :
    a ^ ℓ < b ↔ a < b ^ ((ℓ : ℝ)⁻¹) := by
  have hℓ0 : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hpow : (b ^ ((ℓ : ℝ)⁻¹)) ^ (ℓ : ℝ) = b := by
    rw [← Real.rpow_mul hb.le, inv_mul_cancel₀ hℓ0.ne', Real.rpow_one]
  rw [← Real.rpow_natCast a ℓ, ← hpow, Real.rpow_lt_rpow_iff ha (Real.rpow_nonneg hb.le _) hℓ0]
  rw [hpow]

/-- Volume of the sublevel set `{y | (ν y) ^ ℓ < s}` for any `s : ℝ` when `1 ≤ ℓ`. -/
theorem volume_pow_norm_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ν : Seminorm ℝ (Fin ℓ → ℝ)) (s : ℝ) :
    volume {y : Fin ℓ → ℝ | (ν y) ^ ℓ < s} =
      ENNReal.ofReal s * volume (normBall ν 1) := by
  by_cases hs : 0 < s
  · have hℓ0 : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
    have hset : {y : Fin ℓ → ℝ | (ν y) ^ ℓ < s} = normBall ν (s ^ ((ℓ : ℝ)⁻¹)) := by
      ext y
      exact rpow_nat_lt_iff_lt_rpow_inv (apply_nonneg ν y) hs hℓ
    rw [hset, volume_normBall_eq ν (Real.rpow_pos_of_pos hs _)]
    have hpow : (s ^ ((ℓ : ℝ)⁻¹)) ^ ℓ = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, inv_mul_cancel₀ hℓ0.ne', Real.rpow_one]
    rw [hpow]
  · push Not at hs
    have hset : {y : Fin ℓ → ℝ | (ν y) ^ ℓ < s} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hs.trans (pow_nonneg (apply_nonneg ν y) ℓ)
    rw [hset, measure_empty, ENNReal.ofReal_of_nonpos hs, zero_mul]

/-- The pushforward of Lebesgue measure on `ℝ^ℓ` (`ℓ ≥ 1`) under `y ↦ (ν y) ^ ℓ` is the scaled
Lebesgue measure `c_ν • volume.restrict [0, ∞)`. -/
theorem map_pow_norm_volume {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (hν : ∀ x, ν x = 0 → x = 0) :
    Measure.map (fun y : Fin ℓ → ℝ ↦ (ν y) ^ ℓ) volume =
      ENNReal.ofReal (unitBallVolume ν) • volume.restrict (Set.Ici (0 : ℝ)) := by
  let φ : (Fin ℓ → ℝ) → ℝ := fun y ↦ (ν y) ^ ℓ
  have hφ : Measurable φ := ((continuous_of_seminorm ν).pow ℓ).measurable
  let μ₁ : Measure ℝ := Measure.map φ volume
  let μ₂ : Measure ℝ := ENNReal.ofReal (unitBallVolume ν) • volume.restrict (Set.Ici (0 : ℝ))
  have hIio : ∀ r : ℝ, μ₁ (Set.Iio r) = ENNReal.ofReal (unitBallVolume ν) * ENNReal.ofReal r := by
    intro r
    rw [Measure.map_apply hφ measurableSet_Iio]
    change volume {y : Fin ℓ → ℝ | (ν y) ^ ℓ < r} = _
    rw [volume_pow_norm_lt hℓ ν r, ← ofReal_unitBallVolume ν hν, mul_comm]
  have hIio₂ :
      ∀ r : ℝ, μ₂ (Set.Iio r) = ENNReal.ofReal (unitBallVolume ν) * ENNReal.ofReal r := by
    intro r
    simp only [μ₂, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio]
    have hcap : Set.Iio r ∩ Set.Ici (0 : ℝ) = Set.Ico 0 r := by
      ext t
      simp [and_comm]
    rw [hcap, Real.volume_Ico, sub_zero]
  have hIio_ne_top : ∀ r : ℝ, μ₁ (Set.Iio r) ≠ ⊤ := fun r ↦ by
    rw [hIio r]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hIco : ∀ ⦃a b : ℝ⦄, a < b → μ₁ (Set.Ico a b) = μ₂ (Set.Ico a b) := by
    intro a b hab
    have hdiff : Set.Ico a b = Set.Iio b \ Set.Iio a := by
      ext t
      simp
    rw [hdiff, measure_sdiff (Set.Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
        (hIio_ne_top a),
      measure_sdiff (Set.Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
        (by rw [hIio₂ a, ← hIio a]; exact hIio_ne_top a),
      hIio b, hIio a, hIio₂ b, hIio₂ a]
  refine Measure.ext_of_Ico' μ₁ μ₂ (fun a b hab ↦ ?_) hIco
  exact ne_top_of_le_ne_top (hIio_ne_top b) (measure_mono Set.Ico_subset_Iio_self)

/-- Lebesgue integral change of variables for radial functions of `(ν y) ^ ℓ` over `[a, b)`. -/
theorem lintegral_comp_pow_norm {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (hν : ∀ x, ν x = 0 → x = 0) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {a b : ℝ} (ha : 0 ≤ a) :
    ∫⁻ y in {y | a ≤ (ν y) ^ ℓ ∧ (ν y) ^ ℓ < b}, f ((ν y) ^ ℓ) ∂volume =
      ENNReal.ofReal (unitBallVolume ν) * ∫⁻ r in Set.Ico a b, f r ∂volume := by
  let φ : (Fin ℓ → ℝ) → ℝ := fun y ↦ (ν y) ^ ℓ
  have hφ : Measurable φ := ((continuous_of_seminorm ν).pow ℓ).measurable
  have hpre : {y : Fin ℓ → ℝ | a ≤ (ν y) ^ ℓ ∧ (ν y) ^ ℓ < b} = φ ⁻¹' Set.Ico a b := rfl
  have hcap : Set.Ico a b ∩ Set.Ici (0 : ℝ) = Set.Ico a b :=
    Set.inter_eq_left.mpr fun r hr ↦ ha.trans hr.1
  rw [hpre, ← setLIntegral_map measurableSet_Ico hf hφ, map_pow_norm_volume hℓ ν hν,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    Measure.restrict_restrict measurableSet_Ico, hcap]

/-- Bochner integral change of variables for radial functions of `(ν y) ^ ℓ` over `ℝ^ℓ`. -/
theorem integral_comp_pow_norm_univ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (hν : ∀ x, ν x = 0 → x = 0) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y : Fin ℓ → ℝ, f ((ν y) ^ ℓ) =
      unitBallVolume ν * ∫ r in Set.Ioi (0 : ℝ), f r := by
  have hφ : Measurable fun y : Fin ℓ → ℝ ↦ (ν y) ^ ℓ :=
    ((continuous_of_seminorm ν).pow ℓ).measurable
  rw [← integral_map hφ.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable,
    map_pow_norm_volume hℓ ν hν, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (unitBallVolume_pos ν hν).le,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

/-- Bochner integral change of variables for radial functions of `(ν y) ^ ℓ` over `[a, b)`. -/
theorem integral_comp_pow_norm {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (hν : ∀ x, ν x = 0 → x = 0) {f : ℝ → ℝ} (hf : Measurable f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ y in {y | a ≤ (ν y) ^ ℓ ∧ (ν y) ^ ℓ < b}, f ((ν y) ^ ℓ) =
      unitBallVolume ν * ∫ r in a..b, f r := by
  let φ : (Fin ℓ → ℝ) → ℝ := fun y ↦ (ν y) ^ ℓ
  have hφ : Measurable φ := ((continuous_of_seminorm ν).pow ℓ).measurable
  have hpre : {y : Fin ℓ → ℝ | a ≤ (ν y) ^ ℓ ∧ (ν y) ^ ℓ < b} = φ ⁻¹' Set.Ico a b := rfl
  have hcap : Set.Ico a b ∩ Set.Ici (0 : ℝ) = Set.Ico a b :=
    Set.inter_eq_left.mpr fun r hr ↦ ha.trans hr.1
  rw [hpre, ← setIntegral_map measurableSet_Ico hf.stronglyMeasurable.aestronglyMeasurable
      hφ.aemeasurable,
    map_pow_norm_volume hℓ ν hν, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (unitBallVolume_pos ν hν).le,
    Measure.restrict_restrict measurableSet_Ico, hcap,
    restrict_Ico_eq_restrict_Ioc, intervalIntegral.integral_of_le hab]

/-! ### Part 2: Explicit Unit Ball Volumes -/

/-- The supremum norm on `ℝ^ℓ` viewed as a `Seminorm ℝ (Fin ℓ → ℝ)`. -/
noncomputable def supNorm (ℓ : ℕ) : Seminorm ℝ (Fin ℓ → ℝ) :=
  normSeminorm ℝ (Fin ℓ → ℝ)

/-- Definitional unfolding of `supNorm`. -/
theorem supNorm_def (ℓ : ℕ) : supNorm ℓ = normSeminorm ℝ (Fin ℓ → ℝ) := rfl

/-- Evaluation of `supNorm`. -/
@[simp, grind =]
theorem supNorm_apply (ℓ : ℕ) (x : Fin ℓ → ℝ) : supNorm ℓ x = ‖x‖ := rfl

/-- The supremum norm is positive-definite. -/
theorem supNorm_pos_def (ℓ : ℕ) : ∀ x : Fin ℓ → ℝ, supNorm ℓ x = 0 → x = 0 :=
  fun _ hx ↦ norm_eq_zero.mp hx

/-- The Lebesgue volume of the unit ball of the supremum norm on `ℝ^ℓ` is `2 ^ ℓ`. -/
theorem unitBallVolume_supNorm (ℓ : ℕ) : unitBallVolume (supNorm ℓ) = 2 ^ ℓ := by
  have hball : normBall (supNorm ℓ) 1 = Set.univ.pi (fun _ : Fin ℓ ↦ Set.Ioo (-1 : ℝ) 1) := by
    ext x
    simp only [mem_normBall_iff, supNorm_apply, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Ioo, pi_norm_lt_iff one_pos, Real.norm_eq_abs, abs_lt]
  rw [unitBallVolume_def, hball]
  change (Measure.pi (fun _ : Fin ℓ ↦ (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioo (-1 : ℝ) 1)).toReal = 2 ^ ℓ
  rw [Measure.pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.toReal_ofReal (by positivity)

/-- The `L^p`-norm on `ℝ^ℓ` (`1 ≤ p`) viewed as a `Seminorm ℝ (Fin ℓ → ℝ)`. -/
noncomputable def lpNorm (ℓ : ℕ) (p : ℝ) (hp : 1 ≤ p) : Seminorm ℝ (Fin ℓ → ℝ) :=
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  (normSeminorm ℝ (PiLp (ENNReal.ofReal p) (fun _ : Fin ℓ ↦ ℝ))).comp
    (WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin ℓ → ℝ)).symm.toLinearMap

/-- Definitional unfolding of `lpNorm`. -/
theorem lpNorm_def (ℓ : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    lpNorm ℓ p hp =
      have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
      (normSeminorm ℝ (PiLp (ENNReal.ofReal p) (fun _ : Fin ℓ ↦ ℝ))).comp
        (WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin ℓ → ℝ)).symm.toLinearMap := rfl

/-- The `p`-th power of `lpNorm` is the sum of `p`-th powers of coordinate absolute values. -/
theorem lpNorm_rpow_apply (ℓ : ℕ) (p : ℝ) (hp : 1 ≤ p) (x : Fin ℓ → ℝ) :
    (lpNorm ℓ p hp x) ^ p = ∑ i : Fin ℓ, |x i| ^ p := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hval : lpNorm ℓ p hp x = (∑ i : Fin ℓ, |x i| ^ p) ^ (1 / p) := by
    change ‖WithLp.toLp (ENNReal.ofReal p) x‖ = _
    rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hp0)]
    simp [htoReal, Real.norm_eq_abs]
  rw [hval, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- Evaluation formula for `lpNorm`. -/
@[simp, grind =]
theorem lpNorm_apply (ℓ : ℕ) (p : ℝ) (hp : 1 ≤ p) (x : Fin ℓ → ℝ) :
    lpNorm ℓ p hp x = (∑ i : Fin ℓ, |x i| ^ p) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  rw [← lpNorm_rpow_apply ℓ p hp x, ← Real.rpow_mul (apply_nonneg (lpNorm ℓ p hp) x),
    mul_inv_cancel₀ hp0.ne', Real.rpow_one]

/-- Every `L^p`-norm (`1 ≤ p`) is positive-definite. -/
theorem lpNorm_pos_def (ℓ : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    ∀ x : Fin ℓ → ℝ, lpNorm ℓ p hp x = 0 → x = 0 := by
  intro x hx
  have hp0 : 0 < p := by linarith
  have hsum : ∑ i : Fin ℓ, |x i| ^ p = 0 := by
    rw [← lpNorm_rpow_apply ℓ p hp x, hx, Real.zero_rpow hp0.ne']
  ext i
  have hi : |x i| ^ p = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _).mp
      hsum i (Finset.mem_univ i)
  rw [Real.rpow_eq_zero (abs_nonneg _) hp0.ne'] at hi
  exact abs_eq_zero.mp hi

private theorem integral_exp_neg_rpow_Ioi {q : ℝ} (hq : 0 < q) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ q) = Real.Gamma (1 + 1 / q) := by
  have hqinv : 0 < 1 / q := one_div_pos.mpr hq
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ Real.exp (-y) * y ^ (1 / q - 1)) hq
  have hcongr :
      ∫ t in Set.Ioi (0 : ℝ), (q * t ^ (q - 1)) • (Real.exp (-t ^ q) * (t ^ q) ^ (1 / q - 1)) =
        ∫ t in Set.Ioi (0 : ℝ), q * Real.exp (-t ^ q) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [smul_eq_mul]
    rw [← Real.rpow_mul ht0.le, show q * (1 / q - 1) = 1 - q by field_simp]
    calc
      q * t ^ (q - 1) * (Real.exp (-t ^ q) * t ^ (1 - q)) =
          q * Real.exp (-t ^ q) * (t ^ (q - 1) * t ^ (1 - q)) := by ring
      _ = q * Real.exp (-t ^ q) * t ^ ((q - 1) + (1 - q)) := by rw [← Real.rpow_add ht0]
      _ = q * Real.exp (-t ^ q) := by simp
  rw [hcongr, integral_const_mul, ← Real.Gamma_eq_integral hqinv] at hsub
  have h1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ q) = (1 / q) * Real.Gamma (1 / q) := by
    rw [← hsub]; field_simp
  rw [h1, add_comm, Real.Gamma_add_one hqinv.ne']

private theorem integral_exp_neg_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ∫ t : ℝ, Real.exp (-|t| ^ p) = 2 * Real.Gamma (1 + 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hIoi_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hIic_exp : IntegrableOn (fun t : ℝ ↦ Real.exp t) (Set.Iic 0) := by
    simpa using integrableOn_exp_mul_Iic (a := 1) (by norm_num) 0
  have hdom : Integrable (fun t : ℝ ↦ Real.exp 1 * Real.exp (-|t|)) := by
    refine Integrable.const_mul ?_ (Real.exp 1)
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hIic_exp.congr_fun (fun t ht ↦ by simp [abs_of_nonpos ht]) measurableSet_Iic,
      hIoi_exp.congr_fun (fun t ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi⟩
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-|t| ^ p)) := by
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    by_cases ht : 1 ≤ |t|
    · have : |t| ≤ |t| ^ p := by simpa using Real.rpow_le_rpow_of_exponent_le ht hp
      linarith
    · push Not at ht
      have : 0 ≤ |t| ^ p := Real.rpow_nonneg (abs_nonneg t) p
      linarith
  have hsplit : ∫ t : ℝ, Real.exp (-|t| ^ p) =
      (∫ t in Set.Iic (0 : ℝ), Real.exp (-|t| ^ p)) +
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-|t| ^ p)) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hIoi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-|t| ^ p) = Real.Gamma (1 + 1 / p) := by
    rw [← integral_exp_neg_rpow_Ioi hp0]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [abs_of_pos ht]
  have hIic : ∫ t in Set.Iic (0 : ℝ), Real.exp (-|t| ^ p) = Real.Gamma (1 + 1 / p) := by
    rw [← hIoi]
    simpa [neg_zero, abs_neg] using
      (integral_comp_neg_Ioi (f := fun t : ℝ ↦ Real.exp (-|t| ^ p)) (c := (0 : ℝ))).symm
  rw [hsplit, hIic, hIoi, two_mul]

/-- The Lebesgue volume of the unit `L^p`-ball on `ℝ^ℓ` (`1 ≤ ℓ`, `1 ≤ p`) is
`2 ^ ℓ * Γ(1 + 1 / p) ^ ℓ / Γ(1 + ℓ / p)`. -/
theorem unitBallVolume_lpNorm (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : ℝ) (hp : 1 ≤ p) :
    unitBallVolume (lpNorm ℓ p hp) =
      2 ^ ℓ * Real.Gamma (1 + 1 / p) ^ ℓ / Real.Gamma (1 + (ℓ : ℝ) / p) := by
  have hp0 : 0 < p := by linarith
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hLHS :
      ∫ x : Fin ℓ → ℝ, Real.exp (-(lpNorm ℓ p hp x) ^ p) =
        2 ^ ℓ * Real.Gamma (1 + 1 / p) ^ ℓ := by
    have hfun : (fun x : Fin ℓ → ℝ ↦ Real.exp (-(lpNorm ℓ p hp x) ^ p)) =
        fun x ↦ ∏ i : Fin ℓ, Real.exp (-|x i| ^ p) := by
      funext x
      rw [lpNorm_rpow_apply, ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [hfun, integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-|t| ^ p)),
      Fintype.card_fin, integral_exp_neg_abs_rpow hp, mul_pow]
  have hRHS :
      ∫ x : Fin ℓ → ℝ, Real.exp (-(lpNorm ℓ p hp x) ^ p) =
        unitBallVolume (lpNorm ℓ p hp) * Real.Gamma (1 + (ℓ : ℝ) / p) := by
    have hfun : (fun x : Fin ℓ → ℝ ↦ Real.exp (-(lpNorm ℓ p hp x) ^ p)) =
        fun x ↦ Real.exp (-((lpNorm ℓ p hp x) ^ ℓ) ^ (p / (ℓ : ℝ))) := by
      funext x
      congr 2
      rw [← Real.rpow_natCast (lpNorm ℓ p hp x) ℓ,
        ← Real.rpow_mul (apply_nonneg (lpNorm ℓ p hp) x), mul_div_cancel₀ p hℓ_pos.ne']
    rw [hfun,
      integral_comp_pow_norm_univ hℓ (lpNorm ℓ p hp) (lpNorm_pos_def ℓ p hp)
        (by fun_prop : Measurable fun r : ℝ ↦ Real.exp (-r ^ (p / (ℓ : ℝ)))),
      integral_exp_neg_rpow_Ioi (div_pos hp0 hℓ_pos), one_div_div]
  have hGpos : 0 < Real.Gamma (1 + (ℓ : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
  rw [eq_div_iff hGpos.ne', ← hRHS, hLHS]

/-! ### Part 3: Target Sets, Unipotent Lattice Relation, and Volume Formula -/

/-- The Diophantine target region `E_T ⊆ ℝ^m × ℝ^n`. -/
def targetSet {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | (ν₁ p.1) ^ m < ψ ((ν₂ p.2) ^ n) ∧ 1 ≤ (ν₂ p.2) ^ n ∧ (ν₂ p.2) ^ n < T}

/-- Definitional unfolding of `targetSet`. -/
theorem targetSet_def {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) :
    targetSet ψ ν₁ ν₂ T =
      {p | (ν₁ p.1) ^ m < ψ ((ν₂ p.2) ^ n) ∧ 1 ≤ (ν₂ p.2) ^ n ∧ (ν₂ p.2) ^ n < T} := rfl

/-- Membership characterization for `targetSet`. -/
@[simp, grind =]
theorem mem_targetSet_iff {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    p ∈ targetSet ψ ν₁ ν₂ T ↔
      (ν₁ p.1) ^ m < ψ ((ν₂ p.2) ^ n) ∧ 1 ≤ (ν₂ p.2) ^ n ∧ (ν₂ p.2) ^ n < T := Iff.rfl

/-- The Diophantine target region `E_T` embedded in `ℝ^(m + n)` via `Fin.append`. -/
def targetSetVec {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) : Set (Fin (m + n) → ℝ) :=
  {w | (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m <
      ψ ((ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
    1 ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
    (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < T}

/-- Definitional unfolding of `targetSetVec`. -/
theorem targetSetVec_def {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) :
    targetSetVec ψ ν₁ ν₂ T =
      {w | (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m <
          ψ ((ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
        1 ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
        (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < T} := rfl

/-- Membership characterization for `targetSetVec`. -/
@[simp, grind =]
theorem mem_targetSetVec_iff {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) (w : Fin (m + n) → ℝ) :
    w ∈ targetSetVec ψ ν₁ ν₂ T ↔
      (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m <
          ψ ((ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
        1 ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
        (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < T := Iff.rfl

/-- The homeomorphism `ℝ^m × ℝ^n ≃ₜ ℝ^(m + n)` given by `Fin.append`. -/
def finAppendHomeomorph (m n : ℕ) : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₜ (Fin (m + n) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i ↦ w (Fin.castAdd n i), fun j ↦ w (Fin.natAdd m j))
  left_inv p := by
    ext i
    · exact Fin.append_left p.1 p.2 i
    · exact Fin.append_right p.1 p.2 i
  right_inv w := by
    funext k
    refine Fin.addCases (fun i ↦ Fin.append_left _ _ i) (fun j ↦ Fin.append_right _ _ j) k
  continuous_toFun := continuous_pi fun k ↦
    Fin.addCases (fun i ↦ by
        simp only [Fin.append_left]
        exact (continuous_apply i).comp continuous_fst)
      (fun j ↦ by
        simp only [Fin.append_right]
        exact (continuous_apply j).comp continuous_snd) k
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply (Fin.castAdd n i)).prodMk
      (continuous_pi fun j ↦ continuous_apply (Fin.natAdd m j))

/-- Application formula for `finAppendHomeomorph`. -/
@[simp, grind =]
theorem finAppendHomeomorph_apply (m n : ℕ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    finAppendHomeomorph m n p = Fin.append p.1 p.2 := rfl

/-- Inverse application formula for `finAppendHomeomorph`. -/
@[simp, grind =]
theorem finAppendHomeomorph_symm_apply (m n : ℕ) (w : Fin (m + n) → ℝ) :
    (finAppendHomeomorph m n).symm w =
      (fun i ↦ w (Fin.castAdd n i), fun j ↦ w (Fin.natAdd m j)) := rfl

/-- `finAppendHomeomorph` preserves Lebesgue measure. -/
theorem measurePreserving_finAppend (m n : ℕ) :
    MeasurePreserving (finAppendHomeomorph m n) volume volume := by
  have hcomp :
      (finAppendHomeomorph m n : ((Fin m → ℝ) × (Fin n → ℝ)) → Fin (m + n) → ℝ) =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) ↦ ℝ) finSumFinEquiv) ∘
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm := by
    funext p k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [finAppendHomeomorph_apply, Fin.append_left, Function.comp_apply,
        MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
      rw [← finSumFinEquiv_apply_left i, Equiv.piCongrLeft_apply_apply]
      rfl
    · simp only [finAppendHomeomorph_apply, Fin.append_right, Function.comp_apply,
        MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
      rw [← finSumFinEquiv_apply_right j, Equiv.piCongrLeft_apply_apply]
      rfl
  rw [hcomp]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + n) ↦ ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n ↦ ℝ))

/-- `finAppendHomeomorph` maps `targetSet` onto `targetSetVec`. -/
theorem image_finAppendHomeomorph_targetSet {m n : ℕ} (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) :
    finAppendHomeomorph m n '' targetSet ψ ν₁ ν₂ T = targetSetVec ψ ν₁ ν₂ T := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [Fin.append_left, Fin.append_right] using hp
  · intro hw
    exact ⟨(finAppendHomeomorph m n).symm w, hw, (finAppendHomeomorph m n).apply_symm_apply w⟩

/-- `targetSet` and `targetSetVec` have identical Lebesgue volume. -/
theorem volume_targetSetVec_eq_volume_targetSet {m n : ℕ} (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) :
    volume (targetSetVec ψ ν₁ ν₂ T) = volume (targetSet ψ ν₁ ν₂ T) := by
  have hpre : finAppendHomeomorph m n ⁻¹' targetSetVec ψ ν₁ ν₂ T = targetSet ψ ν₁ ν₂ T := by
    ext p
    simp [Fin.append_left, Fin.append_right]
  rw [← hpre, (measurePreserving_finAppend m n).measure_preimage_emb
    (finAppendHomeomorph m n).measurableEmbedding]

private theorem measurable_indicator_of_continuousOn_isClosed {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsClosed s) (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : s.indicator f ⁻¹' U =
      (s ∩ f ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx]
  rw [hpre]
  have hopen : IsOpen ((Subtype.val : s → ℝ) ⁻¹' (f ⁻¹' U)) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).isOpen_preimage U hU
  obtain ⟨V, hV, hVs⟩ := isOpen_induced_iff.mp hopen
  have h1 : s ∩ f ⁻¹' U = s ∩ V := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      have : (⟨x, hx⟩ : s) ∈ (Subtype.val : s → ℝ) ⁻¹' V := by
        rw [hVs]; exact hfx
      exact ⟨hx, this⟩
    · rintro ⟨hx, hxV⟩
      have : (⟨x, hx⟩ : s) ∈ (Subtype.val : s → ℝ) ⁻¹' (f ⁻¹' U) := by
        rw [← hVs]; exact hxV
      exact ⟨hx, this⟩
  rw [h1]
  refine (hs.measurableSet.inter hV.measurableSet).union ?_
  split_ifs
  · exact hs.measurableSet.compl
  · exact MeasurableSet.empty

/-- `targetSet` is measurable whenever `ψ` is continuous on `[1, ∞)`. -/
theorem measurableSet_targetSet {m n : ℕ} {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) :
    MeasurableSet (targetSet ψ ν₁ ν₂ T) := by
  let ψ' : ℝ → ℝ := (Set.Ici (1 : ℝ)).indicator ψ
  have hψ' : Measurable ψ' := measurable_indicator_of_continuousOn_isClosed isClosed_Ici hψ
  have hν₁ : Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ (ν₁ p.1) ^ m :=
    (((continuous_of_seminorm ν₁).comp continuous_fst).pow m).measurable
  have hν₂ : Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ (ν₂ p.2) ^ n :=
    (((continuous_of_seminorm ν₂).comp continuous_snd).pow n).measurable
  have hset : targetSet ψ ν₁ ν₂ T =
      {p | (ν₁ p.1) ^ m < ψ' ((ν₂ p.2) ^ n)} ∩
        ({p | 1 ≤ (ν₂ p.2) ^ n} ∩ {p | (ν₂ p.2) ^ n < T}) := by
    ext p
    simp only [mem_targetSet_iff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rwa [show ψ' ((ν₂ p.2) ^ n) = ψ ((ν₂ p.2) ^ n) from
        Set.indicator_of_mem (Set.mem_Ici.mpr h2) ψ], h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rwa [show ψ' ((ν₂ p.2) ^ n) = ψ ((ν₂ p.2) ^ n) from
        Set.indicator_of_mem (Set.mem_Ici.mpr h2) ψ] at h1, h2, h3⟩
  rw [hset]
  exact (measurableSet_lt hν₁ (hψ'.comp hν₂)).inter
    ((measurableSet_le measurable_const hν₂).inter (measurableSet_lt hν₂ measurable_const))

/-- `targetSetVec` is measurable whenever `ψ` is continuous on `[1, ∞)`. -/
theorem measurableSet_targetSetVec {m n : ℕ} {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) :
    MeasurableSet (targetSetVec ψ ν₁ ν₂ T) := by
  rw [← image_finAppendHomeomorph_targetSet]
  exact (finAppendHomeomorph m n).measurableEmbedding.measurableSet_image.mpr
    (measurableSet_targetSet hψ ν₁ ν₂ T)

/-- `targetSet` is bounded when `m, n ≥ 1`, `ν₁, ν₂` are positive-definite, and `ψ` is
non-increasing on `[1, ∞)`. -/
theorem isBounded_targetSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) (T : ℝ) :
    Bornology.IsBounded (targetSet ψ ν₁ ν₂ T) := by
  refine ((isBounded_normBall ν₁ hν₁ ((max (ψ 1) 0) ^ ((m : ℝ)⁻¹))).prod
      (isBounded_normBall ν₂ hν₂ ((max T 0) ^ ((n : ℝ)⁻¹)))).subset ?_
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  have hTpos : 0 < T := lt_of_lt_of_le one_pos (h2.trans h3.le)
  have hψ1 : ψ ((ν₂ y) ^ n) ≤ ψ 1 := hψ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h2) h2
  have hψpos : 0 < ψ 1 := lt_of_le_of_lt (pow_nonneg (apply_nonneg ν₁ x) m) (h1.trans_le hψ1)
  refine ⟨?_, ?_⟩
  · rw [mem_normBall_iff, max_eq_left hψpos.le]
    exact (rpow_nat_lt_iff_lt_rpow_inv (apply_nonneg ν₁ x) hψpos hm).mp (h1.trans_le hψ1)
  · rw [mem_normBall_iff, max_eq_left hTpos.le]
    exact (rpow_nat_lt_iff_lt_rpow_inv (apply_nonneg ν₂ y) hTpos hn).mp h3

/-- `targetSetVec` is bounded under the same hypotheses as `isBounded_targetSet`. -/
theorem isBounded_targetSetVec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) (T : ℝ) :
    Bornology.IsBounded (targetSetVec ψ ν₁ ν₂ T) := by
  obtain ⟨R, hR⟩ := (isBounded_targetSet hm hn hψ_anti ν₁ hν₁ ν₂ hν₂ T).subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : Fin (m + n) → ℝ)) (r := R)).subset ?_
  intro w hw
  have hp : (finAppendHomeomorph m n).symm w ∈ targetSet ψ ν₁ ν₂ T := hw
  have hnorm : ‖(finAppendHomeomorph m n).symm w‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hnorm)).mpr fun k ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · exact (norm_le_pi_norm (fun i' ↦ w (Fin.castAdd n i')) i).trans
      ((le_max_left _ _).trans hnorm)
  · exact (norm_le_pi_norm (fun j' ↦ w (Fin.natAdd m j')) j).trans
      ((le_max_right _ _).trans hnorm)

/-- The origin does not belong to `targetSetVec` whenever `1 ≤ n`. -/
theorem zero_notMem_targetSetVec {m n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T : ℝ) :
    (0 : Fin (m + n) → ℝ) ∉ targetSetVec ψ ν₁ ν₂ T := by
  intro h
  have h1 : 1 ≤ (ν₂ 0) ^ n := h.2.1
  rw [map_zero, zero_pow (by omega)] at h1
  linarith

/-- `targetSetVec` is monotone in the cutoff parameter `T`. -/
theorem targetSetVec_mono {m n : ℕ} (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) :
    Monotone (targetSetVec ψ ν₁ ν₂) :=
  fun _ _ hT _ hw ↦ ⟨hw.1, hw.2.1, hw.2.2.trans_le hT⟩

/-- The set of integer solutions `(p, q) ∈ ℤ^m × ℤ^n` to the Diophantine inequalities with
congruence condition `(p, q) ≡ v (mod N)` and norm cutoff `1 ≤ ν₂(q)^n < T`. -/
def diophantineSolutions {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (v : Fin (m + n) → ℤ) (N : ℕ)
    (ϑ : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) : Set ((Fin m → ℤ) × (Fin n → ℤ)) :=
  {pq |
    (ν₁ (ϑ *ᵥ (fun j ↦ (pq.2 j : ℝ)) + (fun i ↦ (pq.1 i : ℝ)))) ^ m <
        ψ ((ν₂ (fun j ↦ (pq.2 j : ℝ))) ^ n) ∧
      (∀ k : Fin (m + n), (N : ℤ) ∣ (Fin.append pq.1 pq.2 k - v k)) ∧
      1 ≤ (ν₂ (fun j ↦ (pq.2 j : ℝ))) ^ n ∧
      (ν₂ (fun j ↦ (pq.2 j : ℝ))) ^ n < T}

/-- Definitional unfolding of `diophantineSolutions`. -/
theorem diophantineSolutions_def {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (v : Fin (m + n) → ℤ) (N : ℕ)
    (ϑ : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    diophantineSolutions ψ ν₁ ν₂ v N ϑ T =
      {pq |
        (ν₁ (ϑ *ᵥ (fun j ↦ (pq.2 j : ℝ)) + (fun i ↦ (pq.1 i : ℝ)))) ^ m <
            ψ ((ν₂ (fun j ↦ (pq.2 j : ℝ))) ^ n) ∧
          (∀ k : Fin (m + n), (N : ℤ) ∣ (Fin.append pq.1 pq.2 k - v k)) ∧
          1 ≤ (ν₂ (fun j ↦ (pq.2 j : ℝ))) ^ n ∧
          (ν₂ (fun j ↦ (pq.2 j : ℝ))) ^ n < T} := rfl

/-- Membership characterization for `diophantineSolutions`. -/
@[simp, grind =]
theorem mem_diophantineSolutions_iff {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (v : Fin (m + n) → ℤ) (N : ℕ)
    (ϑ : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) (pq : (Fin m → ℤ) × (Fin n → ℤ)) :
    pq ∈ diophantineSolutions ψ ν₁ ν₂ v N ϑ T ↔
      (ν₁ (ϑ *ᵥ (fun j ↦ (pq.2 j : ℝ)) + (fun i ↦ (pq.1 i : ℝ)))) ^ m <
          ψ ((ν₂ (fun j ↦ (pq.2 j : ℝ))) ^ n) ∧
        (∀ k : Fin (m + n), (N : ℤ) ∣ (Fin.append pq.1 pq.2 k - v k)) ∧
        1 ≤ (ν₂ (fun j ↦ (pq.2 j : ℝ))) ^ n ∧
        (ν₂ (fun j ↦ (pq.2 j : ℝ))) ^ n < T := Iff.rfl

/-- The cardinal count `N(ϑ, T)` of Diophantine solutions with congruence conditions. -/
noncomputable def diophantineCount {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (v : Fin (m + n) → ℤ) (N : ℕ)
    (ϑ : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) : ℕ∞ :=
  (diophantineSolutions ψ ν₁ ν₂ v N ϑ T).encard

/-- Definitional unfolding of `diophantineCount`. -/
theorem diophantineCount_def {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (v : Fin (m + n) → ℤ) (N : ℕ)
    (ϑ : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    diophantineCount ψ ν₁ ν₂ v N ϑ T = (diophantineSolutions ψ ν₁ ν₂ v N ϑ T).encard := rfl

/-- Equating the Diophantine solution count `N(ϑ, T)` with the number of points of the sheared
affine lattice `u(ϑ)(Nℤ^(m+n) + v)` inside `targetSetVec`. -/
theorem diophantineCount_eq_encard_inter {m n : ℕ} (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ))
    (v : Fin (m + n) → ℤ) (N : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    (diophantineSolutions ψ ν₁ ν₂ v N ϑ T).encard =
      ((fun z : Fin (m + n) → ℤ ↦
          (Dynamics.blockUpperUnipotent m n ϑ).1 *ᵥ
            (fun k ↦ (N : ℝ) * (z k : ℝ) + (v k : ℝ))) '' Set.univ ∩
        targetSetVec ψ ν₁ ν₂ T).encard := by
  let Φ : (Fin m → ℤ) × (Fin n → ℤ) → Fin (m + n) → ℝ :=
    fun pq ↦ (Dynamics.blockUpperUnipotent m n ϑ).1 *ᵥ
      (fun k ↦ ((Fin.append pq.1 pq.2 k : ℤ) : ℝ))
  have hΦ_eval : ∀ pq : (Fin m → ℤ) × (Fin n → ℤ),
      Φ pq = Fin.append (ϑ *ᵥ (fun j ↦ (pq.2 j : ℝ)) + (fun i ↦ (pq.1 i : ℝ)))
        (fun j ↦ (pq.2 j : ℝ)) := fun pq ↦ by
    have hcast : (fun k ↦ ((Fin.append pq.1 pq.2 k : ℤ) : ℝ)) =
        Fin.append (fun i ↦ (pq.1 i : ℝ)) (fun j ↦ (pq.2 j : ℝ)) := by
      funext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [Fin.append_left, Fin.append_right]
    simp only [Φ, hcast, Dynamics.blockUpperUnipotent_mulVec_append, add_comm]
  have hΦ_inj : Function.Injective Φ := by
    intro pq₁ pq₂ h
    rw [hΦ_eval, hΦ_eval] at h
    have hq : pq₁.2 = pq₂.2 := funext fun j ↦ by
      simpa [Fin.append_right] using congrFun h (Fin.natAdd m j)
    have hp : pq₁.1 = pq₂.1 := funext fun i ↦ by
      simpa [Fin.append_left, Pi.add_apply, hq] using congrFun h (Fin.castAdd n i)
    exact Prod.ext hp hq
  rw [← hΦ_inj.encard_image]
  congr 1
  ext w
  constructor
  · rintro ⟨⟨p, q⟩, ⟨h1, hcong, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · choose z hz using hcong
      refine ⟨z, Set.mem_univ z,
        congrArg ((Dynamics.blockUpperUnipotent m n ϑ).1 *ᵥ ·) (funext fun k ↦ ?_)⟩
      have hk : Fin.append p q k = (N : ℤ) * z k + v k := eq_add_of_sub_eq (hz k)
      rw [hk]; push_cast; ring
    · rw [hΦ_eval, mem_targetSetVec_iff]
      simpa [Fin.append_left, Fin.append_right] using ⟨h1, h2, h3⟩
  · rintro ⟨⟨z, -, rfl⟩, hw⟩
    let r : Fin (m + n) → ℤ := fun k ↦ (N : ℤ) * z k + v k
    let p : Fin m → ℤ := fun i ↦ r (Fin.castAdd n i)
    let q : Fin n → ℤ := fun j ↦ r (Fin.natAdd m j)
    have happe : Fin.append p q = r := funext fun k ↦
      Fin.addCases (fun i ↦ by simp [p, Fin.append_left])
        (fun j ↦ by simp [q, Fin.append_right]) k
    have hΦpq : Φ (p, q) = (Dynamics.blockUpperUnipotent m n ϑ).1 *ᵥ
        (fun k ↦ (N : ℝ) * (z k : ℝ) + (v k : ℝ)) :=
      congrArg ((Dynamics.blockUpperUnipotent m n ϑ).1 *ᵥ ·)
        (funext fun k ↦ by rw [happe]; simp [r])
    refine ⟨(p, q), ⟨?_, fun k ↦ by rw [happe]; exact ⟨z k, by simp [r]⟩, ?_, ?_⟩, hΦpq⟩
    · have h1 := hw.1
      dsimp only at h1
      rw [← hΦpq, hΦ_eval] at h1
      simpa only [Fin.append_left, Fin.append_right] using h1
    · simpa [← hΦpq, hΦ_eval, Fin.append_right] using hw.2.1
    · simpa [← hΦpq, hΦ_eval, Fin.append_right] using hw.2.2

/-- Finiteness of the Diophantine solution set `diophantineSolutions` under boundedness
hypotheses. -/
theorem diophantineSolutions_finite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    (v : Fin (m + n) → ℤ) (N : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    (diophantineSolutions ψ ν₁ ν₂ v N ϑ T).Finite := by
  obtain ⟨R, hR⟩ := (isBounded_targetSetVec hm hn hψ_anti ν₁ hν₁ ν₂ hν₂ T).subset_closedBall 0
  let M : ℝ := ∑ i : Fin m, ∑ j : Fin n, |ϑ i j|
  let B : ℝ := (1 + M) * max R 0
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let ι : (Fin m → ℤ) × (Fin n → ℤ) → Fin (m + n) → ℤ := fun pq ↦ Fin.append pq.1 pq.2
  have hι_inj : Function.Injective ι := fun pq₁ pq₂ h ↦
    Prod.ext (funext fun i ↦ by simpa [ι, Fin.append_left] using congrFun h (Fin.castAdd n i))
      (funext fun j ↦ by simpa [ι, Fin.append_right] using congrFun h (Fin.natAdd m j))
  have hbox : (Set.univ.pi fun _ : Fin (m + n) ↦ Set.Icc (⌊-B⌋ : ℤ) (⌈B⌉ : ℤ)).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine (hbox.preimage hι_inj.injOn).subset ?_
  rintro ⟨p, q⟩ ⟨h1, -, h2, h3⟩
  let w : Fin (m + n) → ℝ :=
    Fin.append (ϑ *ᵥ (fun j ↦ (q j : ℝ)) + (fun i ↦ (p i : ℝ))) (fun j ↦ (q j : ℝ))
  have hw_norm : ‖w‖ ≤ max R 0 := by
    have hw : w ∈ targetSetVec ψ ν₁ ν₂ T := by
      rw [mem_targetSetVec_iff]
      simpa [w, Fin.append_left, Fin.append_right] using ⟨h1, h2, h3⟩
    exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw : ‖w‖ ≤ R).trans
      (le_max_left R 0)
  have hq_le : ∀ j : Fin n, |(q j : ℝ)| ≤ max R 0 := fun j ↦ by
    simpa [w, Fin.append_right, Real.norm_eq_abs] using
      (norm_le_pi_norm w (Fin.natAdd m j)).trans hw_norm
  intro k _
  suffices hbound : |(ι (p, q) k : ℝ)| ≤ B by
    have hle := abs_le.mp hbound
    exact ⟨Int.cast_le.mp ((Int.floor_le (-B)).trans hle.1),
      Int.cast_le.mp (hle.2.trans (Int.le_ceil B))⟩
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [ι, Fin.append_left]
    have hi : |(ϑ *ᵥ (fun j ↦ (q j : ℝ))) i + (p i : ℝ)| ≤ max R 0 := by
      simpa [w, Fin.append_left, Pi.add_apply, Real.norm_eq_abs] using
        (norm_le_pi_norm w (Fin.castAdd n i)).trans hw_norm
    have hmul : |(ϑ *ᵥ (fun j ↦ (q j : ℝ))) i| ≤ M * max R 0 := by
      calc
        |(ϑ *ᵥ (fun j ↦ (q j : ℝ))) i| = |∑ j : Fin n, ϑ i j * (q j : ℝ)| := rfl
        _ ≤ ∑ j : Fin n, |ϑ i j * (q j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, |ϑ i j| * max R 0 := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq_le j) (abs_nonneg _)
        _ = (∑ j : Fin n, |ϑ i j|) * max R 0 := (Finset.sum_mul _ _ _).symm
        _ ≤ M * max R 0 := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i' : Fin m ↦ ∑ j : Fin n, |ϑ i' j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
          (le_max_right R 0)
    have htri : |(p i : ℝ)| ≤
        |(ϑ *ᵥ (fun j ↦ (q j : ℝ))) i + (p i : ℝ)| + |(ϑ *ᵥ (fun j ↦ (q j : ℝ))) i| := by
      have := abs_add_le ((ϑ *ᵥ (fun j ↦ (q j : ℝ))) i + (p i : ℝ))
        (-(ϑ *ᵥ (fun j ↦ (q j : ℝ))) i)
      simpa [abs_neg] using this
    nlinarith
  · simp only [ι, Fin.append_right]
    have : 0 ≤ M * max R 0 := mul_nonneg hM (le_max_right R 0)
    nlinarith [hq_le j]

/-- The Diophantine solution count `diophantineCount` is finite under boundedness hypotheses. -/
theorem diophantineCount_ne_top {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    (v : Fin (m + n) → ℤ) (N : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    diophantineCount ψ ν₁ ν₂ v N ϑ T ≠ ⊤ :=
  (diophantineSolutions_finite hm hn hψ_anti ν₁ hν₁ ν₂ hν₂ v N ϑ T).encard_lt_top.ne

/-- Exact `ℝ≥0∞`-valued Lebesgue volume formula for `targetSetVec`. -/
theorem volume_targetSetVec_ennreal_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T : ℝ} (hT : 1 ≤ T) :
    volume (targetSetVec ψ ν₁ ν₂ T) =
      ENNReal.ofReal (unitBallVolume ν₁ * unitBallVolume ν₂ * ∫ r in (1 : ℝ)..T, ψ r) := by
  rw [volume_targetSetVec_eq_volume_targetSet]
  change (volume.prod volume) (targetSet ψ ν₁ ν₂ T) = _
  rw [Measure.prod_apply_symm (measurableSet_targetSet hψ_cont ν₁ ν₂ T)]
  let A : Set (Fin n → ℝ) := {y | 1 ≤ (ν₂ y) ^ n ∧ (ν₂ y) ^ n < T}
  let ψ' : ℝ → ℝ := (Set.Ici (1 : ℝ)).indicator ψ
  have hψ'_meas : Measurable ψ' :=
    measurable_indicator_of_continuousOn_isClosed isClosed_Ici hψ_cont
  have hslice : ∀ y : Fin n → ℝ,
      volume ((fun x ↦ (x, y)) ⁻¹' targetSet ψ ν₁ ν₂ T) =
        A.indicator (fun y ↦ ENNReal.ofReal (unitBallVolume ν₁) *
          ENNReal.ofReal (ψ' ((ν₂ y) ^ n))) y := by
    intro y
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      have hpre : (fun x ↦ (x, y)) ⁻¹' targetSet ψ ν₁ ν₂ T =
          {x : Fin m → ℝ | (ν₁ x) ^ m < ψ ((ν₂ y) ^ n)} := by
        ext x; simp [hy.1, hy.2]
      rw [hpre, volume_pow_norm_lt hm ν₁, ← ofReal_unitBallVolume ν₁ hν₁, mul_comm,
        show ψ' ((ν₂ y) ^ n) = ψ ((ν₂ y) ^ n) from Set.indicator_of_mem (Set.mem_Ici.mpr hy.1) ψ]
    · rw [Set.indicator_of_notMem hy]
      have hpre : (fun x ↦ (x, y)) ⁻¹' targetSet ψ ν₁ ν₂ T = ∅ := by
        ext x; exact ⟨fun h ↦ (hy ⟨h.2.1, h.2.2⟩).elim, False.elim⟩
      rw [hpre, measure_empty]
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const (((continuous_of_seminorm ν₂).pow n).measurable)).inter
      (measurableSet_lt (((continuous_of_seminorm ν₂).pow n).measurable) measurable_const)
  have hf_meas : Measurable fun y : Fin n → ℝ ↦ ENNReal.ofReal (ψ' ((ν₂ y) ^ n)) :=
    ENNReal.measurable_ofReal.comp
      (hψ'_meas.comp (((continuous_of_seminorm ν₂).pow n).measurable))
  simp_rw [hslice]
  rw [lintegral_indicator hA_meas, lintegral_const_mul _ hf_meas,
    lintegral_comp_pow_norm hn ν₂ hν₂ (f := fun r ↦ ENNReal.ofReal (ψ' r))
      (ENNReal.measurable_ofReal.comp hψ'_meas) zero_le_one]
  have hcongr : ∫⁻ r in Set.Ico (1 : ℝ) T, ENNReal.ofReal (ψ' r) ∂volume =
      ∫⁻ r in Set.Ico (1 : ℝ) T, ENNReal.ofReal (ψ r) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ico fun r hr ↦ by
      rw [show ψ' r = ψ r from Set.indicator_of_mem (Set.mem_Ici.mpr hr.1) ψ]
  rw [hcongr]
  have hint : IntegrableOn ψ (Set.Ico (1 : ℝ) T) :=
    ((hψ_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ico (1 : ℝ) T)] ψ :=
    (ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ hψ_nonneg r hr.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, restrict_Ico_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le hT, ← mul_assoc,
    ← ENNReal.ofReal_mul (unitBallVolume_pos ν₁ hν₁).le,
    ← ENNReal.ofReal_mul (mul_nonneg (unitBallVolume_pos ν₁ hν₁).le
      (unitBallVolume_pos ν₂ hν₂).le)]

/-- `targetSetVec` has finite Lebesgue measure under standard assumptions on `ψ`. -/
theorem volume_targetSetVec_ne_top {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T : ℝ} (hT : 1 ≤ T) :
    volume (targetSetVec ψ ν₁ ν₂ T) ≠ ⊤ := by
  rw [volume_targetSetVec_ennreal_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hT]
  exact ENNReal.ofReal_ne_top

/-- Real-valued Lebesgue volume formula for `targetSetVec`. -/
theorem volume_targetSetVec_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T : ℝ} (hT : 1 ≤ T) :
    (volume (targetSetVec ψ ν₁ ν₂ T)).toReal =
      unitBallVolume ν₁ * unitBallVolume ν₂ * ∫ r in (1 : ℝ)..T, ψ r := by
  rw [volume_targetSetVec_ennreal_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hT]
  have hint_nn : 0 ≤ ∫ r in (1 : ℝ)..T, ψ r :=
    intervalIntegral.integral_nonneg hT fun r hr ↦ hψ_nonneg r hr.1
  exact ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (unitBallVolume_pos ν₁ hν₁).le
    (unitBallVolume_pos ν₂ hν₂).le) hint_nn)

/-- The partial sum `∑_{1 ≤ t < T} ψ(t)`. -/
noncomputable def partialSumPsi (ψ : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico 1 ⌈T⌉₊, ψ (t : ℝ)

/-- Definitional unfolding of `partialSumPsi`. -/
theorem partialSumPsi_def (ψ : ℝ → ℝ) (T : ℝ) :
    partialSumPsi ψ T = ∑ t ∈ Finset.Ico 1 ⌈T⌉₊, ψ (t : ℝ) := rfl

/-- Characterization of the summation range `Finset.Ico 1 ⌈T⌉₊` as `{t : ℕ | 1 ≤ t ∧ t < T}`. -/
theorem mem_Ico_ceil_iff {T : ℝ} {t : ℕ} :
    t ∈ Finset.Ico 1 ⌈T⌉₊ ↔ 1 ≤ t ∧ (t : ℝ) < T := by
  rw [Finset.mem_Ico, Nat.lt_ceil]

/-- Integral-to-sum comparison for continuous non-increasing nonnegative functions on `[1, ∞)`:
`|∫_1^T ψ(r) dr - ∑_{1 ≤ t < T} ψ(t)| ≤ ψ(1)`. -/
theorem abs_integral_sub_partialSumPsi_le {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    {T : ℝ} (hT : 1 ≤ T) :
    |(∫ r in (1 : ℝ)..T, ψ r) - partialSumPsi ψ T| ≤ ψ 1 := by
  have hψ1_nn : 0 ≤ ψ 1 := hψ_nonneg 1 (Set.mem_Ici.mpr le_rfl)
  by_cases hT1 : T = 1
  · subst hT1
    simp [partialSumPsi_def, hψ1_nn]
  have h1ltT : 1 < T := lt_of_le_of_ne hT (Ne.symm hT1)
  have hceil_ge : 2 ≤ ⌈T⌉₊ := by
    have : 1 < ⌈T⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1ltT)
    omega
  let k : ℕ := ⌈T⌉₊ - 1
  have hk1 : 1 ≤ k := by omega
  have hk_add : k + 1 = ⌈T⌉₊ := by omega
  have hk_lt_T : (k : ℝ) < T := Nat.lt_ceil.mp (by omega)
  have hT_le_k1 : T ≤ (k : ℝ) + 1 := by
    have : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    rw [← hk_add, Nat.cast_add, Nat.cast_one] at this
    exact this
  have hint_sub : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable ψ volume a b := fun a b ha hab ↦
    ContinuousOn.intervalIntegrable_of_Icc hab (hψ_cont.mono fun _ hx ↦ ha.trans hx.1)
  have hsplit : ∫ r in (1 : ℝ)..T, ψ r =
      (∫ r in (1 : ℝ)..(k : ℝ), ψ r) + ∫ r in (k : ℝ)..T, ψ r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 1 k le_rfl (by exact_mod_cast hk1))
      (hint_sub k T (by exact_mod_cast hk1) hk_lt_T.le)).symm
  have hsum_int : ∫ r in (1 : ℝ)..(k : ℝ), ψ r =
      ∑ t ∈ Finset.Ico 1 k, ∫ r in (t : ℝ)..((t + 1 : ℕ) : ℝ), ψ r := by
    simpa using (intervalIntegral.sum_integral_adjacent_intervals_Ico (f := ψ) (μ := volume)
      (a := fun t : ℕ ↦ (t : ℝ)) hk1 fun t ht ↦ hint_sub t (t + 1 : ℕ)
        (by exact_mod_cast ht.1) (by exact_mod_cast Nat.le_succ t)).symm
  have hunit_le : ∀ t ∈ Finset.Ico 1 k,
      ∫ r in (t : ℝ)..((t + 1 : ℕ) : ℝ), ψ r ≤ ψ (t : ℝ) := fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp ht).1
    have hle : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t
    calc
      ∫ r in (t : ℝ)..((t + 1 : ℕ) : ℝ), ψ r ≤
          ∫ _ in (t : ℝ)..((t + 1 : ℕ) : ℝ), ψ (t : ℝ) :=
        intervalIntegral.integral_mono_on hle (hint_sub _ _ ht1 hle) intervalIntegrable_const
          fun r hr ↦ hψ_anti ht1 (ht1.trans hr.1) hr.1
      _ = ψ (t : ℝ) := by simp
  have hunit_ge : ∀ t ∈ Finset.Ico 1 k,
      ψ ((t + 1 : ℕ) : ℝ) ≤ ∫ r in (t : ℝ)..((t + 1 : ℕ) : ℝ), ψ r := fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp ht).1
    have hle : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t
    calc
      ψ ((t + 1 : ℕ) : ℝ) = ∫ _ in (t : ℝ)..((t + 1 : ℕ) : ℝ), ψ ((t + 1 : ℕ) : ℝ) := by simp
      _ ≤ ∫ r in (t : ℝ)..((t + 1 : ℕ) : ℝ), ψ r :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint_sub _ _ ht1 hle)
          fun r hr ↦ hψ_anti (ht1.trans hr.1) (ht1.trans hle) hr.2
  have htail_nn : 0 ≤ ∫ r in (k : ℝ)..T, ψ r :=
    intervalIntegral.integral_nonneg hk_lt_T.le fun r hr ↦
      hψ_nonneg r ((by exact_mod_cast hk1 : (1 : ℝ) ≤ k).trans hr.1)
  have htail_le : ∫ r in (k : ℝ)..T, ψ r ≤ ψ (k : ℝ) := by
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    calc
      ∫ r in (k : ℝ)..T, ψ r ≤ ∫ _ in (k : ℝ)..T, ψ (k : ℝ) :=
        intervalIntegral.integral_mono_on hk_lt_T.le (hint_sub _ _ hk1' hk_lt_T.le)
          intervalIntegrable_const fun r hr ↦ hψ_anti hk1' (hk1'.trans hr.1) hr.1
      _ = (T - (k : ℝ)) * ψ (k : ℝ) := by simp
      _ ≤ 1 * ψ (k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (hψ_nonneg k hk1')
      _ = ψ (k : ℝ) := one_mul _
  have hsum_top : partialSumPsi ψ T = (∑ t ∈ Finset.Ico 1 k, ψ (t : ℝ)) + ψ (k : ℝ) := by
    rw [partialSumPsi_def, ← hk_add, Finset.sum_Ico_succ_top hk1]
  have hsum_bot : (∑ t ∈ Finset.Ico 1 k, ψ ((t + 1 : ℕ) : ℝ)) + ψ 1 = partialSumPsi ψ T := by
    rw [partialSumPsi_def, ← hk_add, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1),
      add_comm, Nat.cast_one]
    congr 1
    rw [Finset.sum_Ico_add' (f := fun t : ℕ ↦ ψ (t : ℝ)) 1 k 1]
  have hupper : ∫ r in (1 : ℝ)..T, ψ r ≤ partialSumPsi ψ T := by
    rw [hsplit, hsum_int, hsum_top]
    exact add_le_add (Finset.sum_le_sum hunit_le) htail_le
  have hlower : partialSumPsi ψ T - ψ 1 ≤ ∫ r in (1 : ℝ)..T, ψ r := by
    rw [hsplit, hsum_int]
    linarith [Finset.sum_le_sum hunit_ge]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If `∑_{t ≥ 1} ψ(t)` diverges for nonnegative `ψ`, then `partialSumPsi ψ T → ∞` as `T → ∞`. -/
theorem tendsto_partialSumPsi_atTop {ψ : ℝ → ℝ}
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ))) :
    Tendsto (partialSumPsi ψ) atTop atTop := by
  have hnn : ∀ t : ℕ, 0 ≤ ψ ((t + 1 : ℕ) : ℝ) := fun t ↦
    hψ_nonneg ((t + 1 : ℕ) : ℝ) (Set.mem_Ici.mpr (by exact_mod_cast Nat.succ_pos t))
  have hnat : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, ψ ((t + 1 : ℕ) : ℝ)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hψ_div
  have hceil : Tendsto (fun T : ℝ ↦ ⌈T⌉₊ - 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨((M + 1 : ℕ) : ℝ) + 1, fun T hT ↦ ?_⟩
    have hlt : M + 1 < ⌈T⌉₊ := Nat.lt_ceil.mpr (by linarith)
    omega
  refine (hnat.comp hceil).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  have h1 : 1 ≤ ⌈T⌉₊ := by
    have : 0 < ⌈T⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
    omega
  rw [Function.comp_apply, partialSumPsi_def, show ⌈T⌉₊ = 1 + (⌈T⌉₊ - 1) by omega,
    Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [add_comm]

/-- If `∑_{t ≥ 1} ψ(t)` diverges, then the Lebesgue volume of `targetSetVec` tends to `∞`
as `T → ∞`. -/
theorem tendsto_volume_targetSetVec_atTop {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ)))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) :
    Tendsto (fun T ↦ (volume (targetSetVec ψ ν₁ ν₂ T)).toReal) atTop atTop := by
  have hc : 0 < unitBallVolume ν₁ * unitBallVolume ν₂ :=
    mul_pos (unitBallVolume_pos ν₁ hν₁) (unitBallVolume_pos ν₂ hν₂)
  have hlow : Tendsto
      (fun T ↦ (unitBallVolume ν₁ * unitBallVolume ν₂) * (partialSumPsi ψ T - ψ 1))
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc
      ((tendsto_partialSumPsi_atTop hψ_nonneg hψ_div).atTop_add tendsto_const_nhds)
  refine Filter.tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  rw [volume_targetSetVec_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hT]
  have habs := abs_le.mp (abs_integral_sub_partialSumPsi_le hψ_cont hψ_anti hψ_nonneg hT)
  exact mul_le_mul_of_nonneg_left (by linarith) hc.le

end Papers.arxiv_2011_06360
