module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.LocalField.TateIntegral

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Basic p-adic Character, Functionals, and Univariate Integrals

Univariate core definitions and basic results for `arXiv:2012.08211v1` (Sections 1, 2, and 6):
`padicAddChar`, `padicIntSet`, `padicBall`, Haar measure/integral identities on
`TauCeti.localAddHaar ℚ_[p]`, `completeExpSum`, `univarH`, `univarJ`, `univarHInf`, `univarJInf`,
`univarOscInt`, and `univarOscIntFull`, proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2012_08211

open MeasureTheory Polynomial Set ValuativeRel
open scoped NNReal ENNReal Pointwise

section PadicAdditiveChar
private lemma neZero_p_pow (p : ℕ) [Fact p.Prime] (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
private lemma p_ne {p : ℕ} [Fact p.Prime] : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
private lemma one_lt_p {p : ℕ} [Fact p.Prime] : (1 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma norm_pow_mul_le {p : ℕ} [Fact p.Prime] (k : ℕ) (z : ℚ_[p])
    (hk : (-z.valuation).toNat ≤ k) : ‖(p : ℚ_[p]) ^ k * z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hz, inv_pow,
      ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (zero_lt_one.trans (one_lt_p (p := p))).ne']
    exact zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega)
private lemma level_compat {p : ℕ} [Fact p.Prime] {z : ℚ_[p]} {k m : ℕ} (hkm : k ≤ m)
    (hk : ‖(p : ℚ_[p]) ^ k * z‖ ≤ 1) (hm : ‖(p : ℚ_[p]) ^ m * z‖ ≤ 1) :
    let _ := neZero_p_pow p k; let _ := neZero_p_pow p m
    ZMod.stdAddChar (PadicInt.toZModPow m (Padic.lift ((p : ℚ_[p]) ^ m * z) hm)) =
      ZMod.stdAddChar (PadicInt.toZModPow k (Padic.lift ((p : ℚ_[p]) ^ k * z) hk)) := by
  have := neZero_p_pow p k; have := neZero_p_pow p m; have := neZero_p_pow p (m - k)
  let w : ℤ_[p] := Padic.lift ((p : ℚ_[p]) ^ k * z) hk
  obtain ⟨y, hy⟩ := PadicInt.dvd_sub_appr w k
  have hwm : Padic.lift ((p : ℚ_[p]) ^ m * z) hm =
      ((p ^ (m - k) * w.appr k : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ m * y := by
    have h1 : Padic.lift ((p : ℚ_[p]) ^ m * z) hm = (p : ℤ_[p]) ^ (m - k) * w :=
      PadicInt.ext (by rw [PadicInt.coe_lift, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_natCast, PadicInt.coe_lift, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkm])
    have h2 : w = (w.appr k : ℤ_[p]) + (p : ℤ_[p]) ^ k * y := by linear_combination hy
    conv_lhs => rw [h1, h2]
    rw [mul_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkm]; push_cast; rfl
  have hstd : ∀ {N : ℕ} [NeZero N], N = p ^ k * p ^ (m - k) →
      ZMod.stdAddChar ((((p ^ (m - k) : ℕ) * (w.appr k : ℤ) : ℤ) : ZMod N)) =
        ZMod.stdAddChar ((w.appr k : ℤ) : ZMod (p ^ k)) := by
    rintro N _ rfl; exact ZMod.stdAddChar_intCast_natCast_mul (w.appr k : ℤ)
  rw [hwm, map_add, (PadicInt.toZModPow_eq_zero_iff_dvd m _).mpr ⟨y, rfl⟩, add_zero, map_natCast,
    PadicInt.toZModPow_eq_natCast_appr]
  simpa [Int.cast_natCast] using hstd (by rw [← pow_add, Nat.add_sub_of_le hkm])
private lemma to_level {p : ℕ} [Fact p.Prime] {z : ℚ_[p]} {m : ℕ}
    (hm : ‖(p : ℚ_[p]) ^ m * z‖ ≤ 1) :
    let k := (-z.valuation).toNat; let _ := neZero_p_pow p k; let _ := neZero_p_pow p m
    ZMod.stdAddChar (PadicInt.toZModPow k
      (Padic.lift ((p : ℚ_[p]) ^ k * z) (norm_pow_mul_le k z le_rfl))) =
      ZMod.stdAddChar (PadicInt.toZModPow m (Padic.lift ((p : ℚ_[p]) ^ m * z) hm)) := by
  have := neZero_p_pow p m; let k := (-z.valuation).toNat
  have hl := norm_pow_mul_le (max k m) z (le_max_left k m)
  exact (level_compat (le_max_left k m) (norm_pow_mul_le k z le_rfl) hl).symm.trans
    (level_compat (le_max_right k m) hm hl)
/-- Canonical additive character `e : ℚ_[p] → ℂ`, trivial on `ℤ_[p]`. -/
def padicAddChar (p : ℕ) [Fact p.Prime] : AddChar ℚ_[p] ℂ where
  toFun z := let k := (-z.valuation).toNat; let _ := neZero_p_pow p k
    ZMod.stdAddChar (PadicInt.toZModPow k
      (Padic.lift ((p : ℚ_[p]) ^ k * z) (norm_pow_mul_le k z le_rfl)))
  map_zero_eq_one' := by
    have := neZero_p_pow p 0; have h0 : ‖(p : ℚ_[p]) ^ 0 * (0 : ℚ_[p])‖ ≤ 1 := by simp
    rw [to_level h0, show Padic.lift _ h0 = 0 from PadicInt.ext (by simp), map_zero,
      AddChar.map_zero_eq_one]
  map_add_eq_mul' z w := by
    let m := max (-z.valuation).toNat (-w.valuation).toNat; have := neZero_p_pow p m
    have hz := norm_pow_mul_le m z (le_max_left _ _)
    have hw := norm_pow_mul_le m w (le_max_right _ _)
    have hzw : ‖(p : ℚ_[p]) ^ m * (z + w)‖ ≤ 1 :=
      mul_add _ z w ▸ (Padic.nonarchimedean _ _).trans (max_le hz hw)
    rw [to_level hzw, to_level hz, to_level hw,
      show Padic.lift _ hzw = Padic.lift _ hz + Padic.lift _ hw from PadicInt.ext (by
        rw [PadicInt.coe_lift, PadicInt.coe_add, PadicInt.coe_lift, PadicInt.coe_lift, mul_add]),
      map_add, AddChar.map_add_eq_mul]
variable {p : ℕ} [Fact p.Prime]
theorem padicAddChar_eq_toZModPow {z : ℚ_[p]} {m : ℕ} (hm : ‖(p : ℚ_[p]) ^ m * z‖ ≤ 1)
    [NeZero (p ^ m)] : padicAddChar p z =
      ZMod.stdAddChar (PadicInt.toZModPow m (Padic.lift ((p : ℚ_[p]) ^ m * z) hm)) := by
  simpa [padicAddChar] using to_level hm
@[simp, grind =] theorem padicAddChar_of_norm_le_one {z : ℚ_[p]} (hz : ‖z‖ ≤ 1) :
    padicAddChar p z = 1 := by
  have := neZero_p_pow p 0
  rw [padicAddChar_eq_toZModPow (m := 0) (by simpa using hz),
    (PadicInt.toZModPow_eq_zero_iff_dvd 0 _).mpr (by simp), AddChar.map_zero_eq_one]
@[simp, grind =] theorem padicAddChar_padicInt (z : ℤ_[p]) : padicAddChar p (z : ℚ_[p]) = 1 :=
  padicAddChar_of_norm_le_one z.2
theorem padicAddChar_p_zpow_neg_mul_int_eq_stdAddChar (m : ℕ) (x : ℤ) [NeZero (p ^ m)] :
    padicAddChar p ((p : ℚ_[p]) ^ (-(m : ℤ)) * (x : ℚ_[p])) =
      ZMod.stdAddChar (x : ZMod (p ^ m)) := by
  have hq : (p : ℚ_[p]) ^ m * ((p : ℚ_[p]) ^ (-(m : ℤ)) * (x : ℚ_[p])) = (x : ℚ_[p]) := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ p_ne, add_neg_cancel, zpow_zero, one_mul]
  rw [padicAddChar_eq_toZModPow (m := m) (hq.symm ▸ Padic.norm_int_le_one x),
    show Padic.lift _ _ = (x : ℤ_[p]) from
      PadicInt.ext (by rw [PadicInt.coe_lift, hq, PadicInt.coe_intCast]), map_intCast]
theorem padicAddChar_p_zpow_neg_mul_int (m : ℕ) (x : ℤ) :
    padicAddChar p ((p : ℚ_[p]) ^ (-(m : ℤ)) * (x : ℚ_[p])) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (p : ℂ) ^ m) := by
  have := neZero_p_pow p m
  rw [padicAddChar_p_zpow_neg_mul_int_eq_stdAddChar, ZMod.stdAddChar_coe]; push_cast; rfl
theorem padicAddChar_p_inv_mul_int (x : ℤ) :
    padicAddChar p ((p : ℚ_[p])⁻¹ * (x : ℚ_[p])) = ZMod.stdAddChar (x : ZMod p) := by
  simpa [ZMod.stdAddChar_coe] using padicAddChar_p_zpow_neg_mul_int (p := p) 1 x
@[simp, grind =] theorem norm_padicAddChar (z : ℚ_[p]) : ‖padicAddChar p z‖ = 1 := by
  let k := (-z.valuation).toNat; have := neZero_p_pow p k
  rw [padicAddChar_eq_toZModPow (norm_pow_mul_le k z le_rfl), ZMod.stdAddChar_apply]
  exact Circle.norm_coe _
theorem padicAddChar_eq_of_norm_sub_le_one {z w : ℚ_[p]} (h : ‖z - w‖ ≤ 1) :
    padicAddChar p z = padicAddChar p w := by
  simpa [padicAddChar_of_norm_le_one h] using AddChar.map_add_eq_mul (padicAddChar p) (z - w) w
theorem continuous_padicAddChar : Continuous (padicAddChar p) := by
  rw [continuous_iff_continuousAt]; intro z
  refine (continuousAt_const (y := padicAddChar p z)).congr ?_
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
  exact (padicAddChar_eq_of_norm_sub_le_one (le_of_lt (by simpa [dist_eq_norm] using hw))).symm
theorem padicAddChar_p_inv_ne_one : padicAddChar p ((p : ℚ_[p])⁻¹) ≠ 1 := by
  rw [show padicAddChar p ((p : ℚ_[p])⁻¹) = ZMod.stdAddChar (1 : ZMod p) by
    simpa using padicAddChar_p_inv_mul_int (p := p) 1,
    ← (ZMod.stdAddChar (N := p)).map_zero_eq_one, ZMod.injective_stdAddChar.ne_iff]
  exact one_ne_zero
end PadicAdditiveChar

section PadicMeasure
/-- The unit ball `ℤ_p = {z ∈ ℚ_p | ‖z‖ ≤ 1}` in `ℚ_[p]`. -/
def padicIntSet (p : ℕ) [Fact p.Prime] : Set ℚ_[p] := {z : ℚ_[p] | ‖z‖ ≤ 1}
/-- Closed `p`-adic ball `B_r(z₀) = {z ∈ ℚ_p | ‖z - z₀‖ ≤ r}`. -/
def padicBall (p : ℕ) [Fact p.Prime] (z₀ : ℚ_[p]) (r : ℝ) : Set ℚ_[p] := {z | ‖z - z₀‖ ≤ r}
variable {p : ℕ} [Fact p.Prime]
theorem padicIntSet_def : padicIntSet p = {z : ℚ_[p] | ‖z‖ ≤ 1} := by rfl
@[simp, grind =] theorem mem_padicIntSet_iff {z : ℚ_[p]} : z ∈ padicIntSet p ↔ ‖z‖ ≤ 1 := by rfl
theorem padicIntSet_eq_integerRing : padicIntSet p = (𝒪[ℚ_[p]] : Set ℚ_[p]) := by
  ext z; rw [Padic.integerRing_eq_subring]; rfl
theorem isCompact_padicIntSet : IsCompact (padicIntSet p) :=
  padicIntSet_eq_integerRing (p := p) ▸ IsNonarchimedeanLocalField.isCompact_closedBall ℚ_[p] 1
theorem isOpen_padicIntSet : IsOpen (padicIntSet p) :=
  padicIntSet_eq_integerRing (p := p) ▸ Valuation.isOpen_integer
theorem padicBall_def (z₀ : ℚ_[p]) (r : ℝ) : padicBall p z₀ r = {z | ‖z - z₀‖ ≤ r} := by rfl
@[simp, grind =] theorem mem_padicBall_iff {z₀ z : ℚ_[p]} {r : ℝ} :
    z ∈ padicBall p z₀ r ↔ ‖z - z₀‖ ≤ r := by rfl
private lemma ball_eq_closed (z₀ : ℚ_[p]) (r : ℝ) : padicBall p z₀ r = Metric.closedBall z₀ r :=
  Set.ext fun _ ↦ by simp [dist_eq_norm]
private lemma ultra_padic : IsUltrametricDist ℚ_[p] :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm Padic.nonarchimedean
theorem isOpen_padicBall (z₀ : ℚ_[p]) {r : ℝ} (hr : 0 < r) : IsOpen (padicBall p z₀ r) := by
  have := ultra_padic (p := p)
  exact ball_eq_closed z₀ r ▸ IsUltrametricDist.isOpen_closedBall z₀ hr.ne'
theorem isClosed_padicBall (z₀ : ℚ_[p]) (r : ℝ) : IsClosed (padicBall p z₀ r) :=
  ball_eq_closed z₀ r ▸ Metric.isClosed_closedBall
theorem padicBall_eq_of_mem {z₀ z₁ : ℚ_[p]} {r : ℝ} (h : z₁ ∈ padicBall p z₀ r) :
    padicBall p z₀ r = padicBall p z₁ r := by
  have := ultra_padic (p := p); rw [ball_eq_closed, ball_eq_closed]
  exact IsUltrametricDist.closedBall_eq_of_mem (by simpa [ball_eq_closed] using h)
private lemma norm_p_zpow (m : ℤ) : ‖(p : ℚ_[p]) ^ m‖ = (p : ℝ) ^ (-m) := by
  rw [norm_zpow, Padic.norm_p, inv_zpow, zpow_neg]
private lemma nnnorm_p_zpow (m : ℤ) : (‖(p : ℚ_[p]) ^ m‖₊ : ℝ≥0∞) = (p : ℝ≥0∞) ^ (-m) := by
  rw [show ‖(p : ℚ_[p]) ^ m‖₊ = (p : ℝ≥0) ^ (-m) from
    NNReal.eq (by rw [coe_nnNorm, norm_p_zpow, NNReal.coe_zpow, NNReal.coe_natCast]),
    ENNReal.coe_zpow (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), ENNReal.coe_natCast]
private lemma toReal_p_zpow (m : ℤ) : ((p : ℝ≥0∞) ^ m).toReal = (p : ℝ) ^ m := by
  rw [← ENNReal.coe_natCast p,
    ← ENNReal.coe_zpow (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
    ENNReal.coe_toReal, NNReal.coe_zpow, NNReal.coe_natCast]
private lemma ball_zpow_image (z₀ : ℚ_[p]) (m : ℤ) : padicBall p z₀ ((p : ℝ) ^ (-m)) =
    (fun u : ℚ_[p] ↦ z₀ + (p : ℚ_[p]) ^ m * u) '' padicIntSet p := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-m) := zpow_pos (zero_lt_one.trans one_lt_p) _
  ext z; refine ⟨fun hz ↦ ⟨((p : ℚ_[p]) ^ m)⁻¹ * (z - z₀), ?_, ?_⟩, fun ⟨u, hu, h⟩ ↦ ?_⟩
  · rw [mem_padicIntSet_iff, norm_mul, norm_inv, norm_p_zpow]
    exact (inv_mul_le_iff₀ hpos).mpr (by simpa using hz)
  · dsimp only; rw [mul_inv_cancel_left₀ (zpow_ne_zero m p_ne), add_sub_cancel]
  · rw [← h, mem_padicBall_iff, add_sub_cancel_left, norm_mul, norm_p_zpow]
    exact mul_le_of_le_one_right hpos.le hu
private lemma exists_ball_zpow (z₀ : ℚ_[p]) {r : ℝ} (hr : 0 < r) :
    ∃ k : ℤ, (p : ℝ) ^ k ≤ r ∧ r < (p : ℝ) ^ (k + 1) ∧
      padicBall p z₀ r = padicBall p z₀ ((p : ℝ) ^ k) := by
  have hgt : (1 : ℝ) < p := one_lt_p; have hlp := Real.log_pos hgt
  let k : ℤ := ⌊Real.log r / Real.log (p : ℝ)⌋
  have hpow : ∀ n : ℤ, (p : ℝ) ^ n = Real.exp (n * Real.log (p : ℝ)) := fun n ↦ by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (zero_lt_one.trans hgt), mul_comm]
  have hle : (p : ℝ) ^ k ≤ r := hpow k ▸ Real.exp_log hr ▸
    Real.exp_le_exp.mpr ((le_div_iff₀ hlp).mp (Int.floor_le _))
  have hlt : r < (p : ℝ) ^ (k + 1) := hpow (k + 1) ▸ Real.exp_log hr ▸ Real.exp_lt_exp.mpr
    (by simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hlp).mp (Int.lt_floor_add_one _))
  refine ⟨k, hle, hlt, Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ hz.trans hle⟩⟩
  by_cases h0 : z - z₀ = 0
  · simp [h0, (zpow_pos (zero_lt_one.trans hgt) k).le]
  · simp only [mem_padicBall_iff, Padic.norm_eq_zpow_neg_valuation h0] at hz ⊢
    exact (zpow_le_zpow_iff_right₀ hgt).mpr
      (by have := (zpow_lt_zpow_iff_right₀ hgt).mp (hz.trans_lt hlt); omega)
private lemma ball_inter_int {z₀ : ℚ_[p]} (hz₀ : z₀ ∈ padicIntSet p) (r : ℝ) :
    padicBall p z₀ r ∩ padicIntSet p = padicBall p z₀ (min 1 r) := by
  have h0 : padicIntSet p = padicBall p 0 1 := Set.ext fun _ ↦ by simp
  rw [h0.trans (padicBall_eq_of_mem (by simpa [h0] using hz₀))]
  ext z; simp [le_min_iff, and_comm]
private lemma rpow_neg_half_eq_re (w : ℚ_[p]) : ‖w‖ ^ (-(1 / 2 : ℝ)) =
    RCLike.re (((TauCeti.normalizedAbsoluteValue ℚ_[p] w : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1)) := by
  have hnorm : (TauCeti.normalizedAbsoluteValue ℚ_[p] w : ℝ) = ‖w‖ := by
    change (((TauCeti.normalizedAbsoluteValue ℚ_[p] w : ℚ≥0) : ℝ≥0) : ℝ) = ‖w‖
    rw [Padic.normalizedAbsoluteValue_eq_nnnorm p, coe_nnNorm]
  rw [hnorm, show ((1 / 2 : ℂ) - 1) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (norm_nonneg w), RCLike.re_to_complex, Complex.ofReal_re]
theorem padicIntSet_eq_biUnion_padicBall (m : ℕ) : padicIntSet p =
    ⋃ x ∈ Finset.range (p ^ m), padicBall p (x : ℚ_[p]) ((p : ℝ) ^ (-(m : ℤ))) := by
  ext z; simp only [mem_iUnion, Finset.mem_range, mem_padicIntSet_iff, mem_padicBall_iff]
  refine ⟨fun hz ↦ let w := Padic.lift z hz; ⟨w.appr m, PadicInt.appr_lt w m, by
      simpa [w, PadicInt.norm_def] using PadicInt.norm_sub_appr_le w m⟩, fun ⟨x, _, hzx⟩ ↦ ?_⟩
  rw [← sub_add_cancel z (x : ℚ_[p])]
  exact (Padic.nonarchimedean (z - (x : ℚ_[p])) _).trans (max_le
    (hzx.trans (zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega)))
    (Int.cast_natCast (R := ℚ_[p]) x ▸ Padic.norm_int_le_one (p := p) (x : ℤ)))
theorem pairwiseDisjoint_padicBall_range (m : ℕ) :
    Set.PairwiseDisjoint (Finset.range (p ^ m) : Set ℕ)
      fun x ↦ padicBall p (x : ℚ_[p]) ((p : ℝ) ^ (-(m : ℤ))) := by
  intro x hx y hy hxy; change Disjoint _ _; rw [Set.disjoint_left]; intro z hzx hzy
  have h1 : ‖(x : ℚ_[p]) - (y : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    rw [show (x : ℚ_[p]) - (y : ℚ_[p]) = (z - (y : ℚ_[p])) + (-(z - (x : ℚ_[p]))) by ring]
    exact (Padic.nonarchimedean _ _).trans (max_le hzy (by rwa [norm_neg]))
  have happr := (PadicInt.appr_eq_iff_norm_sub_le (x : ℤ_[p]) (Finset.mem_range.mp hy)).mpr
    (by simpa [PadicInt.norm_def] using h1)
  rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)] at happr; exact hxy happr

section HaarMeasure
variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
theorem measurableSet_padicIntSet : MeasurableSet (padicIntSet p) :=
  isOpen_padicIntSet.measurableSet
theorem measurableSet_padicBall (z₀ : ℚ_[p]) (r : ℝ) : MeasurableSet (padicBall p z₀ r) :=
  (isClosed_padicBall z₀ r).measurableSet
theorem localAddHaar_padicIntSet : TauCeti.localAddHaar ℚ_[p] (padicIntSet p) = 1 :=
  padicIntSet_eq_integerRing (p := p) ▸ TauCeti.localAddHaar_integer ℚ_[p]
theorem localAddHaar_real_padicIntSet :
    (TauCeti.localAddHaar ℚ_[p]).real (padicIntSet p) = 1 := by
  simp [Measure.real, localAddHaar_padicIntSet]
theorem localAddHaar_padicBall_zpow (z₀ : ℚ_[p]) (m : ℤ) :
    TauCeti.localAddHaar ℚ_[p] (padicBall p z₀ ((p : ℝ) ^ (-m))) = (p : ℝ≥0∞) ^ (-m) := by
  rw [show padicBall p z₀ ((p : ℝ) ^ (-m)) = z₀ +ᵥ ((p : ℚ_[p]) ^ m • padicIntSet p) by
      rw [ball_zpow_image]; ext z; simp [mem_vadd_set, mem_smul_set, smul_eq_mul],
    measure_vadd, TauCeti.addHaar_smul_of_isNonarchimedeanLocalField (TauCeti.localAddHaar ℚ_[p]),
    localAddHaar_padicIntSet, mul_one, ← ENNReal.coe_nnratCast,
    Padic.normalizedAbsoluteValue_eq_nnnorm p, nnnorm_p_zpow]
theorem localAddHaar_real_padicBall_zpow (z₀ : ℚ_[p]) (m : ℤ) :
    (TauCeti.localAddHaar ℚ_[p]).real (padicBall p z₀ ((p : ℝ) ^ (-m))) = (p : ℝ) ^ (-m) := by
  rw [Measure.real, localAddHaar_padicBall_zpow, toReal_p_zpow]
theorem localAddHaar_real_padicBall_le (z₀ : ℚ_[p]) {r : ℝ} (hr : 0 < r) :
    (TauCeti.localAddHaar ℚ_[p]).real (padicBall p z₀ r) ≤ r := by
  obtain ⟨k, hle, _, hball⟩ := exists_ball_zpow (p := p) z₀ hr
  have := localAddHaar_real_padicBall_zpow (p := p) z₀ (-k); simp only [neg_neg] at this
  exact (hball ▸ this).trans_le hle
theorem localAddHaar_real_padicBall_gt (z₀ : ℚ_[p]) {r : ℝ} (hr : 0 < r) :
    (p : ℝ)⁻¹ * r < (TauCeti.localAddHaar ℚ_[p]).real (padicBall p z₀ r) := by
  obtain ⟨k, _, hlt, hball⟩ := exists_ball_zpow (p := p) z₀ hr
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans one_lt_p
  have := localAddHaar_real_padicBall_zpow (p := p) z₀ (-k); simp only [neg_neg] at this
  rw [hball, this, inv_mul_lt_iff₀ hp0]; simpa [zpow_add_one₀ hp0.ne', mul_comm] using hlt
theorem localAddHaar_real_padicBall_inter_padicIntSet_gt
    {z₀ : ℚ_[p]} (hz₀ : z₀ ∈ padicIntSet p) {r : ℝ} (hr : 0 < r) :
    (p : ℝ)⁻¹ * min 1 r <
      (TauCeti.localAddHaar ℚ_[p]).real (padicBall p z₀ r ∩ padicIntSet p) :=
  ball_inter_int hz₀ r ▸ localAddHaar_real_padicBall_gt z₀ (lt_min one_pos hr)
theorem localAddHaar_real_padicBall_inter_padicIntSet_zpow
    {z₀ : ℚ_[p]} (hz₀ : z₀ ∈ padicIntSet p) (m : ℤ) :
    (TauCeti.localAddHaar ℚ_[p]).real (padicBall p z₀ ((p : ℝ) ^ (-m)) ∩ padicIntSet p) =
      min 1 ((p : ℝ) ^ (-m)) := by
  rw [ball_inter_int hz₀]
  by_cases hm : 0 ≤ m
  · rw [min_eq_right (zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega)),
      localAddHaar_real_padicBall_zpow]
  · rw [min_eq_left (one_le_zpow₀ (one_lt_p (p := p)).le (by omega)),
      show (1 : ℝ) = (p : ℝ) ^ (-(0 : ℤ)) by simp, localAddHaar_real_padicBall_zpow,
      neg_zero, zpow_zero]
theorem setIntegral_padicIntSet_eq_sum_padicBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) {F : ℚ_[p] → E}
    (hF : IntegrableOn F (padicIntSet p) (TauCeti.localAddHaar ℚ_[p])) :
    ∫ z in padicIntSet p, F z ∂(TauCeti.localAddHaar ℚ_[p]) =
      ∑ x ∈ Finset.range (p ^ m),
        ∫ z in padicBall p (x : ℚ_[p]) ((p : ℝ) ^ (-(m : ℤ))),
          F z ∂(TauCeti.localAddHaar ℚ_[p]) := by
  conv_lhs => rw [padicIntSet_eq_biUnion_padicBall m]
  exact MeasureTheory.integral_biUnion_finset (Finset.range (p ^ m))
    (fun _ _ ↦ measurableSet_padicBall _ _) (pairwiseDisjoint_padicBall_range m) fun _ hx ↦
    hF.mono_set (padicIntSet_eq_biUnion_padicBall (p := p) m ▸ Set.subset_biUnion_of_mem
      (u := fun y : ℕ ↦ padicBall p (y : ℚ_[p]) ((p : ℝ) ^ (-(m : ℤ)))) hx)
/-- Affine change of variables on a `p`-adic ball of radius `p ^ (-m)` (`m : ℤ`). -/
theorem setIntegral_padicBall_zpow_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : ℚ_[p]) (m : ℤ) (F : ℚ_[p] → E) :
    ∫ z in padicBall p z₀ ((p : ℝ) ^ (-m)), F z ∂(TauCeti.localAddHaar ℚ_[p]) =
      ((p : ℝ) ^ (-m)) •
        ∫ u in padicIntSet p, F (z₀ + (p : ℚ_[p]) ^ m * u) ∂(TauCeti.localAddHaar ℚ_[p]) := by
  let c : ℚ_[p] := (p : ℚ_[p]) ^ m; have hc : c ≠ 0 := zpow_ne_zero m p_ne
  let φ : ℚ_[p] ≃ₜ ℚ_[p] := (Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addLeft z₀)
  have hmap : TauCeti.localAddHaar ℚ_[p] =
      ((p : ℝ≥0∞) ^ (-m)) • Measure.map φ.toMeasurableEquiv (TauCeti.localAddHaar ℚ_[p]) := by
    ext s hs; rw [smul_apply, smul_eq_mul, Measure.map_apply φ.toMeasurableEquiv.measurable hs]
    have hpre : φ.toMeasurableEquiv ⁻¹' s = c⁻¹ • ((-z₀) +ᵥ s) := by
      ext u; simp only [mem_preimage, mem_smul_set, mem_vadd_set, smul_eq_mul, vadd_eq_add]
      exact ⟨fun hu ↦ ⟨-z₀ + φ u, ⟨_, hu, rfl⟩, by simp [φ, inv_mul_cancel_left₀ hc]⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ by simpa [← h, φ, mul_inv_cancel_left₀ hc] using hy⟩
    rw [hpre, TauCeti.addHaar_smul_of_isNonarchimedeanLocalField (TauCeti.localAddHaar ℚ_[p]),
      measure_vadd, ← ENNReal.coe_nnratCast, Padic.normalizedAbsoluteValue_eq_nnnorm p,
      show c⁻¹ = (p : ℚ_[p]) ^ (-m) from (zpow_neg _ m).symm, nnnorm_p_zpow, neg_neg,
      ← mul_assoc, ← ENNReal.zpow_add (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        (ENNReal.natCast_ne_top p), neg_add_cancel, zpow_zero, one_mul]
  rw [← integral_indicator (measurableSet_padicBall z₀ _)]; conv_lhs => rw [hmap]
  rw [integral_smul_measure, toReal_p_zpow, φ.toMeasurableEquiv.measurableEmbedding.integral_map]
  congr 1; rw [← integral_indicator measurableSet_padicIntSet]; congr 1; ext u
  have hmem : φ.toMeasurableEquiv u ∈ padicBall p z₀ ((p : ℝ) ^ (-m)) ↔ u ∈ padicIntSet p := by
    rw [ball_zpow_image, mem_image]
    exact ⟨fun ⟨_, hv, h⟩ ↦ φ.injective h ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  by_cases hu : u ∈ padicIntSet p
  · rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu]; rfl
  · rw [indicator_of_notMem (mt hmem.mp hu), indicator_of_notMem hu]
theorem setIntegral_padicBall_zpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : ℚ_[p]) (m : ℕ) (F : ℚ_[p] → E) :
    ∫ z in padicBall p z₀ ((p : ℝ) ^ (-(m : ℤ))), F z ∂(TauCeti.localAddHaar ℚ_[p]) =
      ((p : ℝ) ^ (-(m : ℤ))) •
        ∫ u in padicIntSet p, F (z₀ + (p : ℚ_[p]) ^ m * u) ∂(TauCeti.localAddHaar ℚ_[p]) := by
  simpa [zpow_natCast] using setIntegral_padicBall_zpow_int (p := p) z₀ (m : ℤ) F
/-- Character orthogonality on `ℤ_p`: `∫_{ℤ_p} e(a z) dz = 1` if `‖a‖ ≤ 1`, else `0`. -/
theorem integral_padicAddChar_mul_padicIntSet (a : ℚ_[p]) :
    ∫ z in padicIntSet p, padicAddChar p (a * z) ∂(TauCeti.localAddHaar ℚ_[p]) =
      if ‖a‖ ≤ 1 then 1 else 0 := by
  split_ifs with ha
  · rw [setIntegral_congr_fun measurableSet_padicIntSet fun z hz ↦ padicAddChar_of_norm_le_one (by
        rw [norm_mul]; exact (mul_le_mul ha hz (norm_nonneg z) zero_le_one).trans_eq (one_mul 1)),
      setIntegral_const, localAddHaar_real_padicIntSet, one_smul]
  · have ha_gt : 1 < ‖a‖ := not_le.mp ha
    have ha0 : a ≠ 0 := fun h ↦ by rw [h, norm_zero] at ha_gt; linarith
    have hgt : (1 : ℝ) < p := one_lt_p; let t : ℚ_[p] := (p : ℚ_[p])⁻¹ * a⁻¹
    have ht : t ∈ padicIntSet p := by
      have hval : a.valuation ≤ -1 := by
        rw [Padic.norm_eq_zpow_neg_valuation ha0, ← zpow_zero (p : ℝ)] at ha_gt
        have := (zpow_lt_zpow_iff_right₀ hgt).mp ha_gt; omega
      rw [mem_padicIntSet_iff, norm_mul, norm_inv, norm_inv, Padic.norm_p, inv_inv,
        Padic.norm_eq_zpow_neg_valuation ha0, ← zpow_neg, neg_neg,
        ← zpow_one_add₀ (zero_lt_one.trans hgt).ne']
      exact zpow_le_one_of_nonpos₀ hgt.le (by omega)
    have hshift : ∫ z in padicIntSet p, padicAddChar p (a * z) ∂(TauCeti.localAddHaar ℚ_[p]) =
        padicAddChar p ((p : ℚ_[p])⁻¹) *
          ∫ u in padicIntSet p, padicAddChar p (a * u) ∂(TauCeti.localAddHaar ℚ_[p]) := by
      have h0 : padicIntSet p = padicBall p 0 1 := Set.ext fun _ ↦ by simp
      conv_lhs => rw [show padicIntSet p = padicBall p t ((p : ℝ) ^ (-(0 : ℤ))) by
        rw [neg_zero, zpow_zero, h0]; exact padicBall_eq_of_mem (by simpa [h0] using ht)]
      rw [setIntegral_padicBall_zpow_int t 0, neg_zero, zpow_zero, one_smul]
      have hat : a * t = (p : ℚ_[p])⁻¹ := by rw [mul_left_comm, mul_inv_cancel₀ ha0, mul_one]
      simp only [zpow_zero, one_mul, mul_add, hat, AddChar.map_add_eq_mul]
      exact integral_const_mul _ _
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, ← hshift, sub_self] :
      (padicAddChar p ((p : ℚ_[p])⁻¹) - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr padicAddChar_p_inv_ne_one)
private lemma restrict_int_sdiff_zero :
    (TauCeti.localAddHaar ℚ_[p]).restrict ((𝒪[ℚ_[p]] : Set ℚ_[p]) \ {0}) =
      (TauCeti.localAddHaar ℚ_[p]).restrict (padicIntSet p) :=
  padicIntSet_eq_integerRing (p := p) ▸ Measure.restrict_congr_set (sdiff_ae_eq_self.mpr
    (measure_mono_null inter_subset_right
      (TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField _ 0)))
theorem integrableOn_norm_rpow_neg_half :
    IntegrableOn (fun w : ℚ_[p] ↦ ‖w‖ ^ (-(1 / 2 : ℝ))) (padicIntSet p)
      (TauCeti.localAddHaar ℚ_[p]) := by
  rw [IntegrableOn, ← restrict_int_sdiff_zero]
  exact (TauCeti.integrableOn_cpow_sub_one_normalizedAbsoluteValue
    (K := ℚ_[p]) (s := (1 / 2 : ℂ)) (by norm_num)).re.congr
    (Filter.Eventually.of_forall fun w ↦ (rpow_neg_half_eq_re w).symm)
theorem integral_norm_rpow_neg_half_le_four :
    ∫ w in padicIntSet p, ‖w‖ ^ (-(1 / 2 : ℝ)) ∂(TauCeti.localAddHaar ℚ_[p]) ≤ 4 := by
  let t : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ)); have hs : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have ht_lt : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_p (by norm_num)
  have ht_sq : t ^ 2 = (p : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans (one_lt_p (p := p))).le]
    norm_num; rw [Real.rpow_neg_one]
  rw [← restrict_int_sdiff_zero,
    integral_congr_ae (Filter.Eventually.of_forall rpow_neg_half_eq_re),
    integral_re (TauCeti.integrableOn_cpow_sub_one_normalizedAbsoluteValue
      (K := ℚ_[p]) (s := (1 / 2 : ℂ)) hs),
    TauCeti.setIntegral_cpow_sub_one_normalizedAbsoluteValue (K := ℚ_[p]) (s := (1 / 2 : ℂ)) hs,
    Padic.natCard_residueField, TauCeti.localEulerFactor_padic,
    show (p : ℂ) ^ (-(1 / 2 : ℂ)) = (t : ℂ) by
      rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg p)],
    RCLike.re_to_complex, show (1 - (p : ℂ)⁻¹) * (1 - (t : ℂ))⁻¹ =
      (((1 - (p : ℝ)⁻¹) * (1 - t)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re,
    show (1 - (p : ℝ)⁻¹) * (1 - t)⁻¹ = 1 + t by
      rw [← ht_sq]; field_simp [sub_ne_zero.mpr ht_lt.ne']; ring]; linarith
end HaarMeasure
end PadicMeasure

section UnivariateFunctionals
/-- Normalized complete exponential sum `S_m(f) = p^{-m} ∑_{x=0}^{p^m - 1} e^{2πi f(x)/p^m}`. -/
def completeExpSum (p : ℕ) (m : ℕ) (f : ℤ[X]) : ℂ :=
  ((p : ℂ) ^ m)⁻¹ * ∑ x ∈ Finset.range (p ^ m),
    Complex.exp (2 * Real.pi * Complex.I * ((f.eval (x : ℤ) : ℤ) : ℂ) / (p : ℂ) ^ m)
theorem completeExpSum_def (p : ℕ) (m : ℕ) (f : ℤ[X]) :
    completeExpSum p m f = ((p : ℂ) ^ m)⁻¹ * ∑ x ∈ Finset.range (p ^ m),
      Complex.exp (2 * Real.pi * Complex.I * ((f.eval (x : ℤ) : ℤ) : ℂ) / (p : ℂ) ^ m) := by rfl
variable {p : ℕ} [Fact p.Prime]
private def uSup (k₀ : ℕ) (P : ℚ_[p][X]) (z : ℚ_[p]) : ℝ :=
  (((Finset.Icc k₀ P.natDegree).sup
    fun k ↦ ‖(P.hasseDeriv k).eval z‖₊ ^ ((k : ℝ)⁻¹) : ℝ≥0) : ℝ)
/-- Local univariate `H` functional `H_P(z)`. -/
def univarH (P : ℚ_[p][X]) (z : ℚ_[p]) : ℝ := uSup 1 P z
theorem univarH_def (P : ℚ_[p][X]) (z : ℚ_[p]) : univarH P z =
    (((Finset.Icc 1 P.natDegree).sup
      fun k ↦ ‖(P.hasseDeriv k).eval z‖₊ ^ ((k : ℝ)⁻¹) : ℝ≥0) : ℝ) := by rfl
/-- Local univariate `J` functional `J_P(z)`. -/
def univarJ (P : ℚ_[p][X]) (z : ℚ_[p]) : ℝ := uSup 2 P z
theorem univarJ_def (P : ℚ_[p][X]) (z : ℚ_[p]) : univarJ P z =
    (((Finset.Icc 2 P.natDegree).sup
      fun k ↦ ‖(P.hasseDeriv k).eval z‖₊ ^ ((k : ℝ)⁻¹) : ℝ≥0) : ℝ) := by rfl
/-- Infimal univariate `H` functional `H_P = inf_{z ∈ ℤ_p} H_P(z)`. -/
def univarHInf (P : ℚ_[p][X]) : ℝ := sInf (univarH P '' padicIntSet p)
theorem univarHInf_def (P : ℚ_[p][X]) : univarHInf P = sInf (univarH P '' padicIntSet p) := by rfl
/-- Infimal univariate `J` functional `J_P = inf_{z ∈ ℤ_p} J_P(z)`. -/
def univarJInf (P : ℚ_[p][X]) : ℝ := sInf (univarJ P '' padicIntSet p)
theorem univarJInf_def (P : ℚ_[p][X]) : univarJInf P = sInf (univarJ P '' padicIntSet p) := by rfl
private lemma le_uSup {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k) (P : ℚ_[p][X]) (z : ℚ_[p]) :
    ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) ≤ uSup k₀ P z := by
  by_cases hdeg : k ≤ P.natDegree
  · simpa [uSup, NNReal.coe_rpow] using NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun j ↦ ‖(P.hasseDeriv j).eval z‖₊ ^ ((j : ℝ)⁻¹)) (Finset.mem_Icc.mpr ⟨hk, hdeg⟩))
  · have : 1 ≤ k := hk₀.trans hk
    rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree P k (Nat.lt_of_not_ge hdeg),
      Polynomial.eval_zero, norm_zero,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]; exact NNReal.coe_nonneg _
private lemma uSup_le {k₀ : ℕ} {P : ℚ_[p][X]} {z : ℚ_[p]} {M : ℝ} (hM : 0 ≤ M) :
    uSup k₀ P z ≤ M ↔
      ∀ k ∈ Finset.Icc k₀ P.natDegree, ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) ≤ M := by
  let Mnn : ℝ≥0 := ⟨M, hM⟩
  rw [uSup, show M = (Mnn : ℝ) from rfl, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact forall₂_congr fun k _ ↦ by rw [← NNReal.coe_le_coe, NNReal.coe_rpow, coe_nnNorm]
private lemma cont_uSup {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (P : ℚ_[p][X]) : Continuous (uSup k₀ P) := by
  have hsup : ∀ s : Finset ℕ, (∀ k ∈ s, 1 ≤ k) →
      Continuous fun z : ℚ_[p] ↦ s.sup fun k ↦ ‖(P.hasseDeriv k).eval z‖₊ ^ ((k : ℝ)⁻¹) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simpa using continuous_const
    | @insert a s _ ih =>
      intro hs; have := hs a (Finset.mem_insert_self a s)
      rw [show (fun z : ℚ_[p] ↦ (insert a s).sup fun k ↦ ‖(P.hasseDeriv k).eval z‖₊ ^ ((k : ℝ)⁻¹))
        = fun z ↦ ‖(P.hasseDeriv a).eval z‖₊ ^ ((a : ℝ)⁻¹) ⊔
            s.sup fun k ↦ ‖(P.hasseDeriv k).eval z‖₊ ^ ((k : ℝ)⁻¹) from
        funext fun _ ↦ by simp [Finset.sup_insert]]
      exact ((NNReal.continuous_rpow_const (inv_pos.mpr (Nat.cast_pos.mpr (by omega))).le).comp
        (continuous_nnNorm.comp (P.hasseDeriv a).continuous)).sup
        (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
  exact NNReal.continuous_coe.comp (hsup _ fun k hk ↦ hk₀.trans (Finset.mem_Icc.mp hk).1)
private lemma exists_sInf {g : ℚ_[p] → ℝ} (hg : Continuous g) :
    ∃ z ∈ padicIntSet p, g z = sInf (g '' padicIntSet p) := by
  obtain ⟨z, hz, hmin⟩ := isCompact_padicIntSet.exists_isMinOn ⟨0, by simp⟩ hg.continuousOn
  exact ⟨z, hz, (IsLeast.csInf_eq (s := g '' padicIntSet p) (a := g z)
    ⟨⟨z, hz, rfl⟩, fun _ ⟨_, hw, h⟩ ↦ h ▸ hmin hw⟩).symm⟩
private lemma sInf_int {g : ℚ_[p] → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    sInf (g '' padicIntSet p) = sInf (Set.range fun x : ℤ ↦ g (x : ℚ_[p])) := by
  have hbi : BddBelow (Set.range fun x : ℤ ↦ g (x : ℚ_[p])) := ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ hn _⟩
  refine le_antisymm (csInf_le_csInf ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ hn _⟩ (Set.range_nonempty _)
    fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨(x : ℚ_[p]), Padic.norm_int_le_one x, rfl⟩)
    (le_csInf ⟨g 0, 0, by simp, rfl⟩ fun _ ⟨z, hz, hgz⟩ ↦ ?_)
  subst hgz; let w : ℤ_[p] := Padic.lift z hz
  exact ge_of_tendsto' (hg.continuousAt.tendsto.comp (((continuous_subtype_val.continuousAt
    (x := w)).tendsto.comp (PadicInt.tendsto_appr w)).congr fun n ↦ by
      change ((w.appr n : ℤ_[p]) : ℚ_[p]) = _; rw [PadicInt.coe_natCast, Int.cast_natCast]))
    fun n ↦ csInf_le hbi ⟨(w.appr n : ℤ), rfl⟩
private lemma uSup_congr {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {P Q : ℚ_[p][X]} {z : ℚ_[p]}
    (h : ∀ k, k₀ ≤ k → P.hasseDeriv k = Q.hasseDeriv k) : uSup k₀ P z = uSup k₀ Q z :=
  le_antisymm ((uSup_le (NNReal.coe_nonneg _)).mpr fun k hk ↦
      h k (Finset.mem_Icc.mp hk).1 ▸ le_uSup hk₀ (Finset.mem_Icc.mp hk).1 Q z)
    ((uSup_le (NNReal.coe_nonneg _)).mpr fun k hk ↦
      (h k (Finset.mem_Icc.mp hk).1).symm ▸ le_uSup hk₀ (Finset.mem_Icc.mp hk).1 P z)
private lemma bdd_uSup (k₀ : ℕ) (P : ℚ_[p][X]) : BddBelow (uSup k₀ P '' padicIntSet p) :=
  ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ NNReal.coe_nonneg _⟩
theorem univarH_nonneg (P : ℚ_[p][X]) (z : ℚ_[p]) : 0 ≤ univarH P z := NNReal.coe_nonneg _
theorem univarJ_nonneg (P : ℚ_[p][X]) (z : ℚ_[p]) : 0 ≤ univarJ P z := NNReal.coe_nonneg _
theorem univarHInf_nonneg (P : ℚ_[p][X]) : 0 ≤ univarHInf P :=
  Real.sInf_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ univarH_nonneg P z
theorem univarJInf_nonneg (P : ℚ_[p][X]) : 0 ≤ univarJInf P :=
  Real.sInf_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ univarJ_nonneg P z
theorem hasseDeriv_rpow_le_univarH (P : ℚ_[p][X]) (z : ℚ_[p]) {k : ℕ} (hk : 1 ≤ k) :
    ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) ≤ univarH P z := le_uSup le_rfl hk P z
theorem hasseDeriv_rpow_le_univarJ (P : ℚ_[p][X]) (z : ℚ_[p]) {k : ℕ} (hk : 2 ≤ k) :
    ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) ≤ univarJ P z := le_uSup (by omega) hk P z
theorem univarH_le_iff {P : ℚ_[p][X]} {z : ℚ_[p]} {M : ℝ} (hM : 0 ≤ M) : univarH P z ≤ M ↔
    ∀ k ∈ Finset.Icc 1 P.natDegree, ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) ≤ M := uSup_le hM
theorem univarJ_le_iff {P : ℚ_[p][X]} {z : ℚ_[p]} {M : ℝ} (hM : 0 ≤ M) : univarJ P z ≤ M ↔
    ∀ k ∈ Finset.Icc 2 P.natDegree, ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) ≤ M := uSup_le hM
theorem univarJ_le_univarH (P : ℚ_[p][X]) (z : ℚ_[p]) : univarJ P z ≤ univarH P z :=
  (univarJ_le_iff (univarH_nonneg P z)).mpr fun k hk ↦
    hasseDeriv_rpow_le_univarH P z (by have := (Finset.mem_Icc.mp hk).1; omega)
theorem univarH_eq_max_deriv_univarJ (P : ℚ_[p][X]) (z : ℚ_[p]) :
    univarH P z = max ‖P.derivative.eval z‖ (univarJ P z) := by
  refine le_antisymm ((univarH_le_iff (le_max_of_le_left (norm_nonneg _))).mpr fun k hk ↦ ?_)
    (max_le (by simpa [Polynomial.hasseDeriv_one'] using hasseDeriv_rpow_le_univarH P z le_rfl)
      (univarJ_le_univarH P z))
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hk2
  · simp
  · exact le_max_of_le_right (hasseDeriv_rpow_le_univarJ P z hk2)
theorem continuous_univarH (P : ℚ_[p][X]) : Continuous (univarH P) := cont_uSup le_rfl P
theorem continuous_univarJ (P : ℚ_[p][X]) : Continuous (univarJ P) := cont_uSup (by omega) P
theorem exists_mem_padicIntSet_univarH_eq_univarHInf (P : ℚ_[p][X]) :
    ∃ z ∈ padicIntSet p, univarH P z = univarHInf P := exists_sInf (continuous_univarH P)
theorem exists_mem_padicIntSet_univarJ_eq_univarJInf (P : ℚ_[p][X]) :
    ∃ z ∈ padicIntSet p, univarJ P z = univarJInf P := exists_sInf (continuous_univarJ P)
theorem univarHInf_le {P : ℚ_[p][X]} {z : ℚ_[p]} (hz : z ∈ padicIntSet p) :
    univarHInf P ≤ univarH P z := csInf_le (bdd_uSup 1 P) ⟨z, hz, rfl⟩
theorem univarJInf_le {P : ℚ_[p][X]} {z : ℚ_[p]} (hz : z ∈ padicIntSet p) :
    univarJInf P ≤ univarJ P z := csInf_le (bdd_uSup 2 P) ⟨z, hz, rfl⟩
theorem univarJInf_le_univarHInf (P : ℚ_[p][X]) : univarJInf P ≤ univarHInf P := by
  obtain ⟨z, hz, hz_eq⟩ := exists_mem_padicIntSet_univarH_eq_univarHInf P
  exact hz_eq ▸ (univarJInf_le hz).trans (univarJ_le_univarH P z)
theorem univarH_add_C (P : ℚ_[p][X]) (c : ℚ_[p]) (z : ℚ_[p]) :
    univarH (P + C c) z = univarH P z := uSup_congr le_rfl fun k hk ↦ by
  rw [map_add, Polynomial.hasseDeriv_C k c (by omega), add_zero]
theorem univarJ_add_C (P : ℚ_[p][X]) (c : ℚ_[p]) (z : ℚ_[p]) :
    univarJ (P + C c) z = univarJ P z := uSup_congr (by omega) fun k hk ↦ by
  rw [map_add, Polynomial.hasseDeriv_C k c (by omega), add_zero]
theorem univarJ_sub_linear (P : ℚ_[p][X]) (b : ℚ_[p]) (z : ℚ_[p]) :
    univarJ (P - C b * X) z = univarJ P z := uSup_congr (by omega) fun k hk ↦ by
  rw [map_sub, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
    Polynomial.hasseDeriv_X k (by omega), smul_zero, sub_zero]
theorem univarJInf_sub_linear (P : ℚ_[p][X]) (b : ℚ_[p]) :
    univarJInf (P - C b * X) = univarJInf P := by simp only [univarJInf_def, univarJ_sub_linear]
theorem univarJ_smul_ge {w : ℚ_[p]} (hw : ‖w‖ ≤ 1) (P : ℚ_[p][X]) (z : ℚ_[p]) :
    ‖w‖ ^ (1 / 2 : ℝ) * univarJ P z ≤ univarJ (w • P) z := by
  by_cases hw0 : w = 0
  · simp [hw0, univarJ_nonneg]
  · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hrp : 0 < ‖w‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hwp _
    rw [mul_comm, ← le_div_iff₀ hrp, univarJ_le_iff (div_nonneg (univarJ_nonneg _ _) hrp.le)]
    intro k hk; have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1; rw [le_div_iff₀ hrp, mul_comm]
    have hstep := hasseDeriv_rpow_le_univarJ (w • P) z hk2
    rw [LinearMap.map_smul, Polynomial.eval_smul, smul_eq_mul, norm_mul,
      Real.mul_rpow hwp.le (norm_nonneg _)] at hstep
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hwp hw
      (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hk2)))
      (Real.rpow_nonneg (norm_nonneg _) _)).trans hstep
theorem univarJInf_smul_ge {w : ℚ_[p]} (hw : ‖w‖ ≤ 1) (P : ℚ_[p][X]) :
    ‖w‖ ^ (1 / 2 : ℝ) * univarJInf P ≤ univarJInf (w • P) := by
  obtain ⟨z, hz, hmin⟩ := exists_mem_padicIntSet_univarJ_eq_univarJInf (w • P)
  exact ((mul_le_mul_of_nonneg_left (univarJInf_le hz)
    (Real.rpow_nonneg (norm_nonneg w) _)).trans (univarJ_smul_ge hw P z)).trans_eq hmin
theorem univarHInf_eq_sInf_int (P : ℚ_[p][X]) :
    univarHInf P = sInf (Set.range fun x : ℤ ↦ univarH P (x : ℚ_[p])) :=
  sInf_int (continuous_univarH P) (univarH_nonneg P)
theorem univarJInf_eq_sInf_int (P : ℚ_[p][X]) :
    univarJInf P = sInf (Set.range fun x : ℤ ↦ univarJ P (x : ℚ_[p])) :=
  sInf_int (continuous_univarJ P) (univarJ_nonneg P)

section OscillatoryIntegrals
variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
/-- Local `p`-adic oscillatory integral `I_P(H) = ∫_{z ∈ ℤ_p, H ≤ H_P(z)} e(P(z)) dz`. -/
def univarOscInt (P : ℚ_[p][X]) (H : ℝ) : ℂ :=
  ∫ z in {z ∈ padicIntSet p | H ≤ univarH P z},
    padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p])
theorem univarOscInt_def (P : ℚ_[p][X]) (H : ℝ) :
    univarOscInt P H = ∫ z in {z ∈ padicIntSet p | H ≤ univarH P z},
      padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) := by rfl
/-- Full `p`-adic oscillatory integral `I_P = ∫_{ℤ_p} e(P(z)) dz`. -/
def univarOscIntFull (P : ℚ_[p][X]) : ℂ :=
  ∫ z in padicIntSet p, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p])
theorem univarOscIntFull_def (P : ℚ_[p][X]) :
    univarOscIntFull P =
      ∫ z in padicIntSet p, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) := by rfl
theorem univarOscInt_univarHInf (P : ℚ_[p][X]) :
    univarOscInt P (univarHInf P) = univarOscIntFull P := by
  rw [univarOscInt_def, univarOscIntFull_def,
    show {z ∈ padicIntSet p | univarHInf P ≤ univarH P z} = padicIntSet p from
      Set.ext fun _ ↦ ⟨(·.1), fun h ↦ ⟨h, univarHInf_le h⟩⟩]
theorem norm_univarOscInt_le_one (P : ℚ_[p][X]) (H : ℝ) : ‖univarOscInt P H‖ ≤ 1 := by
  rw [univarOscInt_def]; refine (norm_integral_le_integral_norm _).trans ?_
  simpa [localAddHaar_real_padicIntSet] using measureReal_mono (μ := TauCeti.localAddHaar ℚ_[p])
    (s₁ := {z ∈ padicIntSet p | H ≤ univarH P z}) (s₂ := padicIntSet p)
    (fun _ h ↦ h.1) (by simp [localAddHaar_padicIntSet])
theorem norm_univarOscIntFull_le_one (P : ℚ_[p][X]) : ‖univarOscIntFull P‖ ≤ 1 :=
  univarOscInt_univarHInf P ▸ norm_univarOscInt_le_one P _
/-- The complete exponential sum `S_m(f)` equals the oscillatory integral `I_{p^{-m}f}`. -/
theorem completeExpSum_eq_univarOscIntFull (m : ℕ) (f : ℤ[X]) :
    completeExpSum p m f =
      univarOscIntFull (((p : ℚ_[p]) ^ (-(m : ℤ))) • f.map (Int.castRingHom ℚ_[p])) := by
  let P : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(m : ℤ))) • f.map (Int.castRingHom ℚ_[p])
  have hint : IntegrableOn (fun z : ℚ_[p] ↦ padicAddChar p (P.eval z))
      (padicIntSet p) (TauCeti.localAddHaar ℚ_[p]) :=
    (continuous_padicAddChar.comp P.continuous).continuousOn.integrableOn_compact
      isCompact_padicIntSet
  rw [univarOscIntFull_def, setIntegral_padicIntSet_eq_sum_padicBall m hint, completeExpSum_def,
    Finset.mul_sum]; symm; refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hconst : EqOn (fun z ↦ padicAddChar p (P.eval z))
      (fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * ((f.eval (x : ℤ) : ℤ) : ℂ) / (p : ℂ) ^ m))
      (padicBall p (x : ℚ_[p]) ((p : ℝ) ^ (-(m : ℤ)))) := by
    intro z hz; dsimp only
    let w : ℤ_[p] := Padic.lift z
      (mem_padicIntSet_iff.mp (padicIntSet_eq_biUnion_padicBall (p := p) m ▸ mem_biUnion hx hz))
    let fZ : ℤ_[p][X] := f.map (Int.castRingHom ℤ_[p])
    obtain ⟨q, hq⟩ := (PadicInt.dvd_of_norm_le (by
      rw [norm_pow, PadicInt.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg, PadicInt.norm_def,
        PadicInt.coe_sub, show (w : ℚ_[p]) = z from rfl, PadicInt.coe_natCast]; exact hz)).trans
      (Polynomial.sub_dvd_eval_sub w (x : ℤ_[p]) fZ)
    have hme : ∀ u : ℤ_[p], (f.map (Int.castRingHom ℚ_[p])).eval (u : ℚ_[p]) =
        ((fZ.eval u : ℤ_[p]) : ℚ_[p]) := fun u ↦ by
      rw [Polynomial.eval_map, Polynomial.eval_map, ← RingHom.ext_int
        ((PadicInt.subring p).subtype.comp (Int.castRingHom ℤ_[p])) (Int.castRingHom ℚ_[p])]
      exact (Polynomial.hom_eval₂ f _ (PadicInt.subring p).subtype u).symm
    rw [padicAddChar_eq_of_norm_sub_le_one (w := P.eval (x : ℚ_[p])) (by
        rw [show P.eval z - P.eval (x : ℚ_[p]) =
            (p : ℚ_[p]) ^ (-(m : ℤ)) * (((fZ.eval w - fZ.eval (x : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) by
          simp only [P, Polynomial.eval_smul, smul_eq_mul, ← mul_sub]
          rw [show z = (w : ℚ_[p]) from rfl, hme w,
            show (x : ℚ_[p]) = ((x : ℤ_[p]) : ℚ_[p]) by simp, hme (x : ℤ_[p]), PadicInt.coe_sub],
          hq, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, ← mul_assoc,
          ← zpow_natCast, ← zpow_add₀ p_ne, neg_add_cancel, zpow_zero, one_mul]; exact q.2),
      show P.eval (x : ℚ_[p]) = (p : ℚ_[p]) ^ (-(m : ℤ)) * (((f.eval (x : ℤ) : ℤ) : ℚ_[p])) by
        simp [P, Polynomial.eval_map], padicAddChar_p_zpow_neg_mul_int]
  rw [setIntegral_congr_fun (measurableSet_padicBall _ _) hconst, setIntegral_const,
    localAddHaar_real_padicBall_zpow, Complex.real_smul]; push_cast; rw [zpow_neg, zpow_natCast]
end OscillatoryIntegrals
end UnivariateFunctionals
end Papers.arxiv_2012_08211
end
