/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin and Claire M. Postlethwaite, "Excitable Networks for Finite State Computation with
Continuous Time Recurrent Neural Networks", arXiv:2012.04129v1, https://arxiv.org/abs/2012.04129.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2012_04129.ExamplesAndConjecture
public import Papers.arxiv_2012_04129.SmoothSaddleNode

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2012_04129.SmoothBifurcationSmallEta

/-!
# Interior Equilibria of the Four-Node Kirk–Silber CTRNN Network (Section 3.3)

Genuine interior equilibria in `(0, 1)³` (Eq. (21)), `(0, 1)⁴` (Eq. (20)), and
`EuclideanSpace ℝ (Fin 4)` via `phiSInv` for the Kirk–Silber CTRNN network (Section 3.3) of
Peter Ashwin and Claire M. Postlethwaite (`arXiv:2012.04129`, Section 3.3, lines 556–570, 680–686;
see `README.md#formalization-notes` Item 1 for `w_p = w_p^{SN} - η` and `O(η + ε²)`):
- `exists_kirkSilber_sub3_singleActive_equilibria`, `exists_kirkSilber_sub3_coactive_equilibrium`;
- `exists_kirkSilber_singleActive_equilibria`, `exists_kirkSilber_vertex3_equilibria`;
- `exists_kirkSilber_ctrnnField_equilibria`.
-/

@[expose] public section

open Asymptotics Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2012_04129

/-! ### 1. Interior Nullclines and Coupled Outer-Branch Contraction Engine -/

section ContractionEngine

private def vec3 (a b c : ℝ) : Fin 3 → ℝ | 0 => a | 1 => b | 2 => c
private def vec4 (a b c d : ℝ) : Fin 4 → ℝ | 0 => a | 1 => b | 2 => c | 3 => d

private lemma coord_zero_iff {ε θ ws x rhs f : ℝ} (hε : ε ≠ 0) (hx : x ∈ Ioo 0 1)
    (hf : f = ε⁻¹ * x * (1 - x) * (-phiSInv ε θ x + ws * x + rhs)) :
    f = 0 ↔ gFunc ε θ ws x = rhs := by
  have hfac : ε⁻¹ * x * (1 - x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hε) hx.1.ne') (sub_pos.mpr hx.2).ne'
  rw [hf, mul_eq_zero, or_iff_right hfac, gFunc_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Interior nullcline characterization of `kirkSilberSubsystemField` (Eq. (21)). -/
lemma kirkSilberSubsystemField_eq_zero_iff_nullclines {ε θ ws wm wp₃ wp₄ wt : ℝ} (hε : ε ≠ 0)
    {J : Fin 3 → ℝ} (hJ : ∀ i, J i ∈ Ioo 0 1) :
    kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J = 0 ↔
      gFunc ε θ ws (J 0) = wm * J 1 + wm * J 2 ∧
      gFunc ε θ ws (J 1) = wp₃ * J 0 + wt * J 2 ∧
      gFunc ε θ ws (J 2) = wp₄ * J 0 + wt * J 1 := by
  rw [funext_iff (f := kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J) (g := 0),
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Fin.isValue, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true]
  have e0 : kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J 0 =
      ε⁻¹ * J 0 * (1 - J 0) * (-phiSInv ε θ (J 0) + ws * J 0 + (wm * J 1 + wm * J 2)) := by
    change ε⁻¹ * J 0 * (1 - J 0) * (-phiSInv ε θ (J 0) + ws * J 0 + wm * J 1 + wm * J 2) = _; ring
  have e1 : kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J 1 =
      ε⁻¹ * J 1 * (1 - J 1) * (-phiSInv ε θ (J 1) + ws * J 1 + (wp₃ * J 0 + wt * J 2)) := by
    change ε⁻¹ * J 1 * (1 - J 1) * (-phiSInv ε θ (J 1) + wp₃ * J 0 + ws * J 1 + wt * J 2) = _; ring
  have e2 : kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J 2 =
      ε⁻¹ * J 2 * (1 - J 2) * (-phiSInv ε θ (J 2) + ws * J 2 + (wp₄ * J 0 + wt * J 1)) := by
    change ε⁻¹ * J 2 * (1 - J 2) * (-phiSInv ε θ (J 2) + wp₄ * J 0 + wt * J 1 + ws * J 2) = _; ring
  rw [coord_zero_iff hε (hJ 0) e0, coord_zero_iff hε (hJ 1) e1, coord_zero_iff hε (hJ 2) e2]

/-- Interior nullcline characterization of `kirkSilberField` (Eq. (20)) on `(0, 1)⁴`. -/
lemma kirkSilberField_eq_zero_iff_nullclines {ε θ ws wm wp wp₃ wp₄ wt : ℝ} (hε : ε ≠ 0)
    {J : Fin 4 → ℝ} (hJ : ∀ i, J i ∈ Ioo 0 1) :
    kirkSilberField ε θ ws wm wp wp₃ wp₄ wt J = 0 ↔
      gFunc ε θ ws (J 0) = wm * J 1 + wp * J 2 + wp * J 3 ∧
      gFunc ε θ ws (J 1) = wp * J 0 + wm * J 2 + wm * J 3 ∧
      gFunc ε θ ws (J 2) = wm * J 0 + wp₃ * J 1 + wt * J 3 ∧
      gFunc ε θ ws (J 3) = wm * J 0 + wp₄ * J 1 + wt * J 2 := by
  rw [funext_iff (f := kirkSilberField ε θ ws wm wp wp₃ wp₄ wt J) (g := 0),
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Fin.isValue, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 by rfl, IsEmpty.forall_iff, and_true]
  have e0 : kirkSilberField ε θ ws wm wp wp₃ wp₄ wt J 0 = ε⁻¹ * J 0 * (1 - J 0) *
      (-phiSInv ε θ (J 0) + ws * J 0 + (wm * J 1 + wp * J 2 + wp * J 3)) := by
    change ε⁻¹ * J 0 * (1 - J 0) *
      (-phiSInv ε θ (J 0) + ws * J 0 + wm * J 1 + wp * J 2 + wp * J 3) = _; ring
  have e1 : kirkSilberField ε θ ws wm wp wp₃ wp₄ wt J 1 = ε⁻¹ * J 1 * (1 - J 1) *
      (-phiSInv ε θ (J 1) + ws * J 1 + (wp * J 0 + wm * J 2 + wm * J 3)) := by
    change ε⁻¹ * J 1 * (1 - J 1) *
      (-phiSInv ε θ (J 1) + wp * J 0 + ws * J 1 + wm * J 2 + wm * J 3) = _; ring
  have e2 : kirkSilberField ε θ ws wm wp wp₃ wp₄ wt J 2 = ε⁻¹ * J 2 * (1 - J 2) *
      (-phiSInv ε θ (J 2) + ws * J 2 + (wm * J 0 + wp₃ * J 1 + wt * J 3)) := by
    change ε⁻¹ * J 2 * (1 - J 2) *
      (-phiSInv ε θ (J 2) + wm * J 0 + wp₃ * J 1 + ws * J 2 + wt * J 3) = _; ring
  have e3 : kirkSilberField ε θ ws wm wp wp₃ wp₄ wt J 3 = ε⁻¹ * J 3 * (1 - J 3) *
      (-phiSInv ε θ (J 3) + ws * J 3 + (wm * J 0 + wp₄ * J 1 + wt * J 2)) := by
    change ε⁻¹ * J 3 * (1 - J 3) *
      (-phiSInv ε θ (J 3) + wm * J 0 + wp₄ * J 1 + wt * J 2 + ws * J 3) = _; ring
  rw [coord_zero_iff hε (hJ 0) e0, coord_zero_iff hε (hJ 1) e1,
    coord_zero_iff hε (hJ 2) e2, coord_zero_iff hε (hJ 3) e3]

private lemma abs_sub_le_of_gFunc_deriv_lb {ε θ ws b x x' : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (h2ws : 2 * ws * b ≤ ε) (hx : x ∈ Ioo 0 1) (hx' : x' ∈ Ioo 0 1)
    (hprod : ∀ c ∈ Ioo (min x x') (max x x'), c * (1 - c) ≤ b) :
    |x - x'| ≤ (2 * b / ε) * |gFunc ε θ ws x - gFunc ε θ ws x'| := by
  have hslope (u v : ℝ) (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) (huv : u < v)
      (hpr : ∀ c ∈ Ioo u v, c * (1 - c) ≤ b) :
      (ε / (2 * b)) * (v - u) ≤ gFunc ε θ ws v - gFunc ε θ ws u := by
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (gFunc ε θ ws) (gDeriv ε ws) huv
      ((continuousOn_gFunc ε θ ws).mono fun t ht ↦ ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩)
      (fun t ht ↦ hasDerivAt_gFunc ε θ ws (hu.1.trans ht.1) (ht.2.trans hv.2))
    have hdiv := div_le_div_of_nonneg_left hε.le
      (mul_pos (hu.1.trans hc.1) (sub_pos.mpr (hc.2.trans hv.2))) (hpr c hc)
    have hws_le : ws ≤ ε / (2 * b) := by rw [le_div_iff₀ (by positivity)]; linarith
    have heq : ε / b - ε / (2 * b) = ε / (2 * b) := by field_simp [hb.ne']; ring
    have hgd : ε / (2 * b) ≤ gDeriv ε ws c := by rw [gDeriv_def]; linarith
    rwa [hcs, le_div_iff₀ (sub_pos.mpr huv)] at hgd
  have hlb : (ε / (2 * b)) * |x - x'| ≤ |gFunc ε θ ws x - gFunc ε θ ws x'| := by
    rcases lt_trichotomy x x' with hlt | rfl | hgt
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), abs_sub_comm (gFunc _ _ _ _)]
      exact (hslope x x' hx hx' hlt fun c hc ↦
        hprod c ⟨(min_le_left _ _).trans_lt hc.1, hc.2.trans_le (le_max_right _ _)⟩).trans
        (le_abs_self _)
    · simp
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact (hslope x' x hx' hx hgt fun c hc ↦
        hprod c ⟨(min_le_right _ _).trans_lt hc.1, hc.2.trans_le (le_max_left _ _)⟩).trans
        (le_abs_self _)
  calc |x - x'| = (2 * b / ε) * ((ε / (2 * b)) * |x - x'|) := by field_simp [hε.ne', hb.ne']
    _ ≤ (2 * b / ε) * |gFunc ε θ ws x - gFunc ε θ ws x'| := by gcongr

private lemma sum3_abs_mul_sub_le {W B : ℝ} (hW : 0 ≤ W) {c u v : Fin 3 → ℝ}
    (hc : ∀ j, |c j| ≤ W) (huv : ∀ j, |u j - v j| ≤ B) : |∑ j, c j * (u j - v j)| ≤ 3 * W * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
    (abs_mul _ _).trans_le (mul_le_mul (hc j) (huv j) (abs_nonneg _) hW)).trans_eq
    (by simp [Finset.card_univ]; ring))

private lemma box3_contraction_fixedPoint {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i)
    {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hmaps : MapsTo T (Set.univ.pi fun i ↦ Icc (a i) (b i))
      (Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hlip : ∀ u ∈ Set.univ.pi (fun i ↦ Icc (a i) (b i)),
      ∀ v ∈ Set.univ.pi (fun i ↦ Icc (a i) (b i)),
      ∀ i : Fin 3, |T u i - T v i| ≤ (1 / 2) * dist u v) :
    ∃! u : Fin 3 → ℝ, u ∈ Set.univ.pi (fun i ↦ Icc (a i) (b i)) ∧ T u = u := by
  set S : Set (Fin 3 → ℝ) := Set.univ.pi fun i ↦ Icc (a i) (b i)
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      dist_pi_le_iff']
    exact fun i ↦ (Real.dist_eq (T u.1 i) (T v.1 i)).symm.trans_le (hlip u.1 u.2 v.1 v.2 i)
  obtain ⟨u, huS, hfix, -⟩ := hcontr.exists_fixedPoint'
    (isClosed_set_pi fun _ _ ↦ isClosed_Icc).isComplete hmaps (fun i _ ↦ ⟨le_rfl, hab i⟩)
    (edist_ne_top a (T a))
  refine ⟨u, ⟨huS, hfix⟩, fun v ⟨hvS, hvfix⟩ ↦ ?_⟩
  have hd0 : dist (T v) (T u) ≤ (1 / 2) * dist v u := by
    rw [dist_pi_le_iff']; exact fun i ↦ by simpa [Real.dist_eq] using hlip v hvS u huS i
  rw [hvfix, hfix] at hd0; exact dist_le_zero.mp (by linarith [dist_nonneg (x := v) (y := u)])

private def uCorner (act : Fin 3 → Bool) (i : Fin 3) : ℝ := if act i then 1 else 0
private def cornerBox (act : Fin 3 → Bool) (r : ℝ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun i ↦ Icc (if act i then 1 - r else 0) (if act i then 1 else r)

private lemma cornerBox_apply {act : Fin 3 → Bool} {r : ℝ} {u : Fin 3 → ℝ}
    (hu : u ∈ cornerBox act r) (i : Fin 3) :
    if act i then 1 - u i ≤ r ∧ u i ≤ 1 else 0 ≤ u i ∧ u i ≤ r := by
  have hi := hu i (mem_univ i); dsimp only [cornerBox] at hi
  cases h : act i <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hi ⊢
  · exact hi
  · exact ⟨by linarith only [hi.1], hi.2⟩

private lemma branch_inv_props (b : Bool) {ε θ ws r lo hi : ℝ} (hε0 : 0 < ε) (h4ε : 4 * ε < ws)
    (hr_pos : 0 < r) (h2ws : 2 * ws * r ≤ ε)
    (hs : ∀ w ∈ Icc lo hi, ∃ x : ℝ,
      (if b then x ∈ Ioo (xPlus ε ws) 1 else x ∈ Ioo 0 (xMinus ε ws)) ∧
      gFunc ε θ ws x = w ∧ (if b then 1 - x ≤ r else x ≤ r)) :
    ∃ inv : ℝ → ℝ, ∀ y ∈ Icc lo hi,
      inv y ∈ Ioo 0 1 ∧ gFunc ε θ ws (inv y) = y ∧ (if b then 1 - inv y ≤ r else inv y ≤ r) ∧
      (∀ x, (if b then x ∈ Ioo (xPlus ε ws) 1 else x ∈ Ioo 0 (xMinus ε ws)) →
        gFunc ε θ ws x = y → x = inv y) ∧
      ∀ y' ∈ Icc lo hi, |inv y - inv y'| ≤ (2 * r / ε) * |y - y'| := by
  classical
  let inv (y : ℝ) : ℝ := if h : y ∈ Icc lo hi then (hs y h).choose else 0
  have hsp (w : ℝ) (hw : w ∈ Icc lo hi) : inv w ∈ Ioo 0 1 ∧
      (if b then inv w ∈ Ioo (xPlus ε ws) 1 else inv w ∈ Ioo 0 (xMinus ε ws)) ∧
      gFunc ε θ ws (inv w) = w ∧ (if b then 1 - inv w ≤ r else inv w ≤ r) := by
    have h0 := (hs w hw).choose_spec
    rw [← show inv w = (hs w hw).choose from dite_eq_left hw] at h0
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h0 ⊢
    · exact ⟨⟨h0.1.1, h0.1.2.trans (lt_trans (xMinus_mem_Ioo hε0 h4ε).2 (by norm_num))⟩, h0⟩
    · exact ⟨⟨lt_trans (lt_trans (by norm_num) (xPlus_mem_Ioo hε0 h4ε).1) h0.1.1, h0.1.2⟩, h0⟩
  refine ⟨inv, fun y hy ↦ ?_⟩
  obtain ⟨h01, hbr, hg, hr_y⟩ := hsp y hy
  refine ⟨h01, hg, hr_y, fun x hx hgx ↦ ?_, fun y' hy' ↦ ?_⟩
  · cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hx hbr
    · exact (gFunc_strictMonoOn_left (θ := θ) hε0 h4ε).injOn ⟨hx.1, hx.2.le⟩
        ⟨hbr.1, hbr.2.le⟩ (hgx.trans hg.symm)
    · exact (gFunc_strictMonoOn_right (θ := θ) hε0 h4ε).injOn ⟨hx.1.le, hx.2⟩
        ⟨hbr.1.le, hbr.2⟩ (hgx.trans hg.symm)
  · obtain ⟨h01', _, hg', hr_y'⟩ := hsp y' hy'
    have hl := abs_sub_le_of_gFunc_deriv_lb (θ := θ) hε0 hr_pos h2ws h01 h01' fun c hc ↦ by
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hr_y hr_y'
      · have := hc.2.trans_le (max_le hr_y hr_y'); have := (lt_min h01.1 h01'.1).trans hc.1
        have := hc.2.trans_le (max_le h01.2.le h01'.2.le); nlinarith
      · have : 1 - r ≤ c := (le_min (by linarith) (by linarith)).trans hc.1.le
        have : c < 1 := hc.2.trans_le (max_le h01.2.le h01'.2.le); nlinarith
    rwa [hg, hg'] at hl

private def Outer3Spec (act : Fin 3 → Bool) (base : Fin 3 → ℝ)
    (ε θ ws d W : ℝ) : Prop :=
  let r := Real.exp (-d / ε)
  r ≤ 1 / 8 ∧
  (∀ (s : Fin 3 → ℝ) (m : Fin 3 → Fin 3 → ℝ),
    (∀ i, |s i + (∑ j, m i j * uCorner act j) - base i| ≤ d) →
    (∀ i j, |m i j| ≤ W) →
    ∃! u : Fin 3 → ℝ, (∀ i, u i ∈ Ioo 0 1) ∧ u ∈ cornerBox act r ∧
      ∀ i, gFunc ε θ ws (u i) = s i + ∑ j, m i j * u j) ∧
  (∀ (s₁ s₂ : Fin 3 → ℝ) (m₁ m₂ : Fin 3 → Fin 3 → ℝ) (u₁ u₂ : Fin 3 → ℝ) (Δ : ℝ),
    (∀ i, |s₁ i + (∑ j, m₁ i j * uCorner act j) - base i| ≤ d) → (∀ i j, |m₁ i j| ≤ W) →
    (∀ i, |s₂ i + (∑ j, m₂ i j * uCorner act j) - base i| ≤ d) → (∀ i j, |m₂ i j| ≤ W) →
    (∀ i, u₁ i ∈ Ioo 0 1) → u₁ ∈ cornerBox act r →
    (∀ i, gFunc ε θ ws (u₁ i) = s₁ i + ∑ j, m₁ i j * u₁ j) →
    (∀ i, u₂ i ∈ Ioo 0 1) → u₂ ∈ cornerBox act r →
    (∀ i, gFunc ε θ ws (u₂ i) = s₂ i + ∑ j, m₂ i j * u₂ j) →
    (∀ i, |(s₁ i + ∑ j, m₁ i j * u₂ j) - (s₂ i + ∑ j, m₂ i j * u₂ j)| ≤ Δ) →
    ∀ i, |u₁ i - u₂ i| ≤ (4 * r / ε) * Δ)

private lemma outer3_system_solve {θ ws d W : ℝ} {act : Fin 3 → Bool} {base : Fin 3 → ℝ}
    (hws : 0 < ws) (hd : 0 < d) (hW : 0 ≤ W)
    (hbase : ∀ i, if act i then θ - ws + 4 * d ≤ base i else base i ≤ θ - 4 * d) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, Outer3Spec act base ε θ ws d W := by
  let B : ℝ := |θ| + ws + (∑ k : Fin 3, |base k|) + 4 * d + 1
  obtain ⟨ε_z, hε_z, hz⟩ := existsUnique_gFunc_near_zero (θ := θ) (ws := ws)
    (lo := θ - 2 * d - B) (hi := θ - 2 * d) hws (by linarith)
  obtain ⟨ε_o, hε_o, ho⟩ := existsUnique_gFunc_near_one (θ := θ) (ws := ws)
    (lo := θ - ws + 2 * d) (hi := θ - ws + 2 * d + B) hws (by linarith)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < ε_z ∧ ε < ε_o ∧ 8 * ε ≤ ws ∧ 2 * ws * Real.exp (-d / ε) ≤ ε ∧
      Real.exp (-d / ε) ≤ 1 / 8 ∧ 3 * W * Real.exp (-d / ε) ≤ d ∧
      (2 * Real.exp (-d / ε) / ε) * (3 * W) ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT hε_z, Ioo_mem_nhdsGT hε_o,
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ws / 8),
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8),
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * ws + 1)),
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < d / (3 * (W + 1))),
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (12 * (W + 1))),
      exp_neg_div_le_mul_pow hd 2] with ε hz1 ho1 hws8 h18 hw1 hdW h12W hexp
    have hε0 := hz1.1; have hq : ε ≤ 1 / 8 := h18.2.le
    have hw := (lt_div_iff₀ (by positivity)).mp hw1.2
    have hdw := (lt_div_iff₀ (by positivity)).mp hdW.2
    have h12 := (lt_div_iff₀ (by positivity)).mp h12W.2
    have hr_ε : Real.exp (-d / ε) ≤ ε := hexp.trans (by nlinarith)
    have hlip_le : (2 * Real.exp (-d / ε) / ε) * (3 * W) ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hε0]
      calc 2 * Real.exp (-d / ε) * (3 * W) ≤ 2 * ε ^ 2 * (3 * (W + 1)) := by gcongr; linarith
        _ = (6 * (W + 1) * ε) * ε := by ring
        _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right (by linarith) hε0.le
    exact ⟨hε0, hz1.2, ho1.2, by linarith [hws8.2], by nlinarith [Real.exp_pos (-d / ε)],
      by linarith, by nlinarith [Real.exp_pos (-d / ε)], hlip_le⟩
  rcases Metric.mem_nhdsWithin_iff.mp hsmall with ⟨ε₀, hε₀, hε₀_sub⟩
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  rcases hε₀_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2, hε.1⟩
    with ⟨hε0, hε_z', hε_o', h8ε, h2ws, hr_q, h3Wr, hlip_3W⟩
  have h4ε : 4 * ε < ws := by linarith
  set r : ℝ := Real.exp (-d / ε); have hr_pos : 0 < r := Real.exp_pos _
  have hr_ew : r ≤ ε / (2 * ws) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hr_xm : r < xMinus ε ws := by
    have := div_pos hε0 hws
    linarith [(xMinus_bounds hε0 h8ε).1, hr_ew, show ε / (2 * ws) = (1 / 2) * (ε / ws) by ring]
  have hxp_r : xPlus ε ws < 1 - r := by
    have hxp := xPlus_mem_Ioo hε0 h4ε; have hxpm := xPlus_mul_one_sub hε0 h4ε
    have : xPlus ε ws * (1 - xPlus ε ws) < 1 * (1 - xPlus ε ws) :=
      mul_lt_mul_of_pos_right hxp.2 (sub_pos.mpr hxp.2)
    have := div_pos hε0 hws
    linarith [hr_ew, show ε / (2 * ws) = (1 / 2) * (ε / ws) by ring]
  obtain ⟨inv0, hinv0⟩ := branch_inv_props false hε0 h4ε hr_pos h2ws
    (lo := θ - 2 * d - B) (hi := θ - 2 * d) fun w hw ↦ by
    obtain ⟨x, hx, -⟩ := hz ε ⟨hε0, hε_z'⟩ w hw
    exact ⟨x, hx.1, hx.2.1, hx.2.2.1.trans_eq (congrArg Real.exp (by field_simp [hε0.ne']; ring))⟩
  obtain ⟨inv1, hinv1⟩ := branch_inv_props true hε0 h4ε hr_pos h2ws
    (lo := θ - ws + 2 * d) (hi := θ - ws + 2 * d + B) fun w hw ↦ by
    obtain ⟨x, hx, -⟩ := ho ε ⟨hε0, hε_o'⟩ w hw
    exact ⟨x, hx.1, hx.2.1, hx.2.2.1.trans_eq (congrArg Real.exp (by field_simp [hε0.ne']; ring))⟩
  have hL_range (s : Fin 3 → ℝ) (m : Fin 3 → Fin 3 → ℝ)
      (hs : ∀ i, |s i + (∑ j, m i j * uCorner act j) - base i| ≤ d)
      (hm : ∀ i j, |m i j| ≤ W) (u : Fin 3 → ℝ) (hu : u ∈ cornerBox act r) (i : Fin 3) :
      if act i then s i + (∑ j, m i j * u j) ∈ Icc (θ - ws + 2 * d) (θ - ws + 2 * d + B)
      else s i + (∑ j, m i j * u j) ∈ Icc (θ - 2 * d - B) (θ - 2 * d) := by
    have hu_diff (j : Fin 3) : |u j - uCorner act j| ≤ r := by
      have huj := cornerBox_apply hu j; dsimp [uCorner]
      cases h : act j <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at huj ⊢ <;>
        exact abs_le.mpr ⟨by linarith [huj.1], by linarith [huj.2]⟩
    have htot : |(s i + ∑ j, m i j * u j) - base i| ≤ 2 * d := by
      rw [show (s i + ∑ j, m i j * u j) - base i = (s i + (∑ j, m i j * uCorner act j) - base i) +
          ∑ j, m i j * (u j - uCorner act j) by simp only [mul_sub, Finset.sum_sub_distrib]; ring]
      linarith [abs_add_le (s i + ∑ j, m i j * uCorner act j - base i)
        (∑ j, m i j * (u j - uCorner act j)), hs i,
        (sum3_abs_mul_sub_le hW (hm i) hu_diff).trans h3Wr]
    have hb_i := hbase i
    have hb_sum : |base i| ≤ ∑ k : Fin 3, |base k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (base k)) (Finset.mem_univ i)
    have ht1 := (abs_le.mp htot).1; have ht2 := (abs_le.mp htot).2
    have hB_eq : B = |θ| + ws + (∑ k : Fin 3, |base k|) + 4 * d + 1 := rfl
    cases h : act i <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hb_i ⊢
    · exact ⟨by linarith [le_abs_self θ, neg_le_abs (base i), hb_sum, hws, hd, hB_eq], by linarith⟩
    · exact ⟨by linarith, by linarith [neg_le_abs θ, le_abs_self (base i), hb_sum, hws, hd, hB_eq]⟩
  let mkT (s : Fin 3 → ℝ) (m : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
    if act i then inv1 (s i + ∑ j, m i j * u j) else inv0 (s i + ∑ j, m i j * u j)
  have hT_props (s : Fin 3 → ℝ) (m : Fin 3 → Fin 3 → ℝ)
      (hs : ∀ i, |s i + (∑ j, m i j * uCorner act j) - base i| ≤ d) (hm : ∀ i j, |m i j| ≤ W) :
      MapsTo (mkT s m) (cornerBox act r) (cornerBox act r) ∧
      (∀ u ∈ cornerBox act r, ∀ v ∈ cornerBox act r, ∀ i : Fin 3,
        |mkT s m u i - mkT s m v i| ≤ (1 / 2) * dist u v) := by
    refine ⟨fun u hu i _ ↦ ?_, fun u hu v hv i ↦ ?_⟩
    · have hri := hL_range s m hs hm u hu i; dsimp only [mkT]
      cases h : act i <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hri ⊢
      · exact ⟨(hinv0 _ hri).1.1.le, (hinv0 _ hri).2.2.1⟩
      · have := (hinv1 _ hri).2.2.1; simp only [ite_true] at this
        exact ⟨by linarith, (hinv1 _ hri).1.2.le⟩
    · have hru := hL_range s m hs hm u hu i; have hrv := hL_range s m hs hm v hv i
      have hlin : |(s i + ∑ j, m i j * u j) - (s i + ∑ j, m i j * v j)| ≤ 3 * W * dist u v := by
        rw [show (s i + ∑ j, m i j * u j) - (s i + ∑ j, m i j * v j) = ∑ j, m i j * (u j - v j) by
          simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]]
        exact sum3_abs_mul_sub_le hW (hm i) fun j ↦ by
          simpa [Real.dist_eq] using dist_le_pi_dist u v j
      dsimp only [mkT]
      have finish {fi : ℝ → ℝ} {y y' : ℝ} (hy : |fi y - fi y'| ≤ (2 * r / ε) * |y - y'|)
          (hbd : |y - y'| ≤ 3 * W * dist u v) : |fi y - fi y'| ≤ (1 / 2) * dist u v :=
        hy.trans ((mul_le_mul_of_nonneg_left hbd (by positivity)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlip_3W dist_nonneg))
      cases h : act i <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hru hrv ⊢
      · exact finish ((hinv0 _ hru).2.2.2.2 _ hrv) hlin
      · exact finish ((hinv1 _ hru).2.2.2.2 _ hrv) hlin
  have hsol_to_fix (s : Fin 3 → ℝ) (m : Fin 3 → Fin 3 → ℝ)
      (hs : ∀ i, |s i + (∑ j, m i j * uCorner act j) - base i| ≤ d) (hm : ∀ i j, |m i j| ≤ W)
      (u : Fin 3 → ℝ) (hu01 : ∀ i, u i ∈ Ioo 0 1) (hu_box : u ∈ cornerBox act r)
      (hgu : ∀ i, gFunc ε θ ws (u i) = s i + ∑ j, m i j * u j) : mkT s m u = u :=
    funext fun i ↦ by
      have hri := hL_range s m hs hm u hu_box i; have hui := cornerBox_apply hu_box i
      dsimp only [mkT]
      cases h : act i <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hri hui ⊢
      · exact ((hinv0 _ hri).2.2.2.1 (u i) ⟨(hu01 i).1, hui.2.trans_lt hr_xm⟩ (hgu i)).symm
      · exact ((hinv1 _ hri).2.2.2.1 (u i)
          ⟨hxp_r.trans_le (by linarith only [hui.1]), (hu01 i).2⟩ (hgu i)).symm
  refine ⟨hr_q, fun s m hs hm ↦ ?_,
      fun s₁ s₂ m₁ m₂ u₁ u₂ Δ hs₁ hm₁ hs₂ hm₂ hu₁_01 hu₁_box hg₁ hu₂_01 hu₂_box hg₂ hΔ ↦ ?_⟩
  · obtain ⟨hmaps, hlip⟩ := hT_props s m hs hm
    obtain ⟨u, ⟨hu_box, hufix⟩, huniq⟩ := box3_contraction_fixedPoint
      (fun i ↦ by cases act i <;> simp [hr_pos.le]) hmaps hlip
    refine ⟨u, ⟨fun i ↦ ?_, hu_box, fun i ↦ ?_⟩, fun v ⟨hv01, hv_box, hgv⟩ ↦
        huniq v ⟨hv_box, hsol_to_fix s m hs hm v hv01 hv_box hgv⟩⟩ <;>
      [ (have hri := hL_range s m hs hm u hu_box i; rw [← congrFun hufix i]; dsimp only [mkT]
         cases h : act i <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hri ⊢ <;>
         first | exact (hinv0 _ hri).1 | exact (hinv1 _ hri).1);
        (have hri := hL_range s m hs hm u hu_box i; rw [(congrFun hufix i).symm]; dsimp only [mkT]
         cases h : act i <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hri ⊢ <;>
         first | exact (hinv0 _ hri).2.1 | exact (hinv1 _ hri).2.1) ]
  · obtain ⟨-, hlip₁⟩ := hT_props s₁ m₁ hs₁ hm₁
    have hdiff_T (i : Fin 3) : |mkT s₁ m₁ u₂ i - mkT s₂ m₂ u₂ i| ≤ (2 * r / ε) * Δ := by
      have hr₁ := hL_range s₁ m₁ hs₁ hm₁ u₂ hu₂_box i
      have hr₂ := hL_range s₂ m₂ hs₂ hm₂ u₂ hu₂_box i; dsimp only [mkT]
      cases h : act i <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hr₁ hr₂ ⊢
      · exact ((hinv0 _ hr₁).2.2.2.2 _ hr₂).trans (mul_le_mul_of_nonneg_left (hΔ i) (by positivity))
      · exact ((hinv1 _ hr₁).2.2.2.2 _ hr₂).trans (mul_le_mul_of_nonneg_left (hΔ i) (by positivity))
    have hd1 : dist (mkT s₁ m₁ u₁) (mkT s₁ m₁ u₂) ≤ (1 / 2) * dist u₁ u₂ :=
      (dist_pi_le_iff').mpr fun i ↦ by simpa [Real.dist_eq] using hlip₁ u₁ hu₁_box u₂ hu₂_box i
    have hd2 : dist (mkT s₁ m₁ u₂) (mkT s₂ m₂ u₂) ≤ (2 * r / ε) * Δ :=
      (dist_pi_le_iff').mpr fun i ↦ by simpa [Real.dist_eq] using hdiff_T i
    have htri : dist u₁ u₂ ≤
        dist (mkT s₁ m₁ u₁) (mkT s₁ m₁ u₂) + dist (mkT s₁ m₁ u₂) (mkT s₂ m₂ u₂) := by
      simpa [hsol_to_fix s₁ m₁ hs₁ hm₁ u₁ hu₁_01 hu₁_box hg₁,
        hsol_to_fix s₂ m₂ hs₂ hm₂ u₂ hu₂_01 hu₂_box hg₂] using dist_triangle u₁ (mkT s₁ m₁ u₂) u₂
    have hdu : dist u₁ u₂ ≤ (4 * r / ε) * Δ := by
      linarith only [hd1, hd2, htri, show (4 * r / ε) * Δ = 2 * ((2 * r / ε) * Δ) by ring]
    exact fun i ↦ (((Real.dist_eq (u₁ i) (u₂ i)).symm.trans_le
      (dist_le_pi_dist u₁ u₂ i)).trans hdu).trans_eq (by ring)

end ContractionEngine

/-! ### 2. Three-Dimensional Subsystem Interior Equilibria (Eq. (21)) -/

section SubsystemEquilibria

private lemma exists_sub3_fixed_corner {θ ws wm wp₃ wp₄ wt d : ℝ} {act : Fin 3 → Bool}
    {base : Fin 3 → ℝ} (hws : 0 < ws) (hd : 0 < d)
    (hbase : ∀ i, if act i then θ - ws + 4 * d ≤ base i else base i ≤ θ - 4 * d)
    (hmatch : ∀ i, ∑ j, (![![0, wm, wm], ![wp₃, 0, wt], ![wp₄, wt, 0]] : Fin 3 → Fin 3 → ℝ)
      i j * uCorner act j = base i) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ J : Fin 3 → ℝ, (∀ i, J i ∈ Ioo 0 1) ∧
      kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J = 0 ∧
      J ∈ cornerBox act (Real.exp (-d / ε)) := by
  let mat : Fin 3 → Fin 3 → ℝ := ![![0, wm, wm], ![wp₃, 0, wt], ![wp₄, wt, 0]]
  obtain ⟨ε₀, hε₀, hsolve⟩ := outer3_system_solve (θ := θ) (ws := ws) (d := d)
    (W := |wm| + |wp₃| + |wp₄| + |wt| + 1) (act := act) (base := base) hws hd (by positivity) hbase
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨J, ⟨hJ01, hJbox, hJg⟩, -⟩ := (hsolve ε hε).2.1 0 mat
    (fun i ↦ by rw [Pi.zero_apply, zero_add, hmatch i, sub_self, abs_zero]; exact hd.le)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [mat] <;>
      linarith [abs_nonneg wm, abs_nonneg wp₃, abs_nonneg wp₄, abs_nonneg wt])
  exact ⟨J, hJ01, (kirkSilberSubsystemField_eq_zero_iff_nullclines hε.1.ne' hJ01).mpr
    ⟨by simpa [Fin.sum_univ_three, mat] using hJg 0,
     by simpa [Fin.sum_univ_three, mat] using hJg 1,
     by simpa [Fin.sum_univ_three, mat] using hJg 2⟩, hJbox⟩

/-- **Single-active interior equilibria of the Kirk–Silber 3D subsystem (Eq. (21),
Section 3.3, lines 682–683)**: when `θ < w_s`, `0 < w_s`, `w_m < θ`, and `w_t < θ`, for all
sufficiently small `ε > 0` the 3D subsystem admits two genuine interior equilibria in `(0, 1)³`
exponentially close to `(0, 1, 0)` and `(0, 0, 1)`. -/
theorem exists_kirkSilber_sub3_singleActive_equilibria {θ ws wm wp₃ wp₄ wt : ℝ}
    (hθ : θ < ws) (hws : 0 < ws) (hwm : wm < θ) (hwt : wt < θ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      let d : ℝ := min (ws - θ) (min (θ - wm) (θ - wt)) / 4
      (∃ J : Fin 3 → ℝ, (∀ i, J i ∈ Ioo 0 1) ∧
        kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J = 0 ∧
        J 0 ≤ Real.exp (-d / ε) ∧ 1 - J 1 ≤ Real.exp (-d / ε) ∧ J 2 ≤ Real.exp (-d / ε)) ∧
      (∃ J : Fin 3 → ℝ, (∀ i, J i ∈ Ioo 0 1) ∧
        kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J = 0 ∧
        J 0 ≤ Real.exp (-d / ε) ∧ J 1 ≤ Real.exp (-d / ε) ∧ 1 - J 2 ≤ Real.exp (-d / ε)) := by
  let d : ℝ := min (ws - θ) (min (θ - wm) (θ - wt)) / 4
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hθ) (lt_min (sub_pos.mpr hwm) (sub_pos.mpr hwt)))
    (by norm_num)
  have hd_ws : 4 * d ≤ ws - θ := by
    dsimp [d]; linarith [min_le_left (ws - θ) (min (θ - wm) (θ - wt))]
  have hd_wm : 4 * d ≤ θ - wm := by
    dsimp [d]; linarith [(min_le_right (ws - θ) (min (θ - wm) (θ - wt))).trans (min_le_left _ _)]
  have hd_wt : 4 * d ≤ θ - wt := by
    dsimp [d]; linarith [(min_le_right (ws - θ) (min (θ - wm) (θ - wt))).trans (min_le_right _ _)]
  obtain ⟨ε₁, hε₁, hb1⟩ := exists_sub3_fixed_corner (θ := θ) (ws := ws) (wm := wm) (wp₃ := wp₃)
    (wp₄ := wp₄) (wt := wt) (act := ![false, true, false]) (base := ![wm, 0, wt]) hws hd
    (fun i ↦ by fin_cases i <;> simp <;> linarith)
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three, uCorner])
  obtain ⟨ε₂, hε₂, hb2⟩ := exists_sub3_fixed_corner (θ := θ) (ws := ws) (wm := wm) (wp₃ := wp₃)
    (wp₄ := wp₄) (wt := wt) (act := ![false, false, true]) (base := ![wm, wt, 0]) hws hd
    (fun i ↦ by fin_cases i <;> simp <;> linarith)
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three, uCorner])
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  obtain ⟨J₁, h1_01, h1_eq, h1_box⟩ := hb1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨J₂, h2_01, h2_eq, h2_box⟩ := hb2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  exact ⟨⟨J₁, h1_01, h1_eq, (cornerBox_apply h1_box 0).2, (cornerBox_apply h1_box 1).1,
      (cornerBox_apply h1_box 2).2⟩,
    ⟨J₂, h2_01, h2_eq, (cornerBox_apply h2_box 0).2, (cornerBox_apply h2_box 1).2,
      (cornerBox_apply h2_box 2).1⟩⟩

/-- **Co-active interior equilibrium of the Kirk–Silber 3D subsystem (Eq. (21),
Section 3.3, line 684)**: when `0 < w_s`, `2 w_m < θ`, and `θ < w_s + w_t`, for all sufficiently
small `ε > 0` the 3D subsystem admits a genuine interior co-active equilibrium
`(0, 1, 1) + O(exp(-d / ε))` in `(0, 1)³`. -/
theorem exists_kirkSilber_sub3_coactive_equilibrium {θ ws wm wp₃ wp₄ wt : ℝ}
    (hws : 0 < ws) (hwm2 : 2 * wm < θ) (hwt_co : θ < ws + wt) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      let d : ℝ := min (θ - 2 * wm) (ws + wt - θ) / 4
      ∃ J : Fin 3 → ℝ, (∀ i, J i ∈ Ioo 0 1) ∧
        kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J = 0 ∧
        J 0 ≤ Real.exp (-d / ε) ∧ 1 - J 1 ≤ Real.exp (-d / ε) ∧ 1 - J 2 ≤ Real.exp (-d / ε) := by
  let d : ℝ := min (θ - 2 * wm) (ws + wt - θ) / 4
  have hd : 0 < d := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hd_wm : 4 * d ≤ θ - 2 * wm := by
    dsimp [d]; linarith [min_le_left (θ - 2 * wm) (ws + wt - θ)]
  have hd_wt : 4 * d ≤ ws + wt - θ := by
    dsimp [d]; linarith [min_le_right (θ - 2 * wm) (ws + wt - θ)]
  obtain ⟨ε₀, hε₀, hb⟩ := exists_sub3_fixed_corner (θ := θ) (ws := ws) (wm := wm) (wp₃ := wp₃)
    (wp₄ := wp₄) (wt := wt) (act := ![false, true, true]) (base := ![2 * wm, wt, wt]) hws hd
    (fun i ↦ by fin_cases i <;> simp <;> linarith)
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three, uCorner, two_mul])
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨J, h01, heq, hbox⟩ := hb ε hε
  exact ⟨J, h01, heq, (cornerBox_apply hbox 0).2, (cornerBox_apply hbox 1).1,
    (cornerBox_apply hbox 2).1⟩

end SubsystemEquilibria

/-! ### 3. Four-Dimensional Saddle-Node Unfolding and Smooth CTRNN Bridge (Eq. (20)) -/

section FourDimEquilibria

private def assembleKS4 (v3 : Bool) (ul : ℝ) (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  if v3 then vec4 ul (u 1) (u 0) (u 2) else vec4 (u 0) ul (u 1) (u 2)

private def ksShift (v3 tie_wp : Bool) (wm wp₃ wp₄ wp ul : ℝ) : Fin 3 → ℝ
  | 0 => wm * ul
  | 1 => (if v3 then wp else if tie_wp then wp else wp₃) * ul
  | 2 => (if v3 then wm else if tie_wp then wp else wp₄) * ul

private def ksMat (v3 tie_wp : Bool) (wm wp₃ wp₄ wt wp : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 0
  | 0, 1 => if v3 then (if tie_wp then wp else wp₃) else wp
  | 0, 2 => if v3 then wt else wp
  | 1, 0 => wm | 1, 1 => 0 | 1, 2 => if v3 then wm else wt
  | 2, 0 => if v3 then wt else wm
  | 2, 1 => if v3 then (if tie_wp then wp else wp₄) else wt
  | 2, 2 => 0

private def eLead (v3 : Bool) (wm wp : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  if v3 then wp * u 0 + wp * u 2 + wm * u 1 else wp * u 0 + wm * (u 1 + u 2)

private lemma abs3_lin_le {W b₁ b₂ b₃ x₁ x₂ x₃ : ℝ}
    (hb₁ : |b₁| ≤ W) (hb₂ : |b₂| ≤ W) (hb₃ : |b₃| ≤ W) :
    |b₁ * x₁ + b₂ * x₂ + b₃ * x₃| ≤ W * (|x₁| + |x₂| + |x₃|) := by
  have h1 := abs_mul b₁ x₁ ▸ mul_le_mul_of_nonneg_right hb₁ (abs_nonneg x₁)
  have h2 := abs_mul b₂ x₂ ▸ mul_le_mul_of_nonneg_right hb₂ (abs_nonneg x₂)
  have h3 := abs_mul b₃ x₃ ▸ mul_le_mul_of_nonneg_right hb₃ (abs_nonneg x₃)
  linarith only [abs_add_le (b₁ * x₁ + b₂ * x₂) (b₃ * x₃), abs_add_le (b₁ * x₁) (b₂ * x₂),
    h1, h2, h3, show W * (|x₁| + |x₂| + |x₃|) = W * |x₁| + W * |x₂| + W * |x₃| by ring]

private lemma ksShiftMat_row_diff_le (v3 tie_wp : Bool) {W wm wp₃ wp₄ wt wp₁ wp₂ ul₁ ul₂ : ℝ}
    (hW : 1 ≤ W) (hwm : |wm| ≤ W) (hwp1 : |wp₁| ≤ W) (hwp3 : |wp₃| ≤ W) (hwp4 : |wp₄| ≤ W)
    {z : Fin 3 → ℝ} (hz : ∀ j, |z j| ≤ 1) (hul₂ : |ul₂| ≤ 1) (k : Fin 3) :
    |(ksShift v3 tie_wp wm wp₃ wp₄ wp₁ ul₁ k +
        ∑ j, ksMat v3 tie_wp wm wp₃ wp₄ wt wp₁ k j * z j) -
     (ksShift v3 tie_wp wm wp₃ wp₄ wp₂ ul₂ k +
        ∑ j, ksMat v3 tie_wp wm wp₃ wp₄ wt wp₂ k j * z j)| ≤
      2 * W * |wp₁ - wp₂| + W * |ul₁ - ul₂| := by
  have row4 {a₁ a₂ b₁ b₂ c₁ c₂ d z₀ z₁ z₂ : ℝ} (haW : |a₁| ≤ W)
      (hz₀ : |z₀| ≤ 1) (hz₁ : |z₁| ≤ 1)
      (had : |a₁ - a₂| ≤ |wp₁ - wp₂|) (hbd : |b₁ - b₂| ≤ |wp₁ - wp₂|)
      (hcd : |c₁ - c₂| ≤ |wp₁ - wp₂|)
      (h2 : |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| ≤ 2 * |wp₁ - wp₂|) :
      |(a₁ * ul₁ + (b₁ * z₀ + c₁ * z₁ + d * z₂)) -
       (a₂ * ul₂ + (b₂ * z₀ + c₂ * z₁ + d * z₂))| ≤
        2 * W * |wp₁ - wp₂| + W * |ul₁ - ul₂| := by
    rw [show a₁ * ul₁ + (b₁ * z₀ + c₁ * z₁ + d * z₂) -
        (a₂ * ul₂ + (b₂ * z₀ + c₂ * z₁ + d * z₂)) =
        a₁ * (ul₁ - ul₂) + ((a₁ - a₂) * ul₂ + (b₁ - b₂) * z₀ + (c₁ - c₂) * z₁) by ring]
    have h0 : |a₁ * (ul₁ - ul₂)| ≤ W * |ul₁ - ul₂| :=
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right haW (abs_nonneg _))
    have h4 : |a₁ - a₂| * |ul₂| + |b₁ - b₂| * |z₀| + |c₁ - c₂| * |z₁| ≤
        2 * W * |wp₁ - wp₂| := by
      have h1 : |a₁ - a₂| * |ul₂| ≤ |a₁ - a₂| := mul_le_of_le_one_right (abs_nonneg _) hul₂
      have h3 : |b₁ - b₂| * |z₀| ≤ |b₁ - b₂| := mul_le_of_le_one_right (abs_nonneg _) hz₀
      have h5 : |c₁ - c₂| * |z₁| ≤ |c₁ - c₂| := mul_le_of_le_one_right (abs_nonneg _) hz₁
      have hw2 : 2 * |wp₁ - wp₂| ≤ 2 * W * |wp₁ - wp₂| := by
        nlinarith [hW, abs_nonneg (wp₁ - wp₂)]
      linarith only [h1, h3, h5, h2, hw2]
    have h5 : |(a₁ - a₂) * ul₂ + (b₁ - b₂) * z₀ + (c₁ - c₂) * z₁| ≤ 2 * W * |wp₁ - wp₂| := by
      have ha1 := abs_mul (a₁ - a₂) ul₂; have hb1 := abs_mul (b₁ - b₂) z₀
      have hc1 := abs_mul (c₁ - c₂) z₁
      linarith only [abs_add_le ((a₁ - a₂) * ul₂ + (b₁ - b₂) * z₀) ((c₁ - c₂) * z₁),
        abs_add_le ((a₁ - a₂) * ul₂) ((b₁ - b₂) * z₀), ha1, hb1, hc1, h4]
    exact (abs_add_le _ _).trans (by linarith only [h0, h5])
  have row2 {a₁ a₂ b₁ b₂ d z₀ z₂ : ℝ} (haW : |a₁| ≤ W) (hz₀ : |z₀| ≤ 1)
      (had : |a₁ - a₂| ≤ |wp₁ - wp₂|) (hbd : |b₁ - b₂| ≤ |wp₁ - wp₂|)
      (h2 : |a₁ - a₂| + |b₁ - b₂| ≤ 2 * |wp₁ - wp₂|) :
      |(a₁ * ul₁ + (b₁ * z₀ + d * z₂)) - (a₂ * ul₂ + (b₂ * z₀ + d * z₂))| ≤
        2 * W * |wp₁ - wp₂| + W * |ul₁ - ul₂| := by
    have h0_nn : 0 ≤ |wp₁ - wp₂| := abs_nonneg _
    simpa only [zero_mul, add_zero] using row4 (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      (c₁ := 0) (c₂ := 0) (d := d) (z₀ := z₀) (z₁ := (0 : ℝ)) (z₂ := z₂) haW hz₀
      (by norm_num) had hbd (by rw [sub_self, abs_zero]; exact h0_nn)
      (by simpa only [sub_self, abs_zero, add_zero] using h2)
  have h0_le : 0 ≤ |wp₁ - wp₂| := abs_nonneg _
  have h1_le : |wp₁ - wp₂| ≤ 2 * |wp₁ - wp₂| := by linarith only [h0_le]
  have h00_le : (0 : ℝ) + 0 ≤ 2 * |wp₁ - wp₂| := by linarith only [h0_le]
  have h12 : |wp₁ - wp₂| + |wp₁ - wp₂| ≤ 2 * |wp₁ - wp₂| := by ring_nf; exact le_rfl
  fin_cases k <;> cases v3 <;> cases tie_wp <;>
    simp only [ksShift, ksMat, Fin.sum_univ_three, Bool.false_eq_true, ite_true, ite_false,
      zero_mul, add_zero, zero_add]
  · simpa [add_comm, add_left_comm, add_assoc] using row4 (d := 0) (z₀ := z 1) (z₁ := z 2)
      (z₂ := 0) hwm (hz 1) (hz 2) (by simp) le_rfl le_rfl (by simpa [zero_add] using h12)
  · simpa [add_comm, add_left_comm, add_assoc] using row4 (d := 0) (z₀ := z 1) (z₁ := z 2)
      (z₂ := 0) hwm (hz 1) (hz 2) (by simp) le_rfl le_rfl (by simpa [zero_add] using h12)
  · exact row2 hwm (hz 1) (by rw [sub_self, abs_zero]; exact h0_le)
      (by rw [sub_self, abs_zero]; exact h0_le) (by simp only [sub_self, abs_zero]; exact h00_le)
  · exact row2 hwm (hz 1) (by rw [sub_self, abs_zero]; exact h0_le) le_rfl
      (by rw [sub_self, abs_zero, zero_add]; exact h1_le)
  · exact row2 hwp3 (hz 0) (by rw [sub_self, abs_zero]; exact h0_le)
      (by rw [sub_self, abs_zero]; exact h0_le) (by simp only [sub_self, abs_zero]; exact h00_le)
  · exact row2 hwp1 (hz 0) le_rfl (by rw [sub_self, abs_zero]; exact h0_le)
      (by rw [sub_self, abs_zero, add_zero]; exact h1_le)
  · exact row2 hwp1 (hz 0) le_rfl (by rw [sub_self, abs_zero]; exact h0_le)
      (by rw [sub_self, abs_zero, add_zero]; exact h1_le)
  · exact row2 hwp1 (hz 0) le_rfl (by rw [sub_self, abs_zero]; exact h0_le)
      (by rw [sub_self, abs_zero, add_zero]; exact h1_le)
  · exact row2 hwp4 (hz 0) (by rw [sub_self, abs_zero]; exact h0_le)
      (by rw [sub_self, abs_zero]; exact h0_le) (by simp only [sub_self, abs_zero]; exact h00_le)
  · exact row2 hwp1 (hz 0) le_rfl (by rw [sub_self, abs_zero]; exact h0_le)
      (by rw [sub_self, abs_zero, add_zero]; exact h1_le)
  · simpa only [add_comm (wt * z 0)] using row2 hwm (hz 1)
      (by rw [sub_self, abs_zero]; exact h0_le) (by rw [sub_self, abs_zero]; exact h0_le)
      (by simp only [sub_self, abs_zero]; exact h00_le)
  · simpa only [add_comm (wt * z 0)] using row2 hwm (hz 1)
      (by rw [sub_self, abs_zero]; exact h0_le) le_rfl
      (by rw [sub_self, abs_zero, zero_add]; exact h1_le)

private lemma eLead_rem_lip (v3 : Bool) {W r wp wm B : ℝ}
    (hwp : |wp| ≤ W) (hwm : |wm| ≤ W) {u₁ u₂ : Fin 3 → ℝ} (hduB : ∀ i, |u₁ i - u₂ i| ≤ B)
    (hu1 : 0 ≤ 1 - u₁ 0 ∧ 1 - u₁ 0 ≤ r ∧ 0 ≤ u₁ 1 ∧ u₁ 1 ≤ r ∧ 0 ≤ u₁ 2 ∧ u₁ 2 ≤ r) :
    |eLead v3 wm wp u₁ - wp| ≤ 3 * W * r ∧
    |eLead v3 wm wp u₁ - eLead v3 wm wp u₂| ≤ 3 * W * B := by
  have hW : 0 ≤ W := (abs_nonneg wp).trans hwp
  have hs_rem : |1 - u₁ 0| + |u₁ 1| + |u₁ 2| ≤ 3 * r := by
    rw [abs_of_nonneg hu1.1, abs_of_nonneg hu1.2.2.1, abs_of_nonneg hu1.2.2.2.2.1]
    linarith only [hu1.2.1, hu1.2.2.2.1, hu1.2.2.2.2.2]
  have hsB : |u₁ 0 - u₂ 0| + |u₁ 1 - u₂ 1| + |u₁ 2 - u₂ 2| ≤ 3 * B := by
    linarith only [hduB 0, hduB 1, hduB 2]
  refine ⟨?_, ?_⟩
  · cases v3 <;> simp only [eLead, Bool.false_eq_true, ite_true, ite_false]
    · rw [show wp * u₁ 0 + wm * (u₁ 1 + u₁ 2) - wp =
          (-wp) * (1 - u₁ 0) + wm * u₁ 1 + wm * u₁ 2 by ring]
      exact (abs3_lin_le (by rwa [abs_neg]) hwm hwm).trans (by nlinarith only [hs_rem, hW])
    · rw [show wp * u₁ 0 + wp * u₁ 2 + wm * u₁ 1 - wp =
          (-wp) * (1 - u₁ 0) + wp * u₁ 2 + wm * u₁ 1 by ring]
      have hs_rem' : |1 - u₁ 0| + |u₁ 2| + |u₁ 1| ≤ 3 * r := by linarith only [hs_rem]
      exact (abs3_lin_le (by rwa [abs_neg]) hwp hwm (x₁ := 1 - u₁ 0) (x₂ := u₁ 2)
        (x₃ := u₁ 1)).trans (by nlinarith only [hs_rem', hW])
  · cases v3 <;> simp only [eLead, Bool.false_eq_true, ite_true, ite_false]
    · rw [show wp * u₁ 0 + wm * (u₁ 1 + u₁ 2) - (wp * u₂ 0 + wm * (u₂ 1 + u₂ 2)) =
          wp * (u₁ 0 - u₂ 0) + wm * (u₁ 1 - u₂ 1) + wm * (u₁ 2 - u₂ 2) by ring]
      exact (abs3_lin_le hwp hwm hwm).trans (by nlinarith only [hsB, hW])
    · rw [show wp * u₁ 0 + wp * u₁ 2 + wm * u₁ 1 - (wp * u₂ 0 + wp * u₂ 2 + wm * u₂ 1) =
          wp * (u₁ 0 - u₂ 0) + wp * (u₁ 2 - u₂ 2) + wm * (u₁ 1 - u₂ 1) by ring]
      have hsB' : |u₁ 0 - u₂ 0| + |u₁ 2 - u₂ 2| + |u₁ 1 - u₂ 1| ≤ 3 * B := by linarith only [hsB]
      exact (abs3_lin_le hwp hwp hwm (x₁ := u₁ 0 - u₂ 0) (x₂ := u₁ 2 - u₂ 2)
        (x₃ := u₁ 1 - u₂ 1)).trans (by nlinarith only [hsB', hW])

private lemma eLead_wp_diff (v3 : Bool) {W r wp₁ wp₂ wm D : ℝ}
    (hwp1 : |wp₁| ≤ W) (hwm : |wm| ≤ W) (hle : wp₁ ≤ wp₂) (hr8 : r ≤ 1 / 8)
    {u₁ u₂ : Fin 3 → ℝ} (hduD : ∀ i, |u₂ i - u₁ i| ≤ D)
    (h3WD : 3 * W * D ≤ (1 / 8) * (wp₂ - wp₁))
    (hu2 : u₂ 0 ∈ Ioo 0 1 ∧ 0 ≤ u₂ 2 ∧ u₂ 2 ≤ r) :
    |eLead v3 wm wp₂ u₂ - eLead v3 wm wp₁ u₁ - (wp₂ - wp₁) * u₂ 0| ≤ (1 / 4) * (wp₂ - wp₁) ∧
    |eLead v3 wm wp₂ u₂ - eLead v3 wm wp₁ u₁| ≤ (5 / 4) * (wp₂ - wp₁) + 3 * W * D := by
  have hW : 0 ≤ W := (abs_nonneg wp₁).trans hwp1
  have hdw : 0 ≤ wp₂ - wp₁ := sub_nonneg.mpr hle
  have h3WD_nn : 0 ≤ 3 * W * D := by
    have := (abs_nonneg (u₂ 0 - u₁ 0)).trans (hduD 0); positivity
  have hsD : |u₂ 0 - u₁ 0| + |u₂ 1 - u₁ 1| + |u₂ 2 - u₁ 2| ≤ 3 * D := by
    linarith only [hduD 0, hduD 1, hduD 2]
  have hb3 : |eLead v3 wm wp₂ u₂ - eLead v3 wm wp₁ u₁ - (wp₂ - wp₁) * u₂ 0| ≤
      (1 / 4) * (wp₂ - wp₁) := by
    cases v3 <;> simp only [eLead, Bool.false_eq_true, ite_true, ite_false]
    · rw [show wp₂ * u₂ 0 + wm * (u₂ 1 + u₂ 2) - (wp₁ * u₁ 0 + wm * (u₁ 1 + u₁ 2)) -
          (wp₂ - wp₁) * u₂ 0 =
          wp₁ * (u₂ 0 - u₁ 0) + wm * (u₂ 1 - u₁ 1) + wm * (u₂ 2 - u₁ 2) by ring]
      have hlin := (abs3_lin_le hwp1 hwm hwm).trans (mul_le_mul_of_nonneg_left hsD hW)
      linarith only [hlin, h3WD, hdw, show W * (3 * D) = 3 * W * D by ring]
    · rw [show wp₂ * u₂ 0 + wp₂ * u₂ 2 + wm * u₂ 1 - (wp₁ * u₁ 0 + wp₁ * u₁ 2 + wm * u₁ 1) -
          (wp₂ - wp₁) * u₂ 0 = (wp₂ - wp₁) * u₂ 2 +
          (wp₁ * (u₂ 0 - u₁ 0) + wp₁ * (u₂ 2 - u₁ 2) + wm * (u₂ 1 - u₁ 1)) by ring]
      have hwr : |(wp₂ - wp₁) * u₂ 2| ≤ (1 / 8) * (wp₂ - wp₁) := by
        rw [abs_mul, abs_of_nonneg hdw, abs_of_nonneg hu2.2.1]
        exact (mul_le_mul_of_nonneg_left (hu2.2.2.trans hr8) hdw).trans_eq (mul_comm _ _)
      have hsD' : |u₂ 0 - u₁ 0| + |u₂ 2 - u₁ 2| + |u₂ 1 - u₁ 1| ≤ 3 * D := by linarith only [hsD]
      have hlin := (abs3_lin_le hwp1 hwp1 hwm (x₁ := u₂ 0 - u₁ 0) (x₂ := u₂ 2 - u₁ 2)
        (x₃ := u₂ 1 - u₁ 1)).trans (mul_le_mul_of_nonneg_left hsD' hW)
      exact (abs_add_le _ _).trans
        (by linarith only [hlin, hwr, h3WD, show W * (3 * D) = 3 * W * D by ring])
  have h0_le : |(wp₂ - wp₁) * u₂ 0| ≤ wp₂ - wp₁ := by
    rw [abs_mul, abs_of_nonneg hdw, abs_of_pos hu2.1.1]; exact mul_le_of_le_one_right hdw hu2.1.2.le
  refine ⟨hb3, ?_⟩
  rw [show eLead v3 wm wp₂ u₂ - eLead v3 wm wp₁ u₁ =
      (wp₂ - wp₁) * u₂ 0 + (eLead v3 wm wp₂ u₂ - eLead v3 wm wp₁ u₁ - (wp₂ - wp₁) * u₂ 0) by ring]
  exact (abs_add_le _ _).trans (by linarith only [h0_le, hb3, h3WD_nn])

private lemma ul_box_bounds {ε ws ul : ℝ} (hε0 : 0 < ε) (hws : 0 < ws) (h16 : 16 * ε < ws)
    (hul : ul ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws))) :
    ul ∈ Ioo 0 1 ∧ |ul| ≤ 2 * (ε / ws) := by
  have hxb := xMinus_bounds hε0 (by linarith only [h16, hε0] : 8 * ε ≤ ws)
  have h16w : ε / ws ≤ 1 / 16 := by rw [div_le_iff₀ hws]; linarith only [h16]
  have hpos_ew : 0 < ε / ws := div_pos hε0 hws
  have hhalf_eq : ε / (2 * ws) = (1 / 2) * (ε / ws) := by ring
  have hsq_le : 4 * (ε / ws) ^ 2 ≤ ε / (2 * ws) := by nlinarith only [h16w, hpos_ew, hhalf_eq]
  have hr0_half : ε / (128 * ws) ≤ ε / (2 * ws) := by gcongr; norm_num
  have hxm_ub : xMinus ε ws + ε / (128 * ws) ≤ 2 * (ε / ws) := by
    linarith only [hxb.2, hsq_le, hr0_half, hhalf_eq]
  have hul_pos : 0 < ul := by linarith only [hxb.1, hul.1, hr0_half, hhalf_eq, hpos_ew]
  have h2ew_lt1 : 2 * (ε / ws) < 1 := by
    rw [show 2 * (ε / ws) = 2 * ε / ws by ring, div_lt_one hws]; linarith only [h16, hε0]
  exact ⟨⟨hul_pos, lt_of_le_of_lt (hul.2.trans hxm_ub) h2ew_lt1⟩,
    abs_le.mpr ⟨by linarith only [hul_pos, hpos_ew], hul.2.trans hxm_ub⟩⟩

private lemma fold4_wpCurve_max {F : ℝ → ℝ → ℝ} {ε θ ws M W r : ℝ}
    (hε0 : 0 < ε) (hws : 0 < ws) (h16 : 16 * ε < ws) (hhalf : ε < 1 / 2)
    (hM_def : M = |θ| + 4) (h3Wr_le1 : 3 * W * r ≤ 1)
    (hg_le : |gFunc ε θ ws (xMinus ε ws)| ≤ |θ| + 1)
    (hF_rem : ∀ {wp ul}, wp ∈ Icc (-M) M →
      ul ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)) →
      |F wp ul - (gFunc ε θ ws ul - wp)| ≤ 3 * W * r)
    (hF_lip_ul : ∀ {wp ul₁ ul₂}, wp ∈ Icc (-M) M →
      ul₁ ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)) →
      ul₂ ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)) →
      |F wp ul₁ - F wp ul₂| ≤ |gFunc ε θ ws ul₁ - gFunc ε θ ws ul₂| + (1 / 4) * |ul₁ - ul₂|)
    (hF_anti_wp : ∀ {ul wp₁ wp₂},
      ul ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)) →
      wp₁ ∈ Icc (-M) M → wp₂ ∈ Icc (-M) M → wp₁ ≤ wp₂ →
      F wp₂ ul - F wp₁ ul ≤ -(1 / 2) * (wp₂ - wp₁))
    (hF_lip_wp : ∀ {ul wp₁ wp₂},
      ul ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)) →
      wp₁ ∈ Icc (-M) M → wp₂ ∈ Icc (-M) M → wp₁ ≤ wp₂ →
      |F wp₂ ul - F wp₁ ul| ≤ (3 / 2) * (wp₂ - wp₁)) :
    let r0 := ε / (128 * ws)
    ∃ wp_sn ul_sn : ℝ, ul_sn ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) ∧
      wp_sn ∈ Icc (-M) M ∧ F wp_sn ul_sn = 0 ∧
      |wp_sn - gFunc ε θ ws (xMinus ε ws)| ≤ 3 * W * r ∧
      ∀ wp ∈ Icc (-M) M, ∀ ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0),
        F wp ul = 0 → wp ≤ wp_sn := by
  classical
  set r0 : ℝ := ε / (128 * ws); have hr0_pos : 0 < r0 := by positivity
  have hwp_root (ul : ℝ) (hul : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :
      ∃! wp, wp ∈ Icc (-M) M ∧ F wp ul = 0 := by
    have hcont_wp : ContinuousOn (fun wp ↦ F wp ul) (Icc (-M) M) := by
      rw [Metric.continuousOn_iff]; intro x hx δ hδ
      refine ⟨δ / 2, half_pos hδ, fun y hy hxy ↦ ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      rcases le_total x y with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
        linarith only [hF_lip_wp hul hx hy hle, hxy, hδ]
      · rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy; rw [abs_sub_comm]
        linarith only [hF_lip_wp hul hy hx hle, hxy, hδ]
    have hg_ul : |gFunc ε θ ws ul| ≤ |θ| + 2 := by
      have hab : |ul - xMinus ε ws| ≤ r0 :=
        abs_le.mpr ⟨by linarith only [hul.1], by linarith only [hul.2]⟩
      have hgb := gFunc_sub_xMinus_bounds (θ := θ) hε0 h16 hab
      have h1 : 0 ≤ gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws ul :=
        (by positivity : 0 ≤ (ws ^ 2 / (4 * ε)) * (ul - xMinus ε ws) ^ 2).trans hgb.1
      have h2 : (ws ^ 2 / ε) * (ul - xMinus ε ws) ^ 2 ≤ 1 := by
        have hsq : (ul - xMinus ε ws) ^ 2 ≤ r0 ^ 2 := by
          rw [← sq_abs (ul - xMinus ε ws)]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
        calc (ws ^ 2 / ε) * (ul - xMinus ε ws) ^ 2 ≤ (ws ^ 2 / ε) * r0 ^ 2 := by gcongr
          _ = ε / 128 ^ 2 := by dsimp [r0]; field_simp [hε0.ne', hws.ne']
          _ ≤ 1 := by linarith only [hhalf]
      have hsub : |gFunc ε θ ws ul - gFunc ε θ ws (xMinus ε ws)| =
          gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws ul := by rw [abs_sub_comm, abs_of_nonneg h1]
      have htri := abs_add_le (gFunc ε θ ws (xMinus ε ws))
        (gFunc ε θ ws ul - gFunc ε θ ws (xMinus ε ws))
      rw [add_sub_cancel, hsub] at htri; linarith only [htri, hg_le, hgb.2.1, h2]
    have hM_nn : -M ≤ M := by rw [hM_def]; linarith only [abs_nonneg θ]
    have hFl : 0 ≤ F (-M) ul := by
      have hrm := (abs_le.mp (hF_rem ⟨le_rfl, hM_nn⟩ hul)).1
      linarith only [hrm, neg_le_abs (gFunc ε θ ws ul), hg_ul, hM_def, h3Wr_le1]
    have hFr : F M ul ≤ 0 := by
      have hrm := (abs_le.mp (hF_rem ⟨hM_nn, le_rfl⟩ hul)).2
      linarith only [hrm, le_abs_self (gFunc ε θ ws ul), hg_ul, hM_def, h3Wr_le1]
    obtain ⟨wp, hwpM, hF0⟩ := intermediate_value_Icc' hM_nn hcont_wp ⟨hFr, hFl⟩
    refine ⟨wp, ⟨hwpM, hF0⟩, fun wp' hwp' ↦ ?_⟩
    rcases lt_trichotomy wp' wp with hlt | rfl | hgt
    · linarith only [hF_anti_wp hul hwp'.1 hwpM hlt.le, hF0, hwp'.2, hlt]
    · rfl
    · linarith only [hF_anti_wp hul hwpM hwp'.1 hgt.le, hF0, hwp'.2, hgt]
  let wpCurve (ul : ℝ) : ℝ :=
    if h : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) then (hwp_root ul h).choose else 0
  have hwpC_spec (ul : ℝ) (hul : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :
      wpCurve ul ∈ Icc (-M) M ∧ F (wpCurve ul) ul = 0 ∧
      |wpCurve ul - gFunc ε θ ws ul| ≤ 3 * W * r := by
    have hs := (hwp_root ul hul).choose_spec.1
    rw [← show wpCurve ul = (hwp_root ul hul).choose from dite_eq_left hul] at hs
    have hrem := hF_rem hs.1 hul; rw [hs.2, zero_sub, abs_neg, abs_sub_comm] at hrem
    exact ⟨hs.1, hs.2, hrem⟩
  have hcont_wpC : ContinuousOn wpCurve (Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) := by
    have hcont_g := (continuousOn_gFunc ε θ ws).mono fun _ hx ↦ (ul_box_bounds hε0 hws h16 hx).1
    rw [Metric.continuousOn_iff] at hcont_g ⊢; intro ul hul δ hδ
    obtain ⟨δ₁, hδ₁, hg_δ⟩ := hcont_g ul hul (δ / 4) (by positivity)
    refine ⟨min δ₁ (δ / 4), lt_min hδ₁ (by positivity), fun ul' hul' hdist ↦ ?_⟩
    have hd_g := hg_δ ul' hul' (lt_of_lt_of_le hdist (min_le_left _ _))
    have hd_u' : |ul' - ul| < δ / 4 := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_right _ _)
    rw [Real.dist_eq] at hd_g ⊢
    have hs1 := hwpC_spec ul' hul'; have hs2 := hwpC_spec ul hul
    have hanti : (1 / 2) * |wpCurve ul' - wpCurve ul| ≤
        |F (wpCurve ul') ul - F (wpCurve ul) ul| := by
      rcases le_total (wpCurve ul') (wpCurve ul) with hle | hge
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith only [hF_anti_wp hul hs1.1 hs2.1 hle,
          neg_le_abs (F (wpCurve ul) ul - F (wpCurve ul') ul),
          abs_sub_comm (F (wpCurve ul') ul) (F (wpCurve ul) ul)]
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        linarith only [hF_anti_wp hul hs2.1 hs1.1 hge,
          neg_le_abs (F (wpCurve ul') ul - F (wpCurve ul) ul)]
    have hFl := hF_lip_ul hs1.1 hul' hul
    rw [hs1.2.1, zero_sub, abs_neg] at hFl; rw [hs2.2.1, sub_zero] at hanti
    linarith only [hanti, hFl, hd_g, hd_u', hδ]
  have hxm_mem : xMinus ε ws ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) :=
    ⟨by linarith only [hr0_pos], by linarith only [hr0_pos]⟩
  obtain ⟨ul_sn, hul_sn_mem, hul_sn_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨xMinus ε ws, hxm_mem⟩ hcont_wpC
  have hsn_sp := hwpC_spec ul_sn hul_sn_mem
  have hwp_sn_g : |wpCurve ul_sn - gFunc ε θ ws (xMinus ε ws)| ≤ 3 * W * r := by
    have h2 : gFunc ε θ ws ul_sn ≤ gFunc ε θ ws (xMinus ε ws) := by
      have hab : |ul_sn - xMinus ε ws| ≤ r0 :=
        abs_le.mpr ⟨by linarith only [hul_sn_mem.1], by linarith only [hul_sn_mem.2]⟩
      linarith only [(gFunc_sub_xMinus_bounds (θ := θ) hε0 h16 hab).1,
        show 0 ≤ (ws ^ 2 / (4 * ε)) * (ul_sn - xMinus ε ws) ^ 2 by positivity]
    have hxm_rem := (abs_le.mp (hwpC_spec (xMinus ε ws) hxm_mem).2.2).1
    have hmax : wpCurve (xMinus ε ws) ≤ wpCurve ul_sn := hul_sn_max hxm_mem
    exact abs_le.mpr ⟨by linarith only [hmax, hxm_rem],
      by linarith only [h2, (abs_le.mp hsn_sp.2.2).2]⟩
  refine ⟨wpCurve ul_sn, ul_sn, hul_sn_mem, hsn_sp.1, hsn_sp.2.1, hwp_sn_g,
    fun wp hwp ul hul hF ↦ ?_⟩
  exact ((show wpCurve ul = (hwp_root ul hul).choose from dite_eq_left hul) ▸
    (hwp_root ul hul).choose_spec.2 wp ⟨hwp, hF⟩) ▸ hul_sn_max hul

private lemma fold4_quad_branches {F_wp : ℝ → ℝ} {ε ws η K_err C ul_sn : ℝ}
    (hε0 : 0 < ε) (hws : 0 < ws) (h16 : 16 * ε < ws) (hη0 : 0 < η) (hη_lt : η < ε)
    (hK_ge1 : 1 ≤ K_err) (hK_pos : 0 < K_err)
    (hC_def : C = (16 * K_err + 194) / ws + 24 / ws ^ 2 + 1)
    (hul_sn : ul_sn ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)))
    (hcont : ContinuousOn F_wp (Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws))))
    (happrox : ∀ ul ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)),
      |F_wp ul - (η - (ws ^ 2 / (2 * ε)) * (ul - xMinus ε ws) ^ 2)| ≤
        K_err * ε ^ 3 + 2 * ws * (ul - xMinus ε ws) ^ 2 +
          16 * (ws ^ 3 / ε ^ 2) * |ul - xMinus ε ws| ^ 3)
    (hleft : F_wp (xMinus ε ws - ε / (128 * ws)) < 0)
    (hright : F_wp (xMinus ε ws + ε / (128 * ws)) < 0) (hsn_pos : 0 < F_wp ul_sn) :
    let r0 := ε / (128 * ws)
    ∃ ul_p ul_m : ℝ, ul_p ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) ∧
      ul_m ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) ∧ ul_m < ul_p ∧
      F_wp ul_p = 0 ∧ F_wp ul_m = 0 ∧
      |ul_p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
      |ul_m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) := by
  set r0 : ℝ := ε / (128 * ws); have hr0_pos : 0 < r0 := by positivity
  have hxm_mem : xMinus ε ws ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) :=
    ⟨by linarith only [hr0_pos], by linarith only [hr0_pos]⟩
  have hquad (ul : ℝ) (hul : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) (hFul : F_wp ul = 0) :
      (ul - xMinus ε ws) ^ 2 ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3) := by
    have happ := happrox ul hul; rw [hFul, zero_sub, abs_neg] at happ
    have hΔ : |ul - xMinus ε ws| ≤ r0 :=
      abs_le.mpr ⟨by linarith only [hul.1], by linarith only [hul.2]⟩
    have h2ws : 2 * ws * (ul - xMinus ε ws) ^ 2 ≤ (ws ^ 2 / (8 * ε)) * (ul - xMinus ε ws) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by rw [le_div_iff₀ (by positivity)]; nlinarith only [h16, hws]) (sq_nonneg _)
    have h16ws : 16 * (ws ^ 3 / ε ^ 2) * |ul - xMinus ε ws| ^ 3 ≤
        (ws ^ 2 / (8 * ε)) * (ul - xMinus ε ws) ^ 2 := calc
      16 * (ws ^ 3 / ε ^ 2) * |ul - xMinus ε ws| ^ 3
          = (16 * (ws ^ 3 / ε ^ 2) * |ul - xMinus ε ws|) * (ul - xMinus ε ws) ^ 2 := by
            rw [pow_succ, ← sq_abs (ul - xMinus ε ws)]; ring
      _ ≤ (16 * (ws ^ 3 / ε ^ 2) * r0) * (ul - xMinus ε ws) ^ 2 := by gcongr
      _ = (ws ^ 2 / (8 * ε)) * (ul - xMinus ε ws) ^ 2 := by
          dsimp [r0]; field_simp [hε0.ne', hws.ne']; ring
    have hq : (ws ^ 2 / (4 * ε)) * (ul - xMinus ε ws) ^ 2 ≤ η + K_err * ε ^ 3 := by
      linarith only [(abs_le.mp happ).1, h2ws, h16ws,
        show ws ^ 2 / (2 * ε) * (ul - xMinus ε ws) ^ 2 - ws ^ 2 / (8 * ε) * (ul - xMinus ε ws) ^ 2 -
          ws ^ 2 / (8 * ε) * (ul - xMinus ε ws) ^ 2 =
          ws ^ 2 / (4 * ε) * (ul - xMinus ε ws) ^ 2 by ring]
    calc (ul - xMinus ε ws) ^ 2
        = (4 * ε / ws ^ 2) * ((ws ^ 2 / (4 * ε)) * (ul - xMinus ε ws) ^ 2) := by
            field_simp [hε0.ne', hws.ne']
      _ ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3) := by gcongr
  have hxm_err : |xMinus ε ws - ε / ws| ≤ (4 / ws ^ 2) * ε ^ 2 := by
    have hxb := xMinus_bounds hε0 (by linarith only [h16, hε0] : 8 * ε ≤ ws)
    rw [abs_of_pos (sub_pos.mpr hxb.1)]
    linarith only [hxb.2, show 4 * (ε / ws) ^ 2 = (4 / ws ^ 2) * ε ^ 2 by ring]
  by_cases hcase : η ≤ 2 * K_err * ε ^ 3
  · obtain ⟨ul_m, hum, hFm⟩ := intermediate_value_Icc hul_sn.1
      (hcont.mono (Icc_subset_Icc le_rfl hul_sn.2)) ⟨hleft.le, hsn_pos.le⟩
    obtain ⟨ul_p, hup, hFp⟩ := intermediate_value_Icc' hul_sn.2
      (hcont.mono (Icc_subset_Icc hul_sn.1 le_rfl)) ⟨hright.le, hsn_pos.le⟩
    have hmm : ul_m ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) := ⟨hum.1, hum.2.trans hul_sn.2⟩
    have hpm : ul_p ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) := ⟨hul_sn.1.trans hup.1, hup.2⟩
    have hlt : ul_m < ul_p :=
      (lt_of_le_of_ne hum.2 fun h ↦ by rw [h] at hFm; linarith only [hFm, hsn_pos]).trans
      (lt_of_le_of_ne hup.1 fun h ↦ by rw [← h] at hFp; linarith only [hFp, hsn_pos])
    have hC1 : (14 * K_err + 2) / ws + 4 / ws ^ 2 ≤ C := by
      rw [hC_def]; linarith only [show (14 * K_err + 2) / ws ≤ (16 * K_err + 194) / ws by
        gcongr <;> linarith only [hK_pos], show (4 : ℝ) / ws ^ 2 ≤ 24 / ws ^ 2 by gcongr; norm_num]
    obtain ⟨hEp, hEm⟩ := smoothBifurcation_error_of_eta_le_cubed hε0 hws hη0 hK_pos hcase
      (hquad ul_p hpm hFp) (hquad ul_m hmm hFm) hxm_err hC1
    exact ⟨ul_p, ul_m, hpm, hmm, hlt, hFp, hFm, hEp, hEm⟩
  · push Not at hcase
    have hxm_pos : 0 < F_wp (xMinus ε ws) := by
      have happ := happrox (xMinus ε ws) hxm_mem
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        abs_zero, add_zero, sub_zero] at happ
      linarith only [(abs_le.mp happ).1, hcase, mul_pos hK_pos (pow_pos hε0 3)]
    obtain ⟨ul_m, hum, hFm⟩ := intermediate_value_Icc hxm_mem.1
      (hcont.mono (Icc_subset_Icc le_rfl hxm_mem.2)) ⟨hleft.le, hxm_pos.le⟩
    obtain ⟨ul_p, hup, hFp⟩ := intermediate_value_Icc' hxm_mem.2
      (hcont.mono (Icc_subset_Icc hxm_mem.1 le_rfl)) ⟨hright.le, hxm_pos.le⟩
    have hmm : ul_m ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) := ⟨hum.1, hum.2.trans hxm_mem.2⟩
    have hpm : ul_p ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) := ⟨hxm_mem.1.trans hup.1, hup.2⟩
    have hm_xm : ul_m < xMinus ε ws :=
      lt_of_le_of_ne hum.2 fun h ↦ by rw [h] at hFm; linarith only [hFm, hxm_pos]
    have hxm_p : xMinus ε ws < ul_p :=
      lt_of_le_of_ne hup.1 fun h ↦ by rw [← h] at hFp; linarith only [hFp, hxm_pos]
    have happ_p := happrox ul_p hpm; rw [hFp, zero_sub, abs_neg] at happ_p
    have happ_m := happrox ul_m hmm; rw [hFm, zero_sub, abs_neg] at happ_m
    have hC2 : ((K_err + 192) / ws + 20 / ws ^ 2) + 4 / ws ^ 2 ≤ C := by
      rw [hC_def]; linarith only [show (K_err + 192) / ws ≤ (16 * K_err + 194) / ws by
          gcongr <;> [linarith only [hK_pos]; norm_num],
        show (20 : ℝ) / ws ^ 2 + 4 / ws ^ 2 = 24 / ws ^ 2 by ring]
    obtain ⟨hEp, hEm⟩ := smoothBifurcation_error_of_eta_gt_cubed hε0 hws hη0 hη_lt hK_ge1 hcase
      hxm_p hm_xm (hquad ul_p hpm hFp) (hquad ul_m hmm hFm) happ_p happ_m hxm_err hC2
    exact ⟨ul_p, ul_m, hpm, hmm, hm_xm.trans hxm_p, hFp, hFm, hEp, hEm⟩

private def Ks4UnfoldProp (v3 tie_wp : Bool) (θ ws wm wp₃ wp₄ wt d C c C_sn : ℝ)
    (wpSN : ℝ → ℝ) (ε : ℝ) : Prop :=
  let r := Real.exp (-d / ε); let r0 := ε / (128 * ws)
  let wp₃e := fun wp : ℝ ↦ if tie_wp then wp else wp₃
  let wp₄e := fun wp : ℝ ↦ if tie_wp then wp else wp₄
  |wpSN ε - smoothSaddleNodeWp θ ws wm ε| ≤ C_sn * r ∧
  (∀ wp ∈ Ioo (wpSN ε) (|θ| + 3), ∀ J : Fin 4 → ℝ, (∀ i, J i ∈ Ioo 0 1) →
    (if v3 then J 0 ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) ∧
      1 - J 2 ≤ r ∧ J 1 ≤ r ∧ J 3 ≤ r
    else J 1 ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) ∧
      1 - J 0 ≤ r ∧ J 2 ≤ r ∧ J 3 ≤ r) →
    kirkSilberField ε θ ws wm wp (wp₃e wp) (wp₄e wp) wt J ≠ 0) ∧
  ∀ η ∈ Ioo (0 : ℝ) (c * ε), ∃ Jp Jm : Fin 4 → ℝ,
    (∀ i, Jp i ∈ Ioo 0 1) ∧ (∀ i, Jm i ∈ Ioo 0 1) ∧ Jp ≠ Jm ∧
    kirkSilberField ε θ ws wm (wpSN ε - η) (wp₃e (wpSN ε - η)) (wp₄e (wpSN ε - η)) wt Jp = 0 ∧
    kirkSilberField ε θ ws wm (wpSN ε - η) (wp₃e (wpSN ε - η)) (wp₄e (wpSN ε - η)) wt Jm = 0 ∧
    if v3 then
      |Jp 0 - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
      |Jm 0 - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
      1 - Jp 2 ≤ r ∧ Jp 1 ≤ r ∧ Jp 3 ≤ r ∧ 1 - Jm 2 ≤ r ∧ Jm 1 ≤ r ∧ Jm 3 ≤ r
    else
      |Jp 1 - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
      |Jm 1 - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
      1 - Jp 0 ≤ r ∧ Jp 2 ≤ r ∧ Jp 3 ≤ r ∧ 1 - Jm 0 ≤ r ∧ Jm 2 ≤ r ∧ Jm 3 ≤ r

private lemma fold4_step_fixed (v3 tie_wp : Bool) {ε θ ws wm wp₃ wp₄ wt d M W c C_sn K_err C : ℝ}
    (hε0 : 0 < ε) (hws : 0 < ws) (h16 : 16 * ε < ws) (hhalf : ε < 1 / 2)
    (hM_def : M = |θ| + 4) (hW_def : W = M + |wm| + |wp₃| + |wp₄| + |wt| + 1)
    (hc_def : c = 1 / (8 * 128 ^ 2)) (hCsn_def : C_sn = 4 * (|wm| + 1) + 3 * W + 1)
    (hK_def : K_err = 6 * W + 1) (hC_def : C = (16 * K_err + 194) / ws + 24 / ws ^ 2 + 1)
    (hdu : 2 * (ε / ws) * W ≤ d) (hexp4 : Real.exp (-d / ε) ≤ ε ^ 4)
    (hlip_b : (4 * Real.exp (-d / ε) / ε) * (6 * W ^ 2) ≤ 1 / 8)
    (hK2 : K_err * ε ^ 3 ≤ ε / (32 * 128 ^ 2))
    (hws_t : 2 * ws * (ε / (128 * ws)) ^ 2 ≤ ε / (32 * 128 ^ 2))
    (hg_le : |gFunc ε θ ws (xMinus ε ws)| ≤ |θ| + 1)
    (hsn2d_diff : |smoothSaddleNodeWp θ ws wm ε - gFunc ε θ ws (xMinus ε ws)| ≤
      4 * (|wm| + 1) * Real.exp (-d / ε))
    (hout : Outer3Spec ![true, false, false] (if v3 then ![0, wm, wt] else ![0, wm, wm])
      ε θ ws d W) :
    ∃ wp_sn : ℝ, Ks4UnfoldProp v3 tie_wp θ ws wm wp₃ wp₄ wt d C c C_sn (fun _ ↦ wp_sn) ε := by
  classical
  set r : ℝ := Real.exp (-d / ε); set r0 : ℝ := ε / (128 * ws)
  have hr_pos : 0 < r := Real.exp_pos _; have hr0_pos : 0 < r0 := by positivity
  have hM0 : 0 ≤ M := by rw [hM_def]; positivity
  have hW_ge1 : 1 ≤ W := by
    rw [hW_def, hM_def]
    linarith only [abs_nonneg θ, abs_nonneg wm, abs_nonneg wp₃, abs_nonneg wp₄, abs_nonneg wt]
  have hW_pos : 0 < W := by linarith only [hW_ge1]
  have hwm_W : |wm| ≤ W := by
    rw [hW_def]; linarith only [hM0, abs_nonneg wp₃, abs_nonneg wp₄, abs_nonneg wt]
  have hwp3_W : |wp₃| ≤ W := by
    rw [hW_def]; linarith only [hM0, abs_nonneg wm, abs_nonneg wp₄, abs_nonneg wt]
  have hwp4_W : |wp₄| ≤ W := by
    rw [hW_def]; linarith only [hM0, abs_nonneg wm, abs_nonneg wp₃, abs_nonneg wt]
  have hwt_W : |wt| ≤ W := by
    rw [hW_def]; linarith only [hM0, abs_nonneg wm, abs_nonneg wp₃, abs_nonneg wp₄]
  have hwp_W {wp : ℝ} (hwp : wp ∈ Icc (-M) M) : |wp| ≤ W := by
    rw [hW_def]
    linarith only [abs_le.mpr hwp, abs_nonneg wm, abs_nonneg wp₃, abs_nonneg wp₄, abs_nonneg wt]
  have h3Wr_le1 : 3 * W * r ≤ 1 := by
    have h4e : 1 ≤ 4 / ε := by rw [one_le_div hε0]; linarith only [hhalf]
    have hl : (4 / ε) * (3 * W * r) ≤ 1 / 8 := by
      rw [show (4 / ε) * (3 * W * r) = (4 * r / ε) * (3 * W) by ring]
      exact (mul_le_mul_of_nonneg_left (by nlinarith only [hW_ge1] : 3 * W ≤ 6 * W ^ 2)
        (by positivity)).trans hlip_b
    exact (le_mul_of_one_le_left (by positivity) h4e).trans (hl.trans (by norm_num))
  have h6W_lip : ∀ δ ≥ 0, 3 * W * ((4 * r / ε) * (2 * W * δ)) ≤ (1 / 8) * δ := fun δ hδ ↦ by
    rw [show 3 * W * ((4 * r / ε) * (2 * W * δ)) = ((4 * r / ε) * (6 * W ^ 2)) * δ by ring]
    exact mul_le_mul_of_nonneg_right hlip_b hδ
  have hul_bounds {ul : ℝ} (hul : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :=
    ul_box_bounds hε0 hws h16 hul
  have hsys_ok {wp ul : ℝ} (hwp : wp ∈ Icc (-M) M)
      (hul : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :
      (∀ i, |ksShift v3 tie_wp wm wp₃ wp₄ wp ul i +
        ∑ j, ksMat v3 tie_wp wm wp₃ wp₄ wt wp i j * uCorner ![true, false, false] j -
        (if v3 then ![0, wm, wt] else ![0, wm, wm]) i| ≤ d) ∧
      ∀ i j, |ksMat v3 tie_wp wm wp₃ wp₄ wt wp i j| ≤ W := by
    have hmul (a : ℝ) (ha : |a| ≤ W) : |a * ul| ≤ d := (abs_mul a ul).trans_le
      ((mul_le_mul ha (hul_bounds hul).2 (abs_nonneg ul) hW_pos.le).trans
        (by linarith only [hdu, show W * (2 * (ε / ws)) = 2 * (ε / ws) * W by ring]))
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> cases v3 <;> cases tie_wp <;>
        simp only [ksShift, ksMat, uCorner, Fin.sum_univ_three, Fin.isValue, Bool.false_eq_true,
          ite_true, ite_false, mul_one, mul_zero, add_zero, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two] <;>
        first | simpa using hmul wm hwm_W | simpa using hmul wp₃ hwp3_W |
          simpa using hmul wp₄ hwp4_W | simpa using hmul wp (hwp_W hwp)
    · fin_cases i <;> fin_cases j <;> cases v3 <;> cases tie_wp <;>
        simp only [ksMat, Bool.false_eq_true, ite_true, ite_false] <;>
        first | exact by simpa using hW_pos.le | exact hwm_W | exact hwp3_W |
          exact hwp4_W | exact hwt_W | exact hwp_W hwp
  let uSol (wp ul : ℝ) : Fin 3 → ℝ :=
    if h : wp ∈ Icc (-M) M ∧ ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) then
      (hout.2.1 (ksShift v3 tie_wp wm wp₃ wp₄ wp ul) (ksMat v3 tie_wp wm wp₃ wp₄ wt wp)
        (hsys_ok h.1 h.2).1 (hsys_ok h.1 h.2).2).choose
    else 0
  have huSol_spec {wp ul : ℝ} (hwp : wp ∈ Icc (-M) M)
      (hul : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :
      (∀ i, uSol wp ul i ∈ Ioo 0 1) ∧ uSol wp ul ∈ cornerBox ![true, false, false] r ∧
      (∀ i, gFunc ε θ ws (uSol wp ul i) = ksShift v3 tie_wp wm wp₃ wp₄ wp ul i +
        ∑ j, ksMat v3 tie_wp wm wp₃ wp₄ wt wp i j * uSol wp ul j) ∧
      1 - uSol wp ul 0 ≤ r ∧ uSol wp ul 1 ≤ r ∧ uSol wp ul 2 ≤ r := by
    have hs := (hout.2.1 _ _ (hsys_ok hwp hul).1 (hsys_ok hwp hul).2).choose_spec.1
    rw [← show uSol wp ul = _ from dite_eq_left ⟨hwp, hul⟩] at hs
    exact ⟨hs.1, hs.2.1, hs.2.2, (cornerBox_apply hs.2.1 0).1, (cornerBox_apply hs.2.1 1).2,
      (cornerBox_apply hs.2.1 2).2⟩
  let F (wp ul : ℝ) : ℝ := gFunc ε θ ws ul - eLead v3 wm wp (uSol wp ul)
  have huSol_lip {wp₁ wp₂ ul₁ ul₂ : ℝ} (hw1 : wp₁ ∈ Icc (-M) M) (hw2 : wp₂ ∈ Icc (-M) M)
      (hu1 : ul₁ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0))
      (hu2 : ul₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :
      ∀ i, |uSol wp₁ ul₁ i - uSol wp₂ ul₂ i| ≤
        (4 * r / ε) * (2 * W * |wp₁ - wp₂| + W * |ul₁ - ul₂|) := fun i ↦ by
    have hs1 := huSol_spec hw1 hu1; have hs2 := huSol_spec hw2 hu2
    have hok1 := hsys_ok hw1 hu1; have hok2 := hsys_ok hw2 hu2
    exact hout.2.2 _ _ _ _ _ _ (2 * W * |wp₁ - wp₂| + W * |ul₁ - ul₂|)
      hok1.1 hok1.2 hok2.1 hok2.2 hs1.1 hs1.2.1 hs1.2.2.1 hs2.1 hs2.2.1 hs2.2.2.1
      (fun k ↦ ksShiftMat_row_diff_le v3 tie_wp hW_ge1 hwm_W (hwp_W hw1) hwp3_W hwp4_W
        (fun j ↦ abs_le.mpr ⟨by linarith only [(hs2.1 j).1], by linarith only [(hs2.1 j).2]⟩)
        (abs_le.mpr ⟨by linarith only [(hul_bounds hu2).1.1],
          by linarith only [(hul_bounds hu2).1.2]⟩) k) i
  have hF_rem {wp ul : ℝ} (hwp : wp ∈ Icc (-M) M)
      (hul : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :
      |F wp ul - (gFunc ε θ ws ul - wp)| ≤ 3 * W * r := by
    have hs := huSol_spec hwp hul
    have hb := (eLead_rem_lip v3 (hwp_W hwp) hwm_W
      (fun i ↦ by rw [sub_self, abs_zero])
      ⟨sub_nonneg.mpr (hs.1 0).2.le, hs.2.2.2.1, (hs.1 1).1.le, hs.2.2.2.2.1,
        (hs.1 2).1.le, hs.2.2.2.2.2⟩).1
    dsimp only [F]; rwa [show gFunc ε θ ws ul - eLead v3 wm wp (uSol wp ul) -
      (gFunc ε θ ws ul - wp) = -(eLead v3 wm wp (uSol wp ul) - wp) by ring, abs_neg]
  have hF_lip_ul {wp ul₁ ul₂ : ℝ} (hwp : wp ∈ Icc (-M) M)
      (hu1 : ul₁ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0))
      (hu2 : ul₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :
      |F wp ul₁ - F wp ul₂| ≤ |gFunc ε θ ws ul₁ - gFunc ε θ ws ul₂| + (1 / 4) * |ul₁ - ul₂| := by
    have hs1 := huSol_spec hwp hu1
    have hdu (i : Fin 3) : |uSol wp ul₁ i - uSol wp ul₂ i| ≤ (4 * r / ε) * (W * |ul₁ - ul₂|) := by
      simpa [sub_self, abs_zero, mul_zero, zero_add] using huSol_lip hwp hwp hu1 hu2 i
    have hb := (eLead_rem_lip v3 (hwp_W hwp) hwm_W hdu
      ⟨sub_nonneg.mpr (hs1.1 0).2.le, hs1.2.2.2.1, (hs1.1 1).1.le, hs1.2.2.2.2.1,
        (hs1.1 2).1.le, hs1.2.2.2.2.2⟩).2
    have h3W : 3 * W * ((4 * r / ε) * (W * |ul₁ - ul₂|)) ≤ (1 / 4) * |ul₁ - ul₂| := by
      have h0 : 0 ≤ 3 * W * ((4 * r / ε) * (W * |ul₁ - ul₂|)) := by positivity
      linarith only [h6W_lip |ul₁ - ul₂| (abs_nonneg _), h0,
        show 3 * W * ((4 * r / ε) * (2 * W * |ul₁ - ul₂|)) =
          2 * (3 * W * ((4 * r / ε) * (W * |ul₁ - ul₂|))) by ring]
    rw [show F wp ul₁ - F wp ul₂ = (gFunc ε θ ws ul₁ - gFunc ε θ ws ul₂) -
      (eLead v3 wm wp (uSol wp ul₁) - eLead v3 wm wp (uSol wp ul₂)) by dsimp only [F]; ring]
    exact (abs_sub _ _).trans (by linarith only [hb, h3W])
  have hF_wp_diff {ul wp₁ wp₂ : ℝ} (hul : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0))
      (hw1 : wp₁ ∈ Icc (-M) M) (hw2 : wp₂ ∈ Icc (-M) M) (hle : wp₁ ≤ wp₂) :
      F wp₂ ul - F wp₁ ul ≤ -(1 / 2) * (wp₂ - wp₁) ∧
      |F wp₂ ul - F wp₁ ul| ≤ (3 / 2) * (wp₂ - wp₁) := by
    have hs2 := huSol_spec hw2 hul
    have hdu (i : Fin 3) :
        |uSol wp₂ ul i - uSol wp₁ ul i| ≤ (4 * r / ε) * (2 * W * (wp₂ - wp₁)) := by
      simpa [sub_self, abs_zero, mul_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr hle)] using
        huSol_lip hw2 hw1 hul hul i
    have h3WD := h6W_lip _ (sub_nonneg.mpr hle)
    have hed := eLead_wp_diff v3 (hwp_W hw1) hwm_W hle hout.1 hdu h3WD
      ⟨hs2.1 0, (hs2.1 2).1.le, hs2.2.2.2.2.2⟩
    have hr8 : r ≤ 1 / 8 := hout.1
    have h34_le : (3 / 4 : ℝ) ≤ uSol wp₂ ul 0 := by linarith only [hs2.2.2.2.1, hr8]
    have hmul_34 : (3 / 4) * (wp₂ - wp₁) ≤ (wp₂ - wp₁) * uSol wp₂ ul 0 :=
      (mul_le_mul_of_nonneg_right h34_le (sub_nonneg.mpr hle)).trans_eq (mul_comm _ _)
    have hdw_nn : 0 ≤ wp₂ - wp₁ := sub_nonneg.mpr hle
    rw [show F wp₂ ul - F wp₁ ul =
      -(eLead v3 wm wp₂ (uSol wp₂ ul) - eLead v3 wm wp₁ (uSol wp₁ ul)) by dsimp only [F]; ring]
    exact ⟨by linarith only [(abs_le.mp hed.1).1, hmul_34],
      by rw [abs_neg]; linarith only [hed.2, h3WD, hdw_nn]⟩
  obtain ⟨wp_sn, ul_sn, hul_sn_mem, hsn_M, hsn_F, hwp_sn_g, hsn_max⟩ :=
    fold4_wpCurve_max hε0 hws h16 hhalf hM_def h3Wr_le1 hg_le hF_rem hF_lip_ul
      (fun {ul wp₁ wp₂} hul hw1 hw2 hle ↦ (hF_wp_diff hul hw1 hw2 hle).1)
      (fun {ul wp₁ wp₂} hul hw1 hw2 hle ↦ (hF_wp_diff hul hw1 hw2 hle).2)
  have hwp_sn_2d : |wp_sn - smoothSaddleNodeWp θ ws wm ε| ≤ C_sn * r := by
    have htri := abs_sub (wp_sn - gFunc ε θ ws (xMinus ε ws))
      (smoothSaddleNodeWp θ ws wm ε - gFunc ε θ ws (xMinus ε ws))
    rw [sub_sub_sub_cancel_right] at htri; rw [hCsn_def]
    linarith only [htri, hwp_sn_g, hsn2d_diff, hr_pos]
  have hno_above : ∀ wp ∈ Ioo wp_sn (|θ| + 3), ∀ J : Fin 4 → ℝ, (∀ i, J i ∈ Ioo 0 1) →
      (if v3 then J 0 ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) ∧ 1 - J 2 ≤ r ∧ J 1 ≤ r ∧ J 3 ≤ r
      else J 1 ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) ∧ 1 - J 0 ≤ r ∧ J 2 ≤ r ∧ J 3 ≤ r) →
      kirkSilberField ε θ ws wm wp (if tie_wp then wp else wp₃)
        (if tie_wp then wp else wp₄) wt J ≠ 0 :=
    fun wp hwp J hJ01 hJbox heq ↦ by
      have hwp_M : wp ∈ Icc (-M) M := by
        have h1 : -(|θ| + 3) ≤ wp_sn := by
          linarith only [(abs_le.mp hwp_sn_g).1, neg_le_abs (gFunc ε θ ws (xMinus ε ws)),
            hg_le, h3Wr_le1]
        rw [hM_def]; exact ⟨by linarith only [hwp.1, h1], by linarith only [hwp.2]⟩
      have hnull := (kirkSilberField_eq_zero_iff_nullclines hε0.ne' hJ01).mp heq
      let ul := if v3 then J 0 else J 1
      let uJ : Fin 3 → ℝ := if v3 then vec3 (J 2) (J 1) (J 3) else vec3 (J 0) (J 2) (J 3)
      have hul_mem : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) := by
        cases hv : v3 <;> simp only [ul, hv, Bool.false_eq_true, ite_true, ite_false] at hJbox ⊢ <;>
          exact hJbox.1
      have huJ_01 (i : Fin 3) : uJ i ∈ Ioo 0 1 := by
        cases hv : v3 <;> fin_cases i <;> simp [uJ, vec3, hv, hJ01 0, hJ01 1, hJ01 2, hJ01 3]
      have huJ_box : uJ ∈ cornerBox ![true, false, false] r := by
        have hm (a b c : ℝ) (ha : 1 - r ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ r)
            (hc : 0 ≤ c ∧ c ≤ r) : vec3 a b c ∈ cornerBox ![true, false, false] r := by
          intro i _
          fin_cases i
          · simpa [cornerBox, vec3] using ha
          · simpa [cornerBox, vec3] using hb
          · simpa [cornerBox, vec3] using hc
        dsimp only [uJ]
        cases hv : v3 <;> simp only [hv, Bool.false_eq_true, ite_true, ite_false] at hJbox ⊢
        · exact hm (J 0) (J 2) (J 3) ⟨by linarith only [hJbox.2.1], (hJ01 0).2.le⟩
            ⟨(hJ01 2).1.le, hJbox.2.2.1⟩ ⟨(hJ01 3).1.le, hJbox.2.2.2⟩
        · exact hm (J 2) (J 1) (J 3) ⟨by linarith only [hJbox.2.1], (hJ01 2).2.le⟩
            ⟨(hJ01 1).1.le, hJbox.2.2.1⟩ ⟨(hJ01 3).1.le, hJbox.2.2.2⟩
      have huJ_g (i : Fin 3) : gFunc ε θ ws (uJ i) = ksShift v3 tie_wp wm wp₃ wp₄ wp ul i +
          ∑ j, ksMat v3 tie_wp wm wp₃ wp₄ wt wp i j * uJ j := by
        fin_cases i <;> cases hv : v3 <;> cases ht : tie_wp <;>
          simp only [uJ, ul, vec3, ksShift, ksMat, hv, Fin.sum_univ_three, Bool.false_eq_true,
            ite_true, ite_false, zero_mul, add_zero, zero_add] <;>
          simp only [ht, Bool.false_eq_true, ite_true, ite_false] at hnull ⊢ <;>
          first | linarith only [hnull.1] | linarith only [hnull.2.1] |
            linarith only [hnull.2.2.1] | linarith only [hnull.2.2.2]
      have hf_eq : gFunc ε θ ws ul = eLead v3 wm wp uJ := by
        cases hv : v3 <;>
          simp only [uJ, ul, vec3, eLead, hv, Bool.false_eq_true, ite_true, ite_false]
        · linarith only [hnull.2.1]
        · linarith only [hnull.1]
      have huJ_eq : uJ = uSol wp ul := by
        rw [show uSol wp ul = _ from dite_eq_left ⟨hwp_M, hul_mem⟩]
        exact (hout.2.1 _ _ (hsys_ok hwp_M hul_mem).1 (hsys_ok hwp_M hul_mem).2).choose_spec.2
          uJ ⟨huJ_01, huJ_box, huJ_g⟩
      have hF_wp : F wp ul = 0 := by dsimp only [F]; rw [← huJ_eq]; linarith only [hf_eq]
      linarith only [hwp.1, hsn_max wp hwp_M ul hul_mem hF_wp]
  refine ⟨wp_sn, hwp_sn_2d, hno_above, fun η hη ↦ ?_⟩
  have hc_le1 : c ≤ 1 := by rw [hc_def]; norm_num
  have hK_ge1 : 1 ≤ K_err := by rw [hK_def]; linarith only [hW_ge1]
  have hK_pos : 0 < K_err := by linarith only [hK_ge1]
  set wp := wp_sn - η
  have hwp_M : wp ∈ Icc (-M) M := by
    have h1 : |wp_sn| ≤ |θ| + 2 := by
      have ht := abs_add_le (gFunc ε θ ws (xMinus ε ws)) (wp_sn - gFunc ε θ ws (xMinus ε ws))
      rw [add_sub_cancel] at ht; linarith only [ht, hg_le, hwp_sn_g, h3Wr_le1]
    have hη_le1 : η ≤ 1 :=
      hη.2.le.trans ((mul_le_mul hc_le1 hhalf.le hε0.le zero_le_one).trans (by norm_num))
    rw [hM_def]; dsimp [wp]; exact ⟨by linarith only [neg_le_abs wp_sn, h1, hη_le1],
      by linarith only [le_abs_self wp_sn, h1, hη.1]⟩
  have hcont_Ful : ContinuousOn (F wp) (Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) := by
    have hcont_g := (continuousOn_gFunc ε θ ws).mono fun _ hx ↦ (hul_bounds hx).1
    rw [Metric.continuousOn_iff] at hcont_g ⊢; intro x hx δ hδ
    obtain ⟨δ₁, hδ₁, hg_δ⟩ := hcont_g x hx (δ / 2) (half_pos hδ)
    refine ⟨min δ₁ (δ / 2), lt_min hδ₁ (half_pos hδ), fun y hy hdist ↦ ?_⟩
    have hd_g := hg_δ y hy (lt_of_lt_of_le hdist (min_le_left _ _))
    have hd_y : |y - x| < δ / 2 := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_right _ _)
    rw [Real.dist_eq] at hd_g ⊢
    linarith only [hF_lip_ul hwp_M hy hx, hd_g, hd_y, abs_nonneg (y - x)]
  have hF_approx (ul : ℝ) (hul : ul ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :
      |F wp ul - (η - (ws ^ 2 / (2 * ε)) * (ul - xMinus ε ws) ^ 2)| ≤
        K_err * ε ^ 3 + 2 * ws * (ul - xMinus ε ws) ^ 2 +
          16 * (ws ^ 3 / ε ^ 2) * |ul - xMinus ε ws| ^ 3 := by
    have hab : |ul - xMinus ε ws| ≤ r0 :=
      abs_le.mpr ⟨by linarith only [hul.1], by linarith only [hul.2]⟩
    have hr3 : r ≤ ε ^ 3 := hexp4.trans (by nlinarith [pow_nonneg hε0.le 3, hhalf])
    have hid : F wp ul - (η - (ws ^ 2 / (2 * ε)) * (ul - xMinus ε ws) ^ 2) =
        (F wp ul - (gFunc ε θ ws ul - wp)) - ((gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws ul) -
          (ws ^ 2 / (2 * ε)) * (ul - xMinus ε ws) ^ 2) + (gFunc ε θ ws (xMinus ε ws) - wp_sn) := by
      dsimp [wp]; ring
    have ht1 := abs_add_le ((F wp ul - (gFunc ε θ ws ul - wp)) -
        ((gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws ul) -
          (ws ^ 2 / (2 * ε)) * (ul - xMinus ε ws) ^ 2))
      (gFunc ε θ ws (xMinus ε ws) - wp_sn)
    have ht2 := abs_sub (F wp ul - (gFunc ε θ ws ul - wp))
      ((gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws ul) -
        (ws ^ 2 / (2 * ε)) * (ul - xMinus ε ws) ^ 2)
    rw [abs_sub_comm (gFunc ε θ ws (xMinus ε ws)) wp_sn] at ht1
    have h6W : 6 * W * r ≤ K_err * ε ^ 3 :=
      mul_le_mul (by rw [hK_def]; linarith only [hW_ge1]) hr3 hr_pos.le (by positivity)
    rw [hid]
    linarith only [ht1, ht2, hF_rem hwp_M hul,
      (gFunc_sub_xMinus_bounds (θ := θ) hε0 h16 hab).2.2, hwp_sn_g, h6W]
  have hF_edge (s : ℝ) (hs : s = -1 ∨ s = 1) : F wp (xMinus ε ws + s * r0) < 0 := by
    have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hmem : xMinus ε ws + s * r0 ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) := by
      rcases hs with rfl | rfl <;> exact ⟨by linarith only [hr0_pos], by linarith only [hr0_pos]⟩
    have happ := hF_approx (xMinus ε ws + s * r0) hmem
    rw [show (xMinus ε ws + s * r0 - xMinus ε ws) ^ 2 = r0 ^ 2 by
        calc (xMinus ε ws + s * r0 - xMinus ε ws) ^ 2 = s ^ 2 * r0 ^ 2 := by ring
          _ = r0 ^ 2 := by rw [hs_sq, one_mul],
      show |xMinus ε ws + s * r0 - xMinus ε ws| = r0 by
        rw [show xMinus ε ws + s * r0 - xMinus ε ws = s * r0 by ring, abs_mul, hs_abs, one_mul,
          abs_of_pos hr0_pos]] at happ
    have hws_c : 16 * (ws ^ 3 / ε ^ 2) * r0 ^ 3 = c * ε := by
      rw [hc_def]; dsimp only [r0]; field_simp [hε0.ne', hws.ne']; ring
    have hquad_end : (ws ^ 2 / (2 * ε)) * r0 ^ 2 = 4 * (c * ε) := by
      rw [hc_def]; dsimp only [r0]; field_simp [hε0.ne', hws.ne']; ring
    have h14 : ε / (32 * 128 ^ 2) = (1 / 4) * (c * ε) := by rw [hc_def]; ring
    dsimp only [r0] at happ hws_c hquad_end
    have hsub : F wp (xMinus ε ws + s * (ε / (128 * ws))) ≤
        η - ws ^ 2 / (2 * ε) * (ε / (128 * ws)) ^ 2 + (K_err * ε ^ 3 +
          2 * ws * (ε / (128 * ws)) ^ 2 + 16 * (ws ^ 3 / ε ^ 2) * (ε / (128 * ws)) ^ 3) := by
      linarith only [(abs_le.mp happ).2]
    calc F wp (xMinus ε ws + s * r0) ≤ η - 4 * (c * ε) + (c * ε / 4 + c * ε / 4 + c * ε) := by
          dsimp only [r0]; linarith only [hsub, hquad_end, hK2, hws_t, hws_c, h14]
      _ < 0 := by linarith only [hη.1, hη.2]
  have hsn_pos : 0 < F wp ul_sn := by
    have ha := (hF_wp_diff hul_sn_mem hwp_M hsn_M (by dsimp [wp]; linarith only [hη.1])).1
    rw [hsn_F, zero_sub] at ha; dsimp [wp] at ha; linarith only [ha, hη.1]
  obtain ⟨ul_p, ul_m, hpm, hmm, hlt, hFp, hFm, hEp, hEm⟩ := fold4_quad_branches hε0 hws h16 hη.1
    (hη.2.trans_le (mul_le_of_le_one_left hε0.le hc_le1)) hK_ge1 hK_pos hC_def hul_sn_mem
    hcont_Ful hF_approx (by simpa [sub_eq_add_neg] using hF_edge (-1) (Or.inl rfl))
    (by simpa using hF_edge 1 (Or.inr rfl)) hsn_pos
  have hsp := huSol_spec hwp_M hpm; have hsm := huSol_spec hwp_M hmm
  have asm_eq (ul : ℝ) (hul01 : ul ∈ Ioo 0 1) {u : Fin 3 → ℝ} (hu01 : ∀ i, u i ∈ Ioo 0 1)
      (hg : ∀ i, gFunc ε θ ws (u i) = ksShift v3 tie_wp wm wp₃ wp₄ wp ul i +
        ∑ j, ksMat v3 tie_wp wm wp₃ wp₄ wt wp i j * u j)
      (hf : gFunc ε θ ws ul = eLead v3 wm wp u) :
      (∀ i, assembleKS4 v3 ul u i ∈ Ioo 0 1) ∧
      kirkSilberField ε θ ws wm wp (if tie_wp then wp else wp₃)
        (if tie_wp then wp else wp₄) wt (assembleKS4 v3 ul u) = 0 := by
    have ha01 (i : Fin 4) : assembleKS4 v3 ul u i ∈ Ioo 0 1 := by
      cases v3 <;> fin_cases i <;> simp [assembleKS4, vec4, hul01, hu01 0, hu01 1, hu01 2]
    refine ⟨ha01, (kirkSilberField_eq_zero_iff_nullclines hε0.ne' ha01).mpr ?_⟩
    have hg0 := hg 0; have hg1 := hg 1; have hg2 := hg 2
    cases hv : v3 <;> simp only [assembleKS4, vec4, ksShift, ksMat, eLead, hv, Bool.false_eq_true,
      Fin.sum_univ_three, ite_true, ite_false] at hg0 hg1 hg2 hf ⊢ <;>
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hp01, hp_eq⟩ := asm_eq ul_p (hul_bounds hpm).1 hsp.1 hsp.2.2.1
    (by dsimp [F] at hFp; linarith only [hFp])
  obtain ⟨hm01, hm_eq⟩ := asm_eq ul_m (hul_bounds hmm).1 hsm.1 hsm.2.2.1
    (by dsimp [F] at hFm; linarith only [hFm])
  refine ⟨assembleKS4 v3 ul_p (uSol wp ul_p), assembleKS4 v3 ul_m (uSol wp ul_m),
    hp01, hm01, fun heq ↦ ?_, hp_eq, hm_eq, ?_⟩
  · cases hv : v3
    · exact hlt.ne (by simpa [assembleKS4, vec4, hv] using (congrFun heq 1).symm)
    · exact hlt.ne (by simpa [assembleKS4, vec4, hv] using (congrFun heq 0).symm)
  · cases hv : v3 <;> simp only [assembleKS4, vec4, Bool.false_eq_true, ite_true, ite_false] <;>
      exact ⟨hEp, hEm, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2,
        hsm.2.2.2.1, hsm.2.2.2.2.1, hsm.2.2.2.2.2⟩

private lemma fold4_unfolding (v3 tie_wp : Bool) {θ ws wm wp₃ wp₄ wt d : ℝ}
    (hθ : θ < ws) (hws : 0 < ws) (hd : 0 < d) (hd4 : 4 * d ≤ ws - θ)
    (hbase : ∀ i : Fin 3, if (![true, false, false] : Fin 3 → Bool) i then
        θ - ws + 4 * d ≤ (if v3 then ![0, wm, wt] else ![0, wm, wm]) i
      else (if v3 then ![0, wm, wt] else ![0, wm, wm]) i ≤ θ - 4 * d) :
    ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0, ∃ C_sn > 0, ∃ wpSN : ℝ → ℝ,
      (fun ε : ℝ ↦ wpSN ε - (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws))
        =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 3) ∧
      ∀ ε ∈ Ioo 0 ε₀, Ks4UnfoldProp v3 tie_wp θ ws wm wp₃ wp₄ wt d C c C_sn wpSN ε := by
  let M : ℝ := |θ| + 4; let W : ℝ := M + |wm| + |wp₃| + |wp₄| + |wt| + 1
  let c : ℝ := 1 / (8 * 128 ^ 2); let C_sn : ℝ := 4 * (|wm| + 1) + 3 * W + 1
  let K_err : ℝ := 6 * W + 1; let C : ℝ := (16 * K_err + 194) / ws + 24 / ws ^ 2 + 1
  have hc_pos : 0 < c := by norm_num [c]
  have hC_pos : 0 < C := by positivity
  have hCsn_pos : 0 < C_sn := by positivity
  obtain ⟨ε_out, hε_out, hout⟩ := outer3_system_solve (θ := θ) (ws := ws) (d := d) (W := W)
    (act := ![true, false, false]) (base := if v3 then ![0, wm, wt] else ![0, wm, wm])
    hws hd (by positivity) hbase
  obtain ⟨ε_sn, hε_sn, _, _, hsn2d⟩ := smoothSaddleNodeWp_spec (wm := wm) hθ hws
  obtain ⟨_, _, _, _, _, hwp2d_exp⟩ := lemma_wpsn (wm := wm) hθ hws
  have hg_lim : Tendsto (fun ε : ℝ ↦ gFunc ε θ ws (xMinus ε ws)) (𝓝[>] 0) (𝓝 θ) := by
    have h0 := (gFunc_xMinus_expansion θ ws hws).trans_tendsto (by simpa using
      ((continuous_pow 3).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)))
    have h1 : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ ε * (1 + Real.log ws)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds).mul_const (1 + Real.log ws)
    have h3 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / ws) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_pow 2).div_const ws).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    simpa only [zero_add] using
      (h0.add (by simpa using ((h1.add_const θ).sub h2).add h3)).congr fun ε ↦ by ring
  have hg_le_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, |gFunc ε θ ws (xMinus ε ws)| ≤ |θ| + 1 := by
    filter_upwards [hg_lim.eventually (Metric.ball_mem_nhds θ one_pos)] with ε hε
    rw [Real.dist_eq] at hε; linarith [abs_sub_abs_le_abs_sub (gFunc ε θ ws (xMinus ε ws)) θ]
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < ε_out ∧ ε < ε_sn ∧ 16 * ε < ws ∧ ε < 1 / 2 ∧
      2 * (ε / ws) * W ≤ d ∧ Real.exp (-d / ε) ≤ ε ^ 4 ∧
      (4 * Real.exp (-d / ε) / ε) * (6 * W ^ 2) ≤ 1 / 8 ∧
      K_err * ε ^ 3 ≤ ε / (32 * 128 ^ 2) ∧
      2 * ws * (ε / (128 * ws)) ^ 2 ≤ ε / (32 * 128 ^ 2) ∧
      |gFunc ε θ ws (xMinus ε ws)| ≤ |θ| + 1 := by
    filter_upwards [Ioo_mem_nhdsGT hε_out, Ioo_mem_nhdsGT hε_sn,
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ws / 64),
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < d * ws / (2 * W + 1)),
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (32 * 128 ^ 2 * K_err + 1)),
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (192 * W ^ 2 + 1)),
      exp_neg_div_le_mul_pow hd 4, hg_le_ev] with ε h1 h2 h3 h4 hdu' hk2' h192' hexp4 hg_le
    have hε0 := h1.1
    have h64 : 64 * ε < ws := by linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mp h3.2]
    have hε1 : ε ≤ 1 := h4.2.le.trans (by norm_num)
    have hsqε : ε ^ 2 ≤ ε := by
      rw [sq]; exact (mul_le_mul_of_nonneg_right hε1 hε0.le).trans_eq (one_mul _)
    have hk2 := (lt_div_iff₀ (by positivity : 0 < 32 * 128 ^ 2 * K_err + 1)).mp hk2'.2
    have h192 := (lt_div_iff₀ (by positivity : 0 < 192 * W ^ 2 + 1)).mp h192'.2
    have hdW' := (lt_div_iff₀ (by positivity : 0 < 2 * W + 1)).mp hdu'.2
    have hdu_le : 2 * (ε / ws) * W ≤ d := by
      rw [show 2 * (ε / ws) * W = (2 * W * ε) / ws by ring, div_le_iff₀ hws]
      nlinarith [mul_pos hd hws]
    have hlip_b : (4 * Real.exp (-d / ε) / ε) * (6 * W ^ 2) ≤ 1 / 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hε0]
      have hsq1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
      have hle1 : 24 * W ^ 2 * ε ^ 3 ≤ 1 / 8 := by nlinarith [pow_nonneg hε0.le 2]
      calc 4 * Real.exp (-d / ε) * (6 * W ^ 2) ≤ 4 * ε ^ 4 * (6 * W ^ 2) := by gcongr
        _ = (24 * W ^ 2 * ε ^ 3) * ε := by ring
        _ ≤ (1 / 8) * ε := mul_le_mul_of_nonneg_right hle1 hε0.le
    have hws_t : 2 * ws * (ε / (128 * ws)) ^ 2 ≤ ε / (32 * 128 ^ 2) := by
      rw [show 2 * ws * (ε / (128 * ws)) ^ 2 = (64 * ε / ws) * (ε / (32 * 128 ^ 2)) by
        field_simp [hws.ne']; ring]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hws).mpr h64.le)
    have hK_eps : K_err * ε ≤ 1 / (32 * 128 ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hk2, hε0]
    exact ⟨hε0, h1.2, h2.2, by linarith, h4.2, hdu_le, hexp4, hlip_b,
      ((mul_le_mul hK_eps hsqε (sq_nonneg _) (by positivity)).trans_eq' (by ring)).trans_eq
        (by ring), hws_t, hg_le⟩
  rcases Metric.mem_nhdsWithin_iff.mp hsmall with ⟨ε₀, hε₀, hε₀_sub⟩
  have hstep (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) := by
    rcases hε₀_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2, hε.1⟩
      with ⟨hε0, hε_out', hε_sn', h16, hhalf, hdu, hexp4, hlip_b, hK2, hws_t, hg_le⟩
    have hexp_le : Real.exp ((θ - ws) / (4 * ε)) ≤ Real.exp (-d / ε) := by
      rw [show (θ - ws) / (4 * ε) = -((ws - θ) / 4) / ε by ring]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hε0.le)
    have h2d := (hsn2d ε ⟨hε0, hε_sn'⟩).2.2.2.2.2.2.1.trans
      (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    exact fold4_step_fixed v3 tie_wp (wp₃ := wp₃) (wp₄ := wp₄) (wt := wt)
      hε0 hws h16 hhalf rfl rfl rfl rfl rfl rfl hdu hexp4 hlip_b hK2 hws_t hg_le h2d
      (hout ε ⟨hε0, hε_out'⟩)
  classical
  let wpSN (ε : ℝ) : ℝ := if h : ε ∈ Ioo 0 ε₀ then (hstep ε h).choose else 0
  have hwpSN_diff : (fun ε : ℝ ↦ wpSN ε - smoothSaddleNodeWp θ ws wm ε) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ ε ^ 3) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨C_sn, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε₀, exp_neg_div_le_mul_pow hd 3] with ε hε hexp3
    have hweq : wpSN ε = (hstep ε hε).choose := dite_eq_left hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε.1.le 3), hweq]
    exact (hstep ε hε).choose_spec.1.trans (mul_le_mul_of_nonneg_left hexp3 hCsn_pos.le)
  refine ⟨ε₀, hε₀, C, hC_pos, c, hc_pos, C_sn, hCsn_pos, wpSN,
    (hwpSN_diff.add hwp2d_exp).congr_left (fun ε ↦ by ring), fun ε hε ↦ ?_⟩
  have hsp := (hstep ε hε).choose_spec
  change Ks4UnfoldProp v3 tie_wp θ ws wm wp₃ wp₄ wt d C c C_sn (fun _ ↦ (hstep ε hε).choose) ε
    at hsp
  rwa [← show wpSN ε = (hstep ε hε).choose from dite_eq_left hε] at hsp

/-- **Four-dimensional single-active saddle-node unfolding (Eq. (20), Section 3.3,
lines 566–570)**: for `θ < w_s`, `0 < w_s`, `w_m < θ`, and any `w_{p_3}, w_{p_4}, w_t : ℝ`,
there exists a 4D saddle-node branch `w_p^{SN,4D}(ε)` exponentially close to `smoothSaddleNodeWp`
with `w_p^{SN,4D}(ε) = ε log ε + θ - ε (1 + log w_s) + ε² / w_s + O(ε³)`, no local equilibrium in
`(0, 1)⁴` for `w_p ∈ (w_p^{SN,4D}(ε), |θ| + 3)`, and for all `0 < η < c * ε` at
`w_p = w_p^{SN,4D}(ε) - η` two distinct interior equilibria `Jp, Jm ∈ (0, 1)⁴` near
`(1, ε / w_s ± √(2 η ε) / w_s, 0, 0)`. -/
theorem exists_kirkSilber_singleActive_equilibria {θ ws wm wp₃ wp₄ wt : ℝ}
    (hθ : θ < ws) (hws : 0 < ws) (hwm : wm < θ) :
    let d : ℝ := min (ws - θ) (θ - wm) / 4
    ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0, ∃ C_sn > 0, ∃ wpSN : ℝ → ℝ,
      (fun ε : ℝ ↦ wpSN ε - (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws))
        =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 3) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        |wpSN ε - smoothSaddleNodeWp θ ws wm ε| ≤ C_sn * Real.exp (-d / ε) ∧
        (∀ wp ∈ Ioo (wpSN ε) (|θ| + 3), ∀ J : Fin 4 → ℝ, (∀ i, J i ∈ Ioo 0 1) →
          J 1 ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)) →
          1 - J 0 ≤ Real.exp (-d / ε) → J 2 ≤ Real.exp (-d / ε) → J 3 ≤ Real.exp (-d / ε) →
          kirkSilberField ε θ ws wm wp wp₃ wp₄ wt J ≠ 0) ∧
        ∀ η ∈ Ioo (0 : ℝ) (c * ε), ∃ Jp Jm : Fin 4 → ℝ,
          (∀ i, Jp i ∈ Ioo 0 1) ∧ (∀ i, Jm i ∈ Ioo 0 1) ∧ Jp ≠ Jm ∧
          kirkSilberField ε θ ws wm (wpSN ε - η) wp₃ wp₄ wt Jp = 0 ∧
          kirkSilberField ε θ ws wm (wpSN ε - η) wp₃ wp₄ wt Jm = 0 ∧
          |Jp 1 - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
          |Jm 1 - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
          1 - Jp 0 ≤ Real.exp (-d / ε) ∧ Jp 2 ≤ Real.exp (-d / ε) ∧ Jp 3 ≤ Real.exp (-d / ε) ∧
          1 - Jm 0 ≤ Real.exp (-d / ε) ∧ Jm 2 ≤ Real.exp (-d / ε) ∧ Jm 3 ≤ Real.exp (-d / ε) := by
  let d : ℝ := min (ws - θ) (θ - wm) / 4
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hθ) (sub_pos.mpr hwm)) (by norm_num)
  have hd4 : 4 * d ≤ ws - θ := by dsimp [d]; linarith [min_le_left (ws - θ) (θ - wm)]
  have hdwm : 4 * d ≤ θ - wm := by dsimp [d]; linarith [min_le_right (ws - θ) (θ - wm)]
  obtain ⟨ε₀, hε₀, C, hC, c, hc, C_sn, hCsn, wpSN, hexp, hprop⟩ :=
    fold4_unfolding false false (wm := wm) (wp₃ := wp₃) (wp₄ := wp₄) (wt := wt) hθ hws hd hd4
      fun i ↦ by fin_cases i <;> simp <;> linarith
  refine ⟨ε₀, hε₀, C, hC, c, hc, C_sn, hCsn, wpSN, hexp, fun ε hε ↦ ?_⟩
  obtain ⟨hsn, hno, hpair⟩ := hprop ε hε
  exact ⟨hsn, fun wp hwp J h01 hJ1 h0 h2 h3 ↦ hno wp hwp J h01 ⟨hJ1, h0, h2, h3⟩, hpair⟩

/-- **Four-dimensional vertex-3 saddle-node unfolding (Eq. (20), Section 3.3,
line 570)**: for `θ < w_s`, `0 < w_s`, `w_m < θ`, `w_t < θ`, and any `w_{p_3}, w_{p_4} : ℝ`,
the analogous 4D unfolding near `(ε / w_s ± √(2 η ε) / w_s, 0, 1, 0)` yields distinct interior
equilibria in `(0, 1)⁴` for `w_p = w_p^{SN,4D}(ε) - η` with `0 < η < c * ε` and non-existence above
`w_p^{SN,4D}(ε)`. -/
theorem exists_kirkSilber_vertex3_equilibria {θ ws wm wp₃ wp₄ wt : ℝ}
    (hθ : θ < ws) (hws : 0 < ws) (hwm : wm < θ) (hwt : wt < θ) :
    let d : ℝ := min (ws - θ) (min (θ - wm) (θ - wt)) / 4
    ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0, ∃ C_sn > 0, ∃ wpSN : ℝ → ℝ,
      (fun ε : ℝ ↦ wpSN ε - (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws))
        =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 3) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        |wpSN ε - smoothSaddleNodeWp θ ws wm ε| ≤ C_sn * Real.exp (-d / ε) ∧
        (∀ wp ∈ Ioo (wpSN ε) (|θ| + 3), ∀ J : Fin 4 → ℝ, (∀ i, J i ∈ Ioo 0 1) →
          J 0 ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)) →
          1 - J 2 ≤ Real.exp (-d / ε) → J 1 ≤ Real.exp (-d / ε) → J 3 ≤ Real.exp (-d / ε) →
          kirkSilberField ε θ ws wm wp wp₃ wp₄ wt J ≠ 0) ∧
        ∀ η ∈ Ioo (0 : ℝ) (c * ε), ∃ Jp Jm : Fin 4 → ℝ,
          (∀ i, Jp i ∈ Ioo 0 1) ∧ (∀ i, Jm i ∈ Ioo 0 1) ∧ Jp ≠ Jm ∧
          kirkSilberField ε θ ws wm (wpSN ε - η) wp₃ wp₄ wt Jp = 0 ∧
          kirkSilberField ε θ ws wm (wpSN ε - η) wp₃ wp₄ wt Jm = 0 ∧
          |Jp 0 - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
          |Jm 0 - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
          1 - Jp 2 ≤ Real.exp (-d / ε) ∧ Jp 1 ≤ Real.exp (-d / ε) ∧ Jp 3 ≤ Real.exp (-d / ε) ∧
          1 - Jm 2 ≤ Real.exp (-d / ε) ∧ Jm 1 ≤ Real.exp (-d / ε) ∧ Jm 3 ≤ Real.exp (-d / ε) := by
  let d : ℝ := min (ws - θ) (min (θ - wm) (θ - wt)) / 4
  have hd : 0 < d := div_pos
    (lt_min (sub_pos.mpr hθ) (lt_min (sub_pos.mpr hwm) (sub_pos.mpr hwt))) (by norm_num)
  have hd4 : 4 * d ≤ ws - θ := by
    dsimp [d]; linarith [min_le_left (ws - θ) (min (θ - wm) (θ - wt))]
  have hdwm : 4 * d ≤ θ - wm := by
    dsimp [d]; linarith [(min_le_right (ws - θ) (min (θ - wm) (θ - wt))).trans (min_le_left _ _)]
  have hdwt : 4 * d ≤ θ - wt := by
    dsimp [d]; linarith [(min_le_right (ws - θ) (min (θ - wm) (θ - wt))).trans (min_le_right _ _)]
  obtain ⟨ε₀, hε₀, C, hC, c, hc, C_sn, hCsn, wpSN, hexp, hprop⟩ :=
    fold4_unfolding true false (wm := wm) (wp₃ := wp₃) (wp₄ := wp₄) (wt := wt) hθ hws hd hd4
      fun i ↦ by fin_cases i <;> simp <;> linarith
  refine ⟨ε₀, hε₀, C, hC, c, hc, C_sn, hCsn, wpSN, hexp, fun ε hε ↦ ?_⟩
  obtain ⟨hsn, hno, hpair⟩ := hprop ε hε
  exact ⟨hsn, fun wp hwp J h01 hJ0 h2 h1 h3 ↦ hno wp hwp J h01 ⟨hJ0, h2, h1, h3⟩, hpair⟩

/-- **Smooth CTRNN `y`-coordinate equilibria on `EuclideanSpace ℝ (Fin 4)` (Eq. (20))**:
lifting the tied-weight (`w_{p_3} = w_{p_4} = w_p`) 4D saddle-node equilibria via `phiSInv` yields
genuine distinct equilibria `yp, ym : EuclideanSpace ℝ (Fin 4)` of `ctrnnField (phiS ε θ)
(ctrnnWeight kirkSilberGraph ws wm wt (wpSN ε - η)) 0` for `0 < ε < ε₀` and `0 < η < c * ε`. -/
theorem exists_kirkSilber_ctrnnField_equilibria {θ ws wm wt : ℝ}
    (hθ : θ < ws) (hws : 0 < ws) (hwm : wm < θ) :
    let d : ℝ := min (ws - θ) (θ - wm) / 4
    ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0, ∃ C_sn > 0, ∃ wpSN : ℝ → ℝ,
      (fun ε : ℝ ↦ wpSN ε - (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws))
        =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 3) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        |wpSN ε - smoothSaddleNodeWp θ ws wm ε| ≤ C_sn * Real.exp (-d / ε) ∧
        ∀ η ∈ Ioo (0 : ℝ) (c * ε), ∃ yp ym : EuclideanSpace ℝ (Fin 4), yp ≠ ym ∧
          ctrnnField (phiS ε θ) (ctrnnWeight kirkSilberGraph ws wm wt (wpSN ε - η)) 0 yp = 0 ∧
          ctrnnField (phiS ε θ) (ctrnnWeight kirkSilberGraph ws wm wt (wpSN ε - η)) 0 ym = 0 ∧
          |phiS ε θ (yp 1) - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
          |phiS ε θ (ym 1) - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
          1 - phiS ε θ (yp 0) ≤ Real.exp (-d / ε) ∧
          phiS ε θ (yp 2) ≤ Real.exp (-d / ε) ∧ phiS ε θ (yp 3) ≤ Real.exp (-d / ε) ∧
          1 - phiS ε θ (ym 0) ≤ Real.exp (-d / ε) ∧
          phiS ε θ (ym 2) ≤ Real.exp (-d / ε) ∧ phiS ε θ (ym 3) ≤ Real.exp (-d / ε) := by
  let d : ℝ := min (ws - θ) (θ - wm) / 4
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hθ) (sub_pos.mpr hwm)) (by norm_num)
  have hd4 : 4 * d ≤ ws - θ := by dsimp [d]; linarith [min_le_left (ws - θ) (θ - wm)]
  have hdwm : 4 * d ≤ θ - wm := by dsimp [d]; linarith [min_le_right (ws - θ) (θ - wm)]
  obtain ⟨ε₀, hε₀, C, hC, c, hc, C_sn, hCsn, wpSN, hexp, hprop⟩ :=
    fold4_unfolding false true (wm := wm) (wp₃ := 0) (wp₄ := 0) (wt := wt) hθ hws hd hd4
      fun i ↦ by fin_cases i <;> simp <;> linarith
  refine ⟨ε₀, hε₀, C, hC, c, hc, C_sn, hCsn, wpSN, hexp, fun ε hε ↦ ?_⟩
  obtain ⟨hsn, -, hpair⟩ := hprop ε hε
  refine ⟨hsn, fun η hη ↦ ?_⟩
  obtain ⟨Jp, Jm, hp01, hm01, hne, hp_eq, hm_eq, hp_err, hm_err, hp0, hp2, hp3, hm0, hm2, hm3⟩ :=
    hpair η hη
  let toY (J : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i ↦ phiSInv ε θ (J i)
  have hphi_eq (J : Fin 4 → ℝ) (h01 : ∀ i, J i ∈ Ioo 0 1) (i : Fin 4) : phiS ε θ (toY J i) = J i :=
    phiS_phiSInv hε.1.ne' θ (h01 i).1 (h01 i).2
  have htoCtrnn (J : Fin 4 → ℝ) (h01 : ∀ i, J i ∈ Ioo 0 1)
      (hJeq : kirkSilberField ε θ ws wm (wpSN ε - η) (wpSN ε - η) (wpSN ε - η) wt J = 0) :
      ctrnnField (phiS ε θ) (ctrnnWeight kirkSilberGraph ws wm wt (wpSN ε - η)) 0 (toY J) = 0 :=
    (ctrnnJField_eq_zero_iff_ctrnnField_phiSInv_eq_zero hε.1.ne' θ _ h01).mp
      (funext fun i ↦ (kirkSilberField_eq_ctrnnJField _ _ _ _ _ _ J i).symm.trans (congrFun hJeq i))
  refine ⟨toY Jp, toY Jm, fun heq ↦ hne (funext fun i ↦ ?_),
    htoCtrnn Jp hp01 hp_eq, htoCtrnn Jm hm01 hm_eq, ?_⟩
  · rw [← hphi_eq Jp hp01 i, ← hphi_eq Jm hm01 i, heq]
  · simp only [hphi_eq Jp hp01, hphi_eq Jm hm01]
    exact ⟨hp_err, hm_err, hp0, hp2, hp3, hm0, hm2, hm3⟩

end FourDimEquilibria

end Papers.arxiv_2012_04129
