module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_09260.DegenerateModeClassification
public import Papers.arxiv_2004_09260.WirtingerCircleFourier

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Rigidity Under Moving the Axis of Rotation (`arXiv:2004.09260v3`)

This module formalizes Section 4.3 (Proposition 4.13 and **Theorem D**, `wobbly28.tex`, lines
204–206 and 633–696) of Antoine Gournay, *Balancing non-rectangular tables* (`arXiv:2004.09260v3`):

1. **Steps 1–4 for smooth terrains**: isolated modes, blocks of modes, modes `|k| ≥ 2` for both
   non-square tables (compactness of `(S^1)^4`) and squares (fourth-order eigenvalue recurrence),
   and modes `0, ±1` identifying `g` with a paraboloid `a + ⟨b, x⟩ + c ‖x‖²`.
2. **Mollification reduction, Proposition 4.13(a)–(b), and Theorem D**: extension from smooth to
   arbitrary continuous terrains on `sweptRegion U r` via compactly supported smooth mollifiers and
   explicit 4-point paraboloid recovery, global version on `ℂ` (including affineness under global
   Lipschitz continuity), and **Theorem D**.

## Main declarations

* `Papers.arxiv_2004_09260.RigidTable.idealWobble_shifted_eq_zero_iff` (Proposition 4.13(a))
* `Papers.arxiv_2004_09260.RigidTable.idealWobble_shifted_univ_iff` (Proposition 4.13(b))
* `Papers.arxiv_2004_09260.theorem_D` (**Theorem D**)
-/

public section

namespace Papers.arxiv_2004_09260

open Filter MeasureTheory Topology

/-! ### 3. Steps 1–4 for Smooth Terrains on an Open Disc `U` -/

private def VanishOn (r : ℝ) (U : Set ℂ) (f : ℂ → ℂ) (k : ℤ) : Prop :=
  ∀ v ∈ U, circleFourierCoeff r f k v = 0

private theorem vanishOn_dW {r : ℝ} {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {k : ℤ} (hk : VanishOn r U f k) :
    VanishOn r U (dW f) k := by
  intro v hv
  rw [← dW_circleFourierCoeff r hf k v, dW_eq]
  have hev : circleFourierCoeff r f k =ᶠ[𝓝 v] fun _ ↦ (0 : ℂ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hv, fun x hx ↦ hk x hx⟩
  rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℂ) v).fderiv]
  simp

private theorem vanishOn_dBarW {r : ℝ} {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {k : ℤ} (hk : VanishOn r U f k) :
    VanishOn r U (dBarW f) k := by
  intro v hv
  rw [← dBarW_circleFourierCoeff r hf k v, dBarW_eq]
  have hev : circleFourierCoeff r f k =ᶠ[𝓝 v] fun _ ↦ (0 : ℂ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hv, fun x hx ↦ hk x hx⟩
  rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℂ) v).fderiv]
  simp

/-- **Step 1** (isolated modes, `wobbly28.tex`, line 663): if `k ≠ 0` and `k - 1, k + 1 ∈ Z(f)`,
then `k ∈ Z(f)`. -/
private theorem vanishOn_step1 {r : ℝ} {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {k : ℤ} (hk : k ≠ 0)
    (hm : VanishOn r U f (k - 1)) (hp : VanishOn r U f (k + 1)) :
    VanishOn r U f k := by
  intro v hv
  have hrec := circleFourierCoeff_rec r hf k v
  rw [vanishOn_dW hU hf hm v hv, vanishOn_dBarW hU hf hp v hv, sub_self, mul_zero] at hrec
  exact (mul_eq_zero.mp hrec).resolve_left (Int.cast_ne_zero.mpr hk)

/-- **Step 2** (blocks of modes, `wobbly28.tex`, lines 665–669): for `a ≤ b` with `0 ∉ [a, b]`,
`a - 1, b + 1, b + 2 ∈ Z(f)` implies `[a, b] ⊆ Z(f)`. -/
private theorem vanishOn_step2 {r : ℝ} (hr : r ≠ 0) {U : Set ℂ} (hU : IsOpen U) :
    ∀ (d : ℕ) (a : ℤ), (∀ k : ℤ, a ≤ k → k ≤ a + d → k ≠ 0) →
      ∀ {f : ℂ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f →
        VanishOn r U f (a - 1) → VanishOn r U f (a + d + 1) → VanishOn r U f (a + d + 2) →
        ∀ k : ℤ, a ≤ k → k ≤ a + d → VanishOn r U f k := by
  intro d
  induction d with
  | zero =>
    intro a hnz f hf hm hp _ k hka hkb
    have hk : k = a := by omega
    subst hk
    exact vanishOn_step1 hU hf (hnz k le_rfl (by omega)) hm (by simpa using hp)
  | succ d ih =>
    intro a hnz f hf hm hp1 hp2
    -- Eq. (4.6) for `f` at `k = a + (d + 1) + 1` gives `a + (d + 1) ∈ Z(∂ f)`
    have hbd_dW : VanishOn r U (dW f) (a + (d : ℤ) + 1) := by
      intro v hv
      have hrec := circleFourierCoeff_rec r hf (a + (d : ℤ) + 2) v
      have hL : circleFourierCoeff r f (a + (d : ℤ) + 2) v = 0 := by
        simpa [add_assoc] using hp1 v hv
      have hR : circleFourierCoeff r (dBarW f) (a + (d : ℤ) + 2 + 1) v = 0 := by
        have := vanishOn_dBarW hU hf hp2 v hv
        convert this using 2; omega
      rw [hL, mul_zero, hR, sub_zero] at hrec
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      have h0 : circleFourierCoeff r (dW f) (a + (d : ℤ) + 2 - 1) v = 0 :=
        (mul_eq_zero.mp hrec.symm).resolve_left hr0
      convert h0 using 2; omega
    -- Apply IH to `dW f` on `[a, a + d]`
    have hIH_dW := ih a (fun k hk1 hk2 ↦ hnz k hk1 (by omega)) (contDiff_dW hf)
      (vanishOn_dW hU hf hm) hbd_dW (by
        have := vanishOn_dW hU hf hp1
        convert this using 1; omega)
    have hbm1_dW : VanishOn r U (dW f) (a + (d : ℤ)) := hIH_dW (a + (d : ℤ)) (by omega) le_rfl
    -- Eq. (4.6) for `f` at `k = a + (d + 1)` gives `a + (d + 1) ∈ Z(f)`
    have hb_f : VanishOn r U f (a + (d : ℤ) + 1) := by
      intro v hv
      have hrec := circleFourierCoeff_rec r hf (a + (d : ℤ) + 1) v
      have h1 : circleFourierCoeff r (dW f) (a + (d : ℤ) + 1 - 1) v = 0 := by
        convert hbm1_dW v hv using 2; omega
      have h2 : circleFourierCoeff r (dBarW f) (a + (d : ℤ) + 1 + 1) v = 0 := by
        have := vanishOn_dBarW hU hf hp1 v hv
        convert this using 2; omega
      rw [h1, h2, sub_self, mul_zero] at hrec
      have hne : (a + (d : ℤ) + 1 : ℤ) ≠ 0 := hnz _ (by omega) (by omega)
      exact (mul_eq_zero.mp hrec).resolve_left (Int.cast_ne_zero.mpr hne)
    -- Apply IH to `f` on `[a, a + d]`
    have hIH_f := ih a (fun k hk1 hk2 ↦ hnz k hk1 (by omega)) hf hm hb_f
      (by convert hp1 using 1; omega)
    intro k hka hkb
    rcases eq_or_lt_of_le hkb with rfl | hlt
    · convert hb_f using 1; omega
    · exact hIH_f k hka (by omega)

/-- **Step 3 for the square** (`wobbly28.tex`, lines 673–681): if `4j + 2 ∈ Z(f)` for every
`j : ℕ`, then `k ∈ Z(f)` for every `k ≥ 2`. -/
private theorem vanishOn_step3_square {r : ℝ} (hr : r ≠ 0) {U : Set ℂ} (hU : IsOpen U) :
    ∀ {f : ℂ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ j : ℕ, VanishOn r U f ((4 * j + 2 : ℕ) : ℤ)) →
      ∀ k : ℤ, 2 ≤ k → VanishOn r U f k := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  -- First identity: `(m² - 1) G_m[f] = -2 r² G_m[∂∂̄ f]` for `m = 4j`, `j ≥ 1`
  have hid1 : ∀ {f : ℂ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ j : ℕ, VanishOn r U f ((4 * j + 2 : ℕ) : ℤ)) →
      ∀ (j : ℕ), 1 ≤ j → ∀ v ∈ U,
        (((4 * j : ℕ) : ℂ) ^ 2 - 1) * circleFourierCoeff r f ((4 * j : ℕ) : ℤ) v =
          -2 * (r : ℂ) ^ 2 * circleFourierCoeff r (dW (dBarW f)) ((4 * j : ℕ) : ℤ) v := by
    intro f hf hC j hj v hv
    set m : ℤ := ((4 * j : ℕ) : ℤ)
    have hrec_m := circleFourierCoeff_rec r hf m v
    have hrec_p := circleFourierCoeff_rec r (contDiff_dW hf) (m - 1) v
    have hrec_q := circleFourierCoeff_rec r (contDiff_dBarW hf) (m + 1) v
    have hm2 : circleFourierCoeff r (dW (dW f)) (m - 1 - 1) v = 0 := by
      have h0 : VanishOn r U f ((4 * (j - 1) + 2 : ℕ) : ℤ) := hC (j - 1)
      have h2 := vanishOn_dW hU (contDiff_dW hf) (vanishOn_dW hU hf h0) v hv
      convert h2 using 2; omega
    have hp2 : circleFourierCoeff r (dBarW (dBarW f)) (m + 1 + 1) v = 0 := by
      have h0 : VanishOn r U f ((4 * j + 2 : ℕ) : ℤ) := hC j
      have h2 := vanishOn_dBarW hU (contDiff_dBarW hf) (vanishOn_dBarW hU hf h0) v hv
      convert h2 using 2; omega
    have hcomm : circleFourierCoeff r (dBarW (dW f)) m v =
        circleFourierCoeff r (dW (dBarW f)) m v := by
      simp only [circleFourierCoeff_eq]
      congr 1; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [dW_dBarW_comm hf]
    have hpm : m - 1 + 1 = m := by omega
    have hqm : m + 1 - 1 = m := by omega
    rw [hm2, zero_sub, hpm, hcomm] at hrec_p
    rw [hp2, sub_zero, hqm] at hrec_q
    have hm_cast : (m : ℂ) = ((4 * j : ℕ) : ℂ) := by simp [m]
    have h1 : (((m - 1 : ℤ) : ℂ)) = (m : ℂ) - 1 := by push_cast; ring
    have h2 : (((m + 1 : ℤ) : ℂ)) = (m : ℂ) + 1 := by push_cast; ring
    rw [h1] at hrec_p
    rw [h2] at hrec_q
    rw [← hm_cast]
    have hcomb : (m : ℂ) * (((m : ℂ) ^ 2 - 1) * circleFourierCoeff r f m v) =
        (m : ℂ) * (-2 * (r : ℂ) ^ 2 * circleFourierCoeff r (dW (dBarW f)) m v) := by
      linear_combination ((m : ℂ) ^ 2 - 1) * hrec_m +
        ((r : ℂ) * ((m : ℂ) + 1)) * hrec_p - ((r : ℂ) * ((m : ℂ) - 1)) * hrec_q
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    exact mul_left_cancel₀ hm_ne hcomb
  -- Second identity: `(m + 3) G_m[∂² f] = -(m + 1) G_{m + 4}[∂̄² f]`
  have hid2 : ∀ {f : ℂ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ j : ℕ, VanishOn r U f ((4 * j + 2 : ℕ) : ℤ)) →
      ∀ (j : ℕ), 1 ≤ j → ∀ v ∈ U,
        (((4 * j : ℕ) : ℂ) + 3) * circleFourierCoeff r (dW (dW f)) ((4 * j : ℕ) : ℤ) v =
          -((((4 * j : ℕ) : ℂ) + 1) *
            circleFourierCoeff r (dBarW (dBarW f)) ((4 * (j + 1) : ℕ) : ℤ) v) := by
    intro f hf hC j _ v hv
    set m : ℤ := ((4 * j : ℕ) : ℤ)
    have hrec_0 := circleFourierCoeff_rec r hf (m + 2) v
    have hrec_1 := circleFourierCoeff_rec r (contDiff_dW hf) (m + 1) v
    have hrec_3 := circleFourierCoeff_rec r (contDiff_dBarW hf) (m + 3) v
    have hL0 : circleFourierCoeff r f (m + 2) v = 0 := by
      have := hC j v hv; convert this using 2; omega
    have h12 : circleFourierCoeff r (dBarW (dW f)) (m + 1 + 1) v = 0 := by
      have := vanishOn_dBarW hU (contDiff_dW hf) (vanishOn_dW hU hf (hC j)) v hv
      convert this using 2; omega
    have h32 : circleFourierCoeff r (dW (dBarW f)) (m + 3 - 1) v = 0 := by
      have := vanishOn_dW hU (contDiff_dBarW hf) (vanishOn_dBarW hU hf (hC j)) v hv
      convert this using 2; omega
    rw [hL0, mul_zero] at hrec_0
    have hdiff0 : circleFourierCoeff r (dW f) (m + 1) v =
        circleFourierCoeff r (dBarW f) (m + 3) v := by
      have h0 := (mul_eq_zero.mp hrec_0.symm).resolve_left hr0
      have heq1 : m + 2 - 1 = m + 1 := by omega
      have heq3 : m + 2 + 1 = m + 3 := by omega
      rw [heq1, heq3] at h0
      exact sub_eq_zero.mp h0
    rw [h12, sub_zero] at hrec_1
    rw [h32, zero_sub] at hrec_3
    have hm1 : m + 1 - 1 = m := by omega
    have hm4 : m + 3 + 1 = ((4 * (j + 1) : ℕ) : ℤ) := by omega
    rw [hm1] at hrec_1
    rw [hm4] at hrec_3
    have h1c : (((m + 1 : ℤ) : ℂ)) = (m : ℂ) + 1 := by push_cast; ring
    have h3c : (((m + 3 : ℤ) : ℂ)) = (m : ℂ) + 3 := by push_cast; ring
    rw [h1c] at hrec_1
    rw [h3c] at hrec_3
    have hrmul : (r : ℂ) * ((((4 * j : ℕ) : ℂ) + 3) * circleFourierCoeff r (dW (dW f)) m v +
        (((4 * j : ℕ) : ℂ) + 1) *
          circleFourierCoeff r (dBarW (dBarW f)) ((4 * (j + 1) : ℕ) : ℤ) v) = 0 := by
      have hm_cast : (m : ℂ) = ((4 * j : ℕ) : ℂ) := by simp [m]
      rw [← hm_cast]
      linear_combination ((m : ℂ) + 3) * hrec_1.symm - ((m : ℂ) + 1) * hrec_3.symm +
        ((m : ℂ) + 1) * ((m : ℂ) + 3) * hdiff0
    have hsum0 := (mul_eq_zero.mp hrmul).resolve_left hr0
    exact eq_neg_of_add_eq_zero_left hsum0
  -- Combine (1) and (2) to get `4j ∈ Z(∂² f)` and then `4j ∈ Z(f)` for all `j ≥ 1`
  have h4j_dW2 : ∀ {f : ℂ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ j : ℕ, VanishOn r U f ((4 * j + 2 : ℕ) : ℤ)) →
      ∀ j : ℕ, 1 ≤ j → VanishOn r U (dW (dW f)) ((4 * j : ℕ) : ℤ) := by
    intro f hf hC j hj v hv
    have hC_dW : ∀ i : ℕ, VanishOn r U (dW f) ((4 * i + 2 : ℕ) : ℤ) :=
      fun i ↦ vanishOn_dW hU hf (hC i)
    have hC_dB : ∀ i : ℕ, VanishOn r U (dBarW f) ((4 * i + 2 : ℕ) : ℤ) :=
      fun i ↦ vanishOn_dBarW hU hf (hC i)
    have hC_dW2 : ∀ i : ℕ, VanishOn r U (dW (dW f)) ((4 * i + 2 : ℕ) : ℤ) :=
      fun i ↦ vanishOn_dW hU (contDiff_dW hf) (hC_dW i)
    have hC_dB2 : ∀ i : ℕ, VanishOn r U (dBarW (dBarW f)) ((4 * i + 2 : ℕ) : ℤ) :=
      fun i ↦ vanishOn_dBarW hU (contDiff_dBarW hf) (hC_dB i)
    have hC_mix : ∀ i : ℕ, VanishOn r U (dW (dBarW f)) ((4 * i + 2 : ℕ) : ℤ) :=
      fun i ↦ vanishOn_dW hU (contDiff_dBarW hf) (hC_dB i)
    have hlin1 := hid2 hf hC j hj v hv
    have hlin2 := hid2 (contDiff_dW (contDiff_dBarW hf)) hC_mix j hj v hv
    have heig1 := hid1 (contDiff_dW (contDiff_dW hf)) hC_dW2 j hj v hv
    have heig2 := hid1 (contDiff_dBarW (contDiff_dBarW hf)) hC_dB2 (j + 1) (by omega) v hv
    have hcomm1 : circleFourierCoeff r (dW (dW (dW (dBarW f)))) ((4 * j : ℕ) : ℤ) v =
        circleFourierCoeff r (dW (dBarW (dW (dW f)))) ((4 * j : ℕ) : ℤ) v := by
      simp only [circleFourierCoeff_eq]; congr 1
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      have h1 : dW (dBarW f) = dBarW (dW f) := funext (dW_dBarW_comm hf)
      have h2 : dW (dBarW (dW f)) = dBarW (dW (dW f)) := funext (dW_dBarW_comm (contDiff_dW hf))
      rw [h1, h2]
    have hcomm2 : circleFourierCoeff r (dBarW (dBarW (dW (dBarW f)))) ((4 * (j + 1) : ℕ) : ℤ) v =
        circleFourierCoeff r (dW (dBarW (dBarW (dBarW f)))) ((4 * (j + 1) : ℕ) : ℤ) v := by
      simp only [circleFourierCoeff_eq]; congr 1
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      have h1 : dBarW (dW (dBarW f)) = dW (dBarW (dBarW f)) :=
        (funext (dW_dBarW_comm (contDiff_dBarW hf))).symm
      have h2 : dBarW (dW (dBarW (dBarW f))) = dW (dBarW (dBarW (dBarW f))) :=
        (funext (dW_dBarW_comm (contDiff_dBarW (contDiff_dBarW hf)))).symm
      rw [h1, h2]
    rw [hcomm1, hcomm2] at hlin2
    set m : ℂ := ((4 * j : ℕ) : ℂ)
    set x := circleFourierCoeff r (dW (dW f)) ((4 * j : ℕ) : ℤ) v
    set y := circleFourierCoeff r (dBarW (dBarW f)) ((4 * (j + 1) : ℕ) : ℤ) v
    have hm4 : ((4 * (j + 1) : ℕ) : ℂ) = m + 4 := by simp only [m]; push_cast; ring
    rw [hm4] at heig2
    have h8 : (-2 * (r : ℂ) ^ 2) * (8 * (m + 2) * x) = 0 := by
      have hcomb : (m + 1) * (m + 3) * ((m - 1) * x + (m + 5) * y) = 0 := by
        have hstep : (-2 * (r : ℂ) ^ 2) * ((m + 3) * circleFourierCoeff r (dW (dBarW (dW (dW f))))
            ((4 * j : ℕ) : ℤ) v + (m + 1) * circleFourierCoeff r (dW (dBarW (dBarW (dBarW f))))
            ((4 * (j + 1) : ℕ) : ℤ) v) = 0 := by
          linear_combination (-2 * (r : ℂ) ^ 2) * hlin2
        have heq : (m + 1) * (m + 3) * ((m - 1) * x + (m + 5) * y) =
            (m + 3) * ((m ^ 2 - 1) * x) + (m + 1) * (((m + 4) ^ 2 - 1) * y) := by ring
        rw [heq, heig1, heig2]
        linear_combination hstep
      have hne1 : m + 1 ≠ 0 := by
        have : (0 : ℝ) < (4 * j : ℕ) + 1 := by positivity
        intro h0; have := congrArg Complex.re h0; simp [m] at this; linarith
      have hne3 : m + 3 ≠ 0 := by
        have : (0 : ℝ) < (4 * j : ℕ) + 3 := by positivity
        intro h0; have := congrArg Complex.re h0; simp [m] at this; linarith
      have hxy : (m - 1) * x + (m + 5) * y = 0 :=
        (mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero hne1 hne3)
      have hx0 : 8 * (m + 2) * x = 0 := by
        linear_combination (m + 5) * hlin1 - (m + 1) * hxy
      rw [hx0, mul_zero]
    have hne_coeff : (-2 * (r : ℂ) ^ 2) * (8 * (m + 2)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0))
        (mul_ne_zero (by norm_num) ?_)
      intro h0
      have hm : m + 2 = ((4 * j + 2 : ℕ) : ℂ) := by simp only [m]; push_cast; ring
      rw [hm, Nat.cast_eq_zero] at h0
      omega
    have : ((-2 * (r : ℂ) ^ 2) * (8 * (m + 2))) * x = 0 := by linear_combination h8
    exact (mul_eq_zero.mp this).resolve_left hne_coeff
  intro f hf hC
  -- Now deduce `4j ∈ Z(f)` for every `j ≥ 1`
  have h4j : ∀ j : ℕ, 1 ≤ j → VanishOn r U f ((4 * j : ℕ) : ℤ) := by
    intro j hj v hv
    have hC_mix : ∀ i : ℕ, VanishOn r U (dW (dBarW f)) ((4 * i + 2 : ℕ) : ℤ) :=
      fun i ↦ vanishOn_dW hU (contDiff_dBarW hf) (vanishOn_dBarW hU hf (hC i))
    have h1 := hid1 hf hC j hj v hv
    have h2 := hid1 (contDiff_dW (contDiff_dBarW hf)) hC_mix j hj v hv
    have hcomm : dW (dBarW (dW (dBarW f))) = dW (dW (dBarW (dBarW f))) := by
      funext z
      have h1 : dBarW (dW (dBarW f)) = dW (dBarW (dBarW f)) :=
        (funext (dW_dBarW_comm (contDiff_dBarW hf))).symm
      rw [h1]
    have hC_dB2 : ∀ i : ℕ, VanishOn r U (dBarW (dBarW f)) ((4 * i + 2 : ℕ) : ℤ) :=
      fun i ↦ vanishOn_dBarW hU (contDiff_dBarW hf) (vanishOn_dBarW hU hf (hC i))
    have hzero := h4j_dW2 (contDiff_dBarW (contDiff_dBarW hf)) hC_dB2 j hj v hv
    rw [hcomm, hzero, mul_zero] at h2
    have hsq : (((4 * j : ℕ) : ℂ) ^ 2 - 1) ^ 2 *
        circleFourierCoeff r f ((4 * j : ℕ) : ℤ) v = 0 := by
      linear_combination (((4 * j : ℕ) : ℂ) ^ 2 - 1) * h1 - 2 * (r : ℂ) ^ 2 * h2
    have hne : (((4 * j : ℕ) : ℂ) ^ 2 - 1) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 ?_
      intro h0; have := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
      have hre : (((4 * j : ℕ) : ℂ) ^ 2).re = ((4 * j : ℕ) : ℝ) ^ 2 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre] at this
      have hj4 : (4 : ℝ) ≤ (4 * j : ℕ) := by exact_mod_cast (show 4 ≤ 4 * j by omega)
      nlinarith
    exact (mul_eq_zero.mp hsq).resolve_left hne
  -- Now every `k ≥ 2` is either `4j`, `4j + 2`, or isolated between them!
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hq : 1 ≤ m / 4 := by omega
    have := h4j (m / 4) hq
    convert this using 1; omega
  · have hq : 1 ≤ m / 4 := by omega
    refine vanishOn_step1 hU hf (by omega) ?_ ?_
    · convert h4j (m / 4) hq using 1; omega
    · convert hC (m / 4) using 1; omega
  · convert hC (m / 4) using 1; omega
  · refine vanishOn_step1 hU hf (by omega) ?_ ?_
    · convert hC (m / 4) using 1; omega
    · convert h4j (m / 4 + 1) (by omega) using 1; omega

/-- **Step 3 for non-square tables** (`wobbly28.tex`, line 671): if `¬ T.IsSquare` and
`N ⊆ Z(f)`, then `k ∈ Z(f)` for every `k ≥ 2`. -/
private theorem vanishOn_step3_nonSquare (T : RigidTable) (hnsq : ¬ T.IsSquare)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hN : ∀ k : ℤ, T.modeMultiplier k ≠ 0 → VanishOn T.radius U f k) :
    ∀ k : ℤ, 2 ≤ k → VanishOn T.radius U f k := by
  have hr : T.radius ≠ 0 := T.radius_pos.ne'
  have h2 : VanishOn T.radius U f 2 := hN 2 T.modeMultiplier_two_ne_zero
  have h3_or_4 : T.modeMultiplier 3 ≠ 0 ∨ T.modeMultiplier 4 ≠ 0 := by
    by_cases h3 : T.modeMultiplier 3 = 0
    · right
      have hRect : T.IsRectangle :=
        T.three_mem_degenerateModes_iff.2.mp (T.three_mem_degenerateModes_iff.1.mp h3)
      intro h4
      exact hnsq (hRect.modeMultiplier_four_eq_zero_iff.mp h4)
    · exact Or.inl h3
  have h3 : VanishOn T.radius U f 3 := by
    rcases h3_or_4 with hm3 | hm4
    · exact hN 3 hm3
    · exact vanishOn_step1 hU hf (by norm_num) h2 (hN 4 hm4)
  -- For any `M : ℕ`, find `n ≥ M` with `n + 2, n + 3 ∈ Z(f)` via compactness of `(S^1)^4`
  have hpair : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
      VanishOn T.radius U f ((n + 2 : ℕ) : ℤ) ∧ VanishOn T.radius U f ((n + 3 : ℕ) : ℤ) := by
    intro M
    have hshift_close : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, M ≤ n ∧
        ∀ E : TableLeg, ‖T.unitFoot E ^ n - 1‖ < δ := by
      intro δ hδ
      let K : Set (TableLeg → ℂ) := Set.univ.pi fun _ ↦ Metric.sphere (0 : ℂ) 1
      have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1
      let seq : ℕ → (TableLeg → ℂ) := fun j E ↦ T.unitFoot E ^ j
      have hseq_mem : ∀ j : ℕ, seq j ∈ K := fun j E _ ↦ by
        simp [seq, T.norm_unitFoot]
      obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hseq_mem
      have hcauchy : CauchySeq (seq ∘ φ) := hφ_lim.cauchySeq
      rw [Metric.cauchySeq_iff] at hcauchy
      obtain ⟨N, hN_c⟩ := hcauchy δ hδ
      let j₁ := N
      let j₂ := N + M + 1
      have hlt : φ j₁ < φ j₂ := hφ_mono (by omega)
      have hdiff_ge : M ≤ φ j₂ - φ j₁ := by
        have hstep : ∀ a b : ℕ, a ≤ b → b - a ≤ φ b - φ a := by
          intro a b hab
          have : ∀ t : ℕ, t ≤ φ (a + t) - φ a := by
            intro t; induction t with
            | zero => omega
            | succ t iht =>
              have h0 : φ a ≤ φ (a + t) := hφ_mono.monotone (by omega)
              have h1 : φ (a + t) < φ (a + (t + 1)) := hφ_mono (by omega)
              omega
          have h := this (b - a)
          rwa [Nat.add_sub_cancel' hab] at h
        have := hstep j₁ j₂ (by omega)
        omega
      refine ⟨φ j₂ - φ j₁, hdiff_ge, fun E ↦ ?_⟩
      have hdist : dist (seq (φ j₂)) (seq (φ j₁)) < δ := hN_c j₂ (by omega) j₁ le_rfl
      have hdistE : dist (seq (φ j₂) E) (seq (φ j₁) E) < δ :=
        lt_of_le_of_lt (dist_le_pi_dist _ _ E) hdist
      rw [Complex.dist_eq] at hdistE
      have hpow : T.unitFoot E ^ (φ j₂) - T.unitFoot E ^ (φ j₁) =
          T.unitFoot E ^ (φ j₁) * (T.unitFoot E ^ (φ j₂ - φ j₁) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
      have hnorm : ‖T.unitFoot E ^ (φ j₂) - T.unitFoot E ^ (φ j₁)‖ =
          ‖T.unitFoot E ^ (φ j₂ - φ j₁) - 1‖ := by
        rw [hpow, norm_mul, norm_pow, T.norm_unitFoot, one_pow, one_mul]
      simpa [seq, hnorm] using hdistE
    have hmul_close : ∀ (n : ℕ) (k : ℤ) (δ : ℝ),
        (∀ E : TableLeg, ‖T.unitFoot E ^ n - 1‖ < δ) →
        ‖T.modeMultiplier ((n : ℤ) + k) - T.modeMultiplier k‖ ≤ 2 * δ := by
      intro n k δ hδ
      have hsub : T.modeMultiplier ((n : ℤ) + k) - T.modeMultiplier k =
          -(∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ k * (T.unitFoot E ^ n - 1)) := by
        have h1 : T.modeMultiplier ((n : ℤ) + k) - T.modeMultiplier k =
            -((∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ ((n : ℤ) + k)) -
              ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ k) := by
          simp only [RigidTable.modeMultiplier_eq]; ring
        rw [h1, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun E _ ↦ ?_
        rw [zpow_add₀ (T.unitFoot_ne_zero E), zpow_natCast]
        ring
      rw [hsub, norm_neg]
      calc
        ‖∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ k * (T.unitFoot E ^ n - 1)‖
          ≤ ∑ E : TableLeg, ‖(T.cWeight E : ℂ) * T.unitFoot E ^ k * (T.unitFoot E ^ n - 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ E : TableLeg, |T.cWeight E| * δ := by
            refine Finset.sum_le_sum fun E _ ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow, T.norm_unitFoot,
              one_zpow, mul_one]
            exact mul_le_mul_of_nonneg_left (hδ E).le (abs_nonneg _)
        _ = (∑ E : TableLeg, |T.cWeight E|) * δ := (Finset.sum_mul ..).symm
        _ = 2 * δ := by rw [T.sum_abs_cWeight]
    rcases h3_or_4 with hm3 | hm4
    · set δ := min ‖T.modeMultiplier 2‖ ‖T.modeMultiplier 3‖ / 4
      have hδ : 0 < δ := by
        have h1 : 0 < ‖T.modeMultiplier 2‖ := norm_pos_iff.mpr T.modeMultiplier_two_ne_zero
        have h2' : 0 < ‖T.modeMultiplier 3‖ := norm_pos_iff.mpr hm3
        positivity
      obtain ⟨n, hnM, hn⟩ := hshift_close δ hδ
      have h2' : T.modeMultiplier ((n : ℤ) + 2) ≠ 0 := by
        intro h0
        have := hmul_close n 2 δ hn
        rw [h0, zero_sub, norm_neg] at this
        have : δ ≤ ‖T.modeMultiplier 2‖ / 4 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hpos : 0 < ‖T.modeMultiplier 2‖ := norm_pos_iff.mpr T.modeMultiplier_two_ne_zero
        linarith
      have h3' : T.modeMultiplier ((n : ℤ) + 3) ≠ 0 := by
        intro h0
        have := hmul_close n 3 δ hn
        rw [h0, zero_sub, norm_neg] at this
        have : δ ≤ ‖T.modeMultiplier 3‖ / 4 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have hpos : 0 < ‖T.modeMultiplier 3‖ := norm_pos_iff.mpr hm3
        linarith
      exact ⟨n, hnM, by simpa using hN _ h2', by simpa using hN _ h3'⟩
    · set δ := min ‖T.modeMultiplier 2‖ ‖T.modeMultiplier 4‖ / 4
      have hδ : 0 < δ := by
        have h1 : 0 < ‖T.modeMultiplier 2‖ := norm_pos_iff.mpr T.modeMultiplier_two_ne_zero
        have h2' : 0 < ‖T.modeMultiplier 4‖ := norm_pos_iff.mpr hm4
        positivity
      obtain ⟨n, hnM, hn⟩ := hshift_close δ hδ
      have h2' : T.modeMultiplier ((n : ℤ) + 2) ≠ 0 := by
        intro h0
        have := hmul_close n 2 δ hn
        rw [h0, zero_sub, norm_neg] at this
        have : δ ≤ ‖T.modeMultiplier 2‖ / 4 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hpos : 0 < ‖T.modeMultiplier 2‖ := norm_pos_iff.mpr T.modeMultiplier_two_ne_zero
        linarith
      have h4' : T.modeMultiplier ((n : ℤ) + 4) ≠ 0 := by
        intro h0
        have := hmul_close n 4 δ hn
        rw [h0, zero_sub, norm_neg] at this
        have : δ ≤ ‖T.modeMultiplier 4‖ / 4 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have hpos : 0 < ‖T.modeMultiplier 4‖ := norm_pos_iff.mpr hm4
        linarith
      have hz2 : VanishOn T.radius U f ((n + 2 : ℕ) : ℤ) := by simpa using hN _ h2'
      have hz4 : VanishOn T.radius U f ((n + 4 : ℕ) : ℤ) := by simpa using hN _ h4'
      have hz3 : VanishOn T.radius U f ((n + 3 : ℕ) : ℤ) :=
        vanishOn_step1 hU hf (by omega) (by convert hz2 using 1; omega)
          (by convert hz4 using 1; omega)
      exact ⟨n, hnM, hz2, hz3⟩
  intro k hk
  by_cases h23 : k ≤ 3
  · have : k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl
    · exact h2
    · exact h3
  · obtain ⟨n, hn, hn2, hn3⟩ := hpair (k.toNat + 4)
    have hblock := vanishOn_step2 hr hU (n - 3) 4 (fun j hj _ ↦ by omega) hf h3
      (by convert hn2 using 1; omega) (by convert hn3 using 1; omega)
    exact hblock k (by omega) (by omega)

/-- **Step 4** (modes `0, ±1`, `wobbly28.tex`, line 683): for a smooth real-valued function `g` on
`ℂ` whose circle Fourier coefficients vanish on `ball v₀ R` for all `|k| ≥ 2`, `g` equals a
paraboloid on `sweptRegion (ball v₀ R) r`. -/
private theorem paraboloid_of_smooth_vanishOn_ge_two {r : ℝ} (hr : 0 < r) {v₀ : ℂ} {R : ℝ}
    {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hZ : ∀ k : ℤ, 2 ≤ |k| → VanishOn r (Metric.ball v₀ R) (fun x ↦ (g x : ℂ)) k) :
    ∃ (a c : ℝ) (b : ℂ), ∀ x ∈ sweptRegion (Metric.ball v₀ R) r,
      g x = a + inner ℝ b x + c * ‖x‖ ^ 2 := by
  set U := Metric.ball v₀ R
  have hU : IsOpen U := Metric.isOpen_ball
  let f : ℂ → ℂ := fun x ↦ (g x : ℂ)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealCLM.contDiff.comp hg
  have hG0_cd : ContDiff ℝ (⊤ : ℕ∞) (circleFourierCoeff r f 0) :=
    contDiff_circleFourierCoeff r hf 0
  have hG0_real : ∀ v : ℂ, (circleFourierCoeff r f 0 v).im = 0 := by
    intro v
    have heq : circleFourierCoeff r f 0 v =
        (((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g (v + (r : ℂ) * rot φ) : ℝ) : ℂ) := by
      simp only [circleFourierCoeff_eq, Int.cast_zero, zero_mul, neg_zero, rot_zero, mul_one, f,
        Complex.real_smul, Complex.ofReal_mul]
      congr 1
      exact (Complex.ofRealCLM.intervalIntegral_comp_comm
        ((hg.continuous.comp (continuous_const.add
          (continuous_const.mul rot_continuous))).intervalIntegrable _ _))
    rw [heq, Complex.ofReal_im]
  -- Eq. (4.6) at `k = 1` gives `G_1 = r * ∂ G_0` on `U`
  have hG1_eq : ∀ v ∈ U, circleFourierCoeff r f 1 v =
      (r : ℂ) * dW (circleFourierCoeff r f 0) v := by
    intro v hv
    have hrec := circleFourierCoeff_rec r hf 1 v
    have h2 : circleFourierCoeff r (dBarW f) (1 + 1) v = 0 :=
      vanishOn_dBarW hU hf (hZ 2 (by norm_num)) v hv
    rw [h2, sub_zero, Int.cast_one, one_mul, sub_self, ← dW_circleFourierCoeff r hf 0 v] at hrec
    exact hrec
  -- Eq. (4.6) at `k = 2` gives `1 ∈ Z(∂ f)`
  have h1_dW : VanishOn r U (dW f) 1 := by
    intro v hv
    have hrec := circleFourierCoeff_rec r hf 2 v
    have h2 : circleFourierCoeff r f 2 v = 0 := hZ 2 (by norm_num) v hv
    have h3 : circleFourierCoeff r (dBarW f) (2 + 1) v = 0 :=
      vanishOn_dBarW hU hf (hZ 3 (by norm_num)) v hv
    rw [h2, mul_zero, h3, sub_zero] at hrec
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simpa using (mul_eq_zero.mp hrec.symm).resolve_left hr0
  -- Eq. (4.6) for `∂ f` at `k = 1` gives `0 ∈ Z(∂² f)`, i.e. `∂² G_0 = 0` on `U`
  have h0_dW2 : ∀ v ∈ U, dW (dW (circleFourierCoeff r f 0)) v = 0 := by
    intro v hv
    have hrec := circleFourierCoeff_rec r (contDiff_dW hf) 1 v
    have h1 : circleFourierCoeff r (dW f) 1 v = 0 := h1_dW v hv
    have h2 : circleFourierCoeff r (dBarW (dW f)) (1 + 1) v = 0 :=
      vanishOn_dBarW hU (contDiff_dW hf) (vanishOn_dW hU hf (hZ 2 (by norm_num))) v hv
    rw [h1, mul_zero, h2, sub_zero] at hrec
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have h0 : circleFourierCoeff r (dW (dW f)) 0 v = 0 := by
      simpa using (mul_eq_zero.mp hrec.symm).resolve_left hr0
    have hd0 : dW (circleFourierCoeff r f 0) = circleFourierCoeff r (dW f) 0 :=
      funext (dW_circleFourierCoeff r hf 0)
    rw [hd0, dW_circleFourierCoeff r (contDiff_dW hf) 0]
    exact h0
  let A : ℂ → ℂ := dW (circleFourierCoeff r f 0)
  let C : ℂ → ℂ := dBarW A
  have hA_cd : ContDiff ℝ (⊤ : ℕ∞) A := contDiff_dW hG0_cd
  have hC_cd : ContDiff ℝ (⊤ : ℕ∞) C := contDiff_dBarW hA_cd
  -- `C = ∂̄ ∂ G_0` is real-valued
  have hC_real : ∀ v : ℂ, (C v).im = 0 := by
    intro v
    have hstarC : star (C v) = C v := by
      have h1 : dBarW (circleFourierCoeff r f 0) = fun z ↦ star (A z) :=
        funext (dBarW_conj_of_real_valued hG0_real)
      have hfd_conj : ∀ w : ℂ, fderiv ℝ (fun z ↦ star (A z)) v w = star (fderiv ℝ A v w) := by
        intro w
        have h := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp v
          (hA_cd.differentiable (by simp) v).hasFDerivAt).fderiv
        exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) h
      have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
        rw [map_div₀, map_one, map_ofNat]
      have hstep : dW (dBarW (circleFourierCoeff r f 0)) v = star (dBarW A v) := by
        rw [h1, dW_eq, dBarW_eq, hfd_conj 1, hfd_conj Complex.I, star_mul', star_add, star_mul',
          Complex.star_def, hhalf, Complex.conj_I, ← Complex.star_def]
        ring
      rw [← hstep, dW_dBarW_comm hG0_cd v]
    have := congrArg Complex.im hstarC
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hdW_C : ∀ v ∈ U, dW C v = 0 := by
    intro v hv
    rw [show dW C v = dBarW (dW A) v from dW_dBarW_comm hA_cd v]
    have hev : dW A =ᶠ[𝓝 v] fun _ ↦ (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hv, fun x hx ↦ h0_dW2 x hx⟩
    rw [dBarW_eq, hev.fderiv_eq, (hasFDerivAt_const (0 : ℂ) v).fderiv]; simp
  have hdBarW_C : ∀ v ∈ U, dBarW C v = 0 := fun v hv ↦ by
    rw [dBarW_conj_of_real_valued hC_real v, hdW_C v hv, star_zero]
  obtain ⟨cC, hcC⟩ := is_const_on_ball_of_dW_dBarW hC_cd hdW_C hdBarW_C
  let c : ℝ := cC.re
  have hc_eq : ∀ v ∈ U, C v = (c : ℂ) := by
    intro v hv
    rw [hcC v hv]
    apply Complex.ext
    · simp [c]
    · have := hC_real v; rw [hcC v hv] at this; simp [this]
  -- Integrate `A(v) - c * star v`: both `∂` and `∂̄` vanish on `U`!
  have hstar_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ star z) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff
  have hstar_dW : ∀ z : ℂ, dW (fun x : ℂ ↦ star x) z = 0 := fun z ↦ by
    have hfd : fderiv ℝ (fun x : ℂ ↦ star x) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.fderiv
    rw [dW_eq, hfd]; simp [Complex.conjCLE]
  have hstar_dBarW : ∀ z : ℂ, dBarW (fun x : ℂ ↦ star x) z = 1 := fun z ↦ by
    have hfd : fderiv ℝ (fun x : ℂ ↦ star x) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.fderiv
    rw [dBarW_eq, hfd]; simp [Complex.conjCLE]; ring
  let h₁ : ℂ → ℂ := fun v ↦ A v - (c : ℂ) * star v
  have hh₁_cd : ContDiff ℝ (⊤ : ℕ∞) h₁ := hA_cd.sub (contDiff_const.mul hstar_cd)
  have hh₁_fderiv : ∀ v w : ℂ, fderiv ℝ h₁ v w =
      fderiv ℝ A v w - (c : ℂ) * fderiv ℝ (fun x : ℂ ↦ star x) v w := by
    intro v w
    have ha : HasFDerivAt h₁
        (fderiv ℝ A v - (c : ℂ) • fderiv ℝ (fun x : ℂ ↦ star x) v) v := by
      convert (hA_cd.differentiable (by simp) v).hasFDerivAt.sub
        ((hstar_cd.differentiable (by simp) v).hasFDerivAt.const_smul (c : ℂ)) using 1
    simpa [smul_eq_mul] using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) ha.fderiv
  have hh₁_dW : ∀ v ∈ U, dW h₁ v = 0 := fun v hv ↦ by
    have : dW h₁ v = dW A v - (c : ℂ) * dW (fun x : ℂ ↦ star x) v := by
      rw [dW_eq, dW_eq, dW_eq, hh₁_fderiv v 1, hh₁_fderiv v Complex.I]; ring
    rw [this, h0_dW2 v hv, hstar_dW v]; ring
  have hh₁_dBarW : ∀ v ∈ U, dBarW h₁ v = 0 := fun v hv ↦ by
    have : dBarW h₁ v = C v - (c : ℂ) * dBarW (fun x : ℂ ↦ star x) v := by
      rw [dBarW_eq, show C = dBarW A from rfl, dBarW_eq, dBarW_eq, hh₁_fderiv v 1,
        hh₁_fderiv v Complex.I]
      ring
    rw [this, hc_eq v hv, hstar_dBarW v]; ring
  obtain ⟨β, hβ⟩ := is_const_on_ball_of_dW_dBarW hh₁_cd hh₁_dW hh₁_dBarW
  have hA_eq : ∀ v ∈ U, A v = β + (c : ℂ) * star v := fun v hv ↦ by
    have := hβ v hv; simp only [h₁] at this; linear_combination this
  -- Integrate `G_0(v) - (β v + star β * star v + c ‖v‖²)`: real-valued with `∂ = 0` on `U`!
  let qBase : ℂ → ℂ := fun v ↦ β * v + star β * star v + (c : ℂ) * (v * star v)
  have hqBase_cd : ContDiff ℝ (⊤ : ℕ∞) qBase :=
    ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hstar_cd)).add
      (contDiff_const.mul (contDiff_id.mul hstar_cd))
  have hqBase_real : ∀ v : ℂ, (qBase v).im = 0 := fun v ↦ by
    have hstarq : star (qBase v) = qBase v := by
      simp only [qBase, star_add, star_mul', star_star]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring
    have := congrArg Complex.im hstarq
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hqBase_dW : ∀ v : ℂ, dW qBase v = β + (c : ℂ) * star v := by
    intro v
    have hfd : ∀ w : ℂ, fderiv ℝ qBase v w =
        β * w + star β * star w + (c : ℂ) * (w * star v + v * star w) := by
      intro w
      have hid : HasFDerivAt (fun x : ℂ ↦ x) (ContinuousLinearMap.id ℝ ℂ) v := hasFDerivAt_id v
      have hst : HasFDerivAt (fun x : ℂ ↦ star x) (Complex.conjCLE : ℂ →L[ℝ] ℂ) v :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
      have hprod : HasFDerivAt (fun x : ℂ ↦ x * star x)
          (v • (Complex.conjCLE : ℂ →L[ℝ] ℂ) + (star v) • ContinuousLinearMap.id ℝ ℂ) v :=
        hid.mul hst
      have htot : HasFDerivAt qBase
          (β • ContinuousLinearMap.id ℝ ℂ + (star β) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) +
            (c : ℂ) • (v • (Complex.conjCLE : ℂ →L[ℝ] ℂ) +
              (star v) • ContinuousLinearMap.id ℝ ℂ)) v :=
        ((hid.const_smul β).add (hst.const_smul (star β))).add (hprod.const_smul (c : ℂ))
      rw [htot.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      have hcw : (Complex.conjCLE : ℂ →L[ℝ] ℂ) w = star w := rfl
      rw [hcw]
      ring
    rw [dW_eq, hfd 1, hfd Complex.I]
    simp only [star_one, Complex.star_def, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  let h₂ : ℂ → ℂ := fun v ↦ circleFourierCoeff r f 0 v - qBase v
  have hh₂_cd : ContDiff ℝ (⊤ : ℕ∞) h₂ := hG0_cd.sub hqBase_cd
  have hh₂_real : ∀ v : ℂ, (h₂ v).im = 0 := fun v ↦ by
    simp only [h₂, Complex.sub_im, hG0_real v, hqBase_real v, sub_zero]
  have hh₂_dW : ∀ v ∈ U, dW h₂ v = 0 := fun v hv ↦ by
    have hfd : ∀ w : ℂ, fderiv ℝ h₂ v w =
        fderiv ℝ (circleFourierCoeff r f 0) v w - fderiv ℝ qBase v w := fun w ↦ by
      have ha : HasFDerivAt h₂
          (fderiv ℝ (circleFourierCoeff r f 0) v - fderiv ℝ qBase v) v := by
        convert (hG0_cd.differentiable (by simp) v).hasFDerivAt.sub
          (hqBase_cd.differentiable (by simp) v).hasFDerivAt using 1
      simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) ha.fderiv
    have : dW h₂ v = A v - dW qBase v := by
      rw [dW_eq, show A = dW (circleFourierCoeff r f 0) from rfl, dW_eq, dW_eq, hfd 1,
        hfd Complex.I]
      ring
    rw [this, hA_eq v hv, hqBase_dW v, sub_self]
  have hh₂_dBarW : ∀ v ∈ U, dBarW h₂ v = 0 := fun v hv ↦ by
    rw [dBarW_conj_of_real_valued hh₂_real v, hh₂_dW v hv, star_zero]
  obtain ⟨αC, hαC⟩ := is_const_on_ball_of_dW_dBarW hh₂_cd hh₂_dW hh₂_dBarW
  let α : ℝ := αC.re
  have hG0_eq : ∀ v ∈ U, circleFourierCoeff r f 0 v = (α : ℂ) + qBase v := by
    intro v hv
    have hsub := hαC v hv
    have him : αC.im = 0 := by have := hh₂_real v; rwa [hsub] at this
    have hα_eq : αC = (α : ℂ) := by apply Complex.ext <;> simp [α, him]
    simp only [h₂] at hsub
    rw [hα_eq] at hsub
    linear_combination hsub
  -- Construct the exact paraboloid `p(x) = (α - c r²) + ⟨2 • star β, x⟩ + c ‖x‖²`
  let a : ℝ := α - c * r ^ 2
  let b : ℂ := (2 : ℝ) • star β
  let p : ℂ → ℝ := fun x ↦ a + inner ℝ b x + c * ‖x‖ ^ 2
  refine ⟨a, c, b, ?_⟩
  -- Compute Fourier coefficients of `p` on every circle `v + r e^{iφ}`, `v ∈ U`
  have hp_expand : ∀ (v : ℂ) (φ : ℝ), (p (v + (r : ℂ) * rot φ) : ℂ) =
      ((α : ℂ) + qBase v) + ((r : ℂ) * (β + (c : ℂ) * star v)) * rot φ +
        ((r : ℂ) * (star β + (c : ℂ) * v)) * rot (-φ) := by
    intro v φ
    have hp_c : (p (v + (r : ℂ) * rot φ) : ℂ) =
        (a : ℂ) + (β * (v + (r : ℂ) * rot φ) + star β * star (v + (r : ℂ) * rot φ)) +
          (c : ℂ) * (v * star v + (r : ℂ) * (star v * rot φ + v * rot (-φ)) + (r : ℂ) ^ 2) := by
      have h1 : ((inner ℝ b (v + (r : ℂ) * rot φ) : ℝ) : ℂ) =
          β * (v + (r : ℂ) * rot φ) + star β * star (v + (r : ℂ) * rot φ) := by
        rw [show b = (2 : ℝ) • star β from rfl, real_inner_smul_left,
          complex_inner_eq_re_star_mul, star_star]
        apply Complex.ext
        · simp; ring
        · simp; ring
      have h2 : ((‖v + (r : ℂ) * rot φ‖ ^ 2 : ℝ) : ℂ) =
          v * star v + (r : ℂ) * (star v * rot φ + v * rot (-φ)) + (r : ℂ) ^ 2 := by
        have hsq : ((‖v + (r : ℂ) * rot φ‖ ^ 2 : ℝ) : ℂ) =
            (v + (r : ℂ) * rot φ) * star (v + (r : ℂ) * rot φ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hsq, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
          ← rot_neg]
        have hr1 : rot φ * rot (-φ) = 1 := by rw [← rot_add, add_neg_cancel, rot_zero]
        linear_combination (r : ℂ) ^ 2 * hr1
      simp only [p, Complex.ofReal_add, Complex.ofReal_mul, h1, h2]
    rw [hp_c, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      ← rot_neg]
    simp only [a, qBase, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hint_rot : ∀ m : ℤ, ∫ φ in (0 : ℝ)..2 * Real.pi, rot ((m : ℝ) * φ) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte]
      have hmI : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
      have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦ ((m : ℂ) * Complex.I)⁻¹ * rot ((m : ℝ) * t))
            (rot ((m : ℝ) * φ)) φ := by
        intro φ _
        have h1 : HasDerivAt (fun t : ℝ ↦ (((m : ℝ) * t : ℝ) : ℂ) * Complex.I)
            ((m : ℂ) * Complex.I) φ := by
          have heq : (fun t : ℝ ↦ (((m : ℝ) * t : ℝ) : ℂ) * Complex.I) =
              fun t : ℝ ↦ (t : ℂ) * ((m : ℂ) * Complex.I) := by funext t; push_cast; ring
          rw [heq]
          simpa using (hasDerivAt_id φ).ofReal_comp.mul_const ((m : ℂ) * Complex.I)
        have h2 := (h1.cexp).const_mul ((m : ℂ) * Complex.I)⁻¹
        convert h2 using 1
        · rfl
        · rw [show Complex.exp ((((m : ℝ) * φ : ℝ) : ℂ) * Complex.I) = rot ((m : ℝ) * φ) from rfl,
            mul_comm (rot _), ← mul_assoc, inv_mul_cancel₀ hmI, one_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((rot_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      rw [hftc, rot_int_two_pi m, mul_zero, rot_zero, sub_self]
  -- Show `g = p` on every circle centred at `v ∈ U` by Fourier uniqueness!
  rintro x ⟨v, hv, w, hw, rfl⟩
  set φ₀ := Complex.arg w
  have hw_eq : w = (r : ℂ) * rot φ₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw] at h
    exact h.symm
  have hdiff_zero : ∀ φ : ℝ, (g (v + (r : ℂ) * rot φ) : ℂ) - (p (v + (r : ℂ) * rot φ) : ℂ) = 0 := by
    refine eq_zero_of_fourier_eq_zero ?_ ?_ ?_
    · have hc1 : Continuous (fun φ : ℝ ↦ (g (v + (r : ℂ) * rot φ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (hg.continuous.comp (continuous_const.add (continuous_const.mul rot_continuous)))
      have hc2 : Continuous (fun φ : ℝ ↦ (p (v + (r : ℂ) * rot φ) : ℂ)) := by
        simp_rw [hp_expand v]
        exact (continuous_const.add (continuous_const.mul rot_continuous)).add
          (continuous_const.mul (rot_continuous.comp continuous_neg))
      exact hc1.sub hc2
    · intro φ; dsimp only; rw [rot_add_two_pi]
    · intro k
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
      have hG_p : circleFourierCoeff r (fun y ↦ (p y : ℂ)) k v =
          if k = 0 then (α : ℂ) + qBase v
          else if k = 1 then (r : ℂ) * (β + (c : ℂ) * star v)
          else if k = -1 then (r : ℂ) * (star β + (c : ℂ) * v)
          else 0 := by
        rw [circleFourierCoeff_eq]
        have hrew : (fun φ : ℝ ↦ (p (v + (r : ℂ) * rot φ) : ℂ) * rot (-(k * φ))) =
            fun φ : ℝ ↦
              ((α : ℂ) + qBase v) * rot (((-k : ℤ) : ℝ) * φ) +
              ((r : ℂ) * (β + (c : ℂ) * star v)) * rot (((1 - k : ℤ) : ℝ) * φ) +
              ((r : ℂ) * (star β + (c : ℂ) * v)) * rot (((-1 - k : ℤ) : ℝ) * φ) := by
          funext φ
          rw [hp_expand v φ]
          have h0 : rot (-(k * φ)) = rot (((-k : ℤ) : ℝ) * φ) := by congr 1; push_cast; ring
          have h1 : rot φ * rot (-(k * φ)) = rot (((1 - k : ℤ) : ℝ) * φ) := by
            rw [← rot_add]; congr 1; push_cast; ring
          have hm1 : rot (-φ) * rot (-(k * φ)) = rot (((-1 - k : ℤ) : ℝ) * φ) := by
            rw [← rot_add]; congr 1; push_cast; ring
          linear_combination ((α : ℂ) + qBase v) * h0 +
            ((r : ℂ) * (β + (c : ℂ) * star v)) * h1 +
            ((r : ℂ) * (star β + (c : ℂ) * v)) * hm1
        have hci : ∀ m : ℤ, IntervalIntegrable (fun φ : ℝ ↦ rot ((m : ℝ) * φ)) volume 0
            (2 * Real.pi) := fun m ↦
          (rot_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        rw [hrew,
          intervalIntegral.integral_add
            (((hci (-k)).const_mul _).add ((hci (1 - k)).const_mul _)) ((hci (-1 - k)).const_mul _),
          intervalIntegral.integral_add ((hci (-k)).const_mul _) ((hci (1 - k)).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hint_rot (-k), hint_rot (1 - k), hint_rot (-1 - k)]
        by_cases hk0 : k = 0
        · subst hk0; simp [Complex.real_smul]; field_simp [h2pi_ne]
        · by_cases hk1 : k = 1
          · subst hk1; simp [Complex.real_smul]; field_simp [h2pi_ne]
          · by_cases hkm1 : k = -1
            · subst hkm1; simp [Complex.real_smul]; field_simp [h2pi_ne]
            · have h1 : -k ≠ 0 := by omega
              have h2 : 1 - k ≠ 0 := by omega
              have h3 : -1 - k ≠ 0 := by omega
              simp [hk0, hk1, hkm1, h1, h2, h3]
      have hG_eq : circleFourierCoeff r f k v = circleFourierCoeff r (fun y ↦ (p y : ℂ)) k v := by
        rw [hG_p]
        by_cases hk0 : k = 0
        · subst hk0; simp [hG0_eq v hv]
        · by_cases hk1 : k = 1
          · subst hk1
            simp only [show (1 : ℤ) ≠ 0 by norm_num, ↓reduceIte]
            rw [hG1_eq v hv]
            exact congrArg ((r : ℂ) * ·) (hA_eq v hv)
          · by_cases hkm1 : k = -1
            · subst hkm1
              simp only [show (-1 : ℤ) ≠ 0 by norm_num, show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte]
              have hint1 : IntervalIntegrable
                  (fun φ : ℝ ↦ (g (v + (r : ℂ) * rot φ) : ℂ) * rot (-((1 : ℤ) * φ)))
                  volume 0 (2 * Real.pi) :=
                ((Complex.continuous_ofReal.comp
                  (hg.continuous.comp
                    (continuous_const.add (continuous_const.mul rot_continuous)))).mul
                  (rot_continuous.comp
                    (continuous_const.mul continuous_id).neg)).intervalIntegrable _ _
              rw [circleFourierCoeff_neg_real r g 1 v hint1, hG1_eq v hv]
              change star ((r : ℂ) * A v) = _
              rw [hA_eq v hv, star_mul', star_add, star_mul', star_star, Complex.star_def,
                Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def]
            · have hge : 2 ≤ |k| := by
                rcases le_or_gt 0 k with hkn | hkn
                · rw [abs_of_nonneg hkn]; omega
                · rw [abs_of_neg hkn]; omega
              simp only [hk0, hk1, hkm1, ↓reduceIte]
              exact hZ k hge v hv
      have hci_f : IntervalIntegrable (fun φ : ℝ ↦ (g (v + (r : ℂ) * rot φ) : ℂ) * rot (-(k * φ)))
          volume 0 (2 * Real.pi) :=
        ((Complex.continuous_ofReal.comp
          (hg.continuous.comp (continuous_const.add (continuous_const.mul rot_continuous)))).mul
          (rot_continuous.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable _ _
      have hci_p : IntervalIntegrable (fun φ : ℝ ↦ (p (v + (r : ℂ) * rot φ) : ℂ) * rot (-(k * φ)))
          volume 0 (2 * Real.pi) := by
        have hc_p : Continuous (fun φ : ℝ ↦ (p (v + (r : ℂ) * rot φ) : ℂ)) := by
          simp_rw [hp_expand v]
          exact (continuous_const.add (continuous_const.mul rot_continuous)).add
            (continuous_const.mul (rot_continuous.comp continuous_neg))
        exact (hc_p.mul
          (rot_continuous.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable _ _
      have hsub_int : ∫ φ in (0 : ℝ)..2 * Real.pi,
          ((g (v + (r : ℂ) * rot φ) : ℂ) - (p (v + (r : ℂ) * rot φ) : ℂ)) * rot (-(k * φ)) =
          (∫ φ in (0 : ℝ)..2 * Real.pi, (g (v + (r : ℂ) * rot φ) : ℂ) * rot (-(k * φ))) -
            ∫ φ in (0 : ℝ)..2 * Real.pi, (p (v + (r : ℂ) * rot φ) : ℂ) * rot (-(k * φ)) := by
        simp_rw [sub_mul]
        exact intervalIntegral.integral_sub hci_f hci_p
      rw [hsub_int]
      have hsmul := congrArg (fun z : ℂ ↦ (2 * Real.pi : ℝ) • z) hG_eq
      simp only [circleFourierCoeff_eq, smul_smul, mul_inv_cancel₀ h2pi_ne, one_smul] at hsmul
      exact sub_eq_zero.mpr hsmul
  have h0 := hdiff_zero φ₀
  rw [← hw_eq] at h0
  exact Complex.ofReal_injective (sub_eq_zero.mp h0)

/-- Smooth case of Proposition 4.13(a): if `g` is globally smooth and `G_k[g] = 0` on `ball v₀ R`
for every `k` with `m(k) ≠ 0`, then `g` is a paraboloid on `sweptRegion (ball v₀ R) T.radius`. -/
private theorem paraboloid_of_smooth_nondeg_zero (T : RigidTable) {v₀ : ℂ} {R : ℝ}
    {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hN : ∀ k : ℤ, T.modeMultiplier k ≠ 0 →
      VanishOn T.radius (Metric.ball v₀ R) (fun x ↦ (g x : ℂ)) k) :
    ∃ (a c : ℝ) (b : ℂ), ∀ x ∈ sweptRegion (Metric.ball v₀ R) T.radius,
      g x = a + inner ℝ b x + c * ‖x‖ ^ 2 := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ ↦ (g x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg
  have hpos : ∀ k : ℤ, 2 ≤ k → VanishOn T.radius (Metric.ball v₀ R) (fun x ↦ (g x : ℂ)) k := by
    by_cases hSq : T.IsSquare
    · refine vanishOn_step3_square T.radius_pos.ne' Metric.isOpen_ball hf fun j ↦ ?_
      refine hN _ ?_
      have hR := hSq.1
      have h4 : T.unitFoot .B ^ (4 : ℤ) = T.unitFoot .A ^ (4 : ℤ) := by
        have h0 := hR.modeMultiplier_four_eq_zero_iff.mpr hSq
        rw [hR.modeMultiplier_eq] at h0
        have h1 : (1 + (-1 : ℂ) ^ (4 : ℤ)) / 2 = 1 := by norm_num
        rw [h1, one_mul] at h0
        exact sub_eq_zero.mp h0
      have h4j : T.unitFoot .B ^ ((4 * j + 2 : ℕ) : ℤ) - T.unitFoot .A ^ ((4 * j + 2 : ℕ) : ℤ) =
          T.unitFoot .A ^ (4 * j : ℤ) * (T.unitFoot .B ^ (2 : ℤ) - T.unitFoot .A ^ (2 : ℤ)) := by
        have hB : T.unitFoot .B ^ ((4 * j : ℕ) : ℤ) = T.unitFoot .A ^ ((4 * j : ℕ) : ℤ) := by
          rw [show ((4 * j : ℕ) : ℤ) = 4 * (j : ℤ) by push_cast; ring, zpow_mul, zpow_mul, h4]
        rw [show ((4 * j + 2 : ℕ) : ℤ) = ((4 * j : ℕ) : ℤ) + 2 by omega,
          zpow_add₀ (T.unitFoot_ne_zero .B), zpow_add₀ (T.unitFoot_ne_zero .A), hB]
        push_cast; ring
      rw [hR.modeMultiplier_eq, h4j]
      have heven : (1 + (-1 : ℂ) ^ ((4 * j + 2 : ℕ) : ℤ)) / 2 = 1 := by
        rw [zpow_natCast, show 4 * j + 2 = 2 * (2 * j + 1) by omega, pow_mul]
        norm_num
      rw [heven, one_mul]
      have hm2 : T.unitFoot .B ^ (2 : ℤ) - T.unitFoot .A ^ (2 : ℤ) ≠ 0 := by
        have h2 := T.modeMultiplier_two_ne_zero
        rw [hR.modeMultiplier_eq] at h2
        simpa using h2
      exact mul_ne_zero (zpow_ne_zero _ (T.unitFoot_ne_zero .A)) hm2
    · exact vanishOn_step3_nonSquare T hSq Metric.isOpen_ball hf hN
  refine paraboloid_of_smooth_vanishOn_ge_two T.radius_pos hg fun k hk ↦ ?_
  by_cases hkn : 0 ≤ k
  · exact hpos k (by rwa [abs_of_nonneg hkn] at hk)
  · intro v hv
    have hkneg : 2 ≤ -k := by
      rw [abs_of_neg (not_le.mp hkn)] at hk
      exact hk
    have h1 := hpos (-k) hkneg v hv
    have hint : IntervalIntegrable
        (fun φ : ℝ ↦ (g (v + (T.radius : ℂ) * rot φ) : ℂ) * rot (-(((-k : ℤ) : ℝ) * φ)))
        volume 0 (2 * Real.pi) :=
      ((hf.continuous.comp (continuous_const.add (continuous_const.mul rot_continuous))).mul
        (rot_continuous.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable _ _
    have hneg := circleFourierCoeff_neg_real T.radius g (-k) v hint
    rw [neg_neg] at hneg
    rw [hneg, h1, star_zero]

/-! ### 4. Mollification Reduction, Proposition 4.13, and Theorem D -/

/-- Explicit 4-point recovery of paraboloid coefficients `(a, b, c)` from values at
`p₀, p₀ + s, p₀ - s, p₀ + s * I` (`s > 0`). -/
private theorem paraboloid_coeffs_eq {p₀ : ℂ} {s : ℝ} (hs : 0 < s) {a c : ℝ} {b : ℂ}
    {q : ℂ → ℝ} (hq : ∀ x ∈ ({p₀, p₀ + (s : ℂ), p₀ - (s : ℂ), p₀ + (s : ℂ) * Complex.I} : Set ℂ),
      q x = a + inner ℝ b x + c * ‖x‖ ^ 2) :
    c = (q (p₀ + (s : ℂ)) + q (p₀ - (s : ℂ)) - 2 * q p₀) / (2 * s ^ 2) ∧
    b.re = (q (p₀ + (s : ℂ)) - q (p₀ - (s : ℂ))) / (2 * s) - 2 * c * p₀.re ∧
    b.im = (q (p₀ + (s : ℂ) * Complex.I) - q p₀ - c * s ^ 2) / s - 2 * c * p₀.im ∧
    a = q p₀ - inner ℝ b p₀ - c * ‖p₀‖ ^ 2 := by
  have h0 : q p₀ = a + inner ℝ b p₀ + c * ‖p₀‖ ^ 2 := hq p₀ (by simp)
  have hp : q (p₀ + (s : ℂ)) = a + inner ℝ b (p₀ + (s : ℂ)) + c * ‖p₀ + (s : ℂ)‖ ^ 2 :=
    hq _ (by simp)
  have hm : q (p₀ - (s : ℂ)) = a + inner ℝ b (p₀ - (s : ℂ)) + c * ‖p₀ - (s : ℂ)‖ ^ 2 :=
    hq _ (by simp)
  have hi : q (p₀ + (s : ℂ) * Complex.I) =
      a + inner ℝ b (p₀ + (s : ℂ) * Complex.I) + c * ‖p₀ + (s : ℂ) * Complex.I‖ ^ 2 :=
    hq _ (by simp)
  simp only [complex_inner_eq, complex_norm_sq_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at h0 hp hm hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hs.ne']; linarith
  · field_simp [hs.ne']; linarith
  · field_simp [hs.ne']; linarith
  · rw [complex_inner_eq, complex_norm_sq_eq]; linarith

/-- **Proposition 4.13(a)** (`wobbly28.tex`, lines 635–638): on an open disc `U = Metric.ball v₀ R₀`
(`R₀ > 0`), a continuous terrain `g` on `sweptRegion U T.radius` satisfies `F_0^v ≡ 0` for all
`v ∈ U` if and only if `g(x) = a + ⟨b, x⟩ + c ‖x‖²` on `sweptRegion U T.radius`. -/
theorem RigidTable.idealWobble_shifted_eq_zero_iff (T : RigidTable) {v₀ : ℂ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) {g : ℂ → ℝ} (hg : ContinuousOn g (sweptRegion (Metric.ball v₀ R₀) T.radius)) :
    (∀ v ∈ Metric.ball v₀ R₀, ∀ θ : ℝ, T.idealWobble (fun x ↦ g (v + x)) θ = 0) ↔
      ∃ (a c : ℝ) (b : ℂ), ∀ x ∈ sweptRegion (Metric.ball v₀ R₀) T.radius,
        g x = a + inner ℝ b x + c * ‖x‖ ^ 2 := by
  constructor
  · intro hF0
    set U := Metric.ball v₀ R₀
    set Ω := sweptRegion U T.radius
    have hΩ_open : IsOpen Ω := isOpen_sweptRegion Metric.isOpen_ball T.radius
    -- Sequence of mollification scales `δ_n = R₀ / (4 * (n + 1))`
    let δ : ℕ → ℝ := fun n ↦ R₀ / (4 * ((n : ℝ) + 1))
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
    have hδ_lt : ∀ n : ℕ, 2 * δ n < R₀ := fun n ↦ by
      simp only [δ]
      have h1 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + 1)) atTop atTop :=
        h1.const_mul_atTop (by norm_num)
      simpa [δ, div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp h2).const_mul R₀
    -- Mollified terrains `g_n = ρ_n ⋆ (indicator K_n g)`
    let K : ℕ → Set ℂ := fun n ↦ sweptRegion (Metric.closedBall v₀ (R₀ - δ n / 2)) T.radius
    let bump : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
      ⟨δ n / 4, δ n / 2, by have := hδ_pos n; positivity, by linarith [hδ_pos n]⟩
    let ρ : ℕ → ℂ → ℝ := fun n ↦ (bump n).normed volume
    let g_n : ℕ → ℂ → ℝ := fun n ↦
      MeasureTheory.convolution (ρ n) ((K n).indicator g) (ContinuousLinearMap.lsmul ℝ ℝ) volume
    have hK_sub : ∀ n : ℕ, K n ⊆ Ω := fun n x ⟨v, hv, w, hw, hx⟩ ↦ by
      refine ⟨v, ?_, w, hw, hx⟩
      rw [Metric.mem_closedBall] at hv
      rw [Metric.mem_ball]; linarith [hδ_pos n]
    have hK_comp : ∀ n : ℕ, IsCompact (K n) := fun n ↦
      isCompact_sweptRegion_closedBall v₀ (R₀ - δ n / 2) T.radius
    have hg_n_smooth : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (g_n n) := fun n ↦ by
      have hg_int : Integrable ((K n).indicator g) volume :=
        (integrable_indicator_iff (hK_comp n).measurableSet).mpr
          ((hg.mono (hK_sub n)).integrableOn_compact (hK_comp n))
      exact (bump n).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (bump n).contDiff_normed hg_int.locallyIntegrable
    -- Explicit integral representation of `g_n` on `sweptRegion (ball v₀ (R₀ - δ n)) T.radius`
    have hg_n_eq : ∀ (n : ℕ) (x : ℂ), x ∈ sweptRegion (Metric.ball v₀ (R₀ - δ n)) T.radius →
        g_n n x = ∫ y in Metric.closedBall (0 : ℂ) (δ n / 2), ρ n y * g (x - y) := by
      rintro n x ⟨v, hv, w, hw, rfl⟩
      rw [Metric.mem_ball] at hv
      have hconv_eq : g_n n (v + w) = ∫ y : ℂ, ρ n y * (K n).indicator g (v + w - y) := rfl
      rw [hconv_eq]
      have hcompl : ∀ y ∉ Metric.closedBall (0 : ℂ) (δ n / 2),
          ρ n y * (K n).indicator g (v + w - y) = 0 := by
        intro y hy
        have h0 : ρ n y = 0 := by
          by_contra hne
          have hmem : y ∈ Function.support (ρ n) := hne
          rw [(bump n).support_normed_eq] at hmem
          exact hy (Metric.ball_subset_closedBall hmem)
        rw [h0, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
      refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hxy : v + w - y ∈ K n := by
        refine ⟨v - y, ?_, w, hw, by ring⟩
        rw [Metric.mem_closedBall, Complex.dist_eq]
        rw [Complex.dist_eq] at hv
        calc
          ‖v - y - v₀‖ = ‖(v - v₀) - y‖ := by congr 1; ring
          _ ≤ ‖v - v₀‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ R₀ - δ n + δ n / 2 := add_le_add hv.le hy
          _ = R₀ - δ n / 2 := by ring
      rw [Set.indicator_of_mem hxy]
    -- Vanishing of non-degenerate modes of `g_n` on `ball v₀ (R₀ - δ n)` via Fubini
    have hg_n_par : ∀ n : ℕ, ∃ (a c : ℝ) (b : ℂ),
        ∀ x ∈ sweptRegion (Metric.ball v₀ (R₀ - δ n)) T.radius,
          g_n n x = a + inner ℝ b x + c * ‖x‖ ^ 2 := by
      intro n
      refine paraboloid_of_smooth_nondeg_zero T (hg_n_smooth n) fun k hmk v hv ↦ ?_
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      rw [circleFourierCoeff_eq, intervalIntegral.integral_of_le h2pi]
      have hrew : ∀ φ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
          (g_n n (v + (T.radius : ℂ) * rot φ) : ℂ) * rot (-(k * φ)) =
            ∫ y in Metric.closedBall (0 : ℂ) (δ n / 2),
              (ρ n y : ℂ) * ((g (v - y + (T.radius : ℂ) * rot φ) : ℂ) * rot (-(k * φ))) := by
        intro φ _
        have hx : v + (T.radius : ℂ) * rot φ ∈ sweptRegion (Metric.ball v₀ (R₀ - δ n)) T.radius :=
          ⟨v, hv, (T.radius : ℂ) * rot φ, by rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg T.radius_pos.le, norm_rot, mul_one], rfl⟩
        rw [hg_n_eq n _ hx]
        have hcont_y : ContinuousOn (fun y : ℂ ↦ ρ n y * g (v + (T.radius : ℂ) * rot φ - y))
            (Metric.closedBall 0 (δ n / 2)) := by
          refine (bump n).continuous_normed.continuousOn.mul ?_
          refine hg.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ ?_
          rw [Metric.mem_closedBall, dist_zero_right] at hy
          rw [Metric.mem_ball, Complex.dist_eq] at hv
          refine ⟨v - y, ?_, (T.radius : ℂ) * rot φ, by rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg T.radius_pos.le, norm_rot, mul_one], by ring⟩
          rw [Metric.mem_ball, Complex.dist_eq]
          calc
            ‖v - y - v₀‖ = ‖(v - v₀) - y‖ := by congr 1; ring
            _ ≤ ‖v - v₀‖ + ‖y‖ := norm_sub_le _ _
            _ < (R₀ - δ n) + δ n / 2 := add_lt_add_of_lt_of_le hv hy
            _ < R₀ := by linarith [hδ_pos n]
        have hcoe := (Complex.ofRealCLM.integral_comp_comm
          (hcont_y.integrableOn_compact (μ := volume) (isCompact_closedBall _ _))).symm
        change Complex.ofRealCLM (∫ y in Metric.closedBall 0 (δ n / 2),
          ρ n y * g (v + (T.radius : ℂ) * rot φ - y)) * rot (-(k * φ)) = _
        rw [hcoe, ← MeasureTheory.integral_mul_const]
        refine setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ ?_
        have hpt : v + (T.radius : ℂ) * rot φ - y = v - y + (T.radius : ℂ) * rot φ := by ring
        simp [hpt, mul_assoc]
      rw [setIntegral_congr_fun measurableSet_Ioc hrew]
      -- Swap integrals on compact `Icc 0 (2π) × closedBall 0 (δ n / 2)`
      let Fxy : ℝ × ℂ → ℂ := fun p ↦
        (ρ n p.2 : ℂ) * ((g (v - p.2 + (T.radius : ℂ) * rot p.1) : ℂ) * rot (-(k * p.1)))
      have hFxy_cont : ContinuousOn Fxy
          (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) (δ n / 2)) := by
        have h1 : ContinuousOn (fun p : ℝ × ℂ ↦ (ρ n p.2 : ℂ))
            (Set.Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 (δ n / 2)) :=
          (Complex.continuous_ofReal.comp
            ((bump n).continuous_normed.comp continuous_snd)).continuousOn
        have h2 : ContinuousOn (fun p : ℝ × ℂ ↦ (g (v - p.2 + (T.radius : ℂ) * rot p.1) : ℂ))
            (Set.Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 (δ n / 2)) := by
          refine Complex.continuous_ofReal.comp_continuousOn ?_
          refine hg.comp ((continuous_const.sub continuous_snd).add
            (continuous_const.mul (rot_continuous.comp continuous_fst))).continuousOn ?_
          rintro ⟨φ, y⟩ ⟨_, hy⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hy
          rw [Metric.mem_ball, Complex.dist_eq] at hv
          refine ⟨v - y, ?_, (T.radius : ℂ) * rot φ, by rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg T.radius_pos.le, norm_rot, mul_one], rfl⟩
          rw [Metric.mem_ball, Complex.dist_eq]
          calc
            ‖v - y - v₀‖ = ‖(v - v₀) - y‖ := by congr 1; ring
            _ ≤ ‖v - v₀‖ + ‖y‖ := norm_sub_le _ _
            _ < (R₀ - δ n) + δ n / 2 := add_lt_add_of_lt_of_le hv hy
            _ < R₀ := by linarith [hδ_pos n]
        have h3 : ContinuousOn (fun p : ℝ × ℂ ↦ rot (-(k * p.1)))
            (Set.Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 (δ n / 2)) :=
          (rot_continuous.comp (continuous_const.mul continuous_fst).neg).continuousOn
        exact h1.mul (h2.mul h3)
      have hFxy_int : Integrable Fxy
          ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
            (volume.restrict (Metric.closedBall (0 : ℂ) (δ n / 2)))) := by
        rw [Measure.prod_restrict]
        exact (hFxy_cont.integrableOn_compact
          (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)
      rw [MeasureTheory.integral_integral_swap hFxy_int]
      have hinner0 : ∀ y ∈ Metric.closedBall (0 : ℂ) (δ n / 2),
          ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (ρ n y : ℂ) * ((g (v - y + (T.radius : ℂ) * rot φ) : ℂ) * rot (-(k * φ))) = 0 := by
        intro y hy
        rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le h2pi]
        have hvy : v - y ∈ U := by
          rw [Metric.mem_closedBall, dist_zero_right] at hy
          rw [Metric.mem_ball, Complex.dist_eq] at hv ⊢
          calc
            ‖v - y - v₀‖ = ‖(v - v₀) - y‖ := by congr 1; ring
            _ ≤ ‖v - v₀‖ + ‖y‖ := norm_sub_le _ _
            _ < (R₀ - δ n) + δ n / 2 := add_lt_add_of_lt_of_le hv hy
            _ < R₀ := by linarith [hδ_pos n]
        have hG0 := circleFourierCoeff_eq_zero_of_idealWobble_zero T hg hvy (hF0 (v - y) hvy) hmk
        rw [circleFourierCoeff_eq] at hG0
        have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        have := congrArg (fun z : ℂ ↦ (2 * Real.pi : ℝ) • z) hG0
        simp only [smul_smul, mul_inv_cancel₀ h2pi_ne, one_smul, smul_zero] at this
        rw [this, mul_zero]
      rw [setIntegral_eq_zero_of_forall_eq_zero hinner0, smul_zero]
    -- Pointwise convergence `g_n n x → g x` for every `x ∈ Ω`
    have hg_n_tendsto : ∀ x ∈ Ω, Tendsto (fun n : ℕ ↦ g_n n x) atTop (𝓝 (g x)) := by
      intro x hx
      rcases hx with ⟨v, hv, w, hw, rfl⟩
      rw [Metric.mem_ball] at hv
      have hx_cont : ContinuousAt g (v + w) :=
        hg.continuousAt (hΩ_open.mem_nhds ⟨v, hv, w, hw, rfl⟩)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨η, hη, hη_g⟩ := Metric.continuousAt_iff.mp hx_cont (ε / 2) (by positivity)
      have hgap : 0 < min (R₀ - dist v v₀) (2 * η) := lt_min (by linarith) (by positivity)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_tendsto (min (R₀ - dist v v₀) (2 * η)) hgap
      refine ⟨N, fun n hn ↦ ?_⟩
      have hδn : δ n < min (R₀ - dist v v₀) (2 * η) := by
        have := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at this
      have hx_n : v + w ∈ sweptRegion (Metric.ball v₀ (R₀ - δ n)) T.radius :=
        ⟨v, by rw [Metric.mem_ball]; linarith [lt_of_lt_of_le hδn (min_le_left _ _)], w, hw, rfl⟩
      rw [hg_n_eq n _ hx_n, Real.dist_eq]
      have hint_ρ : ∫ y in Metric.closedBall (0 : ℂ) (δ n / 2), ρ n y = 1 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          by_contra hne
          have hmem : y ∈ Function.support (ρ n) := hne
          rw [(bump n).support_normed_eq] at hmem
          exact hy (Metric.ball_subset_closedBall hmem)]
        exact (bump n).integral_normed
      have hcont_g : ContinuousOn (fun y : ℂ ↦ ρ n y * g (v + w - y))
          (Metric.closedBall 0 (δ n / 2)) := by
        refine (bump n).continuous_normed.continuousOn.mul ?_
        refine hg.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        refine ⟨v - y, ?_, w, hw, by ring⟩
        rw [Metric.mem_ball, Complex.dist_eq]
        rw [Complex.dist_eq] at hv hδn
        have h1 : δ n < R₀ - ‖v - v₀‖ := lt_of_lt_of_le hδn (min_le_left _ _)
        calc
          ‖v - y - v₀‖ = ‖(v - v₀) - y‖ := by congr 1; ring
          _ ≤ ‖v - v₀‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ ‖v - v₀‖ + δ n / 2 := by linarith
          _ < R₀ := by linarith [hδ_pos n]
      have hconst_int : IntegrableOn (fun y : ℂ ↦ ρ n y * g (v + w))
          (Metric.closedBall 0 (δ n / 2)) volume :=
        ((bump n).continuous_normed.mul continuous_const).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)
      have hdiff_eq : (∫ y in Metric.closedBall (0 : ℂ) (δ n / 2), ρ n y * g (v + w - y)) -
          g (v + w) =
          ∫ y in Metric.closedBall (0 : ℂ) (δ n / 2), ρ n y * (g (v + w - y) - g (v + w)) := by
        have h1 : g (v + w) = ∫ y in Metric.closedBall (0 : ℂ) (δ n / 2), ρ n y * g (v + w) := by
          rw [MeasureTheory.integral_mul_const, hint_ρ, one_mul]
        conv_lhs => rw [h1]
        rw [← MeasureTheory.integral_sub (hcont_g.integrableOn_compact (isCompact_closedBall _ _))
          hconst_int]
        refine setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ by ring
      rw [hdiff_eq]
      have hdiff_cont : ContinuousOn (fun y : ℂ ↦ ρ n y * (g (v + w - y) - g (v + w)))
          (Metric.closedBall 0 (δ n / 2)) := by
        have hsub : ContinuousOn (fun y : ℂ ↦ ρ n y * g (v + w - y) - ρ n y * g (v + w))
            (Metric.closedBall 0 (δ n / 2)) :=
          hcont_g.sub ((bump n).continuous_normed.continuousOn.mul continuousOn_const)
        exact hsub.congr fun y _ ↦ by ring
      have hbound : |∫ y in Metric.closedBall (0 : ℂ) (δ n / 2),
          ρ n y * (g (v + w - y) - g (v + w))| ≤ ε / 2 := by
        calc
          |∫ y in Metric.closedBall (0 : ℂ) (δ n / 2), ρ n y * (g (v + w - y) - g (v + w))|
            ≤ ∫ y in Metric.closedBall (0 : ℂ) (δ n / 2),
                |ρ n y * (g (v + w - y) - g (v + w))| := by
                have hni := norm_integral_le_integral_norm
                  (μ := volume.restrict (Metric.closedBall (0 : ℂ) (δ n / 2)))
                  (fun y : ℂ ↦ ρ n y * (g (v + w - y) - g (v + w)))
                simpa only [Real.norm_eq_abs] using hni
          _ ≤ ∫ y in Metric.closedBall (0 : ℂ) (δ n / 2), ρ n y * (ε / 2) := by
              refine setIntegral_mono_on
                ((continuous_abs.comp_continuousOn hdiff_cont).integrableOn_compact
                  (isCompact_closedBall _ _))
                (((bump n).continuous_normed.mul continuous_const).continuousOn.integrableOn_compact
                  (isCompact_closedBall _ _))
                measurableSet_closedBall fun y hy ↦ ?_
              rw [abs_mul, abs_of_nonneg ((bump n).nonneg_normed y)]
              refine mul_le_mul_of_nonneg_left ?_ ((bump n).nonneg_normed y)
              rw [Metric.mem_closedBall, dist_zero_right] at hy
              have hlt_η : dist (v + w - y) (v + w) < η := by
                rw [Complex.dist_eq, show v + w - y - (v + w) = -y by ring, norm_neg]
                have := lt_of_lt_of_le hδn (min_le_right _ _)
                linarith
              have := hη_g hlt_η
              rw [Real.dist_eq] at this
              exact this.le
          _ = ε / 2 := by rw [MeasureTheory.integral_mul_const, hint_ρ, one_mul]
      linarith
    -- Pass from paraboloids for `g_n` to a paraboloid for `g` using 4-point inversion!
    choose a_n c_n b_n hpar_n using hg_n_par
    set p₀ : ℂ := v₀ + (T.radius : ℂ)
    set s : ℝ := R₀ / 8
    have hs : 0 < s := by positivity
    have hs_eq : s = R₀ / 8 := rfl
    have h4pts_n : ∀ n : ℕ, ∀ x ∈ ({p₀, p₀ + (s : ℂ), p₀ - (s : ℂ), p₀ + (s : ℂ) * Complex.I} :
        Set ℂ), x ∈ sweptRegion (Metric.ball v₀ (R₀ - δ n)) T.radius := by
      intro n x hx
      have hδ_le : δ n ≤ R₀ / 4 := by
        simp only [δ]
        have h1 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact div_le_div_of_nonneg_left hR₀.le (by norm_num) h1
      have hrw : ‖(T.radius : ℂ)‖ = T.radius := by
        rw [Complex.norm_real, Real.norm_of_nonneg T.radius_pos.le]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨v₀, Metric.mem_ball_self (by linarith), (T.radius : ℂ), hrw, rfl⟩
      · exact ⟨v₀ + (s : ℂ), by
          rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg hs.le]; linarith, (T.radius : ℂ), hrw, by simp [p₀]; ring⟩
      · exact ⟨v₀ - (s : ℂ), by
          rw [Metric.mem_ball, Complex.dist_eq, show v₀ - (s : ℂ) - v₀ = -(s : ℂ) by ring,
            norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]; linarith,
          (T.radius : ℂ), hrw, by simp [p₀]; ring⟩
      · exact ⟨v₀ + (s : ℂ) * Complex.I, by
          rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Complex.norm_I, mul_one, Real.norm_of_nonneg hs.le]; linarith,
          (T.radius : ℂ), hrw, by simp [p₀]; ring⟩
    have h4pts : ∀ x ∈ ({p₀, p₀ + (s : ℂ), p₀ - (s : ℂ), p₀ + (s : ℂ) * Complex.I} : Set ℂ),
        x ∈ Ω := fun x hx ↦ by
      rcases h4pts_n 0 x hx with ⟨v, hv, w, hw, rfl⟩
      exact ⟨v, Metric.ball_subset_ball (by linarith [hδ_pos 0]) hv, w, hw, rfl⟩
    let c : ℝ := (g (p₀ + (s : ℂ)) + g (p₀ - (s : ℂ)) - 2 * g p₀) / (2 * s ^ 2)
    let b : ℂ := ⟨(g (p₀ + (s : ℂ)) - g (p₀ - (s : ℂ))) / (2 * s) - 2 * c * p₀.re,
      (g (p₀ + (s : ℂ) * Complex.I) - g p₀ - c * s ^ 2) / s - 2 * c * p₀.im⟩
    let a : ℝ := g p₀ - inner ℝ b p₀ - c * ‖p₀‖ ^ 2
    have hinv : ∀ n : ℕ,
        c_n n = (g_n n (p₀ + (s : ℂ)) + g_n n (p₀ - (s : ℂ)) - 2 * g_n n p₀) / (2 * s ^ 2) ∧
        (b_n n).re = (g_n n (p₀ + (s : ℂ)) - g_n n (p₀ - (s : ℂ))) / (2 * s) -
          2 * c_n n * p₀.re ∧
        (b_n n).im = (g_n n (p₀ + (s : ℂ) * Complex.I) - g_n n p₀ - c_n n * s ^ 2) / s -
          2 * c_n n * p₀.im ∧
        a_n n = g_n n p₀ - inner ℝ (b_n n) p₀ - c_n n * ‖p₀‖ ^ 2 := fun n ↦
      paraboloid_coeffs_eq hs fun x hx ↦ hpar_n n x (h4pts_n n x hx)
    have hlim0 := hg_n_tendsto p₀ (h4pts p₀ (by simp))
    have hlimp := hg_n_tendsto (p₀ + (s : ℂ)) (h4pts _ (by simp))
    have hlimm := hg_n_tendsto (p₀ - (s : ℂ)) (h4pts _ (by simp))
    have hlimi := hg_n_tendsto (p₀ + (s : ℂ) * Complex.I) (h4pts _ (by simp))
    have hc_lim : Tendsto c_n atTop (𝓝 c) := by
      have h1 : Tendsto (fun n ↦ (g_n n (p₀ + (s : ℂ)) + g_n n (p₀ - (s : ℂ)) - 2 * g_n n p₀) /
          (2 * s ^ 2)) atTop (𝓝 c) :=
        (((hlimp.add hlimm).sub (hlim0.const_mul 2)).div_const (2 * s ^ 2))
      exact h1.congr fun n ↦ (hinv n).1.symm
    have hbre_lim : Tendsto (fun n ↦ (b_n n).re) atTop (𝓝 b.re) := by
      have h1 := ((hlimp.sub hlimm).div_const (2 * s)).sub
        ((hc_lim.const_mul 2).mul_const p₀.re)
      exact h1.congr fun n ↦ (hinv n).2.1.symm
    have hbim_lim : Tendsto (fun n ↦ (b_n n).im) atTop (𝓝 b.im) := by
      have h1 := (((hlimi.sub hlim0).sub (hc_lim.mul_const (s ^ 2))).div_const s).sub
        ((hc_lim.const_mul 2).mul_const p₀.im)
      exact h1.congr fun n ↦ (hinv n).2.2.1.symm
    have ha_lim : Tendsto a_n atTop (𝓝 a) := by
      have hinner_lim : Tendsto (fun n ↦ inner ℝ (b_n n) p₀) atTop (𝓝 (inner ℝ b p₀)) := by
        simp_rw [complex_inner_eq]
        exact (hbre_lim.mul_const p₀.re).add (hbim_lim.mul_const p₀.im)
      have h1 := (hlim0.sub hinner_lim).sub (hc_lim.mul_const (‖p₀‖ ^ 2))
      exact h1.congr fun n ↦ (hinv n).2.2.2.symm
    refine ⟨a, c, b, fun x hx ↦ ?_⟩
    rcases hx with ⟨v, hv, w, hw, rfl⟩
    rw [Metric.mem_ball] at hv
    have hlim_lhs := hg_n_tendsto (v + w) ⟨v, hv, w, hw, rfl⟩
    have hlim_rhs : Tendsto (fun n ↦ a_n n + inner ℝ (b_n n) (v + w) + c_n n * ‖v + w‖ ^ 2)
        atTop (𝓝 (a + inner ℝ b (v + w) + c * ‖v + w‖ ^ 2)) := by
      have hin : Tendsto (fun n ↦ inner ℝ (b_n n) (v + w)) atTop (𝓝 (inner ℝ b (v + w))) := by
        simp_rw [complex_inner_eq]
        exact (hbre_lim.mul_const (v + w).re).add (hbim_lim.mul_const (v + w).im)
      exact (ha_lim.add hin).add (hc_lim.mul_const (‖v + w‖ ^ 2))
    have hev : ∀ᶠ n : ℕ in atTop,
        g_n n (v + w) = a_n n + inner ℝ (b_n n) (v + w) + c_n n * ‖v + w‖ ^ 2 := by
      have hlt := Metric.tendsto_atTop.mp hδ_tendsto (R₀ - dist v v₀) (by linarith)
      rcases hlt with ⟨N, hN⟩
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hδn : δ n < R₀ - dist v v₀ := by
        have := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at this
      exact hpar_n n (v + w) ⟨v, by rw [Metric.mem_ball]; linarith, w, hw, rfl⟩
    exact tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  · rintro ⟨a, c, b, hpar⟩
    exact idealWobble_shifted_eq_zero_of_paraboloid T hpar

/-- **Proposition 4.13(b)** (`wobbly28.tex`, lines 639–640): for a globally continuous terrain
`g : ℂ → ℝ`, `F_0^v ≡ 0` for every `v : ℂ` iff `g` is a paraboloid on `ℂ`; if `g` is moreover
globally Lipschitz, then `g` is affine (`c = 0`). -/
theorem RigidTable.idealWobble_shifted_univ_iff (T : RigidTable) {g : ℂ → ℝ} (hg : Continuous g) :
    ((∀ v : ℂ, ∀ θ : ℝ, T.idealWobble (fun x ↦ g (v + x)) θ = 0) ↔
      ∃ (a c : ℝ) (b : ℂ), ∀ x : ℂ, g x = a + inner ℝ b x + c * ‖x‖ ^ 2) ∧
    (∀ {L : NNReal}, LipschitzWith L g →
      (∀ v : ℂ, ∀ θ : ℝ, T.idealWobble (fun x ↦ g (v + x)) θ = 0) →
      ∃ (a : ℝ) (b : ℂ), ∀ x : ℂ, g x = a + inner ℝ b x) := by
  have hiff : (∀ v : ℂ, ∀ θ : ℝ, T.idealWobble (fun x ↦ g (v + x)) θ = 0) ↔
      ∃ (a c : ℝ) (b : ℂ), ∀ x : ℂ, g x = a + inner ℝ b x + c * ‖x‖ ^ 2 := by
    constructor
    · intro hF0
      have hR : ∀ R : ℝ, 0 < R → ∃ (a c : ℝ) (b : ℂ),
          ∀ x ∈ Metric.ball (0 : ℂ) R, g x = a + inner ℝ b x + c * ‖x‖ ^ 2 := by
        intro R hR
        have hpos : 0 < R + T.radius := by linarith [T.radius_pos]
        obtain ⟨a, c, b, hpar⟩ := (T.idealWobble_shifted_eq_zero_iff hpos hg.continuousOn).mp
          (fun v _ θ ↦ hF0 v θ)
        refine ⟨a, c, b, fun x hx ↦ hpar x ?_⟩
        rw [Metric.mem_ball, dist_zero_right] at hx
        refine ⟨x - (T.radius : ℂ), ?_, (T.radius : ℂ), by
          rw [Complex.norm_real, Real.norm_of_nonneg T.radius_pos.le], by ring⟩
        rw [Metric.mem_ball, dist_zero_right]
        calc
          ‖x - (T.radius : ℂ)‖ ≤ ‖x‖ + ‖(T.radius : ℂ)‖ := norm_sub_le _ _
          _ = ‖x‖ + T.radius := by rw [Complex.norm_real, Real.norm_of_nonneg T.radius_pos.le]
          _ < R + T.radius := by linarith
      obtain ⟨a₀, c₀, b₀, hpar₀⟩ := hR 2 (by norm_num)
      refine ⟨a₀, c₀, b₀, fun x ↦ ?_⟩
      set R := max 2 (‖x‖ + 1)
      have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      obtain ⟨a, c, b, hpar⟩ := hR R hRpos
      have h4_in : ∀ y ∈ ({(0 : ℂ), (1 : ℂ), (-1 : ℂ), Complex.I} : Set ℂ),
          y ∈ Metric.ball (0 : ℂ) 2 ∧ y ∈ Metric.ball (0 : ℂ) R := by
        intro y hy
        have hle : ‖y‖ ≤ 1 := by
          rcases hy with rfl | rfl | rfl | rfl <;> simp
        refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith,
          by rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left (2 : ℝ) (‖x‖ + 1)]⟩
      have h1 := paraboloid_coeffs_eq (p₀ := 0) (s := 1) one_pos (a := a₀) (c := c₀) (b := b₀)
        (fun y hy ↦ hpar₀ y (h4_in y (by simpa using hy)).1)
      have h2 := paraboloid_coeffs_eq (p₀ := 0) (s := 1) one_pos (a := a) (c := c) (b := b)
        (fun y hy ↦ hpar y (h4_in y (by simpa using hy)).2)
      have hc_eq : c = c₀ := h2.1.trans h1.1.symm
      have hb_eq : b = b₀ := Complex.ext (by rw [h2.2.1, h1.2.1, hc_eq])
        (by rw [h2.2.2.1, h1.2.2.1, hc_eq])
      have ha_eq : a = a₀ := by rw [h2.2.2.2, h1.2.2.2, hb_eq, hc_eq]
      rw [← ha_eq, ← hb_eq, ← hc_eq]
      exact hpar x (by
        rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_right (2 : ℝ) (‖x‖ + 1)])
    · rintro ⟨a, c, b, hpar⟩ v θ
      exact idealWobble_shifted_eq_zero_of_paraboloid T (U := Set.univ)
        (fun x _ ↦ hpar x) v trivial θ
  refine ⟨hiff, fun {L} hg_lip hF0 ↦ ?_⟩
  obtain ⟨a, c, b, hpar⟩ := hiff.mp hF0
  have hc0 : c = 0 := by
    by_contra hc
    have hca : 0 < |c| := abs_pos.mpr hc
    set t : ℝ := (|b.re| + (L : ℝ) + 1) / |c|
    have ht_pos : 0 < t := by have := NNReal.coe_nonneg L; positivity
    have hlip := hg_lip.dist_le_mul (t : ℂ) 0
    rw [Real.dist_eq, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      hpar (t : ℂ), hpar 0] at hlip
    simp only [complex_inner_eq, complex_norm_sq_eq, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, mul_zero, add_zero, zero_pow two_ne_zero] at hlip
    have hdiff : |a + b.re * t + c * t ^ 2 - a| = |c * t ^ 2 + b.re * t| := by congr 1; ring
    rw [hdiff] at hlip
    have htri : |c| * t ^ 2 - |b.re| * t ≤ |c * t ^ 2 + b.re * t| := by
      have h1 := abs_sub_abs_le_abs_add (c * t ^ 2) (b.re * t)
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht_pos), abs_of_pos ht_pos] at h1
      linarith
    have hct : |c| * t = |b.re| + (L : ℝ) + 1 := mul_div_cancel₀ _ hca.ne'
    have hlt : (L : ℝ) * t < |c| * t ^ 2 - |b.re| * t := by
      have : |c| * t ^ 2 - |b.re| * t = ((L : ℝ) + 1) * t := by
        linear_combination t * hct
      nlinarith
    linarith
  refine ⟨a, b, fun x ↦ ?_⟩
  rw [hpar x, hc0, zero_mul, add_zero]

/-- **Theorem D** (`wobbly28.tex`, lines 204–206; Proposition 4.13(a)):
let `U = Metric.ball v₀ R₀` (`R₀ > 0`) be an open disc, let `Ω = sweptRegion U T.radius`, and let
`g : ℂ → ℝ` be continuous on `Ω`. Then `F_0^v ≡ 0` for every `v ∈ U` if and only if
`g(x) = a + ⟨b, x⟩ + c ‖x‖²` on `Ω` for some `a, c ∈ ℝ` and `b ∈ ℂ`. -/
theorem theorem_D (T : RigidTable) {v₀ : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀) {g : ℂ → ℝ}
    (hg : ContinuousOn g (sweptRegion (Metric.ball v₀ R₀) T.radius)) :
    (∀ v ∈ Metric.ball v₀ R₀, ∀ θ : ℝ, T.idealWobble (fun x ↦ g (v + x)) θ = 0) ↔
      ∃ (a c : ℝ) (b : ℂ), ∀ x ∈ sweptRegion (Metric.ball v₀ R₀) T.radius,
        g x = a + inner ℝ b x + c * ‖x‖ ^ 2 :=
  T.idealWobble_shifted_eq_zero_iff hR₀ hg

end Papers.arxiv_2004_09260
