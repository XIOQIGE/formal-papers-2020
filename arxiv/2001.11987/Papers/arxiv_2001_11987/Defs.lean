module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Grzesik, "How $Not$ to Compute a
   Fourier Transform", arXiv:2001.11987 (v1), https://arxiv.org/abs/2001.11987. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.CylinderFunction.OrderAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.MehlerSonine
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Definitions, Domains, Branch Geometry, and Hankel Estimates

Core definitions, domain predicates, canonical square-root branch `√(k^2 - w^2)`, exponential
decay and small-argument logarithmic estimates for `Complex.hankelH2`, and Lebesgue integrability
results for the paper *How Not to Compute a Fourier Transform* (`arXiv:2001.11987v1`).

## Main declarations

* `Papers.arxiv_2001_11987.WaveNumberDomain`, `Papers.arxiv_2001_11987.StripDomain`,
  `Papers.arxiv_2001_11987.SlitDomain`: dissipative wave-number domain `Re k > 0, Im k < 0`,
  convergence strip `|Im w| < |Im k|`, and cut `w`-plane avoiding rays from `±k`.
* `Papers.arxiv_2001_11987.branchSqrtSubSq`: holomorphic branch of `√(k^2 - w^2)` satisfying
  `s(0) = k` and `Im s(w) < 0` on `StripDomain k`.
* `Papers.arxiv_2001_11987.hankelCosTransform`, `Papers.arxiv_2001_11987.scaledTransform`,
  `Papers.arxiv_2001_11987.laplaceSinLog`, `Papers.arxiv_2001_11987.laplaceSinLogSlice`,
  `Papers.arxiv_2001_11987.helmholtzGreen2D`, `Papers.arxiv_2001_11987.helmholtzGreen1DFourier`:
  integral transforms, Laplace auxiliary integrals, and 2D/1D Green's functions.
* `Papers.arxiv_2001_11987.norm_hankelH2_zero_le`,
  `Papers.arxiv_2001_11987.norm_mul_hankelH2_one_le`,
  `Papers.arxiv_2001_11987.exists_norm_hankelH2_zero_sub_log_le`,
  `Papers.arxiv_2001_11987.tendsto_hankelH2_zero_sub_log`,
  `Papers.arxiv_2001_11987.integrableOn_hankelH2_zero_mul_cos`,
  `Papers.arxiv_2001_11987.hankelCosTransform_eq_div_mul_scaledTransform`:
  analytic bounds, small-argument logarithmic expansion, and scaling identity.

## Source correspondence

* `arXiv:2001.11987v1`, Sections 1–4, Equations (1)–(2), (13), (16), (20)–(21), and Footnotes 1–3.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2001_11987

/-! ### Wave-Number, Strip, and Slit-Plane Domains -/

/-- Dissipative wave-number quadrant `Re k > 0, Im k < 0` from Footnote 1 (`arXiv:2001.11987v1`). -/
@[expose] def WaveNumberDomain (k : ℂ) : Prop :=
  0 < k.re ∧ k.im < 0

theorem waveNumberDomain_def (k : ℂ) : WaveNumberDomain k ↔ 0 < k.re ∧ k.im < 0 :=
  Iff.rfl

/-- Horizontal convergence strip `|Im w| < |Im k|` around the real `w`-axis. -/
@[expose] def StripDomain (k w : ℂ) : Prop :=
  |w.im| < |k.im|

theorem stripDomain_def (k w : ℂ) : StripDomain k w ↔ |w.im| < |k.im| :=
  Iff.rfl

/-- Slit complex `w`-plane avoiding the horizontal branch cuts `{k + t | t ≥ 0}` and
`{-k - t | t ≥ 0}` emanating from `±k` (Footnote 3 of `arXiv:2001.11987v1`). -/
@[expose] def SlitDomain (k w : ℂ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → w ≠ k + (t : ℂ)) ∧ (∀ t : ℝ, 0 ≤ t → w ≠ -k - (t : ℂ))

theorem slitDomain_def (k w : ℂ) :
    SlitDomain k w ↔
      (∀ t : ℝ, 0 ≤ t → w ≠ k + (t : ℂ)) ∧ (∀ t : ℝ, 0 ≤ t → w ≠ -k - (t : ℂ)) :=
  Iff.rfl

theorem sub_mem_slitPlane_of_im_neg {z : ℂ} (hz : z.im < 0) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr hz.ne)

theorem sub_mem_slitPlane_of_stripDomain {k w : ℂ} (hk : k.im < 0) (hw : StripDomain k w) :
    k - w ∈ slitPlane := by
  refine sub_mem_slitPlane_of_im_neg ?_
  rw [stripDomain_def, abs_of_neg hk] at hw
  have him : w.im > k.im := by linarith [(abs_lt.mp hw).1]
  simp only [sub_im]; linarith

theorem add_mem_slitPlane_of_stripDomain {k w : ℂ} (hk : k.im < 0) (hw : StripDomain k w) :
    k + w ∈ slitPlane := by
  refine sub_mem_slitPlane_of_im_neg ?_
  rw [stripDomain_def, abs_of_neg hk] at hw
  have him : w.im < -k.im := (abs_lt.mp hw).2
  simp only [add_im]; linarith

theorem stripDomain_sub_slitDomain {k w : ℂ} (hk : k.im < 0) (hw : StripDomain k w) :
    SlitDomain k w := by
  rw [stripDomain_def, abs_of_neg hk] at hw
  have h1 := (abs_lt.mp hw).1
  have h2 := (abs_lt.mp hw).2
  refine ⟨fun t _ h ↦ ?_, fun t _ h ↦ ?_⟩
  · have him := congr_arg Complex.im h
    simp only [add_im, ofReal_im, add_zero] at him
    linarith
  · have him := congr_arg Complex.im h
    simp only [sub_im, neg_im, ofReal_im, sub_zero] at him
    linarith

theorem sub_mem_slitPlane_of_slitDomain {k w : ℂ} (hw : SlitDomain k w) :
    k - w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  have hre : (k - w).re ≤ 0 := h.1
  have him : (k - w).im = 0 := h.2
  have h1 := hw.1 (-(k - w).re) (by linarith)
  apply h1
  apply Complex.ext
  · simp only [sub_re] at hre ⊢; simp only [add_re, ofReal_re]; linarith
  · simp only [sub_im] at him; simp only [add_im, ofReal_im, add_zero]; linarith

theorem add_mem_slitPlane_of_slitDomain {k w : ℂ} (hw : SlitDomain k w) :
    k + w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  have hre : (k + w).re ≤ 0 := h.1
  have him : (k + w).im = 0 := h.2
  have h2 := hw.2 (-(k + w).re) (by linarith)
  apply h2
  apply Complex.ext
  · simp only [add_re] at hre ⊢; simp only [sub_re, neg_re, ofReal_re]; linarith
  · simp only [add_im] at him; simp only [sub_im, neg_im, ofReal_im, sub_zero]; linarith

theorem isOpen_stripDomain (k : ℂ) : IsOpen {w : ℂ | StripDomain k w} := by
  simpa [StripDomain] using isOpen_lt (continuous_abs.comp continuous_im) continuous_const

theorem convex_stripDomain (k : ℂ) : Convex ℝ {w : ℂ | StripDomain k w} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, StripDomain] at hx hy ⊢
  rw [real_smul, real_smul, add_im, im_ofReal_mul, im_ofReal_mul]
  have habs : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| := by
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    simpa [hab] using hy
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [add_zero] at hab
      subst hab
      simpa using hx
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      refine habs.trans_lt ?_
      calc a * |x.im| + b * |y.im|
          < a * |k.im| + b * |k.im| :=
            add_lt_add (mul_lt_mul_of_pos_left hx ha_pos) (mul_lt_mul_of_pos_left hy hb_pos)
        _ = |k.im| := by rw [← add_mul, hab, one_mul]

theorem isOpen_slitDomain (k : ℂ) : IsOpen {w : ℂ | SlitDomain k w} := by
  have hneg_not : ∀ t : ℝ, 0 ≤ t → (-(t : ℝ) : ℂ) ∉ slitPlane := fun t ht h ↦ by
    rw [mem_slitPlane_iff] at h
    simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, ne_eq, not_true_eq_false,
      or_false] at h
    linarith [ht, h]
  have heq : {w : ℂ | SlitDomain k w} =
      (fun w : ℂ ↦ k - w) ⁻¹' slitPlane ∩ (fun w : ℂ ↦ k + w) ⁻¹' slitPlane := by
    ext w
    refine ⟨fun hw ↦ ⟨sub_mem_slitPlane_of_slitDomain hw, add_mem_slitPlane_of_slitDomain hw⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun t ht heq ↦ ?_, fun t ht heq ↦ ?_⟩⟩
    · have hsub : k - w = (-(t : ℝ) : ℂ) := by rw [heq]; ring
      exact hneg_not t ht (hsub ▸ h1)
    · have hadd : k + w = (-(t : ℝ) : ℂ) := by rw [heq]; ring
      exact hneg_not t ht (hadd ▸ h2)
  rw [heq]
  exact (isOpen_slitPlane.preimage (continuous_const.sub continuous_id)).inter
    (isOpen_slitPlane.preimage (continuous_const.add continuous_id))

private lemma seg_re (u v : ℂ) (s : ℝ) :
    ((1 - (s : ℂ)) * u + (s : ℂ) * v).re = (1 - s) * u.re + s * v.re := by
  rw [show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; ring]
  simp

private lemma seg_im (u v : ℂ) (s : ℝ) :
    ((1 - (s : ℂ)) * u + (s : ℂ) * v).im = (1 - s) * u.im + s * v.im := by
  rw [show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; ring]
  simp

private lemma joinedIn_of_line {k u v : ℂ} (hseg : ∀ s ∈ Icc (0 : ℝ) 1,
    SlitDomain k ((1 - (s : ℂ)) * u + (s : ℂ) * v)) :
    JoinedIn {w : ℂ | SlitDomain k w} u v :=
  ⟨⟨⟨fun s : unitInterval ↦ (1 - ((s : ℝ) : ℂ)) * u + ((s : ℝ) : ℂ) * v, by fun_prop⟩,
    by simp, by simp⟩, fun s ↦ hseg s s.2⟩

theorem isPathConnected_slitDomain {k : ℂ} (hk : k.im < 0) :
    IsPathConnected {w : ℂ | SlitDomain k w} := by
  have hreal : ∀ x : ℝ, SlitDomain k (x : ℂ) := fun x ↦
    stripDomain_sub_slitDomain hk (by simp [StripDomain, abs_of_neg hk, hk])
  refine ⟨0, hreal 0, fun w hw ↦ ?_⟩
  have join_real : ∀ x : ℝ, JoinedIn {z : ℂ | SlitDomain k z} (x : ℂ) 0 := fun x ↦
    joinedIn_of_line fun s _ ↦ by
      rw [show (1 - ((s : ℝ) : ℂ)) * (x : ℂ) + ((s : ℝ) : ℂ) * 0 =
        (((1 - s) * x : ℝ) : ℂ) by push_cast; ring]
      exact hreal _
  rcases lt_trichotomy w.im k.im with him_lt | him_eq | him_gt
  · have j1 : JoinedIn {z : ℂ | SlitDomain k z} w ⟨k.re - 1, w.im⟩ := by
      refine joinedIn_of_line fun s _ ↦ ⟨fun t _ h_eq ↦ ?_, fun t _ h_eq ↦ ?_⟩
      · have hi := congr_arg Complex.im h_eq
        rw [seg_im, add_im, ofReal_im] at hi
        linarith
      · have hi := congr_arg Complex.im h_eq
        rw [seg_im, sub_im, neg_im, ofReal_im] at hi
        linarith
    have j2 : JoinedIn {z : ℂ | SlitDomain k z} ⟨k.re - 1, w.im⟩ ((k.re - 1 : ℝ) : ℂ) := by
      refine joinedIn_of_line fun s hs ↦ ⟨fun t _ h_eq ↦ ?_, fun t _ h_eq ↦ ?_⟩
      · have hr := congr_arg Complex.re h_eq
        rw [seg_re, add_re, ofReal_re, ofReal_re] at hr
        linarith
      · have hi := congr_arg Complex.im h_eq
        rw [seg_im, sub_im, neg_im, ofReal_im, ofReal_im] at hi
        have hle : (1 - s) * w.im ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) (by linarith)
        linarith
    exact JoinedIn.trans (join_real (k.re - 1)).symm (JoinedIn.trans j2.symm j1.symm)
  · have hwre : w.re < k.re := by
      by_contra hle; push Not at hle
      refine hw.1 (w.re - k.re) (sub_nonneg.mpr hle) ?_
      apply Complex.ext <;> simp [him_eq]
    have j1 : JoinedIn {z : ℂ | SlitDomain k z} w (w.re : ℂ) := by
      refine joinedIn_of_line fun s hs ↦ ⟨fun t _ h_eq ↦ ?_, fun t _ h_eq ↦ ?_⟩
      · have hr := congr_arg Complex.re h_eq
        rw [seg_re, add_re, ofReal_re, ofReal_re] at hr
        linarith
      · have hi := congr_arg Complex.im h_eq
        rw [seg_im, sub_im, neg_im, ofReal_im, ofReal_im] at hi
        have hle : (1 - s) * w.im ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) (by linarith)
        linarith
    exact JoinedIn.trans (join_real w.re).symm j1.symm
  · rcases lt_trichotomy w.im (-k.im) with him2_lt | him2_eq | him2_gt
    · exact (joinedIn_of_line fun s hs ↦
        stripDomain_sub_slitDomain hk (by
          rw [stripDomain_def, abs_of_neg hk, seg_im, zero_im, mul_zero, add_zero, abs_lt]
          have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
          have hs1 : 1 - s ≤ 1 := sub_le_self 1 hs.1
          rcases le_or_gt 0 w.im with hw0 | hw0
          · constructor
            · nlinarith
            · exact (mul_le_of_le_one_left hw0 hs1).trans_lt him2_lt
          · constructor
            · nlinarith
            · exact (mul_nonpos_of_nonneg_of_nonpos hs0 hw0.le).trans_lt (by linarith))).symm
    · have hwre : -k.re < w.re := by
        by_contra hle; push Not at hle
        refine hw.2 (-k.re - w.re) (sub_nonneg.mpr hle) ?_
        apply Complex.ext <;> simp [him2_eq]
      have j1 : JoinedIn {z : ℂ | SlitDomain k z} w (w.re : ℂ) := by
        refine joinedIn_of_line fun s hs ↦ ⟨fun t _ h_eq ↦ ?_, fun t _ h_eq ↦ ?_⟩
        · have hi := congr_arg Complex.im h_eq
          rw [seg_im, add_im, ofReal_im, ofReal_im] at hi
          have hle : 0 ≤ (1 - s) * w.im := mul_nonneg (sub_nonneg.mpr hs.2) (by linarith)
          linarith
        · have hr := congr_arg Complex.re h_eq
          rw [seg_re, sub_re, neg_re, ofReal_re, ofReal_re] at hr
          linarith
      exact JoinedIn.trans (join_real w.re).symm j1.symm
    · have j1 : JoinedIn {z : ℂ | SlitDomain k z} w ⟨-k.re + 1, w.im⟩ := by
        refine joinedIn_of_line fun s _ ↦ ⟨fun t _ h_eq ↦ ?_, fun t _ h_eq ↦ ?_⟩
        · have hi := congr_arg Complex.im h_eq
          rw [seg_im, add_im, ofReal_im] at hi
          linarith
        · have hi := congr_arg Complex.im h_eq
          rw [seg_im, sub_im, neg_im, ofReal_im] at hi
          linarith
      have j2 : JoinedIn {z : ℂ | SlitDomain k z} ⟨-k.re + 1, w.im⟩ ((-k.re + 1 : ℝ) : ℂ) := by
        refine joinedIn_of_line fun s hs ↦ ⟨fun t _ h_eq ↦ ?_, fun t _ h_eq ↦ ?_⟩
        · have hi := congr_arg Complex.im h_eq
          rw [seg_im, add_im, ofReal_im, ofReal_im] at hi
          have hle : 0 ≤ (1 - s) * w.im := mul_nonneg (sub_nonneg.mpr hs.2) (by linarith)
          linarith
        · have hr := congr_arg Complex.re h_eq
          rw [seg_re, sub_re, neg_re, ofReal_re, ofReal_re] at hr
          linarith
      exact JoinedIn.trans (join_real (-k.re + 1)).symm (JoinedIn.trans j2.symm j1.symm)

/-! ### Canonical Branch of `√(k^2 - w^2)` -/

/-- Canonical branch of `√(k^2 - w^2)` chosen to equal `k` at `w = 0`:
`branchSqrtSubSq k w = (k - w)^(1/2) * (k + w)^(1/2)`. -/
@[expose] def branchSqrtSubSq (k w : ℂ) : ℂ :=
  (k - w) ^ (1 / 2 : ℂ) * (k + w) ^ (1 / 2 : ℂ)

theorem branchSqrtSubSq_def (k w : ℂ) :
    branchSqrtSubSq k w = (k - w) ^ (1 / 2 : ℂ) * (k + w) ^ (1 / 2 : ℂ) :=
  rfl

@[simp, grind =]
theorem branchSqrtSubSq_zero (k : ℂ) : branchSqrtSubSq k 0 = k := by
  rw [branchSqrtSubSq_def, sub_zero, add_zero]
  by_cases hk : k = 0
  · simp [hk]
  · rw [← cpow_add _ _ hk]
    norm_num

@[simp, grind =]
theorem branchSqrtSubSq_sq (k w : ℂ) : branchSqrtSubSq k w ^ 2 = k ^ 2 - w ^ 2 := by
  rw [branchSqrtSubSq_def, mul_pow]
  have hsq : ∀ z : ℂ, (z ^ (1 / 2 : ℂ)) ^ 2 = z := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · rw [sq, ← cpow_add _ _ hz]
      norm_num
  rw [hsq (k - w), hsq (k + w)]
  ring

theorem branchSqrtSubSq_ne_zero_of_slitDomain {k w : ℂ} (hw : SlitDomain k w) :
    branchSqrtSubSq k w ≠ 0 := by
  rw [branchSqrtSubSq_def]
  exact mul_ne_zero
    (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (sub_mem_slitPlane_of_slitDomain hw))))
    (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (add_mem_slitPlane_of_slitDomain hw))))

theorem branchSqrtSubSq_ne_zero_of_stripDomain {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) : branchSqrtSubSq k w ≠ 0 :=
  branchSqrtSubSq_ne_zero_of_slitDomain (stripDomain_sub_slitDomain hk hw)

private lemma cpow_half_re_pos_of_ne_nonpos {z : ℂ} (hz_im : z.im ≠ 0 ∨ 0 < z.re) :
    0 < (z ^ (1 / 2 : ℂ)).re ∧ (z.im < 0 → (z ^ (1 / 2 : ℂ)).im < 0) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz_im
  have hre_im : z ^ (1 / 2 : ℂ) =
      (‖z‖ ^ (1 / 2 : ℝ) : ℝ) * (Real.cos (z.arg / 2) + Complex.I * Real.sin (z.arg / 2)) := by
    rw [cpow_def_of_ne_zero hz0]
    have hexp : Complex.log z * (1 / 2 : ℂ) =
        (((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((z.arg / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.log]; apply Complex.ext <;> simp <;> ring
    rw [hexp, exp_add, exp_ofReal_mul_I, ← ofReal_exp, Real.rpow_def_of_pos (norm_pos_iff.mpr hz0)]
    push_cast; ring
  have harg_range : z.arg ∈ Ioo (-Real.pi) Real.pi := by
    refine ⟨neg_pi_lt_arg z, ?_⟩
    rcases eq_or_lt_of_le (arg_le_pi z) with heq | hlt
    · exfalso
      have hpi := arg_eq_pi_iff.mp heq
      rcases hz_im with h | h
      · exact h hpi.2
      · linarith [hpi.1]
    · exact hlt
  have hpi2 : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hr : 0 < ‖z‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _
  have hcos : 0 < Real.cos (z.arg / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [harg_range.1], by linarith [harg_range.2]⟩
  rw [hre_im]
  refine ⟨?_, fun hzim ↦ ?_⟩
  · simp only [mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, zero_mul, sub_zero,
      one_mul, add_zero]
    positivity
  · have harg_neg : z.arg ∈ Ioo (-Real.pi) 0 := ⟨neg_pi_lt_arg z, arg_neg_iff.mpr hzim⟩
    have hsin : Real.sin (z.arg / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [harg_neg.2]) (by linarith [harg_neg.1])
    simp only [mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, zero_mul, zero_add,
      add_zero, one_mul]
    exact mul_neg_of_pos_of_neg hr hsin

theorem branchSqrtSubSq_im_neg_of_stripDomain {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) : (branchSqrtSubSq k w).im < 0 := by
  rw [stripDomain_def, abs_of_neg hk] at hw
  have him := abs_lt.mp hw
  have h1 := cpow_half_re_pos_of_ne_nonpos (z := k - w) (Or.inl (by simp only [sub_im]; linarith))
  have h2 := cpow_half_re_pos_of_ne_nonpos (z := k + w) (Or.inl (by simp only [add_im]; linarith))
  have h1' := h1.2 (by simp only [sub_im]; linarith)
  have h2' := h2.2 (by simp only [add_im]; linarith)
  rw [branchSqrtSubSq_def, mul_im]
  nlinarith [h1.1, h2.1]

theorem branchSqrtSubSq_scale_eq {k : ℂ} (hk : WaveNumberDomain k) {w : ℝ} (hw : 0 < w) :
    branchSqrtSubSq k (w : ℂ) =
      -Complex.I * (w : ℂ) * (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ) := by
  have hk_im : k.im < 0 := hk.2
  have hw_c : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have him_LHS : (branchSqrtSubSq k (w : ℂ)).im < 0 :=
    branchSqrtSubSq_im_neg_of_stripDomain hk_im (by simp [StripDomain, abs_of_neg hk_im, hk_im])
  have hζ_re : 0 < (k / (w : ℂ)).re := by
    rw [div_ofReal_re]
    exact div_pos hk.1 hw
  have hζ_im : (k / (w : ℂ)).im < 0 := by
    rw [div_ofReal_im]
    exact div_neg_of_neg_of_pos hk.2 hw
  have h1m_im : 0 < (1 - (k / (w : ℂ)) ^ 2).im := by
    simp only [sub_im, one_im, sq, mul_im, zero_sub]
    nlinarith
  have hsqrt_re : 0 < ((1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)).re :=
    (cpow_half_re_pos_of_ne_nonpos (Or.inl h1m_im.ne')).1
  have him_RHS : (-Complex.I * (w : ℂ) * (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)).im < 0 := by
    simp only [mul_im, neg_im, I_im, neg_re, I_re, ofReal_re, ofReal_im, mul_re]
    nlinarith
  have hsq : (branchSqrtSubSq k (w : ℂ)) ^ 2 =
      (-Complex.I * (w : ℂ) * (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [branchSqrtSubSq_sq, mul_pow, mul_pow]
    have hne : 1 - (k / (w : ℂ)) ^ 2 ≠ 0 := fun h ↦ by simp [h] at h1m_im
    have hsq2 : ((1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 - (k / (w : ℂ)) ^ 2 := by
      rw [sq, ← cpow_add _ _ hne]; norm_num
    rw [hsq2]
    field_simp [hw_c]
    rw [I_sq]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have him := congr_arg Complex.im h
    rw [neg_im] at him
    linarith

theorem analyticOnNhd_branchSqrtSubSq (k : ℂ) :
    AnalyticOnNhd ℂ (branchSqrtSubSq k) {w : ℂ | SlitDomain k w} := by
  refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) (isOpen_slitDomain k)
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (k - z) ^ (1 / 2 : ℂ)) w :=
    ((differentiableAt_const k).sub differentiableAt_id).cpow_const
      (sub_mem_slitPlane_of_slitDomain hw)
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (k + z) ^ (1 / 2 : ℂ)) w :=
    ((differentiableAt_const k).add differentiableAt_id).cpow_const
      (add_mem_slitPlane_of_slitDomain hw)
  exact (h1.mul h2).differentiableWithinAt

/-! ### Core Paper Integrals and Green's Functions -/

/-- Fourier cosine transform `L(k, w) = ∫₀^∞ H_0^{(2)}(k x) cos(w x) dx` (Eq. (1)). -/
@[expose] def hankelCosTransform (k w : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), hankelH2 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ))

theorem hankelCosTransform_def (k w : ℂ) :
    hankelCosTransform k w =
      ∫ x in Ioi (0 : ℝ), hankelH2 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ)) :=
  rfl

/-- Scaled integral `F(ζ) = ∫₀^∞ H_0^{(2)}(ζ x) cos(x) dx` (Eq. (2)). -/
@[expose] def scaledTransform (ζ : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), hankelH2 0 (ζ * (x : ℂ)) * Complex.cos (x : ℂ)

theorem scaledTransform_def (ζ : ℂ) :
    scaledTransform ζ =
      ∫ x in Ioi (0 : ℝ), hankelH2 0 (ζ * (x : ℂ)) * Complex.cos (x : ℂ) :=
  rfl

/-- Laplace sine–logarithm auxiliary integral `M(β, ξ) = ∫₀^∞ e^{-β x} sin(ξ x) log(x) dx`
(Eq. (13)). -/
@[expose] def laplaceSinLog (β ξ : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.sin (ξ * x) * Real.log x

theorem laplaceSinLog_def (β ξ : ℝ) :
    laplaceSinLog β ξ =
      ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.sin (ξ * x) * Real.log x :=
  rfl

/-- Diagonal slice `N(η) = M(η, 1) = ∫₀^∞ e^{-η x} sin(x) log(x) dx` (Eqs. (16), (30)). -/
@[expose] def laplaceSinLogSlice (η : ℝ) : ℝ :=
  laplaceSinLog η 1

theorem laplaceSinLogSlice_def (η : ℝ) :
    laplaceSinLogSlice η =
      ∫ x in Ioi (0 : ℝ), Real.exp (-η * x) * Real.sin x * Real.log x := by
  simp [laplaceSinLogSlice, laplaceSinLog_def]

/-- Two-dimensional Helmholtz Green's function `G(x, y) = (i / 4) H_0^{(2)}(k ρ)` (Eq. (20)). -/
@[expose] def helmholtzGreen2D (k : ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I / 4) * hankelH2 0 (k * (‖x‖ : ℂ))

theorem helmholtzGreen2D_def (k : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D k x = (Complex.I / 4) * hankelH2 0 (k * (‖x‖ : ℂ)) :=
  rfl

/-- 1D Fourier transform `G̃(w, y) = ∫_{-∞}^∞ e^{i w x} G(x, y) dx` (Eq. (21)). -/
@[expose] def helmholtzGreen1DFourier (k w : ℂ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * w * (x : ℂ)) *
    helmholtzGreen2D k (WithLp.toLp 2 ![x, y])

theorem helmholtzGreen1DFourier_def (k w : ℂ) (y : ℝ) :
    helmholtzGreen1DFourier k w y =
      ∫ x : ℝ, Complex.exp (Complex.I * w * (x : ℂ)) *
        helmholtzGreen2D k (WithLp.toLp 2 ![x, y]) :=
  rfl

/-! ### Macdonald–Hankel Decay & Small-Argument Estimates -/

/-- Exact connection `H_0^{(2)}(z) = (2 i / π) K_0(i z)` for `Im z < 0`. -/
theorem hankelH2_zero_eq_const_mul_besselK {z : ℂ} (hz : z.im < 0) :
    hankelH2 0 z = (2 * Complex.I / (Real.pi : ℂ)) * besselK 0 (Complex.I * z) := by
  have hre : 0 < (Complex.I * z).re := by simp [hz]
  have hK := besselK_zero_eq_hankelH2 hre
  have hnegI : -Complex.I * (Complex.I * z) = z := by
    calc -Complex.I * (Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
      _ = -(-1) * z := by rw [Complex.I_mul_I]
      _ = z := by ring
  rw [hnegI] at hK
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hK]
  calc hankelH2 0 z
      = -(Complex.I * Complex.I) * ((Real.pi : ℂ) / (Real.pi : ℂ)) * hankelH2 0 z := by
          rw [Complex.I_mul_I, div_self hpi]; ring
    _ = (2 * Complex.I / (Real.pi : ℂ)) * (-(Real.pi : ℂ) * Complex.I / 2 * hankelH2 0 z) := by
          ring

/-- Exact connection `H_1^{(2)}(z) = -(2 / π) K_1(i z)` for `Im z < 0`. -/
theorem hankelH2_one_eq_const_mul_besselK {z : ℂ} (hz : z.im < 0) :
    hankelH2 1 z = -(2 / (Real.pi : ℂ)) * besselK 1 (Complex.I * z) := by
  have hre : 0 < (Complex.I * z).re := by simp [hz]
  have hK := besselK_eq_hankelH2 1 hre
  have hnegI : -Complex.I * (Complex.I * z) = z := by
    calc -Complex.I * (Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
      _ = -(-1) * z := by rw [Complex.I_mul_I]
      _ = z := by ring
  have hexp : exp (-Complex.I * (Real.pi : ℂ) * (1 : ℝ) / 2) = -Complex.I := by
    rw [ofReal_one, mul_one, show -Complex.I * (Real.pi : ℂ) / 2 =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, exp_ofReal_mul_I]
    simp
  rw [hnegI, hexp] at hK
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hK, ofReal_one]
  calc hankelH2 1 z
      = -(Complex.I * Complex.I) * ((Real.pi : ℂ) / (Real.pi : ℂ)) * hankelH2 1 z := by
          rw [Complex.I_mul_I, div_self hpi]; ring
    _ = -(2 / (Real.pi : ℂ)) *
          (-(Real.pi : ℂ) * Complex.I / 2 * -Complex.I * hankelH2 1 z) := by
          ring

/-- Exponential decay bound on `H_0^{(2)}(z)` for `Im z < 0`:
`‖H_0^{(2)}(z)‖ ≤ (2 / π) * √(2 / (-z.im)) * exp (z.im)`. -/
theorem norm_hankelH2_zero_le {z : ℂ} (hz : z.im < 0) :
    ‖hankelH2 0 z‖ ≤ (2 / Real.pi) * Real.sqrt (2 / (-z.im)) * Real.exp z.im := by
  rw [hankelH2_zero_eq_const_mul_besselK hz, norm_mul, norm_div, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hre : 0 < (Complex.I * z).re := by simp [hz]
  have hK1 : ‖besselK 0 (Complex.I * z)‖ ≤ Real.besselK 0 (Complex.I * z).re :=
    norm_besselK_le 0 (Complex.I * z)
  have hK2 := Real.besselK_zero_le_sqrt_two_div_mul_exp_neg hre
  have hre_eq : (Complex.I * z).re = -z.im := by simp
  rw [hre_eq] at hK2
  calc (2 / Real.pi) * ‖besselK 0 (Complex.I * z)‖
      ≤ (2 / Real.pi) * (Real.sqrt (2 / (-z.im)) * Real.exp (-(-z.im))) := by
        gcongr; exact hK1.trans (hre_eq ▸ hK2)
    _ = (2 / Real.pi) * Real.sqrt (2 / (-z.im)) * Real.exp z.im := by rw [neg_neg]; ring

private lemma norm_besselK_one_sub_exp_div_le_self {z : ℂ} (hz : 0 < z.re) :
    ‖besselK 1 z - exp (-z) / z‖ ≤ 1 := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := 1) zero_lt_one
  have hle_exp : ∀ t : ℝ, ‖exp (-z * (Real.cosh t : ℂ)) * (Real.exp (-t) : ℂ)‖ ≤ Real.exp (-t) :=
    fun t ↦ by
      rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp]
      nlinarith [Real.exp_pos (-t), Real.exp_le_one_iff.mpr
        (show -z.re * Real.cosh t ≤ 0 by nlinarith [Real.cosh_pos t])]
  have hint_exp : IntegrableOn (fun t : ℝ ↦ exp (-z * (Real.cosh t : ℂ)) * (Real.exp (-t) : ℂ))
      (Ioi 0) := hint1.mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall hle_exp)
  have hint_sinh : IntegrableOn (fun t : ℝ ↦ exp (-z * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ))
      (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hz).norm.mono'
      (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sinh_pos_iff.mpr ht),
      show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp,
      norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos (1 * t)),
      show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp, one_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-t)]) (Real.exp_pos _).le
  have hftc : ∫ t in Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) =
      exp (-z) / z := by
    let g : ℝ → ℂ := fun t ↦ -(exp (-z * (Real.cosh t : ℂ)) / z)
    have htop : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))).div_const ‖z‖)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      rw [show ‖g t‖ = Real.exp (-z.re * Real.cosh t) / ‖z‖ by
        dsimp only [g]; rw [norm_neg, norm_div, Complex.norm_exp]; simp]
      have h1 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
      have h2 : (1 + t / 2) ^ 2 ≤ Real.exp t :=
        (pow_le_pow_left₀ (by linarith) h1 2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
      have hct : t ≤ Real.cosh t := by
        rw [Real.cosh_eq]; nlinarith [sq_nonneg (t / 2 - 1), Real.exp_pos (-t)]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg z)
    simpa [g, Real.cosh_zero] using integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ ((((Real.hasDerivAt_cosh t).ofReal_comp).const_mul (-z)).cexp.div_const
        z).neg.congr_deriv (by field_simp [hz0])) hint_sinh htop
  rw [show besselK 1 z - exp (-z) / z =
      ∫ t in Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * (Real.exp (-t) : ℂ) by
    rw [besselK_def, ← hftc, ← integral_sub (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hz) hint_sinh]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [one_mul, ← mul_sub, show (Real.cosh t : ℂ) - (Real.sinh t : ℂ) = (Real.exp (-t) : ℂ) by
      exact_mod_cast Real.cosh_sub_sinh t]]
  exact ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hint_exp.norm hint1 measurableSet_Ioi fun t _ ↦ hle_exp t)).trans_eq
    (by simpa using (Real.Gamma_eq_integral (s := 1) zero_lt_one).symm.trans Real.Gamma_one)

/-- Uniform small-argument bound `‖z * H_1^{(2)}(z)‖ ≤ (2 / π) * (‖z‖ + exp (z.im))`
for `Im z < 0`. -/
theorem norm_mul_hankelH2_one_le {z : ℂ} (hz : z.im < 0) :
    ‖z * hankelH2 1 z‖ ≤ (2 / Real.pi) * (‖z‖ + Real.exp z.im) := by
  have hre : 0 < (Complex.I * z).re := by simp [hz]
  rw [hankelH2_one_eq_const_mul_besselK hz,
    show z * (-(2 / (Real.pi : ℂ)) * besselK 1 (Complex.I * z)) =
      (2 * Complex.I / (Real.pi : ℂ)) * ((Complex.I * z) * besselK 1 (Complex.I * z)) by
      calc z * (-(2 / (Real.pi : ℂ)) * besselK 1 (Complex.I * z))
          = -(2 / (Real.pi : ℂ)) * z * besselK 1 (Complex.I * z) := by ring
        _ = (2 * (Complex.I * Complex.I) / (Real.pi : ℂ)) * z * besselK 1 (Complex.I * z) := by
            rw [Complex.I_mul_I]; ring
        _ = (2 * Complex.I / (Real.pi : ℂ)) * ((Complex.I * z) * besselK 1 (Complex.I * z)) := by
            ring]
  rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  have hsub := norm_besselK_one_sub_exp_div_le_self hre
  have hw0 : Complex.I * z ≠ 0 := fun h ↦ by simp [h] at hre
  have hmul : (Complex.I * z) * besselK 1 (Complex.I * z) =
      (Complex.I * z) * (besselK 1 (Complex.I * z) - exp (-(Complex.I * z)) / (Complex.I * z)) +
        exp (-(Complex.I * z)) := by
    rw [mul_sub, mul_div_cancel₀ _ hw0]
    ring
  rw [hmul]
  calc ‖(Complex.I * z) * (besselK 1 (Complex.I * z) - exp (-(Complex.I * z)) / (Complex.I * z)) +
        exp (-(Complex.I * z))‖
      ≤ ‖(Complex.I * z) * (besselK 1 (Complex.I * z) - exp (-(Complex.I * z)) / (Complex.I * z))‖ +
          ‖exp (-(Complex.I * z))‖ := norm_add_le _ _
    _ ≤ ‖Complex.I * z‖ * 1 + Real.exp z.im := by
        rw [norm_mul, Complex.norm_exp]
        have hre_exp : (-(Complex.I * z)).re = z.im := by simp
        rw [hre_exp]
        exact add_le_add (mul_le_mul_of_nonneg_left hsub (norm_nonneg _)) le_rfl
    _ = ‖z‖ + Real.exp z.im := by rw [norm_mul, Complex.norm_I, one_mul, mul_one]

/-- Exponential decay bound on `H_1^{(2)}(z)` for `Im z < 0`:
`‖H_1^{(2)}(z)‖ ≤ (2 / π) * √(2 * π / (-z.im)) * exp (z.im + 1 / (2 * (-z.im)))`. -/
theorem norm_hankelH2_one_le {z : ℂ} (hz : z.im < 0) :
    ‖hankelH2 1 z‖ ≤
      (2 / Real.pi) * Real.sqrt (2 * Real.pi / (-z.im)) * Real.exp (z.im + 1 / (2 * (-z.im))) := by
  have hre : 0 < (Complex.I * z).re := by simp [hz]
  rw [hankelH2_one_eq_const_mul_besselK hz, norm_mul, norm_neg, norm_div, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hK1 := norm_besselK_le 1 (Complex.I * z)
  have hK2 := Real.besselK_le_sqrt_two_mul_pi_div_mul_exp 1 hre
  have hre_eq : (Complex.I * z).re = -z.im := by simp
  rw [hre_eq] at hK2
  calc (2 / Real.pi) * ‖besselK 1 (Complex.I * z)‖
      ≤ (2 / Real.pi) *
          (Real.sqrt (2 * Real.pi / (-z.im)) *
            Real.exp (-(-z.im) + 1 ^ 2 / (2 * (-z.im)))) := by
        gcongr; exact hK1.trans (hre_eq ▸ hK2)
    _ = (2 / Real.pi) * Real.sqrt (2 * Real.pi / (-z.im)) *
          Real.exp (z.im + 1 / (2 * (-z.im))) := by
        rw [neg_neg, one_pow]; ring

/-! ### Small-Argument Logarithmic Expansion of `H_0^{(2)}(z)` -/

private lemma norm_log_le_abs_log_add_pi {w : ℂ} :
    ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
  rw [Complex.log]
  calc ‖(Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I‖
      ≤ ‖(Real.log ‖w‖ : ℂ)‖ + ‖(w.arg : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖w‖| + |w.arg| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |Real.log ‖w‖| + Real.pi := by
        gcongr; exact abs_arg_le_pi w

private lemma besselJ_zero_sub_one_bound {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselJ 0 z - 1‖ ≤ ‖z‖ ^ 2 := by
  have hs := Complex.hasSum_besselJ_natCast 0 z
  have hs_shift := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one, pow_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one] at hs_shift
  have hsum : HasSum (fun j : ℕ ↦
      (-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
        (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ)))
      (besselJ 0 z - 1) := by
    simpa [sub_eq_add_neg, add_comm] using hs_shift
  have hgeom : HasSum (fun j : ℕ ↦ ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1)) (‖z‖ ^ 2 * (1 / 3)) := by
    have h1 : HasSum (fun j : ℕ ↦ (1 / 4 : ℝ) ^ (j + 1)) (1 / 3 : ℝ) := by
      have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      have hg1 := hg.mul_left (1 / 4 : ℝ)
      refine hg1.congr_fun (fun n ↦ ?_) |>.trans_eq (by norm_num)
      rw [pow_succ']
    simpa [mul_assoc] using h1.mul_left (‖z‖ ^ 2)
  have hbd : ∀ j : ℕ, ‖(-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
      (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ))‖ ≤
      ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1) := fun j ↦ by
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
      Complex.norm_ofNat, norm_mul]
    simp only [Complex.norm_natCast]
    have hfact : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) * ((j + 1 + 0).factorial : ℝ) := by
      have hf1 : (1 : ℝ) ≤ (j + 1).factorial := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
      exact one_le_mul_of_one_le_of_one_le hf1 hf1
    have hpow : (‖z‖ / 2) ^ (2 * (j + 1)) ≤ ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1) := by
      rw [div_pow, show (2 : ℝ) ^ (2 * (j + 1)) = 4 ^ (j + 1) by
        rw [pow_mul]; norm_num, div_eq_mul_inv, ← inv_pow, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num,
        pow_mul, pow_succ']
      have hle1 : (‖z‖ ^ 2) ^ j ≤ 1 := pow_le_one₀ (sq_nonneg ‖z‖) (by nlinarith [norm_nonneg z])
      calc (‖z‖ ^ 2 * (‖z‖ ^ 2) ^ j) * (1 / 4 : ℝ) ^ (j + 1)
          ≤ (‖z‖ ^ 2 * 1) * (1 / 4 : ℝ) ^ (j + 1) := by gcongr
        _ = ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1) := by rw [mul_one]
    calc (‖z‖ / 2) ^ (2 * (j + 1)) / (((j + 1).factorial : ℝ) * ((j + 1 + 0).factorial : ℝ))
        ≤ (‖z‖ / 2) ^ (2 * (j + 1)) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hfact
      _ = (‖z‖ / 2) ^ (2 * (j + 1)) := div_one _
      _ ≤ ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1) := hpow
  have hs_norm : Summable (fun j : ℕ ↦ ‖(-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
      (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hgeom.summable
  calc ‖besselJ 0 z - 1‖
      = ‖∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
          (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ))‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' j : ℕ, ‖(-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
          (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ))‖ :=
        norm_tsum_le_tsum_norm hs_norm
    _ ≤ ‖z‖ ^ 2 * (1 / 3) := hgeom.tsum_eq ▸ Summable.tsum_le_tsum hbd hs_norm hgeom.summable
    _ ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]

/-- Quantitative small-argument logarithmic error estimate for `H_0^{(2)}(z)`:
there exists `C > 0` such that for all `z ≠ 0` with `‖z‖ ≤ 1`,
`‖H_0^{(2)}(z) - (1 - (2 i / π) (log (z / 2) + γ))‖ ≤ C * ‖z‖^2 * (1 + |log ‖z‖|)`. -/
theorem exists_norm_hankelH2_zero_sub_log_le :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
      ‖hankelH2 0 z -
          (1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)))‖ ≤
        C * ‖z‖ ^ 2 * (1 + |Real.log ‖z‖|) := by
  let M_const : ℝ := (Real.pi + Real.log 2 + Real.eulerMascheroniConstant + 1)
  have hM_pos : 0 < M_const := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hgam : 0 < Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    dsimp [M_const]; positivity
  refine ⟨1 + (2 / Real.pi) * M_const, by positivity, fun z hz0 hz1 ↦ ?_⟩
  rw [hankelH2_eq 0 hz0]
  have hY : besselY 0 z = (2 / (Real.pi : ℂ)) * deriv (fun κ : ℂ ↦ besselJ κ z) 0 := by
    have hb := besselY_intCast 0 hz0
    simp only [Int.cast_zero, zpow_zero, neg_zero] at hb
    rw [hb]; ring
  have hJ_bd := besselJ_zero_sub_one_bound hz1
  have hs := Complex.hasSum_deriv_order_besselJ_natCast hz0 0
  have hs_shift := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one, pow_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one, harmonic_zero] at hs_shift
  have hsum_d : HasSum (fun j : ℕ ↦
      (-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
        (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ)) *
        (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 1 + 0)))
      (deriv (fun κ : ℂ ↦ besselJ κ z) 0 -
        (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))) := by
    simpa [sub_eq_add_neg, add_comm] using hs_shift
  have hgeom_j : HasSum (fun j : ℕ ↦ (1 / 4 : ℝ) ^ (j + 1)) (1 / 3 : ℝ) := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact (hg.mul_left (1 / 4 : ℝ)).congr_fun (fun n ↦ (pow_succ' (1 / 4 : ℝ) n)) |>.trans_eq
      (by norm_num)
  let R_term : ℝ := M_const * ‖z‖ ^ 2 * (1 + |Real.log ‖z‖|)
  have hR_nonneg : 0 ≤ R_term := by dsimp [R_term]; positivity
  have hlog_bd : ‖Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ ≤
      (M_const - 1) * (1 + |Real.log ‖z‖|) := by
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlog2 : |Real.log (‖z‖ / 2)| ≤ |Real.log ‖z‖| + Real.log 2 := by
      rw [Real.log_div hnorm.ne' two_ne_zero]
      exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))])
    have hnorm_div : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
    have hgam0 : 0 ≤ Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    calc ‖Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖
        ≤ ‖Complex.log (z / 2)‖ + ‖(Real.eulerMascheroniConstant : ℂ)‖ := norm_add_le _ _
      _ ≤ (|Real.log ‖z / 2‖| + Real.pi) + Real.eulerMascheroniConstant := by
          rw [Complex.norm_real, Real.norm_of_nonneg hgam0]
          gcongr; exact norm_log_le_abs_log_add_pi
      _ ≤ |Real.log ‖z‖| + Real.log 2 + Real.pi + Real.eulerMascheroniConstant := by
          rw [hnorm_div]; linarith
      _ = |Real.log ‖z‖| + (M_const - 1) := by dsimp [M_const]; ring
      _ ≤ (M_const - 1) * (1 + |Real.log ‖z‖|) := by
          have hM1 : 1 ≤ M_const - 1 := by
            dsimp [M_const]
            have := Real.pi_gt_three
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
            have := Real.one_half_lt_eulerMascheroniConstant
            linarith
          nlinarith [abs_nonneg (Real.log ‖z‖)]
  have hharm_le : ∀ n : ℕ, (harmonic n : ℝ) ≤ n := fun n ↦ by
    rw [harmonic, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    calc ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)⁻¹
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos i)
      _ = n := by simp
  have hharm_nonneg : ∀ n : ℕ, (0 : ℝ) ≤ (harmonic n : ℝ) := fun n ↦ by
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_nonneg fun i _ ↦ by positivity
  have hM1_nonneg : 0 ≤ M_const - 1 := by
    dsimp [M_const]
    linarith [Real.pi_pos, Real.log_pos (by norm_num : (1 : ℝ) < 2),
      Real.one_half_lt_eulerMascheroniConstant]
  have hterm_bd : ∀ j : ℕ,
      ‖(-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
          (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ)) *
          (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 1 + 0))‖ ≤
        R_term * (1 / 4 : ℝ) ^ (j + 1) := fun j ↦ by
    have h1 : ‖(-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
        (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ))‖ ≤
        ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
        Complex.norm_ofNat, norm_mul]
      simp only [Complex.norm_natCast]
      have hfac1 : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1).factorial : ℝ) := by
        exact_mod_cast Nat.self_le_factorial (j + 1)
      have hfac2 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (j + 1))
      have hfac_prod : ((j + 1 : ℕ) : ℝ) ≤
          ((j + 1).factorial : ℝ) * ((j + 1 + 0).factorial : ℝ) := by
        calc ((j + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
          _ ≤ ((j + 1).factorial : ℝ) * ((j + 1 + 0).factorial : ℝ) :=
              mul_le_mul hfac1 (by simpa using hfac2) zero_le_one (by positivity)
      have hpow : (‖z‖ / 2) ^ (2 * (j + 1)) ≤ ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1) := by
        rw [div_pow, show (2 : ℝ) ^ (2 * (j + 1)) = 4 ^ (j + 1) by rw [pow_mul]; norm_num,
          div_eq_mul_inv, ← inv_pow, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num, pow_mul, pow_succ']
        have hle1 : (‖z‖ ^ 2) ^ j ≤ 1 := pow_le_one₀ (sq_nonneg ‖z‖) (by nlinarith [norm_nonneg z])
        calc (‖z‖ ^ 2 * (‖z‖ ^ 2) ^ j) * (1 / 4 : ℝ) ^ (j + 1)
            ≤ (‖z‖ ^ 2 * 1) * (1 / 4 : ℝ) ^ (j + 1) := by gcongr
          _ = ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1) := by rw [mul_one]
      calc (‖z‖ / 2) ^ (2 * (j + 1)) / (((j + 1).factorial : ℝ) * ((j + 1 + 0).factorial : ℝ))
          ≤ (‖z‖ / 2) ^ (2 * (j + 1)) / ((j + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_prod
        _ ≤ ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by gcongr
    have h2 : ‖Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 1 + 0)‖ ≤
        (M_const - 1) * (1 + |Real.log ‖z‖|) + ((j + 1 : ℕ) : ℝ) := by
      have hh0 := hharm_nonneg (j + 1 + 0)
      calc ‖Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 1 + 0)‖
          ≤ ‖Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ +
              ‖((harmonic (j + 1 + 0) : ℚ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ (M_const - 1) * (1 + |Real.log ‖z‖|) + (harmonic (j + 1 + 0) : ℝ) := by
            gcongr
            rw [Complex.norm_ratCast, abs_of_nonneg hh0]
        _ ≤ (M_const - 1) * (1 + |Real.log ‖z‖|) + ((j + 1 : ℕ) : ℝ) := by
            gcongr; simpa using hharm_le (j + 1)
    rw [norm_mul]
    calc ‖(-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
            (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ))‖ *
          ‖Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 1 + 0)‖
        ≤ (‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) *
            ((M_const - 1) * (1 + |Real.log ‖z‖|) + ((j + 1 : ℕ) : ℝ)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((M_const - 1) * (1 + |Real.log ‖z‖|) / ((j + 1 : ℕ) : ℝ) + 1) *
            (‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1)) := by
          have hjpos : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hjpos]
      _ ≤ ((M_const - 1) * (1 + |Real.log ‖z‖|) + (1 + |Real.log ‖z‖|)) *
            (‖z‖ ^ 2 * (1 / 4 : ℝ) ^ (j + 1)) := by
          refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
          · exact div_le_self (mul_nonneg hM1_nonneg (by positivity))
              (by exact_mod_cast Nat.succ_pos j)
          · linarith [abs_nonneg (Real.log ‖z‖)]
      _ = R_term * (1 / 4 : ℝ) ^ (j + 1) := by dsimp [R_term]; ring
  have hd_bd : ‖deriv (fun κ : ℂ ↦ besselJ κ z) 0 -
      (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖ ≤ R_term := by
    have hgs := hgeom_j.mul_left R_term
    have hs_norm : Summable (fun j : ℕ ↦
        ‖(-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
            (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 1 + 0))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgs.summable
    calc ‖deriv (fun κ : ℂ ↦ besselJ κ z) 0 -
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖
        = ‖∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
            (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ) -
              harmonic (j + 1 + 0))‖ := by rw [hsum_d.tsum_eq]
      _ ≤ ∑' j : ℕ, ‖(-1 : ℂ) ^ (j + 1) * (z / 2) ^ (2 * (j + 1)) /
            (((j + 1).factorial : ℂ) * ((j + 1 + 0).factorial : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 1 + 0))‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ R_term * (1 / 3) := hgs.tsum_eq ▸ Summable.tsum_le_tsum hterm_bd hs_norm hgs.summable
      _ ≤ R_term := by linarith
  have heq : besselJ 0 z - Complex.I * besselY 0 z -
      (1 - (2 * Complex.I / (Real.pi : ℂ)) *
        (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))) =
      (besselJ 0 z - 1) - (2 * Complex.I / (Real.pi : ℂ)) *
        (deriv (fun κ : ℂ ↦ besselJ κ z) 0 -
          (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))) := by
    rw [hY]; ring
  rw [heq]
  calc ‖(besselJ 0 z - 1) - (2 * Complex.I / (Real.pi : ℂ)) *
          (deriv (fun κ : ℂ ↦ besselJ κ z) 0 -
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)))‖
      ≤ ‖besselJ 0 z - 1‖ +
          ‖(2 * Complex.I / (Real.pi : ℂ)) *
            (deriv (fun κ : ℂ ↦ besselJ κ z) 0 -
              (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)))‖ := norm_sub_le _ _
    _ = ‖besselJ 0 z - 1‖ + (2 / Real.pi) *
          ‖deriv (fun κ : ℂ ↦ besselJ κ z) 0 -
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖ := by
        rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ ‖z‖ ^ 2 + (2 / Real.pi) * R_term := add_le_add hJ_bd (mul_le_mul_of_nonneg_left hd_bd
        (by positivity))
    _ ≤ (1 + (2 / Real.pi) * M_const) * ‖z‖ ^ 2 * (1 + |Real.log ‖z‖|) := by
        dsimp [R_term]
        nlinarith [sq_nonneg ‖z‖, abs_nonneg (Real.log ‖z‖)]

/-- Small-argument logarithmic limit:
`H_0^{(2)}(z) - (1 - (2 i / π) (log (z / 2) + γ)) → 0` as `z → 0` (`z ≠ 0`). -/
theorem tendsto_hankelH2_zero_sub_log :
    Tendsto (fun z : ℂ ↦
        hankelH2 0 z -
          (1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))))
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_hankelH2_zero_sub_log_le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlog : Tendsto (fun z : ℂ ↦ ‖z‖ ^ 2 * (1 + |Real.log ‖z‖|)) (𝓝[≠] 0) (𝓝 0) := by
    have hr : Tendsto (fun r : ℝ ↦ r ^ 2 * (1 + |Real.log r|)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ |Real.log r * r ^ (2 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_log_mul_rpow_nhdsGT_zero two_pos).abs
      have h2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hsum : Tendsto (fun r : ℝ ↦ r ^ 2 + |Real.log r * r ^ (2 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
        simpa using h2.add h1
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
      simp only [Real.rpow_two, abs_mul, abs_of_pos (sq_pos_of_pos hr0)]
      ring
    have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun z hz ↦ norm_pos_iff.mpr hz⟩
    exact hr.comp hnorm
  refine squeeze_zero_norm' ?_ (by simpa using hlog.const_mul C)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz0 hz1
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hz_le : ‖z‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz1
    exact hz1.le
  exact (hbd z hz0 hz_le).trans_eq (by ring)

/-! ### Integrability and Scaling Identity (Eq. (2)) -/

private lemma cos_norm_le_exp_abs_im (w : ℂ) (x : ℝ) :
    ‖Complex.cos (w * (x : ℂ))‖ ≤ Real.exp (|w.im| * |x|) := by
  rw [Complex.cos]
  have h1 : ‖exp (w * (x : ℂ) * Complex.I)‖ ≤ Real.exp (|w.im| * |x|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (w * (x : ℂ) * Complex.I).re = -(w.im * x) := by simp
    rw [hre]
    exact (neg_le_abs _).trans (by rw [abs_mul])
  have h2 : ‖exp (-(w * (x : ℂ)) * Complex.I)‖ ≤ Real.exp (|w.im| * |x|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-(w * (x : ℂ)) * Complex.I).re = w.im * x := by simp
    rw [hre]
    exact (le_abs_self _).trans (by rw [abs_mul])
  calc ‖(exp (w * (x : ℂ) * Complex.I) + exp (-(w * (x : ℂ)) * Complex.I)) / 2‖
      = ‖exp (w * (x : ℂ) * Complex.I) + exp (-(w * (x : ℂ)) * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖exp (w * (x : ℂ) * Complex.I)‖ + ‖exp (-(w * (x : ℂ)) * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp (|w.im| * |x|) + Real.exp (|w.im| * |x|)) / 2 := by
        gcongr
    _ = Real.exp (|w.im| * |x|) := by ring

private lemma integrableOn_rpow_neg_half_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * Real.exp (-a * x)) (Ioi 0) := by
  have heq : (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * Real.exp (-a * x)) =
      fun x ↦ Real.exp (-(a * x)) * x ^ ((1 / 2 : ℝ) - 1) := by
    ext x; norm_num; ring
  rw [heq]
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := (integrableOn_Ioi_comp_mul_left_iff
    (fun v : ℝ ↦ Real.exp (-v) * v ^ ((1 / 2 : ℝ) - 1)) 0 ha).2
    (by simpa [mul_zero] using h1)
  have h3 : IntegrableOn (fun x : ℝ ↦ a ^ (-((1 / 2 : ℝ) - 1)) *
      (Real.exp (-(a * x)) * (a * x) ^ ((1 / 2 : ℝ) - 1))) (Ioi 0) :=
    h2.const_mul (a ^ (-((1 / 2 : ℝ) - 1)))
  refine h3.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow ha.le hx.le]
  have hpow : a ^ (-((1 / 2 : ℝ) - 1)) * a ^ ((1 / 2 : ℝ) - 1) = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  linear_combination (Real.exp (-(a * x)) * x ^ ((1 / 2 : ℝ) - 1)) * hpow

theorem integrableOn_hankelH2_zero_mul_cos {k w : ℂ} (hk : k.im < 0) (hw : StripDomain k w) :
    IntegrableOn (fun x : ℝ ↦ hankelH2 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ))) (Ioi 0) := by
  rw [stripDomain_def, abs_of_neg hk] at hw
  have hkim_pos : 0 < -k.im := neg_pos.mpr hk
  have ha : 0 < (-k.im - |w.im|) := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ hankelH2 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ)))
      (Ioi 0) := by
    refine ContinuousOn.mul ?_ ((by fun_prop : Continuous fun x : ℝ ↦ Complex.cos (w * (x : ℂ)))
      |>.continuousOn)
    refine (analyticOnNhd_hankelH2 0).continuousOn.comp
      (by fun_prop : Continuous fun x : ℝ ↦ k * (x : ℂ)).continuousOn fun x hx ↦ ?_
    exact sub_mem_slitPlane_of_im_neg (by
      simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
      exact mul_neg_of_neg_of_pos hk hx)
  let C : ℝ := (2 / Real.pi) * Real.sqrt (2 / (-k.im))
  refine ((integrableOn_rpow_neg_half_mul_exp_neg ha).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hkim : (k * (x : ℂ)).im < 0 := by
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hk hx
  have hH := norm_hankelH2_zero_le hkim
  have hcos := cos_norm_le_exp_abs_im w x
  rw [show (k * (x : ℂ)).im = k.im * x by simp,
    show -(k.im * x) = (-k.im) * x by ring] at hH
  rw [abs_of_pos hx] at hcos
  have hsqrt : Real.sqrt (2 / ((-k.im) * x)) = Real.sqrt (2 / (-k.im)) * x ^ (-(1 / 2 : ℝ)) := by
    rw [show 2 / ((-k.im) * x) = (2 / (-k.im)) * x⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow x, Real.rpow_neg hx.le]
  rw [hsqrt] at hH
  rw [norm_mul]
  calc ‖hankelH2 0 (k * (x : ℂ))‖ * ‖Complex.cos (w * (x : ℂ))‖
      ≤ (C * x ^ (-(1 / 2 : ℝ)) * Real.exp (k.im * x)) * Real.exp (|w.im| * x) :=
        mul_le_mul (by dsimp [C]; linarith [hH]) hcos (norm_nonneg _) (by positivity)
    _ = C * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(-k.im - |w.im|) * x)) := by
        have hexp_eq : k.im * x + |w.im| * x = -(-k.im - |w.im|) * x := by ring
        rw [mul_assoc (C * x ^ (-(1 / 2 : ℝ))), ← Real.exp_add, hexp_eq]
        ring

theorem integrableOn_hankelH2_zero_mul_cos_of_im_neg {ζ : ℂ} (hζ : ζ.im < 0) :
    IntegrableOn (fun x : ℝ ↦ hankelH2 0 (ζ * (x : ℂ)) * Complex.cos (x : ℂ)) (Ioi 0) := by
  simpa using integrableOn_hankelH2_zero_mul_cos (k := ζ) (w := 1) hζ
    (by simp [StripDomain, abs_of_neg hζ, hζ])

/-- Scaling reduction `L(k, w) = (1 / w) * F(k / w)` for real `w > 0` (Eq. (2)). -/
theorem hankelCosTransform_eq_div_mul_scaledTransform (k : ℂ) {w : ℝ} (hw : 0 < w) :
    hankelCosTransform k (w : ℂ) = (w : ℂ)⁻¹ * scaledTransform (k / (w : ℂ)) := by
  rw [hankelCosTransform_def, scaledTransform_def]
  have hsub := integral_comp_mul_left_Ioi (fun x : ℝ ↦ hankelH2 0 ((k / (w : ℂ)) * (x : ℂ)) *
    Complex.cos (x : ℂ)) (0 : ℝ) hw
  simp only [mul_zero] at hsub
  have hw_c : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  rw [show (∫ x in Ioi (0 : ℝ), hankelH2 0 (k * (x : ℂ)) * Complex.cos ((w : ℂ) * (x : ℂ))) =
      ∫ x in Ioi (0 : ℝ), hankelH2 0 ((k / (w : ℂ)) * ((w * x : ℝ) : ℂ)) *
        Complex.cos ((w * x : ℝ) : ℂ) by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    push_cast
    rw [show (k / (w : ℂ)) * ((w : ℂ) * (x : ℂ)) = k * (x : ℂ) by field_simp [hw_c]]]
  rw [hsub, Complex.real_smul, ofReal_inv]

theorem integrableOn_exp_neg_mul_sin_mul_log {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x) * Real.sin (ξ * x) * Real.log x) (Ioi 0) := by
  have hlog_sq : IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x) * |Real.log x|) (Ioi 0) := by
    have hint_inv_half :
        IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * Real.exp (-β * x)) (Ioi 0) :=
      integrableOn_rpow_neg_half_mul_exp_neg hβ
    have hint_x : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-β * x)) (Ioi 0) := by
      have h := Real.GammaIntegral_convergent (s := 2) two_pos
      have h2 := (integrableOn_Ioi_comp_mul_left_iff
        (fun v : ℝ ↦ Real.exp (-v) * v ^ ((2 : ℝ) - 1)) 0 hβ).2
        (by simpa [mul_zero] using h)
      have h3 : IntegrableOn (fun x : ℝ ↦ β⁻¹ * (Real.exp (-(β * x)) * (β * x) ^ ((2 : ℝ) - 1)))
          (Ioi 0) := h2.const_mul β⁻¹
      refine h3.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      field_simp [hβ.ne']
    refine ((hint_inv_half.const_mul 2).add hint_x).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    have hlog_le : |Real.log x| ≤ 2 * x ^ (-(1 / 2 : ℝ)) + x := by
      rcases le_or_gt 1 x with hx1 | hx1
      · rw [abs_of_nonneg (Real.log_nonneg hx1)]
        have h1 := Real.log_le_sub_one_of_pos hx
        linarith [Real.rpow_nonneg hx.le (-(1 / 2 : ℝ))]
      · rw [abs_of_neg (Real.log_neg hx hx1)]
        have h1 : -Real.log x = 2 * Real.log (x ^ (-(1 / 2 : ℝ))) := by
          rw [Real.log_rpow hx]; ring
        have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-(1 / 2 : ℝ)))
        linarith
    calc Real.exp (-β * x) * |Real.log x|
        ≤ Real.exp (-β * x) * (2 * x ^ (-(1 / 2 : ℝ)) + x) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.exp_pos _).le
      _ = 2 * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-β * x)) + x * Real.exp (-β * x) := by ring
  refine hlog_sq.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-β * x) * |Real.sin (ξ * x)| * |Real.log x|
      ≤ Real.exp (-β * x) * 1 * |Real.log x| := by
        gcongr; exact Real.abs_sin_le_one _
    _ = Real.exp (-β * x) * |Real.log x| := by ring

end Papers.arxiv_2001_11987

end
