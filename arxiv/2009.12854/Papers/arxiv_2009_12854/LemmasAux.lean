module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12854.Defs

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order

/-!
# Auxiliary Lemmas: Disproofs and Repairs for Lemmas 2.10 and 2.12

Formalizes disproofs, discrepancy witnesses, and repaired proofs for Lemmas 2.10 and 2.12
of `main.tex` (`arXiv:2009.12854v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2009_12854.lemma_2_10_pole_order_discrepancy`,
  `Papers.arxiv_2009_12854.lemma_2_10_delta_pole_not_zero_of_V`,
  `Papers.arxiv_2009_12854.lemma_2_10_repaired`,
  `Papers.arxiv_2009_12854.lemma_2_10_repaired_nonvacuous`
* `Papers.arxiv_2009_12854.lemma_2_12_disproof`,
  `Papers.arxiv_2009_12854.lemma_2_12_literal_false`,
  `Papers.arxiv_2009_12854.lemma_2_12_repaired`

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Lines 238--246: discrepancy witnesses and repaired proof of Lemma 2.10.
  - Lines 256--258: entire counterexample and repaired proof assuming a pole.

## Formalization Notes

* Lemma 2.10 states `(nk + n - 1)` from `np` instead of `(n - 2m)(k + 1) - 1`
  and claims `F, G` share `(\infty, nk)` and all poles of `F, G` are zeros of `V`
  (`lemma_2_10_pole_order_discrepancy`, `lemma_2_10_delta_pole_not_zero_of_V`).
* Lemma 2.12 omits the hypothesis that `F` (or `G`) has at least one pole
  (`lemma_2_12_disproof`, `lemma_2_12_literal_false`, `lemma_2_12_repaired`).
-/

public section

namespace Papers.arxiv_2009_12854

open Filter Function MeromorphicOn Metric Polynomial Real Set ValueDistribution
open scoped Topology

/-! ### Shared Meromorphic, Transcendence, and Logarithmic Derivative Helpers -/

section SharedHelpers

private lemma analyticAt_of_diff {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : ℂ) :
    AnalyticAt ℂ g z := hg.differentiableOn.analyticOnNhd isOpen_univ z trivial

private lemma meromorphic_of_diff {g : ℂ → ℂ} (hg : Differentiable ℂ g) : Meromorphic g :=
  fun z ↦ (analyticAt_of_diff hg z).meromorphicAt

private lemma sharesValue_top_zero_of_diff {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) : SharesValue f g ⊤ 0 :=
  (sharesValue_zero_iff f g ⊤).mpr fun z ↦ by
    simp [poleMultiplicity_eq_zero_of_analyticAt (analyticAt_of_diff hf z),
      poleMultiplicity_eq_zero_of_analyticAt (analyticAt_of_diff hg z)]

private lemma ord_sub_ne_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c z : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - c) z ≠ ⊤ := fun ht ↦ hnc ⟨c,
  (((hf.fun_sub (Meromorphic.const c)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
    ⟨z, ht⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩

private lemma codiscrete_ne_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℂ) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ c :=
  ((hf.fun_sub (Meromorphic.const c)).meromorphicOn (s := univ)
    |>.codiscreteWithin_setOfPred_ne_zero fun z _ ↦ ord_sub_ne_top hf hnc c z).mono
    fun _ ↦ sub_ne_zero.mp

private lemma ord_eq_zero_of_an {φ : ℂ → ℂ} {z : ℂ} (hφ : AnalyticAt ℂ φ z) (h0 : φ z ≠ 0) :
    meromorphicOrderAt φ z = 0 :=
  (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hφ.meromorphicAt).mp
    ⟨φ z, h0, hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

private lemma pole_zero_of_ord_nn {f : ℂ → ℂ} {z : ℂ} (hf : Meromorphic f)
    (hnn : 0 ≤ meromorphicOrderAt f z) : poleMultiplicity f z = 0 := by
  rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)]
  cases h : meromorphicOrderAt f z with
  | top => simp
  | coe o => simp only [WithTop.untop₀_coe]; have := WithTop.coe_le_coe.mp (h ▸ hnn); omega

private lemma ord_pos_of_zm_pos {f : ℂ → ℂ} {z : ℂ} (hf : Meromorphic f)
    (hz : 0 < zeroMultiplicity f z) : 0 < meromorphicOrderAt f z := by
  rw [zeroMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)] at hz
  cases h : meromorphicOrderAt f z with
  | top => simp
  | coe o => simp only [h, WithTop.untop₀_coe] at hz; exact WithTop.coe_lt_coe.mpr (by omega)

private lemma pole_pos_of_ord_inv_pos {f : ℂ → ℂ} {z : ℂ} (hf : Meromorphic f)
    (hne : meromorphicOrderAt f z ≠ ⊤) (hinv : 0 < meromorphicOrderAt f⁻¹ z) :
    0 < poleMultiplicity f z := by
  rw [meromorphicOrderAt_inv] at hinv
  lift meromorphicOrderAt f z to ℤ using hne with o ho
  change (0 : WithTop ℤ) < ((-o : ℤ) : WithTop ℤ) at hinv
  have : 0 < -o := WithTop.coe_lt_coe.mp hinv
  rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z), ← ho]
  simp only [WithTop.untop₀_coe]; omega

private lemma pole_congr {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) (z : ℂ) :
    poleMultiplicity f z = poleMultiplicity g z := by
  rw [poleMultiplicity_def, poleMultiplicity_def,
    divisor_congr_codiscreteWithin (codiscreteWithin_mono (subset_univ _) h) isOpen_univ]

private lemma poleMultiplicity_sub_le {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (z : ℂ) : poleMultiplicity (f - g) z ≤ poleMultiplicity f z + poleMultiplicity g z := by
  rw [sub_eq_add_neg]; refine (poleMultiplicity_add_le hf hg.neg z).trans_eq ?_
  simp only [poleMultiplicity_def]
  rw [divisor_apply hg.neg.meromorphicOn (mem_univ z),
    divisor_apply hg.meromorphicOn (mem_univ z), ← meromorphicOrderAt_neg]

private lemma one_sub_inv_codiscrete {H : ℂ → ℂ} (hH : Meromorphic H)
    (hnc : ¬ ∃ w : ℂ, H =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    (∀ᶠ z in codiscrete ℂ, 1 - (H z)⁻¹ ≠ 0) ∧
      (∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ (fun w ↦ 1 - (H w)⁻¹) z) ∧
      logDeriv (fun w ↦ 1 - (H w)⁻¹) =ᶠ[codiscrete ℂ] fun z ↦ deriv H z / (H z * (H z - 1)) := by
  have ha : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ H z ∧ H z ≠ 0 ∧ H z ≠ 1 := by
    filter_upwards [(hH.meromorphicOn (s := univ)).analyticAt_mem_codiscreteWithin,
      codiscrete_ne_const hH hnc 0, codiscrete_ne_const hH hnc 1] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine ⟨ha.mono fun z ⟨_, h0, h1⟩ h ↦ h1 (sub_eq_zero.mp <| by
      rw [show H z - 1 = H z * (1 - (H z)⁻¹) by field_simp [h0], h, mul_zero]),
    ha.mono fun z ⟨hz, h0, _⟩ ↦ analyticAt_const.sub (hz.inv h0),
    ha.mono fun z ⟨hz, h0, h1⟩ ↦ ?_⟩
  have hd : HasDerivAt (fun w ↦ 1 - (H w)⁻¹) (deriv H z / H z ^ 2) z := by
    simpa [neg_div, sub_neg_eq_add] using
      (hasDerivAt_const z (1 : ℂ)).fun_sub (hz.differentiableAt.hasDerivAt.inv h0)
  rw [logDeriv_apply, hd.deriv]; field_simp [h0, sub_ne_zero.mpr h1]

private lemma fnV_logDeriv_eq {F G : ℂ → ℂ} (hf : Meromorphic F) (hg : Meromorphic G)
    (hf_nc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hg_nc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    fnV F G =ᶠ[codiscrete ℂ]
      logDeriv (fun z ↦ 1 - (F z)⁻¹) - logDeriv (fun z ↦ 1 - (G z)⁻¹) ∧
    fnV F G =ᶠ[codiscrete ℂ] logDeriv (fun z ↦ (1 - (F z)⁻¹) / (1 - (G z)⁻¹)) := by
  obtain ⟨hu0, hua, hul⟩ := one_sub_inv_codiscrete hf hf_nc
  obtain ⟨hv0, hva, hvl⟩ := one_sub_inv_codiscrete hg hg_nc
  have hsub : fnV F G =ᶠ[codiscrete ℂ]
      logDeriv (fun z ↦ 1 - (F z)⁻¹) - logDeriv (fun z ↦ 1 - (G z)⁻¹) := by
    filter_upwards [hul, hvl] with z hFz hGz; rw [fnV_def, Pi.sub_apply, hFz, hGz]
  refine ⟨hsub, hsub.trans ?_⟩
  filter_upwards [hu0, hv0, hua, hva] with z h1 h2 ha1 ha2
  exact (logDeriv_div z h1 h2 ha1.differentiableAt ha2.differentiableAt).symm

private lemma ord_inv_pos_of_pole {F : ℂ → ℂ} (hF : Meromorphic F)
    (hF_nc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w) {z₀ : ℂ}
    (hp : 0 < poleMultiplicity F z₀) :
    meromorphicOrderAt F⁻¹ z₀ = (poleMultiplicity F z₀ : ℤ) := by
  have hne : meromorphicOrderAt F z₀ ≠ ⊤ := by
    simpa [sub_zero] using ord_sub_ne_top hF hF_nc 0 z₀
  rw [poleMultiplicity_def, divisor_apply hF.meromorphicOn (mem_univ z₀)] at hp ⊢
  rw [meromorphicOrderAt_inv]
  lift meromorphicOrderAt F z₀ to ℤ using hne with n hn
  simp only [WithTop.untop₀_coe] at hp ⊢; rw [show ((-n).toNat : ℤ) = -n by omega]; rfl

private lemma isTranscendental_sub_const {g : ℂ → ℂ} (hg : IsTranscendental g) (c : ℂ) :
    IsTranscendental (fun z ↦ g z - c) := by
  let K : ℝ := posLog ‖c‖ + Real.log 2
  have hbd : ∀ r, |characteristic g ⊤ r - characteristic (fun z ↦ g z - c) ⊤ r| ≤ K :=
    fun r ↦ abs_characteristic_sub_characteristic_shift_le hg.meromorphic
  refine ⟨hg.meromorphic.fun_sub (Meromorphic.const c), ?_,
    squeeze_zero_norm' (a := fun r ↦ 2 * (Real.log r / characteristic g ⊤ r)) ?_
      (by simpa using hg.2.2.const_mul 2)⟩
  · filter_upwards [hg.tendsto_characteristic_top_atTop.eventually_gt_atTop K] with r hr
    linarith [(abs_le.mp (hbd r)).2]
  · filter_upwards [eventually_ge_atTop (1 : ℝ),
      hg.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * K + 1)] with r hr1 hrT
    have hK0 : 0 ≤ K := add_nonneg posLog_nonneg (Real.log_nonneg one_le_two)
    have hlow : characteristic g ⊤ r / 2 ≤ characteristic (fun z ↦ g z - c) ⊤ r := by
      linarith [(abs_le.mp (hbd r)).2]
    have hT' : 0 < characteristic g ⊤ r := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr1) (by linarith))]
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) hlow).trans_eq
      (by field_simp [hT'.ne'])

private lemma isTranscendental_of_point_lower {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hlow : ∀ᶠ r in atTop, ∃ w : ℂ, ‖w‖ ≤ 3 * r / 4 ∧ r / 2 ≤ posLog ‖g w‖) :
    IsTranscendental g := by
  have hT_low : ∀ᶠ r in atTop, (1 / 16 : ℝ) * r ≤ characteristic g ⊤ r := by
    filter_upwards [hlow, eventually_ge_atTop (1 : ℝ)] with r ⟨w, hwn, hpw⟩ hr1
    have hbd := posLog_norm_le_characteristic_of_differentiable hg w (by linarith : ‖w‖ < r)
    have hT0 : 0 ≤ characteristic g ⊤ r := characteristic_nonneg (by linarith)
    have hrat : (r + ‖w‖) / (r - ‖w‖) ≤ 8 :=
      (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith) :
        _ ≤ (2 * r) / (r / 4)).trans_eq (by field_simp [(by linarith : r ≠ 0)]; norm_num)
    linarith [mul_le_mul_of_nonneg_right hrat hT0]
  refine ⟨meromorphic_of_diff hg, ?_,
    squeeze_zero_norm' (a := fun r ↦ 16 * (Real.log r / r)) ?_
      (by simpa [Real.rpow_one] using
        ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).const_mul 16)⟩
  · filter_upwards [hT_low, eventually_gt_atTop (0 : ℝ)] with r hr hr0; linarith
  · filter_upwards [hT_low, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    have hT0 : 0 < characteristic g ⊤ r := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr1) hT0.le)]
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by positivity) hr).trans_eq
      (by field_simp [(by linarith : r ≠ 0)])

private lemma isSmallError_of_char_le {f g : ℂ → ℂ} {S : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hle : ∀ᶠ r in atTop, characteristic g ⊤ r ≤ C * characteristic f ⊤ r)
    (hgS : IsSmallError g S) : IsSmallError f S := by
  rw [isSmallError_def] at hgS ⊢; obtain ⟨E, hE, hbd⟩ := hgS
  refine ⟨E, hE, fun ε hε ↦ ?_⟩
  filter_upwards [hbd (ε / C) (div_pos hε hC), hle] with r hr hle_r hrE
  exact (hr hrE).trans <| ((mul_le_mul_of_nonneg_left hle_r (div_pos hε hC).le).trans_eq
    (by field_simp [hC.ne']))

end SharedHelpers

/-! ### Discrepancy Counterexamples, Repaired Proof, and Non-Vacuity Witness -/

section Lemma210

private lemma ratW_analyticAt {a b c d : ℂ} {n m : ℕ} {h : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hq : b * h z ^ (2 * m) + c * h z ^ m + d ≠ 0) :
    AnalyticAt ℂ (fun w ↦ ratW a b c d n m (h w)) z :=
  ((((analyticAt_const (v := a)).fun_mul (hh.fun_pow n)).fun_neg).fun_div
    ((((analyticAt_const (v := b)).fun_mul (hh.fun_pow (2 * m))).fun_add
      ((analyticAt_const (v := c)).fun_mul (hh.fun_pow m))).fun_add analyticAt_const) hq).congr
    (Eventually.of_forall fun w ↦ by simp [ratW_def])

private lemma isPolyParamsCorrected_1_49_24_3_8_1 : IsPolyParamsCorrected 1 49 24 3 8 1 := by
  rw [isPolyParamsCorrected_def]
  refine ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun ω hω ↦ ?_⟩
  rw [isOmegaRoot_def] at hω; rw [gammaValCorrected_def, show ω = -2 / 7 by linear_combination hω]
  norm_num

/-- Pole-order discrepancy witness: for `(a, b, c, d, n, m) = (1, 49, 24, 3, 8, 1)` and
`f(z) = z⁻¹` (`k = 0`), `W(f)` has a pole of multiplicity `n - 2m = 6`, strictly between
`0` and `8`. -/
theorem lemma_2_10_pole_order_discrepancy :
    let f : ℂ → ℂ := fun z ↦ z⁻¹
    let F : ℂ → ℂ := fun z ↦ ratW 1 49 24 3 8 1 (f z)
    IsPolyParamsCorrected 1 49 24 3 8 1 ∧
      poleMultiplicity f 0 = 1 ∧ poleMultiplicity F 0 = 6 ∧
      0 < poleMultiplicity F 0 ∧ poleMultiplicity F 0 < 8 := by
  intro f F
  have hid_mero : Meromorphic (fun z : ℂ ↦ z) := fun _ ↦ analyticAt_id.meromorphicAt
  have hf_pole : poleMultiplicity f 0 = 1 := by
    rw [show f = (fun z : ℂ ↦ z)⁻¹ from rfl, poleMultiplicity_inv_eq_zeroMultiplicity,
      zeroMultiplicity_def, divisor_apply hid_mero.meromorphicOn (mem_univ 0),
      show meromorphicOrderAt (fun z : ℂ ↦ z) 0 = (1 : ℤ) from meromorphicOrderAt_id]; simp
  let g : ℂ → ℂ := fun z ↦ -(49 + 24 * z + 3 * z ^ 2)⁻¹
  have hg_an : AnalyticAt ℂ g 0 :=
    (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_const.mul (analyticAt_id.pow 2))).inv (by norm_num)).neg
  have hF_mero : Meromorphic F := by
    let P : ℂ[X] := -C 1 * X ^ 8; let Q : ℂ[X] := C 49 * X ^ 2 + C 24 * X ^ 1 + C 3
    rw [show F = fun z ↦ P.eval (f z) / Q.eval (f z) from
      funext fun z ↦ by simp [F, ratW_def, P, Q]]
    exact meromorphic_polynomial_div_comp P Q hid_mero.inv
  have hF_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = (z - 0) ^ (-6 : ℤ) • g z :=
    eventually_nhdsWithin_of_forall fun z (hz0 : z ≠ 0) ↦ by
      have hd : 49 * z⁻¹ ^ 2 + 24 * z⁻¹ + 3 = (49 + 24 * z + 3 * z ^ 2) / z ^ 2 := by
        field_simp [hz0]
      simp only [F, f, ratW_def, g, sub_zero, zpow_neg, smul_eq_mul, one_mul, mul_one,
        pow_one, hd]
      by_cases hden : 49 + 24 * z + 3 * z ^ 2 = 0
      · simp [hden]
      · have hnz := div_ne_zero hden (pow_ne_zero 2 hz0); field_simp [hz0, hden, hnz]
  have hF_pole : poleMultiplicity F 0 = 6 := by
    rw [poleMultiplicity_def, divisor_apply hF_mero.meromorphicOn (mem_univ 0),
      (meromorphicOrderAt_eq_int_iff (hF_mero 0)).mpr ⟨g, hg_an, by simp [g], hF_eq⟩]; simp
  exact ⟨isPolyParamsCorrected_1_49_24_3_8_1, hf_pole, hF_pole, by omega, by omega⟩

/-- Counterexample showing poles of `F` need not be zeros of `fnV F G`: with
`(a, b, c, d, n, m) = (1, 49, 24, 3, 8, 1)` and `δ` a root of `49 δ² + 24 δ + 3 = 0`,
`f(z) = δ + z` and `L(z) = 2 + z` give a simple pole of `F` at `0` where `fnV F G 0 ≠ 0`,
`zeroMultiplicity (fnV F G) 0 = 0`, and `fnV F G` does not vanish codiscretely. -/
theorem lemma_2_10_delta_pole_not_zero_of_V :
    let δ : ℂ := (-12 + (Real.sqrt 3 : ℂ) * Complex.I) / 49
    let f : ℂ → ℂ := fun z ↦ δ + z
    let L : ℂ → ℂ := fun z ↦ 2 + z
    let F : ℂ → ℂ := fun z ↦ ratW 1 49 24 3 8 1 (f z)
    let G : ℂ → ℂ := fun z ↦ ratW 1 49 24 3 8 1 (L z)
    IsPolyParamsCorrected 1 49 24 3 8 1 ∧ 49 * δ ^ 2 + 24 * δ + 3 = 0 ∧
      Meromorphic F ∧ Meromorphic G ∧ poleMultiplicity F 0 = 1 ∧ poleMultiplicity G 0 = 0 ∧
      fnV F G 0 ≠ 0 ∧ zeroMultiplicity (fnV F G) 0 = 0 ∧ ¬ (fnV F G =ᶠ[codiscrete ℂ] 0) := by
  intro δ f L F G
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hδ_eq : 49 * δ ^ 2 + 24 * δ + 3 = 0 := by
    rw [show 49 * δ ^ 2 + 24 * δ + 3 = (3 + (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2) / 49 by
      dsimp [δ]; ring, hsq, Complex.I_sq]; norm_num
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by rw [h0] at hδ_eq; norm_num at hδ_eq
  have hder_eq : 98 * δ + 24 = 2 * (Real.sqrt 3 : ℂ) * Complex.I := by dsimp [δ]; ring
  have hder_ne : 98 * δ + 24 ≠ 0 := hder_eq ▸ mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')) Complex.I_ne_zero
  have hdenF : ∀ z : ℂ, 49 * (δ + z) ^ 2 + 24 * (δ + z) + 3 = z * (98 * δ + 24 + 49 * z) :=
    fun z ↦ by linear_combination hδ_eq
  have h_ms : ∀ c₀ : ℂ, Meromorphic (fun z ↦ ratW 1 49 24 3 8 1 (c₀ + z)) := fun c₀ ↦ by
    let P : ℂ[X] := -C 1 * X ^ 8; let Q : ℂ[X] := C 49 * X ^ 2 + C 24 * X ^ 1 + C 3
    rw [show (fun z ↦ ratW 1 49 24 3 8 1 (c₀ + z)) = fun z ↦ P.eval (c₀ + z) / Q.eval (c₀ + z)
      from funext fun z ↦ by simp [ratW_def, P, Q]]
    exact meromorphic_polynomial_div_comp P Q
      (meromorphic_of_diff ((differentiable_const c₀).add differentiable_id))
  have hF_mero : Meromorphic F := h_ms δ
  have hG_mero : Meromorphic G := h_ms 2
  let gF : ℂ → ℂ := fun z ↦ -(δ + z) ^ 8 / (98 * δ + 24 + 49 * z)
  have hgF_an : AnalyticAt ℂ gF 0 :=
    (((analyticAt_const.fun_add analyticAt_id).fun_pow 8).neg).div
      (analyticAt_const.fun_add (analyticAt_const.mul analyticAt_id)) (by simpa using hder_ne)
  have hF_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = (z - 0) ^ (-1 : ℤ) • gF z :=
    eventually_nhdsWithin_of_forall fun z (hz0 : z ≠ 0) ↦ by
      simp only [F, f, ratW_def, gF, sub_zero, zpow_neg, zpow_one, one_mul, mul_one, pow_one,
        smul_eq_mul, hdenF z]
      by_cases hdz : 98 * δ + 24 + 49 * z = 0 <;> [simp [hdz]; field_simp [hz0, hdz]]
  have hF_pole : poleMultiplicity F 0 = 1 := by
    have hF_ord := (meromorphicOrderAt_eq_int_iff (hF_mero 0)).mpr
      ⟨gF, hgF_an, by simpa [gF] using div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 8 hδ_ne)) hder_ne,
        hF_eq⟩
    rw [poleMultiplicity_def, divisor_apply hF_mero.meromorphicOn (mem_univ 0), hF_ord]; simp
  have hG_an : AnalyticAt ℂ G 0 :=
    ratW_analyticAt (analyticAt_const.fun_add analyticAt_id) (by simp [L]; norm_num)
  have hG0 : G 0 = -256 / 247 := by simp [G, L, ratW_def]; norm_num
  have hdG0_has : HasDerivAt G (-196608 / 247 ^ 2) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ 2 + z) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add 2
    rw [show G = fun z ↦ -(1 * (2 + z) ^ 8) / (49 * (2 + z) ^ 2 + 24 * (2 + z) + 3) from
      funext fun z ↦ by simp [G, L, ratW_def]]
    convert (((h1.fun_pow 8).const_mul (1 : ℂ)).fun_neg).fun_div
      ((((h1.fun_pow 2).const_mul 49).fun_add (h1.const_mul 24)).add_const 3)
      (by norm_num) using 1; norm_num
  have hV0_ne : fnV F G 0 ≠ 0 := by
    rw [fnV_def, show F 0 = 0 by simp [F, f, ratW_def, hδ_eq], hG0, hdG0_has.deriv]; norm_num
  let h₁ : ℂ → ℂ := fun z ↦ 1 + z * (98 * δ + 24 + 49 * z) / (δ + z) ^ 8
  let ψ : ℂ → ℂ := fun z ↦ deriv h₁ z / h₁ z - deriv G z / (G z * (G z - 1))
  have hh₁_an : AnalyticAt ℂ h₁ 0 := analyticAt_const.fun_add ((analyticAt_id.fun_mul
    (analyticAt_const.fun_add (analyticAt_const.mul analyticAt_id))).div
    ((analyticAt_const.fun_add analyticAt_id).fun_pow 8) (by simpa using pow_ne_zero 8 hδ_ne))
  have hh₁0 : h₁ 0 = 1 := by simp [h₁]
  have hψ_an : AnalyticAt ℂ ψ 0 := (hh₁_an.deriv.div hh₁_an (by simp [hh₁0])).sub
    (hG_an.deriv.div (hG_an.mul (hG_an.sub analyticAt_const)) (by rw [hG0]; norm_num))
  have hd_h1 : deriv h₁ 0 = (98 * δ + 24) / δ ^ 8 := by
    have hu := (hasDerivAt_id (0 : ℂ)).fun_mul
      ((hasDerivAt_id (0 : ℂ)).const_mul 49 |>.const_add (98 * δ + 24))
    have hqd := ((hu.fun_div (((hasDerivAt_id (0 : ℂ)).const_add δ).fun_pow 8)
      (by simpa using pow_ne_zero 8 hδ_ne)).const_add (1 : ℂ)).deriv
    simp only [id, add_zero, mul_zero, zero_mul, sub_zero, mul_one, one_mul] at hqd
    rw [show h₁ = fun x ↦ 1 + x * (98 * δ + 24 + 49 * x) / (δ + x) ^ 8 from rfl, hqd]
    field_simp [hδ_ne]
  have hψ0_ne : ψ 0 ≠ 0 := by
    have hδ_sq : ‖δ‖ ^ 2 = 3 / 49 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        show δ.re = -12 / 49 by simp [δ, Complex.add_re],
        show δ.im = Real.sqrt 3 / 49 by simp [δ, Complex.add_im]]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hδ8_le : ‖δ ^ 8‖ ≤ 1 / 256 := by
      rw [norm_pow, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hδ_sq]; norm_num
    have hder_ge : 2 ≤ ‖98 * δ + 24‖ := by
      rw [hder_eq, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
      linarith [Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 3), Real.sqrt_one]
    have hbig : (512 : ℝ) ≤ ‖(98 * δ + 24) / δ ^ 8‖ := by
      rw [norm_div]
      exact (le_div_iff₀ (norm_pos_iff.mpr (pow_ne_zero 8 hδ_ne))).mpr (by nlinarith)
    intro h0
    have hψ_val : ψ 0 = (98 * δ + 24) / δ ^ 8 + 768 / 503 := by
      simp only [ψ, hd_h1, hh₁0, div_one, hG0, hdG0_has.deriv]; norm_num
    rw [hψ_val, add_eq_zero_iff_eq_neg] at h0
    have hnorm_eq : ‖(98 * δ + 24) / δ ^ 8‖ = 768 / 503 := by rw [h0, norm_neg]; norm_num
    linarith
  have hV_eq_ψ : fnV F G =ᶠ[𝓝[≠] 0] ψ := by
    have h_open : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ δ + z ≠ 0 ∧ 98 * δ + 24 + 49 * z ≠ 0 ∧
        h₁ z ≠ 0 := by
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds <| (continuousAt_const.fun_add continuousAt_id).eventually_ne
          (by simpa using hδ_ne),
        nhdsWithin_le_nhds <| (continuousAt_const.fun_add
          (continuousAt_const.mul continuousAt_id)).eventually_ne (by simpa using hder_ne),
        nhdsWithin_le_nhds <| hh₁_an.continuousAt.eventually_ne (by simp [hh₁0] : h₁ 0 ≠ 0)]
        with z h2 h3 h4 h5
      exact ⟨h2, h3, h4, h5⟩
    filter_upwards [h_open] with z ⟨hz, hdz, hqz, hh1z⟩
    have hloc : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ δ + w ≠ 0 ∧ 98 * δ + 24 + 49 * w ≠ 0 :=
      (continuousAt_id.eventually_ne hz).and <|
        ((continuousAt_const.fun_add continuousAt_id).eventually_ne (by simpa using hdz)).and
        ((continuousAt_const.fun_add (continuousAt_const.mul continuousAt_id)).eventually_ne
          (by simpa using hqz))
    have hF_an_z : AnalyticAt ℂ F z := ratW_analyticAt (analyticAt_const.fun_add analyticAt_id)
      (by simp only [f, mul_one, pow_one, hdenF z]; exact mul_ne_zero hz hqz)
    have hF_eq_u : (fun w ↦ 1 - (F w)⁻¹) =ᶠ[𝓝 z] h₁ := hloc.mono fun w ⟨hw0, hdw, hqw⟩ ↦ by
      simp only [F, f, ratW_def, h₁, one_mul, mul_one, pow_one, hdenF w]
      field_simp [hw0, hdw, hqw]; ring
    have hFz : F z ≠ 0 := by
      simp only [F, f, ratW_def, one_mul, mul_one, pow_one, hdenF z]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 8 hdz)) (mul_ne_zero hz hqz)
    have hFz1 : F z - 1 ≠ 0 := fun h0 ↦ hh1z <| by
      have hs := Filter.Eventually.self_of_nhds hF_eq_u
      dsimp only at hs; rw [sub_eq_zero.mp h0, inv_one, sub_self] at hs; exact hs.symm
    have hd_u : deriv (fun w ↦ 1 - (F w)⁻¹) z = deriv F z / F z ^ 2 := by
      simpa [neg_div, sub_neg_eq_add] using
        ((hasDerivAt_const z (1 : ℂ)).fun_sub (hF_an_z.differentiableAt.hasDerivAt.inv hFz)).deriv
    rw [fnV_def]; dsimp only [ψ]
    rw [← Filter.Eventually.self_of_nhds hF_eq_u, ← hF_eq_u.deriv_eq, hd_u]
    field_simp [hFz, hFz1]
  have hV_mero : Meromorphic (fnV F G) := meromorphic_fnV hF_mero hG_mero
  have hV_zm0 : zeroMultiplicity (fnV F G) 0 = 0 := by
    rw [zeroMultiplicity_def, divisor_apply hV_mero.meromorphicOn (mem_univ 0),
      (meromorphicOrderAt_congr hV_eq_ψ).trans (ord_eq_zero_of_an hψ_an hψ0_ne)]; simp
  have hV_ne0 : ¬ (fnV F G =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ hψ0_ne <| tendsto_nhds_unique
    (hψ_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr'
      (hV_eq_ψ.symm.trans (h0.filter_mono (nhdsNE_le_codiscrete 0))).symm)
  exact ⟨isPolyParamsCorrected_1_49_24_3_8_1, hδ_eq, hF_mero, hG_mero, hF_pole,
    poleMultiplicity_eq_zero_of_analyticAt hG_an, hV0_ne, hV_zm0, hV_ne0⟩

private lemma ratW_polys_coprime {a b c d : ℂ} {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * m < n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    let P : ℂ[X] := -C a * X ^ n
    let Q : ℂ[X] := C b * X ^ (2 * m) + C c * X ^ m + C d
    P ≠ 0 ∧ Q ≠ 0 ∧ P.natDegree = n ∧ Q.natDegree = 2 * m ∧ IsCoprime P Q := by
  intro P Q
  have hP_deg : P.natDegree = n := by
    rw [show P = C (-a) * X ^ n by simp [P], natDegree_C_mul_X_pow n (-a) (neg_ne_zero.mpr ha)]
  have hQ_lead : (C b * X ^ (2 * m) : ℂ[X]).natDegree = 2 * m :=
    natDegree_C_mul_X_pow (2 * m) b hb
  have hQ_deg : Q.natDegree = 2 * m := by
    rw [show Q = C b * X ^ (2 * m) + (C c * X ^ m + C d) by simp [Q, add_assoc],
      natDegree_add_eq_left_of_natDegree_lt (by
        rw [hQ_lead]; exact (natDegree_add_le _ _).trans_lt (max_lt
          ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))
          (by simpa using (by omega : 0 < 2 * m)))), hQ_lead]
  let Q₁ : ℂ[X] := C b * X ^ (2 * m - 1) + C c * X ^ (m - 1)
  have hXQ1 : Q = X * Q₁ + C d := by
    have h1 : X * (C b * X ^ (2 * m - 1)) = C b * X ^ (2 * m) := by
      rw [show X * (C b * X ^ (2 * m - 1)) = C b * (X ^ (2 * m - 1) * X) by ring, ← pow_succ,
        Nat.sub_add_cancel (by omega)]
    have h2 : X * (C c * X ^ (m - 1)) = C c * X ^ m := by
      rw [show X * (C c * X ^ (m - 1)) = C c * (X ^ (m - 1) * X) by ring, ← pow_succ,
        Nat.sub_add_cancel hm]
    rw [mul_add, h1, h2]
  have hcopX : IsCoprime X Q := ⟨-C d⁻¹ * Q₁, C d⁻¹, by
    rw [hXQ1, show (-C d⁻¹ * Q₁) * X + C d⁻¹ * (X * Q₁ + C d) = C (d⁻¹ * d) by
      rw [map_mul]; ring, inv_mul_cancel₀ hd, map_one]⟩
  exact ⟨fun h0 ↦ by rw [h0, natDegree_zero] at hP_deg; omega,
    fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega, hP_deg, hQ_deg, IsCoprime.mul_left
      ⟨-C a⁻¹, 0, by rw [zero_mul, add_zero, neg_mul_neg, ← map_mul, inv_mul_cancel₀ ha, map_one]⟩
      hcopX.pow_left⟩

private lemma ratW_comp_isTranscendental {f F : ℂ → ℂ} {a b c d : ℂ} {n m : ℕ}
    (hf : IsTranscendental f) (hm : 1 ≤ m) (hn : 2 * m < n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (hF : F = fun z ↦ ratW a b c d n m (f z)) : IsTranscendental F ∧
      ∀ᶠ r in atTop, characteristic F ⊤ r ≤ (n + 1 : ℝ) * characteristic f ⊤ r := by
  let P : ℂ[X] := -C a * X ^ n; let Q : ℂ[X] := C b * X ^ (2 * m) + C c * X ^ m + C d
  obtain ⟨hP_ne, hQ_ne, hP_deg, hQ_deg, hcop⟩ := ratW_polys_coprime (c := c) hm hn ha hb hd
  have hPQ : F = fun z ↦ P.eval (f z) / Q.eval (f z) := funext fun z ↦ by simp [hF, ratW_def, P, Q]
  have hO := isBigO_characteristic_polynomial_div_comp_sub_of_coprime hP_ne hQ_ne hcop
    hf.meromorphic hf.not_eventuallyEq_codiscrete_const
  rw [← hPQ] at hO; obtain ⟨K, hK⟩ := hO.bound
  have h_bounds : ∀ᶠ r in atTop, 0 < characteristic F ⊤ r ∧
      characteristic f ⊤ r ≤ characteristic F ⊤ r ∧
      characteristic F ⊤ r ≤ (n + 1 : ℝ) * characteristic f ⊤ r := by
    filter_upwards [hK, hf.tendsto_characteristic_top_atTop.eventually_gt_atTop (max K 0)]
      with r hr hT
    rw [hP_deg, hQ_deg, max_eq_left (by exact_mod_cast (by omega : 2 * m ≤ n) :
      ((2 * m : ℕ) : ℝ) ≤ n), Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hr
    obtain ⟨h1, h2⟩ := abs_le.mp hr
    have := (le_max_right K 0).trans_lt hT; have := (le_max_left K 0).trans_lt hT
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    exact ⟨by nlinarith, by nlinarith, by linarith⟩
  refine ⟨⟨hPQ ▸ meromorphic_polynomial_div_comp P Q hf.meromorphic, h_bounds.mono fun _ h ↦ h.1,
    squeeze_zero_norm' (a := fun r ↦ Real.log r / characteristic f ⊤ r) ?_ hf.2.2⟩,
    h_bounds.mono fun _ h ↦ h.2.2⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h_bounds, hf.2.1] with r hr1 ⟨hTF, hle, _⟩ hTf
  rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr1) hTF.le)]
  exact div_le_div_of_nonneg_left (Real.log_nonneg hr1) hTf hle

private lemma ratW_comp_at_pole {f F : ℂ → ℂ} {a b c d : ℂ} {n m : ℕ}
    (hf : IsTranscendental f) (hF_tr : IsTranscendental F) (hm : 1 ≤ m) (hn : 2 * m < n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hF : F = fun z ↦ ratW a b c d n m (f z))
    {z : ℂ} (hp : 0 < poleMultiplicity f z) :
    poleMultiplicity F z = (n - 2 * m) * poleMultiplicity f z ∧
      meromorphicOrderAt (logDeriv (fun w ↦ 1 - (F w)⁻¹)) z =
        (((n - 2 * m) * poleMultiplicity f z : ℕ) : ℤ) - 1 := by
  let p := poleMultiplicity f z
  have hfinv_ord := ord_inv_pos_of_pole hf.meromorphic hf.not_eventuallyEq_codiscrete_const hp
  have hfinv_tend := tendsto_zero_of_meromorphicOrderAt_pos (by rw [hfinv_ord]; exact_mod_cast hp)
  let g : ℂ → ℂ := fun w ↦ -(a⁻¹ * (b + c * (f w)⁻¹ ^ m + d * (f w)⁻¹ ^ (2 * m)))
  have hg_mero : MeromorphicAt g z :=
    ((((Meromorphic.const b z).add ((Meromorphic.const c z).mul
      ((hf.meromorphic.inv z).pow m))).add
      ((Meromorphic.const d z).mul ((hf.meromorphic.inv z).pow (2 * m)))).const_smul a⁻¹).neg
  have hg_ord0 : meromorphicOrderAt g z = 0 := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero
    hg_mero).mp ⟨-(a⁻¹ * b), neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) hb), by
      have h0 : -(a⁻¹ * (b + c * (0 : ℂ) ^ m + d * (0 : ℂ) ^ (2 * m))) = -(a⁻¹ * b) := by
        simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : 2 * m ≠ 0)]
      exact h0 ▸ (((tendsto_const_nhds.add (tendsto_const_nhds.mul (hfinv_tend.pow m))).add
        (tendsto_const_nhds.mul (hfinv_tend.pow (2 * m)))).const_mul a⁻¹).neg⟩
  let P : ℂ[X] := -C a * X ^ n; let Q : ℂ[X] := C b * X ^ (2 * m) + C c * X ^ m + C d
  obtain ⟨hP_ne, hQ_ne, _, _, _⟩ := ratW_polys_coprime (c := c) hm hn ha hb hd
  have hinv_eq : F⁻¹ =ᶠ[codiscrete ℂ] f⁻¹ ^ (n - 2 * m) * g := by
    filter_upwards [codiscrete_ne_const hf.meromorphic hf.not_eventuallyEq_codiscrete_const 0,
      codiscrete_polynomial_comp_ne_zero hP_ne hf.meromorphic hf.not_eventuallyEq_codiscrete_const,
      codiscrete_polynomial_comp_ne_zero hQ_ne hf.meromorphic hf.not_eventuallyEq_codiscrete_const]
      with w hw _ _
    have hpow1 : f w ^ (2 * m) = f w ^ m * f w ^ m := by rw [two_mul, pow_add]
    have hpow2 : f w ^ n = f w ^ (n - 2 * m) * (f w ^ m * f w ^ m) := by
      rw [← hpow1, ← pow_add, Nat.sub_add_cancel hn.le]
    simp only [Pi.inv_apply, Pi.mul_apply, Pi.pow_apply, hF, ratW_def, inv_div, g, inv_pow]
    rw [hpow2, hpow1]
    field_simp [hw, ha]
  have hFinv_ord : meromorphicOrderAt F⁻¹ z = (((n - 2 * m) * p : ℕ) : ℤ) := by
    rw [meromorphicOrderAt_congr (hinv_eq.filter_mono (nhdsNE_le_codiscrete z)),
      meromorphicOrderAt_mul ((hf.meromorphic.inv z).pow (n - 2 * m)) hg_mero, hg_ord0, add_zero,
      meromorphicOrderAt_pow (hf.meromorphic.inv z), hfinv_ord]; norm_cast
  have hF_pole : poleMultiplicity F z = (n - 2 * m) * p := by
    rw [poleMultiplicity_def, divisor_apply hF_tr.meromorphic.meromorphicOn (mem_univ z),
      show meromorphicOrderAt F z = -((((n - 2 * m) * p : ℕ) : ℤ)) from by
        rw [← inv_inv F, meromorphicOrderAt_inv, hFinv_ord]]
    simp only [WithTop.untop₀_neg, WithTop.untop₀_coe, neg_neg, Int.toNat_natCast]
  have h1F_mero : Meromorphic (fun w ↦ 1 - (F w)⁻¹) :=
    (Meromorphic.const 1).fun_sub hF_tr.meromorphic.inv
  have h1F_ord0 : meromorphicOrderAt (fun w ↦ 1 - (F w)⁻¹) z = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (h1F_mero z)).mp ⟨1, one_ne_zero, by
      have hFinv_pos : 0 < meromorphicOrderAt F⁻¹ z := by
        rw [hFinv_ord]
        exact WithTop.coe_lt_coe.mpr (Int.natCast_pos.mpr (Nat.mul_pos (by omega) hp))
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
        (tendsto_zero_of_meromorphicOrderAt_pos hFinv_pos)⟩
  have hder_eq : deriv (fun w ↦ 1 - (F w)⁻¹) =ᶠ[codiscrete ℂ] -deriv F⁻¹ := by
    refine eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr fun x ↦ ?_
    have han : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ F⁻¹ w :=
      hF_tr.meromorphic.inv.meromorphicOn.analyticAt_mem_codiscreteWithin
    filter_upwards [han.filter_mono (nhdsNE_le_codiscrete x)] with w hw
    simpa [Pi.inv_apply, Pi.neg_apply] using
      ((hasDerivAt_const w (1 : ℂ)).fun_sub hw.differentiableAt.hasDerivAt).deriv
  refine ⟨hF_pole, ?_⟩
  rw [show logDeriv (fun w ↦ 1 - (F w)⁻¹) =
      deriv (fun w ↦ 1 - (F w)⁻¹) / (fun w ↦ 1 - (F w)⁻¹) from funext (logDeriv_apply _),
    meromorphicOrderAt_div (h1F_mero.deriv z) (h1F_mero z), h1F_ord0, sub_zero,
    meromorphicOrderAt_congr (hder_eq.filter_mono (nhdsNE_le_codiscrete z)),
    ← meromorphicOrderAt_neg]
  exact meromorphicOrderAt_deriv_eq_sub_one (n := (((n - 2 * m) * p : ℕ) : ℤ))
    (by simp [p]; omega) hFinv_ord

private lemma ratW_comp_zero_pos_imp {f F : ℂ → ℂ} {a b c d : ℂ} {n m : ℕ}
    (hf : IsTranscendental f) (hF_tr : IsTranscendental F) (hm : 1 ≤ m) (hn : 2 * m < n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hF : F = fun z ↦ ratW a b c d n m (f z))
    {z : ℂ} (hFz : 0 < zeroMultiplicity F z) : 0 < zeroMultiplicity f z := by
  by_contra! hfz0; have hfz : zeroMultiplicity f z = 0 := Nat.eq_zero_of_le_zero hfz0
  by_cases hfp : 0 < poleMultiplicity f z
  · have hF_pole := (ratW_comp_at_pole hf hF_tr hm hn ha hb hd hF hfp).1
    have hzm0 := valueMultiplicity_eq_zero_of_ne_of_pos hF_tr.meromorphic
      (WithTop.top_ne_coe (a := (0 : ℂ))) (by
        rw [valueMultiplicity_top_eq_poleMultiplicity, hF_pole]; exact Nat.mul_pos (by omega) hfp)
    rw [valueMultiplicity_coe_eq_zeroMultiplicity] at hzm0
    simp only [sub_zero] at hzm0; change zeroMultiplicity F z = 0 at hzm0; omega
  · have hf_ord0 : meromorphicOrderAt f z = 0 := by
      rw [zeroMultiplicity_def, divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)] at hfz
      rw [poleMultiplicity_def, divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)] at hfp
      lift meromorphicOrderAt f z to ℤ using (hf.meromorphicOrderAt_ne_top z) with o ho
      simp only [WithTop.untop₀_coe] at hfz hfp; exact congrArg _ (by omega)
    obtain ⟨w₀, hw₀, hft⟩ :=
      (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hf.meromorphic z)).mpr hf_ord0
    have hF_ord_pos := ord_pos_of_zm_pos hF_tr.meromorphic hFz
    let q₀ : ℂ := b * w₀ ^ (2 * m) + c * w₀ ^ m + d
    have hnum : Tendsto (fun w ↦ -(a * f w ^ n)) (𝓝[≠] z) (𝓝 (-(a * w₀ ^ n))) :=
      (tendsto_const_nhds.mul (hft.pow n)).neg
    have hden : Tendsto (fun w ↦ b * f w ^ (2 * m) + c * f w ^ m + d) (𝓝[≠] z) (𝓝 q₀) :=
      ((tendsto_const_nhds.mul (hft.pow (2 * m))).add
        (tendsto_const_nhds.mul (hft.pow m))).add tendsto_const_nhds
    by_cases hq : q₀ = 0
    · have hFinv_t : Tendsto F⁻¹ (𝓝[≠] z) (𝓝 0) := by
        have ht := hden.div hnum (neg_ne_zero.mpr (mul_ne_zero ha (pow_ne_zero n hw₀)))
        rw [hq, zero_div] at ht; exact ht.congr (fun w ↦ by simp [hF, ratW_def, inv_div])
      have hFp := pole_pos_of_ord_inv_pos hF_tr.meromorphic (hF_tr.meromorphicOrderAt_ne_top z)
        ((tendsto_zero_iff_meromorphicOrderAt_pos (hF_tr.meromorphic.inv z)).mp hFinv_t)
      have := valueMultiplicity_eq_zero_of_ne_of_pos hF_tr.meromorphic
        (WithTop.top_ne_coe (a := (0 : ℂ))) (by rwa [valueMultiplicity_top_eq_poleMultiplicity])
      rw [valueMultiplicity_coe_eq_zeroMultiplicity] at this
      simp only [sub_zero] at this; change zeroMultiplicity F z = 0 at this; omega
    · have hF_ord0 : meromorphicOrderAt F z = 0 :=
        (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hF_tr.meromorphic z)).mp
          ⟨-(a * w₀ ^ n) / q₀, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha (pow_ne_zero n hw₀)))
            hq, (hnum.div hden hq).congr (fun w ↦ by simp [hF, ratW_def])⟩
      rw [hF_ord0] at hF_ord_pos; exact absurd hF_ord_pos (lt_irrefl _)

private lemma order_one_sub_inv_of_one_point {F : ℂ → ℂ} (hF : IsTranscendental F) {z : ℂ}
    (h1 : 0 < valueMultiplicity F 1 z) :
    meromorphicOrderAt (fun w ↦ 1 - (F w)⁻¹) z = (valueMultiplicity F 1 z : ℤ) := by
  have hF0 :=
    valueMultiplicity_eq_zero_of_ne_of_pos hF.meromorphic (b := (0 : WithTop ℂ)) (by simp) h1
  have hFp := valueMultiplicity_eq_zero_of_ne_of_pos hF.meromorphic (b := ⊤) (by simp) h1
  rw [← WithTop.coe_zero, valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def] at hF0
  simp only [sub_zero, divisor_apply hF.meromorphic.meromorphicOn (mem_univ z)] at hF0
  rw [valueMultiplicity_top_eq_poleMultiplicity, poleMultiplicity_def,
    divisor_apply hF.meromorphic.meromorphicOn (mem_univ z)] at hFp
  have hF_ord0 : meromorphicOrderAt F z = (0 : ℤ) := by
    lift meromorphicOrderAt F z to ℤ using (hF.meromorphicOrderAt_ne_top z) with o ho
    simp only [WithTop.untop₀_coe] at hF0 hFp; exact congrArg _ (by omega)
  have hF1_ord : meromorphicOrderAt (fun w ↦ F w - 1) z = (valueMultiplicity F 1 z : ℤ) := by
    have hne := ord_sub_ne_top hF.meromorphic hF.not_eventuallyEq_codiscrete_const 1 z
    have hvm := valueMultiplicity_coe_eq_zeroMultiplicity F 1 z
    rw [WithTop.coe_one, zeroMultiplicity_def,
      divisor_apply (hF.meromorphic.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z)]
      at hvm
    lift meromorphicOrderAt (fun w ↦ F w - 1) z to ℤ using hne with o ho
    simp only [WithTop.untop₀_coe] at hvm; rw [show o = (valueMultiplicity F 1 z : ℤ) by omega]
  have hu_eq : (fun w ↦ 1 - (F w)⁻¹) =ᶠ[codiscrete ℂ] fun w ↦ (F w - 1) / F w := by
    filter_upwards [codiscrete_ne_const hF.meromorphic
      hF.not_eventuallyEq_codiscrete_const 0] with w hw; field_simp [hw]
  rw [meromorphicOrderAt_congr (hu_eq.filter_mono (nhdsNE_le_codiscrete z)),
    show (fun w ↦ (F w - 1) / F w) = (fun w ↦ F w - 1) / F from rfl,
    meromorphicOrderAt_div ((hF.meromorphic.fun_sub (Meromorphic.const 1)) z) (hF.meromorphic z),
    hF1_ord, hF_ord0]; simp

private lemma poleMultiplicity_logDeriv_one_sub_inv_le {f F : ℂ → ℂ} {a b c d : ℂ} {n m : ℕ}
    (hf : IsTranscendental f) (hF_tr : IsTranscendental F) (hm : 1 ≤ m) (hn : 2 * m < n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hF : F = fun z ↦ ratW a b c d n m (f z))
    {z : ℂ} (h1 : valueMultiplicity F 1 z = 0) :
    poleMultiplicity (logDeriv (fun w ↦ 1 - (F w)⁻¹)) z ≤
      if 0 < zeroMultiplicity f z then 1 else 0 := by
  let u : ℂ → ℂ := fun w ↦ 1 - (F w)⁻¹
  have hu_mero : Meromorphic u := (Meromorphic.const 1).fun_sub hF_tr.meromorphic.inv
  by_cases hFz_pos : 0 < zeroMultiplicity F z
  · have hfz_pos := ratW_comp_zero_pos_imp hf hF_tr hm hn ha hb hd hF hFz_pos
    have hF_pos := ord_pos_of_zm_pos hF_tr.meromorphic hFz_pos
    lift meromorphicOrderAt F z to ℤ using (hF_tr.meromorphicOrderAt_ne_top z) with o ho
    have ho_pos : 0 < o := WithTop.coe_lt_coe.mp hF_pos
    have hFinv_ord : meromorphicOrderAt (fun w ↦ -(F w)⁻¹) z = ((-o : ℤ) : WithTop ℤ) := by
      change meromorphicOrderAt (-F⁻¹) z = _
      rw [← meromorphicOrderAt_neg, meromorphicOrderAt_inv, ← ho]; rfl
    have hu_ord : meromorphicOrderAt u z = ((-o : ℤ) : WithTop ℤ) := by
      have heq : u = (fun w ↦ -(F w)⁻¹) + fun _ ↦ (1 : ℂ) := by ext w; simp [u, sub_eq_neg_add]
      have hlt : meromorphicOrderAt (fun w ↦ -(F w)⁻¹) z <
          meromorphicOrderAt (fun _ : ℂ ↦ (1 : ℂ)) z := by
        rw [hFinv_ord, meromorphicOrderAt_const, ite_eq_right (one_ne_zero : (1 : ℂ) ≠ 0)]
        exact WithTop.coe_lt_coe.mpr (by omega)
      rw [heq, meromorphicOrderAt_add_eq_left_of_lt (Meromorphic.const 1 z) hlt, hFinv_ord]
    have hp1 : poleMultiplicity (logDeriv u) z = 1 := by
      rw [poleMultiplicity_def, divisor_apply hu_mero.logDeriv.meromorphicOn (mem_univ z),
        meromorphicOrderAt_logDeriv_eq_neg_one
          (by rw [hu_ord]; exact WithTop.coe_ne_zero.mpr (by omega))
          (by rw [hu_ord]; exact WithTop.coe_ne_top)]; simp
    rw [hp1, ite_eq_left_iff.mpr (fun h ↦ absurd hfz_pos h)]
  · have hu_ord0 : meromorphicOrderAt u z = 0 := by
      have hFz0 : zeroMultiplicity F z = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hFz_pos)
      rw [zeroMultiplicity_def, divisor_apply hF_tr.meromorphic.meromorphicOn (mem_univ z)] at hFz0
      lift meromorphicOrderAt F z to ℤ using (hF_tr.meromorphicOrderAt_ne_top z) with o ho
      simp only [WithTop.untop₀_coe] at hFz0
      rcases lt_or_eq_of_le (by omega : o ≤ 0) with ho_neg | ho_zero
      · have hFinv_pos : 0 < meromorphicOrderAt F⁻¹ z := by
          rw [meromorphicOrderAt_inv, ← ho]
          change (0 : WithTop ℤ) < ((-o : ℤ) : WithTop ℤ); exact WithTop.coe_lt_coe.mpr (by omega)
        exact (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hu_mero z)).mp ⟨1, one_ne_zero, by
          simpa [u] using (tendsto_const_nhds (x := (1 : ℂ))).sub
            (tendsto_zero_of_meromorphicOrderAt_pos hFinv_pos)⟩
      · have hord0 : meromorphicOrderAt F z = 0 := by rw [← ho, ho_zero]; rfl
        obtain ⟨w₀, hw₀, hFt⟩ :=
          (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hF_tr.meromorphic z)).mpr hord0
        have hw1 : w₀ ≠ 1 := fun h0 ↦ by
          have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos
            ((hF_tr.meromorphic.fun_sub (Meromorphic.const 1)) z)).mp
            (by simpa [h0] using hFt.sub (tendsto_const_nhds (x := (1 : ℂ))))
          have hne := ord_sub_ne_top hF_tr.meromorphic hF_tr.not_eventuallyEq_codiscrete_const 1 z
          rw [← WithTop.coe_one, valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def,
            divisor_apply (hF_tr.meromorphic.fun_sub (Meromorphic.const 1)).meromorphicOn
              (mem_univ z)] at h1
          lift meromorphicOrderAt (fun w ↦ F w - 1) z to ℤ using hne with o1 ho1
          have : 0 < o1 := WithTop.coe_lt_coe.mp hpos
          simp only [WithTop.untop₀_coe] at h1; omega
        exact (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hu_mero z)).mp
          ⟨1 - w₀⁻¹, sub_ne_zero.mpr fun heq ↦ hw1 (inv_injective (by simpa using heq.symm)),
            tendsto_const_nhds.sub (hFt.inv₀ hw₀)⟩
    rw [pole_zero_of_ord_nn hu_mero.logDeriv
      (meromorphicOrderAt_logDeriv_nonneg (hu_mero z) hu_ord0)]
    exact Nat.zero_le _

/-- Repaired uniqueness inequality for `fnV F G`: for transcendental `f, L` sharing `(\infty, k)`
and `F = W(f), G = W(L)` sharing `(1, 2)` with `fnV F G ≢ 0`, poles of `f, L` of order `≥ k + 1`
become poles of `F, G` of order `≥ (n - 2m)(k + 1)` and zeros of `fnV F G` of order
`≥ (n - 2m)(k + 1) - 1`, yielding the corresponding counting-function bound. -/
theorem lemma_2_10_repaired
    {f L F G : ℂ → ℂ} {a b c d : ℂ} {n m k : ℕ}
    (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hm : 1 ≤ m) (hn : 2 * m < n) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hF : F = fun z ↦ ratW a b c d n m (f z))
    (hG : G = fun z ↦ ratW a b c d n m (L z))
    (hFG1 : SharesValue F G 1 2)
    (hfLk : SharesValue f L ⊤ (k : WithTop ℕ))
    (hV : ¬ (fnV F G =ᶠ[codiscrete ℂ] 0)) :
    (∀ z : ℂ, k + 1 ≤ poleMultiplicity f z →
      k + 1 ≤ poleMultiplicity L z ∧
      (n - 2 * m) * (k + 1) ≤ poleMultiplicity F z ∧
      (n - 2 * m) * (k + 1) ≤ poleMultiplicity G z ∧
      (2 ≤ (n - 2 * m) * (k + 1) →
        (n - 2 * m) * (k + 1) - 1 ≤ zeroMultiplicity (fnV F G) z)) ∧
    reducedCountingFnPred f ⊤ (k + 1 ≤ ·) = reducedCountingFnPred L ⊤ (k + 1 ≤ ·) ∧
    ∃ R₁ R₂ : ℝ → ℝ, IsSmallError f R₁ ∧ IsSmallError L R₂ ∧
      ∀ᶠ r in atTop,
        ((((n - 2 * m) * (k + 1) : ℕ) : ℝ) - 1) * reducedCountingFnPred f ⊤ (k + 1 ≤ ·) r ≤
          reducedCountingFn f 0 r + reducedCountingFn L 0 r +
            diffMultCountingFn F G 1 r + R₁ r + R₂ r := by
  obtain ⟨hF_tr, hF_char⟩ := ratW_comp_isTranscendental hf hm hn ha hb hd hF
  obtain ⟨hG_tr, hG_char⟩ := ratW_comp_isTranscendental hL hm hn ha hb hd hG
  have hV_mero : Meromorphic (fnV F G) := meromorphic_fnV hF_tr.meromorphic hG_tr.meromorphic
  have h_share_iff : ∀ z : ℂ, k + 1 ≤ poleMultiplicity f z ↔ k + 1 ≤ poleMultiplicity L z :=
    fun z ↦ by
      have h := (sharesValue_iff f L ⊤ (k : WithTop ℕ)).mp hfLk z
      simp only [truncatedMult_coe, valueMultiplicity_top_eq_poleMultiplicity] at h; omega
  obtain ⟨hV_eq_diff, hV_eq_div⟩ := fnV_logDeriv_eq hF_tr.meromorphic hG_tr.meromorphic
    hF_tr.not_eventuallyEq_codiscrete_const hG_tr.not_eventuallyEq_codiscrete_const
  have hpart1 : ∀ z : ℂ, k + 1 ≤ poleMultiplicity f z →
      k + 1 ≤ poleMultiplicity L z ∧ (n - 2 * m) * (k + 1) ≤ poleMultiplicity F z ∧
      (n - 2 * m) * (k + 1) ≤ poleMultiplicity G z ∧
      (2 ≤ (n - 2 * m) * (k + 1) → (n - 2 * m) * (k + 1) - 1 ≤ zeroMultiplicity (fnV F G) z) := by
    intro z hfz; have hLz := (h_share_iff z).mp hfz
    obtain ⟨hFp, hF_ld⟩ := ratW_comp_at_pole hf hF_tr hm hn ha hb hd hF (z := z) (by omega)
    obtain ⟨hGp, hG_ld⟩ := ratW_comp_at_pole hL hG_tr hm hn ha hb hd hG (z := z) (by omega)
    refine ⟨hLz, hFp ▸ Nat.mul_le_mul_left _ hfz, hGp ▸ Nat.mul_le_mul_left _ hLz, fun _ ↦ ?_⟩
    have hV_ord_ge : ((((n - 2 * m) * (k + 1) : ℕ) : ℤ) - 1 : WithTop ℤ) ≤
        meromorphicOrderAt (fnV F G) z := by
      rw [meromorphicOrderAt_congr (hV_eq_diff.filter_mono (nhdsNE_le_codiscrete z)),
        sub_eq_add_neg]
      refine (le_min ?_ ?_).trans (meromorphicOrderAt_add
        (((Meromorphic.const 1).fun_sub (fun w ↦ (hF_tr.meromorphic w).inv)).logDeriv z)
        (((Meromorphic.const 1).fun_sub (fun w ↦ (hG_tr.meromorphic w).inv)).logDeriv z).neg)
      · change (((((n - 2 * m) * (k + 1) : ℕ) : ℤ) - 1 : ℤ) : WithTop ℤ) ≤
          meromorphicOrderAt (logDeriv fun w ↦ 1 - (F w)⁻¹) z
        rw [hF_ld]
        exact WithTop.coe_le_coe.mpr (by have := Nat.mul_le_mul_left (n - 2 * m) hfz; omega)
      · rw [← meromorphicOrderAt_neg]
        change (((((n - 2 * m) * (k + 1) : ℕ) : ℤ) - 1 : ℤ) : WithTop ℤ) ≤
          meromorphicOrderAt (logDeriv fun w ↦ 1 - (G w)⁻¹) z
        rw [hG_ld]
        exact WithTop.coe_le_coe.mpr (by have := Nat.mul_le_mul_left (n - 2 * m) hLz; omega)
    have hV_ne_top : meromorphicOrderAt (fnV F G) z ≠ ⊤ := fun htop ↦
      hV <| (hV_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
    rw [zeroMultiplicity_def, divisor_apply hV_mero.meromorphicOn (mem_univ z)]
    lift meromorphicOrderAt (fnV F G) z to ℤ using hV_ne_top with ov hov
    simp only [WithTop.untop₀_coe]; have := WithTop.coe_le_coe.mp hV_ord_ge; omega
  have hpart2_eq :
      reducedCountingFnPred f ⊤ (k + 1 ≤ ·) = reducedCountingFnPred L ⊤ (k + 1 ≤ ·) := by
    rw [reducedCountingFnPred_def, reducedCountingFnPred_def]; congr 1; ext z
    simp only [reducedFilterDivisor_apply]
    have hp : ∀ h : ℂ → ℂ, 0 < targetDivisor h ⊤ z ∧ k + 1 ≤ (targetDivisor h ⊤ z).toNat ↔
        k + 1 ≤ poleMultiplicity h z := fun h ↦ by
      rw [← int_cast_valueMultiplicity, valueMultiplicity_top_eq_poleMultiplicity]; omega
    classical
    have hiff : (0 < targetDivisor f ⊤ z ∧ k + 1 ≤ (targetDivisor f ⊤ z).toNat) ↔
        (0 < targetDivisor L ⊤ z ∧ k + 1 ≤ (targetDivisor L ⊤ z).toNat) :=
      (hp f).trans ((h_share_iff z).trans (hp L).symm)
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  refine ⟨hpart1, hpart2_eq, ?_⟩
  have hFG1_0 : SharesValue F G 1 0 := hFG1.mono (by simp)
  have h_pole_V : (divisor (fnV F G) univ)⁻ ≤
      (targetDivisor f 0).truncate₁ + (targetDivisor L 0).truncate₁ + diffMultDivisor F G 1 := by
    intro z
    have hV_pole : (divisor (fnV F G) univ)⁻ z = (poleMultiplicity (fnV F G) z : ℤ) := by
      rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega
    have htr0 : ∀ h : ℂ → ℂ, (targetDivisor h 0).truncate₁ z =
        if 0 < zeroMultiplicity h z then 1 else 0 := fun h ↦ by
      rw [targetDivisor_zero, Function.locallyFinsuppWithin.truncate₁,
        Function.locallyFinsuppWithin.truncate_apply, Function.locallyFinsuppWithin.posPart_apply,
        posPart_def, zeroMultiplicity_def]; split_ifs <;> omega
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hV_pole, htr0,
      diffMultDivisor_apply]
    by_cases h1 : 0 < valueMultiplicity F 1 z
    · have h1G : 0 < valueMultiplicity G 1 z := ((sharesValue_zero_iff F G 1).mp hFG1_0 z).mp h1
      let u : ℂ → ℂ := fun w ↦ 1 - (F w)⁻¹; let v : ℂ → ℂ := fun w ↦ 1 - (G w)⁻¹
      have hu_m : Meromorphic u := (Meromorphic.const 1).fun_sub hF_tr.meromorphic.inv
      have hv_m : Meromorphic v := (Meromorphic.const 1).fun_sub hG_tr.meromorphic.inv
      change fnV F G =ᶠ[codiscrete ℂ] logDeriv (u / v) at hV_eq_div
      have huv_ord : meromorphicOrderAt (u / v) z =
          ((valueMultiplicity F 1 z : ℤ) - (valueMultiplicity G 1 z : ℤ) : ℤ) := by
        rw [meromorphicOrderAt_div (hu_m z) (hv_m z),
          order_one_sub_inv_of_one_point hF_tr h1, order_one_sub_inv_of_one_point hG_tr h1G]; rfl
      by_cases heq : valueMultiplicity F 1 z = valueMultiplicity G 1 z
      · rw [pole_zero_of_ord_nn hV_mero (by
          rw [meromorphicOrderAt_congr (hV_eq_div.filter_mono (nhdsNE_le_codiscrete z))]
          exact meromorphicOrderAt_logDeriv_nonneg ((hu_m z).div (hv_m z))
            (by rw [huv_ord, heq, sub_self]; rfl))]
        split_ifs <;> omega
      · have hp1 : poleMultiplicity (fnV F G) z = 1 := by
          rw [poleMultiplicity_def, divisor_apply hV_mero.meromorphicOn (mem_univ z),
            meromorphicOrderAt_congr (hV_eq_div.filter_mono (nhdsNE_le_codiscrete z)),
            meromorphicOrderAt_logDeriv_eq_neg_one
              (by rw [huv_ord]; exact WithTop.coe_ne_zero.mpr (by omega))
              (by rw [huv_ord]; exact WithTop.coe_ne_top)]; simp
        rw [hp1]
        have hdm :
            (if 0 < valueMultiplicity F 1 z ∧ valueMultiplicity F 1 z ≠ valueMultiplicity G 1 z
            then (1 : ℤ) else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, heq⟩ h
        rw [hdm]; split_ifs <;> omega
    · have hF1z : valueMultiplicity F 1 z = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h1)
      have htermF := poleMultiplicity_logDeriv_one_sub_inv_le hf hF_tr hm hn ha hb hd hF hF1z
      have htermG := poleMultiplicity_logDeriv_one_sub_inv_le hL hG_tr hm hn ha hb hd hG
        (Nat.eq_zero_of_le_zero (not_lt.mp fun h ↦
          h1 (((sharesValue_zero_iff F G 1).mp hFG1_0 z).mpr h)))
      have hV_add : poleMultiplicity (fnV F G) z ≤
          poleMultiplicity (logDeriv fun w ↦ 1 - (F w)⁻¹) z +
            poleMultiplicity (logDeriv fun w ↦ 1 - (G w)⁻¹) z := by
        rw [pole_congr hV_eq_diff z]
        exact poleMultiplicity_sub_le
          ((Meromorphic.const 1).fun_sub (fun w ↦ (hF_tr.meromorphic w).inv)).logDeriv
          ((Meromorphic.const 1).fun_sub (fun w ↦ (hG_tr.meromorphic w).inv)).logDeriv z
      split_ifs at htermF htermG ⊢ <;> omega
  let M : ℕ := (n - 2 * m) * (k + 1) - 1
  have hM_cast : (M : ℝ) = (((n - 2 * m) * (k + 1) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.mul_pos (by omega) (Nat.succ_pos k)), Nat.cast_one]
  have h_zero_V : M • reducedFilterDivisor (k + 1 ≤ ·) (targetDivisor f ⊤) ≤
      (divisor (fnV F G) univ)⁺ := fun z ↦ by
    simp only [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
      reducedFilterDivisor_apply, posPart_def]
    classical
    split_ifs with hz
    · have hzm : M ≤ zeroMultiplicity (fnV F G) z := by
        by_cases h2 : 2 ≤ (n - 2 * m) * (k + 1)
        · exact (hpart1 z (by
            rw [← valueMultiplicity_top_eq_poleMultiplicity, valueMultiplicity_def]
            exact hz.2)).2.2.2 h2
        · rw [show M = 0 by dsimp [M]; omega]; exact Nat.zero_le _
      rw [zeroMultiplicity_def] at hzm
      change (M : ℤ) * 1 ≤ max (divisor (fnV F G) univ z) 0
      omega
    · exact le_max_right _ _
  let C₀ := max |Real.log ‖fnV F G 0‖| |Real.log ‖meromorphicTrailingCoeffAt (fnV F G) 0‖|
  let R₁ : ℝ → ℝ := fun r ↦
    proximity (logDeriv (fun w ↦ F w - 1)) ⊤ r + proximity (logDeriv F) ⊤ r + 3 * Real.log 2 + C₀
  let R₂ : ℝ → ℝ := fun r ↦
    proximity (logDeriv (fun w ↦ G w - 1)) ⊤ r + proximity (logDeriv G) ⊤ r
  have hsub_le : ∀ {H : ℂ → ℂ}, IsTranscendental H →
      ∀ᶠ r in atTop, characteristic (fun w ↦ H w - 1) ⊤ r ≤ 2 * characteristic H ⊤ r := fun hH ↦ by
    filter_upwards [hH.tendsto_characteristic_top_atTop.eventually_ge_atTop
      (posLog ‖(1 : ℂ)‖ + Real.log 2)] with r hr
    linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le hH.meromorphic
      (a₀ := (1 : ℂ)) (r := r))).1]
  have hld_small : ∀ {H : ℂ → ℂ}, IsTranscendental H →
      IsSmallError H (fun r ↦ proximity (logDeriv H) ⊤ r) := fun {H} hH ↦ by
    rw [show (fun r ↦ proximity (logDeriv H) ⊤ r) = fun r ↦ proximity (fun w ↦ deriv H w / H w) ⊤ r
      from funext fun r ↦ by simp only [show logDeriv H = fun w ↦ deriv H w / H w from
        funext (logDeriv_apply H)]]
    exact PaperLib.ValueDistribution.proximity_deriv_div_isSmallError hH
  refine ⟨R₁, R₂, ((isSmallError_of_char_le (by positivity : (0 : ℝ) < n + 1) hF_char
      ((isSmallError_of_char_le (by norm_num) (hsub_le hF_tr)
        (hld_small (isTranscendental_sub_const hF_tr 1))).add (hld_small hF_tr))).add
      (IsSmallError.of_const hf (3 * Real.log 2))).add (IsSmallError.of_const hf C₀),
    isSmallError_of_char_le (by positivity : (0 : ℝ) < n + 1) hG_char
      ((isSmallError_of_char_le (by norm_num) (hsub_le hG_tr)
        (hld_small (isTranscendental_sub_const hG_tr 1))).add (hld_small hG_tr)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : r ≠ 0 := by linarith
  have h_lhs : ((((n - 2 * m) * (k + 1) : ℕ) : ℝ) - 1) *
      reducedCountingFnPred f ⊤ (k + 1 ≤ ·) r ≤ logCounting (fnV F G) 0 r := by
    rw [← hM_cast, reducedCountingFnPred_def, ← countingFn_def (fnV F G) 0,
      countingFn_eq_targetDivisor, targetDivisor_zero, ← nsmul_eq_mul, ← Pi.smul_apply, ← map_nsmul]
    exact Function.locallyFinsuppWithin.logCounting_le h_zero_V hr
  have h_fmt : logCounting (fnV F G) 0 r ≤
      proximity (fnV F G) ⊤ r + logCounting (fnV F G) ⊤ r + C₀ := by
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hV_mero (R := r))).1
    have hinv_eq : characteristic (fnV F G)⁻¹ ⊤ r =
        proximity (fnV F G) 0 r + logCounting (fnV F G) 0 r := by
      rw [characteristic, Pi.add_apply, proximity_inv, logCounting_inv]
    have hch : characteristic (fnV F G) ⊤ r =
        proximity (fnV F G) ⊤ r + logCounting (fnV F G) ⊤ r := rfl
    have hpn : (0 : ℝ) ≤ proximity (fnV F G) 0 r :=
      proximity_nonneg (f := fnV F G) (a := 0) r
    change -C₀ ≤ characteristic (fnV F G) ⊤ r - characteristic (fnV F G)⁻¹ ⊤ r at hfmt
    linarith
  have h_pole_cnt : logCounting (fnV F G) ⊤ r ≤
      reducedCountingFn f 0 r + reducedCountingFn L 0 r + diffMultCountingFn F G 1 r := by
    rw [← countingFn_def, countingFn_eq_targetDivisor, targetDivisor_top,
      reducedCountingFn_eq_truncate, reducedCountingFn_eq_truncate, diffMultCountingFn_def]
    simpa only [map_add, Pi.add_apply]
      using Function.locallyFinsuppWithin.logCounting_le h_pole_V hr
  have h_prox : proximity (fnV F G) ⊤ r ≤
      proximity (logDeriv (fun w ↦ F w - 1)) ⊤ r + proximity (logDeriv F) ⊤ r +
        proximity (logDeriv (fun w ↦ G w - 1)) ⊤ r + proximity (logDeriv G) ⊤ r +
        3 * Real.log 2 := by
    have hmF1 := (hF_tr.meromorphic.fun_sub (Meromorphic.const 1)).logDeriv
    have hmG1 := (hG_tr.meromorphic.fun_sub (Meromorphic.const 1)).logDeriv
    have hder_sub : ∀ {H : ℂ → ℂ}, Meromorphic H →
        deriv (fun w ↦ H w - 1) =ᶠ[codiscrete ℂ] deriv H := fun {H} hH ↦
      (show ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ H w from
        hH.meromorphicOn.analyticAt_mem_codiscreteWithin).mono fun w hw ↦
        ((hw.differentiableAt.hasDerivAt).sub_const (1 : ℂ)).deriv
    have hV_sum : fnV F G =ᶠ[codiscrete ℂ]
        (logDeriv (fun w ↦ F w - 1) - logDeriv F) -
          (logDeriv (fun w ↦ G w - 1) - logDeriv G) := by
      filter_upwards [hder_sub hF_tr.meromorphic, hder_sub hG_tr.meromorphic,
        codiscrete_ne_const hF_tr.meromorphic hF_tr.not_eventuallyEq_codiscrete_const 0,
        codiscrete_ne_const hF_tr.meromorphic hF_tr.not_eventuallyEq_codiscrete_const 1,
        codiscrete_ne_const hG_tr.meromorphic hG_tr.not_eventuallyEq_codiscrete_const 0,
        codiscrete_ne_const hG_tr.meromorphic hG_tr.not_eventuallyEq_codiscrete_const 1]
        with w hdF hdG hF0 hF1 hG0 hG1
      simp only [fnV_def, Pi.sub_apply, logDeriv_apply, hdF, hdG]
      field_simp [hF0, sub_ne_zero.mpr hF1, hG0, sub_ne_zero.mpr hG1]; ring
    have hsub_top : ∀ {u v : ℂ → ℂ}, Meromorphic u → Meromorphic v →
        proximity (u - v) ⊤ r ≤ proximity u ⊤ r + proximity v ⊤ r + Real.log 2 :=
      fun {u v} hu hv ↦ by
        have h := proximity_add_top_le hu hv.neg r
        change proximity (u + -v) ⊤ r ≤ proximity u ⊤ r + proximity (-v) ⊤ r + Real.log 2 at h
        have hneg : proximity (-v) ⊤ r = proximity v ⊤ r := by simp [proximity_top]
        rw [sub_eq_add_neg]; linarith
    rw [proximity_congr_codiscrete hV_sum hr0]
    linarith [hsub_top (hmF1.sub hF_tr.meromorphic.logDeriv) (hmG1.sub hG_tr.meromorphic.logDeriv),
      hsub_top hmF1 hF_tr.meromorphic.logDeriv, hsub_top hmG1 hG_tr.meromorphic.logDeriv]
  linarith

private lemma real_sqrt_ten_bounds : (3 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < 4 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

private lemma isTranscendental_exp_exp_comp (a : ℝ) (ha : a = 1 ∨ a = -1) :
    let s : ℂ := ((Real.sqrt 10 : ℝ) : ℂ)
    IsTranscendental (fun z ↦ -1 + s * Complex.exp ((a : ℂ) * Complex.exp z)) := by
  intro s; let g : ℂ → ℂ := fun z ↦ -1 + s * Complex.exp ((a : ℂ) * Complex.exp z)
  refine isTranscendental_of_point_lower ((differentiable_const (-1)).add ((differentiable_const
    s).mul (((differentiable_const (a : ℂ)).mul Complex.differentiable_exp).cexp))) ?_
  filter_upwards [eventually_ge_atTop (4 * (Real.pi + 1))] with r hr
  let θ : ℝ := if a = 1 then 0 else Real.pi
  let w : ℂ := (r / 2 : ℝ) + (θ : ℂ) * Complex.I
  have hθ : |θ| ≤ Real.pi := by rcases ha with rfl | rfl <;> [simp [θ, Real.pi_pos.le];
    simp [θ, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), abs_of_pos Real.pi_pos]]
  have hw_norm : ‖w‖ ≤ 3 * r / 4 := calc
    ‖w‖ ≤ ‖((r / 2 : ℝ) : ℂ)‖ + ‖(θ : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = r / 2 + |θ| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [Real.pi_pos]), norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 3 * r / 4 := by linarith [Real.pi_pos]
  have hexp_w : (a : ℂ) * Complex.exp w = ((Real.exp (r / 2) : ℝ) : ℂ) := by
    rw [show w = ((r / 2 : ℝ) : ℂ) + (θ : ℂ) * Complex.I from rfl, Complex.exp_add,
      ← Complex.ofReal_exp]
    rcases ha with rfl | rfl
    · simp [θ]
    · simp [θ, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), Complex.exp_pi_mul_I]
  have hgw : g w = (((-1 + Real.sqrt 10 * Real.exp (Real.exp (r / 2)) : ℝ) : ℂ)) := by
    simp only [g, s, hexp_w, ← Complex.ofReal_exp]; push_cast; rfl
  have hexp1 : 1 ≤ Real.exp (Real.exp (r / 2)) := Real.one_le_exp (Real.exp_pos _).le
  refine ⟨w, hw_norm, calc r / 2 ≤ Real.exp (r / 2) := by linarith [Real.add_one_le_exp (r / 2)]
    _ = posLog (Real.exp (Real.exp (r / 2))) := by
      rw [Real.posLog_eq_log (by rw [abs_of_pos (Real.exp_pos _)]; exact hexp1), Real.log_exp]
    _ ≤ posLog ‖g w‖ := Real.posLog_le_posLog (by linarith [Real.exp_pos (r / 2)]) (by
      rw [hgw, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith [real_sqrt_ten_bounds.1, hexp1])]
      nlinarith [real_sqrt_ten_bounds.1])⟩

/-- Non-vacuity witness for the repaired hypotheses:
`(m, n, a, b, c, d, k) = (1, 5, 1/3, 10/3, 5, 2, 0)` with
`f(z) = -1 + √10 exp(exp z)` and `L(z) = -1 + √10 exp(-exp z)`. -/
theorem lemma_2_10_repaired_nonvacuous :
    let s : ℂ := ((Real.sqrt 10 : ℝ) : ℂ)
    let f : ℂ → ℂ := fun z ↦ -1 + s * Complex.exp (Complex.exp z)
    let L : ℂ → ℂ := fun z ↦ -1 + s * Complex.exp (-Complex.exp z)
    let F : ℂ → ℂ := fun z ↦ ratW (1 / 3) (10 / 3) 5 2 5 1 (f z)
    let G : ℂ → ℂ := fun z ↦ ratW (1 / 3) (10 / 3) 5 2 5 1 (L z)
    IsTranscendental f ∧ IsTranscendental L ∧
      (1 : ℕ) ≤ 1 ∧ 2 * (1 : ℕ) < 5 ∧ (1 / 3 : ℂ) ≠ 0 ∧ (10 / 3 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 0 ∧
      SharesValue F G 1 2 ∧ SharesValue f L ⊤ (0 : WithTop ℕ) ∧
      ¬ (fnV F G =ᶠ[codiscrete ℂ] 0) := by
  intro s f L F G
  have hf_tr := by simpa [f, s] using isTranscendental_exp_exp_comp 1 (Or.inl rfl)
  have hL_tr := by simpa [L, s] using isTranscendental_exp_exp_comp (-1) (Or.inr rfl)
  have hf_diff : Differentiable ℂ f := (differentiable_const (-1)).add
    ((differentiable_const s).mul Complex.differentiable_exp.cexp)
  have hL_diff : Differentiable ℂ L := (differentiable_const (-1)).add
    ((differentiable_const s).mul Complex.differentiable_exp.neg.cexp)
  let u : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp z)
  let S : ℂ → ℂ := fun z ↦ 2 * u z ^ 2 - s * u z + 2
  let Q₁ : ℂ → ℂ := fun w ↦ (10 / 3 : ℂ) * w ^ 2 + 5 * w + 2
  have hs2 : s ^ 2 = 10 := by
    dsimp only [s]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  have hs3 : s ^ 3 = 10 * s := by rw [pow_succ, hs2]
  have hs4 : s ^ 4 = 100 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; norm_num
  have hs5 : s ^ 5 = 100 * s := by rw [pow_succ, hs4]
  have hP_fac : ∀ w : ℂ, (1 / 3 : ℂ) * w ^ 5 + (10 / 3 : ℂ) * w ^ 2 + 5 * w + 2 =
      ((w + 1) ^ 3 * (w ^ 2 - 3 * w + 6)) / 3 := fun w ↦ by ring
  have hF_fac : ∀ z : ℂ, (polyP (1 / 3) (10 / 3) 5 2 5 1).eval (f z) =
      (50 * s / 3) * u z ^ 3 * S z := fun z ↦ by
    simp only [polyP_eval, mul_one, pow_one, hP_fac, f, u, S]
    ring_nf; simp only [hs5, hs4, hs3, hs2]; ring
  have hG_fac : ∀ z : ℂ, (polyP (1 / 3) (10 / 3) 5 2 5 1).eval (L z) =
      (50 * s / 3) * (u z)⁻¹ ^ 5 * S z := fun z ↦ by
    simp only [polyP_eval, mul_one, pow_one, hP_fac]
    have hu0 : u z ≠ 0 := Complex.exp_ne_zero _
    rw [show L z = -1 + s * (u z)⁻¹ by simp [L, u, Complex.exp_neg]]
    dsimp [S]; field_simp [hu0]; ring_nf; simp only [hs5, hs4, hs3, hs2]; ring
  have hF_tr := (ratW_comp_isTranscendental (a := 1 / 3) (b := 10 / 3) (c := 5) (d := 2) (n := 5)
    (m := 1) hf_tr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl).1
  have hG_tr := (ratW_comp_isTranscendental (a := 1 / 3) (b := 10 / 3) (c := 5) (d := 2) (n := 5)
    (m := 1) hL_tr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl).1
  have hu_an : ∀ z : ℂ, AnalyticAt ℂ u z := analyticAt_of_diff Complex.differentiable_exp.cexp
  have hS_an : ∀ z : ℂ, AnalyticAt ℂ S z := fun z ↦
    ((analyticAt_const.mul ((hu_an z).fun_pow 2)).sub (analyticAt_const.mul (hu_an z))).add
      analyticAt_const
  have hS_m : Meromorphic S := fun w ↦ (hS_an w).meromorphicAt
  have hPQ_disj : ∀ w : ℂ, (polyP (1 / 3) (10 / 3) 5 2 5 1).eval w = 0 → Q₁ w ≠ 0 :=
    fun w hPw hQw ↦ by
      have hw5 : (1 / 3 : ℂ) * w ^ 5 = (polyP (1 / 3) (10 / 3) 5 2 5 1).eval w - Q₁ w := by
        simp only [polyP_eval, Q₁, mul_one, pow_one]; ring
      rw [hPw, hQw, sub_zero] at hw5
      have hw0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hw5).resolve_left (by norm_num))
      rw [hw0] at hQw; norm_num [Q₁] at hQw
  have hvm_eq : ∀ z : ℂ, valueMultiplicity F 1 z = valueMultiplicity G 1 z := fun z ↦ by
    have h_case : ∀ {h H pref : ℂ → ℂ}, Differentiable ℂ h → IsTranscendental H →
        AnalyticAt ℂ pref z → pref z ≠ 0 → (∀ w, H w = ratW (1 / 3) (10 / 3) 5 2 5 1 (h w)) →
        (∀ w, (polyP (1 / 3) (10 / 3) 5 2 5 1).eval (h w) = pref w * S w) →
        valueMultiplicity H 1 z = zeroMultiplicity S z := by
      intro h H pref hh_diff hH_tr hpref_an hpref0 hH_eq hfac
      have hh_an := analyticAt_of_diff hh_diff z
      have hQ1h_an : AnalyticAt ℂ (fun w ↦ Q₁ (h w)) z :=
        ((analyticAt_const.mul (hh_an.fun_pow 2)).add (analyticAt_const.mul hh_an)).add
          analyticAt_const
      by_cases hQ1z : Q₁ (h z) = 0
      · have hSz : S z ≠ 0 := fun h0 ↦ hPQ_disj (h z) (by rw [hfac z, h0, mul_zero]) hQ1z
        have hhz : h z ≠ 0 := fun h0 ↦ by rw [h0] at hQ1z; norm_num [Q₁] at hQ1z
        have hHinv_t : Tendsto H⁻¹ (𝓝[≠] z) (𝓝 0) := by
          have ht : Tendsto (fun w ↦ -(Q₁ (h w)) / ((1 / 3 : ℂ) * h w ^ 5)) (𝓝[≠] z)
              (𝓝 (-(Q₁ (h z)) / ((1 / 3 : ℂ) * h z ^ 5))) :=
            (hQ1h_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).neg.div
              (tendsto_const_nhds.mul
                ((hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).pow 5))
              (mul_ne_zero (by norm_num) (pow_ne_zero 5 hhz))
          rw [hQ1z, neg_zero, zero_div] at ht
          exact ht.congr fun w ↦ by simp [hH_eq w, ratW_def, Q₁, inv_div]; ring
        have hHp := pole_pos_of_ord_inv_pos hH_tr.meromorphic (hH_tr.meromorphicOrderAt_ne_top z)
          ((tendsto_zero_iff_meromorphicOrderAt_pos (hH_tr.meromorphic.inv z)).mp hHinv_t)
        rw [← WithTop.coe_one, valueMultiplicity_eq_zero_of_ne_of_pos hH_tr.meromorphic
            WithTop.top_ne_coe (by rwa [valueMultiplicity_top_eq_poleMultiplicity]),
          zeroMultiplicity_def, divisor_apply hS_m.meromorphicOn (mem_univ z),
          ord_eq_zero_of_an (hS_an z) hSz]; simp
      · let q : ℂ → ℂ := fun w ↦ -pref w / Q₁ (h w)
        have hq_an : AnalyticAt ℂ q z := hpref_an.fun_neg.fun_div hQ1h_an hQ1z
        have hsub_eq : (fun w ↦ H w - 1) =ᶠ[𝓝 z] fun w ↦ q w * S w :=
          (hQ1h_an.continuousAt.eventually_ne hQ1z).mono fun w hw ↦ by
            have hw' : (10 / 3 : ℂ) * h w ^ (2 * 1) + 5 * h w ^ 1 + 2 ≠ 0 := by
              simpa only [Q₁, mul_one, pow_one] using hw
            dsimp only; rw [hH_eq w, ratW_sub_one_eq _ _ _ _ _ _ hw', hfac w]
            simp only [q, Q₁, mul_one, pow_one]; ring
        have hord : meromorphicOrderAt (fun w ↦ H w - 1) z = meromorphicOrderAt S z := by
          rw [meromorphicOrderAt_congr (hsub_eq.filter_mono nhdsWithin_le_nhds),
            show (fun w ↦ q w * S w) = q * S from rfl,
            meromorphicOrderAt_mul hq_an.meromorphicAt (hS_an z).meromorphicAt,
            ord_eq_zero_of_an hq_an (div_ne_zero (neg_ne_zero.mpr hpref0) hQ1z), zero_add]
        rw [← WithTop.coe_one, valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def,
          zeroMultiplicity_def, divisor_apply (hH_tr.meromorphic.fun_sub
            (Meromorphic.const 1)).meromorphicOn (mem_univ z),
          divisor_apply hS_m.meromorphicOn (mem_univ z), hord]
    have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [real_sqrt_ten_bounds.1])
    exact (h_case hf_diff hF_tr ((analyticAt_const (v := 50 * s / 3)).mul ((hu_an z).fun_pow 3))
      (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hs_ne) (by norm_num))
        (pow_ne_zero 3 (Complex.exp_ne_zero _))) (fun _ ↦ rfl) hF_fac).trans
      (h_case hL_diff hG_tr ((analyticAt_const (v := 50 * s / 3)).mul
        (((hu_an z).inv (Complex.exp_ne_zero _)).fun_pow 5))
        (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hs_ne) (by norm_num))
          (pow_ne_zero 5 (inv_ne_zero (Complex.exp_ne_zero _)))) (fun _ ↦ rfl) hG_fac).symm
  have hV_ne0 : ¬ (fnV F G =ᶠ[codiscrete ℂ] 0) := by
    let z₀ : ℂ := ((Real.log (Real.log (Real.sqrt 10)) : ℝ) : ℂ)
    have hsq_gt1 : 1 < Real.sqrt 10 := by linarith [real_sqrt_ten_bounds.1]
    have hu_z0 : u z₀ = s := by
      dsimp only [u, z₀, s]
      rw [← Complex.ofReal_exp, Real.exp_log (Real.log_pos hsq_gt1), ← Complex.ofReal_exp,
        Real.exp_log (by linarith)]
    have hf_z0 : f z₀ = 9 := by
      rw [show f z₀ = -1 + s * u z₀ from rfl, hu_z0, show -1 + s * s = -1 + s ^ 2 by ring, hs2]
      norm_num
    have hL_z0 : L z₀ = 0 := by
      rw [show L z₀ = -1 + s * (u z₀)⁻¹ by simp [L, u, Complex.exp_neg], hu_z0,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith))]; ring
    have hF_an := ratW_analyticAt (a := 1 / 3) (b := 10 / 3) (c := 5) (d := 2) (n := 5) (m := 1)
      (analyticAt_of_diff hf_diff z₀) (by rw [hf_z0]; norm_num)
    have hFz0 : F z₀ = -19683 / 317 := by simp [F, hf_z0, ratW_def]; norm_num
    have h1F_an : AnalyticAt ℂ (fun w ↦ 1 - (F w)⁻¹) z₀ :=
      (analyticAt_const (v := (1 : ℂ))).sub (hF_an.inv (by change F z₀ ≠ 0; rw [hFz0]; norm_num))
    have hldF_nn : 0 ≤ meromorphicOrderAt (logDeriv (fun w ↦ 1 - (F w)⁻¹)) z₀ :=
      meromorphicOrderAt_logDeriv_nonneg h1F_an.meromorphicAt
        (ord_eq_zero_of_an h1F_an (by rw [hFz0]; norm_num))
    have hG_an := ratW_analyticAt (a := 1 / 3) (b := 10 / 3) (c := 5) (d := 2) (n := 5) (m := 1)
      (analyticAt_of_diff hL_diff z₀) (by rw [hL_z0]; norm_num)
    have hG_pos : 0 < meromorphicOrderAt G z₀ :=
      (tendsto_zero_iff_meromorphicOrderAt_pos hG_an.meromorphicAt).mp <| by
        rw [← show G z₀ = 0 by simp [G, hL_z0, ratW_def]]
        exact hG_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hG_m : Meromorphic G := hG_tr.meromorphic
    have hG_ne_top : meromorphicOrderAt G z₀ ≠ ⊤ := hG_tr.meromorphicOrderAt_ne_top z₀
    have hGinv_neg : meromorphicOrderAt G⁻¹ z₀ < 0 := by
      rw [meromorphicOrderAt_inv]
      lift meromorphicOrderAt G z₀ to ℤ using hG_ne_top with g hg
      have : 0 < g := WithTop.coe_lt_coe.mp hG_pos
      change (((-g : ℤ) : WithTop ℤ) < (0 : ℤ)); exact WithTop.coe_lt_coe.mpr (by omega)
    have h1G_ord : meromorphicOrderAt (fun w ↦ 1 - (G w)⁻¹) z₀ = meromorphicOrderAt G⁻¹ z₀ := by
      have heq : (fun w ↦ 1 - (G w)⁻¹) = -G⁻¹ + fun _ ↦ (1 : ℂ) := by ext w; simp [sub_eq_neg_add]
      have hlt : meromorphicOrderAt (-G⁻¹) z₀ < meromorphicOrderAt (fun _ : ℂ ↦ (1 : ℂ)) z₀ := by
        rw [← meromorphicOrderAt_neg, meromorphicOrderAt_const,
          ite_eq_right (one_ne_zero : (1 : ℂ) ≠ 0)]
        exact hGinv_neg
      rw [heq, meromorphicOrderAt_add_eq_left_of_lt (Meromorphic.const 1 z₀) hlt,
        ← meromorphicOrderAt_neg]
    have hldG_ord : meromorphicOrderAt (-logDeriv (fun w ↦ 1 - (G w)⁻¹)) z₀ = (-1 : ℤ) := by
      rw [← meromorphicOrderAt_neg]
      have hne_top : meromorphicOrderAt (fun w ↦ 1 - (G w)⁻¹) z₀ ≠ ⊤ := by
        rw [h1G_ord, meromorphicOrderAt_inv]; simpa [neg_eq_iff_eq_neg] using hG_ne_top
      exact meromorphicOrderAt_logDeriv_eq_neg_one
        (h1G_ord ▸ hGinv_neg.ne) hne_top
    have hF_m : Meromorphic F := hF_tr.meromorphic
    have hV_eq := (fnV_logDeriv_eq hF_m hG_m hF_tr.not_eventuallyEq_codiscrete_const
      hG_tr.not_eventuallyEq_codiscrete_const).1
    have hV_ord : meromorphicOrderAt (fnV F G) z₀ = (-1 : ℤ) := by
      have h_add := meromorphicOrderAt_add_eq_right_of_lt
        (((Meromorphic.const 1).fun_sub hF_m.inv).logDeriv z₀)
        (by rw [hldG_ord]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) hldF_nn)
      rw [hldG_ord] at h_add
      rw [meromorphicOrderAt_congr (hV_eq.filter_mono (nhdsNE_le_codiscrete z₀)), sub_eq_add_neg]
      exact h_add
    intro h0
    have htop := meromorphicOrderAt_congr (h0.filter_mono (nhdsNE_le_codiscrete z₀))
    rw [hV_ord] at htop
    exact WithTop.coe_ne_top (htop.trans (by simp))
  exact ⟨hf_tr, hL_tr, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    (sharesValue_iff F G 1 2).mpr fun z ↦ by rw [hvm_eq z],
    sharesValue_top_zero_of_diff hf_diff hL_diff, hV_ne0⟩

end Lemma210

/-! ### Entire Counterexample and Repaired Pole-Existence Proof -/

section Lemma212

private lemma isTranscendental_two_sub_two_exp_neg :
    IsTranscendental (fun z : ℂ ↦ 2 - 2 * Complex.exp (-z)) := by
  let G : ℂ → ℂ := fun z ↦ 2 - 2 * Complex.exp (-z)
  refine isTranscendental_of_point_lower ((differentiable_const 2).sub
    ((differentiable_const 2).mul (Complex.differentiable_exp.comp differentiable_neg))) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
  let w : ℂ := ((-r / 2 : ℝ) : ℂ)
  have hw_norm : ‖w‖ ≤ 3 * r / 4 := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_two,
      abs_of_pos (by linarith : 0 < r)]; linarith
  have hGw : G w = (((2 - 2 * Real.exp (r / 2) : ℝ) : ℂ)) := by
    simp only [G, w, show -((-r / 2 : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]; push_cast; rfl
  have hexp_ge : 2 < Real.exp (r / 2) :=
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] :
      (2 : ℝ) < Real.exp 1).trans_le (Real.exp_le_exp.mpr (by linarith))
  refine ⟨w, hw_norm, ?_⟩
  calc r / 2 = posLog (Real.exp (r / 2)) := by
        rw [Real.posLog_eq_log
          (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.one_le_exp (by positivity)),
          Real.log_exp]
    _ ≤ posLog ‖G w‖ := Real.posLog_le_posLog (by linarith [Real.exp_pos (r / 2)]) (by
        rw [hGw, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith)

/-- Counterexample without a pole hypothesis: `F(z) = exp z - 1` and `G(z) = 2 - 2 exp(-z)` are
transcendental entire functions sharing `(\infty, 0)` vacuously with `fnV F G \equiv 0`, yet
`F 1 ≠ G 1` and `F` is not codiscretely equal to `G`. -/
theorem lemma_2_12_disproof :
    let F : ℂ → ℂ := fun z ↦ Complex.exp z - 1
    let G : ℂ → ℂ := fun z ↦ 2 - 2 * Complex.exp (-z)
    IsTranscendental F ∧ IsTranscendental G ∧ SharesValue F G ⊤ 0 ∧
      (∀ z : ℂ, fnV F G z = 0) ∧ fnV F G =ᶠ[codiscrete ℂ] 0 ∧
      F 1 ≠ G 1 ∧ ¬ (F =ᶠ[codiscrete ℂ] G) := by
  intro F G
  have hF_diff : Differentiable ℂ F := Complex.differentiable_exp.sub (differentiable_const 1)
  have hG_diff : Differentiable ℂ G := (differentiable_const 2).sub
    ((differentiable_const 2).mul (Complex.differentiable_exp.comp differentiable_neg))
  have hV_all : ∀ z : ℂ, fnV F G z = 0 := fun z ↦ by
    have hdF : deriv F z = Complex.exp z := ((Complex.hasDerivAt_exp z).sub_const (1 : ℂ)).deriv
    have hdG : deriv G z = 2 * Complex.exp (-z) := by
      have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
      simpa [G] using ((hasDerivAt_const z (2 : ℂ)).fun_sub (h1.const_mul 2)).deriv
    rw [fnV_def, hdF, hdG]; dsimp only [F, G]; rw [Complex.exp_neg]
    have hexp := Complex.exp_ne_zero z
    by_cases h1 : Complex.exp z = 1
    · simp [h1]
    · by_cases h2 : Complex.exp z = 2
      · simp [h2]; norm_num
      · have hG0 : 2 - 2 * (Complex.exp z)⁻¹ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr h1 <| by
          rw [show Complex.exp z - 1 = Complex.exp z * (2 - 2 * (Complex.exp z)⁻¹) / 2 from by
            field_simp [hexp], h0, mul_zero, zero_div]
        have hG1 : 2 - 2 * (Complex.exp z)⁻¹ - 1 ≠ 0 := fun h0 ↦ sub_ne_zero.mpr h2 <| by
          rw [show Complex.exp z - 2 = Complex.exp z * (2 - 2 * (Complex.exp z)⁻¹ - 1) from by
            field_simp [hexp]; ring, h0, mul_zero]
        field_simp [hexp, hG0, hG1]; ring
  have hne1 : F 1 ≠ G 1 := fun heq ↦ by
    have hre := congrArg Complex.re heq
    have he1 : (Complex.exp (1 : ℂ)).re = Real.exp 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re]
    have he_1 : (Complex.exp (-1 : ℂ)).re = (Real.exp 1)⁻¹ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re,
        Real.exp_neg]
    simp only [F, G, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, he1, he_1] at hre
    have hgt2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hmul : (Real.exp 1 - 1) * (Real.exp 1 - 2) = 0 := by
      rw [show (Real.exp 1 - 1) * (Real.exp 1 - 2) =
        Real.exp 1 * ((Real.exp 1 - 1) - (2 - 2 * (Real.exp 1)⁻¹)) from by
        field_simp [(Real.exp_pos 1).ne'], hre, sub_self, mul_zero]
    nlinarith
  exact ⟨isTranscendental_sub_const isTranscendental_exp 1, isTranscendental_two_sub_two_exp_neg,
    sharesValue_top_zero_of_diff hF_diff hG_diff, hV_all, Eventually.of_forall hV_all, hne1,
    fun h ↦ hne1 <| tendsto_nhds_unique
      (hF_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hG_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (h.filter_mono (nhdsNE_le_codiscrete 1)).symm)⟩

/-- Universal negation of `F =ᶠ[codiscrete ℂ] G` from sharing `(\infty, 0)` and `fnV F G =ᶠ 0`
without a pole hypothesis. -/
theorem lemma_2_12_literal_false :
    ¬ (∀ F G : ℂ → ℂ, Meromorphic F → Meromorphic G →
      (¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w) →
      (¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w) →
      SharesValue F G ⊤ 0 → fnV F G =ᶠ[codiscrete ℂ] 0 → F =ᶠ[codiscrete ℂ] G) := by
  intro h; obtain ⟨hF, hG, hshare, _, hV, _, hne⟩ := lemma_2_12_disproof
  exact hne (h _ _ hF.meromorphic hG.meromorphic hF.not_eventuallyEq_codiscrete_const
    hG.not_eventuallyEq_codiscrete_const hshare hV)

/-- Repaired identity principle: if non-constant meromorphic `F, G` share `(\infty, 0)`,
`fnV F G =ᶠ[codiscrete ℂ] 0`, and `F` has at least one pole, then `F =ᶠ[codiscrete ℂ] G`. -/
theorem lemma_2_12_repaired {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hF_nc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hG_nc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare : SharesValue F G ⊤ 0) (hV : fnV F G =ᶠ[codiscrete ℂ] 0)
    (hpole : ∃ z₀ : ℂ, 0 < poleMultiplicity F z₀) :
    F =ᶠ[codiscrete ℂ] G := by
  let u : ℂ → ℂ := fun z ↦ 1 - (F z)⁻¹; let v : ℂ → ℂ := fun z ↦ 1 - (G z)⁻¹
  let r : ℂ → ℂ := u / v
  have hr_mero : Meromorphic r :=
    ((Meromorphic.const 1).fun_sub hF.inv).fun_div ((Meromorphic.const 1).fun_sub hG.inv)
  have hu_ne := (one_sub_inv_codiscrete hF hF_nc).1
  have hv_ne := (one_sub_inv_codiscrete hG hG_nc).1
  have hV_div := (fnV_logDeriv_eq hF hG hF_nc hG_nc).2
  have hr_ne : ¬ (r =ᶠ[codiscrete ℂ] 0) := fun hr0 ↦
    ((hr0.and (hu_ne.and hv_ne)).mono fun _ ⟨hz, hu, hv⟩ ↦ div_ne_zero hu hv hz).filter_mono
      (nhdsNE_le_codiscrete 0) |>.exists.elim fun _ h ↦ h
  have hdr0 : deriv r =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hV_div.symm.trans hV, hu_ne, hv_ne] with z hld hu hv
    change logDeriv r z = 0 at hld; rw [logDeriv_apply] at hld
    exact (div_eq_zero_iff.mp hld).resolve_right (div_ne_zero hu hv)
  let q : ℂ → ℂ := toMeromorphicNFOn r univ
  have hrq : r =ᶠ[codiscrete ℂ] q := toMeromorphicNFOn_eqOn_codiscrete hr_mero.meromorphicOn
  have hq_nf : MeromorphicNFOn q univ := meromorphicNFOn_toMeromorphicNFOn r univ
  have hq_mero : Meromorphic q := meromorphicOn_univ.mp hq_nf.meromorphicOn
  have hdq0 : deriv q =ᶠ[codiscrete ℂ] 0 :=
    (eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr fun x ↦
      (hrq.symm.filter_mono (nhdsNE_le_codiscrete x)).nhdsNE_deriv).trans hdr0
  have hq_ne_top : ∀ z : ℂ, meromorphicOrderAt q z ≠ ⊤ := fun z htop ↦ hr_ne <| hrq.trans <|
    (hq_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
  have hq_an : ∀ z : ℂ, AnalyticAt ℂ q z := fun z ↦ by
    refine (hq_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
    have hdd : (divisor (deriv q) univ)⁻ z = 0 := by
      rw [Function.locallyFinsuppWithin.negPart_apply,
        divisor_apply hq_mero.deriv.meromorphicOn (mem_univ z),
        meromorphicOrderAt_eq_top_iff.mpr (hdq0.filter_mono (nhdsNE_le_codiscrete z))]; simp
    have heq :=
      congrArg (fun D : Function.locallyFinsupp ℂ ℤ ↦ D z) (divisor_deriv_negPart_eq hq_mero)
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hdd] at heq
    have hnn := (negPart_nonneg (divisor q univ)) z
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply] at hnn
    have htr : 0 ≤ (divisor q univ)⁻.truncate₁ z := by
      rw [Function.locallyFinsuppWithin.truncate_apply]; exact le_min hnn zero_le_one
    have hq0 : (divisor q univ)⁻ z = 0 := by omega
    rw [Function.locallyFinsuppWithin.negPart_apply, negPart_eq_zero,
      divisor_apply hq_mero.meromorphicOn (mem_univ z)] at hq0
    lift meromorphicOrderAt q z to ℤ using hq_ne_top z with n hn
    exact WithTop.coe_le_coe.mpr (by simpa using hq0)
  have hq_const : ∀ z : ℂ, q z = q 0 := fun z ↦
    is_const_of_deriv_eq_zero (fun w ↦ (hq_an w).differentiableAt) (fun w ↦
      tendsto_nhds_unique ((hq_an w).deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hdq0.filter_mono (nhdsNE_le_codiscrete w)).symm)) z 0
  obtain ⟨z₀, hz₀F⟩ := hpole
  have hz₀G : 0 < poleMultiplicity G z₀ := by
    have hs := (sharesValue_zero_iff F G ⊤).mp hshare z₀
    rw [valueMultiplicity_top_eq_poleMultiplicity, valueMultiplicity_top_eq_poleMultiplicity] at hs
    exact hs.mp hz₀F
  have h_lim : ∀ {H : ℂ → ℂ}, Meromorphic H → (¬ ∃ w : ℂ, H =ᶠ[codiscrete ℂ] fun _ ↦ w) →
      0 < poleMultiplicity H z₀ → Tendsto (fun z ↦ 1 - (H z)⁻¹) (𝓝[≠] z₀) (𝓝 1) :=
    fun {H} hH hH_nc hp ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_zero_of_meromorphicOrderAt_pos
        (by change 0 < meromorphicOrderAt H⁻¹ z₀
            rw [ord_inv_pos_of_pole hH hH_nc hp]; exact_mod_cast hp))
  have hq0_eq1 : q 0 = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((hrq.filter_mono (nhdsNE_le_codiscrete z₀)).mono fun _ hz ↦ (hz.trans (hq_const _)).symm))
    (by simpa [r, u, v] using (h_lim hF hF_nc hz₀F).div (h_lim hG hG_nc hz₀G) one_ne_zero)
  filter_upwards [hrq, hv_ne] with z hrz hvz
  have huv : u z = v z := (div_eq_one_iff_eq hvz).mp (hrz.trans ((hq_const z).trans hq0_eq1))
  exact inv_injective (by dsimp [u, v] at huv; linear_combination -huv)

end Lemma212

end Papers.arxiv_2009_12854
