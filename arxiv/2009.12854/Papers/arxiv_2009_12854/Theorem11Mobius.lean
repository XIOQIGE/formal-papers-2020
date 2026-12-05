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

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Papers.arxiv_2009_12854.Defs

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Möbius Reduction and Nevanlinna Helpers for Case 2 of Theorem 1.1

Formalizes the Möbius-transformation reduction from `fnH F G ≡ 0`, Nevanlinna counting/order
helpers, and the six-ramified-values contradiction for non-transcendental meromorphic functions
needed in Case 2 of Theorem 1.1 (`main.tex`, `arXiv:2009.12854v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2009_12854.mobius_of_fnH_eq_zero`: derives a non-degenerate Möbius relation
  between two non-constant meromorphic functions `F, G` satisfying `fnH F G =ᶠ[codiscrete ℂ] 0`.

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Section 3 (`Case 2: H ≡ 0`): integration of `H ≡ 0` to a Möbius transformation between `F`
    and `G`.
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution PaperLib.ValueDistribution

namespace Papers.arxiv_2009_12854

/-! ### Part 1: Constant-from-Zero-Derivative and Möbius Reduction -/

section MobiusReduction

private lemma meromorphic_eventuallyEq_const_of_deriv_eq_zero {r : ℂ → ℂ} (hr : Meromorphic r)
    (hdr : deriv r =ᶠ[codiscrete ℂ] 0) : ∃ c : ℂ, r =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  by_cases hr0 : r =ᶠ[codiscrete ℂ] 0
  · exact ⟨0, hr0⟩
  have hnn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt r z := fun z ↦ by
    by_contra! hneg; lift meromorphicOrderAt r z to ℤ using hneg.ne_top with k hk
    have ht := meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hdr z)
    rw [meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ)
      (Int.cast_ne_zero.mpr (by simpa [← hk] using hneg : k < 0).ne) hk.symm] at ht
    exact WithTop.coe_ne_top ht
  set q := toMeromorphicNFOn r univ
  have hrq : r =ᶠ[codiscrete ℂ] q := toMeromorphicNFOn_eqOn_codiscrete hr.meromorphicOn
  have ha : ∀ z : ℂ, AnalyticAt ℂ q z := fun z ↦
    ((meromorphicNFOn_toMeromorphicNFOn r univ) (mem_univ z))
      |>.meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
      rw [meromorphicOrderAt_toMeromorphicNFOn hr.meromorphicOn (mem_univ z)]; exact hnn z
  exact ⟨q 0, hrq.mono fun z hz ↦ hz.trans <| is_const_of_deriv_eq_zero
    (fun w ↦ (ha w).differentiableAt) (fun w ↦ tendsto_nhds_unique
      (ha w).deriv.differentiableAt.continuousAt.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' (show deriv q =ᶠ[𝓝[≠] w] 0 from
        mem_codiscrete_iff_forall_mem_nhdsNE.mp
          (hrq.symm.codiscrete_deriv.trans hdr) w).symm)) z 0⟩

theorem ord_sub_ne_top_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c z : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - c) z ≠ ⊤ := fun htop ↦
  hnc ⟨c, (((hf.fun_sub (Meromorphic.const c)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero)
    |>.mp ⟨z, htop⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩

theorem codiscrete_ne_const_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℂ) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ c :=
  ((hf.fun_sub (Meromorphic.const c)).meromorphicOn (s := univ)
    |>.codiscreteWithin_setOfPred_ne_zero fun z _ ↦ ord_sub_ne_top_of_nonconst hf hnc c z).mono
    fun _ ↦ sub_ne_zero.mp

private lemma codiscrete_deriv_ne_zero_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ∀ᶠ z in codiscrete ℂ, deriv f z ≠ 0 :=
  hf.deriv.meromorphicOn (s := univ) |>.codiscreteWithin_setOfPred_ne_zero fun z _ htop ↦
    hnc (meromorphic_eventuallyEq_const_of_deriv_eq_zero hf
      ((hf.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩))

theorem exists_of_codiscrete {p : ℂ → Prop} (hp : ∀ᶠ z in codiscrete ℂ, p z) :
    ∃ z : ℂ, p z :=
  (hp.filter_mono (nhdsNE_le_codiscrete (0 : ℂ))).exists

private lemma hasDerivAt_inv_sub_one_sq {F : ℂ → ℂ} {z : ℂ} (hFa : AnalyticAt ℂ F z)
    (hF1 : F z ≠ 1) :
    HasDerivAt (fun w ↦ deriv F w / (F w - 1) ^ 2)
      ((deriv (deriv F) z * (F z - 1) ^ 2 -
        deriv F z * (2 * (F z - 1) * deriv F z)) / ((F z - 1) ^ 2) ^ 2) z := by
  have hsub : HasDerivAt (fun w ↦ F w - 1) (deriv F z) z := by
    simpa only [sub_zero] using hFa.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const z (1 : ℂ))
  have hsq : HasDerivAt (fun w ↦ (F w - 1) ^ 2) (2 * (F z - 1) * deriv F z) z := by
    convert hsub.pow 2 using 1
    ring
  exact hFa.deriv.differentiableAt.hasDerivAt.fun_div hsq
    (pow_ne_zero 2 (sub_ne_zero.mpr hF1))

/-- If `F, G` are non-constant meromorphic functions on `ℂ` with `fnH F G ≡ 0` on `codiscrete ℂ`,
then `F` is a non-degenerate Möbius transformation of `G` on `codiscrete ℂ`. -/
theorem mobius_of_fnH_eq_zero {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hF_nc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hG_nc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hH : fnH F G =ᶠ[codiscrete ℂ] 0) :
    ∃ A B C D : ℂ, A * D - B * C ≠ 0 ∧
      F =ᶠ[codiscrete ℂ] fun z ↦ (A * G z + B) / (C * G z + D) := by
  let u : ℂ → ℂ := fun z ↦ deriv F z / (F z - 1) ^ 2
  let v : ℂ → ℂ := fun z ↦ deriv G z / (G z - 1) ^ 2
  have hu_mero : Meromorphic u :=
    fun z ↦ (hF.deriv z).div (((hF.fun_sub (Meromorphic.const 1)) z).pow 2)
  have hv_mero : Meromorphic v :=
    fun z ↦ (hG.deriv z).div (((hG.fun_sub (Meromorphic.const 1)) z).pow 2)
  have hgood : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ F z ∧ AnalyticAt ℂ G z ∧
      F z ≠ 1 ∧ G z ≠ 1 ∧ deriv F z ≠ 0 ∧ deriv G z ≠ 0 := by
    filter_upwards [(hF.meromorphicOn (s := univ)).analyticAt_mem_codiscreteWithin,
      (hG.meromorphicOn (s := univ)).analyticAt_mem_codiscreteWithin,
      codiscrete_ne_const_of_nonconst hF hF_nc 1, codiscrete_ne_const_of_nonconst hG hG_nc 1,
      codiscrete_deriv_ne_zero_of_nonconst hF hF_nc,
      codiscrete_deriv_ne_zero_of_nonconst hG hG_nc] with z h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hduv : deriv (u / v) =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hgood, hH] with z ⟨hFa, hGa, hF1, hG1, hdF, hdG⟩ hHz
    have hF1' := sub_ne_zero.mpr hF1; have hG1' := sub_ne_zero.mpr hG1
    have hu0 : u z ≠ 0 := div_ne_zero hdF (pow_ne_zero 2 hF1')
    have hv0 : v z ≠ 0 := div_ne_zero hdG (pow_ne_zero 2 hG1')
    have hdu := hasDerivAt_inv_sub_one_sq hFa hF1; have hdv := hasDerivAt_inv_sub_one_sq hGa hG1
    have hEq : deriv u z / u z = deriv v z / v z := by
      have hlu : deriv u z / u z = deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1) := by
        rw [hdu.deriv]; dsimp only [u]; field_simp [hdF, hF1']
      have hlv : deriv v z / v z = deriv (deriv G) z / deriv G z - 2 * deriv G z / (G z - 1) := by
        rw [hdv.deriv]; dsimp only [v]; field_simp [hdG, hG1']
      rw [hlu, hlv]; rw [Pi.zero_apply, fnH_def] at hHz; exact sub_eq_zero.mp hHz
    have hnum : deriv u z * v z - u z * deriv v z = 0 := by
      field_simp [hu0, hv0] at hEq; linear_combination hEq
    change deriv (u / v) z = 0
    rw [(hdu.div hdv hv0).deriv, ← hdu.deriv, ← hdv.deriv, hnum, zero_div]
  obtain ⟨c₁, hc₁_eq⟩ := meromorphic_eventuallyEq_const_of_deriv_eq_zero (hu_mero.div hv_mero) hduv
  have hc₁_ne : c₁ ≠ 0 := by
    obtain ⟨z, ⟨_, _, hF1, hG1, hdF, hdG⟩, hz⟩ := exists_of_codiscrete (hgood.and hc₁_eq)
    have hzc : (u / v) z = c₁ := hz
    rw [← hzc]; exact div_ne_zero (div_ne_zero hdF (pow_ne_zero 2 (sub_ne_zero.mpr hF1)))
      (div_ne_zero hdG (pow_ne_zero 2 (sub_ne_zero.mpr hG1)))
  let w : ℂ → ℂ := fun z ↦ (F z - 1)⁻¹ - c₁ * (G z - 1)⁻¹
  have hw_mero : Meromorphic w := (hF.fun_sub (Meromorphic.const 1)).inv.fun_sub
    ((Meromorphic.const c₁).fun_mul (hG.fun_sub (Meromorphic.const 1)).inv)
  have hdw : deriv w =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hgood, hc₁_eq] with z ⟨hFa, hGa, hF1, hG1, _, hdG⟩ hcz
    have hF1' := sub_ne_zero.mpr hF1; have hG1' := sub_ne_zero.mpr hG1
    have h1 : HasDerivAt (fun t ↦ (F t - 1)⁻¹) (-deriv F z / (F z - 1) ^ 2) z := by
      have hs : HasDerivAt (fun t ↦ F t - 1) (deriv F z) z := by
        simpa only [sub_zero] using
          hFa.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const z (1 : ℂ))
      exact hs.fun_inv hF1'
    have h2 : HasDerivAt (fun t ↦ c₁ * (G t - 1)⁻¹) (c₁ * (-deriv G z / (G z - 1) ^ 2)) z := by
      have hs : HasDerivAt (fun t ↦ G t - 1) (deriv G z) z := by
        simpa only [sub_zero] using
          hGa.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const z (1 : ℂ))
      exact (hs.fun_inv hG1').const_mul c₁
    change deriv w z = 0; rw [(h1.fun_sub h2).deriv]
    have huv : u z = c₁ * v z := (div_eq_iff (div_ne_zero hdG (pow_ne_zero 2 hG1'))).mp hcz
    dsimp only [u, v] at huv; linear_combination -huv
  obtain ⟨c₂, hc₂_eq⟩ := meromorphic_eventuallyEq_const_of_deriv_eq_zero hw_mero hdw
  refine ⟨c₂ + 1, c₁ - c₂ - 1, c₂, c₁ - c₂, by ring_nf; exact hc₁_ne, ?_⟩
  filter_upwards [hgood, hc₂_eq] with z ⟨_, _, hF1, hG1, _, _⟩ hwz
  have hF1' := sub_ne_zero.mpr hF1; have hG1' := sub_ne_zero.mpr hG1
  have hinv : (F z - 1)⁻¹ = (c₂ * G z + (c₁ - c₂)) / (G z - 1) := by
    rw [eq_add_of_sub_eq hwz]; field_simp [hG1']; ring
  have hden_ne : c₂ * G z + (c₁ - c₂) ≠ 0 := fun h0 ↦
    inv_ne_zero hF1' (by rw [hinv, h0, zero_div])
  have hF_sub : F z - 1 = (G z - 1) / (c₂ * G z + (c₁ - c₂)) := by
    simpa [inv_inv, inv_div] using congrArg Inv.inv hinv
  have hF_eq : F z = (G z - 1) / (c₂ * G z + (c₁ - c₂)) + 1 := eq_add_of_sub_eq hF_sub
  rw [hF_eq, div_add_one hden_ne]; congr 1; ring

end MobiusReduction

/-! ### Part 2: Nevanlinna, Counting, Order, and Polynomial Helpers -/

section NevanlinnaHelpers

theorem pow_coprime_eq_one {r : ℂ} {n m : ℕ} (hcop : Nat.Coprime n m)
    (hn : r ^ n = 1) (hm : r ^ m = 1) : r = 1 := by
  by_cases hr0 : r = 0
  · subst hr0; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.coprime_zero_left] at hcop; subst hcop; simp at hm
    · exact absurd hn (by simp [zero_pow hn_pos.ne'])
  let u : ℂˣ := Units.mk0 r hr0
  have hu1 : u ^ n = 1 := Units.ext (by simpa [u] using hn)
  have hu2 : u ^ m = 1 := Units.ext (by simpa [u] using hm)
  have hbez := Nat.gcd_eq_gcd_ab n m; rw [hcop.gcd_eq_one] at hbez
  exact congrArg Units.val <| calc u = u ^ (1 : ℤ) := (zpow_one u).symm
    _ = u ^ ((n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m) := by norm_cast; rw [← hbez]; simp
    _ = (u ^ n) ^ Nat.gcdA n m * (u ^ m) ^ Nat.gcdB n m := by
        rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = 1 := by rw [hu1, hu2, one_zpow, one_zpow, one_mul]

private lemma logCounting_coe_eq_inv_top {f : ℂ → ℂ} (hf : Meromorphic f) (a₀ : ℂ) (r : ℝ) :
    logCounting f (a₀ : WithTop ℂ) r = logCounting (fun z ↦ f z - a₀)⁻¹ ⊤ r := by
  have hg : Meromorphic (fun z ↦ f z - a₀) := hf.fun_sub (Meromorphic.const a₀)
  rw [logCounting_coe, logCounting_top]
  refine congrArg (fun D ↦ Function.locallyFinsuppWithin.logCounting D r) ?_
  ext z
  rw [Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.negPart_apply,
    divisor_apply hg.meromorphicOn (mem_univ z),
    divisor_apply hg.inv.meromorphicOn (mem_univ z), meromorphicOrderAt_inv]
  cases meromorphicOrderAt (fun z ↦ f z - a₀) z <;> simp [posPart_def, negPart_def]

theorem exists_logCounting_le_characteristic_add {f : ℂ → ℂ} (hf : Meromorphic f)
    (a : WithTop ℂ) : ∃ C : ℝ, ∀ r : ℝ, logCounting f a r ≤ characteristic f ⊤ r + C := by
  cases a with
  | top => exact ⟨0, fun r ↦ by rw [add_zero]; exact le_add_of_nonneg_left (proximity_nonneg r)⟩
  | coe a₀ =>
    let g : ℂ → ℂ := fun z ↦ f z - a₀
    have hg : Meromorphic g := hf.fun_sub (Meromorphic.const a₀)
    refine ⟨max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖| +
      (posLog ‖a₀‖ + Real.log 2), fun r ↦ ?_⟩
    rw [logCounting_coe_eq_inv_top hf a₀ r]
    have h1 : logCounting g⁻¹ ⊤ r ≤ characteristic g⁻¹ ⊤ r :=
      le_add_of_nonneg_left (proximity_nonneg r)
    have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le (R := r) hg)).1
    have h3 := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a₀) (r := r) hf)).1
    linarith

theorem exists_truncatedLogCounting_le_characteristic_add {f : ℂ → ℂ} (hf : Meromorphic f)
    (a : WithTop ℂ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → truncatedLogCounting f a r ≤ characteristic f ⊤ r + C :=
  let ⟨C, hC⟩ := exists_logCounting_le_characteristic_add hf a
  ⟨C, fun r hr ↦ (truncatedLogCounting_le hr).trans (hC r)⟩

theorem truncatedLogCounting_eq_zero_of_forall_zero {f : ℂ → ℂ} {a : WithTop ℂ}
    (h0 : ∀ z : ℂ, valueMultiplicity f a z = 0) (r : ℝ) : truncatedLogCounting f a r = 0 := by
  rw [← reducedCountingFn_def, reducedCountingFn_eq_truncate, show (targetDivisor f a).truncate₁ =
    0 by
    ext z; simp only [Function.locallyFinsuppWithin.truncate₁,
      Function.locallyFinsuppWithin.truncate_apply, Function.locallyFinsuppWithin.coe_zero,
      Pi.zero_apply]
    simp [show targetDivisor f a z = 0 by rw [← int_cast_valueMultiplicity, h0 z]; simp]]
  simp

theorem exists_truncatedLogCounting_le_div_mul {f : ℂ → ℂ} (hf : Meromorphic f)
    {a : WithTop ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hmult : ∀ z : ℂ, 0 < valueMultiplicity f a z → k ≤ valueMultiplicity f a z) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting f a r ≤ (1 / (k : ℝ)) * characteristic f ⊤ r + C := by
  obtain ⟨C, hC⟩ := exists_logCounting_le_characteristic_add hf a
  refine ⟨C / (k : ℝ), fun r hr ↦ ?_⟩
  have hdiv_le : k • (targetDivisor f a).truncate₁ ≤ targetDivisor f a := fun z ↦ by
    simp only [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
      Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply]
    rw [← int_cast_valueMultiplicity]
    by_cases hp : 0 < valueMultiplicity f a z
    · rw [show min (valueMultiplicity f a z : ℤ) 1 = 1 by omega, mul_one]; exact_mod_cast hmult z hp
    · simp [show valueMultiplicity f a z = 0 by omega]
  have h1 := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, ← reducedCountingFn_eq_truncate,
    reducedCountingFn_def, ← countingFn_eq_targetDivisor, countingFn_def] at h1
  rw [show (1 / (k : ℝ)) * characteristic f ⊤ r + C / (k : ℝ) =
      (characteristic f ⊤ r + C) / (k : ℝ) by ring, le_div_iff₀ (by positivity : (0 : ℝ) < k)]
  linarith [h1.trans (hC r)]

theorem exists_sum_truncatedLogCounting_le {f g : ℂ → ℂ} {S : Finset ℂ} {c : ℝ}
    (hbd : ∀ a ∈ S, ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting f (a : WithTop ℂ) r ≤ c * characteristic g ⊤ r + C) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      ∑ a ∈ S, truncatedLogCounting f (a : WithTop ℂ) r ≤
        (S.card : ℝ) * c * characteristic g ⊤ r + C := by
  classical
  choose C₀ hC₀ using hbd
  refine ⟨∑ a ∈ S.attach, C₀ a.1 a.2, fun r hr ↦ ?_⟩
  calc ∑ a ∈ S, truncatedLogCounting f (a : WithTop ℂ) r
      = ∑ a ∈ S.attach, truncatedLogCounting f (a.1 : WithTop ℂ) r := (Finset.sum_attach _ _).symm
    _ ≤ ∑ a ∈ S.attach, (c * characteristic g ⊤ r + C₀ a.1 a.2) :=
        Finset.sum_le_sum fun a _ ↦ hC₀ a.1 a.2 r hr
    _ = (S.card : ℝ) * c * characteristic g ⊤ r + ∑ a ∈ S.attach, C₀ a.1 a.2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_assoc]

theorem false_of_pos_mul_characteristic_le_smallError {f : ℂ → ℂ} (hf : IsTranscendental f)
    {κ : ℝ} (hκ : 0 < κ) {R : ℝ → ℝ} (hR : IsSmallError f R)
    (hle : ∀ᶠ r in atTop, κ * characteristic f ⊤ r ≤ R r) : False := by
  obtain ⟨E, hE, hbd⟩ := (isSmallError_def f R).mp hR
  have hev : ∀ᶠ r in atTop, r ∈ E := by
    filter_upwards [hle, hf.2.1, hbd (κ / 2) (half_pos hκ)] with r hr hT hRr
    by_contra hrE
    have h1 := hRr hrE; have h2 := le_abs_self (R r); nlinarith
  obtain ⟨_, h1, h2⟩ := (hE.frequently_notMem.and_eventually hev).exists; exact h1 h2

theorem isTranscendental_of_char_sub_mul_isBigO {f g : ℂ → ℂ} (hf : IsTranscendental f)
    (hg : Meromorphic g) {c : ℝ} (hc : 0 < c)
    (hO : (fun r ↦ characteristic g ⊤ r - c * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ)) :
    IsTranscendental g := by
  obtain ⟨M, _, hMbd⟩ := hO.exists_pos; obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hMbd.bound
  have hlow : ∀ᶠ r in atTop, (c / 2) * characteristic f ⊤ r ≤ characteristic g ⊤ r := by
    filter_upwards [eventually_ge_atTop R₀,
      hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * M / c)] with r hr hT
    have hb := hR₀ r hr; simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hb
    have h1 := (abs_le.mp hb).1; have := (div_le_iff₀ hc).mp hT; linarith
  refine ⟨hg, by filter_upwards [hlow, hf.2.1] with r hr hT; nlinarith,
    squeeze_zero_norm' (a := fun r ↦ (2 / c) * (Real.log r / characteristic f ⊤ r)) ?_
      (by simpa using hf.2.2.const_mul (2 / c))⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlow, hf.2.1] with r hr1 hr hT
  have hTg : 0 < characteristic g ⊤ r := by nlinarith
  rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr1) hTg.le)]
  exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by positivity) hr).trans_eq
    (by field_simp [hc.ne', hT.ne'])

theorem isSmallError_of_char_sub_mul_isBigO {f g : ℂ → ℂ} (hf : IsTranscendental f)
    {c : ℝ} (hc : 0 < c)
    (hO : (fun r ↦ characteristic g ⊤ r - c * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ))
    {R : ℝ → ℝ} (hR : IsSmallError g R) : IsSmallError f R := by
  obtain ⟨M, _, hMbd⟩ := hO.exists_pos; obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hMbd.bound
  obtain ⟨E, hE, hbd⟩ := (isSmallError_def g R).mp hR
  refine ⟨E, hE, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop R₀,
    hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (M / c),
    hbd (ε / (2 * c)) (by positivity)] with r hr hT hRr hrE
  have hb := hR₀ r hr; simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hb
  have h1 := (abs_le.mp hb).2; have := (div_le_iff₀ hc).mp hT
  have hTg : characteristic g ⊤ r ≤ 2 * c * characteristic f ⊤ r := by linarith
  have h3 : (ε / (2 * c)) * (2 * c * characteristic f ⊤ r) = ε * characteristic f ⊤ r := by
    field_simp [hc.ne']
  nlinarith [hRr hrE, mul_le_mul_of_nonneg_left hTg (by positivity : 0 ≤ ε / (2 * c))]

theorem isBigO_one_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f) {S : ℝ → ℝ}
    (hO : S =O[atTop] (1 : ℝ → ℝ)) : IsSmallError f S := by
  obtain ⟨M, _, hMbd⟩ := hO.exists_pos
  exact (IsSmallError.of_const hf M).of_abs_le (hMbd.bound.mono fun r hr ↦ by
    simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hr
    exact hr.trans (le_abs_self M))

theorem meromorphicOrderAt_eq_of_poleMultiplicity_pos {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hp : 0 < poleMultiplicity f z) :
    meromorphicOrderAt f z = (-(poleMultiplicity f z : ℤ) : WithTop ℤ) := by
  rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)] at hp ⊢
  cases ho : meromorphicOrderAt f z with
  | top => simp [ho] at hp
  | coe k =>
    simp only [ho, WithTop.untop₀_coe] at hp ⊢
    change (k : WithTop ℤ) = ((-((-k).toNat : ℤ) : ℤ) : WithTop ℤ)
    exact congrArg WithTop.some (by omega)

theorem meromorphicOrderAt_eq_of_nonneg_ne_top {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hnn : 0 ≤ meromorphicOrderAt f z) (hne : meromorphicOrderAt f z ≠ ⊤) :
    meromorphicOrderAt f z = (zeroMultiplicity f z : WithTop ℤ) := by
  rw [zeroMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)]
  cases ho : meromorphicOrderAt f z with
  | top => exact absurd ho hne
  | coe k =>
    have hk : 0 ≤ k := WithTop.coe_le_coe.mp (ho ▸ hnn)
    simp only [WithTop.untop₀_coe]; exact_mod_cast (Int.toNat_of_nonneg hk).symm

theorem poleMultiplicity_eq_zero_iff_nonneg {f : ℂ → ℂ} (hf : Meromorphic f) (z : ℂ) :
    poleMultiplicity f z = 0 ↔ 0 ≤ meromorphicOrderAt f z := by
  rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)]
  cases meromorphicOrderAt f z with
  | top => simp
  | coe k =>
    simp only [WithTop.untop₀_coe, Int.toNat_eq_zero, Left.neg_nonpos_iff]
    exact ⟨WithTop.coe_le_coe.mpr, WithTop.coe_le_coe.mp⟩

private lemma meromorphicOrderAt_sub_eq_of_pole {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (hp : 0 < poleMultiplicity f z) (a : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - a) z = (-(poleMultiplicity f z : ℤ) : WithTop ℤ) := by
  have hord := meromorphicOrderAt_eq_of_poleMultiplicity_pos hf hp
  have hlt : meromorphicOrderAt f z < meromorphicOrderAt (fun _ : ℂ ↦ -a) z := by
    rw [hord]
    exact (WithTop.coe_lt_coe.mpr (by omega : -(poleMultiplicity f z : ℤ) < 0)).trans_le
      (analyticAt_const (v := -a)).meromorphicOrderAt_nonneg
  rw [show (fun w ↦ f w - a) = f + fun _ ↦ -a from funext fun _ ↦ sub_eq_add_neg _ _,
    meromorphicOrderAt_add_eq_left_of_lt (Meromorphic.const (-a) z) hlt, hord]

theorem meromorphicOrderAt_linear_comp {G : ℂ → ℂ} (hG : Meromorphic G)
    (hG_nc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w) {C D : ℂ} (hC : C ≠ 0) (z : ℂ) :
    (meromorphicOrderAt G z < 0 →
      meromorphicOrderAt (fun w ↦ C * G w + D) z = meromorphicOrderAt G z) ∧
    (0 ≤ meromorphicOrderAt G z →
      0 ≤ meromorphicOrderAt (fun w ↦ C * G w + D) z ∧
        meromorphicOrderAt (fun w ↦ C * G w + D) z ≠ ⊤) := by
  have hord_CG : meromorphicOrderAt (fun w ↦ C * G w) z = meromorphicOrderAt G z := by
    rw [show (fun w ↦ C * G w) = (fun _ ↦ C) * G from rfl,
      meromorphicOrderAt_mul (Meromorphic.const C z) (hG z),
      meromorphicOrderAt_const, ite_eq_right_iff.mpr (fun h ↦ absurd h hC), zero_add]
  refine ⟨fun hneg ↦ ?_, fun hnn ↦ ⟨?_, fun htop ↦ ?_⟩⟩
  · rw [show (fun w ↦ C * G w + D) = (fun w ↦ C * G w) + fun _ ↦ D from rfl,
      meromorphicOrderAt_add_eq_left_of_lt (Meromorphic.const D z)
        (hord_CG ▸ hneg.trans_le (analyticAt_const (v := D)).meromorphicOrderAt_nonneg), hord_CG]
  · rw [show (fun w ↦ C * G w + D) = (fun w ↦ C * G w) + fun _ ↦ D from rfl]
    exact (le_min (hord_CG ▸ hnn) (analyticAt_const (v := D)).meromorphicOrderAt_nonneg).trans
      (meromorphicOrderAt_add (((Meromorphic.const C).fun_mul hG) z) (Meromorphic.const D z))
  · have hm : Meromorphic (fun w ↦ C * G w + D) :=
      ((Meromorphic.const C).fun_mul hG).fun_add (Meromorphic.const D)
    exact hG_nc ⟨-D / C,
      ((hm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩).mono fun w hw ↦ by
        rw [← eq_neg_of_add_eq_zero_left hw, mul_div_cancel_left₀ _ hC]⟩

private lemma meromorphicOrderAt_polynomial_comp {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ P.eval (f w)) z =
      ∑ r ∈ P.roots.toFinset,
        ((P.rootMultiplicity r : ℕ) : WithTop ℤ) * meromorphicOrderAt (fun w ↦ f w - r) z := by
  classical
  have hfun : (fun w ↦ P.eval (f w)) = (fun _ ↦ P.leadingCoeff) *
      ∏ r ∈ P.roots.toFinset, (fun w ↦ f w - r) ^ P.rootMultiplicity r := by
    ext w; simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots (f w), Finset.prod_multiset_map_count]
    congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [Polynomial.count_roots]
  rw [hfun, meromorphicOrderAt_mul (Meromorphic.const _ z)
      (MeromorphicAt.prod fun r _ ↦ ((hf.fun_sub (Meromorphic.const r)) z).pow _),
    meromorphicOrderAt_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (leadingCoeff_ne_zero.mpr hP)),
    zero_add, meromorphicOrderAt_prod fun r _ ↦ ((hf.fun_sub (Meromorphic.const r)) z).pow _]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [meromorphicOrderAt_pow ((hf.fun_sub (Meromorphic.const r)) z)]

theorem meromorphicOrderAt_polynomial_comp_at_pole {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) {z : ℂ} (hp : 0 < poleMultiplicity f z) :
    meromorphicOrderAt (fun w ↦ P.eval (f w)) z =
      (-((P.natDegree * poleMultiplicity f z : ℕ) : ℤ) : WithTop ℤ) := by
  classical
  rw [meromorphicOrderAt_polynomial_comp hP hf z]
  have hsum : ∑ r ∈ P.roots.toFinset,
      ((P.rootMultiplicity r : ℕ) : WithTop ℤ) * meromorphicOrderAt (fun w ↦ f w - r) z =
      ∑ r ∈ P.roots.toFinset,
        ((↑(P.rootMultiplicity r) * -(poleMultiplicity f z : ℤ) : ℤ) : WithTop ℤ) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [meromorphicOrderAt_sub_eq_of_pole hf hp r]
      change (((P.rootMultiplicity r : ℤ)
        : WithTop ℤ) * ((-(poleMultiplicity f z : ℤ) : ℤ) : WithTop ℤ)) = _
      rw [← WithTop.coe_mul]
  rw [hsum, ← WithTop.coe_sum, ← Finset.sum_mul]
  have hcard : ∑ r ∈ P.roots.toFinset, (P.rootMultiplicity r : ℤ) = (P.natDegree : ℤ) := by
    have h1 : ∑ r ∈ P.roots.toFinset, P.rootMultiplicity r = P.roots.card := by
      simp_rw [← Polynomial.count_roots]; exact Multiset.toFinset_sum_count_eq P.roots
    rw [← Nat.cast_sum, h1, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  rw [hcard]; exact congrArg WithTop.some (by push_cast; ring)

theorem meromorphicOrderAt_polynomial_comp_of_nonpole {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {z : ℂ}
    (hnp : poleMultiplicity f z = 0) :
    meromorphicOrderAt (fun w ↦ P.eval (f w)) z =
      ((∑ r ∈ P.roots.toFinset,
        P.rootMultiplicity r * valueMultiplicity f r z : ℕ) : WithTop ℤ) := by
  classical
  have hnn_f := (poleMultiplicity_eq_zero_iff_nonneg hf z).mp hnp
  rw [meromorphicOrderAt_polynomial_comp hP hf z]
  have hterm : ∀ r : ℂ, meromorphicOrderAt (fun w ↦ f w - r) z =
      (valueMultiplicity f (r : WithTop ℂ) z : WithTop ℤ) := fun r ↦ by
    have hnn_r : 0 ≤ meromorphicOrderAt (fun w ↦ f w - r) z := by
      rw [show (fun w ↦ f w - r) = f + fun _ ↦ -r from funext fun _ ↦ sub_eq_add_neg _ _]
      exact (le_min hnn_f (analyticAt_const (v := -r)).meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add (hf z) (Meromorphic.const (-r) z))
    rw [valueMultiplicity_coe_eq_zeroMultiplicity]
    exact meromorphicOrderAt_eq_of_nonneg_ne_top (hf.fun_sub (Meromorphic.const r)) hnn_r
      (ord_sub_ne_top_of_nonconst hf hnc r z)
  have hsum : ∑ r ∈ P.roots.toFinset,
      ((P.rootMultiplicity r : ℕ) : WithTop ℤ) * meromorphicOrderAt (fun w ↦ f w - r) z =
      ∑ r ∈ P.roots.toFinset,
        ((P.rootMultiplicity r * valueMultiplicity f (r : WithTop ℂ) z : ℕ) : WithTop ℤ) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [hterm r]; norm_cast
  rw [hsum, ← Nat.cast_sum]

theorem meromorphicOrderAt_polynomial_comp_at_val {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {a z : ℂ}
    (ha : 0 < valueMultiplicity f (a : WithTop ℂ) z) :
    meromorphicOrderAt (fun w ↦ P.eval (f w)) z =
      ((P.rootMultiplicity a * valueMultiplicity f (a : WithTop ℂ) z : ℕ) : WithTop ℤ) := by
  classical
  have hnp : poleMultiplicity f z = 0 := by
    rw [← valueMultiplicity_top_eq_poleMultiplicity]
    exact valueMultiplicity_eq_zero_of_ne_of_pos hf WithTop.coe_ne_top ha
  rw [meromorphicOrderAt_polynomial_comp_of_nonpole hP hf hnc hnp]
  congr 1
  by_cases ha_mem : a ∈ P.roots.toFinset
  · exact Finset.sum_eq_single a (fun r _ hra ↦ by
      have hne : (a : WithTop ℂ) ≠ (r : WithTop ℂ) := WithTop.coe_eq_coe.not.mpr hra.symm
      rw [valueMultiplicity_eq_zero_of_ne_of_pos hf hne ha, mul_zero])
      (fun h ↦ absurd ha_mem h)
  · rw [Polynomial.rootMultiplicity_eq_zero (by rwa [Multiset.mem_toFinset,
    mem_roots hP] at ha_mem),
      zero_mul]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have hne : (a : WithTop ℂ) ≠ (r : WithTop ℂ) :=
        WithTop.coe_eq_coe.not.mpr (fun h ↦ ha_mem (h ▸ hr))
      rw [valueMultiplicity_eq_zero_of_ne_of_pos hf hne ha, mul_zero]

theorem tendsto_of_valueMultiplicity_pos {f : ℂ → ℂ} (hf : Meromorphic f) {a z₀ : ℂ}
    (hpos : 0 < valueMultiplicity f (a : WithTop ℂ) z₀) : Tendsto f (𝓝[≠] z₀) (𝓝 a) := by
  rw [valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def,
    divisor_apply (hf.fun_sub (Meromorphic.const a)).meromorphicOn (mem_univ z₀)] at hpos
  have hord : 0 < meromorphicOrderAt (fun w ↦ f w - a) z₀ := by
    cases ho : meromorphicOrderAt (fun w ↦ f w - a) z₀ with
    | top => simp
    | coe k => simp only [ho, WithTop.untop₀_coe] at hpos; exact WithTop.coe_lt_coe.mpr (by omega)
  simpa using (tendsto_zero_of_meromorphicOrderAt_pos hord).add (tendsto_const_nhds (x := a))

theorem tendsto_inv_zero_of_poleMultiplicity_pos {f : ℂ → ℂ} (hf : Meromorphic f) {z₀ : ℂ}
    (hp : 0 < poleMultiplicity f z₀) : Tendsto f⁻¹ (𝓝[≠] z₀) (𝓝 0) :=
  tendsto_zero_of_meromorphicOrderAt_pos <| by
    rw [meromorphicOrderAt_inv, meromorphicOrderAt_eq_of_poleMultiplicity_pos hf hp]
    change (0 : WithTop ℤ) < ((-(-(poleMultiplicity f z₀ : ℤ)) : ℤ) : WithTop ℤ)
    exact WithTop.coe_lt_coe.mpr (by omega)

end NevanlinnaHelpers

/-! ### Part 3: Non-Transcendental Ramification Contradiction for `Subcase 2E` -/

section NonTranscendentalRamification

private lemma sum_proximity_le_deriv_zero_add {h : ℂ → ℂ} (hh : Meromorphic h)
    (hnc : ¬ ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w) (S : Finset ℂ) :
    ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ∑ a ∈ S, proximity h (a : WithTop ℂ) r ≤
        proximity (deriv h) 0 r +
          ∑ a ∈ S, proximity (fun z ↦ deriv h z / (h z - a)) ⊤ r + C := by
  classical
  obtain ⟨C_sep, hsep⟩ := Real.exists_sum_posLog_inv_norm_sub_le S
  refine ⟨C_sep + Real.log (S.card : ℝ), fun r hr0 ↦ ?_⟩
  let g : ℂ → ℂ := fun z ↦ ∑ a ∈ S, (h z - a)⁻¹
  have hg_mero : Meromorphic g :=
    Meromorphic.fun_sum fun a _ ↦ (hh.fun_sub (Meromorphic.const a)).inv
  have hint_a : ∀ a ∈ S, CircleIntegrable (fun z ↦ posLog ‖h z - a‖⁻¹) 0 r := fun a _ ↦ by
    simpa only [Pi.inv_apply, Pi.sub_apply, norm_inv] using
      ((hh.fun_sub (Meromorphic.const a)).inv).meromorphicOn.circleIntegrable_posLog_norm
        (c := 0) (R := r)
  have hint_g : CircleIntegrable (fun z ↦ posLog ‖g z‖) 0 r :=
    hg_mero.meromorphicOn.circleIntegrable_posLog_norm
  have hsum_le_g : ∑ a ∈ S, proximity h (a : WithTop ℂ) r ≤ proximity g ⊤ r + C_sep := by
    have havg := circleAverage_mono (CircleIntegrable.sum S hint_a)
      (hint_g.add (circleIntegrable_const C_sep 0 r))
      fun z _ ↦ by simpa only [Finset.sum_apply, Pi.add_apply, g] using hsep (h z)
    simp only [proximity_coe, proximity_top]
    rw [← circleAverage_sum hint_a]
    rw [circleAverage_add hint_g (circleIntegrable_const C_sep 0 r), circleAverage_const] at havg
    exact havg
  have hprod_eq : g =ᶠ[codiscrete ℂ] (deriv h)⁻¹ * ∑ a ∈ S, fun z ↦ deriv h z / (h z - a) := by
    filter_upwards [codiscrete_deriv_ne_zero_of_nonconst hh hnc] with z hdz
    simp only [g, Pi.mul_apply, Pi.inv_apply, Finset.sum_apply, div_eq_mul_inv]
    rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hdz, one_mul]
  have hm_sum : Meromorphic (∑ a ∈ S, fun z ↦ deriv h z / (h z - a)) :=
    Meromorphic.sum fun a _ ↦ hh.deriv.fun_div (hh.fun_sub (Meromorphic.const a))
  have hcongr : proximity g ⊤ r =
      proximity ((deriv h)⁻¹ * ∑ a ∈ S, fun z ↦ deriv h z / (h z - a)) ⊤ r :=
    proximity_congr_codiscrete hprod_eq hr0
  have h1 := proximity_mul_top_le hh.deriv.inv hm_sum r
  rw [Pi.add_apply, proximity_inv] at h1
  have h2 := proximity_sum_top_le S (fun a z ↦ deriv h z / (h z - a))
    (fun a _ ↦ hh.deriv.fun_div (hh.fun_sub (Meromorphic.const a))) r
  simp only [Pi.add_apply, Finset.sum_apply] at h2
  linarith [hcongr ▸ h1]

theorem false_of_nonconst_not_transcendental_six_ramified {h : ℂ → ℂ} (hh : Meromorphic h)
    (hnc : ¬ ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w) (hnt : ¬ IsTranscendental h)
    {S : Finset ℂ} (hS : 6 ≤ S.card)
    (hram : ∀ η ∈ S, ∀ z : ℂ, 0 < valueMultiplicity h (η : WithTop ℂ) z →
      2 ≤ valueMultiplicity h (η : WithTop ℂ) z) : False := by
  classical
  have hpos := (tendsto_characteristic_top_atTop hh hnc).eventually_gt_atTop 0
  have hnl : ¬ Tendsto (fun r : ℝ ↦ Real.log r / characteristic h ⊤ r) atTop (𝓝 0) :=
    fun ht ↦ hnt ⟨hh, hpos, ht⟩
  rw [Metric.tendsto_atTop] at hnl; push Not at hnl
  obtain ⟨ε, hε, hfreq⟩ := hnl; obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
  obtain ⟨C₀, hC₀⟩ := exists_log_sub_le_characteristic_top hh hnc
  obtain ⟨C_ld, _, hprox_ld⟩ := proximity_deriv_div_le hh
  obtain ⟨C_sep, hprox_sum⟩ := sum_proximity_le_deriv_zero_add hh hnc S
  have hcf : ∀ R₀ : ℝ, ∃ R ≥ R₀, 2 ≤ R ∧ characteristic h ⊤ R ≤ ε⁻¹ * Real.log R := fun R₀ ↦ by
    obtain ⟨R, hR, hd⟩ := hfreq (max R₀ (max R₁ 2))
    have hT := hR₁ R (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
    have hR₂ : 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hT.le),
      le_div_iff₀ hT] at hd
    exact ⟨R, (le_max_left _ _).trans hR, hR₂, (le_inv_mul_iff₀ hε).mpr (by linarith)⟩
  have hld_a : ∀ a ∈ S, ∃ C : ℝ, ∀ r ρ : ℝ, 1 ≤ r → r < ρ →
      proximity (fun z ↦ deriv h z / (h z - a)) ⊤ r ≤
        C + 2 * posLog (ρ / (ρ - r)) + 2 * posLog (characteristic h ⊤ ρ) := fun a _ ↦ by
    obtain ⟨Ca, _, hpa⟩ := proximity_deriv_div_le (hh.fun_sub (Meromorphic.const a))
    let Ka : ℝ := posLog ‖a‖ + Real.log 2
    refine ⟨Ca + 2 * (posLog Ka + Real.log 2), fun r ρ hr hρ ↦ ?_⟩
    rw [show (fun z ↦ deriv h z / (h z - a)) = fun z ↦ deriv (fun w ↦ h w - a) z / (h z - a)
      from funext fun _ ↦ by rw [deriv_sub_const]]
    have h1 := hpa hr hρ
    have hsh := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := ρ) hh)).1
    have hT_nn : 0 ≤ characteristic (fun w ↦ h w - a) ⊤ ρ := characteristic_nonneg (by linarith)
    have hpl : posLog (characteristic (fun w ↦ h w - a) ⊤ ρ) ≤
        posLog (characteristic h ⊤ ρ) + posLog Ka + Real.log 2 := by
      have hpl0 := (posLog_le_posLog (by linarith) (by linarith :
        characteristic (fun w ↦ h w - a) ⊤ ρ ≤ characteristic h ⊤ ρ + Ka)).trans posLog_add
      linarith
    linarith
  choose Ca hCa using hld_a
  have hfmt_a : ∀ a ∈ S, ∃ D : ℝ, ∀ r : ℝ,
      characteristic h ⊤ r ≤ proximity h (a : WithTop ℂ) r + logCounting h (a : WithTop ℂ) r + D :=
    fun a _ ↦ by
      let g : ℂ → ℂ := fun z ↦ h z - a
      have hg : Meromorphic g := hh.fun_sub (Meromorphic.const a)
      refine ⟨max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖| +
        (posLog ‖a‖ + Real.log 2), fun r ↦ ?_⟩
      have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le (R := r) hg)).2
      have h3 := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r :=
        r) hh)).2
      have hprox_eq : proximity h (a : WithTop ℂ) r = proximity g⁻¹ ⊤ r := by
        simp only [proximity_coe, proximity_top, g, Pi.inv_apply, norm_inv]
      rw [hprox_eq, logCounting_coe_eq_inv_top hh a r]
      change characteristic h ⊤ r ≤ characteristic g⁻¹ ⊤ r + _; linarith
  choose Da hDa using hfmt_a
  let C_dh : ℝ := max |Real.log ‖deriv h 0‖| |Real.log ‖meromorphicTrailingCoeffAt (deriv h) 0‖|
  let K_tot : ℝ := C_sep + C_dh + C_ld + 2 * posLog 2 +
    (∑ a ∈ S.attach, (Ca a.1 a.2 + 2 * posLog 2)) + (1 / 2 : ℝ) * ∑ a ∈ S.attach, Da a.1 a.2
  let M_pl : ℝ := 2 * ((S.card : ℝ) + 1)
  have hM_pl : 0 < M_pl := by positivity
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp
    (by simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero)
    (1 / (4 * M_pl * (2 * ε⁻¹))) (by positivity)
  let R_big : ℝ := max (Real.exp (max (max X₀ 1 / (2 * ε⁻¹)) (2 * (K_tot + max C₀ 0 + 1)))) 4
  obtain ⟨R, hR, hR2, hTR⟩ := hcf (2 * R_big)
  let r : ℝ := R / 2
  have hr2 : 2 ≤ r := by
    have : (4 : ℝ) ≤ R_big := le_max_right _ _
    dsimp only [r] at *; linarith
  have hr1 : 1 ≤ r := by linarith
  have hlogr_ge : max (max X₀ 1 / (2 * ε⁻¹)) (2 * (K_tot + max C₀ 0 + 1)) ≤ Real.log r := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      ((le_max_left _ _).trans (by dsimp only [r]; linarith : R_big ≤ r))
  have hlogR : Real.log R ≤ 2 * Real.log r := by
    rw [show R = 2 * r by dsimp only [r]; ring, Real.log_mul two_ne_zero (by linarith)]
    linarith [Real.log_le_log zero_lt_two hr2]
  have hTR' : characteristic h ⊤ R ≤ 2 * ε⁻¹ * Real.log r := by
    have := mul_le_mul_of_nonneg_left hlogR (inv_nonneg.mpr hε.le); linarith
  have hT_R_nn : 0 ≤ characteristic h ⊤ R := characteristic_nonneg (by linarith)
  have hpl_R : posLog (characteristic h ⊤ R) ≤ (1 / (4 * M_pl)) * Real.log r := by
    have hx_ge : max X₀ 1 ≤ 2 * ε⁻¹ * Real.log r := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε⁻¹)).mp
        ((le_max_left _ _).trans hlogr_ge)
      linarith
    have hx1 : 1 ≤ 2 * ε⁻¹ * Real.log r := (le_max_right X₀ 1).trans hx_ge
    have hdx := hX₀ (2 * ε⁻¹ * Real.log r) ((le_max_left X₀ 1).trans hx_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hx1) (by linarith)),
      div_lt_iff₀ (by linarith)] at hdx
    have hpl1 : posLog (characteristic h ⊤ R) ≤ Real.log (2 * ε⁻¹ * Real.log r) := by
      rw [← Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hx1)]
      exact posLog_le_posLog (by linarith) hTR'
    have hsimp : (1 / (4 * M_pl * (2 * ε⁻¹))) * (2 * ε⁻¹ * Real.log r) =
        (1 / (4 * M_pl)) * Real.log r := by field_simp [hM_pl.ne', hε.ne']
    linarith
  have hrat2 : R / (R - r) = 2 := by dsimp only [r]; field_simp [(by linarith : R ≠ 0)]; ring
  have hld_h : proximity (fun z ↦ deriv h z / h z) ⊤ r ≤
      C_ld + 2 * posLog 2 + 2 * posLog (characteristic h ⊤ R) := by
    have h0 := hprox_ld (r := r) (ρ := R) hr1 (by dsimp only [r]; linarith)
    rwa [hrat2] at h0
  have hld_sum : ∑ a ∈ S, proximity (fun z ↦ deriv h z / (h z - a)) ⊤ r ≤
      (∑ a ∈ S.attach, (Ca a.1 a.2 + 2 * posLog 2)) +
        (S.card : ℝ) * (2 * posLog (characteristic h ⊤ R)) := by
    rw [← Finset.sum_attach S]
    calc ∑ a ∈ S.attach, proximity (fun z ↦ deriv h z / (h z - a.1)) ⊤ r
        ≤ ∑ a ∈ S.attach, ((Ca a.1 a.2 + 2 * posLog 2) + 2 * posLog (characteristic h ⊤ R)) :=
          Finset.sum_le_sum fun a _ ↦ by
            have := hCa a.1 a.2 r R hr1 (by dsimp only [r]; linarith); rw [hrat2] at this; linarith
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  have hram_sum : (1 / 2 : ℝ) * ∑ a ∈ S, logCounting h (a : WithTop ℂ) r ≤
      logCounting (deriv h) 0 r := by
    have h1 := sum_sub_truncatedLogCounting_le_logCounting_deriv_zero hh S hr1
    have h2 : ∑ a ∈ S, (1 / 2 : ℝ) * logCounting h (a : WithTop ℂ) r ≤
        ∑ a ∈ S, (logCounting h (a : WithTop ℂ) r - truncatedLogCounting h (a : WithTop ℂ) r) :=
      Finset.sum_le_sum fun a ha ↦ by
        have hdiv : 2 • (targetDivisor h (a : WithTop ℂ)).truncate₁ ≤
            targetDivisor h (a : WithTop ℂ) := fun z ↦ by
          simp only [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
            Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply]
          rw [← int_cast_valueMultiplicity]
          by_cases hp : 0 < valueMultiplicity h (a : WithTop ℂ) z
          · rw [show min (valueMultiplicity h (a : WithTop ℂ) z : ℤ) 1 = 1 by omega, mul_one]
            exact_mod_cast hram a ha z hp
          · simp [show valueMultiplicity h (a : WithTop ℂ) z = 0 by omega]
        have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
        rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, ← reducedCountingFn_eq_truncate,
          reducedCountingFn_def, ← countingFn_eq_targetDivisor, countingFn_def] at hle
        push_cast at hle; linarith
    rw [← Finset.mul_sum] at h2; exact h2.trans h1
  have hfmt_dh : proximity (deriv h) 0 r + logCounting (deriv h) 0 r ≤
      characteristic (deriv h) ⊤ r + C_dh := by
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le (R := r) hh.deriv)).1
    have hlog_eq : logCounting (deriv h) 0 r = logCounting (deriv h)⁻¹ ⊤ r := by
      rw [← logCounting_inv]
    rw [proximity_inv.symm, hlog_eq]
    change characteristic (deriv h)⁻¹ ⊤ r ≤ _; dsimp only [C_dh]; linarith
  have hT_dh := characteristic_deriv_le_two_mul_add_proximity hh hr1
  have hprox_nn : 0 ≤ ∑ a ∈ S, proximity h (a : WithTop ℂ) r :=
    Finset.sum_nonneg fun _ _ ↦ proximity_nonneg r
  have hfmt_sum : (S.card : ℝ) * characteristic h ⊤ r ≤
      ∑ a ∈ S, proximity h (a : WithTop ℂ) r + ∑ a ∈ S, logCounting h (a : WithTop ℂ) r +
        ∑ a ∈ S.attach, Da a.1 a.2 := by
    calc (S.card : ℝ) * characteristic h ⊤ r
        = ∑ _ ∈ S.attach, characteristic h ⊤ r := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S.attach, (proximity h (a.1 : WithTop ℂ) r + logCounting h (a.1 : WithTop ℂ) r +
            Da a.1 a.2) := Finset.sum_le_sum fun a _ ↦ hDa a.1 a.2 r
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_attach S (fun a ↦ proximity h (a : WithTop ℂ) r),
              Finset.sum_attach S (fun a ↦ logCounting h (a : WithTop ℂ) r)]
  have hS_real : (6 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hT_r_ge : Real.log r - max C₀ 0 ≤ characteristic h ⊤ r := by
    linarith [hC₀ r hr1, le_max_left C₀ 0]
  have hT_r_nn : 0 ≤ characteristic h ⊤ r := characteristic_nonneg hr1
  have hmain_ineq : characteristic h ⊤ r ≤ K_tot + M_pl * posLog (characteristic h ⊤ R) := by
    have hps := hprox_sum r (by linarith); dsimp only [K_tot, M_pl]; nlinarith
  have hpl_mul : M_pl * posLog (characteristic h ⊤ R) ≤ (1 / 4 : ℝ) * Real.log r := by
    have := mul_le_mul_of_nonneg_left hpl_R hM_pl.le
    have : M_pl * ((1 / (4 * M_pl)) * Real.log r) = (1 / 4 : ℝ) * Real.log r := by
      field_simp [hM_pl.ne']
    linarith
  have hlogr_big : 2 * (K_tot + max C₀ 0 + 1) ≤ Real.log r := (le_max_right _ _).trans hlogr_ge
  have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  linarith

end NonTranscendentalRamification


end Papers.arxiv_2009_12854
